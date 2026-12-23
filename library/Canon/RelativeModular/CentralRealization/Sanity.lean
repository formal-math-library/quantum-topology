/-
Tests of free realisations in the centre of a pivotal category.
-/
import Canon.Lemmas.FrobeniusSchur.Bantay
import Canon.Lemmas.FurtherNotions.InvertibleObject
import Canon.Lemmas.FurtherNotions.UnrolledPeriodicity
import Canon.Lemmas.RelativeModular.CentralRealization
import Canon.RelativeModular.CentralRealization
import Canon.RelativeModular.FreeRealization

/-!
# Tests of `RelativeModular.IsCentralRealization`

* In a ribbon category, whose objects are in the centre by the braiding, the notion is for
  torsion-free groups that of a free realisation, `RelativeModular.IsFreeRealization`.
* The objects `ε t` are multiplicative. Tensoring with one of them is fully faithful and keeps
  simple objects simple, which is Lemma 4.1 of the source, and the group acts freely on the
  isomorphism classes of the objects that are not zero. So the group has no torsion if the category
  has finite direct sums.
* The unit object realises the trivial group alone.
* Lines: all the free realisations by lines in the centre of the category of lines indexed by the
  integers.
* The source's example: the one-dimensional weight modules of the unrolled quantum group of `sl(2)`.
-/

namespace RelativeModular.CentralRealizationSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

noncomputable section

/-! ### Ribbon categories -/

section Ribbon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

variable {k : Type*} [CommRing k] [Preadditive C] [Linear k C]

/-- Link. In a linear ribbon category in which the scalars are the endomorphisms of the unit object,
a free realisation in the centre by objects with the half-braidings of the braiding is a free
realisation. -/
theorem isFreeRealization_of_ofBraided {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (h1 : ModifiedTrace.IsSimple k (𝟙_ C)) {Z : Type*} [AddCommGroup Z] {ε : Z → C}
    (h : letI := twistPivotal θ hθ.1
      IsCentralRealization fun t => (Center.ofBraided C).obj (ε t)) : IsFreeRealization k θ ε := by
  let _ := twistPivotal θ hθ.1
  obtain ⟨_⟩ := h.monoidal
  exact {
    ribbon := hθ
    unit_simple := h1
    monoidal := ⟨.transport (F := Discrete.functor (fun t => (Center.ofBraided C).obj (ε t)) ⋙
      Center.forget C) (Discrete.natIso fun _ => Iso.refl _)⟩
    braiding_braiding := fun s t => congrArg (·.f) (h.braiding_braiding s t)
    twist_eq := fun t => (FurtherNotions.partialTracePlus_braiding hθ _).symm.trans (h.twist_eq t)
    dim_eq := fun t => (IsRibbon.dim_twistPivotal hθ _).symm.trans (h.dim_eq t)
    isEmpty_iso := fun t ht V hV _ => ⟨fun e => (h.isEmpty_iso t ht V hV).false (β_ _ _ ≪≫ e)⟩ }

/-- Link. For a torsion-free group the two notions agree. -/
theorem isCentralRealization_ofBraided_iff {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ)
    (h1 : ModifiedTrace.IsSimple k (𝟙_ C)) {Z : Type*} [AddCommGroup Z] [IsAddTorsionFree Z]
    {ε : Z → C} :
    (letI := twistPivotal θ hθ.1
     IsCentralRealization fun t => (Center.ofBraided C).obj (ε t)) ↔
      IsFreeRealization k θ ε ∧ ∀ t, t ≠ 0 → IsOfFinAddOrder t → ∀ V : C, ¬IsZero V →
        IsEmpty (V ⊗ ε t ≅ V) := by
  let _ := twistPivotal θ hθ.1
  refine ⟨fun h => ⟨isFreeRealization_of_ofBraided hθ h1 h, fun t ht _ V hV =>
    ⟨fun e => (h.isEmpty_iso t ht V hV).false (β_ _ _ ≪≫ e)⟩⟩, fun ⟨h, _⟩ => ?_⟩
  obtain ⟨_⟩ := h.monoidal
  exact {
    monoidal := ⟨.transport (F := Discrete.functor ε ⋙ Center.ofBraided C)
      (Discrete.natIso fun _ => Iso.refl _)⟩
    dim_eq := fun t => (IsRibbon.dim_twistPivotal hθ _).trans (h.dim_eq t)
    braiding_braiding := fun s t => Center.ext _ _ (h.braiding_braiding s t)
    twist_eq := fun t => (FurtherNotions.partialTracePlus_braiding hθ _).trans (h.twist_eq t)
    isEmpty_iso := fun t ht V hV => ⟨fun e => (h.isEmpty_iso t ht V hV fun hf =>
      (not_isOfFinAddOrder_of_isAddTorsionFree ht hf).elim).false (β_ _ _ ≪≫ e)⟩ }

end Ribbon

/-! ### Properties -/

section General

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {Z : Type*} [AddCommGroup Z] {ε : Z → Center C}

/-- Property. The object `ε 0` is the unit object and `ε s ⊗ ε t` is `ε (s + t)`. -/
theorem nonempty_iso (h : IsCentralRealization ε) :
    Nonempty (ε 0 ≅ 𝟙_ (Center C)) ∧ ∀ s t, Nonempty (ε s ⊗ ε t ≅ ε (s + t)) := by
  obtain ⟨_⟩ := h.monoidal
  exact ⟨⟨(Functor.Monoidal.εIso (Discrete.functor ε)).symm⟩,
    fun s t => ⟨Functor.Monoidal.μIso (Discrete.functor ε) ⟨s⟩ ⟨t⟩⟩⟩

/-- Property. The object `ε (-t)` is inverse to `ε t`. -/
theorem nonempty_neg_iso (h : IsCentralRealization ε) (t : Z) :
    Nonempty (ε (-t) ⊗ ε t ≅ 𝟙_ (Center C)) := by
  obtain ⟨⟨e⟩, hadd⟩ := nonempty_iso h
  exact ⟨(hadd (-t) t).some ≪≫ eqToIso (congrArg ε (neg_add_cancel t)) ≪≫ e⟩

/-- Property, Lemma 4.1 of the source. The morphisms between two objects are those between their
tensor products with `ε t`. -/
theorem bijective_whiskerLeft (h : IsCentralRealization ε) (t : Z) (V W : C) :
    Function.Bijective fun f : V ⟶ W => (ε t).1 ◁ f := by
  obtain ⟨e⟩ := nonempty_neg_iso h t
  have := FurtherNotions.isEquivalence_tensorLeft ((Center.forget C).mapIso (β_ _ _ ≪≫ e))
    ((Center.forget C).mapIso e)
  exact ⟨(tensorLeft (ε t).1).map_injective, (tensorLeft (ε t).1).map_surjective⟩

/-- Property, Lemma 4.1 of the source. The objects `ε t` are simple when the unit object is, and the
tensor product of a simple object with `ε t` is simple. -/
theorem isSimple {k : Type*} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (h : IsCentralRealization ε) (t : Z) :
    (ModifiedTrace.IsSimple k (𝟙_ C) → ModifiedTrace.IsSimple k (ε t).1) ∧
      ∀ V, ModifiedTrace.IsSimple k V → ModifiedTrace.IsSimple k ((ε t).1 ⊗ V) := by
  obtain ⟨e⟩ := nonempty_neg_iso h t
  have h1 (V : C) (hV : ModifiedTrace.IsSimple k V) : ModifiedTrace.IsSimple k ((ε t).1 ⊗ V) :=
    hV.tensor_of_iso k ((Center.forget C).mapIso e) ((Center.forget C).mapIso (β_ _ _ ≪≫ e))
  exact ⟨fun h => (h1 _ h).of_iso (ρ_ _), h1⟩

/-- Property. The group acts freely on the isomorphism classes of the objects that are not zero. -/
theorem eq_of_iso (h : IsCentralRealization ε) {s t : Z} {V : C} (hV : ¬IsZero V)
    (e : Nonempty ((ε s).1 ⊗ V ≅ (ε t).1 ⊗ V)) : s = t := by
  obtain ⟨e⟩ := e
  obtain ⟨f⟩ := nonempty_neg_iso h t
  obtain ⟨g⟩ := (nonempty_iso h).2 (-t) s
  refine (neg_add_eq_zero.1 (by_contra fun hst => (h.isEmpty_iso (-t + s) hst V hV).false ?_)).symm
  exact whiskerRightIso ((Center.forget C).mapIso g.symm) V ≪≫ α_ (ε (-t)).1 (ε s).1 V ≪≫
    whiskerLeftIso (ε (-t)).1 e ≪≫ (α_ (ε (-t)).1 (ε t).1 V).symm ≪≫
      whiskerRightIso ((Center.forget C).mapIso f) V ≪≫ λ_ V

/-- Property. In a category with finite direct sums, in which the unit object is not zero, a group
with a free realisation is torsion-free: for `t` of finite order, tensoring with `ε t` permutes the
summands of the direct sum of the `ε (i t)`. -/
theorem eq_zero_of_isOfFinAddOrder {Z : Type} [AddCommGroup Z] {ε : Z → Center C} [Preadditive C]
    [MonoidalPreadditive C] [HasFiniteBiproducts C] (h : IsCentralRealization ε)
    (h1 : ¬IsZero (𝟙_ C)) {t : Z} (ht : IsOfFinAddOrder t) : t = 0 := by
  have : Finite (AddSubgroup.zmultiples t) := ht.finite_zmultiples
  have := Fintype.ofFinite (AddSubgroup.zmultiples t)
  obtain ⟨⟨e⟩, hadd⟩ := nonempty_iso h
  by_contra ht0
  refine (h.isEmpty_iso t ht0 (⨁ fun s : AddSubgroup.zmultiples t => (ε s).1) fun hW => ?_).false
    (leftDistributor _ _ ≪≫ biproduct.whiskerEquiv
      (Equiv.addLeft (⟨t, AddSubgroup.mem_zmultiples t⟩ : AddSubgroup.zmultiples t))
      fun s => (Center.forget C).mapIso (hadd t s).some.symm)
  exact h1 (.of_iso (.of_mono (biproduct.ι (fun s : AddSubgroup.zmultiples t => (ε s).1) 0) hW)
    ((Center.forget C).mapIso e.symm))

/-- Example and non-example. The unit object realises the trivial group alone. -/
theorem isCentralRealization_unit_iff {V : C} (hV : ¬IsZero V) :
    (IsCentralRealization fun _ : Z => 𝟙_ (Center C)) ↔ Subsingleton Z :=
  ⟨fun h => ⟨fun _ _ => eq_of_iso h hV ⟨Iso.refl _⟩⟩, fun _ => isCentralRealization_unit C Z⟩

end General

/-! ### Lines -/

section Lines

open FurtherTheory.IntegerLines FurtherNotions

/-- Example and non-example. In the centre of the category of lines indexed by the integers, with
the pivotal character `n ↦ a ^ n`, the lines of the pairs `p t` of a degree and the value of a
character at `1` are a free realisation exactly when `p` is a homomorphism, none of them but that of
`0` has the degree `0`, and their dimensions and twists are trivial. -/
theorem isCentralRealization_line_iff {Z : Type*} [AddCommGroup Z] (a : ℚˣ) (p : Z → ℤ × ℚˣ) :
    (letI := pivotal a
     IsCentralRealization fun t => centralLine (p t)) ↔
      (∀ s t, p (s + t) = ((p s).1 + (p t).1, (p s).2 * (p t).2)) ∧ (∀ t, (p t).1 = 0 → t = 0) ∧
        (∀ t, a ^ (p t).1 = 1) ∧ ∀ t, (p t).2 ^ (p t).1 = 1 := by
  let _ := pivotal a
  refine ⟨fun h => ?_, fun ⟨hp, h0, ha, hx⟩ => isCentralRealization_centralLine hp h0 ha hx⟩
  have hdim (t : Z) : a ^ (p t).1 = 1 := Units.ext (by
    simpa using (scalar_dim_centralLine a (p t)).symm.trans (congrArg Pointed.scalar (h.dim_eq t)))
  have hzero : ¬IsZero (line 0) := fun h =>
    zero_ne_one (congrArg Pointed.scalar (h.eq_of_src (Pointed.ofScalar 0 rfl) (𝟙 _)))
  refine ⟨fun s t => ?_, fun t ht => by_contra fun ht0 =>
    (h.isEmpty_iso t ht0 (line 0) hzero).false (Pointed.isoOfUnit 1 ?_), hdim, fun t =>
      Units.ext ?_⟩
  · have h1 := nonempty_centralLine_iso_tensor_iff.1 (((nonempty_iso h).2 s t).map Iso.symm)
    exact Prod.ext h1.1 h1.2
  · exact (congrArg (· + 0) ht).trans (add_zero 0)
  · have h1 := (scalar_twist_centralLine a (p t)).symm.trans
      (congrArg Pointed.scalar (h.twist_eq t))
    rwa [← Units.val_zpow_eq_zpow_val, hdim, Units.val_one, mul_one] at h1

end Lines

/-! ### Weight modules -/

section WeightModules

open QuantumGroup.UnrolledSl2

/-- Example. The source's free realisation: the one-dimensional weight modules `ε t` of the unrolled
quantum group of `sl(2)` at `q = exp (π i / r)`, on which `H` acts by `2 r t`, realise the integers.
They translate the simple modules: `ε t ⊗ V_α` is `V_(α + 2 r t)`. -/
theorem isCentralRealization_weightModule (r : ℕ) [NeZero r] :
    (IsCentralRealization fun t : ℤ =>
      (Center.ofBraided (WeightModuleB r)).obj (oneDimModule r (2 * t))) ∧
      ∀ (t : ℤ) (α : ℂ),
        Nonempty (oneDimModule r (2 * t) ⊗ typicalModule r α ≅ typicalModule r (α + 2 * r * t)) :=
  ⟨FurtherNotions.UnrolledSl2.isCentralRealization_oneDimModule, fun t α =>
    WeightModuleB.nonempty_oneDimModule_tensor_typicalModule_iso α (2 * t) (by push_cast; ring)⟩

end WeightModules

end

end RelativeModular.CentralRealizationSanity
