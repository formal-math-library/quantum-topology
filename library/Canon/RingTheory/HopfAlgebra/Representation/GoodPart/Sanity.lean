import Canon.RingTheory.HopfAlgebra.Representation.GoodPart
import Canon.Hopf.Ribbon
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.RMatrixExamples
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

universe u v

open CategoryTheory

noncomputable section

namespace HopfAlgebra

section General

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

/-- A representation isomorphic to one on a subsingleton space is on a subsingleton space. -/
theorem FDRep.subsingleton_of_iso {X Y : FDRep k U} (e : X ≅ Y) [Subsingleton Y] :
    Subsingleton X :=
  ⟨fun v w => by
    have h (x : X) : e.inv.toLinearMap (e.hom.toLinearMap x) = x :=
      LinearMap.congr_fun (congrArg FDRep.Hom.toLinearMap e.hom_inv_id) x
    rw [← h v, ← h w, Subsingleton.elim (e.hom.toLinearMap v) (e.hom.toLinearMap w)]⟩

/-- Two representations on subsingleton spaces are isomorphic. -/
def FDRep.isoOfSubsingleton (X Y : FDRep k U) [Subsingleton X] [Subsingleton Y] : X ≅ Y where
  hom := FDRep.Hom.mk 0 fun _ => LinearMap.ext fun _ => Subsingleton.elim _ _
  inv := FDRep.Hom.mk 0 fun _ => LinearMap.ext fun _ => Subsingleton.elim _ _
  hom_inv_id := FDRep.Hom.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
  inv_hom_id := FDRep.Hom.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)

/-- Every representative of `0 ∈ R(U)` is on a subsingleton space. -/
theorem FDRep.subsingleton_of_toSkeleton_eq_zero {X : FDRep k U}
    (h : @Eq (Hopf.RepSemiring.Carrier k U) (FDRep.classOf X) 0) : Subsingleton X := by
  have : Subsingleton (FDRep.trivial (k := k) (U := U) PUnit) :=
    inferInstanceAs (Subsingleton PUnit)
  obtain ⟨e⟩ := (FDRep.classOf_eq_classOf_iff (X := X) (Y := FDRep.trivial PUnit)).1 h
  exact FDRep.subsingleton_of_iso e

/-- The quantum trace of an endomorphism of a zero representation vanishes. -/
theorem FDRep.quantumTrace_eq_zero_of_subsingleton (g : PivotalElement k U) {X : FDRep k U}
    [Subsingleton X] (f : X ⟶ X) : FDRep.quantumTrace g f = 0 := by
  rw [FDRep.quantumTrace,
    (LinearMap.ext fun _ => Subsingleton.elim _ _ : X.ρ g.val ∘ₗ f.toLinearMap = 0), map_zero]

/-- The quantum dimension is an invariant of the isomorphism class. -/
theorem FDRep.quantumDimension_eq_of_iso (g : PivotalElement k U) {X Y : FDRep k U} (e : X ≅ Y) :
    FDRep.quantumTrace g (𝟙 X) = FDRep.quantumTrace g (𝟙 Y) := by
  have h₁ : e.inv.toLinearMap ∘ₗ e.hom.toLinearMap = LinearMap.id :=
    congrArg FDRep.Hom.toLinearMap e.hom_inv_id
  have h₂ : e.hom.toLinearMap ∘ₗ e.inv.toLinearMap = LinearMap.id :=
    congrArg FDRep.Hom.toLinearMap e.inv_hom_id
  have h : X.ρ g.val = e.inv.toLinearMap ∘ₗ Y.ρ g.val ∘ₗ e.hom.toLinearMap := by
    rw [← e.hom.comm g.val, ← LinearMap.comp_assoc, h₁, LinearMap.id_comp]
  show LinearMap.trace k X (X.ρ g.val ∘ₗ LinearMap.id) =
    LinearMap.trace k Y (Y.ρ g.val ∘ₗ LinearMap.id)
  rw [LinearMap.comp_id, LinearMap.comp_id, h, LinearMap.trace_comp_comm', LinearMap.comp_assoc,
    h₂, LinearMap.comp_id]

/-- Degenerate case: the zero representation is bad (its only endomorphism has `trq = 0`). -/
theorem RepresentationSemiring.zero_mem_badPart (g : PivotalElement k U)
    {R : Set (Hopf.RepSemiring.Carrier k U)} (h : 0 ∈ R) : 0 ∈ RepresentationSemiring.badPart g R :=
  ⟨h, fun _ hX f => by
    have := FDRep.subsingleton_of_toSkeleton_eq_zero hX
    exact FDRep.quantumTrace_eq_zero_of_subsingleton g f⟩

/-- `RB ⊆ R`: the zero class, though bad, is not in the bad part of `∅`. -/
theorem RepresentationSemiring.zero_not_mem_badPart_empty (g : PivotalElement k U) :
    (0 : Hopf.RepSemiring.Carrier k U) ∉ RepresentationSemiring.badPart g ∅ := fun h => h.1

/-- The trace of `X` in `X` is all of `X`: the identity exhibits every vector of `X` in it. -/
theorem FDRep.finrank_traceComponent_self (X : FDRep k U) :
    Module.finrank k (FDRep.traceComponent X X) = Module.finrank k X := by
  have h : FDRep.rangeSup (fun _ : Unit => X) X = ⊤ :=
    Submodule.eq_top_iff'.2 fun v =>
      Submodule.mem_iSup_of_mem ⟨(), 𝟙 X⟩ (LinearMap.mem_range.2 ⟨v, rfl⟩)
  show Module.finrank k (FDRep.rangeSup (fun _ : Unit => X) X) = _
  rw [h, finrank_top]

/-- The trace good part relative to `R = ∅` is `0`. -/
theorem FDRep.finrank_traceGoodPart_empty (g : PivotalElement k U) (X : FDRep k U) :
    Module.finrank k (FDRep.traceGoodPart g ∅ X) = 0 := by
  show Module.finrank k (FDRep.rangeSup _ X) = 0
  rw [Submodule.finrank_eq_zero]
  exact iSup_eq_bot.2 fun p => (p.1.2.2 : False).elim

/-- `traceComponentMap a (𝟙 X)` is the identity of the trace of `a` in `X`. -/
theorem FDRep.traceComponentMap_id (a X : FDRep k U) :
    FDRep.traceComponentMap a (𝟙 X) = 𝟙 (FDRep.traceComponent a X) :=
  FDRep.Hom.ext (LinearMap.ext fun _ => Subtype.ext rfl)

/-- Exclusion: the trace of `a` in `X` is `0` when every morphism `a ⟶ X` is zero. -/
theorem FDRep.finrank_traceComponent_eq_zero {a X : FDRep k U}
    (h : ∀ φ : a ⟶ X, φ.toLinearMap = 0) :
    Module.finrank k (FDRep.traceComponent a X) = 0 := by
  show Module.finrank k (FDRep.rangeSup (fun _ : Unit => a) X) = 0
  rw [Submodule.finrank_eq_zero]
  refine iSup_eq_bot.2 fun p => ?_
  rw [h p.2]
  exact LinearMap.range_zero

/-- The restriction square `ι_Y ∘ f|_{rangeSup Z X} = f ∘ ι_X`. -/
theorem FDRep.rangeSupMap_comp_rangeSupι {ι : Type*} (Z : ι → FDRep k U) {X Y : FDRep k U}
    (f : X ⟶ Y) :
    FDRep.rangeSupMap Z f ≫ FDRep.rangeSupι Z Y = FDRep.rangeSupι Z X ≫ f :=
  FDRep.Hom.ext (LinearMap.ext fun _ => rfl)

/-- `traceComponentMap a f` is the restriction of `f` to the trace of `a` in `X`:
`ι_Y ∘ traceComponentMap a f = f ∘ ι_X`. -/
theorem FDRep.traceComponentMap_comp_rangeSupι (a : FDRep k U) {X Y : FDRep k U} (f : X ⟶ Y) :
    FDRep.traceComponentMap a f ≫ FDRep.rangeSupι _ Y = FDRep.rangeSupι _ X ≫ f :=
  FDRep.rangeSupMap_comp_rangeSupι _ f

/-- `traceGoodPartMap g R f` is the restriction of `f` to the trace good part:
`ι_Y ∘ traceGoodPartMap g R f = f ∘ ι_X`. -/
theorem FDRep.traceGoodPartMap_comp_rangeSupι (g : PivotalElement k U)
    (R : Set (Hopf.RepSemiring.Carrier k U)) {X Y : FDRep k U} (f : X ⟶ Y) :
    FDRep.traceGoodPartMap g R f ≫ FDRep.rangeSupι _ Y = FDRep.rangeSupι _ X ≫ f :=
  FDRep.rangeSupMap_comp_rangeSupι _ f

/-- `traceGoodPartMap g R (f ≫ h) = traceGoodPartMap g R f ≫ traceGoodPartMap g R h`. -/
theorem FDRep.traceGoodPartMap_comp (g : PivotalElement k U) (R : Set (Hopf.RepSemiring.Carrier k U))
    {X Y Z : FDRep k U} (f : X ⟶ Y) (h : Y ⟶ Z) :
    FDRep.traceGoodPartMap g R (f ≫ h) =
      FDRep.traceGoodPartMap g R f ≫ FDRep.traceGoodPartMap g R h :=
  FDRep.Hom.ext (LinearMap.ext fun _ => Subtype.ext rfl)

end General

namespace GoodPartExample

/-- The group algebra `ℚ[t^{±1}]` of `ℤ`. -/
abbrev Lau : Type := MonoidAlgebra ℚ (Multiplicative ℤ)

/-- The generator `t`. -/
def tee : Lau := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1

/-- `t` is a pivotal element of the commutative Hopf algebra `ℚ[t^{±1}]` (`S² = id = Ad t`). -/
def pivotT : PivotalElement ℚ Lau where
  val := tee
  isGroupLikeElem := MonoidAlgebra.isGroupLikeElem_single_one _
  antipode_antipode x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add, add_mul]
    | single h c =>
      simp only [tee, MonoidAlgebra.antipode_single, MonoidAlgebra.single_mul_single, inv_inv,
        one_mul]
      congr 1
      · rw [mul_comm (Multiplicative.ofAdd 1) h, mul_inv_cancel_right]
      · exact (mul_one c).symm

/-- The rotation `J(x, y) = (-y, x)`. -/
def rotJ : Module.End ℚ (ℚ × ℚ) :=
  LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ - LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ

theorem rotJ_mul_rotJ : rotJ * rotJ = -1 := by
  ext <;> simp [rotJ]

theorem trace_rotJ : LinearMap.trace ℚ (ℚ × ℚ) rotJ = 0 := by
  unfold rotJ
  rw [map_sub, LinearMap.trace_comp_comm', LinearMap.trace_comp_comm' (LinearMap.snd ℚ ℚ ℚ),
    LinearMap.fst_comp_inr, LinearMap.snd_comp_inl, map_zero, sub_zero]

/-- `J` as a unit, `J⁻¹ = -J`. -/
def rotUnit : (Module.End ℚ (ℚ × ℚ))ˣ where
  val := rotJ
  inv := -rotJ
  val_inv := by ext <;> simp [rotJ]
  inv_val := by ext <;> simp [rotJ]

/-- The rotation representation `V = ℚ²`, `t ↦ J`. -/
def repV : FDRep ℚ Lau where
  carrier := ℚ × ℚ
  ρ := MonoidAlgebra.lift ℚ (Module.End ℚ (ℚ × ℚ)) (Multiplicative ℤ)
    ((Units.coeHom _).comp (zpowersHom _ rotUnit))

theorem repV_tee : repV.ρ tee = rotJ := by
  refine (MonoidAlgebra.lift_single ((Units.coeHom _).comp (zpowersHom _ rotUnit))
    (Multiplicative.ofAdd (1 : ℤ)) (1 : ℚ)).trans ?_
  simp [rotUnit]

/-- The endomorphism `ρ(t) = J` of `V`. -/
def repVEnd : repV ⟶ repV :=
  FDRep.Hom.mk (repV.ρ tee) fun a => by
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, mul_comm]

theorem quantumTrace_repVEnd : FDRep.quantumTrace pivotT repVEnd = -2 := by
  have h : (repV.ρ tee * repV.ρ tee : Module.End ℚ repV) = -1 := by
    rw [repV_tee]; exact rotJ_mul_rotJ
  show LinearMap.trace ℚ repV (repV.ρ tee * repV.ρ tee) = -2
  rw [h, map_neg, LinearMap.trace_one]
  show -((Module.finrank ℚ (ℚ × ℚ) : ℕ) : ℚ) = -2
  rw [Module.finrank_prod, Module.finrank_self]
  norm_num

theorem quantumDimension_repV : FDRep.quantumTrace pivotT (𝟙 repV) = 0 := by
  show LinearMap.trace ℚ repV (repV.ρ tee ∘ₗ LinearMap.id) = 0
  rw [LinearMap.comp_id, repV_tee]
  exact trace_rotJ

theorem toSkeleton_repV_ne_zero : @Ne (Hopf.RepSemiring.Carrier ℚ Lau) (FDRep.classOf repV) 0 := by
  intro h
  have := @Subsingleton.elim repV (FDRep.subsingleton_of_toSkeleton_eq_zero h) ((1, 0) : ℚ × ℚ) 0
  exact one_ne_zero (congrArg Prod.fst this)

theorem counit_tee : Bialgebra.counitAlgHom ℚ Lau tee = 1 :=
  (MonoidAlgebra.counit_single (R := ℚ) _ (1 : ℚ)).trans rfl

/-- The trivial representation `ℚ` is a good irreducible (`dimq = 1`). -/
theorem isGood_trivial : (FDRep.trivial (k := ℚ) (U := Lau) ℚ).IsGood pivotT := by
  refine ⟨?_, ?_⟩
  · let _ : Module Lau (FDRep.trivial (k := ℚ) (U := Lau) ℚ) :=
      Module.compHom _ (FDRep.trivial (k := ℚ) (U := Lau) ℚ).ρ.toRingHom
    rw [isSimpleModule_iff_toSpanSingleton_surjective]
    refine ⟨inferInstanceAs (Nontrivial ℚ), fun x hx y =>
      ⟨algebraMap ℚ Lau (@id ℚ y / @id ℚ x), ?_⟩⟩
    show (FDRep.trivial (k := ℚ) (U := Lau) ℚ).ρ (algebraMap ℚ Lau (@id ℚ y / @id ℚ x)) x = y
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    show @id ℚ y / @id ℚ x * @id ℚ x = @id ℚ y
    exact div_mul_cancel₀ _ (hx : @id ℚ x ≠ 0)
  · show LinearMap.trace ℚ ℚ ((Algebra.ofId ℚ (Module.End ℚ ℚ))
      (Bialgebra.counitAlgHom ℚ Lau tee) ∘ₗ LinearMap.id) ≠ 0
    rw [counit_tee, map_one, LinearMap.comp_id, LinearMap.trace_one, Module.finrank_self]
    exact one_ne_zero

end GoodPartExample

open GoodPartExample

/-- Non-instance: `V` has `dimq V = 0` but is not bad, since `trq J = -2`. -/
theorem RepresentationSemiring.repV_not_mem_badPart :
    (FDRep.classOf repV) ∉
      RepresentationSemiring.badPart pivotT {(FDRep.classOf repV)} :=
  fun h => by
    have := h.2 repV rfl repVEnd
    rw [quantumTrace_repVEnd] at this
    norm_num at this

/-- The trace good part of the good irreducible `X = 1` relative to `R = {1}` is all of `X`. -/
theorem FDRep.finrank_traceGoodPart_trivial :
    Module.finrank ℚ
      (FDRep.traceGoodPart pivotT {1} (FDRep.trivial (k := ℚ) (U := Lau) ℚ)) = 1 := by
  have h : FDRep.rangeSup (fun Z : {Z : FDRep ℚ Lau // Z.IsGood pivotT ∧
      (FDRep.classOf Z) ∈ ({1} : Set (Hopf.RepSemiring.Carrier ℚ Lau))} =>
      Z.1)
      (FDRep.trivial ℚ) = ⊤ :=
    Submodule.eq_top_iff'.2 fun v => Submodule.mem_iSup_of_mem
      ⟨⟨FDRep.trivial ℚ, isGood_trivial, Set.mem_singleton_iff.2 rfl⟩, 𝟙 _⟩
      (LinearMap.mem_range.2 ⟨v, rfl⟩)
  exact (LinearEquiv.ofTop _ h).finrank_eq.trans (Module.finrank_self ℚ)

/-- Non-instance for irreducibility: the trivial representation `ℚ²` has `dimq = 2 ≠ 0` but is not
good, since it is not simple (`U` acts by scalars, so `(1, 0)` does not generate `(0, 1)`). -/
theorem FDRep.not_isGood_trivial_prod :
    ¬ (FDRep.trivial (k := ℚ) (U := Lau) (ℚ × ℚ)).IsGood pivotT := by
  rintro ⟨hs, -⟩
  let _ : Module Lau (FDRep.trivial (k := ℚ) (U := Lau) (ℚ × ℚ)) :=
    Module.compHom _ (FDRep.trivial (k := ℚ) (U := Lau) (ℚ × ℚ)).ρ.toRingHom
  rw [isSimpleModule_iff_toSpanSingleton_surjective] at hs
  have h10 : (show FDRep.trivial (k := ℚ) (U := Lau) (ℚ × ℚ) from ((1 : ℚ), (0 : ℚ))) ≠ 0 :=
    fun h => one_ne_zero (congrArg Prod.fst h)
  obtain ⟨a, ha⟩ := hs.2 _ h10 (show FDRep.trivial (k := ℚ) (U := Lau) (ℚ × ℚ) from
    ((0 : ℚ), (1 : ℚ)))
  have h : (FDRep.trivial (k := ℚ) (U := Lau) (ℚ × ℚ)).ρ a ((1 : ℚ), (0 : ℚ)) =
      ((0 : ℚ), (1 : ℚ)) := ha
  have h2 := congrArg Prod.snd h
  change (algebraMap ℚ (Module.End ℚ (ℚ × ℚ)) (Bialgebra.counitAlgHom ℚ Lau a)
    ((1 : ℚ), (0 : ℚ))).2 = 1 at h2
  rw [Module.algebraMap_end_apply, Prod.smul_snd, smul_zero] at h2
  exact zero_ne_one h2

namespace GoodPartWitness

/-- `𝔽₂`. -/
abbrev K := ZMod 2

/-- The group algebra `𝔽₂[t^{±1}]` of `ℤ`. -/
abbrev A : Type := MonoidAlgebra K (Multiplicative ℤ)

/-- The generator `t`. -/
def tee : A := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1

/-- `t` is a pivotal element of `𝔽₂[t^{±1}]`. -/
def pivotT : PivotalElement K A where
  val := tee
  isGroupLikeElem := MonoidAlgebra.isGroupLikeElem_single_one _
  antipode_antipode x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add, add_mul]
    | single h c =>
      simp only [tee, MonoidAlgebra.antipode_single, MonoidAlgebra.single_mul_single, inv_inv,
        one_mul]
      congr 1
      · rw [mul_comm (Multiplicative.ofAdd 1) h, mul_inv_cancel_right]
      · exact (mul_one c).symm

/-- The Jordan block `J(x, y) = (x + y, y)`. -/
def jJ : Module.End K (K × K) := LinearMap.id + LinearMap.inl K K K ∘ₗ LinearMap.snd K K K

theorem jJ_apply (v : K × K) : jJ v = (v.1 + v.2, v.2) := by
  simp only [jJ, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
    LinearMap.inl_apply, LinearMap.snd_apply]
  exact Prod.ext rfl (add_zero v.2)

theorem jJ_mul : jJ * jJ = 1 := by
  refine LinearMap.ext fun v => ?_
  rw [Module.End.mul_apply, jJ_apply, jJ_apply, Module.End.one_apply]
  refine Prod.ext ?_ rfl
  show v.1 + v.2 + v.2 = v.1
  rw [add_assoc, ← two_mul, show (2 : K) = 0 from rfl, zero_mul, add_zero]

/-- `J` as a unit, `J⁻¹ = J`. -/
def uJ : (Module.End K (K × K))ˣ := ⟨jJ, jJ, jJ_mul, jJ_mul⟩

/-- `t ↦ J`. -/
def rhoX : A →ₐ[K] Module.End K (K × K) :=
  MonoidAlgebra.lift K (Module.End K (K × K)) (Multiplicative ℤ)
    ((Units.coeHom _).comp (zpowersHom _ uJ))

/-- The representation `X = 𝔽₂²`, `t ↦ J`. -/
def repX : FDRep K A where
  carrier := K × K
  ρ := rhoX

theorem rhoX_tee : rhoX tee = jJ := by
  refine (MonoidAlgebra.lift_single ((Units.coeHom _).comp (zpowersHom _ uJ))
    (Multiplicative.ofAdd (1 : ℤ)) (1 : K)).trans ?_
  simp [uJ]

theorem zpow_fix (n : ℤ) :
    ((uJ ^ n : (Module.End K (K × K))ˣ) : Module.End K (K × K)) (1, 0) = (1, 0) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, Module.End.mul_apply]
    show ((uJ ^ (n : ℤ) : (Module.End K (K × K))ˣ) : Module.End K (K × K)) (jJ (1, 0)) = _
    rw [jJ_apply]; simpa using ih
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, Module.End.mul_apply]
    show ((uJ ^ (-(n : ℤ)) : (Module.End K (K × K))ˣ) : Module.End K (K × K)) (jJ (1, 0)) = _
    rw [jJ_apply]; simpa using ih

theorem zpow_fix' (n : ℤ) (v : K) :
    ((uJ ^ n : (Module.End K (K × K))ˣ) : Module.End K (K × K)) (v, 0) = (v, 0) := by
  have h : ((v, 0) : K × K) = v • ((1, 0) : K × K) :=
    Prod.ext (mul_one v).symm (mul_zero v).symm
  rw [h, map_smul, zpow_fix]

theorem rhoX_apply (a : A) (v : K) :
    rhoX a (v, 0) = (Bialgebra.counitAlgHom K A a * v, 0) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply, zero_mul]; rfl
  | add x y hx hy =>
    rw [map_add, LinearMap.add_apply, hx, hy, map_add, add_mul]
    exact Prod.ext rfl (add_zero 0)
  | single h c =>
    have h1 : rhoX (MonoidAlgebra.single h c) =
        c • ((uJ ^ (Multiplicative.toAdd h) : (Module.End K (K × K))ˣ) :
          Module.End K (K × K)) :=
      MonoidAlgebra.lift_single _ _ _
    rw [h1, LinearMap.smul_apply, zpow_fix', Bialgebra.counitAlgHom_apply,
      MonoidAlgebra.counit_single]
    exact Prod.ext rfl (smul_zero c)

/-- The inclusion of the trivial line `k ↪ X`, `v ↦ (v, 0)`. -/
def incl : FDRep.trivial (k := K) (U := A) K ⟶ repX :=
  FDRep.Hom.mk (LinearMap.inl K K K) fun a => LinearMap.ext fun (v : K) => by
    show ((Bialgebra.counitAlgHom K A a * v : K), (0 : K)) = rhoX a ((v : K), (0 : K))
    rw [rhoX_apply]

theorem counit_tee : Bialgebra.counitAlgHom K A tee = 1 :=
  (MonoidAlgebra.counit_single (R := K) _ (1 : K)).trans rfl

/-- The trivial representation `𝔽₂` is a good irreducible (`dimq = 1`). -/
theorem isGood_trivial : (FDRep.trivial (k := K) (U := A) K).IsGood pivotT := by
  refine ⟨?_, ?_⟩
  · let _ : Module A (FDRep.trivial (k := K) (U := A) K) :=
      Module.compHom _ (FDRep.trivial (k := K) (U := A) K).ρ.toRingHom
    rw [isSimpleModule_iff_toSpanSingleton_surjective]
    refine ⟨inferInstanceAs (Nontrivial K), fun x hx y =>
      ⟨algebraMap K A (@id K y / @id K x), ?_⟩⟩
    show (FDRep.trivial (k := K) (U := A) K).ρ (algebraMap K A (@id K y / @id K x)) x = y
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
    show @id K y / @id K x * @id K x = @id K y
    exact div_mul_cancel₀ _ (hx : @id K x ≠ 0)
  · show LinearMap.trace K K ((Algebra.ofId K (Module.End K K))
      (Bialgebra.counitAlgHom K A tee) ∘ₗ LinearMap.id) ≠ 0
    rw [counit_tee, map_one, LinearMap.comp_id, LinearMap.trace_one, Module.finrank_self]
    exact one_ne_zero

/-- The good trivial line embeds in `X`, so the trace good part of `X` relative to `{1}` is
nonzero. -/
theorem finrank_traceGoodPart_ne_zero :
    Module.finrank K (FDRep.traceGoodPart pivotT {1} repX) ≠ 0 := by
  show Module.finrank K (FDRep.rangeSup _ repX) ≠ 0
  rw [Ne, Submodule.finrank_eq_zero]
  intro h
  have hm : (show repX from ((1 : K), (0 : K))) ∈
      FDRep.rangeSup (fun Z : {Z : FDRep K A // Z.IsGood pivotT ∧
        (FDRep.classOf Z) ∈ ({1} : Set (Hopf.RepSemiring.Carrier K A))} =>
        Z.1) repX :=
    Submodule.mem_iSup_of_mem ⟨⟨FDRep.trivial K, isGood_trivial, Set.mem_singleton_iff.2 rfl⟩,
      incl⟩ (LinearMap.mem_range.2 ⟨(show FDRep.trivial (k := K) (U := A) K from (1 : K)), rfl⟩)
  rw [h, Submodule.mem_bot] at hm
  exact one_ne_zero (congrArg Prod.fst hm)

/-- Every `φ` commuting with `J` has `tr (J ∘ φ) = 0` in characteristic 2. -/
theorem trace_jJ_comp (φ : Module.End K (K × K)) (hφ : φ ∘ₗ jJ = jJ ∘ₗ φ) :
    LinearMap.trace K (K × K) (jJ ∘ₗ φ) = 0 := by
  have e1 := LinearMap.congr_fun hφ (1, 0)
  have e2 := LinearMap.congr_fun hφ (0, 1)
  simp only [LinearMap.comp_apply, jJ_apply, add_zero, zero_add] at e1 e2
  rw [show ((1 : K), (1 : K)) = (1, 0) + (0, 1) from
    Prod.ext (add_zero 1).symm (zero_add 1).symm, map_add] at e2
  set a := (φ (1, 0)).1
  set c := (φ (1, 0)).2
  set b := (φ (0, 1)).1
  set d := (φ (0, 1)).2
  have hc : c = 0 := by
    have := congrArg Prod.fst e1
    linear_combination -this
  have had : d = a := by
    have := congrArg Prod.fst e2
    simp only [Prod.fst_add] at this
    linear_combination -this
  have key : jJ ∘ₗ φ =
      a • LinearMap.id + (b + a) • (LinearMap.inl K K K ∘ₗ LinearMap.snd K K K) := by
    refine LinearMap.prod_ext (LinearMap.ext_ring ?_) (LinearMap.ext_ring ?_)
    · simp only [LinearMap.comp_apply, LinearMap.inl_apply, jJ_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.id_apply, LinearMap.snd_apply]
      refine Prod.ext ?_ ?_
      · show a + c = a * 1 + (b + a) * 0
        rw [hc]; ring
      · show c = a * 0 + (b + a) * 0
        rw [hc]; ring
    · simp only [LinearMap.comp_apply, LinearMap.inr_apply, jJ_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.id_apply, LinearMap.snd_apply]
      refine Prod.ext ?_ ?_
      · show b + d = a * 0 + (b + a) * 1
        rw [had]; ring
      · show d = a * 1 + (b + a) * 0
        rw [had]; ring
  rw [key, map_add, map_smul, map_smul, LinearMap.trace_id, LinearMap.trace_comp_comm',
    LinearMap.snd_comp_inl, map_zero, smul_zero, add_zero, Module.finrank_prod,
    Module.finrank_self]
  show a * (2 : K) = 0
  rw [show (2 : K) = 0 from rfl, mul_zero]

/-- `X` is bad: every endomorphism `a + bN` has `trq = tr (J (a + bN)) = 2a = 0`. -/
theorem repX_mem_badPart : (FDRep.classOf repX) ∈
    RepresentationSemiring.badPart pivotT {(FDRep.classOf repX)} := by
  refine ⟨rfl, fun Y hY f => ?_⟩
  obtain ⟨e⟩ := (FDRep.classOf_eq_classOf_iff (X := Y) (Y := repX)).1 hY
  have h₁ : e.inv.toLinearMap ∘ₗ e.hom.toLinearMap = LinearMap.id :=
    congrArg FDRep.Hom.toLinearMap e.hom_inv_id
  have h : Y.ρ pivotT.val = e.inv.toLinearMap ∘ₗ repX.ρ pivotT.val ∘ₗ e.hom.toLinearMap := by
    rw [← e.hom.comm pivotT.val, ← LinearMap.comp_assoc, h₁, LinearMap.id_comp]
  let φ : repX ⟶ repX := e.inv ≫ f ≫ e.hom
  have hφ : φ.toLinearMap ∘ₗ jJ = jJ ∘ₗ φ.toLinearMap := by
    have := φ.comm tee
    rwa [show repX.ρ tee = jJ from rhoX_tee] at this
  show LinearMap.trace K Y (Y.ρ pivotT.val ∘ₗ f.toLinearMap) = 0
  rw [h, LinearMap.comp_assoc, LinearMap.trace_comp_comm']
  have : ((repX.ρ pivotT.val ∘ₗ e.hom.toLinearMap) ∘ₗ f.toLinearMap) ∘ₗ e.inv.toLinearMap =
      jJ ∘ₗ φ.toLinearMap := by
    rw [show repX.ρ pivotT.val = jJ from rhoX_tee]; rfl
  rw [this]
  exact trace_jJ_comp φ.toLinearMap hφ

end GoodPartWitness

/-- Divergence from (8.8): a bad representation (whose (8.8) good part is `0`) can have a nonzero
trace good part. Over `𝔽₂[t^{±1}]` with pivot `t`, `X = 𝔽₂²`, `t ↦ [[1,1],[0,1]]` is bad, and the
good trivial line embeds in it. So `traceGoodPart` realises `x_G` only when `Hom(a, x_B) = 0`. -/
theorem FDRep.exists_mem_badPart_finrank_traceGoodPart_ne_zero :
    ∃ (g : PivotalElement GoodPartWitness.K GoodPartWitness.A)
      (Y : FDRep GoodPartWitness.K GoodPartWitness.A),
      (FDRep.classOf Y) ∈
        RepresentationSemiring.badPart g
          {(FDRep.classOf Y)} ∧
      Module.finrank GoodPartWitness.K (FDRep.traceGoodPart g {1} Y) ≠ 0 :=
  ⟨GoodPartWitness.pivotT, GoodPartWitness.repX, GoodPartWitness.repX_mem_badPart,
    GoodPartWitness.finrank_traceGoodPart_ne_zero⟩

namespace GoodPartExample

/-- The vector `e₁ = (1, 0)` of the trace of `V` in `V` (the identity of `V` hits it). -/
def traceVecE1 : FDRep.traceComponent repV repV :=
  (⟨(show repV from ((1 : ℚ), (0 : ℚ))), Submodule.mem_iSup_of_mem ⟨(), 𝟙 repV⟩
    (LinearMap.mem_range.2 ⟨(show repV from ((1 : ℚ), (0 : ℚ))), rfl⟩)⟩ :
    FDRep.rangeSup (fun _ : Unit => repV) repV)

/-- The vector `e₂ = (0, 1)` of the trace of `V` in `V` (the identity of `V` hits it). -/
def traceVecE2 : FDRep.traceComponent repV repV :=
  (⟨(show repV from ((0 : ℚ), (1 : ℚ))), Submodule.mem_iSup_of_mem ⟨(), 𝟙 repV⟩
    (LinearMap.mem_range.2 ⟨(show repV from ((0 : ℚ), (1 : ℚ))), rfl⟩)⟩ :
    FDRep.rangeSup (fun _ : Unit => repV) repV)

/-- The inclusion `rangeSupι` of the trace of `V` in `V` sends `e₁` to `(1, 0)`, not to the zero
map's value `0`.
Catalogue: qt-def-trace-of-a-representation-in-a-representation. -/
theorem rangeSupι_traceVecE1 :
    (FDRep.rangeSupι (fun _ : Unit => repV) repV).toLinearMap traceVecE1 =
      (show repV from ((1 : ℚ), (0 : ℚ))) :=
  rfl

/-- The restriction `rangeSupMap` of `J : V ⟶ V` to the trace of `V` in `V` sends `e₁` to
`(0, 1)`: neither the zero map's value `0` nor the identity's value `(1, 0)`.
Catalogue: qt-def-trace-of-a-representation-in-a-representation. -/
theorem rangeSupMap_repVEnd_traceVecE1 :
    ((FDRep.rangeSupMap (fun _ : Unit => repV) repVEnd).toLinearMap traceVecE1).1 =
      (show repV from ((0 : ℚ), (1 : ℚ))) := by
  show repV.ρ tee ((1 : ℚ), (0 : ℚ)) = ((0 : ℚ), (1 : ℚ))
  rw [repV_tee]
  have e : ∀ v : ℚ × ℚ, rotJ v = (-v.2, v.1) := fun v => by ext <;> simp [rotJ]
  exact (e _).trans (by norm_num)

/-- The trace of `V` in `V` is all of `V` (`finrank = 2`, not the zero representation), and the
trace of the trivial representation `ℚ` in `V` is `0` (not all of `V`): `J` fixes no nonzero vector.
Catalogue: qt-def-trace-of-a-representation-in-a-representation. -/
theorem finrank_traceComponent_repV :
    Module.finrank ℚ (FDRep.traceComponent repV repV) = 2 ∧
      Module.finrank ℚ (FDRep.traceComponent (FDRep.trivial (k := ℚ) (U := Lau) ℚ) repV) = 0 := by
  refine ⟨?_, FDRep.finrank_traceComponent_eq_zero fun φ => ?_⟩
  · rw [FDRep.finrank_traceComponent_self]
    show Module.finrank ℚ (ℚ × ℚ) = 2
    rw [Module.finrank_prod, Module.finrank_self]
  · have h : rotJ (φ.toLinearMap (1 : ℚ)) = φ.toLinearMap (1 : ℚ) := by
      have := LinearMap.congr_fun (φ.comm tee) (1 : ℚ)
      rw [← repV_tee]
      refine this.symm.trans ?_
      show φ.toLinearMap ((Algebra.ofId ℚ (Module.End ℚ ℚ))
        (Bialgebra.counitAlgHom ℚ Lau tee) (1 : ℚ)) = _
      rw [counit_tee, map_one (Algebra.ofId ℚ (Module.End ℚ ℚ))]
      rfl
    have e : ∀ v : ℚ × ℚ, rotJ v = (-v.2, v.1) := fun v => by ext <;> simp [rotJ]
    have h' := (e _).symm.trans h
    have h1 : -(φ.toLinearMap (1 : ℚ)).2 = (φ.toLinearMap (1 : ℚ)).1 := congrArg Prod.fst h'
    have h2 : (φ.toLinearMap (1 : ℚ)).1 = (φ.toLinearMap (1 : ℚ)).2 := congrArg Prod.snd h'
    have ha : (φ.toLinearMap (1 : ℚ)).1 = 0 := by linarith
    have hb : (φ.toLinearMap (1 : ℚ)).2 = 0 := by linarith
    exact LinearMap.ext_ring (Prod.ext ha hb)

/-- The restriction `traceComponentMap` of `J : V ⟶ V` to the trace of `V` in `V` sends `e₂` to
`(-1, 0)`: neither the zero map's value `0` nor the identity's value `(0, 1)`.
Catalogue: qt-def-trace-of-a-representation-in-a-representation. -/
theorem traceComponentMap_repVEnd_traceVecE2 :
    ((FDRep.traceComponentMap repV repVEnd).toLinearMap traceVecE2).1 =
      (show repV from ((-1 : ℚ), (0 : ℚ))) := by
  show repV.ρ tee ((0 : ℚ), (1 : ℚ)) = ((-1 : ℚ), (0 : ℚ))
  rw [repV_tee]
  have e : ∀ v : ℚ × ℚ, rotJ v = (-v.2, v.1) := fun v => by ext <;> simp [rotJ]
  exact (e _).trans (by norm_num)

/-- Multiplication by `2` on the trivial representation `ℚ`. -/
def twoEnd : FDRep.trivial (k := ℚ) (U := Lau) ℚ ⟶ FDRep.trivial ℚ :=
  FDRep.Hom.mk ((2 : ℚ) • LinearMap.id) fun a => LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul]

/-- The vector `1` of the trace good part of the trivial representation `ℚ` relative to `{1}`. -/
def goodVecOne : FDRep.traceGoodPart pivotT {1} (FDRep.trivial (k := ℚ) (U := Lau) ℚ) :=
  (⟨(show FDRep.trivial (k := ℚ) (U := Lau) ℚ from (1 : ℚ)), Submodule.mem_iSup_of_mem
      ⟨⟨FDRep.trivial ℚ, isGood_trivial, Set.mem_singleton_iff.2 rfl⟩, 𝟙 _⟩
      (LinearMap.mem_range.2 ⟨(show FDRep.trivial (k := ℚ) (U := Lau) ℚ from (1 : ℚ)), rfl⟩)⟩ :
    FDRep.rangeSup (fun Z : {Z : FDRep ℚ Lau // Z.IsGood pivotT ∧
      (FDRep.classOf Z) ∈ ({1} : Set (Hopf.RepSemiring.Carrier ℚ Lau))} =>
      Z.1) (FDRep.trivial ℚ))

/-- The restriction `traceGoodPartMap` of multiplication by `2` on `ℚ` to its trace good part
relative to `{1}` sends `1` to `2`: neither the zero map's value `0` nor the identity's value `1`.
Catalogue: qt-def-trace-of-a-representation-in-a-representation. -/
theorem traceGoodPartMap_twoEnd_goodVecOne :
    ((FDRep.traceGoodPartMap pivotT {1} twoEnd).toLinearMap goodVecOne).1 =
      (show FDRep.trivial (k := ℚ) (U := Lau) ℚ from (2 : ℚ)) := by
  show ((2 : ℚ) • LinearMap.id : ℚ →ₗ[ℚ] ℚ) 1 = 2
  rw [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]

end GoodPartExample

/-- The bad part asks for the vanishing of the quantum trace of every endomorphism, not only of
the quantum dimension: there are a Hopf algebra with a pivotal element and a representation `X`
with `dimq X = 0` whose class is not in the bad part of `{[X]}` (the rotation representation of
`ℚ[t^{±1}]`, where `trq J = -2`). -/
theorem RepresentationSemiring.exists_quantumDimension_eq_zero_not_mem_badPart :
    ∃ (k U : Type) (_ : Field k) (_ : Ring U) (_ : HopfAlgebra k U) (g : PivotalElement k U)
      (X : FDRep k U), FDRep.quantumTrace g (𝟙 X) = 0 ∧
        (FDRep.classOf X) ∉
          RepresentationSemiring.badPart g {(FDRep.classOf X)} :=
  ⟨ℚ, Lau, inferInstance, inferInstance, inferInstance, pivotT, repV, quantumDimension_repV,
    RepresentationSemiring.repV_not_mem_badPart⟩

/-- The bad part of `R` is contained in `R`. -/
theorem RepresentationSemiring.badPart_subset {k : Type u} {U : Type v} [Field k] [Ring U]
    [HopfAlgebra k U] (g : PivotalElement k U) (R : Set (Hopf.RepSemiring.Carrier k U)) :
    RepresentationSemiring.badPart g R ⊆ R :=
  fun _ h => h.1

/-- The bad part of `R` is the part of `R` that is bad in all of `R(U)`. -/
theorem RepresentationSemiring.badPart_eq_inter_univ {k : Type u} {U : Type v} [Field k] [Ring U]
    [HopfAlgebra k U] (g : PivotalElement k U) (R : Set (Hopf.RepSemiring.Carrier k U)) :
    RepresentationSemiring.badPart g R = R ∩ RepresentationSemiring.badPart g Set.univ :=
  Set.ext fun _ => ⟨fun h => ⟨h.1, trivial, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- The quantum dimension of the trivial representation `k` is `1`: a pivotal element is
grouplike, so it acts on `k` by its counit `1`. -/
theorem FDRep.quantumDimension_trivial {k : Type u} {U : Type v} [Field k] [Ring U]
    [HopfAlgebra k U] (g : PivotalElement k U) :
    FDRep.quantumTrace g (𝟙 (FDRep.trivial (k := k) (U := U) k)) = 1 := by
  have h : (FDRep.trivial (k := k) (U := U) k).ρ g.val = 1 := by
    show (Algebra.ofId k (Module.End k k)) (Bialgebra.counitAlgHom k U g.val) = 1
    rw [Bialgebra.counitAlgHom_apply, g.isGroupLikeElem.counit_eq_one, map_one]
  show LinearMap.trace k (FDRep.trivial (k := k) (U := U) k)
    ((FDRep.trivial (k := k) (U := U) k).ρ g.val ∘ₗ LinearMap.id) = 1
  rw [LinearMap.comp_id, h, LinearMap.trace_one]
  show ((Module.finrank k k : ℕ) : k) = 1
  rw [Module.finrank_self, Nat.cast_one]

/-- The class `1` of the trivial representation is never bad: the identity of `k` has quantum
trace `dimq k = 1`. -/
theorem RepresentationSemiring.one_not_mem_badPart {k : Type u} {U : Type v} [Field k] [Ring U]
    [HopfAlgebra k U] (g : PivotalElement k U) (R : Set (Hopf.RepSemiring.Carrier k U)) :
    (1 : Hopf.RepSemiring.Carrier k U) ∉ RepresentationSemiring.badPart g R := fun h =>
  one_ne_zero ((FDRep.quantumDimension_trivial g).symm.trans (h.2 (FDRep.trivial k) rfl (𝟙 _)))


/-! ### The bad part of a ribbon Hopf algebra at `g = u v⁻¹`: Sweedler's Hopf algebra -/

/-- The pivotal element `g = u v⁻¹` of a ribbon Hopf algebra `(U, R, v)`, `u` the Drinfeld element
of `R`: the element at which the quantum trace of the source is taken. -/
def PivotalElement.ofRibbon {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]
    {R : TensorProduct k U U} {v : U} (hv : Hopf.IsRibbonElement k R v) : PivotalElement k U where
  val := Hopf.balancingElement k R v
  isGroupLikeElem := hv.isPivotalElem_balancingElement.isGroupLikeElem
  antipode_antipode := hv.isPivotalElem_balancingElement.antipode_antipode

namespace GoodPartRibbon

open Hopf

/-- Sweedler's Hopf algebra `H₄ = ⟨g, x | g² = 1, x² = 0, xg = -gx⟩` over `ℚ`. -/
abbrev H4 : Type := Sweedler ℚ

/-- `H₄` with the triangular structure `R₀` and ribbon element `1` is a ribbon Hopf algebra. -/
theorem isRibbonElement_one : IsRibbonElement ℚ (Sweedler.rMatrix (1 / 2 : ℚ) 0) (1 : H4) :=
  isRibbonElement_one_iff.mpr (Sweedler.isTriangular_rMatrix (by norm_num) 0)

/-- The pivotal element `u v⁻¹` of the ribbon Hopf algebra `H₄`. -/
def pivot : PivotalElement ℚ H4 := PivotalElement.ofRibbon isRibbonElement_one

/-- In `H₄` the element `u v⁻¹` is the group-like `g`, which is not `1`. -/
theorem pivot_val : pivot.val = Sweedler.g ∧ pivot.val ≠ 1 := by
  have h : pivot.val = Sweedler.g := by
    show balancingElement ℚ (Sweedler.rMatrix (1 / 2 : ℚ) 0) (1 : H4) = Sweedler.g
    rw [balancingElement_one, Sweedler.drinfeldElement_rMatrix (by norm_num) 0]
  exact ⟨h, h ▸ (Sweedler.one_ne_g one_ne_zero).symm⟩

/-- The action of `H₄` on `P = ℚ²` with basis `e, x e`: `g e = e`, `g (x e) = -x e`, `x (x e) = 0`
(the projective cover of the trivial representation). -/
def rhoP : H4 →ₐ[ℚ] Module.End ℚ (ℚ × ℚ) where
  toFun a := (a.coeffOne + a.coeffG) • (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ) +
    (a.coeffOne - a.coeffG) • (LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ) +
    (a.coeffX - a.coeffGX) • (LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ)
  map_one' := by
    refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;> simp
  map_mul' a b := by
    refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;> simp [Module.End.mul_apply] <;> ring
  map_zero' := by
    refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;> simp
  map_add' a b := by
    refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;> simp <;> ring
  commutes' r := by
    refine LinearMap.ext fun v => Prod.ext ?_ ?_ <;>
      simp [Algebra.algebraMap_eq_smul_one]

theorem rhoP_apply (a : H4) (v : ℚ × ℚ) : rhoP a v =
    ((a.coeffOne + a.coeffG) * v.1, (a.coeffOne - a.coeffG) * v.2 + (a.coeffX - a.coeffGX) * v.1) := by
  refine Prod.ext ?_ ?_ <;> simp [rhoP]

/-- The representation `P` of `H₄`. -/
def repP : FDRep ℚ H4 where
  carrier := ℚ × ℚ
  ρ := rhoP

/-- Every endomorphism of `ℚ²` that commutes with the actions of `g` and `x` is a scalar: it
commutes with `g`, so it is diagonal, and with `x`, so its two diagonal entries agree. -/
theorem end_eq_smul (L : Module.End ℚ (ℚ × ℚ))
    (hg : L ∘ₗ rhoP Sweedler.g = rhoP Sweedler.g ∘ₗ L)
    (hx : L ∘ₗ rhoP Sweedler.x = rhoP Sweedler.x ∘ₗ L) :
    L = (L ((1, 0) : ℚ × ℚ)).1 • LinearMap.id := by
  have h1 := LinearMap.congr_fun hg ((1, 0) : ℚ × ℚ)
  have h2 := LinearMap.congr_fun hg ((0, 1) : ℚ × ℚ)
  have h3 := LinearMap.congr_fun hx ((1, 0) : ℚ × ℚ)
  simp only [LinearMap.comp_apply, rhoP_apply, Sweedler.g_coeffOne, Sweedler.g_coeffG,
    Sweedler.g_coeffX, Sweedler.g_coeffGX, Sweedler.x_coeffOne, Sweedler.x_coeffG,
    Sweedler.x_coeffX, Sweedler.x_coeffGX, zero_add, add_zero, one_mul, mul_one, mul_zero,
    zero_mul, sub_zero, zero_sub, neg_mul, sub_self] at h1 h2 h3
  have e1 : (L ((1, 0) : ℚ × ℚ)).2 = 0 := by
    have := congrArg Prod.snd h1
    simp only at this
    linarith
  have e2 : (L ((0, 1) : ℚ × ℚ)).1 = 0 := by
    have h2' : L ((0, -1) : ℚ × ℚ) = -L ((0, 1) : ℚ × ℚ) := by
      rw [← map_neg, Prod.neg_mk, neg_zero]
    have := congrArg Prod.fst h2
    rw [h2'] at this
    simp only [Prod.fst_neg] at this
    linarith
  have e3 : (L ((0, 1) : ℚ × ℚ)).2 = (L ((1, 0) : ℚ × ℚ)).1 := by
    have := congrArg Prod.snd h3
    simpa using this
  refine LinearMap.ext fun v => ?_
  have hv : v = v.1 • ((1, 0) : ℚ × ℚ) + v.2 • ((0, 1) : ℚ × ℚ) := by
    ext <;> simp
  rw [hv, map_add, map_smul, map_smul]
  refine Prod.ext ?_ ?_
  · simp [e2]; ring
  · simp [e1, e3]; ring

theorem trace_rhoP_g : LinearMap.trace ℚ (ℚ × ℚ) (rhoP Sweedler.g) = 0 := by
  have h : rhoP Sweedler.g = LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ -
      LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ := by
    refine LinearMap.ext fun v => ?_
    rw [rhoP_apply]
    refine Prod.ext ?_ ?_ <;> simp
  rw [h, map_sub, LinearMap.trace_comp_comm', LinearMap.trace_comp_comm' (LinearMap.snd ℚ ℚ ℚ),
    LinearMap.fst_comp_inl, LinearMap.snd_comp_inr, sub_self]

/-- Every endomorphism of `P` has quantum trace zero at `g = u v⁻¹`: it is a scalar `a`, and
`trq (a) = a (1 - 1)`. -/
theorem quantumTrace_repP (φ : repP ⟶ repP) : FDRep.quantumTrace pivot φ = 0 := by
  have h := end_eq_smul φ.toLinearMap (φ.comm Sweedler.g) (φ.comm Sweedler.x)
  show LinearMap.trace ℚ (ℚ × ℚ) (rhoP pivot.val ∘ₗ φ.toLinearMap) = 0
  rw [pivot_val.1, h, LinearMap.comp_smul, LinearMap.comp_id, map_smul, trace_rhoP_g, smul_zero]

/-- `P` is a nonzero bad representation of the ribbon Hopf algebra `H₄`: its class lies in the bad
part of `R(H₄)`, at the pivotal element `u v⁻¹ = g`. -/
theorem repP_mem_badPart : (FDRep.classOf repP) ∈
    RepresentationSemiring.badPart pivot Set.univ ∧
      @Ne (Hopf.RepSemiring.Carrier ℚ H4) (FDRep.classOf repP) 0 := by
  refine ⟨⟨trivial, fun Y hY f => ?_⟩, fun h => ?_⟩
  · obtain ⟨e⟩ := (FDRep.classOf_eq_classOf_iff (X := Y) (Y := repP)).1 hY
    have h₁ : e.inv.toLinearMap ∘ₗ e.hom.toLinearMap = LinearMap.id :=
      congrArg FDRep.Hom.toLinearMap e.hom_inv_id
    have h : Y.ρ pivot.val = e.inv.toLinearMap ∘ₗ repP.ρ pivot.val ∘ₗ e.hom.toLinearMap := by
      rw [← e.hom.comm pivot.val, ← LinearMap.comp_assoc, h₁, LinearMap.id_comp]
    show LinearMap.trace ℚ Y (Y.ρ pivot.val ∘ₗ f.toLinearMap) = 0
    rw [h, LinearMap.comp_assoc, LinearMap.trace_comp_comm']
    exact quantumTrace_repP (e.inv ≫ f ≫ e.hom)
  · have := @Subsingleton.elim repP (FDRep.subsingleton_of_toSkeleton_eq_zero h)
      ((1, 0) : ℚ × ℚ) 0
    exact one_ne_zero (congrArg Prod.fst this)

/-- The element `u v⁻¹` matters: the ordinary dimension of `P` is `2`, so with `1` in place of
`g` the identity of `P` would have trace `2 ≠ 0`. -/
theorem finrank_repP : Module.finrank ℚ repP = 2 := by
  show Module.finrank ℚ (ℚ × ℚ) = 2
  rw [Module.finrank_prod, Module.finrank_self]

/-- The sign representation of `H₄` on `ℚ`: `g` acts by `-1` and `x` by `0`. -/
def rhoS : H4 →ₐ[ℚ] Module.End ℚ ℚ where
  toFun a := (a.coeffOne - a.coeffG) • LinearMap.id
  map_one' := by
    refine LinearMap.ext fun v => ?_
    simp
  map_mul' a b := by
    refine LinearMap.ext fun v => ?_
    simp [Module.End.mul_apply]
    ring
  map_zero' := by
    refine LinearMap.ext fun v => ?_
    simp
  map_add' a b := by
    refine LinearMap.ext fun v => ?_
    simp
    ring
  commutes' r := by
    refine LinearMap.ext fun v => ?_
    simp [Algebra.algebraMap_eq_smul_one]

/-- The sign representation `ℚ_-` of `H₄`, a simple representation. -/
def repS : FDRep ℚ H4 where
  carrier := ℚ
  ρ := rhoS

/-- The quantum dimension of the sign representation at `g = u v⁻¹` is `-1`, not its ordinary
dimension `1`. -/
theorem quantumDimension_repS : FDRep.quantumTrace pivot (𝟙 repS) = -1 := by
  show LinearMap.trace ℚ ℚ (rhoS pivot.val ∘ₗ LinearMap.id) = -1
  have h : rhoS Sweedler.g = (-1 : ℚ) • LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    simp [rhoS]
  rw [pivot_val.1, LinearMap.comp_id, h, map_smul, LinearMap.trace_id, Module.finrank_self]
  norm_num

/-- The simple representation `ℚ_-` of the ribbon Hopf algebra `H₄` is not bad. -/
theorem repS_not_mem_badPart : (FDRep.classOf repS) ∉
    RepresentationSemiring.badPart pivot Set.univ := fun h => by
  have := h.2 repS rfl (𝟙 repS)
  rw [show FDRep.quantumTrace pivot (𝟙 repS) = -1 from quantumDimension_repS] at this
  norm_num at this

/-- The bad part of a ribbon Hopf algebra, at the element `g = u v⁻¹` of the source: Sweedler's
`H₄` with `R₀` and `v = 1` is a ribbon Hopf algebra, its element `u v⁻¹` is the group-like `g ≠ 1`,
the two-dimensional projective `P` is bad and not zero, and the simple `ℚ_-` is not bad. -/
theorem exists_isRibbonElement_mem_badPart :
    ∃ hv : IsRibbonElement ℚ (Sweedler.rMatrix (1 / 2 : ℚ) 0) (1 : H4),
      (PivotalElement.ofRibbon hv).val =
          drinfeldElement ℚ (Sweedler.rMatrix (1 / 2 : ℚ) 0) * Ring.inverse (1 : H4) ∧
        (PivotalElement.ofRibbon hv).val = Sweedler.g ∧ (Sweedler.g : H4) ≠ 1 ∧
        (FDRep.classOf repP) ∈
          RepresentationSemiring.badPart (PivotalElement.ofRibbon hv) Set.univ ∧
        @Ne (Hopf.RepSemiring.Carrier ℚ H4) (FDRep.classOf repP) 0 ∧
        (FDRep.classOf repS) ∉
          RepresentationSemiring.badPart (PivotalElement.ofRibbon hv) Set.univ :=
  ⟨isRibbonElement_one, rfl, pivot_val.1, pivot_val.1 ▸ pivot_val.2, repP_mem_badPart.1,
    repP_mem_badPart.2, repS_not_mem_badPart⟩

end GoodPartRibbon

/-! ### The bad part is closed under direct sums and direct summands -/

section Sum

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

/-- The inclusion `X ⟶ X ⊕ Y`. -/
def FDRep.prodInl (X Y : FDRep k U) : X ⟶ X.prod Y :=
  FDRep.Hom.mk (LinearMap.inl k X Y) fun a => LinearMap.ext fun _ =>
    Prod.ext rfl (map_zero (Y.ρ a)).symm

/-- The inclusion `Y ⟶ X ⊕ Y`. -/
def FDRep.prodInr (X Y : FDRep k U) : Y ⟶ X.prod Y :=
  FDRep.Hom.mk (LinearMap.inr k X Y) fun a => LinearMap.ext fun _ =>
    Prod.ext (map_zero (X.ρ a)).symm rfl

/-- The projection `X ⊕ Y ⟶ X`. -/
def FDRep.prodFst (X Y : FDRep k U) : X.prod Y ⟶ X :=
  FDRep.Hom.mk (LinearMap.fst k X Y) fun _ => rfl

/-- The projection `X ⊕ Y ⟶ Y`. -/
def FDRep.prodSnd (X Y : FDRep k U) : X.prod Y ⟶ Y :=
  FDRep.Hom.mk (LinearMap.snd k X Y) fun _ => rfl

/-- The quantum trace does not change under conjugation with an isomorphism. -/
theorem FDRep.quantumTrace_conj (g : PivotalElement k U) {X Y : FDRep k U} (e : X ≅ Y)
    (f : X ⟶ X) : FDRep.quantumTrace g f = FDRep.quantumTrace g (e.inv ≫ f ≫ e.hom) := by
  have h₁ : e.inv.toLinearMap ∘ₗ e.hom.toLinearMap = LinearMap.id :=
    congrArg FDRep.Hom.toLinearMap e.hom_inv_id
  have h : X.ρ g.val = e.inv.toLinearMap ∘ₗ Y.ρ g.val ∘ₗ e.hom.toLinearMap := by
    rw [← e.hom.comm g.val, ← LinearMap.comp_assoc, h₁, LinearMap.id_comp]
  show LinearMap.trace k X (X.ρ g.val ∘ₗ f.toLinearMap) =
    LinearMap.trace k Y (Y.ρ g.val ∘ₗ (e.hom.toLinearMap ∘ₗ f.toLinearMap ∘ₗ e.inv.toLinearMap))
  rw [h, LinearMap.comp_assoc, LinearMap.trace_comp_comm']
  rfl

/-- The trace of a block-diagonal map composed with any endomorphism of `V × W` is the sum of the
traces over the two diagonal blocks. -/
theorem trace_prodMap_comp {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [Module.Finite k V] [Module.Finite k W] (a : Module.End k V)
    (b : Module.End k W) (F : Module.End k (V × W)) :
    LinearMap.trace k (V × W) (LinearMap.prodMap a b ∘ₗ F) =
      LinearMap.trace k V (a ∘ₗ (LinearMap.fst k V W ∘ₗ F ∘ₗ LinearMap.inl k V W)) +
        LinearMap.trace k W (b ∘ₗ (LinearMap.snd k V W ∘ₗ F ∘ₗ LinearMap.inr k V W)) := by
  have h1 : LinearMap.prodMap a b ∘ₗ F =
      LinearMap.inl k V W ∘ₗ (a ∘ₗ LinearMap.fst k V W ∘ₗ F) +
        LinearMap.inr k V W ∘ₗ (b ∘ₗ LinearMap.snd k V W ∘ₗ F) :=
    LinearMap.ext fun v => Prod.ext (by simp) (by simp)
  rw [h1, map_add, LinearMap.trace_comp_comm' _ (LinearMap.inl k V W),
    LinearMap.trace_comp_comm' _ (LinearMap.inr k V W)]
  rfl

/-- The quantum trace of an endomorphism of `X ⊕ Y` is the sum of the quantum traces of its two
diagonal blocks. -/
theorem FDRep.quantumTrace_prod (g : PivotalElement k U) {X Y : FDRep k U}
    (f : X.prod Y ⟶ X.prod Y) :
    FDRep.quantumTrace g f =
      FDRep.quantumTrace g (FDRep.prodInl X Y ≫ f ≫ FDRep.prodFst X Y) +
        FDRep.quantumTrace g (FDRep.prodInr X Y ≫ f ≫ FDRep.prodSnd X Y) :=
  trace_prodMap_comp (X.ρ g.val) (Y.ρ g.val) f.toLinearMap

/-- `R_B` is closed under sums that stay in `R` (so it is closed under sums when `R` is a
subsemiring): the quantum trace of an endomorphism of `X ⊕ Y` is the sum of those of its diagonal
blocks. -/
theorem RepresentationSemiring.add_mem_badPart (g : PivotalElement k U)
    (R : Set (Hopf.RepSemiring.Carrier k U)) {x y : Hopf.RepSemiring.Carrier k U}
    (hx : x ∈ RepresentationSemiring.badPart g R) (hy : y ∈ RepresentationSemiring.badPart g R)
    (hxy : x + y ∈ R) : x + y ∈ RepresentationSemiring.badPart g R := by
  obtain ⟨X, rfl⟩ := FDRep.exists_classOf_eq x
  obtain ⟨Y, rfl⟩ := FDRep.exists_classOf_eq y
  refine ⟨hxy, fun Z hZ f => ?_⟩
  obtain ⟨e⟩ := (FDRep.classOf_eq_classOf_iff (X := Z) (Y := X.prod Y)).1 hZ
  rw [FDRep.quantumTrace_conj g e f, FDRep.quantumTrace_prod, hx.2 X rfl, hy.2 Y rfl, add_zero]

/-- `R_B` is closed under direct summands that lie in `R`: an endomorphism `f` of `X` extends by
zero to `X ⊕ Y` with the same quantum trace. -/
theorem RepresentationSemiring.mem_badPart_of_add_mem (g : PivotalElement k U)
    (R : Set (Hopf.RepSemiring.Carrier k U)) {x y : Hopf.RepSemiring.Carrier k U} (hx : x ∈ R)
    (hxy : x + y ∈ RepresentationSemiring.badPart g R) :
    x ∈ RepresentationSemiring.badPart g R := by
  obtain ⟨X, rfl⟩ := FDRep.exists_classOf_eq x
  obtain ⟨Y, rfl⟩ := FDRep.exists_classOf_eq y
  refine ⟨hx, fun Z hZ f => ?_⟩
  obtain ⟨e⟩ := (FDRep.classOf_eq_classOf_iff (X := Z) (Y := X)).1 hZ
  have h := hxy.2 (X.prod Y) rfl (FDRep.prodFst X Y ≫ (e.inv ≫ f ≫ e.hom) ≫ FDRep.prodInl X Y)
  rw [FDRep.quantumTrace_prod] at h
  have h0 : FDRep.quantumTrace g (FDRep.prodInr X Y ≫
      (FDRep.prodFst X Y ≫ (e.inv ≫ f ≫ e.hom) ≫ FDRep.prodInl X Y) ≫ FDRep.prodSnd X Y) = 0 := by
    show LinearMap.trace k Y (Y.ρ g.val ∘ₗ _) = 0
    have : (FDRep.prodInr X Y ≫ (FDRep.prodFst X Y ≫ (e.inv ≫ f ≫ e.hom) ≫
        FDRep.prodInl X Y) ≫ FDRep.prodSnd X Y).toLinearMap = 0 :=
      LinearMap.ext fun v => by
        show ((e.inv ≫ f ≫ e.hom).toLinearMap (0 : X), (0 : Y)).2 = 0
        rfl
    rw [this, LinearMap.comp_zero, map_zero]
  have h1 : FDRep.prodInl X Y ≫ (FDRep.prodFst X Y ≫ (e.inv ≫ f ≫ e.hom) ≫
      FDRep.prodInl X Y) ≫ FDRep.prodFst X Y = e.inv ≫ f ≫ e.hom :=
    FDRep.Hom.ext (LinearMap.ext fun v => rfl)
  rw [h0, add_zero, h1] at h
  rw [FDRep.quantumTrace_conj g e f, h]

/-- For a subsemiring `R` of `R(U)` the bad part `R_B` is closed under addition. -/
theorem RepresentationSemiring.add_mem_badPart_of_add_mem (g : PivotalElement k U)
    (R : Set (Hopf.RepSemiring.Carrier k U)) (hR : ∀ a ∈ R, ∀ b ∈ R, a + b ∈ R) :
    ∀ a ∈ RepresentationSemiring.badPart g R, ∀ b ∈ RepresentationSemiring.badPart g R,
      a + b ∈ RepresentationSemiring.badPart g R :=
  fun _ ha _ hb => RepresentationSemiring.add_mem_badPart g R ha hb (hR _ ha.1 _ hb.1)

end Sum

end HopfAlgebra
