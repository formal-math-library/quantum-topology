import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.DrinfeldCenter.RankBound
import Canon.Lemmas.FurtherTheory.UnitaryDimension.Examples
import Canon.Lemmas.FSymbol.Invertible
import Canon.Lemmas.FusionMat.Dagger
import Canon.Lemmas.FusionMat.FibonacciRules
import Canon.Lemmas.TensorCat.IsingBraiding
import Canon.Lemmas.TensorCat.VecG.Pointed
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
import Canon.Lemmas.TensorCat.BosonOfFixed
import Canon.Lemmas.TensorCat.CentralAlgebra.Dimension
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.FaithfulOfFusion
import Canon.Lemmas.TensorCat.FPGauss.Deligne
import Canon.Lemmas.TensorCat.PointedBraided.Transport
import Canon.Lemmas.TensorCat.WittGroup.FermionSubcategories
import Canon.Lemmas.TensorCat.WittGroup.SuperProduct
import Canon.Lemmas.TensorCat.WittGroup.SuperizationSubcategories
import Canon.TensorCat.IsingBraided.Sanity
import Canon.TensorCat.SlightlyDegenerate
import Canon.TensorCat.SSimple
import Canon.TensorCat.SuperVec.Sanity

/-!
# Tests for s-simple braided s-categories

* Example: a product of the Fibonacci category with super vector spaces is s-simple; such a
  product exists.  In characteristic five there is one that is symmetric.
* Non-examples: super vector spaces over themselves, which are pointed; the semion category times
  super vector spaces, which is pointed too, though no s-subcategory lies in between; a product of
  an Ising category with super vector spaces, where the pointed objects form an s-subcategory
  strictly in between; two Fibonacci categories times super vector spaces, where no pointed
  s-subcategory lies in between, but one Fibonacci category times super vector spaces does; an Ising
  category with its fermion, whose image is not transparent.
* A braided linear functor from super vector spaces is fully faithful, so `sVec` sits inside
  every s-category.
* An s-simple category is degenerate; its Müger centre is the image of super vector spaces or
  everything.  When it is not everything the category is slightly degenerate, the odd line
  fixes no simple object and there is an even number of classes of simple objects.
-/

namespace TensorCat.SSimpleSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory FSymbol.Fibonacci

universe w v u

section Fibonacci

variable {k : Type} [Field k] [IsAlgClosed k] {d : Datum k}
  {P : Type u} [Category.{0} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P] [IsFusion k P]

/-- Example. The product of a Fibonacci category with super vector spaces, with these
embedded as the second factor, is s-simple. -/
theorem isSSimple_fib_prod_superVec {T : Fib d × (SuperVec k).1 ⥤ P} [T.Monoidal]
    (hT : IsDeligneProduct k T) (e : (SuperVec k).1 ⥤ P) [e.Braided] [e.Additive]
    [e.Linear k] (he : e ≅ Prod.sectR (𝟙_ (Fib d)) (SuperVec k).1 ⋙ T)
    (hm : e.essImage ≤ mugerCenter P) : IsSSimple k e := by
  have := Fib.isFusion d
  have : IsFusion k (SuperVec k).1 := VecG.isFusion
  have := IsLocallyFinite.hasFiniteBiproducts k (SuperVec k).1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := Fib d)
  have := IsMultitensor.monoidalLinear (k := k) (C := Fib d)
  let R := Fib.realization d
  have hg := Fib.realization_generates d
  have hτ : ¬ IsPointed (Fib d) := fun h =>
    R.not_isInvertible_X (s := 1) (t := 1) (u := 0) (u' := 1) (by decide) (by decide) (by decide)
      (h _ (R.simple hg 1))
  have hD : IsPointed (SuperVec k).1 := VecG.isPointed k _
  refine ⟨hm, hT.not_isPointed hτ, fun K hK hle => ?_⟩
  refine hT.eq_essImage_or_eq_top he hD (τ := R.X 1) (fun X hX => ?_) K hle
  obtain ⟨s, ⟨i⟩⟩ := R.exists_iso_of_simple hg X
  fin_cases s
  · exact Or.inl ⟨i.symm⟩
  · exact Or.inr ⟨i.symm⟩

end Fibonacci

/-- Example. There is an s-simple braided s-category: the Fibonacci category times super
vector spaces. -/
theorem exists_isSSimple :
    ∃ (P : Type 1) (_ : Category.{0} P) (_ : Preadditive P) (_ : Linear ℂ P)
      (_ : MonoidalCategory P) (_ : BraidedCategory P) (_ : IsFusion ℂ P)
      (e : (SuperVec ℂ).1 ⥤ P) (_ : e.Braided) (_ : e.Additive) (_ : e.Linear ℂ),
      e.Full ∧ e.Faithful ∧ IsSSimple ℂ e := by
  have := Fib.isFusion complexDatum
  obtain ⟨P, _, _, _, _, _, _, e, _, ha, hl, hf, hi, h, T, _, hT, -, ⟨he⟩⟩ :=
    exists_superization ℂ (Fib complexDatum) Fib.hasTrivialMugerCenter
  exact ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, e, inferInstance, ha, hl, hf, hi, isSSimple_fib_prod_superVec hT e he h.le⟩

open groupCohomology in
/-- Non-example. The product of the semion category with super vector spaces is more than `sVec`
and has no s-subcategory in between, but it is pointed, so it is not s-simple. -/
theorem exists_isPointed_not_isSSimple :
    ∃ (P : Type 1) (_ : Category.{0} P) (_ : Preadditive P) (_ : Linear ℂ P)
      (_ : MonoidalCategory P) (_ : BraidedCategory P) (_ : IsFusion ℂ P)
      (e : (SuperVec ℂ).1 ⥤ P) (_ : e.Braided) (_ : e.Additive) (_ : e.Linear ℂ),
      e.essImage ≤ mugerCenter P ∧ e.essImage ≠ ⊤ ∧
      (∀ K : ObjectProperty P, IsFusionSubcategory ℂ K → e.essImage ≤ K →
        K = e.essImage ∨ K = ⊤) ∧
      ¬ IsSSimple ℂ e := by
  let ξ : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have h2 : ξ ^ 2 = -1 := Units.ext (by simp [ξ])
  have h4 : ξ ^ (2 * 2) = 1 := by rw [pow_mul, h2, neg_one_sq]
  have ho : orderOf (ξ ^ 2) = 2 := orderOf_eq_prime (by rw [h2, neg_one_sq])
    fun h => by norm_num [h2] at h
  let ω := mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.cyclic ξ h4 h4)
  have hC : IsPointed (VecG ℂ ω) := VecG.isPointed ℂ ω
  have hD : IsPointed (SuperVec ℂ).1 := VecG.isPointed ℂ _
  have : IsFusion ℂ (SuperVec ℂ).1 := VecG.isFusion
  have := IsLocallyFinite.hasFiniteBiproducts ℂ (SuperVec ℂ).1
  have hx := VecG.isGroupOfSimples_single ℂ ω
  have h1 : Simple (𝟙_ (VecG ℂ ω)) := IsFusion.simple_unit ℂ _
  obtain ⟨P, _, _, _, _, _, _, e, _, _, _, -, -, h, T, _, hT, -, ⟨he⟩⟩ :=
    exists_superization ℂ (VecG ℂ ω) (VecG.hasTrivialMugerCenter
      ((cyclicBraid_radical_trivial_iff ξ h4).2 ho))
  have := IsLocallyFinite.hasKernels ℂ P
  refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, e, inferInstance, inferInstance, inferInstance, h.le, fun ht => ?_,
    fun K hK hle => ?_, fun hs => hs.2.1 fun Z hZ => ?_⟩
  · have hS := hx.simple (Multiplicative.ofAdd 1)
    have := hT.simple_obj hS (IsFusion.simple_unit ℂ (SuperVec ℂ).1)
    obtain ⟨Y, ⟨i⟩⟩ := (ht ▸ trivial : e.essImage (T.obj (VecG.single ℂ ω (.ofAdd 1), 𝟙_ _)))
    exact (hT.isEmpty_obj_iso_obj_unit ⟨fun j => absurd
      (hx.eq_of_iso (j ≪≫ (hx.unit_iso h1).some)) (by decide)⟩ (id_nonzero _) Y).false
      (i.symm ≪≫ he.app Y)
  · refine hT.eq_essImage_or_eq_top he hD (τ := VecG.single ℂ ω (.ofAdd 1)) (fun X hX => ?_) K hle
    obtain ⟨g, ⟨i⟩⟩ := hx.exists_iso X hX
    obtain rfl | rfl : g = 1 ∨ g = .ofAdd 1 := by clear i; revert g; decide
    · exact Or.inl ⟨i ≪≫ (hx.unit_iso h1).some.symm⟩
    · exact Or.inr ⟨i⟩
  · obtain ⟨X, Y, hX, hY, ⟨i⟩⟩ := hT.exists_iso_obj_of_simple Z
    obtain ⟨X', ⟨f⟩, ⟨f'⟩⟩ := (exists_exactPairing_isIso_iff X).1 (hC X hX)
    obtain ⟨Y', ⟨g⟩, ⟨g'⟩⟩ := (exists_exactPairing_isIso_iff Y).1 (hD Y hY)
    exact (IsInvertible.map T (IsInvertible.of_tensorIso (X := (X, Y)) (Y := (X', Y'))
      (f.prod g) (f'.prod g'))).of_iso i.symm

section General

variable {k : Type v} [Field k]

/-- Non-example. Super vector spaces over themselves are pointed, so not s-simple. -/
theorem not_isSSimple_superVec [IsFusion k (SuperVec k).1] :
    ¬ IsSSimple k (𝟭 (SuperVec k).1) := fun h => h.2.1 (VecG.isPointed k _)

variable [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- Non-example. The product of an Ising category with super vector spaces is not s-simple:
the pointed objects form a fusion subcategory strictly in between. -/
theorem not_isSSimple_ising_prod_superVec (hI : IsIsingBraided k C) {P : Type w}
    [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P] [BraidedCategory P]
    [IsFusion k P] {T : C × (SuperVec k).1 ⥤ P} [T.Monoidal] (hT : IsDeligneProduct k T)
    (e : (SuperVec k).1 ⥤ P) [e.Braided] [e.Additive] [e.Linear k]
    (he : e ≅ Prod.sectR (𝟙_ C) (SuperVec k).1 ⋙ T) : ¬ IsSSimple k e := by
  have : IsFusion k (SuperVec k).1 := VecG.isFusion
  obtain ⟨-, δ, X, hδ, -, hδ1, -, ⟨i⟩, -⟩ := IsingBraidedSanity.exists_fusion_rules hI
  have hD : IsPointed (SuperVec k).1 := VecG.isPointed k _
  obtain ⟨K, hK, hle, hne⟩ := hT.exists_isFusionSubcategory_between he hD
    hI.2 (IsInvertible.of_tensorIso i i) hδ1
  exact fun h => hne (h.2.2 K hK hle)

/-- An s-simple category into which super vector spaces embed is degenerate: the image of
the odd line is a transparent simple object other than the unit. -/
theorem not_hasTrivialMugerCenter_of_isSSimple {e : (SuperVec k).1 ⥤ C} [e.Braided]
    [e.Additive] [e.Linear k] [e.Full] [e.Faithful] (h : IsSSimple k e) :
    ¬ HasTrivialMugerCenter C := by
  intro hC
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  rw [hasTrivialMugerCenter_iff_forall_simple k] at hC
  obtain ⟨Z, hZ, hs, -, hne⟩ := exists_simple_obj_not_iso_unit e
  obtain ⟨i⟩ := hC Z hs (h.1 _ hZ)
  exact hne.false i

/-- Non-example. An Ising category with the super vector spaces spanned by its fermion is not
s-simple: the fermion is not transparent. -/
theorem not_isSSimple_ising [CharZero k] (hI : IsIsingBraided k C) (e : (SuperVec k).1 ⥤ C)
    [e.Braided] [e.Additive] [e.Linear k] [e.Full] [e.Faithful] : ¬ IsSSimple k e := fun h =>
  not_hasTrivialMugerCenter_of_isSSimple h (IsIsingBraided.hasTrivialMugerCenter k hI)

omit [IsAlgClosed k] in
/-- In an s-simple category the Müger centre is the image of super vector spaces or
everything. -/
theorem mugerCenter_eq_essImage_or_eq_top {e : (SuperVec k).1 ⥤ C} [e.Braided] [e.Additive]
    [e.Linear k] (h : IsSSimple k e) :
    mugerCenter C = e.essImage ∨ mugerCenter C = ⊤ := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  exact h.2.2 _ (IsThickMonoidal.isFusionSubcategory k _) h.1

omit [IsAlgClosed k] [IsFusion k C] in
/-- The odd line stays an object with braiding `-1` on itself under a braided linear functor. -/
theorem braiding_map_oddLine (e : (SuperVec k).1 ⥤ C) [e.Braided] [e.Additive] [e.Linear k] :
    (β_ (e.obj (SuperVecSanity.oddLine k)) (e.obj (SuperVecSanity.oddLine k))).hom =
      (-1 : k) • 𝟙 (e.obj (SuperVecSanity.oddLine k) ⊗ e.obj (SuperVecSanity.oddLine k)) :=
  map_braiding_self_eq_smul e (by rw [SuperVecSanity.braiding_oddLine, neg_one_smul])

/-- Property. A braided tensor functor from super vector spaces is necessarily injective: it is
fully faithful, so its image is a copy of `sVec`. -/
theorem full_and_faithful (h2 : (2 : k) ≠ 0) (e : (SuperVec k).1 ⥤ C) [e.Braided] [e.Additive]
    [e.Linear k] : e.Full ∧ e.Faithful := by
  have : IsFusion k (SuperVec k).1 := VecG.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  refine ⟨full_of_forall_hom_unit_eq_zero k e fun X hX f hf => ?_,
    faithful_of_isFusion k e (id_nonzero _)⟩
  rcases SuperVecSanity.nonempty_iso_unit_or_oddLine k X with h | ⟨⟨i⟩⟩
  · exact h
  exfalso
  let Z := e.obj (SuperVecSanity.oddLine k)
  have hZ : IsInvertible Z :=
    IsInvertible.map e (VecG.isPointed k _ _ (SuperVecSanity.simple_oddLine k))
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have := hZ.simple_tensor_left k (𝟙_ C)
  have : Simple Z := Simple.of_iso (ρ_ Z).symm
  let g : Z ⟶ 𝟙_ C := e.map i.inv ≫ f
  have hg : g ≠ 0 := fun h0 => hf (by
    rw [show f = e.map i.hom ≫ g by simp [g, ← Functor.map_comp_assoc], h0, comp_zero])
  have := IsLocallyFinite.hasKernels k C
  have := isIso_of_hom_simple hg
  have hu : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 _ := by
    simp [← unitors_equal]
  have hb : (β_ Z Z).hom = 𝟙 (Z ⊗ Z) := by
    rw [← cancel_mono (g ⊗ₘ g), ← BraidedCategory.braiding_naturality, hu]
    simp
  have hn := braiding_map_oddLine (C := C) e
  rw [hb, neg_one_smul, eq_neg_iff_add_eq_zero, ← two_smul k] at hn
  have := hZ.simple_tensor_left k Z
  exact id_nonzero (Z ⊗ Z) ((smul_eq_zero.1 hn).resolve_left h2)

/-- The remark after the definition, for a category that is not symmetric: it is slightly
degenerate. -/
theorem isSlightlyDegenerate_of_isSSimple (h2 : (2 : k) ≠ 0) {e : (SuperVec k).1 ⥤ C}
    [e.Braided] [e.Additive] [e.Linear k] (h : IsSSimple k e) (hne : mugerCenter C ≠ ⊤) :
    IsSlightlyDegenerate k C := by
  obtain ⟨_, _⟩ := full_and_faithful h2 e
  exact (isBraidedEquivalent_mugerCenter_of_essImage k e
    ((mugerCenter_eq_essImage_or_eq_top h).resolve_right hne).symm).symm

/-- In an s-simple category that is not symmetric the odd line fixes no simple object. -/
theorem isEmpty_oddLine_tensor_iso (h2 : (2 : k) ≠ 0) {e : (SuperVec k).1 ⥤ C} [e.Braided]
    [e.Additive] [e.Linear k] (h : IsSSimple k e) (X : C) [Simple X] :
    IsEmpty (e.obj (SuperVecSanity.oddLine k) ⊗ X ≅ X) := by
  refine ⟨fun i => ?_⟩
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  let Z := e.obj (SuperVecSanity.oddLine k)
  let t : Z ⊗ Z ≅ 𝟙_ C := Functor.Monoidal.μIso e _ _ ≪≫
    e.mapIso (SuperVecSanity.nonempty_oddLine_tensor_oddLine_iso_unit k).some ≪≫
      (Functor.Monoidal.εIso e).symm
  have hZ : IsInvertible Z := IsInvertible.of_tensorIso t t
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have := hZ.simple_tensor_left k (𝟙_ C)
  have : Simple Z := Simple.of_iso (ρ_ Z).symm
  have hc : mugerCenter C Z := h.1 _ (e.obj_mem_essImage _)
  have h1 := (braiding_self_eq_id_of_fixed k Z X t i ((mugerCenter_iff C).1 hc _)
    ((mugerCenter_iff C).1 hc X)).1
  rw [braiding_map_oddLine (C := C) e, neg_one_smul, neg_eq_iff_add_eq_zero, ← two_smul k] at h1
  have := hZ.simple_tensor_left k Z
  exact id_nonzero (Z ⊗ Z) ((smul_eq_zero.1 h1).resolve_left h2)

/-- So the number of classes of simple objects of an s-simple category is even. -/
theorem even_rank_of_isSSimple (h2 : (2 : k) ≠ 0) {e : (SuperVec k).1 ⥤ C} [e.Braided]
    [e.Additive] [e.Linear k] (h : IsSSimple k e) : Even (rank C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  let Z := e.obj (SuperVecSanity.oddLine k)
  let t : Z ⊗ Z ≅ 𝟙_ C := Functor.Monoidal.μIso e _ _ ≪≫
    e.mapIso (SuperVecSanity.nonempty_oddLine_tensor_oddLine_iso_unit k).some ≪≫
      (Functor.Monoidal.εIso e).symm
  have hs : ∀ a : SimpleClass C, Simple (Z ⊗ a.out) := fun a =>
    (IsInvertible.of_tensorIso t t).simple_tensor_left k _
  let g : SimpleClass C → SimpleClass C := fun a =>
    @SimpleClass.mk C _ _ (Z ⊗ a.out) (hs a)
  have hg : ∀ a, Nonempty ((g a).out ≅ Z ⊗ a.out) := fun a =>
    @SimpleClass.nonempty_out_mk_iso C _ _ _ (hs a)
  have h0 : ∑ _a : SimpleClass C, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun a _ => g a) (fun _ _ => by decide) (fun a _ _ hfix => ?_)
      (fun _ _ => Finset.mem_univ _) fun a _ => ?_
    · obtain ⟨j⟩ := hg a
      exact (isEmpty_oddLine_tensor_iso h2 h a.out).false (j.symm ≪≫ eqToIso (by rw [hfix]))
    · obtain ⟨i⟩ := hg (g a)
      obtain ⟨j⟩ := hg a
      exact SimpleClass.eq_of_nonempty_out_iso
        ⟨i ≪≫ whiskerLeftIso Z j ≪≫ (α_ Z Z a.out).symm ≪≫ whiskerRightIso t a.out ≪≫ λ_ _⟩
  rw [Finset.sum_const, nsmul_one, ZMod.natCast_eq_zero_iff_even] at h0
  rwa [rank, Nat.card_eq_fintype_card]

end General

/-- Example. The s-simple category `Fib ⊠ sVec` is slightly degenerate, so the hypothesis that
the Müger centre is not everything is met. -/
theorem exists_isSSimple_isSlightlyDegenerate :
    ∃ (P : Type 1) (_ : Category.{0} P) (_ : Preadditive P) (_ : Linear ℂ P)
      (_ : MonoidalCategory P) (_ : BraidedCategory P) (_ : IsFusion ℂ P)
      (e : (SuperVec ℂ).1 ⥤ P) (_ : e.Braided) (_ : e.Additive) (_ : e.Linear ℂ),
      IsSSimple ℂ e ∧ mugerCenter P ≠ ⊤ ∧ IsSlightlyDegenerate ℂ P := by
  have := Fib.isFusion complexDatum
  obtain ⟨P, _, _, _, _, _, _, e, _, ha, hl, hf, hi, h, T, _, hT, -, ⟨he⟩⟩ :=
    exists_superization ℂ (Fib complexDatum) Fib.hasTrivialMugerCenter
  have hs : IsSSimple ℂ e := isSSimple_fib_prod_superVec hT e he h.le
  have hne : mugerCenter P ≠ ⊤ := fun ht => hs.2.1 fun X hX => by
    have hX' : e.essImage X := by rw [h, ht]; exact trivial
    obtain ⟨V, ⟨i⟩⟩ := hX'
    have : IsFusion ℂ (SuperVec ℂ).1 := VecG.isFusion
    have : Simple (e.obj V) := Simple.of_iso i
    have := ha
    have := hl
    have := hf
    have := hi
    have : Simple V := simple_of_simple_map_of_full ℂ e V inferInstance
    have hV : IsInvertible V :=
      (show IsPointed (SuperVec ℂ).1 from VecG.isPointed ℂ _) V this
    exact (IsInvertible.map e hV).of_iso i
  exact ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, e, inferInstance, ha, hl, hs, hne,
    isSlightlyDegenerate_of_isSSimple two_ne_zero hs hne⟩

section TwoFibonacci

attribute [local instance] matCompletionLinear

open FrobeniusPerron in
/-- Non-example. The product of two Fibonacci categories with super vector spaces is not s-simple,
though it is not pointed, the image of `sVec` is its Müger centre and every invertible simple
object lies in it: one Fibonacci factor times `sVec` is an s-subcategory in between. -/
theorem exists_not_isSSimple_of_forall_isInvertible :
    ∃ (P : Type 1) (_ : Category.{0} P) (_ : Preadditive P) (_ : Linear ℂ P)
      (_ : MonoidalCategory P) (_ : BraidedCategory P) (_ : IsFusion ℂ P)
      (e : (SuperVec ℂ).1 ⥤ P) (_ : e.Braided) (_ : e.Additive) (_ : e.Linear ℂ),
      e.essImage = mugerCenter P ∧ ¬ IsPointed P ∧
      (∀ X : P, Simple X → IsInvertible X → e.essImage X) ∧ ¬ IsSSimple ℂ e := by
  have := Fib.isFusion complexDatum
  have : IsFusion ℂ (SuperVec ℂ).1 := VecG.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := Fib complexDatum)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := Fib complexDatum)
  let _ : RigidCategory (Fib complexDatum) := IsMultitensor.rigidCategory ℂ (Fib complexDatum)
  have := IsLocallyFinite.hasFiniteBiproducts ℂ (Fib complexDatum)
  let D := DeligneProduct ℂ (Fib complexDatum) (Fib complexDatum)
  let S : Fib complexDatum × Fib complexDatum ⥤ D := DeligneProduct.box ℂ _ _
  let _ : S.Monoidal := DeligneProduct.boxMonoidal ℂ _ _
  have hS : IsDeligneProduct ℂ S := DeligneProduct.isDeligneProduct_box ℂ _ _
  have hSb : IsProdBraided S := DeligneProduct.isProdBraided_box ℂ _ _
  have hD : IsFusion ℂ D := hS.isFusion
  let _ : RigidCategory D := IsMultitensor.rigidCategory ℂ D
  have hDM : HasTrivialMugerCenter D := hasTrivialMugerCenter_of_isDeligneProduct hS hSb
    Fib.hasTrivialMugerCenter Fib.hasTrivialMugerCenter
  obtain ⟨P, _, _, _, _, _, _, e, _, ha, hl, hf, hi, h, T, _, hT, hTb, ⟨he⟩⟩ :=
    exists_superization ℂ D hDM
  have := IsLocallyFinite.hasKernels ℂ P
  have := IsLocallyFinite.hasKernels ℂ D
  let τ : Fib complexDatum := Fib.obj complexDatum 1
  have hg := Fib.realization_generates complexDatum
  have hτ : Simple τ := (Fib.realization complexDatum).simple hg 1
  have hφ : FPdim τ = Real.goldenRatio := FurtherTheory.UnitaryDim.FPdim_fib_one
  have h1φ := Real.one_lt_goldenRatio
  have h1 : Simple (𝟙_ (Fib complexDatum)) := IsFusion.simple_unit ℂ _
  have h1' : Simple (𝟙_ (SuperVec ℂ).1) := IsFusion.simple_unit ℂ _
  have hFib : ∀ A : Fib complexDatum, Simple A →
      Nonempty (A ≅ 𝟙_ _) ∧ FPdim A = 1 ∨ FPdim A = Real.goldenRatio := by
    intro A hA
    obtain ⟨s, ⟨i⟩⟩ := (Fib.realization complexDatum).exists_iso_of_simple hg A
    fin_cases s
    · exact Or.inl ⟨⟨i.symm⟩, (FPdim_eq_of_iso i).symm.trans (FPdim_unit ℂ)⟩
    · exact Or.inr ((FPdim_eq_of_iso i).symm.trans hφ)
  have hne : ∀ A : D, Simple A → FPdim A ≠ 1 → ¬ e.essImage (T.obj (A, 𝟙_ _)) := by
    rintro A hA hA1 ⟨Y, ⟨i⟩⟩
    have := hT.simple_obj hA h1'
    exact (hT.isEmpty_obj_iso_obj_unit ⟨fun j => hA1 ((FPdim_eq_of_iso j).trans (FPdim_unit ℂ))⟩
      (id_nonzero _) Y).false (i.symm ≪≫ he.app Y)
  have hl1 : FPdim (S.obj (τ, 𝟙_ _)) = Real.goldenRatio := by
    rw [hS.FPdim_map_prod, hφ, FPdim_unit ℂ, mul_one]
  have hr1 : FPdim (S.obj (𝟙_ _, τ)) = Real.goldenRatio := by
    rw [hS.FPdim_map_prod, hφ, FPdim_unit ℂ, one_mul]
  refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, e, inferInstance, ha, hl, h, ?_, fun X hX hXi => ?_, fun hs => ?_⟩
  · refine hT.not_isPointed (hS.not_isPointed fun hp => ?_)
    exact h1φ.ne' (hφ.symm.trans ((isInvertible_iff_FPdim_eq_one ℂ τ).1 (hp τ hτ)))
  · obtain ⟨A, B, hA, hB, ⟨i⟩⟩ := hT.exists_iso_obj_of_simple X
    obtain ⟨A₁, A₂, hA₁, hA₂, ⟨j⟩⟩ := hS.exists_iso_obj_of_simple A
    have hX1 := (isInvertible_iff_FPdim_eq_one ℂ X).1 hXi
    have hB1 := (isInvertible_iff_FPdim_eq_one ℂ B).1 (VecG.isPointed ℂ _ B hB)
    rw [FPdim_eq_of_iso i, hT.FPdim_map_prod, hB1, mul_one,
      FPdim_eq_of_iso j, hS.FPdim_map_prod] at hX1
    rcases hFib A₁ hA₁ with ⟨⟨i₁⟩, h₁⟩ | h₁ <;> rcases hFib A₂ hA₂ with ⟨⟨i₂⟩, h₂⟩ | h₂ <;>
      rw [h₁, h₂] at hX1
    · exact ⟨B, ⟨he.app B ≪≫ T.mapIso (Iso.prod
        (Functor.Monoidal.εIso S ≪≫ S.mapIso (i₁.symm.prod i₂.symm) ≪≫ j.symm) (Iso.refl B)) ≪≫
          i.symm⟩⟩
    all_goals nlinarith
  · have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := P)
    let X := T.obj (S.obj (τ, 𝟙_ _), 𝟙_ _)
    have hK := IsThickMonoidal.isFusionSubcategory ℂ (centralizer (.singleton X))
    have hle : e.essImage ≤ centralizer (.singleton X) := by
      rw [h]
      exact fun Z hZ Y _ => hZ Y trivial
    rcases hs.2.2 _ hK hle with h0 | h0
    · refine hne _ (hS.simple_obj h1 hτ) (by rw [hr1]; exact h1φ.ne') ?_
      rw [← h0]
      rintro _ ⟨⟩
      exact hTb.centralize_map_prod (hSb.centralize_map_prod (centralize_unit_left τ)
        (centralize_unit_left τ).symm) (centralize_unit_left _)
    · refine hne _ (hS.simple_obj hτ h1) (by rw [hl1]; exact h1φ.ne') ?_
      rw [h]
      intro Z _
      exact ((h0 ▸ trivial : centralizer (.singleton X) Z) X (by simp)).symm

end TwoFibonacci

section Symmetric

attribute [local instance] matCompletionLinear

/-- The Fibonacci category with the braiding at `z = -1`, whose R-symbols are `1` and `-1`, is
symmetric. -/
theorem centralize_fib {k : Type} [Field k] (d : Datum k)
    (hz : (-1 : k) ^ 4 - (-1) ^ 3 + (-1) ^ 2 - (-1) + 1 = 0) (ha : d.a = -1 - (-1) ^ 4 - 1)
    (X Y : Fib d) :
    letI := Fib.braidedCategory d (-1) hz ha
    Centralize X Y := by
  have h := FusionMat.braidHom_braidHom symmFusion (isInverseBraiding (-1 : k) hz) X Y
  have e : rSymbol ((-1 : k) ^ 4) ((-1) ^ 7) = rSymbol ((-1) ^ 6) ((-1) ^ 3) := by norm_num
  rw [e] at h
  exact h

/-- Example. An s-simple braided s-category can be symmetric: over a field of characteristic five
the Fibonacci category has a symmetric braiding, and its product with super vector spaces is
s-simple. -/
theorem exists_isSSimple_symmetric :
    ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (P : Type 1) (_ : Category.{0} P)
      (_ : Preadditive P) (_ : Linear k P) (_ : MonoidalCategory P) (_ : BraidedCategory P)
      (_ : IsFusion k P)
      (e : (SuperVec k).1 ⥤ P) (_ : e.Braided) (_ : e.Additive) (_ : e.Linear k),
      e.Full ∧ e.Faithful ∧ IsSSimple k e ∧ mugerCenter P = ⊤ := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let k := AlgebraicClosure (ZMod 5)
  have h5 : (5 : k) = 0 := CharP.cast_eq_zero k 5
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (2 : k) two_pos
  let d : Datum k := ⟨2, b, by rw [← sq, hb], by linear_combination h5⟩
  have hz : (-1 : k) ^ 4 - (-1) ^ 3 + (-1) ^ 2 - (-1) + 1 = 0 := by linear_combination h5
  have ha : d.a = -1 - (-1) ^ 4 - 1 := by
    change (2 : k) = _
    linear_combination h5
  let _ := Fib.braidedCategory d (-1) hz ha
  have := Fib.isFusion d
  have : IsFusion k (SuperVec k).1 := VecG.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := Fib d)
  have := IsMultitensor.monoidalLinear (k := k) (C := Fib d)
  let _ : RigidCategory (Fib d) := IsMultitensor.rigidCategory k (Fib d)
  let _ : RigidCategory (SuperVec k).1 := IsMultitensor.rigidCategory k (SuperVec k).1
  have := IsLocallyFinite.hasFiniteBiproducts k (Fib d)
  have := IsLocallyFinite.hasFiniteBiproducts k (SuperVec k).1
  let P := DeligneProduct k (Fib d) (SuperVec k).1
  let T : Fib d × (SuperVec k).1 ⥤ P := DeligneProduct.box k (Fib d) (SuperVec k).1
  let _ : T.Monoidal := DeligneProduct.boxMonoidal k (Fib d) (SuperVec k).1
  have hT : IsDeligneProduct k T := DeligneProduct.isDeligneProduct_box k (Fib d) (SuperVec k).1
  have hb : IsProdBraided T := DeligneProduct.isProdBraided_box k (Fib d) (SuperVec k).1
  have hP : IsFusion k P := hT.isFusion
  have : Fact (IsProdBraided T) := ⟨hb⟩
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := P)
  let _ : RigidCategory P := IsMultitensor.rigidCategory k P
  have := hT.additive_sndFunctor
  have := hT.linear_sndFunctor
  have hm : mugerCenter P = ⊤ := by
    refine top_le_iff.1 fun Z _ => mugerCenter_of_forall_simple k fun S hS => Centralize.symm
      ((mugerCenter_iff P).1 (mugerCenter_of_forall_simple k fun S' hS' => ?_) Z)
    obtain ⟨X, Y, -, -, ⟨i⟩⟩ := (hT.simple_iff_exists_iso_obj S).1 hS
    obtain ⟨X', Y', -, -, ⟨j⟩⟩ := (hT.simple_iff_exists_iso_obj S').1 hS'
    exact ((hb.centralize_map_prod (centralize_fib d hz ha X X')
      (SymmetricCategory.symmetry Y Y')).of_iso_right j.symm).of_iso_left i.symm
  exact ⟨k, inferInstance, inferInstance, P, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hP, sndFunctor T, inferInstance, inferInstance, inferInstance,
    hT.full_sndFunctor, hT.faithful_sndFunctor,
    isSSimple_fib_prod_superVec hT _ (NatIso.ofComponents (fun _ => Iso.refl _) fun {Y Y'} g =>
      (Category.comp_id _).trans (Category.id_comp _).symm) (hm ▸ le_top), hm⟩

end Symmetric

end TensorCat.SSimpleSanity
