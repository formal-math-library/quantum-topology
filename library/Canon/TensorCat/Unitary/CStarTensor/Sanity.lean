import Canon.TensorCat.Unitary.CStarTensor
import Canon.Lemmas.FurtherNotions.Agreement.CStarCategory
import Canon.Lemmas.TensorCat.CStarModels
import Canon.TensorCat.UnitaryEquivalence
import Canon.TensorCat.SUType
import Canon.Lemmas.TensorCat.CStar.OrthogonalBiproduct
import Canon.Lemmas.TensorCat.ScaledUnitor
import Canon.Lemmas.TensorCat.SignedLine
import Canon.Lemmas.TensorCat.SwapPair
import Canon.Lemmas.TensorCat.UnitaryIso
import Canon.Lemmas.TensorCat.Unitary.CStarNormUnique
import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStarBridge
import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStar
import Canon.Lemmas.TensorCat.Unitarise.Twist
import Canon.Lemmas.TensorCat.VecG.CStarPositive
import Canon.Lemmas.TensorCat.VecG.Cohomologous
import Canon.Lemmas.TensorCat.VecG.DaggerModels
import Canon.Lemmas.TensorCat.VecG.NonUnitary
import Canon.Lemmas.TensorCat.VecG.ScalarTwist
import Canon.Lemmas.TensorCat.VecG.Tensor
import Canon.Lemmas.TensorCat.VecG.UnitaryFunctor
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Tests for C*-tensor categories and positive monoidal auto-equivalences

C*-categories.
Examples: graded vector spaces with the conjugate transpose, for every group; one object whose
endomorphisms are a C*-algebra, such as the continuous functions on the unit interval; vector
spaces of even dimension.
Non-examples: the two lines with signed conjugation (not positive); pairs of numbers with swapped
conjugation (positive, without a C*-norm); polynomials with conjugated coefficients (positive,
with a norm that has the C*-identity and is not complete, and with no complete one).
Properties: `f† ∘ f = 0` only for `f = 0`; the dagger is isometric; the norm is given by the
spectrum of `f† ∘ f`.
Agreement: the definition by this formula for the norm, `FurtherNotions.IsSpectralCStarCategory`.

Semisimple C*-categories.
Examples: graded vector spaces for every group; every C*-fusion category.
Non-examples: one object with the scalars as endomorphisms (no biproducts); vector spaces of even
dimension (biproducts, no simple objects).
Properties: they are the semisimple locally finite abelian categories with the two positivity
laws; isomorphic objects are unitarily isomorphic; orthogonal projections split by isometries;
two objects have an orthogonal sum.

C*-tensor categories.
Examples: graded vector spaces for every group; every C*-fusion category, and conversely a
fusion category that is C*-tensor is C*-fusion.
The rigid C*-tensor categories with simple unit are the tensor categories that are C*-tensor.
Non-examples: graded vector spaces with the adjoint for rescaled inner products; graded vector
spaces over `ℤ/3` with a cocycle that is not of absolute value one; both unitors multiplied
by `2`.

Positive monoidal auto-equivalences.
Examples: the identity; graded vector spaces over `ℤ × ℤ` with the tensorator multiplied by
`exp (a₁ b₂)`.
Non-example: the tensorator multiplied by `(-1) ^ (a₁ b₂)`, which is self-adjoint.
Properties: a positive auto-equivalence is a linear equivalence; the notion is invariant under
monoidal isomorphism and does not depend on the direction of the structure isomorphism; the
auto-equivalence of the lattice is not monoidally isomorphic to the identity.
-/

noncomputable section

namespace TensorCat.CStarTensorSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory DaggerCategory groupCohomology
open Filter Topology

universe v u

/-! ### C*-categories -/

section CStar

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- In a C*-category `f† ∘ f = 0` only for `f = 0`, on either side. -/
theorem proper [IsCStarCategory C] {X Y : C} (f : X ⟶ Y) :
    (f ≫ dagger f = 0 → f = 0) ∧ (dagger f ≫ f = 0 → f = 0) := by
  refine ⟨fun h => ?_, IsCStarCategory.eq_zero_of_dagger_comp_self C f⟩
  have h' := IsCStarCategory.eq_zero_of_dagger_comp_self C (dagger f) (by rwa [dagger_dagger])
  rw [← dagger_dagger f, h', map_zero]

/-- The C*-norm is invariant under the dagger and gives identities of non-zero objects norm
one. -/
theorem exists_isometric_norm [IsCStarCategory C] :
    ∃ N : ∀ X Y : C, Seminorm ℂ (X ⟶ Y), (∀ (X Y : C) (f : X ⟶ Y), N Y X (dagger f) = N X Y f) ∧
      ∀ X : C, 𝟙 X ≠ 0 → N X X (𝟙 X) = 1 := by
  obtain ⟨N, hdef, -, hmul, hstar⟩ := IsCStarCategory.exists_cstarNorm (C := C)
  have hle : ∀ (X Y : C) (f : X ⟶ Y), N X Y f ≤ N Y X (dagger f) := by
    intro X Y f
    have h := hmul X Y X f (dagger f)
    rw [hstar, sq] at h
    rcases (apply_nonneg (N X Y) f).eq_or_lt with h0 | h0
    · rw [← h0]; exact apply_nonneg _ _
    · exact le_of_mul_le_mul_left h h0
  refine ⟨N, fun X Y f => le_antisymm ?_ (hle X Y f), fun X hX => ?_⟩
  · have h := hle Y X (dagger f)
    rwa [dagger_dagger] at h
  · have h := hstar X X (𝟙 X)
    rw [DaggerCategory.dagger_id, Category.comp_id, sq] at h
    exact (mul_eq_left₀ fun h0 => hX (hdef X X _ h0)).1 h.symm

/-- Every family of norms as in the definition is given by the spectrum, so there is only one:
for `f ≠ 0` the spectrum of `f† ∘ f` lies in the closed disc of radius `‖f‖²` and meets its
boundary. -/
theorem norm_eq_spectrum [IsCStarCategory C] (N : ∀ X Y : C, Seminorm ℂ (X ⟶ Y))
    (hdef : ∀ (X Y : C) (f : X ⟶ Y), N X Y f = 0 → f = 0)
    (hcomplete : ∀ (X Y : C) (u : ℕ → (X ⟶ Y)),
      (∀ ε > 0, ∃ n, ∀ p ≥ n, ∀ q ≥ n, N X Y (u p - u q) < ε) →
        ∃ f, Tendsto (fun n => N X Y (u n - f)) atTop (𝓝 0))
    (hmul : ∀ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z), N X Z (f ≫ g) ≤ N X Y f * N Y Z g)
    (hstar : ∀ (X Y : C) (f : X ⟶ Y), N X X (f ≫ dagger f) = N X Y f ^ 2)
    (X Y : C) (f : X ⟶ Y) (hf : f ≠ 0) :
    (∀ z : ℂ, ¬ IsIso (f ≫ dagger f - z • 𝟙 X) → ‖z‖ ≤ N X Y f ^ 2) ∧
      ∃ z : ℂ, ¬ IsIso (f ≫ dagger f - z • 𝟙 X) ∧ ‖z‖ = N X Y f ^ 2 := by
  obtain ⟨g, hg⟩ := IsCStarCategory.cstarPositive (C := C) f
  let _ : StarRing (End X) := starRingEnd X
  have : StarModule ℂ (End X) := starModuleEnd X
  have hX : 𝟙 X ≠ 0 := fun h => hf (by rw [← Category.id_comp f, h, zero_comp])
  have : Nontrivial (End X) := ⟨⟨1, 0, hX⟩⟩
  obtain ⟨h₁, h₂⟩ := cstarNorm_sq_spectrum (A := End X) (N X X) (hdef X X) (hcomplete X X)
    (fun a b => (hmul X X X b a).trans_eq (mul_comm _ _)) (fun a => hstar X X a) g
  have hN : N X Y f ^ 2 = N X X g ^ 2 := by rw [← hstar, ← hstar, hg]
  have key : ∀ z : ℂ, z ∈ spectrum ℂ (star (End.of g) * End.of g) ↔
      ¬ IsIso (f ≫ dagger f - z • 𝟙 X) := by
    intro z
    rw [spectrum.mem_iff, isUnit_iff_isIso, hg]
    refine not_congr ?_
    change IsIso (z • 𝟙 X - g ≫ dagger g) ↔ IsIso (g ≫ dagger g - z • 𝟙 X)
    have hneg : ∀ a : X ⟶ X, IsIso a → IsIso (-a) := fun a ha =>
      ⟨-inv a, by simp, by simp⟩
    constructor
    · intro h
      rw [← neg_sub]
      exact hneg _ h
    · intro h
      rw [← neg_sub]
      exact hneg _ h
  rw [hN]
  refine ⟨fun z hz => h₁ z ((key z).2 hz), ?_⟩
  obtain ⟨z, hz, hzr⟩ := h₂
  exact ⟨z, (key z).1 hz, hzr⟩

/-- C*-categories can also be defined by the formula for the norm, the square root of the spectral
radius of `f† ∘ f`: complete norms with the laws exist exactly when the formula gives such norms. -/
theorem isCStarCategory_iff_isSpectralCStarCategory :
    IsCStarCategory C ↔ FurtherNotions.IsSpectralCStarCategory C :=
  FurtherNotions.isCStarCategory_iff_isSpectralCStarCategory C

end CStar

section OneObjectExamples

/-- One object whose endomorphisms are a C*-algebra is a C*-category. -/
theorem isCStarCategory_oneObject (A : Type u) [CStarAlgebra A] :
    IsCStarCategory (OneObject A) where
  cstarPositive := OneObject.isCStarPositive
  exists_cstarNorm := by
    refine ⟨fun _ _ => normSeminorm ℂ A, fun _ _ f hf => norm_eq_zero.1 hf, fun X Y v hv => ?_,
      fun _ _ _ f g => (norm_mul_le (OneObject.toElem g) (OneObject.toElem f)).trans_eq
        (mul_comm _ _), fun _ _ f => ?_⟩
    swap
    · change ‖star (OneObject.toElem f) * OneObject.toElem f‖ = ‖OneObject.toElem f‖ ^ 2
      rw [sq]
      exact CStarRing.norm_star_mul_self
    let w : ℕ → A := fun n => OneObject.toElem (v n)
    have hw : CauchySeq w := Metric.cauchySeq_iff.2 fun ε hε => by
      obtain ⟨m, hm⟩ := hv ε hε
      exact ⟨m, fun p hp q hq => (dist_eq_norm (w p) (w q)).trans_lt (hm p hp q hq)⟩
    obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete hw
    exact ⟨OneObject.ofElem X Y b, tendsto_iff_norm_sub_tendsto_zero.1 hb⟩

/-- The continuous functions on the unit interval, as the endomorphisms of one object, form a
C*-category: the morphism spaces need not be finite-dimensional. -/
theorem isCStarCategory_continuousMap :
    IsCStarCategory (OneObject C(unitInterval, ℂ)) :=
  isCStarCategory_oneObject C(unitInterval, ℂ)

/-- Non-example: the two lines with signed conjugation have no positivity. -/
theorem not_isCStarCategory_signedLine : ¬ IsCStarCategory SignedLine := by
  intro h
  obtain ⟨g, hg⟩ := h.cstarPositive (SignedLine.ofComplex ⟨false⟩ ⟨true⟩ 1)
  have e := congrArg SignedLine.toComplex hg
  rw [SignedLine.comp_dagger_self, SignedLine.comp_dagger_self] at e
  have e' := congrArg Complex.re e
  have h1 : SignedLine.toComplex (SignedLine.ofComplex ⟨false⟩ ⟨true⟩ 1) = 1 := rfl
  simp [SignedLine.sign, h1] at e'
  nlinarith [Complex.normSq_nonneg (SignedLine.toComplex g)]

/-- Non-example: pairs of numbers with swapped conjugation have positivity and no C*-norm. -/
theorem not_isCStarCategory_swapPair : ¬ IsCStarCategory SwapPair := by
  intro h
  let f : (SwapPair.pt ⟶ SwapPair.pt) := SwapPair.ofPair .pt .pt (1, 0)
  have h0 : f ≫ dagger f = 0 := by
    change ((1, 0) : ℂ × ℂ) * (starRingEnd ℂ 0, starRingEnd ℂ 1) = 0
    simp
  have h1 := congrArg (fun p => (SwapPair.toPair p).1) ((proper f).1 h0)
  exact one_ne_zero (α := ℂ) h1

/-- Non-example: the polynomials with conjugated coefficients have positivity and a norm with
the C*-identity, and are not a C*-category: they are complete for no such norm. -/
theorem not_isCStarCategory_realPoly : ¬ IsCStarCategory (OneObject RealPoly) := by
  intro h
  obtain ⟨N, hdef, hcomplete, hmul, -⟩ := h.exists_cstarNorm
  exact RealPoly.not_complete_of_submultiplicative (N ⟨⟩ ⟨⟩) (hdef ⟨⟩ ⟨⟩)
    (fun p q => (hmul ⟨⟩ ⟨⟩ ⟨⟩ q p).trans_eq (mul_comm _ _)) (hcomplete ⟨⟩ ⟨⟩)

/-- Non-example: one object with the scalars as endomorphisms is a C*-category that is not
semisimple, for it has no direct sums. -/
theorem not_isSemisimpleCStarCategory_scalars :
    IsCStarCategory (OneObject ℂ) ∧ ¬ IsSemisimpleCStarCategory (OneObject ℂ) :=
  ⟨isCStarCategory_oneObject ℂ, fun h => OneObject.not_hasFiniteBiproducts h.hasFiniteBiproducts⟩

end OneObjectExamples

/-! ### Semisimple C*-categories -/

section Semisimple

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- Semisimple C*-categories are the semisimple locally finite abelian categories with a proper
C*-positive dagger. -/
theorem isSemisimpleCStarCategory_iff : IsSemisimpleCStarCategory C ↔
    IsLocallyFinite ℂ C ∧ IsSemisimple C ∧ IsCStarPositive C ∧
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), dagger f ≫ f = 0 → f = 0 := by
  constructor
  · intro h
    exact ⟨IsSemisimpleCStarCategory.isLocallyFinite C, IsSemisimpleCStarCategory.isSemisimple C,
      IsCStarCategory.cstarPositive,
      fun _ _ f => IsCStarCategory.eq_zero_of_dagger_comp_self C f⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    have : IsCStarCat C := ⟨fun f => h₄ f, h₃⟩
    exact IsSemisimpleCStarCategory.of_isCStarCat C

/-- In a semisimple C*-category isomorphic objects are unitarily isomorphic. -/
theorem exists_unitary_iso [IsSemisimpleCStarCategory C] {X Y : C} (e : X ≅ Y) :
    ∃ u : X ≅ Y, dagger u.hom = u.inv :=
  have := IsSemisimpleCStarCategory.isLocallyFinite C
  exists_unitary_iso_of_isCStarPositive IsCStarCategory.cstarPositive e

/-- Any two objects of a semisimple C*-category have an orthogonal direct sum. -/
theorem exists_orthogonal_sum [IsSemisimpleCStarCategory C] (Y Z : C) :
    ∃ (W : C) (u : Y ⟶ W) (w : Z ⟶ W), u ≫ dagger u = 𝟙 Y ∧ w ≫ dagger w = 𝟙 Z ∧
      u ≫ dagger w = 0 ∧ dagger u ≫ u + dagger w ≫ w = 𝟙 W :=
  have := IsSemisimpleCStarCategory.isLocallyFinite C
  have := IsSemisimpleCStarCategory.isSemisimple C
  have := IsCStarCategory.isCStarCat C
  exists_isometries_binary Y Z

/-- In a semisimple C*-category every orthogonal projection is the range projection of an
isometry from a subobject. -/
theorem exists_isometry_of_projection [IsSemisimpleCStarCategory C] {X : C} (p : X ⟶ X)
    (hp : p ≫ p = p) (hp' : dagger p = p) :
    ∃ (Z : C) (j : Z ⟶ X), j ≫ dagger j = 𝟙 Z ∧ dagger j ≫ j = p := by
  have := IsSemisimpleCStarCategory.isLocallyFinite C
  let := IsLocallyFinite.toAbelian ℂ C
  have : IsIdempotentComplete C := inferInstance
  obtain ⟨Z, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split X p hp
  have : FiniteDimensional ℂ (Z ⟶ Z) := IsLocallyFinite.finite_hom (k := ℂ) Z Z
  obtain ⟨g, hg⟩ := IsCStarCategory.cstarPositive (C := C) i
  have hip : i ≫ p = i := by rw [← hri, reassoc_of% hir]
  have hpr : p ≫ r = r := by rw [← hri, Category.assoc, hir, Category.comp_id]
  have hk : (i ≫ dagger i) ≫ (dagger r ≫ r) = 𝟙 Z := by
    rw [Category.assoc, ← Category.assoc (dagger i), ← dagger_comp, hri, hp', hpr, hir]
  rw [hg, Category.assoc] at hk
  have hg' := comp_eq_id_of_comp_eq_id hk
  obtain ⟨k, hgk, hkg⟩ : ∃ k, g ≫ k = 𝟙 Z ∧ k ≫ g = 𝟙 Z := ⟨_, hk, hg'⟩
  have hjj : (k ≫ i) ≫ dagger (k ≫ i) = 𝟙 Z := by
    rw [dagger_comp, Category.assoc, reassoc_of% hg, reassoc_of% hkg, ← dagger_comp, hkg,
      DaggerCategory.dagger_id]
  refine ⟨Z, k ≫ i, hjj, ?_⟩
  have hjp : (k ≫ i) ≫ p = k ≫ i := by rw [Category.assoc, hip]
  have hp1 : p = (r ≫ g) ≫ (k ≫ i) := by
    rw [Category.assoc, reassoc_of% hgk, hri]
  have h1 : p ≫ dagger (k ≫ i) ≫ (k ≫ i) = p := by
    conv_lhs => rw [hp1]
    rw [Category.assoc, ← Category.assoc (k ≫ i) (dagger (k ≫ i)), hjj, Category.id_comp, ← hp1]
  have h2 := congrArg dagger h1
  rw [dagger_comp, dagger_comp (dagger (k ≫ i)), dagger_dagger, hp', Category.assoc, hjp] at h2
  exact h2

/-- Vector spaces of even dimension are a C*-category with biproducts that is not semisimple:
no object has exactly the scalars as endomorphisms. -/
theorem not_isSemisimpleCStarCategory_evenDim :
    IsCStarCategory EvenDim ∧ HasFiniteBiproducts EvenDim ∧
      ¬ IsSemisimpleCStarCategory EvenDim := by
  have hpos : IsCStarPositive EvenDim := EvenDim.isCStarPositive
  refine ⟨⟨hpos, ?_⟩, inferInstance, fun h => ?_⟩
  · have : IsLocallyFinite ℂ PlainVec := VecG.isTensor.toIsLocallyFinite
    have : IsSemisimple PlainVec :=
      VecG.isSemisimple (1 : mulCocycles₃ PUnit.{1} ℂˣ)
    have : IsCStarCat PlainVec := VecG.isCStarCat _
    obtain ⟨N, h1, h2, h3, h4⟩ := exists_cstarSeminorm (D := PlainVec)
    exact ⟨fun X Y => N X.space Y.space, fun X Y => h1 X.space Y.space,
      fun X Y => h2 X.space Y.space, fun X Y Z => h3 X.space Y.space Z.space,
      fun X Y => h4 X.space Y.space⟩
  · let X : EvenDim := ⟨VecG.Obj.of ℂ 1 (Fin 2) fun _ => PUnit.unit, ⟨1, rfl⟩⟩
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := h.exists_simples_biproduct X
    cases n with
    | succ n => exact EvenDim.not_bijective_algebraMap_end (S 0) (hS 0)
    | zero =>
      have h0 : 𝟙 b.pt = 0 := by
        rw [← IsBilimit.total hb]
        simp
      have h1 : 𝟙 X = 0 := by rw [← e.hom_inv_id, ← Category.comp_id e.hom, h0, comp_zero, zero_comp]
      have h2 := congrArg (fun f : X.space ⟶ X.space => VecG.mat f 0 0) h1
      exact one_ne_zero ((VecG.mat_id_apply_self X.space (0 : Fin 2)).symm.trans h2)

end Semisimple

/-! ### C*-tensor categories -/

section GradedVectorSpaces

variable {G : Type} [Group G] (ω : mulCocycles₃ G ℂˣ)

/-- For every group, finite or not, graded vector spaces with the conjugate transpose are a
semisimple C*-category. -/
theorem isSemisimpleCStarCategory_vecG : IsSemisimpleCStarCategory (VecG ℂ ω) :=
  have : IsLocallyFinite ℂ (VecG ℂ ω) := VecG.isTensor.toIsLocallyFinite
  have : IsSemisimple (VecG ℂ ω) := VecG.isSemisimple ω
  have := VecG.isCStarCat ω
  IsSemisimpleCStarCategory.of_isCStarCat _

/-- For every group and every cocycle with values of absolute value one, graded vector spaces
are a C*-tensor category. -/
theorem isCStarTensorCategory_vecG [VecG.IsUnitaryCocycle ω] :
    IsCStarTensorCategory (VecG ℂ ω) :=
  { toIsCStarCategory := (isSemisimpleCStarCategory_vecG ω).toIsCStarCategory
    monoidalPreadditive := inferInstance
    monoidalLinear := inferInstance
    dagger_tensorHom := fun f g => VecG.adjoint_tensorHom f g
    dagger_associator := fun X Y Z => VecG.adjoint_associator_hom X Y Z
    dagger_leftUnitor := fun X => VecG.adjoint_leftUnitor_hom X
    dagger_rightUnitor := fun X => VecG.adjoint_rightUnitor_hom X }

/-- Non-example: with the adjoint for the rescaled inner products graded vector spaces are a
semisimple C*-category with unitary coherence and no C*-tensor category, for this adjoint does
not commute with the tensor product. -/
theorem not_isCStarTensorCategory_weighted [VecG.IsUnitaryCocycle ω] :
    ∀ d : DaggerCategory (VecG ℂ ω), d = VecG.weightedDaggerCategory ω →
      @IsSemisimpleCStarCategory (VecG ℂ ω) _ _ _ d ∧
        ¬ @IsCStarTensorCategory (VecG ℂ ω) _ _ _ d _ := by
  rintro _ rfl
  refine ⟨?_, fun h => VecG.weightedAdjoint_tensorHom_ne (ω := ω)
    (h.dagger_tensorHom VecG.unitDiag VecG.unitDiag)⟩
  have : IsLocallyFinite ℂ (VecG ℂ ω) := VecG.isTensor.toIsLocallyFinite
  have : IsSemisimple (VecG ℂ ω) := VecG.isSemisimple ω
  have : @IsCStarCat (VecG ℂ ω) _ _ _ (VecG.weightedDaggerCategory ω) := by
    refine @IsCStarCat.mk _ _ _ _ (VecG.weightedDaggerCategory ω)
      (fun f hf => VecG.eq_zero_of_weightedAdjoint_comp_self f hf) fun X Y f => ?_
    obtain ⟨g, hg⟩ := VecG.isCStarPositive ω f
    have hr : 0 ≤ VecG.weight Y / VecG.weight X :=
      div_nonneg (VecG.weight_pos Y).le (VecG.weight_pos X).le
    refine ⟨(Real.sqrt (VecG.weight Y / VecG.weight X) : ℂ) • g, ?_⟩
    change f ≫ VecG.weightedAdjoint f = _ ≫ VecG.weightedAdjoint _
    rw [VecG.weightedAdjoint_eq_adjoint (Equiv.refl X.ι)]
    change f ≫ (((VecG.weight Y / VecG.weight X : ℝ) : ℂ) • VecG.adjoint f) = _
    rw [VecG.adjoint_smul, Linear.comp_smul, Linear.smul_comp, Linear.comp_smul, smul_smul,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hr]
    exact congrArg _ hg
  exact @IsSemisimpleCStarCategory.of_isCStarCat _ _ _ _ (VecG.weightedDaggerCategory ω) _ _ this

/-- For a cocycle, graded vector spaces with the conjugate transpose are a C*-tensor category
exactly when its values have absolute value one. -/
theorem isCStarTensorCategory_vecG_iff :
    IsCStarTensorCategory (VecG ℂ ω) ↔ VecG.IsUnitaryCocycle ω :=
  ⟨fun h => ⟨fun a b c => VecG.norm_eq_one_of_adjoint_associator_hom a b c
      (h.dagger_associator (VecG.single ℂ ω a) (VecG.single ℂ ω b) (VecG.single ℂ ω c))⟩,
    fun _ => isCStarTensorCategory_vecG ω⟩

/-- Non-example: with both unitors multiplied by `2` graded vector spaces keep the tensor product,
its compatibility with the dagger and a unitary associator, and are no C*-tensor category. -/
theorem not_isCStarTensorCategory_scaledUnitor [VecG.IsUnitaryCocycle ω] :
    ∀ M : MonoidalCategory (VecG ℂ ω),
      M = @scaledUnitor ℂ _ (VecG ℂ ω) _ _ _ (VecG.instMonoidalCategory ℂ ω)
        (VecG.instMonoidalPreadditive ℂ ω) _ (Units.mk0 2 two_ne_zero) →
      IsSemisimpleCStarCategory (VecG ℂ ω) ∧
      (∀ {W X Y Z : VecG ℂ ω} (f : W ⟶ X) (g : Y ⟶ Z),
        dagger (M.tensorHom f g) = M.tensorHom (dagger f) (dagger g)) ∧
      (∀ X Y Z : VecG ℂ ω, dagger (M.associator X Y Z).hom = (M.associator X Y Z).inv) ∧
      ¬ @IsCStarTensorCategory (VecG ℂ ω) _ _ _ _ M := by
  rintro _ rfl
  refine ⟨isSemisimpleCStarCategory_vecG ω, fun f g => VecG.adjoint_tensorHom f g,
    fun X Y Z => VecG.adjoint_associator_hom X Y Z, fun h => ?_⟩
  have e := h.dagger_leftUnitor (VecG.single ℂ ω 1)
  change VecG.adjoint ((2 : ℂ) • (λ_ (VecG.single ℂ ω 1)).hom) = _ at e
  rw [VecG.adjoint_smul, VecG.adjoint_leftUnitor_hom] at e
  change _ = (((Units.mk0 (2 : ℂ) two_ne_zero)⁻¹ : ℂˣ) : ℂ) • (λ_ (VecG.single ℂ ω 1)).inv at e
  have e' := congrArg (fun f => f ≫ (λ_ (VecG.single ℂ ω 1)).hom) e
  simp only [Linear.smul_comp, Iso.inv_hom_id] at e'
  have e'' := congrArg (fun f => VecG.mat f (0 : Fin 1) (0 : Fin 1)) e'
  simp at e''
  rw [map_ofNat] at e''
  norm_num at e''

/-- Non-example: over `ℤ/3` a coboundary with the value `2` gives a semisimple C*-category with
compatible tensor product and unitary unitors that is not a C*-tensor category. -/
theorem not_isCStarTensorCategory_stretched :
    IsSemisimpleCStarCategory (VecG ℂ VecG.stretchedCocycle) ∧
      ¬ IsCStarTensorCategory (VecG ℂ VecG.stretchedCocycle) :=
  ⟨isSemisimpleCStarCategory_vecG _, fun h =>
    VecG.adjoint_associator_hom_ne_inv_stretchedCocycle (h.dagger_associator _ _ _)⟩

end GradedVectorSpaces

section Fusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C]

/-- A C*-fusion category is a semisimple C*-tensor category, and a fusion category is C*-fusion
as soon as it is a C*-tensor category. -/
theorem isCStarFusion_iff_isCStarTensorCategory :
    IsCStarFusion C ↔ IsCStarTensorCategory C ∧ IsSemisimpleCStarCategory C := by
  constructor
  · intro h
    have : IsCStarCat C :=
      ⟨fun f hf => IsUnitaryFusion.eq_zero_of_dagger_comp_self f hf, IsCStarFusion.cstarPositive⟩
    have hS := IsSemisimpleCStarCategory.of_isCStarCat C
    exact ⟨{ toIsCStarCategory := hS.toIsCStarCategory
             monoidalPreadditive := IsMultitensor.monoidalPreadditiveB (k := ℂ)
             monoidalLinear := IsMultitensor.monoidalLinear
             dagger_tensorHom := fun f g => IsUnitaryFusion.dagger_tensorHom f g
             dagger_associator := IsUnitaryFusion.dagger_associator
             dagger_leftUnitor := IsUnitaryFusion.dagger_leftUnitor
             dagger_rightUnitor := IsUnitaryFusion.dagger_rightUnitor }, hS⟩
  · rintro ⟨h, -⟩
    exact
      { eq_zero_of_dagger_comp_self := fun f hf =>
          IsCStarCategory.eq_zero_of_dagger_comp_self C f hf
        exists_comp_dagger_eq := fun f => h.cstarPositive f
        dagger_tensorHom := h.dagger_tensorHom
        dagger_associator := h.dagger_associator
        dagger_leftUnitor := h.dagger_leftUnitor
        dagger_rightUnitor := h.dagger_rightUnitor
        cstarPositive := h.cstarPositive }

end Fusion

section Rigid

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C]

/-- The rigid C*-tensor categories with simple unit of `TensorCat.IsRigidCStar` are the tensor
categories over `ℂ` that are C*-tensor categories; they are semisimple. -/
theorem isRigidCStar_iff :
    IsRigidCStar C ↔ IsTensor ℂ C ∧ IsCStarTensorCategory C ∧ IsSemisimpleCStarCategory C := by
  constructor
  · rintro ⟨ht, hproper, hpos, h₁, h₂, h₃, h₄⟩
    have : IsLocallyFinite ℂ C := ht.toIsLocallyFinite
    have hend : ∀ X : C, Module.Finite ℂ (X ⟶ X) := fun X =>
      IsLocallyFinite.finite_hom (k := ℂ) X X
    let := IsLocallyFinite.toAbelian ℂ C
    have : IsSemisimple C := isSemisimple_of_proper_dagger hproper hend fun X p hp _ => by
      obtain ⟨Z, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split X p hp
      exact ⟨Z, i, r, hir, hri⟩
    have : IsCStarCat C := ⟨fun f => hproper f, hpos⟩
    have hS := IsSemisimpleCStarCategory.of_isCStarCat C
    exact ⟨ht, { toIsCStarCategory := hS.toIsCStarCategory
                 monoidalPreadditive := IsMultitensor.monoidalPreadditiveB (k := ℂ)
                 monoidalLinear := IsMultitensor.monoidalLinear
                 dagger_tensorHom := fun f g => h₁ f g
                 dagger_associator := h₂
                 dagger_leftUnitor := h₃
                 dagger_rightUnitor := h₄ }, hS⟩
  · rintro ⟨ht, h, -⟩
    exact ⟨ht, fun _ _ f => IsCStarCategory.eq_zero_of_dagger_comp_self C f, h.cstarPositive,
      fun _ _ _ _ f g => h.dagger_tensorHom f g, h.dagger_associator, h.dagger_leftUnitor,
      h.dagger_rightUnitor⟩

end Rigid

/-! ### Positive monoidal auto-equivalences -/

section Positive

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [DaggerCategory D]

/-- The identity functor is a positive monoidal auto-equivalence. -/
theorem isPositiveMonoidalAutoequivalence_id : IsPositiveMonoidalAutoequivalence (𝟭 D) := by
  refine ⟨inferInstance, fun X Y => ⟨𝟙 _, ?_⟩, Iso.refl _, ?_⟩
  · rw [DaggerCategory.dagger_id, Category.comp_id]
    rfl
  · exact (inferInstance : NatTrans.IsMonoidal (𝟙 (𝟭 D)))

/-- A positive monoidal auto-equivalence is a linear equivalence of categories. -/
theorem isEquivalence_linear {P : D ⥤ D} [P.Monoidal] (h : IsPositiveMonoidalAutoequivalence P) :
    P.IsEquivalence ∧ P.Additive ∧ P.Linear ℂ := by
  obtain ⟨-, -, η, -⟩ := h
  have : P.Additive := Functor.additive_of_iso η.symm
  exact ⟨Functor.isEquivalence_of_iso η.symm, this, Functor.linear_of_iso ℂ η.symm⟩

/-- An invertible morphism of a dagger category is of the form `g† ∘ g` exactly when its inverse
is, so the direction of the structure isomorphism does not matter. -/
theorem positive_inv {X : D} (e : X ≅ X) (h : ∃ g : X ⟶ X, e.hom = g ≫ dagger g) :
    ∃ g : X ⟶ X, e.inv = g ≫ dagger g := by
  obtain ⟨g, hg⟩ := h
  have hsa : dagger e.hom = e.hom := by rw [hg, dagger_comp, dagger_dagger]
  have hinv : dagger e.inv = e.inv := by
    have h1 := congrArg dagger e.hom_inv_id
    rw [dagger_comp, DaggerCategory.dagger_id, hsa] at h1
    calc dagger e.inv = dagger e.inv ≫ e.hom ≫ e.inv := by rw [e.hom_inv_id, Category.comp_id]
      _ = e.inv := by rw [reassoc_of% h1]
  refine ⟨e.inv ≫ g, ?_⟩
  rw [dagger_comp, hinv, Category.assoc, ← Category.assoc g, ← hg, e.hom_inv_id, Category.comp_id]

/-- A monoidal functor monoidally isomorphic to a positive auto-equivalence is positive. -/
theorem of_monoidalIso {P Q : D ⥤ D} [P.Monoidal] [Q.Monoidal] (e : Q ≅ P)
    [NatTrans.IsMonoidal e.hom] (h : IsPositiveMonoidalAutoequivalence P) :
    IsPositiveMonoidalAutoequivalence Q := by
  obtain ⟨M, hM, η, hη⟩ := h
  refine ⟨M, hM, e ≪≫ η, ?_⟩
  let := M
  exact @NatTrans.IsMonoidal.comp _ _ _ _ _ _ Q P (𝟭 D) e.hom _ _ M.toLaxMonoidal η.hom inferInstance hη

end Positive

section Twists

variable {G : Type} [CommGroup G] {ω : mulCocycles₃ G ℂˣ}

/-- A composite through an object with one index. -/
theorem mat_comp_of_forall_eq {U V W : VecG ℂ ω} (f : U ⟶ V) (g : V ⟶ W) (i : U.ι) (j : V.ι)
    (l : W.ι) (h : ∀ x, x = j) : VecG.mat (f ≫ g) i l = VecG.mat f i j * VecG.mat g j l := by
  rw [VecG.mat_comp_apply]
  exact Finset.sum_eq_single j (fun x _ hx => absurd (h x) hx) (by simp)

variable (ψ : G → G → ℂˣ)
  (h : ∀ a b c, ω.1 a b c * ψ b c * ψ a (b * c) = ω.1 a b c * ψ a b * ψ (a * b) c)

open VecG (scalarIso mat_scalarIso scalarTwist)

/-- If the twist of the tensorator by `ψ` is a positive auto-equivalence, then the ratios
`ψ a b / ψ b a` are positive real numbers. -/
theorem ratio_pos_of_isPositive
    (hP : IsPositiveMonoidalAutoequivalence (scalarTwist ψ h).functor) (a b : G) :
    ∃ r : ℝ, 0 < r ∧ (ψ a b : ℂ) = r * ψ b a := by
  obtain ⟨M, hM, η, hη⟩ := hP
  let X : G → VecG ℂ ω := fun g => VecG.single ℂ ω g
  let t : ∀ Z : VecG ℂ ω, Z.ι → ℂ := fun Z i => VecG.mat (X := Z) (Y := Z) (η.hom.app Z) i i
  let μ : ∀ c d : G, (X c ⊗ X d ⟶ X c ⊗ X d) := fun c d =>
    @Functor.LaxMonoidal.μ _ _ _ _ _ _ (𝟭 (VecG ℂ ω)) M.toLaxMonoidal (X c) (X d)
  let pt : PUnit.{1} × PUnit.{1} := (PUnit.unit, PUnit.unit)
  have one : ∀ (c d : G) (x : (X c ⊗ X d).ι), x = pt := fun c d x => by
    obtain ⟨⟨⟩, ⟨⟩⟩ := x
    rfl
  have hpos : ∀ c d : G, ∃ r : ℝ, 0 < r ∧ VecG.mat (μ c d) pt pt = r := by
    intro c d
    obtain ⟨g, hg⟩ := hM (X c) (X d)
    have hμg : μ c d = g ≫ dagger g := hg
    refine ⟨Complex.normSq (VecG.mat g pt pt), ?_, ?_⟩
    · refine Complex.normSq_pos.2 fun h0 => ?_
      have hg0 : g = 0 := VecG.hom_ext fun i j => by rw [one c d i, one c d j, h0]; rfl
      have hμ : μ c d = 0 := hμg.trans (by rw [hg0, zero_comp])
      have h1 : μ c d ≫
          @Functor.OplaxMonoidal.δ _ _ _ _ _ _ (𝟭 (VecG ℂ ω)) M.toOplaxMonoidal (X c) (X d) =
            𝟙 (X c ⊗ X d) :=
        @Functor.Monoidal.μ_δ _ _ _ _ _ _ (𝟭 (VecG ℂ ω)) M (X c) (X d)
      rw [hμ, zero_comp] at h1
      have h2 : VecG.mat (0 : X c ⊗ X d ⟶ X c ⊗ X d) pt pt =
          VecG.mat (𝟙 (X c ⊗ X d)) pt pt := by rw [← h1]
      exact zero_ne_one (α := ℂ) (h2.trans (VecG.mat_id_apply_self (X c ⊗ X d) pt))
    · rw [hμg, mat_comp_of_forall_eq g (dagger g) pt pt pt (one c d)]
      exact (congrArg (_ * ·) (VecG.mat_adjoint_apply g pt pt)).trans (Complex.mul_conj _)
  have key : ∀ c d : G, (ψ c d : ℂ) * t (X c ⊗ X d) pt =
      t (X c) PUnit.unit * t (X d) PUnit.unit * VecG.mat (μ c d) pt pt := by
    intro c d
    let ηt : X c ⊗ X d ⟶ X c ⊗ X d := η.hom.app (X c ⊗ X d)
    let ηc : X c ⟶ X c := η.hom.app (X c)
    let ηd : X d ⟶ X d := η.hom.app (X d)
    have e : (scalarIso ψ (X c) (X d)).hom ≫ ηt = (ηc ⊗ₘ ηd) ≫ μ c d := hη.tensor (X c) (X d)
    have e1 := mat_comp_of_forall_eq (scalarIso ψ (X c) (X d)).hom ηt pt pt pt (one c d)
    have e2 := mat_comp_of_forall_eq (ηc ⊗ₘ ηd) (μ c d) pt pt pt (one c d)
    rw [e, e2, mat_scalarIso, if_pos rfl] at e1
    exact e1.symm
  have hsymm : t (X a ⊗ X b) pt = t (X b ⊗ X a) pt := by
    let σ : X a ⊗ X b ⟶ X b ⊗ X a :=
      VecG.mono (Equiv.refl (PUnit.{1} × PUnit.{1})) (fun _ => mul_comm b a) (fun _ => 1)
    have hσ : VecG.mat σ pt pt = 1 := by
      change (if pt = pt then (1 : ℂ) else 0) = 1
      exact if_pos rfl
    let ηab : X a ⊗ X b ⟶ X a ⊗ X b := η.hom.app (X a ⊗ X b)
    let ηba : X b ⊗ X a ⟶ X b ⊗ X a := η.hom.app (X b ⊗ X a)
    have e : σ ≫ ηba = ηab ≫ σ := η.hom.naturality σ
    have e1 := mat_comp_of_forall_eq σ ηba pt pt pt (one b a)
    have e2 := mat_comp_of_forall_eq ηab σ pt pt pt (one a b)
    rw [e, e2, hσ, one_mul, mul_one] at e1
    exact e1
  obtain ⟨r, hr, er⟩ := hpos a b
  obtain ⟨s, hs, es⟩ := hpos b a
  refine ⟨r / s, div_pos hr hs, ?_⟩
  have k1 := key a b
  have k2 := key b a
  rw [er, hsymm] at k1
  rw [es] at k2
  have ht : t (X b ⊗ X a) pt ≠ 0 := by
    intro h0
    let u : X b ⊗ X a ⟶ X b ⊗ X a := η.hom.app (X b ⊗ X a)
    let v : X b ⊗ X a ⟶ X b ⊗ X a := η.inv.app (X b ⊗ X a)
    have h1 : VecG.mat (u ≫ v) pt pt = 0 :=
      (mat_comp_of_forall_eq u v pt pt pt (one b a)).trans (mul_eq_zero_of_left h0 _)
    have huv : u ≫ v = 𝟙 (X b ⊗ X a) := η.hom_inv_id_app (X b ⊗ X a)
    rw [huv] at h1
    exact one_ne_zero (α := ℂ) ((VecG.mat_id_apply_self (X b ⊗ X a) pt).symm.trans h1)
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hs']
  exact mul_right_cancel₀ ht (by linear_combination (s : ℂ) * k1 - (r : ℂ) * k2)

/-- If the twist of the tensorator by `ψ` is monoidally isomorphic to the identity functor,
then `ψ` is symmetric. -/
theorem symm_of_monoidalIso_id (η : (scalarTwist ψ h).functor ≅ 𝟭 (VecG ℂ ω))
    [NatTrans.IsMonoidal η.hom] (a b : G) : ψ a b = ψ b a := by
  let X : G → VecG ℂ ω := fun g => VecG.single ℂ ω g
  let pt : PUnit.{1} × PUnit.{1} := (PUnit.unit, PUnit.unit)
  let t : ∀ Z : VecG ℂ ω, Z.ι → ℂ := fun Z i => VecG.mat (X := Z) (Y := Z) (η.hom.app Z) i i
  have one : ∀ (c d : G) (x : (X c ⊗ X d).ι), x = pt := fun c d x => by
    obtain ⟨⟨⟩, ⟨⟩⟩ := x
    rfl
  have key : ∀ c d : G,
      (ψ c d : ℂ) * t (X c ⊗ X d) pt = t (X c) PUnit.unit * t (X d) PUnit.unit := by
    intro c d
    let ηt : X c ⊗ X d ⟶ X c ⊗ X d := η.hom.app (X c ⊗ X d)
    let ηc : X c ⟶ X c := η.hom.app (X c)
    let ηd : X d ⟶ X d := η.hom.app (X d)
    have e0 := NatTrans.IsMonoidal.tensor (τ := η.hom) (X c) (X d)
    have e : (scalarIso ψ (X c) (X d)).hom ≫ ηt = ηc ⊗ₘ ηd :=
      e0.trans (Category.comp_id _)
    have e1 := mat_comp_of_forall_eq (scalarIso ψ (X c) (X d)).hom ηt pt pt pt (one c d)
    rw [e, mat_scalarIso, if_pos rfl] at e1
    exact e1.symm
  have hσ : t (X a ⊗ X b) pt = t (X b ⊗ X a) pt := by
    let σ : X a ⊗ X b ⟶ X b ⊗ X a :=
      VecG.mono (Equiv.refl (PUnit.{1} × PUnit.{1})) (fun _ => mul_comm b a) (fun _ => 1)
    have hσ1 : VecG.mat σ pt pt = 1 := by
      change (if pt = pt then (1 : ℂ) else 0) = 1
      exact if_pos rfl
    let ηab : X a ⊗ X b ⟶ X a ⊗ X b := η.hom.app (X a ⊗ X b)
    let ηba : X b ⊗ X a ⟶ X b ⊗ X a := η.hom.app (X b ⊗ X a)
    have e : σ ≫ ηba = ηab ≫ σ := η.hom.naturality σ
    have e1 := mat_comp_of_forall_eq σ ηba pt pt pt (one b a)
    have e2 := mat_comp_of_forall_eq ηab σ pt pt pt (one a b)
    rw [e, e2, hσ1, one_mul, mul_one] at e1
    exact e1
  have ht : t (X b ⊗ X a) pt ≠ 0 := by
    intro h0
    let u : X b ⊗ X a ⟶ X b ⊗ X a := η.hom.app (X b ⊗ X a)
    let v : X b ⊗ X a ⟶ X b ⊗ X a := η.inv.app (X b ⊗ X a)
    have h1 : VecG.mat (u ≫ v) pt pt = 0 :=
      (mat_comp_of_forall_eq u v pt pt pt (one b a)).trans (mul_eq_zero_of_left h0 _)
    have huv : u ≫ v = 𝟙 (X b ⊗ X a) := η.hom_inv_id_app (X b ⊗ X a)
    rw [huv] at h1
    exact one_ne_zero (α := ℂ) ((VecG.mat_id_apply_self (X b ⊗ X a) pt).symm.trans h1)
  have k1 := key a b
  have k2 := key b a
  rw [hσ] at k1
  exact Units.ext (mul_right_cancel₀ ht (k1.trans (by rw [k2]; ring)))

end Twists

section Lattice

open VecG (scalarIso mat_scalarIso scalarTwist Lattice expForm expForm_cocycle signForm signForm_cocycle)


/-- The tensorator multiplied by `exp (a₁ b₂)` is a positive monoidal auto-equivalence of a
semisimple C*-tensor category with infinitely many simple objects, and it is not monoidally
isomorphic to the identity functor: positive auto-equivalences need not be trivial. -/
theorem isPositiveMonoidalAutoequivalence_expForm :
    IsPositiveMonoidalAutoequivalence (scalarTwist expForm expForm_cocycle).functor ∧
      ∀ η : (scalarTwist expForm expForm_cocycle).functor ≅ 𝟭 Lattice,
        ¬ NatTrans.IsMonoidal η.hom := by
  refine ⟨?_, fun η hη => ?_⟩
  swap
  · have e := congrArg Units.val (symm_of_monoidalIso_id expForm expForm_cocycle η
      (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)))
    simp [expForm] at e
    have e' := congrArg (fun z : ℂ => ‖z‖) e
    simp [Complex.norm_exp] at e'
  refine ⟨TensorTwist.monoidal (scalarTwist expForm expForm_cocycle), fun X Y => ?_,
    Iso.refl _, ?_⟩
  · let s : X.ι × Y.ι → ℂ := fun p =>
      (Real.exp (((X.deg p.1).toAdd.1 : ℝ) * (Y.deg p.2).toAdd.2 / 2) : ℂ)
    let g : X ⊗ Y ⟶ X ⊗ Y := VecG.mono (Equiv.refl (X.ι × Y.ι)) (fun _ => rfl) s
    refine ⟨g, ?_⟩
    apply VecG.hom_ext
    intro p q
    change VecG.mat (scalarIso expForm X Y).hom p q = VecG.mat (g ≫ VecG.adjoint g) p q
    refine (mat_scalarIso expForm X Y p q).trans (Eq.trans ?_
      (VecG.mat_mono_comp _ _ _ (VecG.adjoint g) p q).symm)
    change _ = s p * VecG.mat (VecG.adjoint g) p q
    rw [VecG.mat_adjoint_apply]
    change _ = s p * star (if q = p then s q else 0)
    by_cases hpq : p = q
    · subst hpq
      simp only [if_true, s, expForm, Units.val_mk0, Complex.star_def,
        Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add, add_halves]
    · simp [hpq, Ne.symm hpq]
  · exact (inferInstance : NatTrans.IsMonoidal (𝟙 (scalarTwist expForm expForm_cocycle).functor))

/-- Non-example: the tensorator multiplied by `(-1) ^ (a₁ b₂)` has self-adjoint components and
is not a positive monoidal auto-equivalence, even up to monoidal isomorphism. -/
theorem not_isPositiveMonoidalAutoequivalence_signForm :
    (∀ X Y : Lattice, dagger ((scalarTwist signForm signForm_cocycle).iso X Y).hom =
        ((scalarTwist signForm signForm_cocycle).iso X Y).hom) ∧
      ¬ IsPositiveMonoidalAutoequivalence (scalarTwist signForm signForm_cocycle).functor := by
  refine ⟨fun X Y => ?_, fun hP => ?_⟩
  · apply VecG.hom_ext
    intro p q
    change VecG.mat (VecG.adjoint (scalarIso signForm X Y).hom) p q =
      VecG.mat (scalarIso signForm X Y).hom p q
    rw [VecG.mat_adjoint_apply, mat_scalarIso, mat_scalarIso]
    by_cases hpq : p = q
    · subst hpq
      simp [signForm]
    · simp [hpq, Ne.symm hpq]
  · obtain ⟨r, hr, e⟩ := ratio_pos_of_isPositive signForm signForm_cocycle hP
      (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1))
    simp [signForm] at e
    have e' := congrArg Complex.re e
    simp at e'
    linarith

end Lattice

end TensorCat.CStarTensorSanity

end
