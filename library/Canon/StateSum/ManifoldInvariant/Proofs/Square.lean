import Canon.Bridge.Proofs.StateSum.ManifoldInvariant
import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.Bridge.Proofs.TensorCat.SphericalFusion
import Canon.Bridge.Proofs.TensorCat.Unitary
import Canon.Lemmas.Manifold.Orientation.PreservesId
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.ReshetikhinTuraev.Proofs

/-!
# The state sum of a modular category and the two Reshetikhin–Turaev values

For a modular category of this library the theorem of the other part of the library on the state sum of a
modular category gives, on a closed connected oriented manifold, values `x`, `x'` of the two
orientations with `x * x'` the only state sum invariant, and `x'` the conjugate of `x` for a
unitary category with positive dimensions.

## Main results

* `StateSum.exists_otherValues_isManifoldInvariant_iff`
* `StateSum.exists_otherValues_isManifoldInvariant_iff_norm`
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace StateSum

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
  (o : Manifold.Orientation (𝓡∂ 3) M)

section Square

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [PivotalCategoryB C]
  (h : TensorCat.IsModular k (TensorCat.pivotalTwist C pivotalIso pivotalIso_naturality))
  (hsplit : ∀ X : C, Simple X → IsSimpleObject k X)

include h hsplit

/-- In a modular category of this library the values of the other part of the library of the two
orientations have the state sum invariant as their product. -/
theorem exists_otherValues_isManifoldInvariant_iff {D : k}
    (hD : D ^ 2 = TensorCat.premodularDim k (TensorCat.pivotalTwist C
      pivotalIso pivotalIso_naturality))
    [Fintype (Canon.SimpleClass C)] [Canon.HasScalarEnd_o k (𝟙_ C)]
    [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep] :
    letI := TensorCat.toOtherRibbonCategory _ h.1.2
    haveI := h.toOtherModular
    ∃ x x' : k,
      Canon.IsReshetikhinTuraevValue k C D (Manifold.OverEuclidean.orientation 3 o).toOther x ∧
      Canon.IsReshetikhinTuraevValue k C D
          (-(Manifold.OverEuclidean.orientation 3 o).toOther) x' ∧
      ∀ z : k, IsManifoldInvariant k C M o z ↔ z = x * x' := by
  classical
  let R := TensorCat.toOtherRibbonCategory _ h.1.2
  have hmod := h.toOtherModular
  have hF : TensorCat.IsFusion k C := h.1.1
  have hS := TensorCat.isSpherical_of_isRibbon_pivotalTwist h.1.2
  have hA := CategoryTheory.IsAdditiveSpherical.of_isFusion k (C := C)
  have hD' : D ^ 2 = Canon.sphericalDim k C :=
    hD.trans (TensorCat.otherSphericalDim_eq k h.1.2 h.1).symm
  have hne : IsAdditiveSpherical.categoryDim k C ≠ 0 := by
    have hne' := Canon.sphericalDim_ne_zero_of_isModularCategory (k := k) (C := C)
    rw [TensorCat.categoryDim_eq_otherSphericalDim k hsplit]
    convert hne' using 3
    exact (TensorCat.pivotalCategory_toOtherRibbonCategory h.1.2).symm
  obtain ⟨-, hall, -⟩ := Canon.stateSum_eq_mul_reshetikhinTuraev_proved.{w, v, u}
    (Manifold.OverEuclidean 3 M) (Manifold.OverEuclidean.orientation 3 o).toOther
  obtain ⟨⟨x, hx⟩, ⟨x', hx'⟩, heq⟩ := hall k C D hD'
  refine ⟨x, x', hx, hx', ?_⟩
  have hfs := Canon.isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have hp : ∀ X : C, Canon.PivotalCategory.pivotalIso X = pivotalIso X := fun X =>
    congrArg (fun P : Canon.PivotalCategory C => P.pivotalIso X)
      (TensorCat.pivotalCategory_toOtherRibbonCategory h.1.2)
  exact isManifoldInvariant_iff_eq_of_forall_other_stateSum hp
    (Canon.isCompleteSimpleFamily_rep k (C := C))
    (TensorCat.isFiniteSemisimpleSpherical_of_isFusion k hsplit) hne o
    fun n T e hT => heq x x' hx hx' n T e hT

end Square

section Norm

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [PivotalCategoryB C] [TensorCat.IsFusion ℂ C] [TensorCat.DaggerCategory C]
  [TensorCat.IsUnitaryBraidedFusion C]
  (h : TensorCat.IsModular ℂ (TensorCat.pivotalTwist C pivotalIso pivotalIso_naturality))
  (hpos : TensorCat.IsPositiveSpherical maxCyclotomicReal.toReal C)

include h hpos

/-- In a unitary modular category of this library with positive dimensions the value of the
reversed orientation is the conjugate, and the state sum invariant is the square of the absolute
value. -/
theorem exists_otherValues_isManifoldInvariant_iff_norm {D : ℂ}
    (hD : D ^ 2 = TensorCat.premodularDim ℂ (TensorCat.pivotalTwist C
      pivotalIso pivotalIso_naturality))
    [Fintype (Canon.SimpleClass C)] [Canon.HasScalarEnd_o ℂ (𝟙_ C)]
    [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o ℂ s.rep] :
    letI := TensorCat.toOtherRibbonCategory _ h.1.2
    haveI := h.toOtherModular
    ∃ x : ℂ,
      Canon.IsReshetikhinTuraevValue ℂ C D (Manifold.OverEuclidean.orientation 3 o).toOther x ∧
      Canon.IsReshetikhinTuraevValue ℂ C D (-(Manifold.OverEuclidean.orientation 3 o).toOther)
          (starRingEnd ℂ x) ∧
      ∀ z : ℂ, IsManifoldInvariant ℂ C M o z ↔ z = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  classical
  have hsplit : ∀ X : C, Simple X → IsSimpleObject ℂ X := fun X hX =>
    (isSimpleObject_iff_simple_of_isSemisimple ℂ X).2 hX
  let R := TensorCat.toOtherRibbonCategory _ h.1.2
  have hmod := h.toOtherModular
  have hD' : D ^ 2 = Canon.sphericalDim ℂ C :=
    hD.trans (TensorCat.otherSphericalDim_eq ℂ h.1.2 h.1).symm
  have hpos' : Canon.HasPositiveDimensions C := by
    have h' := hpos.hasPositiveDimensions
    rwa [← TensorCat.pivotalCategory_toOtherRibbonCategory h.1.2] at h'
  obtain ⟨x, x', hx, hx', hiff⟩ := exists_otherValues_isManifoldInvariant_iff o h hsplit hD
  obtain ⟨-, -, hall⟩ := Canon.stateSum_eq_mul_reshetikhinTuraev_proved.{0, v, u}
    (Manifold.OverEuclidean 3 M) (Manifold.OverEuclidean.orientation 3 o).toOther
  obtain ⟨rfl, -⟩ := hall C D (TensorCat.isUnitary_other C) hpos' hD' x x' hx hx'
  refine ⟨x, hx, hx', fun z => (hiff z).trans ?_⟩
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

end Norm

end StateSum
