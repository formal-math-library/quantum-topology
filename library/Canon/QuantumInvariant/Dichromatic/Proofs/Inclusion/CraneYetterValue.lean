/-
The invariant of a triangulated four-manifold as a value of the Crane–Yetter invariant.
-/
import Canon.Bridge.Proofs.CraneYetter.Invariant
import Canon.Bridge.Proofs.TensorCat.Ribbon
import Canon.HandleCalculus.CraneYetterInvariant

/-!
# Triangulations give values of the Crane–Yetter invariant

The invariant of the combinatorial manifold of a triangulation of class `C¹`, scaled by the power
of the dimension of the category, is a value of the Crane–Yetter invariant of the manifold.

## Main results

* `HandleCalculus.Inclusion.isCraneYetterInvariant_combinatorial`
-/

open CategoryTheory MonoidalCategory
open scoped Manifold

universe w v u

namespace HandleCalculus.Inclusion

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.IsFusionCategory k C] [Finite (Canon.SimpleClass C)]
  [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep] [Canon.HasScalarEnd_o k (𝟙_ C)]
  {θ : 𝟭 C ≅ 𝟭 C} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I 1 W] {o : Manifold.Orientation I W}

open Classical in
/-- The scaled invariant of a triangulation of class `C¹` with a fundamental orientation is a
value of the Crane–Yetter invariant. -/
theorem isCraneYetterInvariant_combinatorial (hP : TensorCat.IsPremodular k θ)
    {T : TriangulationB W} (hT : T.IsOfClass I 1)
    (hM : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex)
    (oT : T.Orientation 4) (hoT : Manifold.IsFundamentalCycle o oT.singularChain) :
    letI := TensorCat.toOtherRibbonCategory θ hP.2
    ∀ [NeZero (Canon.sphericalDim k C)],
      IsCraneYetterInvariant k θ W o
        (Canon.craneYetterInvariant k C
            (CraneYetter.Bridge.combinatorialFourManifold T hM oT) *
          Canon.sphericalDim k C ^ (1 - AlgebraicTopology.eulerCharacteristic W)) := by
  let _ := TensorCat.toOtherRibbonCategory θ hP.2
  intro _
  exact ⟨T, _, hT, CraneYetter.Bridge.isStateSum_craneYetterInvariant hM hP oT hoT,
    congrArg (fun N : k => _ * N ^ (1 - AlgebraicTopology.eulerCharacteristic W))
      (TensorCat.otherSphericalDim_eq k hP.2 hP)⟩

end HandleCalculus.Inclusion
