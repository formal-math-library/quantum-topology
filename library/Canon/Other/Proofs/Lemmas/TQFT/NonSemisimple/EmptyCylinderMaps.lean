import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationEnds
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.CylinderSum
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelSum
import Canon.Other.Proofs.TQFT.NonSemisimple.GradedStateSpace

/-!
# Relabellings of empty surfaces and weights of composites

A diffeomorphism of empty surfaces is a relabelling, and over a surface without first cohomology
the weights of composed cobordisms add.

## Main results

* `Canon.DecoratedSurface.Relabelling.ofIsEmpty`;
* `Canon.weight_of_isComposite`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {r : ℕ} [r.AtLeastTwo]

open DecoratedCobordism

namespace DecoratedSurface

/-- A diffeomorphism of empty surfaces is a relabelling. -/
def Relabelling.ofIsEmpty {A B : DecoratedSurface r} [IsEmpty A.surface.carrier]
    [IsEmpty B.surface.carrier]
    (f : A.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ B.surface.carrier)
    (hf : IsOrientationPreserving A.surface.orientation B.surface.orientation f) :
    Relabelling A B where
  toDiffeomorph := f
  preserves := hf
  pointEquiv :=
    have : IsEmpty (Fin A.numPoints) := Function.isEmpty fun i ↦ (A.point i).proj
    have : IsEmpty (Fin B.numPoints) := Function.isEmpty fun i ↦ (B.point i).proj
    Equiv.equivOfIsEmpty _ _
  range_basePoint := Set.ext fun x ↦ isEmptyElim x
  point_eq p := isEmptyElim (A.point p).proj
  sign_eq p := isEmptyElim (A.point p).proj
  colour_eq p := isEmptyElim (A.point p).proj
  omega_eq g h _ := by
    obtain ⟨c, hc⟩ := RelativeCohomologyOne.mk_surjective B.omega
    obtain ⟨d, hd⟩ := RelativeCohomologyOne.mk_surjective
      (RelativeCohomologyOne.map g h A.omega)
    rw [← hc, ← hd]
    exact congrArg RelativeCohomologyOne.mk (Subtype.ext (funext fun σ ↦
      isEmptyElim (σ (stdSimplex.vertex 0)).1))
  lagrangian_eq := Submodule.ext fun u ↦ by
    rw [Subsingleton.elim u 0]
    exact iff_of_true (zero_mem _) (zero_mem _)

end DecoratedSurface

/-- Over a surface without first cohomology the weights of composed cobordisms add. -/
lemma weight_of_isComposite {R S T : DecoratedSurface r}
    [Subsingleton (RealFirstCohomology S.surface.carrier)] {M : DecoratedCobordism R S}
    {N : DecoratedCobordism S T} {K : DecoratedCobordism R T} (h : IsComposite M N K) :
    K.weight = M.weight + N.weight := by
  obtain ⟨N₁, N₂, N', h₁, h₂, h', hw, -⟩ := h
  rw [h'.1, hw, h₁.1, h₂.1,
    Subsingleton.elim (N₁.bordism.pushLagrangian R.lagrangian) S.lagrangian,
    maslovIndex_self (ClosedOrientedManifold.cupForm_isAlt _), sub_zero]

end Canon

end
