import Canon.Other.Proofs.Knot.Framed.FramingNumber
import Canon.Other.Proofs.Manifold.IntegralForm
import Canon.Other.Proofs.Manifold.Surgery.Gluing
import Mathlib.Data.ZMod.Basic

/-!
# The Rokhlin invariant of an integral homology 3-sphere

An integral homology sphere is surgery on a framed link in the 3-sphere with even unimodular
linking matrix. The trace of the surgery is then a smooth simply connected spin 4-manifold whose
intersection form is the linking matrix, so the invariant is an eighth of the signature, mod 2.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

/-- The value `μ` is an eighth of the signature, modulo two, of the even unimodular form `A`. -/
def IntegralForm.HasRokhlinValue {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ)
    (μ : ZMod 2) : Prop :=
  IntegralForm.IsEven A ∧ IntegralForm.IsUnimodular A ∧
    ∃ k : ℤ, IntegralForm.signature A = 8 * k ∧ μ = (k : ZMod 2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The value `μ` is the Rokhlin invariant of the oriented homology sphere: for some framed link
with even unimodular linking matrix, surgery on which gives the manifold, the signature of that
matrix is `8 k` with `k` reducing to `μ` mod `2`.

-/
def IsRokhlinInvariant (o : ManifoldOrientation (𝓡 3) M) (μ : ZMod 2) : Prop :=
  ∃ F : SpatialFramedLink, F.toLink.IsIntegralSurgery F.framingNumber o ∧
    IntegralForm.HasRokhlinValue F.linkingMatrix μ

end Canon
