/-
The invariant of integral homology spheres given by full twist forms.
-/
import Canon.Hopf.Clasp
import Canon.Hopf.UniversalInvariant
import Canon.Kirby.Surgery
import Canon.Published3.Tangle.SignFramedClosure

/-!
# The invariant of integral homology spheres given by full twist forms

Let `A` be a ribbon Hopf algebra with full twist forms `T₊` and `T₋`.  Every oriented integral
homology sphere `M` is obtained from the 3-sphere by surgery along the framed link
`L(T; ε₁, …, εₙ)` of a bottom tangle `T` with zero linking matrix and of signs `ε₁, …, εₙ`, and the
universal invariant `J_T` of the tangle gives the invariant `J_M = (T_ε₁ ⊗ ⋯ ⊗ T_εₙ)(J_T)` of the
sphere.

* `Published3.IsFullTwistInvariant k R v T₊ T₋ M o x`: the scalar `x` is a value of the invariant of
  the oriented manifold `(M, o)`.
-/

open TensorProduct
open scoped Manifold

namespace Published3

variable (k : Type*) {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The scalar `x` is a value of the invariant `J_M` of the oriented integral homology 3-sphere
`(M, o)`, for a ribbon Hopf algebra `A` with universal R-matrix `R`, ribbon element `v` and full
twist forms `T₊` and `T₋`: there are a bottom tangle `T` with zero linking matrix, drawn by a sliced
word `w`, and signs `ε₁, …, εₙ` such that surgery on the 3-sphere along the framed link
`L(T; ε₁, …, εₙ)` gives `(M, o)`, and `x = (T_ε₁ ⊗ ⋯ ⊗ T_εₙ)(J_T)` for the universal invariant `J_T`
of the tangle.

See more: habiro-le-unified-simple-lie p.24
Convention: a relation between the manifold and a scalar, not a function: that every integral homology sphere has exactly one value is the proposition of the source; other manifolds have no value, and there is none when `T₊` and `T₋` are not full twist forms. -/
def IsFullTwistInvariant (R : A ⊗[k] A) (v : A) (Tp Tm : A →ₗ[k] k) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M)
    (x : k) : Prop :=
  Hopf.IsFullTwistForms k R v Tp Tm ∧
    ∃ (n : ℕ) (w : List (List Diagram.Elementary)) (ε : Fin n → ℤˣ)
      (K : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      IsSignFramedClosure w ε K ∧ Kirby.IsSurgery K M o ∧
        Hopf.twistFormInvariant k R v Tp Tm w ε = x

end Published3
