/-
Hermitian forms on the state space of a surface for which mirror images of links are adjoint.
-/
import Canon.WRT.BHMVSpace

/-!
# Invariant Hermitian forms on the state space of a surface

The state space of a closed oriented surface `F` carries a non-degenerate Hermitian form, and the
framed links of `F × ℝ` act on it by operators. The operator of a link has as its adjoint the
operator of the mirror image of the link, in which `F × ℝ` is turned upside down.

## Main definitions

* `Published3.QuantumRep.IsInvariantForm s A B`: the Hermitian form `B` has this property.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3.QuantumRep

open Skein _root_.WRT

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- The form `B` on the space of the Heegaard splitting `s` is an *invariant Hermitian form*:
`B(w, v)` is the complex conjugate of `B(v, w)`, only the zero vector is orthogonal to all vectors,
and the operator of every framed link `L` of `F × ℝ` is adjoint to the operator of its mirror image
`L'` under `(x, t) ↦ (x, -t)`, that is, `B(op(L) v, w) = B(v, op(L') w)`.

See more: charles-marche-multicurves p.7 ; charles-marche-multicurves p.6
Convention: the form is non-degenerate and need not be positive: at some roots of unity the form of the theory is indefinite; `B` is linear in its first variable, conjugate-linear in the second; `F × ℝ` replaces `F × [0, 1]`; the space is the skein form `BHMVSpace`, at any complex unit `A`; the law is asked for links, which span the skeins. -/
def IsInvariantForm (s : HeegaardSplitting oF g) (A : ℂˣ)
    (B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ) : Prop :=
  (∀ v w, B w v = starRingEnd ℂ (B v w)) ∧ B.Nondegenerate ∧
    ∀ L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L' : Set (F × ℝ)) = Prod.map id (Neg.neg : ℝ → ℝ) '' (L : Set (F × ℝ)) → ∀ v w,
        B (skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) v) w =
          B v (skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') w)

end Published3.QuantumRep
