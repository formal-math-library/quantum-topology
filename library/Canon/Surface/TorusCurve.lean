/-
The slope of a simple closed curve on the torus.
-/
import Canon.Surface.Curve
import Canon.Algebra.Slope
import Canon.Skein.Torus.Basic
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.RingTheory.Coprime.Basic

/-!
# Curves and slopes on the torus

The torus is `Circle × Circle`, and `torusCurve p q` is its closed curve `z ↦ (z ^ p, z ^ q)`.
The meridian `μ` runs once along the first factor and its
longitude `λ` once along the second, and the two classes form a basis of the first homology
group `H₁(T; ℤ)`.

## Main definitions

* `Surface.HasTorusSlope C r`: the simple closed curve `C` has the slope `r ∈ ℚ ∪ {∞}`.
-/

noncomputable section

open CategoryTheory AlgebraicTopology Topology

namespace Surface

/-- What a loop on the torus does to first singular homology with integer coefficients: the
homomorphism `H₁(S¹; ℤ) → H₁(T; ℤ)`.  As `H₁(S¹; ℤ)` is infinite cyclic, it is the same thing as
the class of the loop, once a fundamental class of the circle is fixed. -/
def torusLoopHomology (γ : C(Circle, Circle × Circle)) :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom γ)

/-- The simple closed curve `C` of the standard torus `T = S¹ × S¹` *has slope* `r ∈ ℚ ∪ {∞}`:
there are coprime integers `p` and `q` with `r = p / q`, read as `∞` when `q = 0`, such that every
parametrisation of `C` by an embedding of the circle, in whichever direction it runs, represents
the class `p μ + q λ` or its negative in `H₁(T; ℤ)`.  Here `μ = torusCurve 1 0` and
`λ = torusCurve 0 1` are the two circle factors of `T`; the torus lies in no three-manifold.

See more: standard textbooks
Convention: `T` is `S¹ × S¹` alone, with `μ` and `λ` its factor circles, so no knot or exterior enters; slope = meridian coordinate `p` over longitude coordinate `q`, so `μ` has slope `∞` and `λ` slope `0`; classes are compared as maps from `H₁(S¹; ℤ)`, fixing no fundamental class. -/
def HasTorusSlope (C : Set (Circle × Circle)) (r : OnePoint ℚ) : Prop :=
  IsSimpleClosedCurve C ∧ ∃ p q : ℤ, IsCoprime p q ∧ Slope.ofPair p q = r ∧
    ∀ γ : C(Circle, Circle × Circle), IsEmbedding γ → Set.range γ = C →
      torusLoopHomology γ =
          p • torusLoopHomology (torusCurve 1 0) + q • torusLoopHomology (torusCurve 0 1) ∨
        torusLoopHomology γ =
          -(p • torusLoopHomology (torusCurve 1 0) + q • torusLoopHomology (torusCurve 0 1))

end Surface
