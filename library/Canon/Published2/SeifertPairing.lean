/-
The Seifert pairing of a Seifert surface.
-/
import Canon.Knot.SeifertMatrix
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# The Seifert pairing

A closed curve on an oriented surface `F` in `ℝ³` can be pushed off the surface to its positive
side.  The linking numbers of the closed curves of `F` with the curves pushed off make a bilinear
form on the first homology of `F`.

## Main definition

* `Published2.IsSeifertPairing L F ν V`: `V` is the Seifert pairing of the Seifert surface `F` of
  the link `L`.

The matrices of this form are the Seifert matrices `Knot.IsSeifertMatrix`.
-/

open scoped Manifold ContDiff Topology

namespace Published2

/-- Let `F` be a compact connected oriented surface in `ℝ³` with boundary the link `L`, and `ν` its
positive unit normal field.  The bilinear form `V` on the first homology of `F` is the **Seifert
pairing** of `F`: for closed curves `a` and `b` of `F` that are smooth in `ℝ³`, the value of `V` at
their classes is the linking number of `a` with the push-off of `b` by `ε` along `ν`, for every
small enough `ε > 0`.

See more: livingston-survey-knot-concordance p.4
Convention: the link has any number of components, and with none the surface is closed and `ν` orients it; the first homology is the abelianised fundamental group at a base point, in which every closed curve has a class. -/
structure IsSeifertPairing {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3)))
    (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) {x₀ : F}
    (V : LinearMap.BilinForm ℤ (Additive (Abelianization (FundamentalGroup F x₀)))) : Prop where
  /-- The surface is a Seifert surface of the link, with positive unit normal field `ν`. -/
  isOrientedSurface : Knot.IsSeifertMatrix.IsOrientedSurface L F ν
  /-- The form takes the linking numbers of curves with curves pushed off as its values. -/
  apply_eq (a b : C(Circle, F)) (g h : FundamentalGroup F x₀)
    (ha : ContDiff ℝ ∞ fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hb : ContDiff ℝ ∞ fun t : ℝ => (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hg : FundamentalGroup.RepresentsLoop g a) (hh : FundamentalGroup.RepresentsLoop h b) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      V (Additive.ofMul (Abelianization.of g)) (Additive.ofMul (Abelianization.of h)) =
        Knot.curveLinkingNumber (fun t => a (Circle.exp t))
          (Knot.IsSeifertMatrix.pushOff ν ε fun t => b (Circle.exp t))

end Published2
