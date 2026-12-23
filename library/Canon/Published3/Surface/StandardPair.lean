/-
Two systems of curves on a surface in standard position.
-/
import Canon.Published3.Surface.Multicurve
import Canon.Trisection.Diagram

/-!
# Two systems of curves in standard position

The connected sum of `k` copies of `S¹ × S²` has a standard Heegaard diagram of each genus `g ≥ k`:
`k` of the curves are in both systems, and each of the other `g - k` curves of one system has a dual
curve in the other one, which it crosses once.  In a trisection diagram any two of the three systems
of curves are brought into this position by handle slides.

## Main definition

* `Published3.IsStandardPair k α β`: the systems `α` and `β` of `g` curves are in standard position
  with `k` common curves.
-/

namespace Published3

open Set
open scoped Manifold ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The closed curves `a` and `b` on a surface **cross once**: they have exactly one common point,
and they cross transversally there. -/
def CrossOnce (a b : Circle → S) : Prop :=
  ∃ s t : ℝ, a (Circle.exp s) = b (Circle.exp t) ∧ range a ∩ range b = {a (Circle.exp s)} ∧
    LinearIndependent ℝ ![Trisection.velocity a s, Trisection.velocity b t]

/-- Two systems `α` and `β` of `g` curves on a surface are in **standard position** with `k` common
curves.  Each system consists of disjoint smoothly embedded circles, and the curves have partners in
the other system, the curve `β (e i)` being that of `α i`, such that

* partners either are one and the same curve, which happens for `k` of the pairs, or cross once;
* curves that are not partners are disjoint.

When the surface is closed of genus `g` and no system disconnects it, this is the standard Heegaard
diagram of the connected sum of `k` copies of `S¹ × S²`.

See more: standard notion (D. Gay and R. Kirby, Trisecting 4-manifolds, Geom. Topol. 20 (2016), §1)
Convention: a common curve is one subset of the surface with two parametrisations, where pictures show two parallel copies; the curves may be numbered in any way; the surface is arbitrary. -/
structure IsStandardPair {g : ℕ} (k : ℕ) (α β : Fin g → Circle → S) : Prop where
  /-- The first system consists of disjoint embedded circles. -/
  isMulticurve_fst : IsMulticurve ∞ (𝓡 2) α
  /-- The second system consists of disjoint embedded circles. -/
  isMulticurve_snd : IsMulticurve ∞ (𝓡 2) β
  /-- The curves have partners. -/
  exists_partners : ∃ e : Fin g ≃ Fin g,
    {i | range (α i) = range (β (e i))}.ncard = k ∧
      (∀ i, range (α i) ≠ range (β (e i)) → CrossOnce (α i) (β (e i))) ∧
      ∀ i j, j ≠ e i → Disjoint (range (α i)) (range (β j))

end Published3
