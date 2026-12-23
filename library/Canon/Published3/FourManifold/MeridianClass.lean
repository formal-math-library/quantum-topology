/-
Meridians of surfaces in the fundamental group of their complement.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Published3.FourManifold.Meridian
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Meridian classes

The small circles in the normal fibre over a simple point `x` of a surface in a 4-manifold are
freely homotopic in the complement of the surface.  The elements of the fundamental group of the
complement that they represent are the meridians of the surface at `x`; they form a conjugacy
class.

## Main definitions

* `Published3.coreUnion F`: the union of the surfaces that are thickened by the maps `F i`.
* `Published3.IsMeridianClass F i x g`: the element `g` is a meridian of the surface `i` at `x`.
-/

open Filter Topology

namespace Published3

variable {ι : Type*} {S : ι → Type*} {M : Type*}

/-- The union of the surfaces `F i (S i × 0)` with the thickenings `F i`. -/
def coreUnion (F : ∀ i, S i × ℂ → M) : Set M := ⋃ i, Set.range fun y => F i (y, 0)

/-- The element `g` of the fundamental group of the complement of the thickened surfaces `F i` is a
**meridian** of the surface `i` at its point `x`.  This means that the map `F i` is a tubular
neighbourhood of the surface near `x`, which meets no other sheet, and that `g` is represented by
every small circle in the normal fibre over `x`, run through once and joined to the base point by
some path.

See more: cot-knot-concordance-whitney p.56
Original citation: Freedman, Quinn, Topology of 4-manifolds.
See more: standard notion (Krushkal, Teichner, Alexander duality, gropes and link homotopy, arXiv:math/9705222,
Section 4, proof of Theorem 1, Step 2; Meier, Zupan, Bridge trisections of knotted surfaces in S^4,
arXiv:1507.08370)
Convention: the circle runs counterclockwise in the fibre `{x} × ℂ`; as the path to the base point is free, the meridians at `x` form a conjugacy class; there is none at a double point, nor at a boundary point of a surface that ends in the interior of `M`. -/
structure IsMeridianClass [∀ i, TopologicalSpace (S i)] [TopologicalSpace M]
    (F : ∀ i, S i × ℂ → M) (i : ι) (x : S i) {p : ↥(coreUnion F)ᶜ}
    (g : FundamentalGroup ↥(coreUnion F)ᶜ p) : Prop where
  /-- Near `(x, 0)` the map `F i` is a homeomorphism onto an open subset of `M`. -/
  isLocalHomeomorphOn : IsLocalHomeomorphOn (F i) {(x, 0)}
  /-- There the surfaces are the core alone, and none of its points is a double point. -/
  eventually_eq : ∀ᶠ q in 𝓝 (x, (0 : ℂ)), ∀ (j : ι) (y : S j), F j (y, 0) = F i q →
    (⟨j, y, 0⟩ : Σ j, S j × ℂ) = ⟨i, q⟩
  /-- The small circles over `x` represent `g` in the complement. -/
  representsLoop : ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ c : C(Circle, ↥(coreUnion F)ᶜ),
    (∀ t : ℝ, (c (Circle.exp (2 * Real.pi * t)) : M) = meridianLoop (F i) x r t) ∧
      FundamentalGroup.RepresentsLoop g c

end Published3
