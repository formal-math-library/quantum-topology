/-
Collars of the ends of a manifold that is given without its boundary, and gluing along them.
-/
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Gluing along collars of ends

Let `φ` be a diffeomorphism of a boundary piece `F` of one manifold onto a boundary piece `G` of
another one.  Identifying `F` with `G` by `φ` gives a manifold `M`, whose smooth structure near the
seam comes from collars of `F` and of `G`.  When each of the two manifolds is prolonged over the
seam by the collar of the other one, `M` is the union of two open pieces `A` and `B`, which overlap
in a cylinder `F × ℝ`.  In this form only the interiors of the two manifolds are needed.

## Main definitions

* `Published2.Collar.IsEndCollar J I c`: the map `c : F × ℝ → A` is a collar of an end of `A`, the
  end at which the boundary piece `F` is missing.
* `Published2.Collar.IsGluing I a b φ i j`: the maps `i : A → M` and `j : B → M` exhibit `M` as
  `A ∪_φ B`, glued along the end collars `a` and `b` by the diffeomorphism `φ`.
* `Published2.Collar.IsOrientedGluing oA oB oM a b φ i j`: the same for oriented manifolds.
-/

open scoped Manifold ContDiff
open Set Function

namespace Published2.Collar

variable {E H E₁ H₁ E₂ H₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H₁ F]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H₂ G]
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The map `c : F × ℝ → A` is a **collar of an end** of the smooth manifold `A`: a diffeomorphism
of the cylinder over the manifold `F` onto an open part of `A`, whose positive half `F × [0, ∞)` is
properly embedded, that is, closed in `A`.  Its far end leaves `A`: there `A` lacks a boundary piece
`F`, of which `c` is a collar.

Original citation: Siebenmann, The Obstruction to Finding a Boundary for an Open Manifold of Dimension Greater than Five.
See more: Guilbault, Ends, shapes, and boundaries in manifold topology and geometric group theory,
arXiv:1210.6741, Section 5.2 (after Siebenmann, 1965)
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Section 5.3.2
Convention: the boundary piece is missing from the manifold, so the collar is an open cylinder, with heights that increase towards the missing boundary; no orientation is chosen. -/
structure IsEndCollar (J : ModelWithCorners ℝ E₁ H₁) (I : ModelWithCorners ℝ E H)
    [IsManifold J ∞ F] [IsManifold I ∞ A] (c : F × ℝ → A) : Prop where
  /-- The map is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ c
  /-- The map is injective. -/
  injective : Injective c
  /-- The positive half of the cylinder has a closed image. -/
  isClosed_image : IsClosed (c '' {p | 0 ≤ p.2})

variable {J₁ : ModelWithCorners ℝ E₁ H₁} {J₂ : ModelWithCorners ℝ E₂ H₂}

/-- The maps `i : A → M` and `j : B → M` exhibit the smooth manifold `M` as the manifold `A ∪_φ B`
**glued from `A` and `B`** along a common boundary.  The manifolds `A` and `B` are given without the
boundary pieces `F` and `G`, with collars `a` and `b` of these pieces, and `φ` is the diffeomorphism
of `F` onto `G` along which the boundaries are glued.  The maps `i` and `j` are diffeomorphisms onto
open parts of `M`, which together cover `M`.  Each part reaches over the seam as far as the collar
of the other one: the point of the first collar at the height `t` over `p` is the point of the
second collar at the height `-t` over `φ p`, and no other points are identified.

See more: schommer-pries-thesis-2d-extended-tqft p.203
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Section 7.2, Proposition 7.5
and oriented version
See more: standard textbooks
Convention: each piece is given without its boundary, and the two overlap in the cylinder `F × ℝ`, the two-sided collar of the seam; the seam is the level `0`. -/
structure IsGluing [IsManifold J₁ ∞ F] [IsManifold J₂ ∞ G] (I : ModelWithCorners ℝ E H)
    [IsManifold I ∞ A] [IsManifold I ∞ B] [IsManifold I ∞ M] (a : F × ℝ → A) (b : G × ℝ → B)
    (φ : F ≃ₘ^∞⟮J₁, J₂⟯ G) (i : A → M) (j : B → M) : Prop where
  /-- The first piece has a collar of the boundary piece `F`. -/
  isEndCollar_left : IsEndCollar J₁ I a
  /-- The second piece has a collar of the boundary piece `G`. -/
  isEndCollar_right : IsEndCollar J₂ I b
  /-- The inclusion of the first piece is a local diffeomorphism. -/
  isLocalDiffeomorph_left : IsLocalDiffeomorph I I ∞ i
  /-- The inclusion of the second piece is a local diffeomorphism. -/
  isLocalDiffeomorph_right : IsLocalDiffeomorph I I ∞ j
  /-- The inclusion of the first piece is injective. -/
  injective_left : Injective i
  /-- The inclusion of the second piece is injective. -/
  injective_right : Injective j
  /-- The two pieces cover the manifold. -/
  range_union_range : range i ∪ range j = univ
  /-- The two pieces are identified along their collars, with opposite heights, by `φ`. -/
  apply_eq_apply_iff (x : A) (y : B) : i x = j y ↔ ∃ p t, a (p, t) = x ∧ b (φ p, -t) = y

variable {I : ModelWithCorners ℝ E H} [IsManifold J₁ ∞ F] [IsManifold J₂ ∞ G] [IsManifold I ∞ A]
  [IsManifold I ∞ B] [IsManifold I ∞ M]

/-- The maps `i : A → M` and `j : B → M` exhibit the **oriented manifold** `M` as `A ∪_φ B`, glued
from the oriented manifolds `A` and `B`: it is glued from them in the sense of
`Published2.Collar.IsGluing`, and both inclusions preserve orientation.

See more: carqueville-runkel-introductory-lectures-tqft p.9
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Section 7.2, Proposition 7.5
and oriented version
See more: standard textbooks -/
structure IsOrientedGluing (oA : Manifold.Orientation I A) (oB : Manifold.Orientation I B)
    (oM : Manifold.Orientation I M) (a : F × ℝ → A) (b : G × ℝ → B) (φ : F ≃ₘ^∞⟮J₁, J₂⟯ G)
    (i : A → M) (j : B → M) : Prop extends IsGluing I a b φ i j where
  /-- The inclusion of the first piece preserves orientation. -/
  preserves_left : oA.Preserves oM i
  /-- The inclusion of the second piece preserves orientation. -/
  preserves_right : oB.Preserves oM j

end Published2.Collar
