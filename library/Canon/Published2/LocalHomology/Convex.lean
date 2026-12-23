/-
The local homology of a real normed space at its compact convex subsets.
-/
import Canon.Lemmas.Links2.SingularHomology.LocalConvex
import Canon.Published2.LocalHomology.PairMap

/-!
# Local homology of a normed space at a compact convex set

Let `E` be a real normed space and `R` a commutative ring.  For a compact convex subset `K` of `E`
and a point `x` of `K`, the complement of `K` is a deformation retract of the complement of `x`, so
restriction `H_n(E, E ∖ K; R) → H_n(E, E ∖ x; R)` is an isomorphism.  In this way the local homology
modules at the points of `E` are identified with each other, which is how a local orientation at
one point spreads over a ball.  If `x` is an interior point of `K`, then `H_n(E, E ∖ x; R)` is also
the homology of the convex body `K` modulo its frontier.

Relative homology is `TopCat.relativeSingularHomologyFunctor`, and restriction is
`TopCat.localHomologyRestrict`.

## Main definitions

* `Published2.LocalHomology.convexRestrictIso`: the isomorphism
  `H_n(E, E ∖ K; R) ≅ H_n(E, E ∖ x; R)`.
* `Published2.LocalHomology.pointIso`: the isomorphism `H_n(E, E ∖ x; R) ≅ H_n(E, E ∖ y; R)`.
* `Published2.LocalHomology.convexBodyIso`: the isomorphism
  `H_n(K, frontier K; R) ≅ H_n(E, E ∖ x; R)`.
-/

universe u

open CategoryTheory TopCat Set

namespace Published2.LocalHomology

variable (R : Type u) [CommRing R] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Local homology at a compact convex set.**  For a compact convex subset `K` of the real normed
space `E` and a point `x` of `K`, the isomorphism `H_n(E, E ∖ K; R) ≅ H_n(E, E ∖ x; R)` of
`R`-modules, in each degree `n`, whose underlying map is restriction: it is induced by the
inclusion of pairs `(E, E ∖ K) → (E, E ∖ x)`.

See more: standard textbooks -/
noncomputable def convexRestrictIso {K : Set E} (hK : IsCompact K) (hKc : Convex ℝ K) {x : E}
    (hx : x ∈ K) (n : ℤ) :
    (relativeSingularHomologyFunctor R n).obj (pair (of E) Kᶜ) ≅
      (relativeSingularHomologyFunctor R n).obj (pair (of E) {x}ᶜ) :=
  have := LocalConvex.isIso_localHomologyRestrict R hx (hKc.starConvex hx) hK.isBounded n
  asIso (localHomologyRestrict R (of E) (singleton_subset_iff.2 hx) n)

/-- **Local homology at two points.**  For two points `x` and `y` of the real normed space `E`, the
isomorphism `H_n(E, E ∖ x; R) ≅ H_n(E, E ∖ y; R)` of `R`-modules that sends the restriction to `x`
of a class along the segment from `x` to `y`, an element of `H_n(E, E ∖ [x, y]; R)`, to its
restriction to `y`.

See more: standard textbooks -/
noncomputable def pointIso (x y : E) (n : ℤ) :
    (relativeSingularHomologyFunctor R n).obj (pair (of E) {x}ᶜ) ≅
      (relativeSingularHomologyFunctor R n).obj (pair (of E) {y}ᶜ) :=
  have h : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (by fun_prop)
  (convexRestrictIso R h (convex_segment x y) (left_mem_segment ℝ x y) n).symm ≪≫
    convexRestrictIso R h (convex_segment x y) (right_mem_segment ℝ x y) n

/-- **The homology of a convex body modulo its frontier.**  For a compact convex subset `D` of the
real normed space `E` and an interior point `x` of `D`, the isomorphism
`H_n(D, frontier D; R) ≅ H_n(E, E ∖ x; R)` of `R`-modules, in each degree `n`, that is induced by
the inclusion of pairs `(D, frontier D) → (E, E ∖ x)`.

See more: standard textbooks -/
noncomputable def convexBodyIso {D : Set E} (hD : IsCompact D) (hDc : Convex ℝ D) {x : E}
    (hx : x ∈ interior D) (n : ℤ) :
    (relativeSingularHomologyFunctor R n).obj (pair (of D) (Subtype.val ⁻¹' frontier D)) ≅
      (relativeSingularHomologyFunctor R n).obj (pair (of E) {x}ᶜ) :=
  have h : MapsTo (Subtype.val : D → E) (Subtype.val ⁻¹' frontier D) {x}ᶜ := fun _ hp hpx =>
    hp.2 (mem_singleton_iff.1 hpx ▸ hx)
  let incl : pair (of D) (Subtype.val ⁻¹' frontier D) ⟶ pair (of E) {x}ᶜ :=
    pairMap (ofHom ⟨Subtype.val, continuous_subtype_val⟩) h
  have := LocalConvex.isIso_map_frontier R hD hDc hx incl rfl n
  asIso ((relativeSingularHomologyFunctor R n).map incl)

end Published2.LocalHomology
