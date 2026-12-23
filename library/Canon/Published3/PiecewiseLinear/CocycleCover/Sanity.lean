/-
Tests of the covering given by a 1-cocycle.
-/
import Canon.Lemmas.Links3.Covering.EdgeCocycle
import Canon.Published3.PiecewiseLinear.CocycleCover
import Mathlib.Data.ZMod.Basic

/-!
# Tests of the covering given by a 1-cocycle

The covering is tested on all gluings, and on one tetrahedron with its corners rotated modulo `4`,
whose 1-cocycle `j - i` with values in `ℤ/4` gives a covering by four tetrahedra.
-/

namespace Published3

section

variable {τ A : Type} [AddCommGroup A] {g : TetrahedralGluing τ} {c : τ → Fin 4 → Fin 4 → A}

/-- The cocycle is exact on the covering that it gives, and it is the coboundary of a function on
the vertices that the deck translation by `b` changes by `b`. -/
theorem exists_equivariant_primitive (hc : IsEdgeCocycle g c) : ∃ h : hc.cover.space → A,
    (∀ t i j, c t.1 i j = h (hc.cover.vertex t j) - h (hc.cover.vertex t i)) ∧
      ∀ (b : A) t i, h (hc.translate b (hc.cover.vertex t i)) = b + h (hc.cover.vertex t i) :=
  hc.exists_primitive

/-- For an ordered gluing, the projection is a covering map, and the group of coefficients acts by
deck translations, simply transitively on each fibre. -/
theorem isAddQuotientCoveringMap (hc : IsEdgeCocycle g c) (hg : g.IsOrdered) :
    IsAddQuotientCoveringMap hc.proj A :=
  hc.isAddQuotientCoveringMap_proj_of_isOrdered hg

/-- For an ordered gluing, this covering is the covering of a singular cocycle
(`Published3.IsCocycleCover`) that has the values of the simplicial one on the edges. -/
theorem exists_isCocycleCover (hc : IsEdgeCocycle g c) (hg : g.IsOrdered) :
    ∃ (p : C(hc.cover.space, g.space)) (a : AlgebraicTopology.singularCochain g.space A 1)
      (b : hc.cover.space → A), ⇑p = hc.proj ∧ IsCocycleCover p a b ∧
        (∀ s x, b (hc.translate s x) = s + b x) ∧
        ∀ t i j, a (Links.EdgeCocycle.edge g t i j) = c t i j :=
  Links.EdgeCocycle.exists_isCocycleCover_proj hc hg

/-- The cocycle `0` gives the disjoint union of copies of the space. -/
theorem cover_zero (hc : IsEdgeCocycle g (fun _ _ _ => (0 : A))) (t : τ) (s : A) (a : Fin 4) :
    hc.cover.partner ((t, s), a) = (((g.partner (t, a)).1, s), (g.partner (t, a)).2) := by
  simp [IsEdgeCocycle.cover, IsEdgeCocycle.shift]

end

/-- The difference of two corners modulo `4` is a 1-cocycle on the tetrahedron glued by rotations.
-/
theorem isEdgeCocycle_sub :
    IsEdgeCocycle rotationGluing fun _ i j => ((j : ℕ) - (i : ℕ) : ZMod 4) :=
  ⟨by decide, by decide⟩

/-- This cocycle gives a covering by four tetrahedra, with `ℤ/4` as its deck group. -/
theorem isAddQuotientCoveringMap_rotation :
    IsAddQuotientCoveringMap isEdgeCocycle_sub.proj (ZMod 4) :=
  isEdgeCocycle_sub.isAddQuotientCoveringMap_proj
    (fun _ F => if F = {1, 3} ∨ F = {3, 0} ∨ F = {3} then 3 else
      if F = {2, 3} ∨ F = {2, 3, 0} ∨ F = {2} then 2 else
        if F = {1, 2} ∨ F = {1, 2, 3} ∨ F = {1, 2, 0} ∨ F = {1} then 1 else 0)
    (by decide) (by decide)

end Published3
