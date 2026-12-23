import Canon.Published2.RibbonGraph.Polygon
import Canon.Published2.RibbonGraph.Permutations.Sanity
import Canon.CombinatorialMap.SquareTorus

/-!
# Tests for polygons with their sides glued in pairs
-/

namespace Published2.RibbonGraph.PolygonSanity

open Combinatorics.RibbonGraph Combinatorics.RibbonGraph.BollobasRiordanSanity Equiv Equiv.Perm
open PermutationsSanity

section General

variable {m : ℕ} [NeZero m] (τ : Perm (ZMod m)) (h : ∀ i, τ (τ i) = i) (h' : ∀ i, τ i ≠ i)

/-- Going once around the polygon: from the side `i` the walk that keeps the polygon on its left
goes on along the side `i + 1`. -/
theorem next_symm_flip (i : ZMod m) :
    (polygon τ h h').next.symm ((polygon τ h h').flip i) = i + 1 := by
  rw [Equiv.symm_apply_eq]
  show τ i = τ ((Equiv.addRight 1).symm (i + 1))
  simp

/-- No vertex is isolated. -/
theorem range_vert : (Set.range (polygon τ h h').vert)ᶜ = ∅ :=
  Set.compl_empty_iff.2 (Set.range_eq_univ.2 (vertexOf_surjective _))

/-- The complement of the sides is the interior of the polygon: there is one face. -/
theorem numBoundary_polygon : (polygon τ h h').numBoundary Set.univ = 1 := by
  rw [numBoundary, range_vert, Set.ncard_empty, Nat.add_zero]
  set φ := (polygon τ h h').next * (polygon τ h h').flipOn Set.univ with hφ
  have step : ∀ j, φ (τ j) = τ (j - 1) := fun j => by
    rw [hφ, mul_apply, flipOn_univ]
    show τ ((Equiv.addRight 1).symm (τ (τ j))) = _
    rw [h]
    exact congrArg τ ((Equiv.symm_apply_eq _).2 (sub_add_cancel j 1).symm)
  have steps : ∀ (n : ℕ) j, (φ ^ n) (τ j) = τ (j - n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro j
      rw [pow_succ', mul_apply, ih, step]
      push_cast
      congr 1
      ring
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun p q => ?_⟩, ⟨Quotient.mk _ 0⟩⟩
  obtain ⟨a, rfl⟩ := Quotient.exists_rep p
  obtain ⟨b, rfl⟩ := Quotient.exists_rep q
  obtain ⟨j, rfl⟩ := τ.surjective a
  obtain ⟨k, rfl⟩ := τ.surjective b
  refine Quotient.sound ⟨((j - k).val : ℕ), ?_⟩
  rw [zpow_natCast, steps, ZMod.natCast_zmod_val, sub_sub_cancel]

/-- The surface is connected. -/
theorem numComponentsOn_polygon : (polygon τ h h').numComponentsOn Set.univ = 1 := by
  rw [← card_orbits_add_isolated, range_vert, Set.ncard_empty, Nat.add_zero]
  set S := SameCycle.setoid (polygon τ h h').next ⊔
    SameCycle.setoid ((polygon τ h h').flipOn Set.univ) with hS
  have step : ∀ i, S (i + 1) i := fun i => by
    have h1 : SameCycle (polygon τ h h').next (i + 1) (τ i) := ⟨1, by
      rw [zpow_one, ← next_symm_flip τ h h' i]
      exact Equiv.apply_symm_apply _ _⟩
    have h2 : SameCycle ((polygon τ h h').flipOn Set.univ) i (τ i) := ⟨1, by
      rw [zpow_one, flipOn_univ]
      rfl⟩
    exact S.trans ((le_sup_left : _ ≤ S) h1) ((le_sup_right : _ ≤ S) h2.symm)
  have steps : ∀ n : ℕ, S n 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      exact S.trans (step n) ih
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun p q => ?_⟩, ⟨Quotient.mk _ 0⟩⟩
  obtain ⟨a, rfl⟩ := Quotient.exists_rep p
  obtain ⟨b, rfl⟩ := Quotient.exists_rep q
  have ha := steps a.val
  have hb := steps b.val
  rw [ZMod.natCast_zmod_val] at ha hb
  exact Quotient.sound (S.trans ha (S.symm hb))

/-- The genus of a polygon with `m` sides whose corners are glued to `v` vertices:
`v - m / 2 + 1 = 2 - 2 g`. -/
theorem genus_polygon : Diagram.numCycles (cornerRotation τ) + 2 * (polygon τ h h').genus =
    m / 2 + 1 := by
  have hg := two_mul_genus (polygon τ h h')
  have hE := two_mul_card_edge (polygon τ h h')
  rw [numBoundary_polygon, numComponentsOn_polygon, card_vertex] at hg
  rw [Nat.card_zmod] at hE
  omega

end General

/-- Values: a polygon with opposite sides glued. Two sides give a segment on the sphere, a square
the torus with one vertex, a hexagon the torus with two vertices, and an octagon the surface of
genus two with one vertex. -/
theorem genus_opposite :
    (polygon (m := 2) (Equiv.addRight 1) (by decide) (by decide)).genus = 0 ∧
      (polygon (m := 4) (Equiv.addRight 2) (by decide) (by decide)).genus = 1 ∧
      (polygon (m := 6) (Equiv.addRight 3) (by decide) (by decide)).genus = 1 ∧
      (polygon (m := 8) (Equiv.addRight 4) (by decide) (by decide)).genus = 2 := by
  have h2 := genus_polygon (m := 2) (Equiv.addRight 1) (by decide) (by decide)
  have h4 := genus_polygon (m := 4) (Equiv.addRight 2) (by decide) (by decide)
  have h6 := genus_polygon (m := 6) (Equiv.addRight 3) (by decide) (by decide)
  have h8 := genus_polygon (m := 8) (Equiv.addRight 4) (by decide) (by decide)
  rw [show Diagram.numCycles _ = 2 by decide] at h2 h6
  rw [show Diagram.numCycles _ = 1 by decide] at h4 h8
  omega

/-- Value: the octagon with its sides glued by `a b a⁻¹ b⁻¹ c d c⁻¹ d⁻¹` is the surface of genus
two, with one vertex. -/
theorem genus_commutators :
    Nat.card (Vertex (cornerRotation
      (swap 0 2 * swap 1 3 * swap 4 6 * swap 5 7 : Perm (ZMod 8)))) = 1 ∧
      (polygon (m := 8) (swap 0 2 * swap 1 3 * swap 4 6 * swap 5 7) (by decide)
        (by decide)).genus = 2 := by
  have h := genus_polygon (m := 8) (swap 0 2 * swap 1 3 * swap 4 6 * swap 5 7) (by decide)
    (by decide)
  have h1 : Diagram.numCycles (cornerRotation
      (swap 0 2 * swap 1 3 * swap 4 6 * swap 5 7 : Perm (ZMod 8))) = 1 := by decide
  rw [h1] at h
  exact ⟨(card_vertex _).trans h1, by omega⟩

/-- The square with opposite sides glued is the square lattice on the torus with period one. -/
theorem polygon_squareTorus : ∃ e : ZMod 4 ≃ ZMod 1 × ZMod 1 × Fin 4, ∀ i,
    e ((polygon (m := 4) (Equiv.addRight 2) (by decide) (by decide)).next i) =
      (CombinatorialMapB.squareTorus 1).rot (e i) ∧
    e ((polygon (m := 4) (Equiv.addRight 2) (by decide) (by decide)).flip i) =
      (CombinatorialMapB.squareTorus 1).flip (e i) :=
  ⟨⟨fun i => (0, 0, i), fun p => p.2.2, fun _ => rfl, fun p =>
    Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _) rfl)⟩, by decide⟩

end Published2.RibbonGraph.PolygonSanity
