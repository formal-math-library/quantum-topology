/-
Flat colourings of the boundary of a simplex.
-/
import Canon.FiniteGauge.StateSum
import Canon.Lemmas.Links3.FiniteGauge.SimplexEdge
import Canon.Lemmas.Triangulation.SimplexBoundary

/-!
# Flat colourings of the boundary of a simplex

A flat colouring of a triangulation by a group gives an element of the group to every edge.  On the
boundary of a simplex of dimension at least three, the flatness on the triangles determines all the
elements from those on the edges at the first vertex, and these may be chosen freely.  These
colourings are the states of the model of Dijkgraaf and Witten on a sphere.

* `Published3.simplexBoundaryEdge`: the edge with two given ends in the boundary of a simplex.
* `Published3.flatColouringEquiv n G`: the bijection from the flat `G`-colourings of the boundary of
  the simplex with the vertices `0, …, n + 3` to the sequences of `n + 3` elements of `G`.
-/

namespace Published3

open TriangulationB

variable {n : ℕ}

/-- The edge from the vertex `a` to the vertex `b > a` in the boundary of the simplex with the
vertices `0, …, n + 3`. -/
def simplexBoundaryEdge {a b : Fin (n + 4)} (h : a < b) : (simplexBoundaryB (n + 2)).Simplex 1 :=
  ⟨({a, b} : Finset (Fin (n + 4))), ⟨Finset.insert_nonempty _ _, fun h' =>
    absurd (((Finset.card_pair h.ne).symm.trans (congrArg Finset.card h')).trans
      (Finset.card_fin (n + 4))) (by omega)⟩, Finset.card_pair h.ne⟩

/-- A flat colouring is multiplicative along every triangle `a < b < c`. -/
theorem flatColouring_mul {G : Type*} [Group G] (g : (simplexBoundaryB (n + 2)).FlatColouring G)
    {a b c : Fin (n + 4)} (hab : a < b) (hbc : b < c) :
    g (simplexBoundaryEdge hab) * g (simplexBoundaryEdge hbc) =
      g (simplexBoundaryEdge (hab.trans hbc)) := by
  have h3 : ({a, b, c} : Finset (Fin (n + 4))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab.ne, (hab.trans hbc).ne]),
      Finset.card_pair hbc.ne]
  let s : (simplexBoundaryB (n + 2)).Simplex 2 :=
    ⟨({a, b, c} : Finset (Fin (n + 4))), ⟨Finset.insert_nonempty _ _, fun h' =>
      absurd ((h3.symm.trans (congrArg Finset.card h')).trans (Finset.card_fin (n + 4)))
        (by omega)⟩, h3⟩
  have hs (i : Fin 3) : s.vertex i = ![a, b, c] i := Finset.orderEmbOfFin_triple hab hbc h3 i
  have he {i j : Fin 3} (hij : i < j) {x y : Fin (n + 4)} (hxy : x < y) (hx : s.vertex i = x)
      (hy : s.vertex j = y) : s.edge i j hij = simplexBoundaryEdge hxy :=
    Subtype.ext (congrArg₂ (fun x y : Fin (n + 4) => ({x, y} : Finset (Fin (n + 4)))) hx hy)
  have h := g.2 s
  rwa [he _ hab (hs 0) (hs 1), he _ hbc (hs 1) (hs 2), he _ (hab.trans hbc) (hs 0) (hs 2)] at h

/-- The bijection from the flat colourings of the boundary of the simplex with the vertices
`0, …, n + 3` by a group `G` to the sequences of `n + 3` elements of `G`: it sends a colouring to
its values on the edges from the vertex `0` to the vertices `1, …, n + 3`.

See more: standard textbooks -/
def flatColouringEquiv (n : ℕ) (G : Type*) [Group G] :
    (simplexBoundaryB (n + 2)).FlatColouring G ≃ (Fin (n + 3) → G) where
  toFun g i := g (simplexBoundaryEdge i.succ_pos)
  invFun h := ⟨fun e => ((Fin.cons 1 h : Fin (n + 4) → G) (e.vertex 0))⁻¹ *
      (Fin.cons 1 h : Fin (n + 4) → G) (e.vertex 1), fun s => by
    have h0 (i j : Fin 3) (hij : i < j) : (s.edge i j hij).vertex 0 = s.vertex i :=
      SimplexEdge.vertex_zero rfl (s.vertex.strictMono hij)
    have h1 (i j : Fin 3) (hij : i < j) : (s.edge i j hij).vertex 1 = s.vertex j :=
      SimplexEdge.vertex_one rfl (s.vertex.strictMono hij)
    simp only [h0, h1]
    group⟩
  left_inv g := by
    refine Subtype.ext (funext fun e => ?_)
    obtain ⟨a, ha⟩ : ∃ a : Fin (n + 4), e.vertex 0 = a := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin (n + 4), e.vertex 1 = b := ⟨_, rfl⟩
    have hab : a < b := by
      rw [← ha, ← hb]
      exact e.vertex.strictMono Fin.zero_lt_one
    obtain rfl : e = simplexBoundaryEdge hab :=
      Subtype.ext ((SimplexEdge.eq_pair e).trans (by rw [ha, hb]; rfl))
    change ((Fin.cons 1 _ : Fin (n + 4) → G) _)⁻¹ * (Fin.cons 1 _ : Fin (n + 4) → G) _ = _
    rw [ha, hb]
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hab)
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩
    · rw [Fin.cons_zero, Fin.cons_succ, inv_one, one_mul]
    · rw [Fin.cons_succ, Fin.cons_succ, inv_mul_eq_iff_eq_mul]
      exact (flatColouring_mul g i.succ_pos hab).symm
  right_inv h := by
    funext i
    change ((Fin.cons 1 h : Fin (n + 4) → G) _)⁻¹ * (Fin.cons 1 h : Fin (n + 4) → G) _ = _
    rw [SimplexEdge.vertex_zero (e := simplexBoundaryEdge i.succ_pos) rfl i.succ_pos,
      SimplexEdge.vertex_one (e := simplexBoundaryEdge i.succ_pos) rfl i.succ_pos]
    exact (congrArg (·⁻¹ * _) (Fin.cons_zero _ _)).trans (by rw [Fin.cons_succ, inv_one, one_mul])

end Published3
