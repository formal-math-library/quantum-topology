/-
Tests for the triangular embedding of the complete tripartite graph.
-/
import Canon.Published3.SimplicialComplex.TripartiteSurface
import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the triangular embedding of the complete tripartite graph

Two vertices are joined by an edge exactly when they belong to different classes, so the edges form
the graph `K_{n,n,n}`.  The triangles are the triples of vertices, one of each class, with sum `0`
or `1`; there are `2 n²` of them for `n ≥ 2`, and every edge lies in exactly two, one with each sum.
So the surface is oriented by the order of the classes on the triangles with sum `0` and by the
opposite order on the others. The triangles at a vertex follow each other in one cycle, so the
complex is a closed surface.  With `3 n` vertices and `3 n²` edges its Euler characteristic is `3 n
- n²`.
-/

namespace Published3.TripartiteSurfaceSanity

variable (n : ℕ)

/-- Three vertices, one of each class, span a triangle when their numbers add up to `0` or to `1`.
-/
theorem triangle_mem_iff (k : Fin 3) (x y z : ZMod n) :
    {(k, x), (k + 1, y), (k + 2, z)} ∈ (tripartiteSurface n).faces ↔
      x + y + z = 0 ∨ x + y + z = 1 := by
  constructor
  · rintro ⟨-, a, ha, h⟩
    have hx : x = a k := h (k, x) (by simp)
    have hy : y = a (k + 1) := h (k + 1, y) (by simp)
    have hz : z = a (k + 2) := h (k + 2, z) (by simp)
    have hsum : x + y + z = ∑ j, a j := by
      rw [hx, hy, hz, Fin.sum_univ_three]
      fin_cases k
      · rfl
      · exact (add_rotate _ _ _).symm
      · exact add_rotate _ _ _
    rwa [hsum]
  · refine fun h => ⟨by simp, fun j => if j = k then x else if j = k + 1 then y else z, ?_, ?_⟩
    · have hsum : ∑ j, (if j = k then x else if j = k + 1 then y else z) = x + y + z := by
        rw [Fin.sum_univ_three]
        fin_cases k <;> simp <;> ring
      rwa [hsum]
    · fin_cases k <;> simp

/-- No simplex has two vertices of one class. -/
theorem eq_of_mem {s : Finset (Fin 3 × ZMod n)} (hs : s ∈ (tripartiteSurface n).faces)
    {v w : Fin 3 × ZMod n} (hv : v ∈ s) (hw : w ∈ s) (h : v.1 = w.1) : v = w := by
  obtain ⟨-, a, -, ha⟩ := hs
  exact Prod.ext h (by rw [ha v hv, ha w hw, h])

/-- Two vertices of different classes are joined by an edge, and two vertices of one class are not:
the edges form the complete tripartite graph. -/
theorem edge_mem_iff {v w : Fin 3 × ZMod n} (hvw : v ≠ w) :
    {v, w} ∈ (tripartiteSurface n).faces ↔ v.1 ≠ w.1 := by
  refine ⟨fun h h1 => hvw (eq_of_mem n h (by simp) (by simp) h1), fun h => ?_⟩
  obtain ⟨k, x⟩ := v
  obtain ⟨l, y⟩ := w
  have hkl : ∀ k l : Fin 3, k ≠ l → l = k + 1 ∨ l = k + 2 := by decide
  obtain rfl | rfl := hkl k l h
  · exact ((tripartiteSurface n).isRelLowerSet_faces
      ((triangle_mem_iff n k x y (-x - y)).2 (Or.inl (by ring)))).2 (by simp) (by simp)
  · exact ((tripartiteSurface n).isRelLowerSet_faces
      ((triangle_mem_iff n k x (-x - y) y).2 (Or.inl (by ring)))).2
      (by intro u; simp; tauto) (by simp)

/-- Every edge lies in exactly two triangles if `n` is not `1`.  One of them has the sum `0` and the
other the sum `1`. -/
theorem third_vertex (hn : n ≠ 1) (k : Fin 3) (x y : ZMod n) :
    ∃ u u' : Fin 3 × ZMod n, u ≠ u' ∧ x + y + u.2 = 0 ∧ x + y + u'.2 = 1 ∧
      ∀ t, t ≠ (k, x) ∧ t ≠ (k + 1, y) ∧
        {(k, x), (k + 1, y), t} ∈ (tripartiteSurface n).faces ↔ t = u ∨ t = u' := by
  have h1 : (1 : ZMod n) ≠ 0 := fun h => hn (by
    have := (ZMod.natCast_eq_zero_iff 1 n).1 (by exact_mod_cast h)
    exact Nat.dvd_one.1 this)
  refine ⟨(k + 2, -x - y), (k + 2, 1 - x - y), fun h => h1 ?_, by ring, by ring, fun t => ⟨?_, ?_⟩⟩
  · have h2 := (Prod.ext_iff.1 h).2
    dsimp only at h2
    linear_combination -h2
  · rintro ⟨hk, hl, ht⟩
    obtain ⟨m, z⟩ := t
    have hm : ∀ k m : Fin 3, m = k ∨ m = k + 1 ∨ m = k + 2 := by decide
    obtain rfl | rfl | rfl := hm k m
    · exact absurd (eq_of_mem n ht (v := (m, z)) (w := (m, x)) (by simp) (by simp) rfl) hk
    · exact absurd (eq_of_mem n ht (v := (k + 1, z)) (w := (k + 1, y)) (by simp) (by simp) rfl) hl
    · refine ((triangle_mem_iff n k x y z).1 ht).imp (fun h => ?_) fun h => ?_
      · exact Prod.ext rfl (by linear_combination h)
      · exact Prod.ext rfl (by linear_combination h)
  · have hk : ∀ k : Fin 3, k + 2 ≠ k ∧ k + 2 ≠ k + 1 := by decide
    rintro (rfl | rfl)
    · exact ⟨fun h => (hk k).1 (Prod.ext_iff.1 h).1, fun h => (hk k).2 (Prod.ext_iff.1 h).1,
        (triangle_mem_iff n k x y _).2 (Or.inl (by ring))⟩
    · exact ⟨fun h => (hk k).1 (Prod.ext_iff.1 h).1, fun h => (hk k).2 (Prod.ext_iff.1 h).1,
        (triangle_mem_iff n k x y _).2 (Or.inr (by ring))⟩

/-- The triangles at the vertex `(k, x)`, in their cyclic order: the next two after the triangle
with the vertex `(k + 1, y)` have the vertices `(k + 1, y + 1)` and are obtained by exchanging one
vertex at a time. So one comes from each triangle at the vertex to each other one, through `2 n`
triangles in all. -/
theorem star_vertex (k : Fin 3) (x : ZMod n) {s : Finset (Fin 3 × ZMod n)} :
    s ∈ (tripartiteSurface n).faces ∧ (k, x) ∈ s ↔ (k, x) ∈ s ∧ ∃ y,
      s ⊆ {(k, x), (k + 1, y), (k + 2, -x - y)} ∨
        s ⊆ {(k, x), (k + 1, y + 1), (k + 2, -x - y)} := by
  constructor
  · rintro ⟨⟨hs, a, ha, h⟩, hk⟩
    have hx : x = a k := h _ hk
    have hsum : ∑ j, a j = a k + a (k + 1) + a (k + 2) := by
      rw [Fin.sum_univ_three]
      fin_cases k
      · rfl
      · exact add_rotate _ _ _
      · exact (add_rotate _ _ _).symm
    have hm : ∀ k m : Fin 3, m = k ∨ m = k + 1 ∨ m = k + 2 := by decide
    have hsub : ∀ v ∈ s, v = (k, a k) ∨ v = (k + 1, a (k + 1)) ∨ v = (k + 2, a (k + 2)) := fun v hv
      => by
      obtain hv1 | hv1 | hv1 := hm k v.1
      · exact Or.inl (Prod.ext hv1 (by rw [h v hv, hv1]))
      · exact Or.inr (Or.inl (Prod.ext hv1 (by rw [h v hv, hv1])))
      · exact Or.inr (Or.inr (Prod.ext hv1 (by rw [h v hv, hv1])))
    rw [hsum] at ha
    obtain ha | ha := ha
    · refine ⟨hk, a (k + 1), Or.inl fun v hv => ?_⟩
      have h2 : a (k + 2) = -x - a (k + 1) := by rw [hx]; linear_combination ha
      rw [← h2, hx]
      simpa using hsub v hv
    · refine ⟨hk, a (k + 1) - 1, Or.inr fun v hv => ?_⟩
      have h2 : a (k + 2) = -x - (a (k + 1) - 1) := by rw [hx]; linear_combination ha
      rw [← h2, hx, sub_add_cancel]
      simpa using hsub v hv
  · rintro ⟨hk, y, hy | hy⟩
    · exact ⟨((tripartiteSurface n).isRelLowerSet_faces
        ((triangle_mem_iff n k x y (-x - y)).2 (Or.inl (by ring)))).2 hy ⟨_, hk⟩, hk⟩
    · exact ⟨((tripartiteSurface n).isRelLowerSet_faces
        ((triangle_mem_iff n k x (y + 1) (-x - y)).2 (Or.inr (by ring)))).2 hy ⟨_, hk⟩, hk⟩

/-- There are `2 n²` triangles if `n ≥ 2`. -/
theorem ncard_triangles (hn : 2 ≤ n) :
    {s | s ∈ (tripartiteSurface n).faces ∧ s.card = 3}.ncard = 2 * n ^ 2 := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn⟩
  let f : (ZMod n × ZMod n) × Bool → Finset (Fin 3 × ZMod n) := fun p =>
    {(0, p.1.1), (1, p.1.2), (2, (bif p.2 then 1 else 0) - p.1.1 - p.1.2)}
  have hf : Function.Injective f := by
    rintro ⟨⟨x, y⟩, b⟩ ⟨⟨x', y'⟩, b'⟩ h
    have h0 : ((0 : Fin 3), x) ∈ f ((x', y'), b') := h ▸ by simp [f]
    have h1 : ((1 : Fin 3), y) ∈ f ((x', y'), b') := h ▸ by simp [f]
    have h2 : ((2 : Fin 3), (bif b then 1 else 0) - x - y) ∈ f ((x', y'), b') := h ▸ by simp [f]
    obtain rfl : x = x' := by simpa [f] using h0
    obtain rfl : y = y' := by simpa [f] using h1
    have hb : (bif b then (1 : ZMod n) else 0) = bif b' then 1 else 0 := by simpa [f] using h2
    cases b <;> cases b' <;> simp_all
  have hcard : ∀ p, (f p).card = 3 := fun p => Finset.card_eq_three.2
    ⟨_, _, _, by simp, by simp, by simp, rfl⟩
  have himage : {s | s ∈ (tripartiteSurface n).faces ∧ s.card = 3} = f '' Set.univ := by
    ext s
    constructor
    · rintro ⟨⟨-, a, ha, h⟩, hs3⟩
      have hsub : ∀ c : ZMod n, ∑ j, a j = c → s ⊆ {(0, a 0), (1, a 1), (2, c - a 0 - a 1)} := by
        rintro c rfl ⟨k, x⟩ hv
        have hx : x = a k := h _ hv
        rw [Fin.sum_univ_three]
        fin_cases k <;> simp [hx]
        ring
      obtain ha | ha := ha
      · exact ⟨((a 0, a 1), false), trivial,
          (Finset.eq_of_subset_of_card_le (hsub 0 ha) (by rw [hs3]; exact
            Finset.card_le_three)).symm⟩
      · exact ⟨((a 0, a 1), true), trivial,
          (Finset.eq_of_subset_of_card_le (hsub 1 ha) (by rw [hs3]; exact
            Finset.card_le_three)).symm⟩
    · rintro ⟨p, -, rfl⟩
      refine ⟨(triangle_mem_iff n 0 p.1.1 p.1.2 _).2 ?_, hcard p⟩
      cases p.2
      · exact Or.inl (by simp)
      · exact Or.inr (by simp)
  rw [himage, Set.ncard_image_of_injective _ hf, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]
  ring

end Published3.TripartiteSurfaceSanity
