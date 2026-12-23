/-
Tests for the vertices of the quiver of the twice punctured disc.
-/
import Canon.QuantumGroup.ClusterRealisation
import Canon.QuantumGroup.ClusterRealisation.HalfTwist
import Canon.QuantumGroup.ClusterRealisation.HalfTwist.TwiceVertex

/-!
# Tests: the numbers of vertices of the `Z_n`-quiver

* `Z_1` has seven vertices and `Z_2` eighteen; in general there are `n` fewer than in two
  `D_n`-quivers.
* The vertices left out are the first vertices of the `V`-paths in the right disc.  The last
  vertices of these paths, on the other boundary arc, stay in both discs.
* The amalgamation is along a bijection `φ` of frozen columns: the vertices left out are matched
  with the right column of the left disc, and the arrows between merged vertices are summed.
-/

namespace QuantumGroup.ClusterRealisation.TwiceVertex.Sanity

open Cluster

/-- `Z_1` has seven vertices and `Z_2` eighteen. -/
theorem card_twiceVertex :
    Fintype.card (TwiceVertex 1) = 7 ∧ Fintype.card (TwiceVertex 2) = 18 := by
  constructor <;> decide +kernel

/-- Gluing along one column of `n` frozen vertices: the `Z_n`-quiver has `n` vertices fewer than
two `D_n`-quivers, for every `n`. -/
theorem card_add (n : ℕ) :
    Fintype.card (TwiceVertex n) + n = 2 * Fintype.card (DiscVertex n) := by
  classical
  let column : Fin n ≃ {a : DiscVertex n ⊕ DiscVertex n // IsGlued a} :=
    Equiv.ofBijective
      (fun i => ⟨.inr ⟨false, .of 0 (i + 1) (n - i) (by have := i.isLt; omega), Nat.succ_pos _⟩,
        rfl, rfl⟩)
      ⟨fun i j h => Fin.ext (Nat.succ_injective
          (congrArg (fun a => (Sum.elim id id a.1).point.y) h)),
        fun ⟨a, ha⟩ => by
          cases a with
          | inl a => exact ha.elim
          | inr a =>
            obtain ⟨hs, hx⟩ := ha
            have := a.pos
            have := a.point.y_lt
            have := a.point.sum_eq
            refine ⟨⟨a.point.y - 1, by omega⟩, Subtype.ext (congrArg Sum.inr ?_)⟩
            ext <;> simp [hs, hx] <;> omega⟩
  have h := Fintype.card_subtype_compl fun a : DiscVertex n ⊕ DiscVertex n => IsGlued a
  have hle := Fintype.card_subtype_le fun a : DiscVertex n ⊕ DiscVertex n => IsGlued a
  rw [Fintype.card_congr (equivSubtype n), ← Fintype.card_congr column, Fintype.card_fin,
    Fintype.card_sum] at h
  rw [← Fintype.card_congr column, Fintype.card_fin, Fintype.card_sum] at hle
  omega

/-- Every vertex of the left disc is one, and one of the right disc is unless it is on its left
boundary. -/
theorem vertex_iff {n : ℕ} (a : DiscVertex n) :
    (∃ x : TwiceVertex n, x.val = .inl a) ∧
      ((∃ x : TwiceVertex n, x.val = .inr a) ↔ ¬ (a.side = false ∧ a.point.x = 0)) :=
  ⟨⟨⟨.inl a, id⟩, rfl⟩, fun ⟨x, h⟩ g => x.not_glued (h ▸ g), fun h => ⟨⟨.inr a, h⟩, rfl⟩⟩

/-- A vertex of the right disc is left out exactly when it is the first vertex `V_(i,-i)` of a
`V`-path, on the arc along which the disc is glued. -/
theorem missing_iff_path_start {n : ℕ} (a : DiscVertex n) :
    (¬ ∃ x : TwiceVertex n, x.val = .inr a) ↔ ∃ i : Fin n, a = pathVertex false i 0 := by
  rw [(vertex_iff a).2, not_not]
  constructor
  · rintro ⟨hs, hx⟩
    obtain ⟨hsum, -, hy, hz⟩ := a.point.valid
    have hp := a.pos
    refine ⟨⟨n - a.point.y, by omega⟩, ?_⟩
    ext <;> simp [pathVertex, hs, hx] <;> omega
  · rintro ⟨i, rfl⟩
    simp [pathVertex]

/-- The last vertex `V_(i,i)` of each `V`-path, on the other boundary arc, is a vertex both in
the left disc and in the right one. -/
theorem path_end_mem {n : ℕ} (i : Fin n) :
    (∃ x : TwiceVertex n, x.val = .inl (pathVertex false i (Fin.last _))) ∧
      ∃ x : TwiceVertex n, x.val = .inr (pathVertex false i (Fin.last _)) :=
  ⟨(vertex_iff _).1, (vertex_iff _).2.2 (by
    simp [pathVertex, show ¬ 2 * (i : ℕ) + 2 ≤ i + 1 by omega])⟩

/-- The amalgamation along a bijection `φ` of frozen vertices: the boundary vertices on the left
column of the right quiver are those left out, `φ` matches them with the boundary vertices on the
right column of the left quiver, height by height, and each pair becomes one vertex, all others
staying alone. -/
theorem exists_gluing (n : ℕ) :
    ∃ φ : {a : DiscVertex n // a.side = false ∧ IsBoundary a} ≃
        {b : DiscVertex n // b.side = true ∧ IsBoundary b},
      (∀ a : DiscVertex n, (¬ ∃ x : TwiceVertex n, x.val = .inr a) ↔
        a.side = false ∧ IsBoundary a) ∧
      ∀ a, (φ a).1.point.y = a.1.point.z ∧
        ∀ u, amalgMap n u = amalgMap n (.inl (φ a).1) ↔ u = .inl (φ a).1 ∨ u = .inr a.1 := by
  let opp (p : TriangleVertex (n + 1)) (h : p.x = 0) : TriangleVertex (n + 1) :=
    .of 0 p.z p.y ⟨by have := p.sum_eq; omega, by have := p.x_lt; omega, p.z_lt, p.y_lt⟩
  have hz : ∀ p : TriangleVertex (n + 1), p.x = 0 → 0 < p.z := fun p h => by
    have := p.sum_eq; have := p.y_lt; omega
  let φ : {a : DiscVertex n // a.side = false ∧ IsBoundary a} ≃
      {b : DiscVertex n // b.side = true ∧ IsBoundary b} :=
    { toFun := fun a => ⟨⟨true, opp a.1.point a.2.2, hz _ a.2.2⟩, rfl, rfl⟩
      invFun := fun b => ⟨⟨false, opp b.1.point b.2.2, hz _ b.2.2⟩, rfl, rfl⟩
      left_inv := fun ⟨a, hs, hx⟩ => Subtype.ext <| by
        ext <;> simp only [opp] <;> first | exact hs.symm | exact hx.symm
      right_inv := fun ⟨b, hs, hx⟩ => Subtype.ext <| by
        ext <;> simp only [opp] <;> first | exact hs.symm | exact hx.symm }
  refine ⟨φ, fun a => by rw [(vertex_iff a).2, not_not]; rfl, fun ⟨a, hs, hx⟩ => ⟨rfl, fun u => ?_⟩⟩
  have ha : a.point.x = 0 := hx
  obtain u | u := u
  · simp [amalgMap, φ, TwiceVertex.ext_iff]
  · by_cases h : u.side = false ∧ u.point.x = 0
    · simp [amalgMap, φ, opp, h, hs, ha, TwiceVertex.ext_iff, DiscVertex.ext_iff,
        TriangleVertex.ext_iff, and_comm]
    · simp only [amalgMap, dif_neg h, TwiceVertex.ext_iff, reduceCtorEq, false_or, false_iff,
        Sum.inr.injEq]
      exact fun e => h (e ▸ ⟨hs, ha⟩)

/-- The arrows between two merged vertices are those of the two quivers added. -/
theorem twiceMatrix_merged {n : ℕ} (a a' b b' : DiscVertex n)
    (h : ∀ u, amalgMap n u = amalgMap n (.inl b) ↔ u = .inl b ∨ u = .inr a)
    (h' : ∀ u, amalgMap n u = amalgMap n (.inl b') ↔ u = .inl b' ∨ u = .inr a') :
    twiceMatrix n (amalgMap n (.inl b)) (amalgMap n (.inl b')) =
      discMatrix n b b' + discMatrix n a a' := by
  have hf : ∀ (a b : DiscVertex n), (∀ u, amalgMap n u = amalgMap n (.inl b) ↔
      u = .inl b ∨ u = .inr a) →
      (Finset.univ.filter fun u => amalgMap n u = amalgMap n (.inl b)) = {.inl b, .inr a} :=
    fun a b h => by ext u; simp [h u]
  simp only [twiceMatrix, amalgamate, Matrix.of_apply, hf a b h, hf a' b' h']
  simp [doubleMatrix]

end QuantumGroup.ClusterRealisation.TwiceVertex.Sanity
