import Canon.Published2.ChordDiagram.IntersectionGraph
import Canon.Topology.Knot.FiniteType.ChordDiagram.Isolated
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Tests for the intersection graph of a chord diagram

The intersection graph of diameters is complete, that of two pairs of parallel chords is a cycle of
length four, and its isolated vertices are the isolated chords. The determinant is computed for
these diagrams, and it vanishes for an odd number of chords.
-/

namespace Published2.IntersectionGraph.Sanity

open CircularChordDiagram

variable {n : ℕ}

/-- The chord with the end `x`. -/
def chordAt (σ : Pairing n) (x : Fin (2 * n)) : Chord σ :=
  ⟨s(x, σ.toPerm x), x, rfl⟩

theorem exists_chordAt {σ : Pairing n} (a : Chord σ) : ∃ x, a = chordAt σ x := by
  obtain ⟨_, x, rfl⟩ := a
  exact ⟨x, rfl⟩

theorem chordAt_eq_iff (σ : Pairing n) (x y : Fin (2 * n)) :
    chordAt σ x = chordAt σ y ↔ y = x ∨ y = σ.toPerm x := by
  unfold chordAt
  rw [Subtype.mk.injEq, Sym2.eq_iff]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨_, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨(σ.toPerm_toPerm x).symm, rfl⟩

/-- The chords with the ends `x` and `y` intersect exactly when one end of the second lies on the
arc from `x` to the other end of the first, and the other end of the second on the other arc. -/
theorem intersect_chordAt_iff (σ : Pairing n) (x y : Fin (2 * n)) :
    (chordAt σ x).Intersect (chordAt σ y) ↔
      (sbtw x y (σ.toPerm x) ∧ sbtw (σ.toPerm x) (σ.toPerm y) x) ∨
        (sbtw x (σ.toPerm y) (σ.toPerm x) ∧ sbtw (σ.toPerm x) y x) := by
  rw [Chord.intersect_iff_crosses]
  constructor
  · rintro ⟨a₁, a₂, b₁, b₂, ha, hb, h₁, h₂⟩
    rcases Sym2.eq_iff.mp ha with ⟨rfl, rfl⟩ | ⟨h, h'⟩ <;>
      rcases Sym2.eq_iff.mp hb with ⟨rfl, rfl⟩ | ⟨h'', h'''⟩
    · exact Or.inl ⟨h₁, h₂⟩
    · subst h'' h'''
      exact Or.inr ⟨h₁, h₂⟩
    · subst h h'
      exact Or.inr ⟨h₂, h₁⟩
    · subst h h' h'' h'''
      exact Or.inl ⟨h₂, h₁⟩
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact ⟨_, _, _, _, rfl, rfl, h₁, h₂⟩
    · exact ⟨_, _, _, _, rfl, Sym2.eq_swap, h₁, h₂⟩

/-- A chord diagram given by a pairing of `2 n` points has `n` chords. -/
theorem card_chord (σ : Pairing n) : Fintype.card (Chord σ) = n := by
  have h₂ : ∀ a : Chord σ, (Finset.univ.filter fun y => chordAt σ y = a).card = 2 := by
    intro a
    obtain ⟨x, rfl⟩ := exists_chordAt a
    have hx : (Finset.univ.filter fun y => chordAt σ y = chordAt σ x) = {x, σ.toPerm x} := by
      ext y
      rw [Finset.mem_filter, eq_comm, chordAt_eq_iff, Finset.mem_insert, Finset.mem_singleton]
      exact and_iff_right (Finset.mem_univ y)
    rw [hx]
    exact Finset.card_pair (σ.2.2 x).symm
  have h := Finset.card_eq_sum_card_fiberwise (f := chordAt σ) (s := Finset.univ)
    (t := Finset.univ) fun x _ => Finset.mem_univ _
  have h₃ := h.trans (Finset.sum_const_nat fun a _ => h₂ a)
  rw [Finset.card_univ, Finset.card_univ, Fintype.card_fin] at h₃
  omega

/-- A chord is isolated, in the sense of `CircularChordDiagram.Marked.IsIsolated`, exactly when it
is an isolated vertex of the intersection graph. -/
theorem isIsolated_iff (σ : Pairing n) (x : Fin (2 * n)) :
    Marked.IsIsolated (Quot.mk _ (σ, x)) ↔ ∀ b, ¬ (intersectionGraph σ).Adj (chordAt σ x) b := by
  change σ.CrossesNone x ↔ _
  have key : ∀ y, y ≠ x → y ≠ σ.toPerm x → ((Pairing.InArc x (σ.toPerm x) y ↔
      Pairing.InArc x (σ.toPerm x) (σ.toPerm y)) ↔ ¬ (chordAt σ x).Intersect (chordAt σ y)) := by
    intro y h₁ h₂
    have h₃ : σ.toPerm y ≠ σ.toPerm x := fun e => h₁ (σ.toPerm.injective e)
    have h₄ : σ.toPerm y ≠ x := fun e => h₂ (by rw [← e, σ.toPerm_toPerm])
    have h₅ := σ.2.2 x
    change σ.toPerm x ≠ x at h₅
    rw [intersect_chordAt_iff]
    simp only [Pairing.InArc, Fin.sbtw_iff, Fin.lt_def, Fin.coe_min, Fin.coe_max, ne_eq,
      Fin.ext_iff] at *
    omega
  constructor
  · intro h b hb
    obtain ⟨y, rfl⟩ := exists_chordAt b
    have hne := hb.ne
    rw [ne_eq, chordAt_eq_iff, not_or] at hne
    exact (key y hne.1 hne.2).mp (h y hne.1 hne.2) hb
  · exact fun h y h₁ h₂ => (key y h₁ h₂).mpr (h _)

/-! ### The diagram with `n` diameters -/

/-- The point opposite to `x`. -/
def opposite (x : Fin (2 * n)) : Fin (2 * n) :=
  ⟨if x.val < n then x.val + n else x.val - n, by split_ifs <;> omega⟩

theorem opposite_opposite (x : Fin (2 * n)) : opposite (opposite x) = x := by
  refine Fin.ext ?_
  simp only [opposite]
  split_ifs <;> omega

/-- The chord diagram whose `n` chords are diameters: opposite points are paired. -/
def diameters (n : ℕ) : Pairing n :=
  ⟨Function.Involutive.toPerm opposite opposite_opposite, Equiv.ext opposite_opposite, fun x h => by
    have h' : (opposite x).val = x.val := congrArg Fin.val h
    simp only [opposite] at h'
    split_ifs at h' <;> omega⟩

/-- Any two diameters intersect: the intersection graph is complete. -/
theorem intersectionGraph_diameters (n : ℕ) : intersectionGraph (diameters n) = ⊤ := by
  ext a b
  refine ⟨fun h => h.ne, fun h => ?_⟩
  obtain ⟨x, rfl⟩ := exists_chordAt a
  obtain ⟨y, rfl⟩ := exists_chordAt b
  rw [SimpleGraph.top_adj, ne_eq, chordAt_eq_iff, not_or] at h
  refine (intersect_chordAt_iff _ x y).mpr ?_
  change (sbtw x y (opposite x) ∧ sbtw (opposite x) (opposite y) x) ∨
    (sbtw x (opposite y) (opposite x) ∧ sbtw (opposite x) y x)
  change ¬ y = x ∧ ¬ y = opposite x at h
  have := x.isLt; have := y.isLt
  simp only [Fin.sbtw_iff, Fin.lt_def, Fin.ext_iff, opposite] at *
  split_ifs at * <;> omega

open Classical in
/-- The determinant of the diagram of a pairing. -/
private theorem determinant_mk (σ : Pairing n) :
    determinant (Quot.mk _ σ) = ((intersectionGraph σ).adjMatrix (ZMod 2)).det := rfl

/-- The determinant of `n` diameters is `n + 1` modulo `2`. -/
theorem determinant_diameters (n : ℕ) :
    determinant (Quot.mk _ (diameters n)) = ((n + 1 : ℕ) : ZMod 2) := by
  classical
  have h : (intersectionGraph (diameters n)).adjMatrix (ZMod 2) =
      1 + Matrix.replicateCol Unit (fun _ => (1 : ZMod 2)) *
        Matrix.replicateRow Unit (fun _ => (1 : ZMod 2)) := by
    ext a b
    rw [SimpleGraph.adjMatrix_apply, Matrix.add_apply, Matrix.one_apply]
    simp only [intersectionGraph_diameters, SimpleGraph.top_adj, Matrix.mul_apply,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, mul_one, Finset.univ_unique,
      Finset.sum_const, Finset.card_singleton, one_smul]
    by_cases h : a = b
    · simp [h]; decide
    · simp [h]
  rw [determinant_mk, h, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, card_chord, add_comm]

/-! ### Two pairs of parallel chords -/

/-- The chord diagram with two parallel chords that cross two other parallel chords. -/
def grid : Pairing 4 :=
  ⟨⟨![5, 4, 7, 6, 1, 0, 3, 2], ![5, 4, 7, 6, 1, 0, 3, 2], by decide, by decide⟩, by decide,
    by decide⟩

/-- The intersection graph is a cycle of length four: the chords at `0` and `1` are joined to the
chords at `2` and `3`, and there are no other edges. -/
theorem adj_grid_iff (x y : Fin 8) :
    (intersectionGraph grid).Adj (chordAt grid x) (chordAt grid y) ↔
      (x ∈ ({0, 1, 4, 5} : Finset (Fin 8)) ↔ y ∉ ({0, 1, 4, 5} : Finset (Fin 8))) := by
  refine (intersect_chordAt_iff grid x y).trans ?_
  simp only [Fin.sbtw_iff]
  revert x y
  decide

/-- The determinant of this diagram is zero. -/
theorem determinant_grid : determinant (Quot.mk _ grid) = 0 := by
  classical
  rw [determinant_mk]
  refine Matrix.det_zero_of_row_eq (i := chordAt grid (0 : Fin 8)) (j := chordAt grid (1 : Fin 8))
    (by rw [ne_eq, chordAt_eq_iff]; decide) (funext fun b => ?_)
  obtain ⟨y, rfl⟩ := exists_chordAt b
  simp only [SimpleGraph.adjMatrix_apply, adj_grid_iff]
  simp

/-- The determinant of a diagram with an isolated chord is zero, as for the weight systems of
unframed knots. -/
theorem determinant_eq_zero_of_isIsolated (σ : Pairing n) (x : Fin (2 * n))
    (h : Marked.IsIsolated (Quot.mk _ (σ, x))) : determinant (Quot.mk _ σ) = 0 := by
  classical
  rw [determinant_mk]
  refine Matrix.det_eq_zero_of_row_eq_zero (chordAt σ x) fun b => ?_
  rw [SimpleGraph.adjMatrix_apply, if_neg ((isIsolated_iff σ x).mp h b)]

/-- The determinant of a diagram with an odd number of chords is zero. -/
theorem determinant_eq_zero_of_odd (hn : Odd n) (D : CircularChordDiagram n) :
    determinant D = 0 := by
  classical
  obtain ⟨σ, rfl⟩ := Quot.exists_rep D
  let e := Fintype.equivFin (Chord σ)
  let B : Matrix (Chord σ) (Chord σ) ℤ := fun a b =>
    if (intersectionGraph σ).Adj a b then if e a < e b then 1 else -1 else 0
  have hB : B.transpose = -B := by
    ext a b
    change (if (intersectionGraph σ).Adj b a then if e b < e a then 1 else -1 else 0) =
      -(if (intersectionGraph σ).Adj a b then if e a < e b then 1 else -1 else 0 : ℤ)
    rw [(intersectionGraph σ).adj_comm b a]
    by_cases h : (intersectionGraph σ).Adj a b
    · rcases lt_or_gt_of_ne (e.injective.ne h.ne) with h' | h' <;> simp [h, h', h'.not_gt]
    · simp [h]
  have h₀ : B.det = 0 := by
    have h := B.det_transpose
    rw [hB, Matrix.det_neg, card_chord, hn.neg_one_pow] at h
    omega
  have hA : (intersectionGraph σ).adjMatrix (ZMod 2) = B.map (Int.castRingHom (ZMod 2)) := by
    ext a b
    rw [SimpleGraph.adjMatrix_apply, Matrix.map_apply]
    by_cases h : (intersectionGraph σ).Adj a b
    · by_cases h' : e a < e b <;> simp [B, h, h']
    · simp [B, h]
  rw [determinant_mk, hA, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h₀, map_zero]

end Published2.IntersectionGraph.Sanity
