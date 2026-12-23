import Canon.Lemmas.Links2.Paragroup.SpinConnection
import Canon.Published2.Paragroup.SpinConnection
import Canon.Published2.Paragroup.TemperleyLieb

/-!
# Tests for the connections of the representations of quantum `SU(2)`

The connections are biunitary. The unit object `V_0` gives signs, and the object `V_1` gives the
Temperley–Lieb connection up to phases. For `V_2` on `A_6` there are twelve vertical edges.
-/

namespace Published2.Paragroup.SpinConnectionSanity

open QuantumGroup.SixJHalf SpinConnection

/-! ### The four graphs -/

/-- The vertices `a` and `c` are joined if `V_c` occurs in `V_a ⊗ V_k`: the sum of the three numbers
is even and at most `2 (n - 1)`, and none of them exceeds the sum of the other two. -/
theorem card_edge_spinSquare (n : ℕ) (k a c : Fin n) : Fintype.card ((spinSquare n k).Edge a c) =
    if Even (a.val + c + k) ∧ a.val ≤ c + k ∧ c.val ≤ a + k ∧ k.val ≤ a + c ∧
      a.val + c + k + 2 ≤ 2 * n then 1 else 0 :=
  card_edge k a c

/-- The twelve vertical edges of the object `V_2` on `A_6`. -/
theorem card_edge_six (a c : Fin 6) : Fintype.card ((spinSquare 6 2).Edge a c) =
    ![![0, 0, 1, 0, 0, 0], ![0, 1, 0, 1, 0, 0], ![1, 0, 1, 0, 1, 0], ![0, 1, 0, 1, 0, 1],
      ![0, 0, 1, 0, 1, 0], ![0, 0, 0, 1, 0, 0]] a c := by
  rw [card_edge]
  revert a c
  decide

/-- The weights satisfy the Perron–Frobenius condition. The eigenvalue of `A_n` is
`2 cos (π / (n + 1))`, that of the vertical edges is the quantum dimension of `V_k`. -/
theorem isPerronFrobenius_spinSquare {n : ℕ} (hn : 1 < n) (k : Fin n) :
    (spinSquare n k).IsPerronFrobenius (2 * Real.cos (Real.pi / (n + 1)))
      (Real.sin ((k + 1) * Real.pi / (n + 1)) / Real.sin (Real.pi / (n + 1))) := by
  have h := two_mul_cos (N := n + 1) (by omega)
  rw [Nat.cast_add_one] at h
  rw [h]
  exact isPerronFrobenius hn k

/-! ### The values of the cells -/

/-- The connection is biunitary. -/
theorem isBiunitary_spinConnection (n : ℕ) (k : Fin n) : (spinConnection n k).IsBiunitary :=
  isBiunitary n k

/-- The value of a cell in which both labels grow from left to right. -/
theorem spinConnection_grow {n p q r : ℕ} (h : p + q + r + 1 < n) :
    let Γ := spinSquare n ⟨p + q, by omega⟩
    ∀ (u : Fin (Γ.upper.adj ⟨p + r, by omega⟩ ⟨p + r + 1, by omega⟩))
      (l : Γ.Edge ⟨p + r, by omega⟩ ⟨q + r, by omega⟩)
      (l' : Γ.Edge ⟨p + r + 1, by omega⟩ ⟨q + r + 1, by omega⟩)
      (m : Fin (Γ.lower.adj ⟨q + r, by omega⟩ ⟨q + r + 1, by omega⟩)),
      spinConnection n ⟨p + q, by omega⟩ u l l' m = ((-1) ^ (p + q + r + 1) *
        √(sineInt (n + 1) (r + 1) * sineInt (n + 1) (p + q + r + 2) /
          (sineInt (n + 1) (p + r + 1) * sineInt (n + 1) (q + r + 2))) : ℝ) := by
  intro Γ u l l' m
  rw [spinConnection_eq, ← cell_up_up (by omega)]

/-- The connection of the unit object has the values `1` and `-1`. -/
theorem spinConnection_zero (n : ℕ) {a b c d : Fin (n + 1)}
    (u : Fin ((spinSquare (n + 1) 0).upper.adj a b)) (l : (spinSquare (n + 1) 0).Edge a c)
    (r : (spinSquare (n + 1) 0).Edge b d) (m : Fin ((spinSquare (n + 1) 0).lower.adj c d)) :
    spinConnection (n + 1) 0 u l r m = (-1) ^ max a.val b.val := by
  have hl : a.val = c := (isEdge_zero a.isLt).1 (isEdge_of_edge l)
  have hr : b.val = d := (isEdge_zero b.isLt).1 (isEdge_of_edge r)
  have h := cell_zero (N := n + 2) (by omega) (by omega) (adj_of_ne_zero u.pos.ne')
  rw [spinConnection_eq, ← hl, ← hr]
  exact_mod_cast h

/-- The quantum integers at `N = 4`. -/
theorem sineInt_four_two : sineInt 4 2 = √2 := by
  have h : Real.pi * (2 : ℕ) / (4 : ℕ) = Real.pi / 2 := by push_cast; ring
  rw [sineInt, h, Nat.cast_ofNat, Real.sin_pi_div_two, Real.sin_pi_div_four, one_div_div,
    Real.div_sqrt]

/-- The quantum integers at `N = 4`. -/
theorem sineInt_four_three : sineInt 4 3 = 1 := by
  have h : Real.pi * (3 : ℕ) / (4 : ℕ) = Real.pi - Real.pi / 4 := by push_cast; ring
  rw [sineInt, h, Real.sin_pi_sub, Nat.cast_ofNat, Real.sin_pi_div_four, div_self (by positivity)]

/-- On `A_3` the object `V_1` gives a Hadamard matrix. -/
theorem spinConnection_three {b c : Fin 3} (u : Fin ((spinSquare 3 1).upper.adj 1 b))
    (l : (spinSquare 3 1).Edge 1 c) (r : (spinSquare 3 1).Edge b 1)
    (m : Fin ((spinSquare 3 1).lower.adj c 1)) :
    spinConnection 3 1 u l r m = ((if b = 0 ∧ c = 0 then -1 else 1) / √2 : ℝ) := by
  have h1 := sineInt_one (N := 4) (by norm_num)
  have h2 := sineInt_four_two
  have h3 := sineInt_four_three
  have hb := adj_of_ne_zero u.pos.ne'
  have hc := adj_of_ne_zero m.pos.ne'
  have c1 := cell_up_down (N := 4) (p := 0) (q := 0) (r := 1) (by norm_num)
  have c2 := cell_down_up (N := 4) (p := 0) (q := 0) (r := 0) (by norm_num)
  have c3 := cell_up_up (N := 4) (p := 1) (q := 0) (r := 0) (by norm_num)
  norm_num [h1, h2, h3] at c1 c2 c3
  have c4 := (cell_turn 4 1 1 2 0 1).trans c3
  rw [spinConnection_eq]
  fin_cases b <;> fin_cases c <;> simp_all [neg_div]

/-! ### The Temperley–Lieb connection -/

/-- An edge of `A_n` is determined by its ends. -/
theorem dart_eq_iff {n : ℕ} {a b c d : Fin n} (u : Fin ((dynkinPath n).adj a b))
    (v : Fin ((dynkinPath n).adj c d)) :
    (⟨a, b, u⟩ : (dynkinPath n).Dart) = ⟨c, d, v⟩ ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨congrArg BipartiteMultigraph.Dart.src h, congrArg BipartiteMultigraph.Dart.dst h⟩
  · rintro ⟨rfl, rfl⟩
    have : Subsingleton (Fin ((dynkinPath n).adj a b)) := by
      have h : (dynkinPath n).adj a b ≤ 1 := by
        change (if _ then 1 else 0) ≤ 1
        split_ifs <;> norm_num
      exact Fintype.card_le_one_iff_subsingleton.1 (by simpa using h)
    rw [Subsingleton.elim u v]

/-- The square of the Temperley–Lieb connection of `A_n`. -/
noncomputable abbrev tlSquare (n : ℕ) : FourGraphs (Fin n) (Fin n) :=
  constantSquare (dynkinPath n) (spinWeight n) (spinWeight_pos n)

/-- The Temperley–Lieb connection of a graph without multiple edges. -/
theorem temperleyLiebConnection_eq {n : ℕ} {a b c d : Fin n} {ε : Circle}
    (u : Fin ((tlSquare n).upper.adj a b)) (l : (tlSquare n).Edge a c)
    (r : (tlSquare n).Edge b d) (m : Fin ((tlSquare n).lower.adj c d)) :
    temperleyLiebConnection (dynkinPath n) (spinWeight n) (spinWeight_pos n) ε u l r m =
      (if b = c then (ε : ℂ) else 0) + if a = d then (ε : ℂ)⁻¹ *
        (√(spinWeight n b * spinWeight n c / (spinWeight n a * spinWeight n d)) : ℝ) else 0 := by
  classical
  unfold temperleyLiebConnection
  congr 1
  · refine if_congr ?_ rfl rfl
    refine (and_congr (dart_eq_iff _ _) (dart_eq_iff _ _)).trans ?_
    tauto
  · refine if_congr ?_ rfl rfl
    refine (and_congr (dart_eq_iff _ _) (dart_eq_iff _ _)).trans ?_
    tauto

/-- The absolute values of the connection of the object `V_1` are those of the Temperley–Lieb
connection of `A_n`. -/
theorem norm_spinConnection_one {n : ℕ} {a b c d : Fin (n + 2)} {ε : Circle}
    (hε : (ε : ℂ) ^ 2 = -Complex.exp (Real.pi / (n + 3) * Complex.I))
    (u : Fin ((spinSquare (n + 2) 1).upper.adj a b)) (l : (spinSquare (n + 2) 1).Edge a c)
    (r : (spinSquare (n + 2) 1).Edge b d) (m : Fin ((spinSquare (n + 2) 1).lower.adj c d))
    (u' : Fin ((tlSquare (n + 2)).upper.adj a b)) (l' : (tlSquare (n + 2)).Edge a c)
    (r' : (tlSquare (n + 2)).Edge b d) (m' : Fin ((tlSquare (n + 2)).lower.adj c d)) :
    ‖spinConnection (n + 2) 1 u l r m‖ = ‖temperleyLiebConnection (dynkinPath (n + 2))
      (spinWeight (n + 2)) (spinWeight_pos (n + 2)) ε u' l' r' m'‖ := by
  have h (i : Fin (n + 2)) : i.val + 1 < n + 3 := by omega
  have hε' : (ε : ℂ) ^ 2 = -Complex.exp ((Real.pi / (n + 3 : ℕ) : ℝ) * Complex.I) := by
    rw [hε]
    push_cast
    rfl
  have key := abs_cell_one hε' (h a) (h b) (h c) (h d) (adj_of_ne_zero u'.pos.ne')
    (adj_of_ne_zero l'.pos.ne') (adj_of_ne_zero r'.pos.ne') (adj_of_ne_zero m'.pos.ne')
  rw [spinConnection_eq, temperleyLiebConnection_eq, Complex.norm_real, Real.norm_eq_abs]
  simp only [spinWeight_eq, Fin.ext_iff]
  exact key

end Published2.Paragroup.SpinConnectionSanity
