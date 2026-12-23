import Canon.Other.Proofs.QuantumInvariant.ADO
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.RMatrix

/-!
# The matrices of coloured braids at a root of unity

A crossing matrix is invertible, keeps the total index of a state and commutes with the iterated
coproduct of `F`. Hence the braid closed up except for its first strand acts by a scalar.
-/

noncomputable section

open Matrix

namespace Canon.ADO

open UnrolledQuantumGroup BraidWord

variable {r : ℕ} {n : ℕ}

/-- The entry of a crossing on two strands, from the indices `i`, `j` to `k`, `l`. -/
def pairEntry (r : ℕ) (α β : ℂ) (k l i j : ℕ) : ℂ :=
  if k + l = i + j ∧ j ≤ k then crossingCoeff r α β i j (k - j) else 0

lemma crossingMatrix_apply (c : Fin (n + 1) → ℂ) (p : Fin n) (g f : Fin (n + 1) → Fin r) :
    crossingMatrix r c p g f =
      if ∀ s, s ≠ p.castSucc → s ≠ p.succ → g s = f s then
        pairEntry r (c p.castSucc) (c p.succ) (g p.castSucc) (g p.succ) (f p.castSucc) (f p.succ)
      else 0 := by
  simp only [crossingMatrix, pairEntry, of_apply, ite_and, Fin.val_fin_le]

lemma isUnit_crossingMatrix [r.AtLeastTwo] (c : Fin (n + 1) → ℂ) (p : Fin n) :
    IsUnit (crossingMatrix r c p) := by
  refine mulVec_injective_iff_isUnit.1 fun u v huv => sub_eq_zero.1 (funext fun f => ?_)
  have h0 : crossingMatrix r c p *ᵥ (u - v) = 0 := by rw [mulVec_sub]; exact sub_eq_zero.2 huv
  generalize hd : u - v = d at h0 ⊢
  suffices H : ∀ k, ∀ f : Fin (n + 1) → Fin r, (f p.succ : ℕ) = k → d f = 0 from H _ f rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro f hf
    have hne : p.castSucc ≠ p.succ := by simp [Fin.ext_iff]
    have h := congrFun h0 (f ∘ Equiv.swap p.castSucc p.succ)
    rw [mulVec, dotProduct, Finset.sum_eq_single f] at h
    · rw [crossingMatrix_apply, if_pos fun s h1 h2 => by
        simp [Equiv.swap_apply_of_ne_of_ne h1 h2]] at h
      simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h
      rw [pairEntry, if_pos ⟨by omega, le_rfl⟩, Nat.sub_self] at h
      simpa [crossingCoeff, qPow_ne_zero] using h
    · intro f' _ hf'
      by_cases hlt : (f' p.succ : ℕ) < k
      · simp [ih _ hlt f' rfl]
      refine mul_eq_zero_of_left ?_ _
      rw [crossingMatrix_apply]
      split_ifs with hs
      · rw [pairEntry, if_neg]
        simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        rintro ⟨hsum, hle⟩
        refine hf' (funext fun s => ?_)
        by_cases h1 : s = p.castSucc
        · subst h1; ext; omega
        by_cases h2 : s = p.succ
        · subst h2; ext; omega
        simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using (hs s h1 h2).symm
      · rfl
    · simp

lemma qBracket_mul_sub {a b c d : ℂ} (h : a + b = c + d) :
    qBracket r a * qBracket r b - qBracket r c * qBracket r d =
      (qPow r (c - d) + qPow r (d - c)) - (qPow r (a - b) + qPow r (b - a)) := by
  simp only [qBracket, mul_sub, sub_mul, ← qPow_add]
  rw [show -a + -b = -c + -d by linear_combination -h, h]
  ring_nf

variable [r.AtLeastTwo]

lemma crossing_recursion (α : ℂ) {x m : ℕ} (hm : m + 1 < r) :
    rMatrixCoeff r (m + 1) * (hwCoeff r α (x + (m + 1)) - hwCoeff r α x) =
      rMatrixCoeff r m * (qPow r (hwWeight r α x) - qPow r (-hwWeight r α (x + m))) := by
  have h1 : qBracket r 1 ≠ 0 := qBracket_one_ne_zero
  have hb : qBracket r ((m + 1 : ℕ) : ℂ) ≠ 0 := qBracket_natCast_ne_zero m.succ_pos hm
  have hc := rMatrixCoeff_succ (r := r) hm
  rw [show qNat (qRoot r) (m + 1) = qBracket r (m + 1 : ℕ) / qBracket r 1 from
    (eq_div_iff h1).2 (by rw [mul_comm]; exact qBracket_one_mul_qNat _)] at hc
  have key : qBracket r ((x + (m + 1) : ℕ) : ℂ) * qBracket r (α + r - (x + (m + 1) : ℕ)) -
      qBracket r (x : ℂ) * qBracket r (α + r - x) =
      qBracket r ((m + 1 : ℕ) : ℂ) * qBracket r (α + r - 2 * x - (m + 1 : ℕ)) := by
    rw [qBracket_mul_sub (by push_cast; ring)]
    simp only [qBracket, mul_sub, sub_mul, ← qPow_add]
    push_cast
    ring_nf
  have key' : qPow r m * qBracket r (α + r - 2 * x - (m + 1 : ℕ)) =
      qPow r (hwWeight r α x) - qPow r (-hwWeight r α (x + m)) := by
    simp only [qBracket, hwWeight, mul_sub, ← qPow_add]
    push_cast
    ring_nf
  rw [hwCoeff, hwCoeff, ← key']
  generalize qBracket r (α + r - 2 * x - (m + 1 : ℕ)) = B at key ⊢
  field_simp at hc ⊢
  linear_combination rMatrixCoeff r (m + 1) * key +
    B * hc

/-- The crossing of two strands exchanges the two coproducts of `F`. -/
lemma pairEntry_comm_F (α β : ℂ) {i j k l : ℕ} (hi : i < r) (hj : j < r) (hk : k < r)
    (hl : l < r) (hs : k + l = i + j + 1) :
    (if i + 1 < r then pairEntry r α β k l (i + 1) j else 0) +
        qPow r (-hwWeight r α i) * (if j + 1 < r then pairEntry r α β k l i (j + 1) else 0) =
      (if 0 < k then pairEntry r α β (k - 1) l i j else 0) +
        qPow r (-hwWeight r β k) * (if 0 < l then pairEntry r α β k (l - 1) i j else 0) := by
  rcases lt_trichotomy k j with hkj | rfl | hkj
  · simp [pairEntry, show ¬ j ≤ k by omega, show ¬ j ≤ k - 1 by omega,
      show ¬ j + 1 ≤ k by omega]
  · obtain rfl : l = i + 1 := by omega
    have h3 : (if 0 < k then pairEntry r α β (k - 1) (i + 1) i k else 0) = 0 := by
      split_ifs
      · rw [pairEntry, if_neg (by omega)]
      · rfl
    rw [h3, if_pos hl, if_pos i.succ_pos, Nat.add_sub_cancel]
    simp only [pairEntry, show ¬ k + 1 ≤ k by omega, and_false, if_false, ite_self, mul_zero,
      add_zero, zero_add, le_refl, and_true, if_pos (add_comm k (i + 1)), if_pos (add_comm k i)]
    simp only [crossingCoeff, Nat.sub_self, Finset.range_zero, Finset.prod_empty,
      rMatrixCoeff_zero, mul_one, one_mul, tsub_zero, add_zero, ← qPow_add]
    congr 1
    simp only [hwWeight]
    push_cast
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, k = j + (m + 1) := ⟨k - j - 1, by omega⟩
    have hij : i = l + m := by omega
    subst hij
    have hm : m + 1 < r := by omega
    have hP : (∏ t ∈ Finset.range (m + 1), hwCoeff r α (l + m + 1 - t)) =
        hwCoeff r α (l + (m + 1)) * ∏ t ∈ Finset.range m, hwCoeff r α (l + m - t) := by
      rw [Finset.prod_range_succ', mul_comm]
      congr 1
      exact Finset.prod_congr rfl fun t _ => by congr 1; omega
    have hP' : (∏ t ∈ Finset.range (m + 1), hwCoeff r α (l + m - t)) =
        hwCoeff r α l * ∏ t ∈ Finset.range m, hwCoeff r α (l + m - t) := by
      rw [Finset.prod_range_succ, mul_comm]
      congr 2
      omega
    have hrec := crossing_recursion (r := r) α (x := l) hm
    set Q := qPow r (hwWeight r α l * hwWeight r β (j + (m + 1)) / 2) with hQ
    have e1 : (if l + m + 1 < r then pairEntry r α β (j + (m + 1)) l (l + m + 1) j else 0) =
        rMatrixCoeff r (m + 1) * (hwCoeff r α (l + (m + 1)) *
          ∏ t ∈ Finset.range m, hwCoeff r α (l + m - t)) * Q := by
      split_ifs with h
      · rw [pairEntry, if_pos ⟨by omega, by omega⟩, crossingCoeff, Nat.add_sub_cancel_left, hP,
          show l + m + 1 - (m + 1) = l by omega]
      · rw [show l + (m + 1) = r by omega, hwCoeff_self]; simp
    have e2 : (if j + 1 < r then pairEntry r α β (j + (m + 1)) l (l + m) (j + 1) else 0) =
        rMatrixCoeff r m * (∏ t ∈ Finset.range m, hwCoeff r α (l + m - t)) * Q := by
      rw [if_pos (by omega), pairEntry, if_pos ⟨by omega, by omega⟩, crossingCoeff,
        show j + (m + 1) - (j + 1) = m by omega, show l + m - m = l by omega,
        show j + 1 + m = j + (m + 1) by omega]
    have e3 : (if 0 < j + (m + 1) then pairEntry r α β (j + (m + 1) - 1) l (l + m) j else 0) =
        rMatrixCoeff r m * (∏ t ∈ Finset.range m, hwCoeff r α (l + m - t)) *
          (qPow r (hwWeight r α l) * Q) := by
      rw [if_pos (by omega), pairEntry, if_pos ⟨by omega, by omega⟩, crossingCoeff,
        show j + (m + 1) - 1 - j = m by omega, show l + m - m = l by omega, hQ, ← qPow_add]
      congr 2
      simp only [hwWeight]
      push_cast
      ring
    have e4 : qPow r (-hwWeight r β (j + (m + 1))) *
        (if 0 < l then pairEntry r α β (j + (m + 1)) (l - 1) (l + m) j else 0) =
        rMatrixCoeff r (m + 1) * (hwCoeff r α l *
          ∏ t ∈ Finset.range m, hwCoeff r α (l + m - t)) * Q := by
      split_ifs with h
      · rw [pairEntry, if_pos ⟨by omega, by omega⟩, crossingCoeff, Nat.add_sub_cancel_left, hP',
          show l + m - (m + 1) = l - 1 by omega, mul_comm (qPow r _), mul_assoc, ← qPow_add, hQ]
        congr 2
        simp only [hwWeight, Nat.cast_sub (show 1 ≤ l from h)]
        push_cast
        ring
      · rw [show l = 0 by omega]; simp [hwCoeff_zero]
    rw [e1, e2, e3, e4]
    linear_combination (Q * ∏ t ∈ Finset.range m, hwCoeff r α (l + m - t)) * hrec

/-- The product of the actions of `K⁻¹` on the factors before `s`. -/
def leftWeight (r : ℕ) (c : Fin (n + 1) → ℂ) (x : Fin (n + 1) → ℕ) (s : Fin (n + 1)) : ℂ :=
  ∏ t ∈ Finset.Iio s, qPow r (-hwWeight r (c t) (x t))

/-- The matrix of the iterated coproduct of `F` on states. -/
def coproductF (r : ℕ) (c : Fin (n + 1) → ℂ) :
    Matrix (Fin (n + 1) → Fin r) (Fin (n + 1) → Fin r) ℂ :=
  of fun g f => ∑ s, if ∀ t, (g t : ℕ) = f t + if t = s then 1 else 0 then
    leftWeight r c (fun t => f t) s else 0

/-- The entry of a crossing, for states with values in `ℕ`. -/
def natEntry (r : ℕ) (c : Fin (n + 1) → ℂ) (p : Fin n) (x y : Fin (n + 1) → ℕ) : ℂ :=
  if ∀ s, s ≠ p.castSucc → s ≠ p.succ → x s = y s then
    pairEntry r (c p.castSucc) (c p.succ) (x p.castSucc) (x p.succ) (y p.castSucc) (y p.succ)
  else 0

omit [r.AtLeastTwo] in
lemma crossingMatrix_eq_natEntry (c : Fin (n + 1) → ℂ) (p : Fin n) (g f : Fin (n + 1) → Fin r) :
    crossingMatrix r c p g f = natEntry r c p (fun t => g t) (fun t => f t) := by
  simp only [crossingMatrix_apply, natEntry, Fin.val_inj]

omit [r.AtLeastTwo] in
lemma natEntry_eq_zero {c : Fin (n + 1) → ℂ} {p : Fin n} {x y : Fin (n + 1) → ℕ}
    {t : Fin (n + 1)} (h1 : t ≠ p.castSucc) (h2 : t ≠ p.succ) (h : x t ≠ y t) :
    natEntry r c p x y = 0 := by
  rw [natEntry, if_neg fun hs => h (hs t h1 h2)]

omit [r.AtLeastTwo] in
lemma mul_coproductF_apply (M : Matrix (Fin (n + 1) → Fin r) (Fin (n + 1) → Fin r) ℂ)
    (N : (Fin (n + 1) → ℕ) → (Fin (n + 1) → ℕ) → ℂ)
    (hMN : ∀ g f, M g f = N (fun t => g t) (fun t => f t))
    (c : Fin (n + 1) → ℂ) (g f : Fin (n + 1) → Fin r) :
    (M * coproductF r c) g f = ∑ s, if (f s : ℕ) + 1 < r then
      leftWeight r c (fun t => f t) s *
        N (fun t => g t) (Function.update (fun t => (f t : ℕ)) s (f s + 1)) else 0 := by
  simp only [Matrix.mul_apply, coproductF, of_apply, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · rw [Finset.sum_eq_single (Function.update f s ⟨f s + 1, h⟩)]
    · rw [if_pos fun t => by rcases eq_or_ne t s with rfl | ht <;> simp [*], hMN, mul_comm]
      congr 2
      funext t
      rcases eq_or_ne t s with rfl | ht <;> simp [*]
    · intro e _ he
      rw [if_neg fun h' => he (funext fun t => Fin.ext ?_)]
      rcases eq_or_ne t s with rfl | ht
      · simpa using h' t
      · simpa [ht] using h' t
    · simp
  · refine Finset.sum_eq_zero fun e _ => if_neg fun h' => h ?_
    have := h' s
    simp only [if_true] at this
    have := (e s).isLt
    omega

omit [r.AtLeastTwo] in
lemma coproductF_mul_apply (M : Matrix (Fin (n + 1) → Fin r) (Fin (n + 1) → Fin r) ℂ)
    (N : (Fin (n + 1) → ℕ) → (Fin (n + 1) → ℕ) → ℂ)
    (hMN : ∀ g f, M g f = N (fun t => g t) (fun t => f t))
    (c : Fin (n + 1) → ℂ) (g f : Fin (n + 1) → Fin r) :
    (coproductF r c * M) g f = ∑ s, if 0 < (g s : ℕ) then
      leftWeight r c (fun t => g t) s *
        N (Function.update (fun t => (g t : ℕ)) s (g s - 1)) (fun t => f t) else 0 := by
  simp only [Matrix.mul_apply, coproductF, of_apply, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · rw [Finset.sum_eq_single (Function.update g s ⟨g s - 1, by omega⟩)]
    · rw [if_pos fun t => by rcases eq_or_ne t s with rfl | ht <;> simp [*] <;> omega, hMN]
      congr 1
      · refine Finset.prod_congr rfl fun t ht => ?_
        simp [(Finset.mem_Iio.1 ht).ne]
      · congr 1
        funext t
        rcases eq_or_ne t s with rfl | ht <;> simp [*]
    · intro e _ he
      rw [if_neg fun h' => he (funext fun t => Fin.ext ?_)]
      rcases eq_or_ne t s with rfl | ht
      · have := h' t
        simp at this ⊢
        omega
      · simpa [ht] using (h' t).symm
    · simp
  · refine Finset.sum_eq_zero fun e _ => if_neg fun h' => h ?_
    have := h' s
    simp only [if_true] at this
    omega

/-- A crossing commutes with the iterated coproduct of `F`. -/
lemma crossingMatrix_comm_coproductF (c : Fin (n + 1) → ℂ) (p : Fin n) :
    crossingMatrix r c p * coproductF r c =
      coproductF r (coloursAbove c p) * crossingMatrix r c p := by
  ext g f
  rw [mul_coproductF_apply _ _ (crossingMatrix_eq_natEntry c p),
    coproductF_mul_apply _ _ (crossingMatrix_eq_natEntry c p)]
  have hne : p.castSucc ≠ p.succ := by simp [Fin.ext_iff]
  have hmem : p.succ ∈ Finset.univ.erase p.castSucc := by simp [hne.symm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.castSucc),
    ← Finset.add_sum_erase _ _ hmem,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ p.castSucc), ← Finset.add_sum_erase _ _ hmem,
    ← add_assoc, ← add_assoc]
  set a := c p.castSucc with ha
  set b := c p.succ with hb
  congr 1
  · -- the two strands of the crossing
    by_cases hs : ∀ t, t ≠ p.castSucc → t ≠ p.succ → (g t : ℕ) = f t
    swap
    · push Not at hs
      obtain ⟨t, h1, h2, ht⟩ := hs
      rw [natEntry_eq_zero h1 h2, natEntry_eq_zero h1 h2, natEntry_eq_zero h1 h2,
        natEntry_eq_zero h1 h2] <;> simp [h1, h2, ht]
    have hW : leftWeight r (coloursAbove c p) (fun t => g t) p.castSucc =
        leftWeight r c (fun t => f t) p.castSucc := by
      refine Finset.prod_congr rfl fun t ht => ?_
      have h1 : t ≠ p.castSucc := (Finset.mem_Iio.1 ht).ne
      have h2 : t ≠ p.succ :=
        ((Finset.mem_Iio.1 ht).trans (Fin.castSucc_lt_succ (i := p))).ne
      simp [coloursAbove, Equiv.swap_apply_of_ne_of_ne h1 h2, hs t h1 h2]
    have hIio : Finset.Iio p.succ = insert p.castSucc (Finset.Iio p.castSucc) := by
      ext t; simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_succ]; omega
    rw [show leftWeight r c (fun t => (f t : ℕ)) p.succ = qPow r (-hwWeight r a (f p.castSucc)) *
        leftWeight r c (fun t => (f t : ℕ)) p.castSucc by
          rw [leftWeight, hIio, Finset.prod_insert (by simp)]; rfl,
      show leftWeight r (coloursAbove c p) (fun t => (g t : ℕ)) p.succ =
        qPow r (-hwWeight r b (g p.castSucc)) *
          leftWeight r (coloursAbove c p) (fun t => (g t : ℕ)) p.castSucc by
          rw [leftWeight, hIio, Finset.prod_insert (by simp)]
          simp [leftWeight, coloursAbove, hb], hW]
    simp only [natEntry, Function.update_self, Function.update_of_ne hne,
      Function.update_of_ne hne.symm]
    by_cases hsum : (g p.castSucc : ℕ) + g p.succ = f p.castSucc + f p.succ + 1
    · have key := pairEntry_comm_F a b (f p.castSucc).isLt (f p.succ).isLt (g p.castSucc).isLt
        (g p.succ).isLt hsum
      rw [if_pos fun t h1 h2 => by simpa [h1] using hs t h1 h2,
        if_pos fun t h1 h2 => by simpa [h2] using hs t h1 h2,
        if_pos fun t h1 h2 => by simpa [h1] using hs t h1 h2,
        if_pos fun t h1 h2 => by simpa [h2] using hs t h1 h2]
      generalize leftWeight r c (fun t => (f t : ℕ)) p.castSucc = W
      split_ifs at key ⊢ <;> linear_combination W * key
    · have z : ∀ x y u v : ℕ, x + y ≠ u + v →
          pairEntry r (c p.castSucc) (c p.succ) x y u v = 0 :=
        fun x y u v h => if_neg fun h' => h h'.1
      rcases Nat.eq_zero_or_pos (g p.castSucc : ℕ) with hp0 | hp0 <;>
        rcases Nat.eq_zero_or_pos (g p.succ : ℕ) with hq0 | hq0 <;>
        simp (disch := omega) only [z, mul_zero, ite_self, add_zero]
  · -- the strands beside it
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hs
    obtain ⟨h2, h1⟩ := hs
    simp only [natEntry, Function.update_of_ne h1.symm, Function.update_of_ne h2.symm]
    let P : Prop := (g s : ℕ) = f s + 1 ∧ ∀ t, t ≠ p.castSucc → t ≠ p.succ → t ≠ s →
      (g t : ℕ) = f t
    have c1 : (∀ t, t ≠ p.castSucc → t ≠ p.succ →
        (g t : ℕ) = Function.update (fun t => (f t : ℕ)) s (f s + 1) t) ↔ P :=
      ⟨fun h => ⟨by simpa using h s h1 h2, fun t x y z => by simpa [z] using h t x y⟩,
        fun h t x y => by
          rcases eq_or_ne t s with rfl | z
          · simpa using h.1
          · simpa [z] using h.2 t x y z⟩
    have c2 : 0 < (g s : ℕ) → ((∀ t, t ≠ p.castSucc → t ≠ p.succ →
        Function.update (fun t => (g t : ℕ)) s (g s - 1) t = f t) ↔ P) := fun hpos =>
      ⟨fun h => ⟨by have := h s h1 h2; simp at this; omega, fun t x y z => by
          simpa [z] using h t x y⟩,
        fun h t x y => by
          rcases eq_or_ne t s with rfl | z
          · have := h.1
            simp
            omega
          · simpa [z] using h.2 t x y z⟩
    by_cases hg : P
    swap
    · simp only [c1, hg, if_false, mul_zero, ite_self]
      split_ifs with hpos h4
      · exact absurd ((c2 hpos).1 h4) hg
      all_goals simp
    have hpos : 0 < (g s : ℕ) := by have := hg.1; omega
    have hlt : (f s : ℕ) + 1 < r := by have := hg.1; have := (g s).isLt; omega
    rw [if_pos hlt, if_pos hpos, if_pos (c1.2 hg), if_pos ((c2 hpos).2 hg)]
    simp only [pairEntry]
    split_ifs with hk
    · congr 1
      set h : Fin (n + 1) → ℂ := fun t => -hwWeight r (c t) (f t) with hh
      set h' : Fin (n + 1) → ℂ := fun t => -hwWeight r (coloursAbove c p t) (g t) with hh'
      suffices H : ∏ t ∈ Finset.Iio s, qPow r (h' t) = ∏ t ∈ Finset.Iio s, qPow r (h t) from
        H.symm
      by_cases hp : p.castSucc < s
      · have hp' : p.succ < s := lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.1 hp) h2.symm
        have hm : p.succ ∈ (Finset.Iio s).erase p.castSucc := by simp [hne.symm, hp']
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_Iio.2 hp), ← Finset.mul_prod_erase _ _ hm,
          ← Finset.mul_prod_erase _ _ (Finset.mem_Iio.2 hp), ← Finset.mul_prod_erase _ _ hm,
          ← mul_assoc, ← mul_assoc, ← qPow_add, ← qPow_add]
        congr 1
        · congr 1
          simp only [hh, hh', coloursAbove, Function.comp_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_right, hwWeight]
          have : ((g p.castSucc : ℕ) : ℂ) + (g p.succ : ℕ) =
              (f p.castSucc : ℕ) + (f p.succ : ℕ) := mod_cast hk.1
          linear_combination 2 * this
        · refine Finset.prod_congr rfl fun t ht => ?_
          simp only [Finset.mem_erase, Finset.mem_Iio] at ht
          simp [hh, hh', coloursAbove, Equiv.swap_apply_of_ne_of_ne ht.2.1 ht.1,
            hg.2 t ht.2.1 ht.1 ht.2.2.ne]
      · refine Finset.prod_congr rfl fun t ht => ?_
        rw [Finset.mem_Iio] at ht
        have a1 : t ≠ p.castSucc := fun e => hp (e ▸ ht)
        have a2 : t ≠ p.succ := fun e => hp ((Fin.castSucc_lt_succ (i := p)).trans (e ▸ ht))
        simp [hh, hh', coloursAbove, Equiv.swap_apply_of_ne_of_ne a1 a2,
          hg.2 t a1 a2 ht.ne]
    · simp

omit [r.AtLeastTwo] in
lemma coloursAbove_coloursAbove {κ : Type*} (c : Fin (n + 1) → κ) (p : Fin n) :
    coloursAbove (coloursAbove c p) p = c := by
  funext s
  simp [coloursAbove]

/-- What commutes with every crossing commutes with every braid word. -/
lemma braidMatrix_comm
    (X : (Fin (n + 1) → ℂ) → Matrix (Fin (n + 1) → Fin r) (Fin (n + 1) → Fin r) ℂ)
    (hX : ∀ c p, crossingMatrix r c p * X c = X (coloursAbove c p) * crossingMatrix r c p) :
    ∀ (w : BraidWord (n + 1)) (c : Fin (n + 1) → ℂ),
      braidMatrix r c w * X c = X (topColours c w) * braidMatrix r c w
  | [], c => by simp [braidMatrix, topColours]
  | (p, b) :: w, c => by
    have hl : letterMatrix r c (p, b) * X c = X (coloursAbove c p) * letterMatrix r c (p, b) := by
      cases b
      · have h := hX (coloursAbove c p) p
        rw [coloursAbove_coloursAbove] at h
        have hu := (Matrix.isUnit_iff_isUnit_det _).1
          (isUnit_crossingMatrix (r := r) (coloursAbove c p) p)
        simp only [letterMatrix]
        calc (crossingMatrix r (coloursAbove c p) p)⁻¹ * X c
            = (crossingMatrix r (coloursAbove c p) p)⁻¹ * (X c *
                crossingMatrix r (coloursAbove c p) p) *
                (crossingMatrix r (coloursAbove c p) p)⁻¹ := by
              rw [mul_assoc, mul_assoc, mul_nonsing_inv _ hu, mul_one]
          _ = X (coloursAbove c p) * (crossingMatrix r (coloursAbove c p) p)⁻¹ := by
              rw [← h, ← mul_assoc, nonsing_inv_mul _ hu, one_mul]
      · exact hX c p
    rw [braidMatrix, topColours_cons, mul_assoc, hl, ← mul_assoc, braidMatrix_comm X hX w,
      mul_assoc]

/-- A braid keeps the total index of a state. -/
lemma sum_eq_of_braidMatrix_ne_zero {c : Fin (n + 1) → ℂ} {w : BraidWord (n + 1)}
    {g f : Fin (n + 1) → Fin r} (h : braidMatrix r c w g f ≠ 0) :
    ∑ t, (g t : ℕ) = ∑ t, (f t : ℕ) := by
  let T : Matrix (Fin (n + 1) → Fin r) (Fin (n + 1) → Fin r) ℂ :=
    diagonal fun e => ((∑ t, (e t : ℕ) : ℕ) : ℂ)
  have hT := congrFun (congrFun (braidMatrix_comm (fun _ => T) (fun c p => ?_) w c) g) f
  · simp only [T, mul_diagonal, diagonal_mul] at hT
    rw [mul_comm _ (braidMatrix r c w g f)] at hT
    exact_mod_cast (mul_left_cancel₀ h hT).symm
  · ext g f
    simp only [T, mul_diagonal, diagonal_mul]
    by_cases hz : crossingMatrix r c p g f = 0
    · simp [hz]
    rw [crossingMatrix_apply] at hz
    split_ifs at hz with hs
    · rw [pairEntry] at hz
      split_ifs at hz with hk
      · rw [mul_comm]
        congr 2
        have hne : p.castSucc ≠ p.succ := by simp [Fin.ext_iff]
        have hm : p.succ ∈ Finset.univ.erase p.castSucc := by simp [hne.symm]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.castSucc),
          ← Finset.add_sum_erase _ _ hm,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ p.castSucc),
          ← Finset.add_sum_erase _ _ hm, ← add_assoc, ← add_assoc, hk.1]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        simp only [Finset.mem_erase] at ht
        rw [hs t ht.2.1 ht.1]
      · simp at hz
    · simp at hz

lemma openTrace_apply_of_ne {c : Fin (n + 1) → ℂ} {w : BraidWord (n + 1)} {i j : Fin r}
    (h : i ≠ j) : openTrace r c w i j = 0 := by
  refine Finset.sum_eq_zero fun x _ => mul_eq_zero_of_left (by_contra fun hne => h ?_) _
  simpa [Fin.sum_univ_succ, Fin.val_inj] using sum_eq_of_braidMatrix_ne_zero hne

lemma qPow_two_mul_self : qPow r (2 * r) = 1 :=
  (qPow_eq_one_iff (NeZero.ne r)).2 ⟨1, by simp⟩

lemma openTrace_diag_succ (c : Fin (n + 1) → ℂ) (w : BraidWord (n + 1))
    (hw : topColours c w = c) {j : ℕ} (hj : j + 1 < r) :
    openTrace r c w ⟨j + 1, hj⟩ ⟨j + 1, hj⟩ =
      openTrace r c w ⟨j, by omega⟩ ⟨j, by omega⟩ := by
  set M := braidMatrix r c w with hM
  have hcomm : M * coproductF r c = coproductF r c * M := by
    have := braidMatrix_comm (coproductF r) crossingMatrix_comm_coproductF w c
    rwa [hw] at this
  let N : (Fin (n + 1) → ℕ) → (Fin (n + 1) → ℕ) → ℂ := fun x y =>
    if h : (∀ t, x t < r) ∧ ∀ t, y t < r then
      M (fun t => ⟨x t, h.1 t⟩) (fun t => ⟨y t, h.2 t⟩) else 0
  have hN : ∀ g f : Fin (n + 1) → Fin r, M g f = N (fun t => g t) (fun t => f t) :=
    fun g f => by simp [N]
  let J : Fin r := ⟨j, by omega⟩
  let J' : Fin r := ⟨j + 1, hj⟩
  let μ : (Fin n → Fin r) → ℂ := fun x => ∏ s, qPow r ((1 - r) * hwWeight r (c s.succ) (x s))
  have key : ∑ x, μ x * (M * coproductF r c) (Fin.cons J' x) (Fin.cons J x) =
      ∑ x, μ x * (coproductF r c * M) (Fin.cons J' x) (Fin.cons J x) := by rw [hcomm]
  simp only [mul_coproductF_apply M N hN, coproductF_mul_apply M N hN, Fin.sum_univ_succ
    (n := n), mul_add, Finset.sum_add_distrib, Finset.mul_sum] at key
  have h0 : ∀ x : Fin n → Fin r,
      leftWeight r c (fun t => ((Fin.cons J x : Fin (n + 1) → Fin r) t : ℕ)) 0 = 1 ∧
      leftWeight r c (fun t => ((Fin.cons J' x : Fin (n + 1) → Fin r) t : ℕ)) 0 = 1 := fun x => by
    have h : Finset.Iio (0 : Fin (n + 1)) = ∅ := by ext; simp
    simp [leftWeight, h]
  have e1 : ∀ x : Fin n → Fin r,
      Function.update (fun t => ((Fin.cons J x : Fin (n + 1) → Fin r) t : ℕ)) 0 (j + 1) =
        fun t => ((Fin.cons J' x : Fin (n + 1) → Fin r) t : ℕ) := fun x => by
    funext t; cases t using Fin.cases <;> simp [J', Fin.succ_ne_zero]
  have e2 : ∀ x : Fin n → Fin r,
      Function.update (fun t => ((Fin.cons J' x : Fin (n + 1) → Fin r) t : ℕ)) 0 j =
        fun t => ((Fin.cons J x : Fin (n + 1) → Fin r) t : ℕ) := fun x => by
    funext t; cases t using Fin.cases <;> simp [J, Fin.succ_ne_zero]
  have hJ : (J : ℕ) = j := rfl
  have hJ' : (J' : ℕ) = j + 1 := rfl
  simp only [Fin.cons_zero, Fin.cons_succ, hJ, hJ', if_pos hj, if_pos j.succ_pos,
    Nat.add_sub_cancel] at key
  simp only [(h0 _).1, (h0 _).2, e1, e2, one_mul, ← hN] at key
  have rest : ∀ a : Fin n,
      (∑ x : Fin n → Fin r, μ x * if (x a : ℕ) + 1 < r then
          leftWeight r c (fun t => ((Fin.cons J x : Fin (n + 1) → Fin r) t : ℕ)) a.succ *
            N (fun t => ((Fin.cons J' x : Fin (n + 1) → Fin r) t : ℕ))
              (Function.update (fun t => ((Fin.cons J x : Fin (n + 1) → Fin r) t : ℕ)) a.succ
                (x a + 1)) else 0) =
      ∑ x : Fin n → Fin r, μ x * if 0 < (x a : ℕ) then
          leftWeight r c (fun t => ((Fin.cons J' x : Fin (n + 1) → Fin r) t : ℕ)) a.succ *
            N (Function.update (fun t => ((Fin.cons J' x : Fin (n + 1) → Fin r) t : ℕ)) a.succ
                (x a - 1)) (fun t => ((Fin.cons J x : Fin (n + 1) → Fin r) t : ℕ)) else 0 := by
    intro a
    simp only [mul_ite, mul_zero, ← Finset.sum_filter]
    refine Finset.sum_bij' (fun x hx => Function.update x a ⟨x a + 1, (Finset.mem_filter.1 hx).2⟩)
      (fun x _ => Function.update x a ⟨x a - 1, by omega⟩)
      (fun x hx => Finset.mem_filter.2
          ⟨Finset.mem_univ _, by simp⟩) (fun x hx => by simp at hx ⊢; omega)
      (fun x hx => by simp)
      (fun x hx => by
        simp at hx
        simp [show (x a : ℕ) - 1 + 1 = x a by omega]) fun x hx => ?_
    have hμ : μ (Function.update x a ⟨x a + 1, (Finset.mem_filter.1 hx).2⟩) =
        μ x * qPow r (-2 * (1 - r)) := by
      simp only [μ]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
        Finset.prod_congr rfl fun t ht => by rw [Function.update_of_ne (Finset.mem_erase.1 ht).1],
        mul_right_comm, ← qPow_add]
      congr 2
      simp only [Function.update_self, hwWeight]
      push_cast
      ring
    have hI : Finset.Iio a.succ = insert 0 ((Finset.Iio a.succ).erase 0) :=
      (Finset.insert_erase (by simp)).symm
    have hW : ∀ y : Fin n → Fin r,
        (∀ t, t ≠ a → y t = x t) →
        leftWeight r c (fun t => ((Fin.cons J' y : Fin (n + 1) → Fin r) t : ℕ)) a.succ =
          qPow r 2 *
            leftWeight r c (fun t => ((Fin.cons J x : Fin (n + 1) → Fin r) t : ℕ)) a.succ := by
      intro y hy
      rw [leftWeight, leftWeight, hI, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
        ← mul_assoc, ← qPow_add]
      congr 1
      · congr 1
        simp only [Fin.cons_zero, J, J', hwWeight]
        push_cast
        ring
      · refine Finset.prod_congr rfl fun t ht => ?_
        simp only [Finset.mem_erase, Finset.mem_Iio] at ht
        obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.2 ht.1
        simp [hy t fun e => ht.2.ne (e ▸ rfl)]
    rw [hμ, hW _ fun t ht => Function.update_of_ne ht _ _, Function.update_self]
    simp only [Nat.add_sub_cancel]
    rw [mul_assoc (μ x), ← mul_assoc (qPow r (-2 * (1 - r))), ← mul_assoc (qPow r _) (qPow r 2),
      ← qPow_add, show (-2 * (1 - (r : ℂ)) + 2) = 2 * r by ring, qPow_two_mul_self, one_mul]
    congr 3
    · funext t
      cases t using Fin.cases with
      | zero => simp [(Fin.succ_ne_zero a).symm]
      | succ t => rcases eq_or_ne t a with rfl | ht <;> simp [Function.update_of_ne, *]
    · funext t
      cases t using Fin.cases with
      | zero => simp [(Fin.succ_ne_zero a).symm]
      | succ t => rcases eq_or_ne t a with rfl | ht <;> simp [Function.update_of_ne, *]
  rw [Finset.sum_comm, Finset.sum_comm (γ := Fin n → Fin r) (α := Fin n)] at key
  rw [Finset.sum_congr rfl fun a _ => rest a] at key
  simpa [openTrace, μ, M, J, J', mul_comm] using add_right_cancel key

/-- The closed-up braid acts on the open strand by a scalar, namely the diagonal entry at the
highest weight. -/
theorem openTrace_eq_smul (c : Fin (n + 1) → ℂ) (w : BraidWord (n + 1))
    (hw : topColours c w = c) :
    openTrace r c w =
      openTrace r c w ⟨0, NeZero.pos r⟩ ⟨0, NeZero.pos r⟩ • (1 : Matrix (Fin r) (Fin r) ℂ) := by
  ext ⟨i, hi⟩ j
  by_cases h : (⟨i, hi⟩ : Fin r) = j
  · subst h
    simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
    induction i with
    | zero => rfl
    | succ i ih => rw [openTrace_diag_succ c w hw hi, ih]
  · simp [openTrace_apply_of_ne h, h]

end Canon.ADO
