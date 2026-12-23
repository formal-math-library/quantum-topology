/-
The cut state sum of the knot 7₄ as the sum of its data.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.InnerSum
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFour.Data
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.TwistTransform

/-!
# The cut state sum of the knot `7₄` is its double twist sum

The word `σ₁ σ₂² σ₃² σ₂ σ₁ σ₃⁻¹ σ₂⁻¹` has four free labels, and the transformations of
`TwistTransform` turn the sum over them into the sum of the data.

## Main definitions

* `VolumeConjecture.Expansion.SevenFour.sumWord`: the word.

## Main results

* `VolumeConjecture.Expansion.SevenFour.stateSum_eq`: its state sum.
-/

noncomputable section

open Finset
open Canon (qPochhammer)
open Canon.MelvinMorton (gaussian)
open Canon.QuantumDilog (root isPrimitiveRoot_root)

namespace VolumeConjecture.Expansion.SevenFour

/-- A braid word with closure the knot `7₄`. -/
def sumWord : List (Fin (3 + 1 - 1) × Bool) :=
  [(0, true), (1, true), (1, true), (2, true), (2, true), (1, true), (0, true), (2, false),
    (1, false)]

/-- The labels of the closed strands and the jumps, in the free variables. -/
def labelling (x : Fin 4 → ℤ) : (Fin 3 → ℤ) × (Fin 9 → ℤ) :=
  (![x 0, x 1, x 2], ![0, 0, x 3, x 1 - x 3, 0, 0, 0, x 2 - x 3, x 1 - x 0])

/-- The free variables among the labels and jumps. -/
def freeVariable : Fin 4 → Fin 3 ⊕ Fin 9 := ![.inl 0, .inl 1, .inl 2, .inr 2]

/-- The labels of a path are those of its free variables. -/
theorem labelling_eq {N : ℕ} (a : Fin 3 → ℤ) (k : Fin 9 → ℤ) (_ : InRange N a)
    (hk : InRange N k) (h : IsPath N sumWord k (Fin.cons 0 a) (Fin.cons 0 a)) :
    labelling (fun i => Sum.elim a k (freeVariable i)) = (a, k) := by
  rw [show (Fin.cons 0 a : Fin 4 → ℤ) = ![0, a 0, a 1, a 2] from
    funext fun i => by fin_cases i <;> rfl] at h
  simp [IsPath, InRange, preState, letterSign, sumWord, Fin.forall_fin_succ, funext_iff]
    at h hk
  simp only [labelling, freeVariable, Matrix.cons_val, Sum.elim_inl, Sum.elim_inr]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> simp <;> omega

/-- A summand of the state sum in the free variables. -/
theorem stateTerm_labelling {N : ℕ} [NeZero N] (a b c d : ℕ) (ha : a < N) (hb : b < N)
    (hc : c < N) (hd : d < N) :
    stateTerm N sumWord (labelling ![(a : ℤ), b, c, d]).1 (labelling ![(a : ℤ), b, c, d]).2 =
      if a ≤ b ∧ d ≤ b ∧ d ≤ c ∧ b + (c - d) < N then
        qPochhammer (root N) (b + (c - d)) * qPochhammer (root N)⁻¹ (b + (c - d)) *
          (qPochhammer (root N) b *
            (gaussian (root N) b a * root N ^ (a ^ 2 + a) * (qPochhammer (root N) a)⁻¹) *
            ((-1) ^ (c - d) * root N ^ (c - d + 1).choose 2 / qPochhammer (root N) (c - d) *
              (root N ^ (d ^ 2 + d + d * (c - d)) /
                (qPochhammer (root N) d * qPochhammer (root N) (b - d))))) else 0 := by
  unfold stateTerm
  by_cases h : a ≤ b ∧ d ≤ b ∧ d ≤ c ∧ b + (c - d) < N
  · rw [if_pos h, if_pos]
    swap
    · simp [labelling, IsPath, InRange, preState, letterSign, sumWord, Fin.forall_fin_succ,
        funext_iff]
      omega
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp [labelling, pathWeight, preState, sumWord, letterSign]
    simp (disch := omega) only [crossingWeight_pos_eq, crossingWeight_neg_eq]
    have hq := isPrimitiveRoot_root (NeZero.ne N)
    obtain ⟨i, rfl⟩ : ∃ i, c = d + i := ⟨c - d, by omega⟩
    rw [Nat.add_sub_cancel_left] at h4 ⊢
    rw [gaussian_eq_div hq h1 hb,
      show qPochhammer (root N)⁻¹ (b + i) = rootPochBar N ((b + i : ℕ) : ℤ) by
        rw [rootPochBar, Int.toNat_natCast],
      rootPochBar_eq (by omega), ← zpow_natCast (root N) (a ^ 2 + a),
      ← zpow_natCast (root N) (d ^ 2 + d + d * i), ← zpow_natCast (root N) ((i + 1).choose 2)]
    simp only [root_zpow_eq_phaseFactor]
    rw [show (-1 : ℂ) ^ i * phaseFactor N 0 (2 * ((i + 1).choose 2 : ℕ)) =
        phaseFactor N i (i * (i + 1)) by
      rw [mul_comm 2 (((i + 1).choose 2 : ℕ) : ℤ), choose_two_succ_mul_two, phaseFactor,
        phaseFactor, zpow_natCast, zpow_zero, one_mul]]
    have e : ∀ n : ℕ, qPochhammer (root N) n = rootPoch N n := fun n => by simp [rootPoch]
    have e1 : qPochhammer (root N) (b - d) = rootPoch N ((b : ℤ) - d) := by
      rw [e, Nat.cast_sub h2]
    have e2 : qPochhammer (root N) (b - a) = rootPoch N ((b : ℤ) - a) := by
      rw [e, Nat.cast_sub h1]
    rw [e1, e2, e a, e b, e d, e i, e (b + i)]
    push_cast
    simp [rootPoch_zero]
    rw [show (d : ℤ) + i + (b - d) = b + i by ring, show (b : ℤ) + i + -i = b by ring,
      show (b : ℤ) + (a - b) = a by ring]
    field_simp (disch := exact rootPoch_ne_zero (by omega))
    ring_nf
    simp only [sq (phaseFactor N (a : ℤ) (-(a : ℤ))), phaseFactor_mul]
    refine phaseFactor_congr ?_ ?_
    · rw [Int.even_iff]
      omega
    · simp [Fin.sum_univ_three]
      ring
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    simp [labelling, IsPath, InRange, preState, letterSign, sumWord, Fin.forall_fin_succ,
      funext_iff] at h'
    omega

/-- The double twist sum is the sum of the data. -/
theorem sum_twistSum_sq_eq {N : ℕ} [NeZero N] :
    ∑ n ∈ range N, root N ^ n * qPochhammer (root N) n ^ 2 * twistSum (root N) n ^ 2 =
      ∑ k ∈ sumData.indices N, sumData.summand N k := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  refine Eq.trans (sum_congr rfl fun n hn => ?_) ((sum_sigma' (range N)
    (fun n => range (n + 1) ×ˢ range (n + 1))
    (fun n p => sumData.summand N ![(n : ℤ), p.1, p.2])).trans ?_)
  · rw [sq (twistSum _ _), twistSum, sum_mul_sum, mul_sum, sum_product]
    refine sum_congr rfl fun k hk => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hn hk hj
    rw [summand_eq (NeZero.ne N) n k j (by omega) (by omega), gaussian_eq_div hq (by omega) hn,
      gaussian_eq_div hq (by omega) hn]
    ring
  · refine sum_nbij' (fun t => ![(t.1 : ℤ), t.2.1, t.2.2])
      (fun k => ⟨(k 0).toNat, (k 1).toNat, (k 2).toNat⟩) ?_ ?_ ?_ ?_ fun _ _ => rfl
    · intro t ht
      simp at ht
      simp [mem_indices]
      omega
    · intro k hk
      rw [mem_indices] at hk
      simp
      omega
    · intro t _
      simp
    · intro k hk
      rw [mem_indices] at hk
      funext i
      fin_cases i <;> simp <;> omega

/-- **The state sum is the sum of the data.** -/
theorem stateSum_eq {N : ℕ} [NeZero N] :
    stateSum N sumWord = ∑ k ∈ sumData.indices N, sumData.summand N k := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  set h := twistRoot (root N) (twistRoot (root N) fun a => (qPochhammer (root N) a)⁻¹)
  have hh : ∀ n < N, twistRoot (root N) h n = twistSum (root N) n := fun n hn => by
    rw [← twistRoot_twistRoot_one hq hn]
    exact twistRoot_congr fun i hi => twistRoot_congr fun j hj => twistRoot_inv hq (by omega)
  rw [← sum_twistSum_sq_eq, stateSum_eq_sum_param sumWord freeVariable labelling labelling_eq
    fun x => funext fun i => by fin_cases i <;> rfl]
  refine Eq.trans ?_ (sum_congr rfl fun n hn => by
    rw [sq (twistSum _ n), show twistSum (root N) n * twistSum (root N) n =
      twistRoot (root N) h n * twistSum (root N) n by rw [hh n (mem_range.1 hn)],
      ← twistRoot_convolution hq h (mem_range.1 hn)])
  rw [sum_mul_twistRoot hq]
  have hpre : (-halfRoot N) ^ ((3 : ℕ) - ColoredJones.wordExponent sumWord : ℤ) = (root N)⁻¹ := by
    rw [show ((3 : ℕ) : ℤ) - ColoredJones.wordExponent sumWord = -2 by
      simp [ColoredJones.wordExponent, sumWord], zpow_neg, zpow_ofNat, neg_sq, halfRoot,
      ← Complex.exp_nat_mul, root]
    congr 2
    push_cast
    ring
  rw [hpre]
  congr 1
  set F := fun a b c d : ℕ =>
    stateTerm N sumWord (labelling ![(a : ℤ), b, c, d]).1 (labelling ![(a : ℤ), b, c, d]).2
  have hlab : ∀ x : Fin 4 → Fin N,
      intLabels x = ![((x 0 : ℕ) : ℤ), (x 1 : ℕ), (x 2 : ℕ), (x 3 : ℕ)] :=
    fun x => funext fun i => by fin_cases i <;> rfl
  calc ∑ x : Fin 4 → Fin N, stateTerm N sumWord (labelling (intLabels x)).1
        (labelling (intLabels x)).2
      = ∑ x ∈ univ.filter (fun x : Fin 4 → Fin N => x 0 ≤ x 1 ∧ x 3 ≤ x 1 ∧ x 3 ≤ x 2 ∧
          (x 1 : ℕ) + ((x 2 : ℕ) - x 3) < N), F (x 0) (x 1) (x 2) (x 3) := by
        refine (sum_filter_of_ne fun x _ hx => ?_).symm.trans (sum_congr rfl fun x _ => ?_)
        · rw [hlab, stateTerm_labelling _ _ _ _ (x 0).isLt (x 1).isLt (x 2).isLt (x 3).isLt]
            at hx
          by_contra hc
          exact hx (if_neg hc)
        · rw [hlab]
    _ = ∑ t ∈ (range N).sigma fun n => (range (n + 1)).sigma fun b =>
          range (b + 1) ×ˢ range (b + 1), F t.2.2.1 t.2.1 (t.2.2.2 + (t.1 - t.2.1)) t.2.2.2 := by
        refine sum_nbij' (fun x => ⟨(x 1 : ℕ) + ((x 2 : ℕ) - x 3), x 1, x 0, x 3⟩)
          (fun t i => Fin.ofNat N (![t.2.2.1, t.2.1, t.2.2.2 + (t.1 - t.2.1), t.2.2.2] i))
          ?_ ?_ ?_ ?_ ?_
        · intro x hx
          simp [← Fin.val_fin_le] at hx
          simp
          omega
        · intro t ht
          simp at ht
          simp [← Fin.val_fin_le, Nat.mod_eq_of_lt (show t.2.2.1 < N by omega),
            Nat.mod_eq_of_lt (show t.2.1 < N by omega),
            Nat.mod_eq_of_lt (show t.2.2.2 + (t.1 - t.2.1) < N by omega),
            Nat.mod_eq_of_lt (show t.2.2.2 < N by omega)]
          omega
        · intro x hx
          simp [← Fin.val_fin_le] at hx
          funext i
          fin_cases i <;> refine Fin.ext ?_ <;> simp
          rw [Nat.mod_eq_of_lt] <;> omega
        · intro t ht
          simp at ht
          obtain ⟨n, b, a, d⟩ := t
          simp only at ht
          simp [Nat.mod_eq_of_lt (show a < N by omega), Nat.mod_eq_of_lt (show b < N by omega),
            Nat.mod_eq_of_lt (show d + (n - b) < N by omega),
            Nat.mod_eq_of_lt (show d < N by omega)]
          omega
        · intro x hx
          simp [← Fin.val_fin_le] at hx
          show F (x 0) (x 1) (x 2) (x 3) =
            F (x 0) (x 1) ((x 3 : ℕ) + ((x 1 : ℕ) + ((x 2 : ℕ) - x 3) - x 1)) (x 3)
          congr 1
          omega
    _ = _ := by
        rw [sum_sigma]
        refine sum_congr rfl fun n hn => ?_
        rw [mem_range] at hn
        rw [sum_sigma, mul_sum]
        refine sum_congr rfl fun b hb => ?_
        rw [mem_range] at hb
        simp only [h]
        rw [twistRoot_twistRoot hq _ (show b < N by omega), mul_sum, mul_sum, sum_mul, sum_product,
          mul_sum]
        refine sum_congr rfl fun a ha => ?_
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun d hd => ?_
        rw [mem_range] at ha hd
        simp only [F]
        rw [stateTerm_labelling a b _ d (by omega) (by omega) (by omega) (by omega),
          if_pos (by omega), Nat.add_sub_cancel_left, show b + (n - b) = n by omega]

end VolumeConjecture.Expansion.SevenFour

end
