/-
The cut state sum of the knot 6₁ as its double sum.
-/
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Diagram
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Sum
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.InnerSum
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.KashaevSum.PathSum
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.TwistTransform

/-!
# The cut state sum of the knot `6₁` is the conjugate of its double sum

The word `σ₁ σ₂ σ₃⁻¹ σ₂ σ₃⁻¹ σ₁ σ₂⁻¹` has three free labels `a ≤ b ≤ c`.  The sums over `a` and
`b` are two twists of the inverse symbols, and the transpose of the square root of the twist at
the weight leaves `∑ |(q)ₙ|² ∑ₖ [n, k] q ^ (k² + k)`, the conjugate of the double sum.

## Main results

* `VolumeConjecture.Expansion.SixOne.stateSum_eq`: the state sum.
-/

noncomputable section

open Finset
open scoped ComplexConjugate
open Canon (qPochhammer)
open Canon.MelvinMorton (gaussian)
open Canon.QuantumDilog (root isPrimitiveRoot_root)
open Canon.SixOne (word kashaevSum)

namespace VolumeConjecture.Expansion.SixOne

/-- The labels of the closed strands and the jumps, in the free variables. -/
def labelling (x : Fin 3 → ℤ) : (Fin 3 → ℤ) × (Fin 7 → ℤ) :=
  (![x 0, x 1, x 2], ![0, 0, x 2, 0, x 2 - x 1, 0, x 1 - x 0])

/-- The free variables among the labels and jumps. -/
def freeVariable : Fin 3 → Fin 3 ⊕ Fin 7 := ![.inl 0, .inl 1, .inl 2]

/-- The labels of a path are those of its free variables. -/
theorem labelling_eq {N : ℕ} (a : Fin 3 → ℤ) (k : Fin 7 → ℤ) (_ : InRange N a)
    (hk : InRange N k) (h : IsPath N word k (Fin.cons 0 a) (Fin.cons 0 a)) :
    labelling (fun i => Sum.elim a k (freeVariable i)) = (a, k) := by
  rw [show (Fin.cons 0 a : Fin 4 → ℤ) = ![0, a 0, a 1, a 2] from
    funext fun i => by fin_cases i <;> rfl] at h
  simp [IsPath, InRange, preState, letterSign, Fin.forall_fin_succ, funext_iff] at h hk
  simp only [labelling, freeVariable, Matrix.cons_val, Sum.elim_inl]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> simp <;> omega

/-- A summand of the state sum in the free variables. -/
theorem stateTerm_labelling {N : ℕ} [NeZero N] (a b c : ℕ) (ha : a < N) (hb : b < N)
    (hc : c < N) :
    stateTerm N word (labelling ![(a : ℤ), b, c]).1 (labelling ![(a : ℤ), b, c]).2 =
      if a ≤ b ∧ b ≤ c then
        root N ^ c * qPochhammer (root N) c ^ 2 *
          (gaussian (root N) c b * root N ^ (b ^ 2 + b) *
            (gaussian (root N) b a * root N ^ (a ^ 2 + a) * (qPochhammer (root N) a)⁻¹))
      else 0 := by
  unfold stateTerm
  by_cases h : a ≤ b ∧ b ≤ c
  · rw [if_pos h, if_pos]
    swap
    · simp [labelling, IsPath, InRange, preState, letterSign, Fin.forall_fin_succ,
        funext_iff]
      omega
    obtain ⟨h1, h2⟩ := h
    simp [labelling, pathWeight, preState, letterSign]
    simp (disch := omega) only [crossingWeight_pos_eq, crossingWeight_neg_eq]
    have hq := isPrimitiveRoot_root (NeZero.ne N)
    rw [gaussian_eq_div hq h1 hb, gaussian_eq_div hq h2 hc, ← zpow_natCast (root N) c,
      ← zpow_natCast (root N) (b ^ 2 + b), ← zpow_natCast (root N) (a ^ 2 + a)]
    simp only [root_zpow_eq_phaseFactor]
    have e : ∀ n : ℕ, qPochhammer (root N) n = rootPoch N n := fun n => by simp [rootPoch]
    have e1 : qPochhammer (root N) (c - b) = rootPoch N ((c : ℤ) - b) := by
      rw [e, Nat.cast_sub h2]
    have e2 : qPochhammer (root N) (b - a) = rootPoch N ((b : ℤ) - a) := by
      rw [e, Nat.cast_sub h1]
    rw [e1, e2, e a, e b, e c]
    push_cast
    simp [rootPoch_zero]
    field_simp (disch := exact rootPoch_ne_zero (by omega))
    simp only [phaseFactor_mul]
    refine phaseFactor_congr ?_ ?_
    · rw [Int.even_iff]
      omega
    · simp [Fin.sum_univ_three]
      ring
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    simp [labelling, IsPath, InRange, preState, letterSign, Fin.forall_fin_succ,
      funext_iff] at h'
    omega

/-- The double sum is the conjugate of the sum of the twists at the weight `(q)ₙ (q⁻¹)ₙ`. -/
theorem conj_kashaevSum (N : ℕ) : conj (kashaevSum N) =
    ∑ n ∈ range N, qPochhammer (root N) n * qPochhammer (root N)⁻¹ n * twistSum (root N) n := by
  rw [kashaevSum, map_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_range] at hn
  rw [map_sum, twistSum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  obtain ⟨s, rfl⟩ : ∃ s, n = k + s := ⟨n - k, by omega⟩
  have hN : N ≠ 0 := by omega
  have hq := isPrimitiveRoot_root hN
  have hq0 : root N ≠ 0 := hq.ne_zero hN
  have hk0 := Canon.Kashaev.qPochhammer_ne_zero hq (show k < N by omega)
  have hs0 := Canon.Kashaev.qPochhammer_ne_zero hq (show s < N by omega)
  rw [Canon.SixOne.summand, Nat.add_sub_cancel_left, gaussian_eq_div hq (by omega) hn,
    Nat.add_sub_cancel_left]
  simp only [map_mul, map_div₀, map_inv₀, map_pow, map_neg, map_one, conj_qPochhammer_root,
    conj_root, inv_pow, inv_inv, Canon.Kashaev.qPochhammer_inv hq0]
  rw [choose_two_runs, pow_add (-1 : ℂ),
    show k * (k + s + 1) = k ^ 2 + k + k * s by ring, pow_add (root N) (k ^ 2 + k),
    pow_add (root N) (_ + _), pow_add (root N) ((k + 1).choose 2)]
  field_simp
  ring_nf
  simp

/-- **The state sum is the conjugate of the double sum.** -/
theorem stateSum_eq {N : ℕ} [NeZero N] : stateSum N word = conj (kashaevSum N) := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have hg : ∀ j < N, twistRoot (root N) (twistRoot (root N) (twistRoot (root N)
      fun a => (qPochhammer (root N) a)⁻¹)) j = twistSum (root N) j := fun j hj => by
    rw [← twistRoot_twistRoot_one hq hj]
    exact twistRoot_congr fun i hi => twistRoot_congr fun l hl => twistRoot_inv hq (by omega)
  rw [conj_kashaevSum, ← sum_congr rfl fun j hj => by rw [← hg j (mem_range.1 hj)],
    stateSum_eq_sum_param word freeVariable labelling labelling_eq fun x => funext fun i =>
    by fin_cases i <;> rfl]
  refine mul_left_cancel₀ (inv_ne_zero (hq.ne_zero (NeZero.ne N))) ?_
  rw [← sum_mul_twistRoot hq]
  have hpre : (-halfRoot N) ^ ((3 : ℕ) - ColoredJones.wordExponent word : ℤ) = root N := by
    rw [show ((3 : ℕ) : ℤ) - ColoredJones.wordExponent word = 2 by
      simp [ColoredJones.wordExponent, word], zpow_ofNat, neg_sq, halfRoot,
      ← Complex.exp_nat_mul, root]
    congr 1
    push_cast
    ring
  rw [hpre, inv_mul_cancel_left₀ (hq.ne_zero (NeZero.ne N))]
  have hsplit : ∀ F : (Fin 3 → ℤ) → ℂ, ∑ x : Fin 3 → Fin N, F (intLabels x) =
      ∑ c ∈ range N, ∑ b ∈ range N, ∑ a ∈ range N, F ![(a : ℤ), b, c] := fun F => by
    simp only [← Fin.sum_univ_eq_sum_range]
    rw [← sum_comm, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv ⟨fun t => ![t.2, t.1.1, t.1.2], fun x => ((x 1, x 2), x 0),
      fun _ => rfl, fun x => funext fun i => by fin_cases i <;> rfl⟩ _ _ fun t => ?_).symm
    exact congrArg F (funext fun i => by fin_cases i <;> rfl)
  rw [hsplit fun y => stateTerm N word (labelling y).1 (labelling y).2]
  refine sum_congr rfl fun c hc => ?_
  rw [mem_range] at hc
  rw [twistRoot_twistRoot hq _ hc, mul_sum, ← sum_subset (range_mono (show c + 1 ≤ N by omega))]
  · refine sum_congr rfl fun b hb => ?_
    rw [mem_range] at hb
    rw [twistRoot_twistRoot hq _ (show b < N by omega), mul_sum, mul_sum,
      ← sum_subset (range_mono (show b + 1 ≤ N by omega))]
    · refine sum_congr rfl fun a ha => ?_
      rw [mem_range] at ha
      rw [stateTerm_labelling a b c (by omega) (by omega) hc, if_pos (by omega)]
    · intro a ha ha'
      rw [mem_range] at ha ha'
      rw [stateTerm_labelling a b c ha (by omega) hc, if_neg (by omega)]
  · intro b hb hb'
    rw [mem_range] at hb hb'
    exact sum_eq_zero fun a ha =>
      (stateTerm_labelling a b c (mem_range.1 ha) hb hc).trans (if_neg (by omega))

end VolumeConjecture.Expansion.SixOne

end
