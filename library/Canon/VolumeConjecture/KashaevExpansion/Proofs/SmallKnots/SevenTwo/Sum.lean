/-
The cut state sum of the knot 7₂ as a double twist sum.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.InnerSum
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.TwistTransform

/-!
# The cut state sum of the knot `7₂` is its double twist sum

The word `σ₁ σ₂ σ₃³ σ₂ σ₁ σ₃⁻¹ σ₂⁻¹` has three free labels `a ≤ b ≤ c`, and the transformations
of `TwistTransform` turn the sum over them into the double twist sum.

## Main definitions

* `VolumeConjecture.Expansion.SevenTwo.sumWord`: the word.

## Main results

* `VolumeConjecture.Expansion.SevenTwo.stateSum_eq`: its state sum.
-/

noncomputable section

open Finset
open Canon (qPochhammer)
open Canon.MelvinMorton (gaussian)
open Canon.QuantumDilog (root isPrimitiveRoot_root)

namespace VolumeConjecture.Expansion.SevenTwo

/-- A braid word with closure the knot `7₂`. -/
def sumWord : List (Fin (3 + 1 - 1) × Bool) :=
  [(0, true), (1, true), (2, true), (2, true), (2, true), (1, true), (0, true), (2, false),
    (1, false)]

/-- The labels of the closed strands and the jumps, in the free variables. -/
def labelling (x : Fin 3 → ℤ) : (Fin 3 → ℤ) × (Fin 9 → ℤ) :=
  (![x 0, x 1, x 2], ![0, 0, 0, x 2, 0, 0, 0, x 2 - x 1, x 1 - x 0])

/-- The free variables among the labels and jumps. -/
def freeVariable : Fin 3 → Fin 3 ⊕ Fin 9 := ![.inl 0, .inl 1, .inl 2]

/-- The labels of a path are those of its free variables. -/
theorem labelling_eq {N : ℕ} (a : Fin 3 → ℤ) (k : Fin 9 → ℤ) (_ : InRange N a)
    (hk : InRange N k) (h : IsPath N sumWord k (Fin.cons 0 a) (Fin.cons 0 a)) :
    labelling (fun i => Sum.elim a k (freeVariable i)) = (a, k) := by
  rw [show (Fin.cons 0 a : Fin 4 → ℤ) = ![0, a 0, a 1, a 2] from
    funext fun i => by fin_cases i <;> rfl] at h
  simp [IsPath, InRange, preState, letterSign, sumWord, Fin.forall_fin_succ, funext_iff]
    at h hk
  simp only [labelling, freeVariable, Matrix.cons_val, Sum.elim_inl]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> simp <;> omega

/-- A summand of the state sum in the free variables. -/
theorem stateTerm_labelling {N : ℕ} [NeZero N] (a b c : ℕ) (ha : a < N) (hb : b < N)
    (hc : c < N) :
    stateTerm N sumWord (labelling ![(a : ℤ), b, c]).1 (labelling ![(a : ℤ), b, c]).2 =
      if a ≤ b ∧ b ≤ c then
        qPochhammer (root N) c * qPochhammer (root N)⁻¹ c *
          (gaussian (root N) c b * root N ^ (b ^ 2 + b) *
            (gaussian (root N) b a * root N ^ (a ^ 2 + a) * (qPochhammer (root N) a)⁻¹))
      else 0 := by
  unfold stateTerm
  by_cases h : a ≤ b ∧ b ≤ c
  · rw [if_pos h, if_pos]
    swap
    · simp [labelling, IsPath, InRange, preState, letterSign, sumWord, Fin.forall_fin_succ,
        funext_iff]
      omega
    obtain ⟨h1, h2⟩ := h
    simp [labelling, pathWeight, preState, sumWord, letterSign]
    simp (disch := omega) only [crossingWeight_pos_eq, crossingWeight_neg_eq]
    have hq := isPrimitiveRoot_root (NeZero.ne N)
    rw [gaussian_eq_div hq h1 hb, gaussian_eq_div hq h2 hc,
      show qPochhammer (root N)⁻¹ c = rootPochBar N c by simp [rootPochBar],
      rootPochBar_eq (by omega), ← zpow_natCast (root N) (b ^ 2 + b),
      ← zpow_natCast (root N) (a ^ 2 + a)]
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
    simp [labelling, IsPath, InRange, preState, letterSign, sumWord, Fin.forall_fin_succ,
      funext_iff] at h'
    omega

/-- **The state sum is the double twist sum.** -/
theorem stateSum_eq {N : ℕ} [NeZero N] :
    stateSum N sumWord = ∑ n ∈ range N, root N ^ n * qPochhammer (root N) n ^ 2 *
      ∑ s ∈ range (n + 1), gaussian (root N) n s * root N ^ (s ^ 2 + s) * twistSum (root N) s := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  set g := twistRoot (root N) (twistRoot (root N) (twistRoot (root N)
    (twistRoot (root N) fun a => (qPochhammer (root N) a)⁻¹)))
  have hg : ∀ n < N, twistRoot (root N) g n = ∑ s ∈ range (n + 1),
      gaussian (root N) n s * root N ^ (s ^ 2 + s) * twistSum (root N) s := fun n hn => by
    rw [← twistRoot_twistRoot hq (twistSum (root N)) hn]
    refine twistRoot_congr fun i hi => twistRoot_congr fun j hj => ?_
    rw [← twistRoot_twistRoot_one hq (show j < N by omega)]
    exact twistRoot_congr fun k hk => twistRoot_congr fun l hl => twistRoot_inv hq (by omega)
  rw [stateSum_eq_sum_param sumWord freeVariable labelling labelling_eq fun x => funext fun i =>
    by fin_cases i <;> rfl]
  refine Eq.trans ?_ (sum_congr rfl fun n hn => by rw [← hg n (mem_range.1 hn)])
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
  have hsplit : ∀ F : (Fin 3 → ℤ) → ℂ, ∑ x : Fin 3 → Fin N, F (intLabels x) =
      ∑ c ∈ range N, ∑ b ∈ range N, ∑ a ∈ range N, F ![(a : ℤ), b, c] := fun F => by
    simp only [← Fin.sum_univ_eq_sum_range]
    rw [← sum_comm, ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv ⟨fun t => ![t.2, t.1.1, t.1.2], fun x => ((x 1, x 2), x 0),
      fun _ => rfl, fun x => funext fun i => by fin_cases i <;> rfl⟩ _ _ fun t => ?_).symm
    exact congrArg F (funext fun i => by fin_cases i <;> rfl)
  rw [hsplit fun y => stateTerm N sumWord (labelling y).1 (labelling y).2]
  refine sum_congr rfl fun c hc => ?_
  rw [mem_range] at hc
  simp only [g]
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

end VolumeConjecture.Expansion.SevenTwo

end
