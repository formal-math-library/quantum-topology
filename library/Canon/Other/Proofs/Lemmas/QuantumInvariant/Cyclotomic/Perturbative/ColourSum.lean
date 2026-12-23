import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyJonesBracket
import Canon.Other.Proofs.Lemmas.Skein.Slide.Bridge
import Canon.Other.Proofs.Lemmas.Skein.Slide.ColourReflection

/-!
# Sums over colours below an odd order

Let `r` be odd and `ω` a primitive `r`-th root of unity. The term `[n] J_D(n)(ω)` of a component
in Habiro's colour keeps its value when the dimension `n` becomes `r - n`, which has the other
parity. So a sum of terms with this symmetry times a function of the parities of the dimensions is,
up to a power of two, the sum of the function times the sum of the terms.

## Main results

* `Canon.LinkDiagram.RepresentsFramed.kirbyTerm_update`
* `Canon.Perturbative.two_pow_card_mul_sum_parity_mul`
-/

noncomputable section

open Finset Function LaurentPolynomial
open scoped Manifold

namespace Canon.LinkDiagram

/-- The term of Habiro's colour at the dimensions `n`, at `A = a`. -/
def kirbyTerm (D : LinkDiagram) (a : ℂˣ) (n : D.Component → ℕ) : ℂ :=
  (∏ i, qNat (a ^ 2) (n i)) * bracketEval a (D.framedColoredJones n)

variable {D : LinkDiagram} {F : SpatialFramedLink} {ω : ℂˣ} {M : ℕ}

/-- At a primitive root of odd order `2 M + 1` the term is unchanged when a dimension `n` becomes
`2 M + 1 - n`. -/
theorem RepresentsFramed.kirbyTerm_update (hD : D.RepresentsFramed F) (hM : 1 ≤ M)
    (hω : IsPrimitiveRoot (ω : ℂ) (2 * M + 1)) (n : D.Component → ℕ) (i : D.Component)
    (h₀ : 0 < n i) (h₁ : n i < 2 * M + 1) :
    D.kirbyTerm ω (update n i (2 * M + 1 - n i)) = D.kirbyTerm ω n := by
  classical
  have hA : IsPrimitiveRoot ((-ω : ℂˣ) : ℂ) (2 * (2 * M + 1)) := by
    have h : orderOf ((-1 : ℂ) * (ω : ℂ)) = 2 * (2 * M + 1) := by
      rw [(Commute.all (-1 : ℂ) (ω : ℂ)).orderOf_mul_eq_mul_orderOf_of_coprime,
        ← hω.eq_orderOf, orderOf_neg_one, ringChar.eq_zero, if_neg two_ne_zero.symm]
      rw [← hω.eq_orderOf, orderOf_neg_one, ringChar.eq_zero, if_neg two_ne_zero.symm]
      exact (Nat.coprime_two_left.2 ⟨M, rfl⟩)
    rw [IsPrimitiveRoot.iff_orderOf, ← h, Units.val_neg, neg_one_mul]
  obtain ⟨κ, -, hκ⟩ := hD.exists_evalAt_coloredBracket_eq (-ω)
  set cb := fun m : D.Component → ℕ =>
    bracketEval (-ω) (D.coloredBracket fun x => (m x : ℤ) - 1)
  have hproj : ∃ L : Link, D.IsProjectionOf L := by
    obtain ⟨L, hL, -⟩ := hD
    exact ⟨L, hL⟩
  obtain ⟨L, hL⟩ := hproj
  -- the term in the bracket at `-ω`
  have hterm : ∀ m : D.Component → ℕ, (∀ x, 0 < m x) → D.kirbyTerm ω m =
      (∏ x, (-1 : ℂ) ^ ((m x : ℤ) - 1) * qNat (ω ^ 2) (m x)) * cb m := fun m hm => by
    have hneg := hL.bracketEval_neg_coloredBracket ω fun x => m x - 1
    have hsub : (fun x => ((m x - 1 : ℕ) : ℤ)) = fun x => (m x : ℤ) - 1 :=
      funext fun x => by have := hm x; omega
    rw [hsub] at hneg
    simp only [show ∀ x, ((m x - 1 : ℕ) : ℤ) = (m x : ℤ) - 1 from congrFun hsub] at hneg
    simp only [cb, hneg, kirbyTerm, framedColoredJones, map_mul, prod_mul_distrib]
    rw [show ∀ k : ℤ, bracketEval ω (C k) = (k : ℂ) from
      fun k => LaurentPolynomial.eval₂_C _ _ k, Int.cast_prod]
    simp only [Int.cast_negOnePow, mul_add, mul_one,
      zpow_add₀ (show (-1 : ℂ) ≠ 0 by norm_num), prod_mul_distrib]
    ring
  by_cases hpos : ∀ x, 0 < n x
  swap
  · push Not at hpos
    obtain ⟨x, hx⟩ := hpos
    have hx : n x = 0 := by omega
    have hxi : x ≠ i := fun h => by subst h; omega
    rw [kirbyTerm, kirbyTerm, prod_eq_zero (mem_univ x) (by simp [update_of_ne hxi, hx, qNat_zero]),
      prod_eq_zero (mem_univ x) (by simp [hx, qNat_zero]), zero_mul, zero_mul]
  have hpos' : ∀ x, 0 < update n i (2 * M + 1 - n i) x := fun x => by
    rcases eq_or_ne x i with rfl | hx
    · rw [update_self]; omega
    · rw [update_of_ne hx]; exact hpos x
  rw [hterm _ hpos', hterm _ hpos]
  refine congrArg₂ (· * ·) (prod_congr rfl fun x _ => ?_) ?_
  · rcases eq_or_ne x i with rfl | hx
    swap
    · rw [update_of_ne hx]
    rw [update_self]
    have hq : qNat (ω ^ 2) (2 * M + 1 - n x) = -qNat (ω ^ 2) (n x) := by
      have hv : ((ω ^ 2 : ℂˣ) : ℂ) - (((ω ^ 2)⁻¹ : ℂˣ) : ℂ) ≠ 0 := fun h => by
        have h4 : (ω : ℂ) ^ 4 = 1 := by
          have h' := congrArg (fun t => t * ((ω ^ 2 : ℂˣ) : ℂ)) (sub_eq_zero.1 h)
          simp only [Units.inv_mul] at h'
          rw [← h', Units.val_pow_eq_pow_val]
          ring
        have hdvd := (hω.pow_eq_one_iff_dvd 4).1 h4
        have := Nat.le_of_dvd (by norm_num) hdvd
        obtain rfl : M = 1 := by omega
        norm_num at hdvd
      refine mul_left_cancel₀ hv ?_
      rw [mul_neg, sub_inv_mul_qNat, sub_inv_mul_qNat, neg_sub, Nat.cast_sub h₁.le, zpow_neg,
        zpow_neg, zpow_sub]
      have hone : (ω ^ 2) ^ ((2 * M + 1 : ℕ) : ℤ) = 1 := Units.ext (by
        rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← pow_mul,
          mul_comm, pow_mul, hω.pow_eq_one, one_pow, Units.val_one])
      rw [hone, one_mul, inv_inv]
    rw [hq, show ((2 * M + 1 - n x : ℕ) : ℤ) - 1 = ((n x : ℤ) - 1) + (1 + 2 * ((M : ℤ) - n x)) by
      omega, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_mul]
    norm_num
  · have key : ∀ m : D.Component → ℕ, cb m = Skein.SpaceBracket.threadValue (-ω) F.toFramedLink
        (fun j : Fin F.numComponents =>
          Polynomial.Chebyshev.S ℂ ((m (κ.symm j) : ℤ) - 1)) := fun m => by
      refine Eq.trans ?_ (hκ fun j => (m (κ.symm j) : ℤ) - 1)
      simp only [cb, Function.comp_def, Equiv.symm_apply_apply]
      rfl
    rw [key, key]
    have href := Skein.SpaceBracket.threadValue_colour_reflect hM hA F.toFramedLink (κ i)
      (fun j : Fin F.numComponents => Polynomial.Chebyshev.S ℂ ((n (κ.symm j) : ℤ) - 1))
      ((n i : ℤ) - 1)
    have hself : update (fun j : Fin F.numComponents =>
        Polynomial.Chebyshev.S ℂ ((n (κ.symm j) : ℤ) - 1)) (κ i)
          (Polynomial.Chebyshev.S ℂ ((n i : ℤ) - 1)) =
        fun j => Polynomial.Chebyshev.S ℂ ((n (κ.symm j) : ℤ) - 1) :=
      update_eq_self_iff.2 (by simp)
    refine Eq.trans ?_ (href.trans (congrArg _ hself))
    refine congrArg _ (funext fun j => ?_)
    obtain ⟨x, rfl⟩ := κ.surjective j
    refine Eq.trans ?_ (update_apply _ _ _ _).symm
    rw [Equiv.symm_apply_apply, update_apply]
    by_cases hx : x = i
    · subst hx
      refine Eq.trans ?_ (if_pos (Eq.refl (κ x))).symm
      rw [if_pos rfl]
      exact congrArg _ (by omega)
    · refine Eq.trans ?_ (if_neg (κ.injective.ne hx)).symm
      rw [if_neg hx]

end Canon.LinkDiagram

namespace Canon.Perturbative

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- A sum of terms invariant under `n ↦ r - n` in every dimension, times a function of the
parities of the dimensions, factors up to a power of two. -/
theorem two_pow_card_mul_sum_parity_mul {r : ℕ} (hr : Odd r) (Φ : (C → ZMod 2) → ℂ)
    (H : (C → ℕ) → ℂ)
    (hH : ∀ n i, 0 < n i → n i < r → H (update n i (r - n i)) = H n) :
    (2 : ℂ) ^ Fintype.card C * ∑ n ∈ Fintype.piFinset (fun _ : C => Ico 1 r),
        Φ (fun i => (n i : ZMod 2)) * H n =
      (∑ p, Φ p) * ∑ n ∈ Fintype.piFinset (fun _ : C => Ico 1 r), H n := by
  set box := Fintype.piFinset fun _ : C => Ico 1 r
  set flip : (C → ZMod 2) → (C → ℕ) → C → ℕ := fun s n i => if s i = 0 then n i else r - n i
  have hmem : ∀ s, ∀ n ∈ box, flip s n ∈ box := fun s n hn => by
    simp only [box, Fintype.mem_piFinset, mem_Ico, flip] at hn ⊢
    intro i
    have := hn i
    split_ifs <;> omega
  have hflip : ∀ s, ∀ n ∈ box, flip s (flip s n) = n := fun s n hn => funext fun i => by
    simp only [box, Fintype.mem_piFinset, mem_Ico] at hn
    have := hn i
    simp only [flip]
    split_ifs <;> omega
  have hinv : ∀ s, ∀ n ∈ box, H (flip s n) = H n := fun s n hn => by
    simp only [box, Fintype.mem_piFinset, mem_Ico] at hn
    suffices ∀ t : Finset C, H (fun i => if i ∈ t then flip s n i else n i) = H n by
      simpa using this univ
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [← ih]
      set m := fun i => if i ∈ t then flip s n i else n i
      have hma : m a = n a := if_neg ha
      by_cases hs : s a = 0
      · refine congrArg H (funext fun i => ?_)
        rcases eq_or_ne i a with rfl | hi
        · simp [m, ha, flip, hs]
        · simp [m, hi]
      · rw [← hH m a (by rw [hma]; exact (hn a).1) (by rw [hma]; exact (hn a).2)]
        refine congrArg H (funext fun i => ?_)
        rcases eq_or_ne i a with rfl | hi
        · simp [m, ha, flip, hs]
        · simp [m, hi]
  have hpar : ∀ s, ∀ n ∈ box, (fun i => (flip s n i : ZMod 2)) =
      (fun i => (n i : ZMod 2)) + s := fun s n hn => funext fun i => by
    simp only [box, Fintype.mem_piFinset, mem_Ico] at hn
    simp only [flip, Pi.add_apply]
    split_ifs with h
    · rw [h, add_zero]
    · rw [(show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ h]
      rw [Nat.cast_sub (hn i).2.le, show (r : ZMod 2) = 1 from ZMod.natCast_eq_one_iff_odd.2 hr,
        CharTwo.sub_eq_add, add_comm]
  calc (2 : ℂ) ^ Fintype.card C * ∑ n ∈ box, Φ (fun i => (n i : ZMod 2)) * H n
      = ∑ s : C → ZMod 2, ∑ n ∈ box, Φ (fun i => (n i : ZMod 2)) * H n := by
        rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
        push_cast
        rfl
    _ = ∑ s : C → ZMod 2, ∑ n ∈ box, Φ ((fun i => (n i : ZMod 2)) + s) * H n := by
        refine sum_congr rfl fun s _ => ?_
        refine sum_nbij' (flip s) (flip s) (hmem s) (hmem s) (hflip s) (hflip s) fun n hn => ?_
        rw [← hpar s (flip s n) (hmem s n hn), hflip s n hn, hinv s n hn]
    _ = _ := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun n _ => ?_
        rw [← sum_mul]
        exact congrArg (· * H n) (Fintype.sum_equiv (Equiv.addLeft _) _ Φ fun _ => rfl)

end Canon.Perturbative

end
