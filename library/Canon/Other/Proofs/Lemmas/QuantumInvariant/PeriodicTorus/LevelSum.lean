import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylCharacterTypeA
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.LevelPairing
import Canon.Other.Proofs.QuantumInvariant.WRT.SUn
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Sums over residues and sums over the weights of a level

A function on `ℤ ^ n` invariant under the diagonal and under `r` times the vectors of sum zero,
zero where two coordinates agree modulo `r`, sums over the box of side `n r` to `n ^ (n - 1) r`
times its sum over the permutations of the weights of level `r - n`, shifted by the staircase.

## Main definitions

* `Canon.levelVector`

## Main results

* `Canon.sum_box_eq_sum_levelWeights`
-/

noncomputable section

open Finset

namespace Canon

variable {m : ℕ}

/-- The integer vector with last entry zero over a weight plus half the sum of the positive roots.
-/
def levelVector (a : Fin m → ℕ) : Fin (m + 1) → ℤ :=
  CartanDatum.TypeA.sect fun i => (a i : ℤ) + 1

theorem proj_levelVector (a : Fin m → ℕ) :
    CartanDatum.TypeA.proj (levelVector a) = fun i => (a i : ℤ) + 1 :=
  CartanDatum.TypeA.proj_sect _

theorem levelVector_last (a : Fin m → ℕ) : levelVector a (Fin.last m) = 0 := by
  show (∑ j : Fin m, if (Fin.last m : ℕ) ≤ j then _ else 0) = 0
  exact sum_eq_zero fun j _ => if_neg (by simp)

theorem strictAnti_levelVector (a : Fin m → ℕ) : StrictAnti (levelVector a) :=
  Fin.strictAnti_iff_succ_lt.2 fun i => by
    have := congrFun (proj_levelVector a) i
    rw [CartanDatum.TypeA.proj_apply] at this
    omega

theorem levelVector_mem_Ico {a : Fin m → ℕ} {k : ℕ}
    (ha : a ∈ CartanDatum.levelWeights (m + 1) k) (i : Fin (m + 1)) :
    0 ≤ levelVector a i ∧ levelVector a i < ((k + (m + 1) : ℕ) : ℤ) := by
  have hle : ∑ j, a j ≤ k := (mem_filter.1 ha).2
  refine ⟨levelVector_last a ▸ (strictAnti_levelVector a).antitone (Fin.le_last i),
    ((strictAnti_levelVector a).antitone (Fin.zero_le i)).trans_lt ?_⟩
  show (∑ j : Fin m, if ((0 : Fin (m + 1)) : ℕ) ≤ j then (a j : ℤ) + 1 else 0) < _
  simp only [Fin.val_zero, Nat.zero_le, if_true, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have : ∑ j : Fin m, (a j : ℤ) ≤ k := by exact_mod_cast hle
  push_cast
  omega

/-! ### Lifts of residues -/

section Lift

variable {n r : ℕ}

/-- The number of residues below that at `i`. -/
def residueRank (b : Fin n → Fin r) (i : Fin n) : ℕ :=
  (univ.filter fun i' => b i' < b i).card

theorem residueRank_lt (b : Fin n → Fin r) (i : Fin n) : residueRank b i < n := by
  refine (card_lt_card ((filter_ssubset (p := fun i' => b i' < b i)).2
    ⟨i, mem_univ i, lt_irrefl _⟩)).trans_eq ?_
  simp

theorem residueRank_lt_residueRank {b : Fin n → Fin r} {i i' : Fin n} (h : b i < b i') :
    residueRank b i < residueRank b i' :=
  card_lt_card (ssubset_iff_of_subset (fun x hx => by
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact hx.trans h) |>.2 ⟨i, by simp [h], by simp⟩)

/-- The lift of residues that adds `r` to the `j` smallest. -/
def residueLift (b : Fin n → Fin r) (j : ℕ) (i : Fin n) : ℤ :=
  b i + if residueRank b i < j then (r : ℤ) else 0

theorem card_residueRank_lt {b : Fin n → Fin r} (hb : Function.Injective b) {j : ℕ} (hj : j ≤ n) :
    (univ.filter fun i => residueRank b i < j).card = j := by
  have hinj : Function.Injective fun i => (⟨residueRank b i, residueRank_lt b i⟩ : Fin n) :=
    fun i i' h => by
      by_contra hne
      rcases lt_or_gt_of_ne (hb.ne hne) with h' | h'
      · exact (residueRank_lt_residueRank h').ne (Fin.mk.inj h)
      · exact (residueRank_lt_residueRank h').ne' (Fin.mk.inj h)
  refine (card_bij (fun i _ => (⟨residueRank b i, residueRank_lt b i⟩ : Fin n))
    (t := univ.filter fun x : Fin n => (x : ℕ) < j) (by simp) (fun i _ i' _ h => hinj h)
    (fun x hx => ?_)).trans ?_
  · obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.1 hinj) x
    exact ⟨i, by simpa [← hi] using hx, hi⟩
  · rw [Fin.card_filter_val_lt, min_eq_right hj]

/-- A vector in a window of length less than `r` is the lift of its residues by the number of its
entries from `r` on. -/
theorem residueLift_eq {l : Fin n → ℤ} {b : Fin n → Fin r} (h0 : ∀ i, 0 ≤ l i)
    (hw : ∀ i i', l i < l i' + r) (hl : ∀ i, (b i : ℤ) = l i % r) (h2 : ∀ i, l i < 2 * r) :
    residueLift b (univ.filter fun i => (r : ℤ) ≤ l i).card = l := by
  have hr : ∀ i, (b i : ℤ) = if (r : ℤ) ≤ l i then l i - r else l i := fun i => by
    rw [hl]
    split_ifs with h
    · rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by linarith [h2 i])]
    · exact Int.emod_eq_of_lt (h0 i) (by omega)
  have key : ∀ i, residueRank b i < (univ.filter fun i => (r : ℤ) ≤ l i).card ↔ (r : ℤ) ≤ l i := by
    intro i
    constructor
    · intro h
      by_contra hi
      refine not_le.2 h (card_le_card fun i' hi' => ?_)
      simp only [mem_filter, mem_univ, true_and] at hi' ⊢
      rw [Fin.lt_def]
      have e := hr i
      have e' := hr i'
      rw [if_neg hi] at e
      rw [if_pos hi'] at e'
      have := hw i' i
      omega
    · intro hi
      refine card_lt_card (ssubset_iff_of_subset ?_ |>.2 ⟨i, by simp [hi], by simp⟩)
      intro i' hi'
      simp only [mem_filter, mem_univ, true_and, Fin.lt_def] at hi' ⊢
      by_contra hn
      have e := hr i
      have e' := hr i'
      rw [if_pos hi] at e
      rw [if_neg hn] at e'
      have := hw i i'
      omega
  funext i
  have e := hr i
  simp only [residueLift, key]
  split_ifs at e ⊢ <;> omega

end Lift

/-- An invariant sum over a box is a sum over residues and sectors. -/
theorem sum_box_eq_sum_residues {r : ℕ} {G : (Fin (m + 1) → ℤ) → ℂ}
    (hdiag : ∀ l (c : ℤ), G (l + fun _ => c) = G l)
    (hroot : ∀ l b : Fin (m + 1) → ℤ, ∑ i, b i = 0 → G (l + (r : ℤ) • b) = G l) :
    ∑ l : Fin (m + 1) → Fin ((m + 1) * r), G (fun i => (l i : ℤ)) =
      ((m + 1 : ℕ) : ℂ) ^ m * ∑ b : Fin (m + 1) → Fin r, ∑ j : Fin (m + 1),
        G ((fun i => (b i : ℤ)) + (r : ℤ) • Pi.single 0 ((j : ℕ) : ℤ)) := by
  have hshift : ∀ l (t : Fin (m + 1) → ℤ) (z : ℤ), ((m + 1 : ℕ) : ℤ) ∣ ∑ i, t i - z →
      G (l + (r : ℤ) • t) = G (l + (r : ℤ) • Pi.single 0 z) := fun l t z ⟨q, hq⟩ => by
    rw [show l + (r : ℤ) • t = (l + (r : ℤ) • Pi.single 0 z + fun _ => (r : ℤ) * q) +
      (r : ℤ) • (t - Pi.single 0 z - fun _ => q) from funext fun i => by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring, hroot _ _ ?_,
      hdiag]
    simp [sum_sub_distrib]
    push_cast at hq
    linarith
  rw [sum_box_split, sum_comm, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp (Fin.snocEquiv fun _ => Fin (m + 1)), Fintype.sum_prod_type_right]
  calc ∑ y : Fin m → Fin (m + 1), ∑ x : Fin (m + 1),
        G ((fun i => (b i : ℤ)) + (r : ℤ) • fun i =>
          ((Fin.snocEquiv (fun _ => Fin (m + 1)) (x, y) i : Fin (m + 1)) : ℤ))
      = ∑ _y : Fin m → Fin (m + 1), ∑ j : Fin (m + 1),
          G ((fun i => (b i : ℤ)) + (r : ℤ) • Pi.single 0 ((j : ℕ) : ℤ)) := by
        refine sum_congr rfl fun y _ => Fintype.sum_equiv (Equiv.addLeft (∑ k, y k)) _ _ fun x => ?_
        refine hshift _ _ _ ?_
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snocEquiv_apply, Fin.snoc_castSucc, Fin.snoc_last, Equiv.coe_addLeft,
          Fin.val_add]
        have h : ((∑ k, y k : Fin (m + 1)) : ℕ) = (∑ k, (y k : ℕ)) % (m + 1) := by
          induction (univ : Finset (Fin m)) using Finset.induction_on with
          | empty => simp
          | insert x S hx ih => rw [sum_insert hx, sum_insert hx, Fin.val_add, ih, Nat.add_mod_mod]
        rw [h, Nat.mod_add_mod, Int.natCast_mod]
        push_cast
        exact Int.dvd_self_sub_emod
    _ = _ := by simp [sum_const, nsmul_eq_mul]

/-- An invariant sum over a box is one over the permuted weights of the level. -/
theorem sum_box_eq_sum_levelWeights {k r : ℕ} (hr : r = k + (m + 1))
    {G : (Fin (m + 1) → ℤ) → ℂ} (hdiag : ∀ l (c : ℤ), G (l + fun _ => c) = G l)
    (hroot : ∀ l b : Fin (m + 1) → ℤ, ∑ i, b i = 0 → G (l + (r : ℤ) • b) = G l)
    (hwall : ∀ l (i j : Fin (m + 1)), i ≠ j → (r : ℤ) ∣ l i - l j → G l = 0) :
    ∑ l : Fin (m + 1) → Fin ((m + 1) * r), G (fun i => (l i : ℤ)) =
      ((m + 1 : ℕ) : ℂ) ^ m * r * ∑ a ∈ CartanDatum.levelWeights (m + 1) k,
        ∑ σ : Equiv.Perm (Fin (m + 1)), G (levelVector a ∘ σ) := by
  classical
  rw [sum_box_eq_sum_residues hdiag hroot, mul_assoc]
  congr 1
  set A := CartanDatum.levelWeights (m + 1) k
  -- the window of a permuted weight shifted by `c < r`
  let w : (↥A × Equiv.Perm (Fin (m + 1))) × Fin r → Fin (m + 1) → ℤ := fun x i =>
    levelVector x.1.1.1 (x.1.2 i) + (x.2 : ℕ)
  have hw : ∀ x i, 0 ≤ w x i ∧ (∀ i', w x i < w x i' + r) ∧ w x i < 2 * r := fun x i => by
    have hm : ∀ i, 0 ≤ levelVector x.1.1.1 (x.1.2 i) ∧ levelVector x.1.1.1 (x.1.2 i) < (r : ℤ) :=
      fun i => by
        have h := levelVector_mem_Ico x.1.1.2 (x.1.2 i)
        rw [← hr] at h
        exact h
    have := x.2.isLt
    refine ⟨?_, fun i' => ?_, ?_⟩
    · simp only [w]; linarith [(hm i).1]
    · simp only [w]; linarith [(hm i).2, (hm i').1]
    · simp only [w]; linarith [(hm i).2, (Int.ofNat_lt.2 this)]
  have hinj : ∀ x, Function.Injective (w x) := fun x i i' h => x.1.2.injective
    ((strictAnti_levelVector x.1.1.1).injective (add_right_cancel h))
  have hrpos : 0 < r := by omega
  let res : (↥A × Equiv.Perm (Fin (m + 1))) × Fin r → Fin (m + 1) → Fin r := fun x i =>
    ⟨(w x i % r).toNat, by
      have h1 := Int.emod_nonneg (w x i) (Int.natCast_ne_zero.2 hrpos.ne')
      have h2 := Int.emod_lt_of_pos (w x i) (Int.natCast_pos.2 hrpos)
      omega⟩
  have hres : ∀ x i, (res x i : ℤ) = w x i % r := fun x i =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hrpos.ne'))
  have hlift : ∀ x, residueLift (res x) (univ.filter fun i => (r : ℤ) ≤ w x i).card = w x :=
    fun x => residueLift_eq (fun i => (hw x i).1) (fun i => (hw x i).2.1) (hres x)
      fun i => (hw x i).2.2
  have hcount : ∀ x, (univ.filter fun i => (r : ℤ) ≤ w x i).card < m + 1 := fun x => by
    refine (card_lt_card (filter_ssubset.2 ⟨x.1.2.symm (Fin.last m), mem_univ _, ?_⟩)).trans_eq
      (by simp)
    simp only [w, Equiv.apply_symm_apply]
    have e : levelVector x.1.1.1 (Fin.last m) = 0 := levelVector_last _
    have := x.2.isLt
    omega
  rw [← Fintype.sum_prod_type',
    ← sum_filter_of_ne (s := univ) (p := fun x : (Fin (m + 1) → Fin r) × Fin (m + 1) =>
      Function.Injective x.1) ?hne]
  case hne =>
    intro x _ hne
    by_contra hb
    obtain ⟨i, i', he, hii⟩ := Function.not_injective_iff.1 hb
    refine hne (hwall _ i i' hii ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he]
    exact ⟨(Pi.single 0 ((x.2 : ℕ) : ℤ) : Fin (m + 1) → ℤ) i -
      (Pi.single 0 ((x.2 : ℕ) : ℤ) : Fin (m + 1) → ℤ) i', by ring⟩
  have hval : ∀ x i, w x i = levelVector x.1.1.1 (x.1.2 i) + (x.2 : ℕ) := fun _ _ => rfl
  refine (sum_bij (s := univ)
    (f := fun x : (↥A × Equiv.Perm (Fin (m + 1))) × Fin r => G (levelVector x.1.1.1 ∘ x.1.2))
    (fun x _ => (res x, (⟨_, hcount x⟩ : Fin (m + 1)))) (fun x _ => ?_) (fun x _ x' _ h => ?_)
    (fun y hy => ?_) fun x _ => ?_).symm.trans ?_
  · refine mem_filter.2 ⟨mem_univ _, fun i i' h => hinj x ?_⟩
    obtain ⟨q, hq⟩ : (r : ℤ) ∣ w x i' - w x i := Int.ModEq.dvd <| by
      rw [Int.ModEq, ← hres, ← hres]
      exact congrArg (fun u : Fin r => (u : ℤ)) h
    have h1 := (hw x i).2.1 i'
    have h2 := (hw x i').2.1 i
    have : q = 0 := by
      rcases lt_trichotomy q 0 with hq0 | hq0 | hq0
      · nlinarith
      · exact hq0
      · nlinarith
    subst this
    linarith
  · -- the window determines the weight, the permutation and the shift
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    have hww : w x = w x' := by rw [← hlift x, ← hlift x', h.1, h.2]
    set τ := x'.1.2 * x.1.2⁻¹ with hτ
    have he : ∀ i, levelVector x.1.1.1 i + (x.2 : ℕ) = levelVector x'.1.1.1 (τ i) + (x'.2 : ℕ) :=
      fun i => by
        have := congrFun hww (x.1.2⁻¹ i)
        simpa [hval, τ] using this
    have hmono : StrictMono τ := fun i i' hii => by
      have h1 := strictAnti_levelVector x.1.1.1 hii
      exact (strictAnti_levelVector x'.1.1.1).lt_iff_gt.1 (by linarith [he i, he i'])
    have hid : ∀ i, τ i = i := fun i =>
      congrFun ((hmono.range_inj strictMono_id).1 (by simp [τ.surjective.range_eq])) i
    have hc : x.2 = x'.2 := by
      have := he (Fin.last m)
      rw [hid, show levelVector x.1.1.1 (Fin.last m) = 0 from levelVector_last _,
        show levelVector x'.1.1.1 (Fin.last m) = 0 from levelVector_last _, zero_add,
            zero_add] at this
      exact Fin.ext (Int.ofNat.inj this)
    have hv : levelVector x.1.1.1 = levelVector x'.1.1.1 := funext fun i => by
      have := he i
      rw [hid, hc] at this
      linarith
    have ha : x.1.1 = x'.1.1 := Subtype.ext (funext fun i => by
      have := congrFun (congrArg CartanDatum.TypeA.proj hv) i
      simpa [proj_levelVector] using this)
    refine Prod.ext (Prod.ext ha ?_) hc
    have : τ = 1 := Equiv.ext hid
    rw [hτ, mul_inv_eq_one] at this
    exact this.symm
  · -- every regular residue with a sector has a window
    obtain ⟨b, j⟩ := y
    have hb : Function.Injective b := (mem_filter.1 hy).2
    set l := residueLift b j with hldef
    have hbr : ∀ i, (b i : ℕ) < r := fun i => (b i).isLt
    have hl0 : ∀ i, 0 ≤ l i ∧ l i < 2 * r := fun i => by
      have := hbr i
      simp only [l, residueLift]
      split_ifs <;> omega
    have hwin : ∀ i i', l i < l i' + r := fun i i' => by
      have := hbr i
      have := hbr i'
      simp only [l, residueLift]
      split_ifs with h1 h2 h2
      · omega
      · have : b i < b i' := lt_of_not_ge fun hle => h2 (lt_of_le_of_lt
          (card_le_card fun x hx => by
            simp only [mem_filter, mem_univ, true_and] at hx ⊢
            exact hx.trans_le hle) h1)
        rw [Fin.lt_def] at this
        omega
      · omega
      · omega
    have hmod : ∀ i, (b i : ℤ) = l i % r := fun i => by
      simp only [l, residueLift]
      split_ifs
      · rw [Int.add_emod_right, Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.2 (hbr i))]
      · rw [add_zero, Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.2 (hbr i))]
    have hcard : (univ.filter fun i => (r : ℤ) ≤ l i).card = j := by
      rw [← card_residueRank_lt hb j.isLt.le]
      refine congrArg card (filter_congr fun i _ => ?_)
      have := hbr i
      simp only [l, residueLift]
      split_ifs with h <;> simp only [h, iff_true, iff_false] <;> omega
    have hlinj : Function.Injective l := fun i i' h => hb (Fin.ext (Int.ofNat.inj (by
      show ((b i : ℕ) : ℤ) = (b i' : ℕ)
      rw [hmod, hmod, h])))
    set π := Tuple.sort fun i => -l i with hπ
    have hanti : StrictAnti (l ∘ π) := fun i i' hii => by
      have := (Tuple.monotone_sort fun i => -l i) hii.le
      exact lt_of_le_of_ne (neg_le_neg_iff.1 this) fun e =>
        hii.ne' (π.injective (hlinj e))
    have hgap : ∀ i : Fin m, l (π i.succ) + 1 ≤ l (π i.castSucc) := fun i =>
      hanti Fin.castSucc_lt_succ
    let a : Fin m → ℕ := fun i => (l (π i.castSucc) - l (π i.succ) - 1).toNat
    have hvec : ∀ i, levelVector a i = l (π i) - l (π (Fin.last m)) := fun i => by
      have := CartanDatum.TypeA.proj_eq_iff.1 (show CartanDatum.TypeA.proj (levelVector a) =
        CartanDatum.TypeA.proj (l ∘ π) from funext fun i => by
          rw [proj_levelVector, CartanDatum.TypeA.proj_apply]
          simp only [a, Function.comp_apply]
          have := hgap i
          omega) i
      rw [levelVector_last] at this
      simp only [Function.comp_apply] at this
      linarith
    have haA : a ∈ A := by
      have hsum : ∑ i, (a i : ℤ) ≤ k := by
        have h0 := hvec 0
        have hspread := hwin (π 0) (π (Fin.last m))
        rw [show levelVector a 0 = ∑ i, ((a i : ℤ) + 1) by
          show (∑ j : Fin m, if ((0 : Fin (m + 1)) : ℕ) ≤ j then (a j : ℤ) + 1 else 0) = _
          simp, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one] at h0
        push_cast [hr] at hspread
        linarith
      have hsum' : ∑ i, a i ≤ k := by exact_mod_cast hsum
      exact mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => mem_range.2 (Nat.lt_succ_of_le
        ((single_le_sum (fun j _ => Nat.zero_le (a j)) (mem_univ i)).trans hsum')), hsum'⟩
    have hc : (l (π (Fin.last m))).toNat < r := by
      obtain ⟨i, hi⟩ : ∃ i, l i < r := by
        by_contra hall
        push Not at hall
        rw [filter_true_of_mem fun i _ => hall i, card_univ, Fintype.card_fin] at hcard
        exact j.isLt.ne' hcard
      have := hanti.antitone (Fin.le_last (π.symm i))
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
      omega
    let x₀ : (↥A × Equiv.Perm (Fin (m + 1))) × Fin r := ((⟨a, haA⟩, π⁻¹), ⟨_, hc⟩)
    have hx : w x₀ = l := funext fun i => by
      rw [hval]
      simp [x₀, hvec, Int.toNat_of_nonneg (hl0 _).1]
    refine ⟨x₀, mem_univ _, Prod.ext (funext fun i => Fin.ext (Int.ofNat.inj ?_)) (Fin.ext ?_)⟩
    · show ((res x₀ i : ℕ) : ℤ) = (b i : ℕ)
      rw [hres, hx, hmod]
    · show (univ.filter fun i => (r : ℤ) ≤ w x₀ i).card = j
      rw [hx, hcard]
  · -- the values agree
    have hz : G (w x) = G (levelVector x.1.1.1 ∘ x.1.2) := by
      rw [show w x = (levelVector x.1.1.1 ∘ x.1.2) + fun _ => ((x.2 : ℕ) : ℤ) from rfl, hdiag]
    rw [← hz]
    set J := (univ.filter fun i => (r : ℤ) ≤ w x i).card with hJ
    have hJinj : Function.Injective (res x) := fun i i' h => hinj x (by
      have e := congrFun (hlift x)
      rw [← e i, ← e i', residueLift, residueLift,
        show residueRank (res x) i = residueRank (res x) i' by rw [residueRank, residueRank, h], h])
    conv_lhs => rw [← hlift x]
    rw [show residueLift (res x) J = ((fun i => ((res x i : ℕ) : ℤ)) +
        (r : ℤ) • Pi.single 0 (J : ℤ)) + (r : ℤ) • ((fun i =>
          if residueRank (res x) i < J then (1 : ℤ) else 0) - Pi.single 0 (J : ℤ)) from
      funext fun i => by
        simp only [residueLift, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        split_ifs <;> ring, hroot _ _ ?_]
    simp only [Pi.sub_apply]
    rw [sum_sub_distrib, sum_boole, card_residueRank_lt hJinj (hcount x).le]
    simp [J]
  · rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum,
      Fintype.sum_prod_type]
    rw [sum_coe_sort A fun a => ∑ σ : Equiv.Perm (Fin (m + 1)), G (levelVector a ∘ σ)]

end Canon

end
