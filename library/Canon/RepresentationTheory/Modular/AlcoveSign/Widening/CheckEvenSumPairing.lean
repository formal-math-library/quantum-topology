import Canon.RepresentationTheory.Modular.AlcoveSign
import Mathlib.LinearAlgebra.RootSystem.Reduced


namespace AlcoveSignCheck

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N}

theorem root_reflectionPerm_self (k : ι) :
    P.root (P.reflectionPerm k k) = - P.root k := by
  rw [root_reflectionPerm, reflection_apply_self]

theorem reflectionPerm_reflectionPerm_self (α k : ι) :
    P.reflectionPerm α (P.reflectionPerm k k) =
      P.reflectionPerm (P.reflectionPerm α k) (P.reflectionPerm α k) := by
  apply P.root.injective
  rw [root_reflectionPerm, root_reflectionPerm_self, root_reflectionPerm_self, map_neg,
    root_reflectionPerm]

theorem reflectionPerm_self_self (k : ι) :
    P.reflectionPerm (P.reflectionPerm k k) (P.reflectionPerm k k) = k := by
  apply P.root.injective
  rw [root_reflectionPerm_self, root_reflectionPerm_self, neg_neg]

theorem isPos_reflectionPerm_self_iff (b : P.Base) (k : ι) :
    b.IsPos (P.reflectionPerm k k) ↔ ¬ b.IsPos k :=
  RootPairing.Base.IsPos.neg_iff_not (b := b) k

theorem pairing_reflectionPerm_left (α j : ι) :
    P.pairing (P.reflectionPerm α j) α = - P.pairing j α := by
  rw [← P.pairing_reflectionPerm, P.pairing_reflectionPerm_self_right]

theorem even_pairing_of_root_reflectionPerm_eq_neg [P.IsReduced] {α j : ι}
    (h : P.root (P.reflectionPerm α j) = - P.root j) : Even (P.pairing j α) := by
  rw [root_reflectionPerm, reflection_apply, root_coroot'_eq_pairing] at h
  have h2 : (2 : ℤ) • P.root j + (- P.pairing j α) • P.root α = 0 := by
    calc (2 : ℤ) • P.root j + (- P.pairing j α) • P.root α
        = P.root j + (P.root j - P.pairing j α • P.root α) := by rw [neg_smul, two_smul]; abel
      _ = 0 := by rw [h]; abel
  have hdep : ¬ LinearIndependent ℤ ![P.root j, P.root α] := by
    rw [LinearIndependent.pair_iff]
    intro hli
    exact absurd (hli 2 (- P.pairing j α) h2).1 (by norm_num)
  rcases IsReduced.eq_or_eq_neg j α hdep with he | he
  · rw [← root_coroot'_eq_pairing, he, root_coroot'_eq_pairing, pairing_same]
    exact even_two
  · rw [← root_coroot'_eq_pairing, he, map_neg, root_coroot'_eq_pairing, pairing_same]
    exact even_neg.mpr even_two

open scoped Classical in
theorem even_sum_pairing_isPos [Fintype ι] [P.IsReduced] (b : P.Base) (α : ι) :
    Even (∑ j ∈ Finset.univ.filter b.IsPos, P.pairing j α) := by
  rw [even_iff_two_dvd, ← Nat.cast_two, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
  refine Finset.sum_involution
    (fun j _ => if b.IsPos (P.reflectionPerm α j) then P.reflectionPerm α j else
      P.reflectionPerm (P.reflectionPerm α j) (P.reflectionPerm α j)) ?_ ?_ ?_ ?_
  · intro j _
    split_ifs with hp
    · rw [pairing_reflectionPerm_left, Int.cast_neg, add_neg_cancel]
    · rw [pairing_reflectionPerm_self_left, pairing_reflectionPerm_left, neg_neg]
      exact CharTwo.add_self_eq_zero _
  · intro j _ hne hfix
    apply hne
    split_ifs at hfix with hp
    · have h0 : P.pairing j α = 0 := by
        have := pairing_reflectionPerm_left (P := P) α j
        rw [hfix] at this
        omega
      rw [h0, Int.cast_zero]
    · have hr : P.root (P.reflectionPerm α j) = - P.root j := by
        have := root_reflectionPerm_self (P := P) (P.reflectionPerm α j)
        rw [hfix] at this
        rw [this, neg_neg]
      obtain ⟨m, hm⟩ := even_pairing_of_root_reflectionPerm_eq_neg hr
      rw [hm, Int.cast_add, CharTwo.add_self_eq_zero]
  · intro j _
    split_ifs with hp
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isPos_reflectionPerm_self_iff b (P.reflectionPerm α j)).mpr hp⟩
  · intro j hj
    have hjpos : b.IsPos j := (Finset.mem_filter.mp hj).2
    by_cases hp : b.IsPos (P.reflectionPerm α j)
    · rw [if_pos hp, reflectionPerm_self, if_pos hjpos]
    · have hneg : ¬ b.IsPos (P.reflectionPerm j j) :=
        (isPos_reflectionPerm_self_iff b j).not.mpr (not_not.mpr hjpos)
      rw [if_neg hp, reflectionPerm_reflectionPerm_self, reflectionPerm_self, if_neg hneg,
        reflectionPerm_self_self]

open scoped Classical in
theorem two_mul_rhoPairing [Fintype ι] [P.IsReduced] (b : P.Base) (α : ι) :
    2 * b.rhoPairing α = ∑ j ∈ Finset.univ.filter b.IsPos, P.pairing j α := by
  rw [RootPairing.Base.rhoPairing]
  exact Int.mul_ediv_cancel' (even_iff_two_dvd.mp (even_sum_pairing_isPos b α))

open scoped Classical in
theorem shiftedPairing_eq_coroot'_add [Fintype ι] (b : P.Base) {ρ : M}
    (hρ : 2 • ρ = ∑ j ∈ Finset.univ.filter b.IsPos, P.root j) (μ : M) (α : ι) :
    b.shiftedPairing μ α = P.coroot' α (μ + ρ) := by
  have hsum : ∑ j ∈ Finset.univ.filter b.IsPos, P.pairing j α = 2 * P.coroot' α ρ := by
    simp_rw [← root_coroot'_eq_pairing]
    rw [← map_sum, ← hρ, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [RootPairing.Base.shiftedPairing, RootPairing.Base.rhoPairing, hsum, map_add,
    Int.mul_ediv_cancel_left _ two_ne_zero]

end AlcoveSignCheck
