import Canon.Skein.Cluster.FockGoncharov.FiniteType.Sanity


noncomputable section
open scoped Pointwise Classical
open CategoryTheory
namespace ClusterEnsemble.FiniteTypeSanity


section RankTwoRegime

open ClusterAlgebra Feed

theorem rankTwoOfNat_finiteType_iff (p q : ℕ) (h : p = 0 ↔ q = 0) :
    (∃ n, (rankTwoOfNat p q h).ε.map (Int.cast : ℤ → ℚ) ∈ rankTwoFiniteType n ∨
      ((rankTwoOfNat p q h).relabel (Equiv.swap 0 1)).ε.map (Int.cast : ℤ → ℚ) ∈
        rankTwoFiniteType n) ↔ p * q ≤ 3 := by
  constructor
  · rintro ⟨n, hn | hn⟩ <;>
    · unfold rankTwoFiniteType at hn
      split at hn <;>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false] at hn <;>
        (try rcases hn with hn | hn) <;>
        (have h01 := congrFun (congrFun hn 0) 1
         have h10 := congrFun (congrFun hn 1) 0
         simp [rankTwoOfNat, Feed.relabel] at h01 h10
         norm_cast at h01 h10 <;>
         first | omega | simp_all)
  · intro hpq
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · obtain rfl : q = 0 := h.1 rfl
      refine ⟨2, Or.inl ?_⟩
      show _ = _
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rankTwoOfNat]
    · have hq : 0 < q := Nat.pos_of_ne_zero fun h0 => hp.ne' (h.2 h0)
      have hp3 : p ≤ 3 := by nlinarith
      have hq3 : q ≤ 3 := by nlinarith
      interval_cases p <;> interval_cases q <;> (try omega)
      · refine ⟨3, Or.inl (Or.inl ?_)⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [rankTwoOfNat]
      · refine ⟨4, Or.inl (Or.inl ?_)⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [rankTwoOfNat]
      · refine ⟨6, Or.inl (Or.inl ?_)⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [rankTwoOfNat]
      · refine ⟨4, Or.inr (Or.inr ?_)⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [rankTwoOfNat, Feed.relabel]
      · refine ⟨6, Or.inr (Or.inr ?_)⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [rankTwoOfNat, Feed.relabel]

theorem rankTwoOfNatMutation_tropicalXPullback (R : Type*) [Ring R] [LinearOrder R]
    (p q : ℕ+) :
    ClusterTransformation.tropicalXPullback (R := R)
        (rankTwoOfNatMutation p q ⟨fun h => absurd h p.ne_zero, fun h => absurd h q.ne_zero⟩) =
      tropicalRankTwoMap R p q := by
  funext x
  exact (tropicalRankTwoOfNatMap_apply R p q _ x).trans (tropicalRankTwoMap_apply R p q x).symm

theorem tropicalRankTwoOfNatMap_printed (R : Type*) [Ring R] [LinearOrder R] (c : ℕ+) :
    tropicalRankTwoOfNatMap R 1 1 Iff.rfl = tropicalA2Map R ∧
      tropicalRankTwoOfNatMap R c 1
          ⟨fun h => absurd h c.ne_zero, fun h => absurd h one_ne_zero⟩ = tropicalMinusMap R c ∧
      tropicalRankTwoOfNatMap R 1 c
          ⟨fun h => absurd h one_ne_zero, fun h => absurd h c.ne_zero⟩ = tropicalPlusMap R c :=
  ⟨rankTwoOfNatMutation_tropicalXPullback R 1 1, rankTwoOfNatMutation_tropicalXPullback R c 1,
    rankTwoOfNatMutation_tropicalXPullback R 1 c⟩

theorem tropicalPlusMap_comp_minusMap_four_not_periodic (k : ℕ) (hk : 0 < k) :
    (tropicalPlusMap ℤ 4 ∘ tropicalMinusMap ℤ 4)^[k] ![1, 0] ≠ ![1, 0] := by
  have key : ∀ n : ℕ,
      (tropicalPlusMap ℤ 4 ∘ tropicalMinusMap ℤ 4)^[n] ![1, 0] = ![2 * (n : ℤ) + 1, -(n : ℤ)] := by
    intro n
    induction n with
    | zero => funext j; fin_cases j <;> simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.comp_apply, tropicalMinusMap_apply,
        tropicalPlusMap_apply]
      have h1 : max (0 : ℤ) (2 * n + 1) = 2 * n + 1 := max_eq_right (by omega)
      have h2 : max (0 : ℤ) (-n + (2 * n + 1)) = -n + (2 * n + 1) := max_eq_right (by omega)
      funext j
      fin_cases j <;> simp [h1, h2] <;> ring
  intro he
  have h0 := congrFun ((key k).symm.trans he) 0
  simp at h0
  omega

theorem b2Rays_forced (P Q : Fin 6 → Fin 2 → ℤ) (hP : P 0 = ![0, 1]) (hQ : Q 0 = ![0, 1])
    (hm : ∀ k, tropicalMinusMap ℤ 2 (P k) = Q (k + 1))
    (hp : ∀ k, tropicalPlusMap ℤ 2 (Q k) = P (k + 1)) : (P, Q) = b2Rays := by
  have p1 : P 1 = ![1, 0] := by
    rw [show P 1 = _ from (hp 0).symm, hQ, tropicalPlusMap_apply]; funext j; fin_cases j <;> simp
  have q1 : Q 1 = ![1, 0] := by
    rw [show Q 1 = _ from (hm 0).symm, hP, tropicalMinusMap_apply]; funext j; fin_cases j <;> simp
  have p2 : P 2 = ![2, -1] := by
    rw [show P 2 = _ from (hp 1).symm, q1, tropicalPlusMap_apply]; funext j; fin_cases j <;> simp
  have q2 : Q 2 = ![1, -1] := by
    rw [show Q 2 = _ from (hm 1).symm, p1, tropicalMinusMap_apply]; funext j; fin_cases j <;> simp
  have p3 : P 3 = ![1, -1] := by
    rw [show P 3 = _ from (hp 2).symm, q2, tropicalPlusMap_apply]; funext j; fin_cases j <;> simp
  have q3 : Q 3 = ![1, -2] := by
    rw [show Q 3 = _ from (hm 2).symm, p2, tropicalMinusMap_apply]; funext j; fin_cases j <;> simp
  have p4 : P 4 = ![0, -1] := by
    rw [show P 4 = _ from (hp 3).symm, q3, tropicalPlusMap_apply]; funext j; fin_cases j <;> simp
  have q4 : Q 4 = ![0, -1] := by
    rw [show Q 4 = _ from (hm 3).symm, p3, tropicalMinusMap_apply]; funext j; fin_cases j <;> simp
  have p5 : P 5 = ![-1, 0] := by
    rw [show P 5 = _ from (hp 4).symm, q4, tropicalPlusMap_apply]; funext j; fin_cases j <;> simp
  have q5 : Q 5 = ![-1, 0] := by
    rw [show Q 5 = _ from (hm 4).symm, p4, tropicalMinusMap_apply]; funext j; fin_cases j <;> simp
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> fin_cases k
  exacts [hP, p1, p2, p3, p4, p5, hQ, q1, q2, q3, q4, q5]

theorem g2Rays_forced (P Q : Fin 8 → Fin 2 → ℤ) (hP : P 0 = ![0, 1]) (hQ : Q 0 = ![0, 1])
    (hm : ∀ k, tropicalMinusMap ℤ 3 (P k) = Q (k + 1))
    (hp : ∀ k, tropicalPlusMap ℤ 3 (Q k) = P (k + 1)) : (P, Q) = g2Rays := by
  have p1 : P 1 = ![1, 0] := by
    rw [show P 1 = _ from (hp 0).symm, hQ, tropicalPlusMap_apply]; funext j; fin_cases j <;> simp
  have q1 : Q 1 = ![1, 0] := by
    rw [show Q 1 = _ from (hm 0).symm, hP, tropicalMinusMap_apply]; funext j; fin_cases j <;> simp
  have p2 : P 2 = ![3, -1] := by
    rw [show P 2 = _ from (hp 1).symm, q1, tropicalPlusMap_apply]; funext j; fin_cases j <;> simp
  have q2 : Q 2 = ![1, -1] := by
    rw [show Q 2 = _ from (hm 1).symm, p1, tropicalMinusMap_apply]; funext j; fin_cases j <;> simp
  have p3 : P 3 = ![2, -1] := by
    rw [show P 3 = _ from (hp 2).symm, q2, tropicalPlusMap_apply]; funext j; fin_cases j <;> simp
  have q3 : Q 3 = ![2, -3] := by
    rw [show Q 3 = _ from (hm 2).symm, p2, tropicalMinusMap_apply]; funext j; fin_cases j <;> simp
  have p4 : P 4 = ![3, -2] := by
    rw [show P 4 = _ from (hp 3).symm, q3, tropicalPlusMap_apply]; funext j; fin_cases j <;> simp
  have q4 : Q 4 = ![1, -2] := by
    rw [show Q 4 = _ from (hm 3).symm, p3, tropicalMinusMap_apply]; funext j; fin_cases j <;> simp
  have p5 : P 5 = ![1, -1] := by
    rw [show P 5 = _ from (hp 4).symm, q4, tropicalPlusMap_apply]; funext j; fin_cases j <;> simp
  have q5 : Q 5 = ![1, -3] := by
    rw [show Q 5 = _ from (hm 4).symm, p4, tropicalMinusMap_apply]; funext j; fin_cases j <;> simp
  have p6 : P 6 = ![0, -1] := by
    rw [show P 6 = _ from (hp 5).symm, q5, tropicalPlusMap_apply]; funext j; fin_cases j <;> simp
  have q6 : Q 6 = ![0, -1] := by
    rw [show Q 6 = _ from (hm 5).symm, p5, tropicalMinusMap_apply]; funext j; fin_cases j <;> simp
  have p7 : P 7 = ![-1, 0] := by
    rw [show P 7 = _ from (hp 6).symm, q6, tropicalPlusMap_apply]; funext j; fin_cases j <;> simp
  have q7 : Q 7 = ![-1, 0] := by
    rw [show Q 7 = _ from (hm 6).symm, p6, tropicalMinusMap_apply]; funext j; fin_cases j <;> simp
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> fin_cases k
  exacts [hP, p1, p2, p3, p4, p5, p6, p7, hQ, q1, q2, q3, q4, q5, q6, q7]

end RankTwoRegime

end ClusterEnsemble.FiniteTypeSanity
end
