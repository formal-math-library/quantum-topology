import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Spin
import Canon.RepresentationTheory.QuantumGroup.Unrolled.WeightModule.Sanity

noncomputable section

universe u

open Set QuantumSl2 Matrix

namespace QuantumSl2

/-- `α + k` is a typical colour when `α ∉ ℤ`. -/
theorem add_intCast_mem_typicalColours (r : ℕ) {α : ℂ} (hα : α ∉ range ((↑) : ℤ → ℂ))
    (k : ℤ) : α + k ∈ typicalColours r :=
  mem_union_left _ fun ⟨n, hn⟩ => hα ⟨n - k, by push_cast; linear_combination hn⟩

/-- At `r = 2`, `H₂⁺ = {1}`: `Ω⁺_α = d(α + 1) V_{α + 1}`, one term. -/
theorem halfKirbyColor_two (α : ℂ) (hα : α ∉ range ((↑) : ℤ → ℂ)) :
    halfKirbyColor 2 α hα = Finsupp.single
      (WeightModule.typical 2 (α + ((1 : ℤ) : ℂ)) (add_intCast_mem_typicalColours 2 hα 1))
      (normalization 2 (α + ((1 : ℤ) : ℂ))) := by
  have hH : (weightSetH 2).filter (0 ≤ ·) = {1} := by decide
  rw [halfKirbyColor, hH, Finset.sum_singleton]

/-- At `r = 4`, `H₄⁺ = {1, 3}`: `Ω⁺_α = d(α + 1) V_{α + 1} + d(α + 3) V_{α + 3}`. -/
theorem halfKirbyColor_four (α : ℂ) (hα : α ∉ range ((↑) : ℤ → ℂ)) :
    halfKirbyColor 4 α hα = Finsupp.single
      (WeightModule.typical 4 (α + ((1 : ℤ) : ℂ)) (add_intCast_mem_typicalColours 4 hα 1))
      (normalization 4 (α + ((1 : ℤ) : ℂ))) + Finsupp.single
      (WeightModule.typical 4 (α + ((3 : ℤ) : ℂ)) (add_intCast_mem_typicalColours 4 hα 3))
      (normalization 4 (α + ((3 : ℤ) : ℂ))) := by
  have hH : (weightSetH 4).filter (0 ≤ ·) = {1, 3} := by decide
  rw [halfKirbyColor, hH, Finset.sum_pair (by decide : (1 : ℤ) ≠ 3)]

end QuantumSl2

section Torsion

/-- The point `C₀ = ℚ` (`n 0 = 1`, `n j = 0` for `j > 0`) with `H₀` based by `2`:
`τ = (-1)^{1·1} [2]^{-1} = -1/2` (the exponent `(-1)^{i+1}` and the sign `(-1)^N` both enter). -/
theorem Matrix.chainTorsion_point :
    Matrix.chainTorsion (F := ℚ) 0 (fun i => if i = 0 then 1 else 0) (fun _ => 0)
      (fun i => if i = 0 then 1 else 0) (fun _ _ _ => 2) = -1 / 2 := by
  unfold Matrix.chainTorsion
  split_ifs with hS
  · obtain ⟨h0, -⟩ := hS.choose_spec
    generalize hS.choose = S at h0 ⊢
    have h1 : S (0 + 1) = ∅ := Finset.eq_empty_of_forall_notMem fun x _ => x.elim0
    rw [Finset.prod_range_one, Finset.sum_range_one, h0, h1]
    simp
    norm_num
  · refine absurd ⟨fun _ => ∅, rfl, fun i => ⟨linearIndependent_empty_type, ?_⟩⟩ hS
    rw [Matrix.mulVecLin_zero, LinearMap.range_zero, eq_bot_iff, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    exact Submodule.zero_mem _

/-- The point `C₀ = ℚ` (`n 0 = 1`, `n j = 0` for `j > 0`) with homology but no homology basis
(not acyclic) has torsion `0`, Turaev's convention for `τ^φ` when `C^φ` is not acyclic. -/
theorem Matrix.chainTorsion_not_acyclic :
    Matrix.chainTorsion (F := ℚ) 0 (fun i => if i = 0 then 1 else 0) (fun _ => 0) (fun _ => 0)
      (fun _ k => k.elim0) = 0 := by
  unfold Matrix.chainTorsion
  split_ifs with hS
  · obtain ⟨h0, -⟩ := hS.choose_spec
    generalize hS.choose = S at h0 ⊢
    have h1 : S (0 + 1) = ∅ := Finset.eq_empty_of_forall_notMem fun x _ => x.elim0
    rw [Finset.prod_range_one, Finset.sum_range_one, h0, h1]
    simp
  · rfl

/-- The acyclic complex `F --a--> F` (`C₁ → C₀`, `a ≠ 0`, `d = 1`) has torsion `a⁻¹`: the
boundary column `∂b₁ = a` enters at `i = 0` and the lifted cell `b̃₀` at `i = 1`. -/
theorem Matrix.chainTorsion_acyclic {F : Type*} [Field F] (a : F) (ha : a ≠ 0) :
    Matrix.chainTorsion 1 (fun i => if i ≤ 1 then 1 else 0)
      (fun i => Matrix.of fun _ _ => if i = 0 then a else 0) (fun _ => 0) (fun _ _ _ => 0)
      = a⁻¹ := by
  unfold Matrix.chainTorsion
  split_ifs with hS
  · obtain ⟨h0, hsp⟩ := hS.choose_spec
    generalize hS.choose = S at h0 hsp ⊢
    have h2 : S (1 + 1) = ∅ := Finset.eq_empty_of_forall_notMem fun x _ => x.elim0
    have h1 : S (0 + 1) = Finset.univ := by
      rcases (S (0 + 1)).eq_empty_or_nonempty with hE | ⟨y, hy⟩
      · have := (hsp 0).2
        rw [hE] at this
        rw [Submodule.span_eq_bot.2
            (by rintro _ ⟨s, rfl⟩; exact absurd s.2 (Finset.notMem_empty _)),
          eq_comm, LinearMap.range_eq_bot] at this
        have h' := congrFun (LinearMap.congr_fun this fun _ => 1) ⟨0, Nat.one_pos⟩
        simp [Matrix.mulVec, dotProduct] at h'
        exact absurd h' ha
      · refine Finset.eq_univ_of_forall fun x => ?_
        have hx : x.val < 1 := x.2
        have hy' : y.val < 1 := y.2
        obtain rfl : x = y := Fin.ext (by omega)
        exact hy
    rw [Finset.prod_range_succ, Finset.prod_range_one, h0, h1, h2]
    simp
  · refine absurd ⟨fun i => if i = 1 then Finset.univ else ∅, rfl, fun i => ?_⟩ hS
    rcases i with _ | _ | i
    · have : Subsingleton (Fin ((fun i => if i ≤ 1 then 1 else 0) (0 + 1))) :=
        ⟨fun x y => Fin.ext (by have hx : x.val < 1 := x.2; have hy : y.val < 1 := y.2; omega)⟩
      simp only [linearIndependent_subsingleton_index_iff]
      simp
      refine ⟨fun h => ha (congrFun h ⟨0, Nat.one_pos⟩), ?_⟩
      rw [Matrix.range_mulVecLin]
      congr 1
      ext v
      constructor
      · intro hv
        rw [Set.mem_singleton_iff] at hv
        subst hv
        exact ⟨⟨0, Nat.one_pos⟩, rfl⟩
      · rintro ⟨j, rfl⟩
        rfl
    · simp
      rw [Submodule.span_eq_bot.2 (by rintro _ ⟨s, rfl⟩; rfl), eq_comm, LinearMap.range_eq_bot]
      ext v i
      simp [Matrix.mulVec, dotProduct]
    · have hE : IsEmpty (Fin ((fun i => if i ≤ 1 then 1 else 0) (i + 1 + 1))) :=
        ⟨fun x => by have := x.2; simp at this⟩
      refine ⟨?_, Subsingleton.elim _ _⟩
      rw [linearIndependent_subsingleton_iff]
      refine ⟨fun ⟨x, hx⟩ => ?_⟩
      simp only [show i + 1 + 1 + 1 ≠ 1 by omega, if_false] at hx
      exact Finset.notMem_empty _ hx

/-- `C₁ = F² → C₀ = F` with `∂ = [a b]` (`a, b ≠ 0`, `d = 1`), `H₀ = 0` and `H₁ = ker ∂` based
by `c • (b, -a)`: `τ = -c`, whichever cell of `C₁` is chosen to lift the basis of `im ∂` (both
are admissible, so the choice of `S` is not forced), with `N = (1 + 2) · 1`. -/
theorem Matrix.chainTorsion_rowMatrix {F : Type*} [Field F] (a b c : F) (ha : a ≠ 0)
    (hb : b ≠ 0) :
    Matrix.chainTorsion 1 (fun i => if i = 0 then 1 else if i = 1 then 2 else 0)
      (fun i => Matrix.of fun _ s => if i = 0 then (if s.val = 0 then a else b) else 0)
      (fun i => if i = 1 then 1 else 0)
      (fun i _ r => if i = 1 then (if r.val = 0 then c * b else -(c * a)) else 0) = -c := by
  unfold Matrix.chainTorsion
  split_ifs with hS
  · obtain ⟨h0, hsp⟩ := hS.choose_spec
    generalize hS.choose = S at h0 hsp ⊢
    have h2 : S (1 + 1) = ∅ := Finset.eq_empty_of_forall_notMem fun x _ => x.elim0
    have hsp1 := hsp 0
    generalize hT : S (0 + 1) = T at hsp1
    change Finset (Fin 2) at T
    rw [Finset.prod_range_succ, Finset.prod_range_one, Finset.sum_range_succ,
      Finset.sum_range_one, h0, h2, hT]
    fin_cases T
    · refine absurd hsp1.2 fun h => ha ?_
      rw [Submodule.span_eq_bot.2 (by rintro _ ⟨s, rfl⟩; exact absurd s.2 (by simp)), eq_comm,
        LinearMap.range_eq_bot] at h
      have h' := congrFun (LinearMap.congr_fun h fun s => if s.val = 0 then 1 else 0)
        ⟨0, by simp⟩
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h'
    · simp [Finset.sum_range_succ, Matrix.det_fin_two]
      rw [mul_comm c a, inv_mul_cancel_left₀ ha]
      ring
    · simp [Finset.sum_range_succ, Matrix.det_fin_two]
      rw [mul_comm c b, inv_mul_cancel_left₀ hb]
      ring
    · have := hsp1.1.fintype_card_le_finrank
      rw [Fintype.card_coe, Module.finrank_fin_fun] at this
      exact absurd this (by decide)
  · refine absurd ⟨fun i => Finset.univ.filter fun x => i = 1 ∧ x.val = 0, by simp,
      fun i => ?_⟩ hS
    rcases i with _ | i
    · dsimp
      refine ⟨?_, ?_⟩
      · have key : ∀ {ι : Type} (f : ι → Fin 1 → F), (∀ x y : ι, x = y) →
            (∀ i, f i ≠ 0) → LinearIndependent F f := fun f h h' => by
          have := Subsingleton.intro h
          exact (linearIndependent_subsingleton_index_iff f).2 h'
        refine key _ (fun x y => Subtype.ext (Fin.ext ((Finset.mem_filter.1 x.2).2.2.trans
          (Finset.mem_filter.1 y.2).2.2.symm))) fun s h => ha ?_
        have := congrFun h ⟨0, Nat.one_pos⟩
        simpa [(Finset.mem_filter.1 s.2).2.2] using this
      · rw [Matrix.range_mulVecLin]
        refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
        · rintro _ ⟨s, rfl⟩
          exact ⟨s.1, rfl⟩
        · rintro _ ⟨s, rfl⟩
          have key : ∀ (p : Submodule F (Fin 1 → F)) (v w : Fin 1 → F) (k : F), v ∈ p →
              w = k • v → w ∈ p := fun p v w k hv h => h ▸ p.smul_mem k hv
          refine key _ _ _ ((if s.val = 0 then a else b) / a)
            (Submodule.subset_span ⟨⟨⟨0, by decide⟩, by simp⟩, rfl⟩) ?_
          funext r
          simp [ha]
    · refine ⟨?_, ?_⟩
      · have key : ∀ {ι : Type}
            (f : ι → Fin (if i + 1 = 0 then 1 else if i + 1 = 1 then 2 else 0) → F), (ι → False) →
            LinearIndependent F f := fun f h => by
          have := IsEmpty.mk h
          exact linearIndependent_empty_type
        apply key
        intro x
        simpa using (Finset.mem_filter.1 x.2).2.1
      · refine (Submodule.span_eq_bot.2 ?_).trans (LinearMap.range_eq_bot.2 ?_).symm
        · rintro _ ⟨s, rfl⟩
          rfl
        · refine LinearMap.ext fun v => funext fun r => ?_
          change (0 : Matrix _ _ F).mulVec v r = 0
          rw [Matrix.zero_mulVec]
          rfl

end Torsion


namespace QuantumSl2.HalfKirbyColorSanity

/-- At `r = 6`, the next level after `2` with `r / 2` odd, `H₆⁺ = {1, 3, 5}`:
`Ω⁺_α = d(α + 1) V_{α + 1} + d(α + 3) V_{α + 3} + d(α + 5) V_{α + 5}`, three terms, none of them
with a negative index. -/
theorem halfKirbyColor_six (α : ℂ) (hα : α ∉ range ((↑) : ℤ → ℂ)) :
    halfKirbyColor 6 α hα =
      Finsupp.single
        (WeightModule.typical 6 (α + ((1 : ℤ) : ℂ)) (add_intCast_mem_typicalColours 6 hα 1))
        (normalization 6 (α + ((1 : ℤ) : ℂ))) +
      (Finsupp.single
        (WeightModule.typical 6 (α + ((3 : ℤ) : ℂ)) (add_intCast_mem_typicalColours 6 hα 3))
        (normalization 6 (α + ((3 : ℤ) : ℂ))) +
      Finsupp.single
        (WeightModule.typical 6 (α + ((5 : ℤ) : ℂ)) (add_intCast_mem_typicalColours 6 hα 5))
        (normalization 6 (α + ((5 : ℤ) : ℂ)))) := by
  have hH : (weightSetH 6).filter (0 ≤ ·) = {1, 3, 5} := by decide
  rw [halfKirbyColor, hH, Finset.sum_insert (by decide), Finset.sum_pair (by decide : (3 : ℤ) ≠ 5)]

/-- The modified dimension `d(β)` is not zero when `β` is not an integer: no factor `{j}`,
`1 ≤ j ≤ r - 1`, and no denominator `{β + r - j}` vanishes. -/
theorem normalization_ne_zero (r : ℕ) [r.AtLeastTwo] {β : ℂ} (hβ : β ∉ range ((↑) : ℤ → ℂ)) :
    normalization r β ≠ 0 := by
  have hr : r ≠ 0 := NeZero.ne r
  rw [normalization]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
  refine div_ne_zero ?_ ?_
  · rw [Ne, qBracket_eq_zero_iff hr]
    rintro ⟨n, hn⟩
    have hdvd : (r : ℤ) ∣ (j : ℤ) := ⟨n, by exact_mod_cast (by rw [hn]; ring : (j : ℂ) = r * n)⟩
    have := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp hdvd)
    omega
  · rw [Ne, qBracket_eq_zero_iff hr]
    rintro ⟨n, hn⟩
    exact hβ ⟨n * r - r + j, by push_cast; linear_combination -hn⟩

/-- The typical module `V_β` determines `β`: its highest weight is `β + r - 1`. -/
theorem typical_injective (r : ℕ) [r.AtLeastTwo] {β β' : ℂ} (hβ : β ∈ typicalColours r)
    (hβ' : β' ∈ typicalColours r)
    (h : WeightModule.typical r β hβ = WeightModule.typical r β' hβ') : β = β' := by
  have h1 := highestWeight_typical r β hβ
  rw [h, highestWeight_typical] at h1
  linear_combination -h1

/-- In `Ω⁺_α` the module `V_{α + k}`, `k ∈ H_r` with `k ≥ 0`, has coefficient `d(α + k)`: the
modules `V_{α + k}` are pairwise distinct, so no two summands merge. -/
theorem halfKirbyColor_apply_typical (r : ℕ) [r.AtLeastTwo] (α : ℂ)
    (hα : α ∉ range ((↑) : ℤ → ℂ)) (k : ℤ) (hk : k ∈ weightSetH r) (hk0 : 0 ≤ k) :
    halfKirbyColor r α hα (WeightModule.typical r (α + k)
      (add_intCast_mem_typicalColours r hα k)) = normalization r (α + k) := by
  rw [halfKirbyColor, Finsupp.finsetSum_apply, Finset.sum_eq_single k]
  · rw [Finsupp.single_eq_same]
  · intro j _ hjk
    refine Finsupp.single_eq_of_ne' fun h => hjk ?_
    exact_mod_cast add_left_cancel (typical_injective r _ _ h)
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨hk, hk0⟩) h

/-- In `Ω⁺_α` the module `V_{α + k}` has coefficient `0` for every integer `k` outside
`H_r⁺ = H_r ∩ ℕ`. -/
theorem halfKirbyColor_apply_typical_of_notMem (r : ℕ) [r.AtLeastTwo] (α : ℂ)
    (hα : α ∉ range ((↑) : ℤ → ℂ)) (k : ℤ) (hk : k ∉ (weightSetH r).filter (0 ≤ ·)) :
    halfKirbyColor r α hα (WeightModule.typical r (α + k)
      (add_intCast_mem_typicalColours r hα k)) = 0 := by
  rw [halfKirbyColor, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  refine Finsupp.single_eq_of_ne' fun h => hk ?_
  have hjk : j = k := by exact_mod_cast add_left_cancel (typical_injective r _ _ h)
  exact hjk ▸ hj

/-- `Ω⁺_α` uses only the positive half of `H_r`: the module `V_{α + k}` with `k < 0` does not
occur, although `d(α + k) ≠ 0`. -/
theorem halfKirbyColor_apply_typical_of_neg (r : ℕ) [r.AtLeastTwo] (α : ℂ)
    (hα : α ∉ range ((↑) : ℤ → ℂ)) (k : ℤ) (hk : k < 0) :
    halfKirbyColor r α hα (WeightModule.typical r (α + k)
      (add_intCast_mem_typicalColours r hα k)) = 0 ∧ normalization r (α + k) ≠ 0 :=
  ⟨halfKirbyColor_apply_typical_of_notMem r α hα k fun h =>
      absurd (Finset.mem_filter.mp h).2 (not_le.mpr hk),
    normalization_ne_zero r fun ⟨n, hn⟩ => hα ⟨n - k, by push_cast; linear_combination hn⟩⟩

/-- For even `r` the set `H_r⁺ = {1, 3, …, r - 1}` has `r / 2` elements. -/
theorem card_filter_weightSetH (r : ℕ) (hr : Even r) :
    ((weightSetH r).filter (0 ≤ ·)).card = r / 2 := by
  obtain ⟨m, rfl⟩ := hr
  have h : (weightSetH (m + m)).filter (0 ≤ ·) =
      (Finset.Ico m (m + m)).image fun j : ℕ => 2 * (j : ℤ) - (((m + m : ℕ) : ℤ) - 1) := by
    ext k
    simp only [weightSetH, Finset.mem_filter, Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, h0⟩
      exact ⟨j, ⟨by push_cast at h0; omega, hj⟩, rfl⟩
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨j, h2, rfl⟩, by push_cast; omega⟩
  rw [h, Finset.card_image_of_injective _ fun a b hab => by simpa using hab, Nat.card_Ico]
  omega

/-- For even `r` the half Kirby colour `Ω⁺_α` has exactly `r / 2` modules in its support: the
`V_{α + k}`, `k ∈ H_r⁺`, are pairwise distinct and all coefficients `d(α + k)` are non-zero. -/
theorem card_support_halfKirbyColor (r : ℕ) [r.AtLeastTwo] (hr : Even r) (α : ℂ)
    (hα : α ∉ range ((↑) : ℤ → ℂ)) : (halfKirbyColor r α hα).support.card = r / 2 := by
  classical
  have hne : ∀ k : ℤ, normalization r (α + k) ≠ 0 := fun k =>
    normalization_ne_zero r fun ⟨n, hn⟩ => hα ⟨n - k, by push_cast; linear_combination hn⟩
  have hdisj : ∀ i j : ℤ, i ≠ j → Disjoint
      (Finsupp.single (WeightModule.typical r (α + i) (add_intCast_mem_typicalColours r hα i))
        (normalization r (α + i))).support
      (Finsupp.single (WeightModule.typical r (α + j) (add_intCast_mem_typicalColours r hα j))
        (normalization r (α + j))).support := by
    intro i j hij
    rw [Finsupp.support_single _ (hne i), Finsupp.support_single _ (hne j),
      Finset.disjoint_singleton]
    intro h
    exact hij (by exact_mod_cast add_left_cancel (typical_injective r _ _ h))
  rw [halfKirbyColor, Finsupp.support_sum_eq_biUnion _ fun i j hij => hdisj i j hij,
    Finset.card_biUnion fun i _ j _ hij => hdisj i j hij]
  simp_rw [Finsupp.support_single _ (hne _), Finset.card_singleton]
  rw [Finset.sum_const, smul_eq_mul, mul_one, card_filter_weightSetH r hr]

/-- For even `r` the negative half of `H_r` is `H_r⁺ - r`, so the two half Kirby colours `Ω⁺_α`
and `Ω⁺_{α - r}` add up to the full sum `∑_{k ∈ H_r} d(α + k) V_{α + k}` over `H_r`. -/
theorem halfKirbyColor_add_halfKirbyColor_sub (r : ℕ) [r.AtLeastTwo] (hr : Even r) (α : ℂ)
    (hα : α ∉ range ((↑) : ℤ → ℂ)) :
    halfKirbyColor r α hα + halfKirbyColor r (α - r)
        (fun ⟨n, hn⟩ => hα ⟨n + r, by push_cast; linear_combination hn⟩) =
      ∑ k ∈ weightSetH r, Finsupp.single (WeightModule.typical r (α + k)
        (add_intCast_mem_typicalColours r hα k)) (normalization r (α + k)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (weightSetH r) (0 ≤ ·)]
  congr 1
  rw [halfKirbyColor]
  obtain ⟨m, hm⟩ := hr
  refine Finset.sum_bij (fun k _ => k - (r : ℤ)) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [weightSetH, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hk ⊢
    obtain ⟨⟨j, hj, rfl⟩, h0⟩ := hk
    exact ⟨⟨j - m, by omega, by omega⟩, by omega⟩
  · intro a _ b _ hab
    exact sub_left_injective hab
  · intro b hb
    simp only [weightSetH, Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hb ⊢
    obtain ⟨⟨j, hj, rfl⟩, h0⟩ := hb
    exact ⟨2 * ((j + m : ℕ) : ℤ) - ((r : ℤ) - 1), ⟨⟨j + m, by omega, rfl⟩, by omega⟩, by omega⟩
  · intro k _
    have e : α - (r : ℂ) + (k : ℂ) = α + ((k - (r : ℤ) : ℤ) : ℂ) := by
      push_cast
      ring
    have key : ∀ (β β' : ℂ) (hβ : β ∈ typicalColours r) (hβ' : β' ∈ typicalColours r), β = β' →
        Finsupp.single (WeightModule.typical r β hβ) (normalization r β) =
          Finsupp.single (WeightModule.typical r β' hβ') (normalization r β') := by
      intro β β' hβ hβ' h
      subst h
      rfl
    exact key _ _ _ _ e

/-- The half Kirby colour is not the full sum over `H_r`: the module `V_{α + 1 - r}` of the
negative half has coefficient `d(α + 1 - r) ≠ 0` in the full sum and `0` in `Ω⁺_α`. -/
theorem halfKirbyColor_ne_sum_weightSetH (r : ℕ) [r.AtLeastTwo] (α : ℂ)
    (hα : α ∉ range ((↑) : ℤ → ℂ)) :
    halfKirbyColor r α hα ≠ ∑ k ∈ weightSetH r, Finsupp.single (WeightModule.typical r (α + k)
      (add_intCast_mem_typicalColours r hα k)) (normalization r (α + k)) := by
  intro h
  have hr2 : 2 ≤ r := Nat.AtLeastTwo.prop
  have hmem : (1 - (r : ℤ)) ∈ weightSetH r := by
    simp only [weightSetH, Finset.mem_image, Finset.mem_range]
    exact ⟨0, by omega, by push_cast; ring⟩
  have h0 := halfKirbyColor_apply_typical_of_neg r α hα (1 - (r : ℤ)) (by omega)
  refine h0.2 ?_
  rw [← h0.1, h, Finsupp.finsetSum_apply, Finset.sum_eq_single (1 - (r : ℤ))]
  · rw [Finsupp.single_eq_same]
  · intro j _ hj
    refine Finsupp.single_eq_of_ne' fun hj' => hj ?_
    exact_mod_cast add_left_cancel (typical_injective r _ _ hj')
  · intro hn
    exact absurd hmem hn

/-- The support of `Ω⁺_α` consists exactly of the modules `V_{α + k}`, `k ∈ H_r⁺ = H_r ∩ ℕ`. -/
theorem mem_support_halfKirbyColor_iff (r : ℕ) [r.AtLeastTwo] (α : ℂ)
    (hα : α ∉ range ((↑) : ℤ → ℂ)) (V : WeightModule.{0} r) :
    V ∈ (halfKirbyColor r α hα).support ↔ ∃ k ∈ (weightSetH r).filter (0 ≤ ·),
      V = WeightModule.typical r (α + k) (add_intCast_mem_typicalColours r hα k) := by
  constructor
  · intro hV
    by_contra hne
    refine Finsupp.mem_support_iff.mp hV ?_
    rw [halfKirbyColor, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun j hj =>
      Finsupp.single_eq_of_ne' fun h => hne ⟨j, hj, h.symm⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨hk1, hk0⟩ := Finset.mem_filter.mp hk
    rw [Finsupp.mem_support_iff, halfKirbyColor_apply_typical r α hα k hk1 hk0]
    exact normalization_ne_zero r fun ⟨n, hn⟩ => hα ⟨n - k, by push_cast; linear_combination hn⟩

end QuantumSl2.HalfKirbyColorSanity
