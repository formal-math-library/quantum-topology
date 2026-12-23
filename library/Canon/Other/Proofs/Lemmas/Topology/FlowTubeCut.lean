import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion

/-!
# Cutting along the middle level of a tube

A tube is a set swept at unit speed by a flow between two values of a function, around its middle
level. A space without essential loops cut along such a level without essential loops has no
essential loops. A middle level cut along a level of its own without essential loops is injective
on fundamental groups in it.

## Main definitions

* `Canon.IsFlowTube`

## Main results

* `Canon.subsingleton_fundamentalGroup_of_homotopic_id`
* `Canon.IsFlowTube.subsingleton_fundamentalGroup_punctured`
* `Canon.IsFlowTube.subsingleton_fundamentalGroup_diff`
* `Canon.IsFlowTube.fundamentalGroup_map_injective_diff`
-/

open Set Filter Topology Function
open scoped unitInterval

noncomputable section

namespace Canon

universe u

variable {N : Type u} [TopologicalSpace N]

/-- The set `T` is swept at unit speed by the flow `Φ` between the values `-s` and `s` of `v`, and
`L` is its middle level. -/
structure IsFlowTube (Φ : ℝ → N → N) (v : N → ℝ) (s : ℝ) (L T : Set N) : Prop where
  continuous : Continuous fun p : ℝ × N => Φ p.1 p.2
  zero : ∀ x, Φ 0 x = x
  add : ∀ r t x, Φ (r + t) x = Φ r (Φ t x)
  continuousOn : ContinuousOn v T
  level : L = {x ∈ T | v x = 0}
  abs_lt : ∀ x ∈ T, |v x| < s
  move : ∀ x ∈ T, ∀ t, |v x + t| < s → Φ t x ∈ T ∧ v (Φ t x) = v x + t

/-- A space has no essential loops when it maps to one without, and some map back composes with
that one to a map homotopic to the identity. -/
theorem subsingleton_fundamentalGroup_of_homotopic_id {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (g : C(Y, X))
    (h : (ContinuousMap.id X).Homotopic (g.comp f)) (hY : ∀ y, Subsingleton (FundamentalGroup Y y))
    (x : X) : Subsingleton (FundamentalGroup X x) :=
  have := hY (f x)
  (fundamentalGroup_map_injective_of_comp (fundamentalGroup_map_injective_of_homotopic h
    (fundamentalGroup_map_id_injective x))).subsingleton

/-- A map of a space without essential loops is injective on fundamental groups. -/
private theorem injective_of_subsingleton {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} (h : Subsingleton (FundamentalGroup X x)) :
    Injective (FundamentalGroup.map f x) := fun _ _ _ => Subsingleton.elim _ _

namespace IsFlowTube

variable {Φ Ψ : ℝ → N → N} {v w : N → ℝ} {s s' : ℝ} {L T Γ C : Set N}
  (h : IsFlowTube Φ v s L T)
include h

/-- The tube moved along its flow. -/
private theorem continuousOn_flow {f : N → ℝ} (hf : ContinuousOn f T) :
    ContinuousOn (fun x => Φ (f x) x) T :=
  h.continuous.comp_continuousOn (hf.prodMk continuousOn_id)

/-- Following the flow back to the middle level. -/
private theorem mem_level {x : N} (hx : x ∈ T) : Φ (-v x) x ∈ L := by
  obtain ⟨h1, h2⟩ := h.move x hx (-v x)
    (by simpa using (abs_nonneg _).trans_lt (h.abs_lt x hx))
  rw [h.level]
  exact ⟨h1, by rw [h2, add_neg_cancel]⟩

/-- The middle level lies in the tube. -/
private theorem level_subset : L ⊆ T := h.level ▸ fun _ hx => hx.1

/-- The middle level is the level zero. -/
private theorem eq_zero {x : N} (hx : x ∈ L) : v x = 0 := by
  rw [h.level] at hx
  exact hx.2

/-- A half of a tube has no essential loops when the middle level has none. -/
private theorem subsingleton_half (hL : ∀ l : L, Subsingleton (FundamentalGroup L l)) {ε : ℝ}
    (hε : |ε| = 1) (x : {y | y ∈ T ∧ 0 < ε * v y}) :
    Subsingleton (FundamentalGroup {y | y ∈ T ∧ 0 < ε * v y} x) := by
  have hs : 0 < s := (abs_nonneg _).trans_lt (h.abs_lt x x.2.1)
  have hvc : ContinuousOn v T := h.continuousOn
  have hεsq : ε * ε = 1 := by rw [← sq, ← sq_abs, hε, one_pow]
  have hmid : ∀ l : L, |v l + ε * (s / 2)| < s := fun l => by
    rw [h.eq_zero l.2, zero_add, abs_mul, hε, one_mul, abs_of_pos (half_pos hs)]
    linarith
  let f : C({y | y ∈ T ∧ 0 < ε * v y}, L) := ⟨fun y => ⟨Φ (-v y) y, h.mem_level y.2.1⟩,
    continuous_induced_rng.2 ((h.continuousOn_flow hvc.neg).comp_continuous
      continuous_subtype_val fun y => y.2.1)⟩
  let g : C(L, {y | y ∈ T ∧ 0 < ε * v y}) := ⟨fun l => ⟨Φ (ε * (s / 2)) l,
    (h.move l (h.level_subset l.2) _ (hmid l)).1, by
      rw [(h.move l (h.level_subset l.2) _ (hmid l)).2, h.eq_zero l.2, zero_add, ← mul_assoc, hεsq,
        one_mul]
      exact half_pos hs⟩,
    continuous_induced_rng.2 (h.continuous.comp (continuous_const.prodMk continuous_subtype_val))⟩
  refine subsingleton_fundamentalGroup_of_homotopic_id f g ⟨?_⟩ hL x
  let τ : I × {y | y ∈ T ∧ 0 < ε * v y} → ℝ := fun p => (p.1 : ℝ) * (ε * (s / 2) - v p.2)
  have hτ : ∀ p, 0 < ε * (v p.2 + τ p) ∧ |v p.2 + τ p| < s := by
    rintro ⟨⟨t, ht0, ht1⟩, ⟨y, hy, hpos⟩⟩
    have hlt : ε * v y < s := by
      have : |ε * v y| < s := by rw [abs_mul, hε, one_mul]; exact h.abs_lt y hy
      exact (le_abs_self _).trans_lt this
    have e : ε * (v y + t * (ε * (s / 2) - v y)) = (1 - t) * (ε * v y) + t * (s / 2) := by
      linear_combination (t * (s / 2)) * hεsq
    have hpos' : 0 < ε * (v y + t * (ε * (s / 2) - v y)) := by
      rw [e]
      rcases eq_or_lt_of_le ht0 with rfl | ht
      · simpa using hpos
      · have := mul_nonneg (sub_nonneg.2 ht1) hpos.le
        nlinarith
    refine ⟨hpos', ?_⟩
    rw [← one_mul |v y + t * (ε * (s / 2) - v y)|, ← hε, ← abs_mul, abs_of_pos hpos', e]
    nlinarith [mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.2 ht1)]
  have hτc : Continuous τ := (continuous_subtype_val.comp continuous_fst).mul
    (continuous_const.sub (hvc.comp_continuous (continuous_subtype_val.comp continuous_snd)
      fun p => p.2.2.1))
  exact
    { toFun := fun p => ⟨Φ (τ p) p.2, (h.move _ p.2.2.1 _ (hτ p).2).1, by
        rw [(h.move _ p.2.2.1 _ (hτ p).2).2]; exact (hτ p).1⟩
      continuous_toFun := continuous_induced_rng.2
        (h.continuous.comp (hτc.prodMk (continuous_subtype_val.comp continuous_snd)))
      map_zero_left := fun y => Subtype.ext (by simp [τ, h.zero])
      map_one_left := fun y => Subtype.ext (by
        simp only [τ, Set.Icc.coe_one, one_mul]
        show Φ _ (y : N) = Φ _ (Φ _ (y : N))
        rw [← h.add, sub_eq_add_neg]) }

/-- A tube without its middle level has no essential loops when the middle level has none. -/
theorem subsingleton_fundamentalGroup_punctured
    (hL : ∀ l : L, Subsingleton (FundamentalGroup L l)) (x : {y | y ∈ T ∧ v y ≠ 0}) :
    Subsingleton (FundamentalGroup {y | y ∈ T ∧ v y ≠ 0} x) := by
  obtain ⟨ε, hε, hxε⟩ : ∃ ε : ℝ, |ε| = 1 ∧ 0 < ε * v x := by
    rcases x.2.2.lt_or_gt with hlt | hlt
    exacts [⟨-1, by norm_num, by linarith⟩, ⟨1, abs_one, by linarith⟩]
  let H : Set N := {y | y ∈ T ∧ 0 < ε * v y}
  have hHP : H ⊆ {y | y ∈ T ∧ v y ≠ 0} := fun y hy => ⟨hy.1, fun h0 => by simpa [h0] using hy.2⟩
  refine ⟨fun p q => ?_⟩
  suffices key : ∀ γ : Path x x, γ.Homotopic (Path.refl x) by
    induction p using Path.Homotopic.Quotient.ind with | mk γ =>
    induction q using Path.Homotopic.Quotient.ind with | mk δ =>
    exact Path.Homotopic.Quotient.eq.2 ((key γ).trans (key δ).symm)
  intro γ
  -- the sign is constant along the loop
  have hc : Continuous fun t => ε * v (γ t : N) :=
    continuous_const.mul (h.continuousOn.comp_continuous (continuous_subtype_val.comp γ.continuous)
      fun t => (γ t).2.1)
  have hne : ∀ t, ε * v (γ t : N) ≠ 0 := fun t => mul_ne_zero
    (fun h0 => by simp [h0] at hε) (γ t).2.2
  have hγ : ∀ t, (γ t : N) ∈ H := fun t => by
    refine ⟨(γ t).2.1, (hne t).lt_or_gt.resolve_left fun hlt => ?_⟩
    have h0 : 0 < ε * v (γ 0 : N) := by simpa using hxε
    obtain ⟨t', ht'⟩ := intermediate_value_univ t 0 hc ⟨hlt.le, h0.le⟩
    exact hne t' ht'
  have hsub := h.subsingleton_half hL hε ⟨x, ⟨x.2.1, hxε⟩⟩
  let γ' : Path (⟨x, ⟨x.2.1, hxε⟩⟩ : H) ⟨x, ⟨x.2.1, hxε⟩⟩ :=
    { toFun := fun t => ⟨γ t, hγ t⟩
      continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk hγ
      source' := Subtype.ext (show (γ 0 : N) = x by rw [γ.source])
      target' := Subtype.ext (show (γ 1 : N) = x by rw [γ.target]) }
  have hnull : γ'.Homotopic (Path.refl _) :=
    Path.Homotopic.Quotient.eq.1 (hsub.elim (Path.Homotopic.Quotient.mk γ') _)
  exact hnull.map ⟨Set.inclusion hHP, continuous_inclusion hHP⟩

/-- A space without essential loops cut along the middle level of a tube in it without essential
loops has no essential loops. -/
theorem subsingleton_fundamentalGroup_diff {V : Set N} (hT : IsOpen T) (hTV : T ⊆ V)
    (hVL : IsOpen (V \ L))
    (hnice : ∀ x ∈ V, ∀ O ∈ 𝓝 x,
      ∃ W : Set N, IsOpen W ∧ x ∈ W ∧ W ⊆ O ∧ SimplyConnectedSpace W)
    (hV : ∀ x : V, Subsingleton (FundamentalGroup V x))
    (hL : ∀ l : L, Subsingleton (FundamentalGroup L l)) (x : (V \ L : Set N)) :
    Subsingleton (FundamentalGroup (V \ L : Set N) x) := by
  have he : V \ L ∩ T = {y | y ∈ T ∧ v y ≠ 0} := by
    ext y
    rw [h.level]
    exact ⟨fun hy => ⟨hy.2, fun h0 => hy.1.2 ⟨hy.2, h0⟩⟩,
      fun hy => ⟨⟨hTV hy.1, fun hl => hy.2 hl.2⟩, hy.1⟩⟩
  have hI : ∀ e : (V \ L ∩ T : Set N), Subsingleton (FundamentalGroup (V \ L ∩ T : Set N) e) := by
    rw [he]
    exact h.subsingleton_fundamentalGroup_punctured hL
  have := hV (Set.inclusion sdiff_subset x)
  exact (fundamentalGroup_map_injective_of_union_subset hVL hT sdiff_subset hTV
    (fun y hy => (em (y ∈ L)).elim (fun hy' => .inr (h.level_subset hy')) fun hy' => .inl ⟨hy, hy'⟩)
    hnice
    (fun e => injective_of_subsingleton _ (hI e)) (fun e => injective_of_subsingleton _ (hI e))
    x).subsingleton

/-- The middle level of a tube less the middle level of a tube of its own without essential loops
is injective on fundamental groups in it. -/
theorem fundamentalGroup_map_injective_diff (hT : IsOpen T) {U W : Set N} (hU : IsOpen U)
    (hW : IsOpen W) (hLU : L ∩ U = L \ Γ) (hLW : L ∩ W = C) (h' : IsFlowTube Ψ w s' Γ C)
    (hnice : ∀ x ∈ T, ∀ O ∈ 𝓝 x,
      ∃ W : Set N, IsOpen W ∧ x ∈ W ∧ W ⊆ O ∧ SimplyConnectedSpace W)
    (hΓ : ∀ l : Γ, Subsingleton (FundamentalGroup Γ l)) (a : (L \ Γ : Set N)) :
    Injective (FundamentalGroup.map
      (⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩ : C((L \ Γ : Set N), L)) a) := by
  let r : N → N := fun x => Φ (-v x) x
  have hr : ContinuousOn r T := h.continuousOn_flow h.continuousOn.neg
  have hrfix : ∀ x ∈ L, r x = x := fun x hx => by simp [r, h.eq_zero hx, h.zero]
  set A := T ∩ r ⁻¹' U
  set B := T ∩ r ⁻¹' W
  have hAB : T ⊆ A ∪ B := fun x hx => by
    by_cases hΓx : r x ∈ Γ
    · exact .inr ⟨hx, (hLW.ge (h'.level_subset hΓx)).2⟩
    · exact .inl ⟨hx, (hLU.ge ⟨h.mem_level hx, hΓx⟩).2⟩
  -- the intersection retracts on the inner tube without its middle
  have hI : ∀ e : (A ∩ B : Set N), Subsingleton (FundamentalGroup (A ∩ B : Set N) e) := by
    intro e
    have hP : ∀ y : (A ∩ B : Set N), r y ∈ {z | z ∈ C ∧ w z ≠ 0} := fun y => by
      have hy := h.mem_level y.2.1.1
      refine ⟨hLW.le ⟨hy, y.2.2.2⟩, fun h0 => (hLU.le ⟨hy, y.2.1.2⟩).2 ?_⟩
      rw [h'.level]
      exact ⟨hLW.le ⟨hy, y.2.2.2⟩, h0⟩
    have hPL : ∀ z ∈ {z | z ∈ C ∧ w z ≠ 0}, z ∈ L \ Γ ∧ z ∈ W := fun z hz =>
      ⟨⟨(hLW.ge hz.1).1, fun hg => hz.2 (h'.eq_zero hg)⟩, (hLW.ge hz.1).2⟩
    let f : C((A ∩ B : Set N), {z | z ∈ C ∧ w z ≠ 0}) := ⟨fun y => ⟨r y, hP y⟩,
      continuous_induced_rng.2 (hr.comp_continuous continuous_subtype_val fun y => y.2.1.1)⟩
    let g : C({z | z ∈ C ∧ w z ≠ 0}, (A ∩ B : Set N)) := ⟨fun z => ⟨z, by
        obtain ⟨hz, hzW⟩ := hPL z z.2
        have hzT := h.level_subset hz.1
        exact ⟨⟨hzT, show r z ∈ U by rw [hrfix _ hz.1]; exact (hLU.ge hz).2⟩,
          hzT, show r z ∈ W by rw [hrfix _ hz.1]; exact hzW⟩⟩,
      continuous_induced_rng.2 continuous_subtype_val⟩
    refine subsingleton_fundamentalGroup_of_homotopic_id f g ⟨?_⟩
      (h'.subsingleton_fundamentalGroup_punctured hΓ) e
    have hlt : ∀ p : I × (A ∩ B : Set N), |v p.2 + -((p.1 : ℝ) * v p.2)| < s := fun p => by
      rw [← neg_mul, ← one_add_mul, abs_mul, abs_of_nonneg (by linarith [p.1.2.2] : (0 : ℝ) ≤ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [p.1.2.1])).trans_lt
        (h.abs_lt _ p.2.2.1.1)
    have hmv := fun p : I × (A ∩ B : Set N) => h.move _ p.2.2.1.1 _ (hlt p)
    have hrm : ∀ p : I × (A ∩ B : Set N), r (Φ (-((p.1 : ℝ) * v p.2)) p.2) = r p.2 := fun p => by
      simp only [r]
      rw [(hmv p).2, ← h.add]
      congr 1
      ring
    exact
      { toFun := fun p => ⟨Φ (-((p.1 : ℝ) * v p.2)) p.2,
          ⟨⟨(hmv p).1, by rw [mem_preimage, hrm]; exact p.2.2.1.2⟩,
            (hmv p).1, by rw [mem_preimage, hrm]; exact p.2.2.2.2⟩⟩
        continuous_toFun := continuous_induced_rng.2 (h.continuous.comp
          ((((continuous_subtype_val.comp continuous_fst).mul (h.continuousOn.comp_continuous
            (continuous_subtype_val.comp continuous_snd) fun p => p.2.2.1.1))).neg.prodMk
              (continuous_subtype_val.comp continuous_snd)))
        map_zero_left := fun y => Subtype.ext (by simp [h.zero])
        map_one_left := fun y => Subtype.ext (by simp [f, g, r]) }
  have key := fundamentalGroup_map_injective_of_union_subset (hr.isOpen_inter_preimage hT hU)
    (hr.isOpen_inter_preimage hT hW) inter_subset_left inter_subset_left hAB hnice
    (fun e => injective_of_subsingleton _ (hI e)) (fun e => injective_of_subsingleton _ (hI e))
  -- the cut level is a retract of its part of the tube
  have hLA : L \ Γ ⊆ A := fun y hy => ⟨h.level_subset hy.1, by
    rw [mem_preimage, hrfix y hy.1]; exact (hLU.ge hy).2⟩
  let ρ : C(A, (L \ Γ : Set N)) := ⟨fun y => ⟨r y, hLU.le ⟨h.mem_level y.2.1, y.2.2⟩⟩,
    continuous_induced_rng.2 (hr.comp_continuous continuous_subtype_val fun y => y.2.1)⟩
  let i : C((L \ Γ : Set N), A) := ⟨Set.inclusion hLA, continuous_inclusion hLA⟩
  have hρ : (ContinuousMap.id _).Homotopic (ρ.comp i) := by
    rw [show ρ.comp i = ContinuousMap.id _ from
      ContinuousMap.ext fun y => Subtype.ext (hrfix _ y.2.1)]
  have hi := fundamentalGroup_map_injective_of_comp
    (fundamentalGroup_map_injective_of_homotopic hρ (fundamentalGroup_map_id_injective a))
  refine fundamentalGroup_map_injective_of_comp
    (g := ⟨Set.inclusion h.level_subset, continuous_inclusion h.level_subset⟩) fun p q hpq => ?_
  refine hi ((key (i a)) ?_)
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  induction q using Path.Homotopic.Quotient.ind with | mk δ =>
  exact hpq

end IsFlowTube

end Canon
