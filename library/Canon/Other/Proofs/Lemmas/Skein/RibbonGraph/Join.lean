import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Arrangement

/-!
# Joining arrangements at their junctions

A joinable arrangement makes up a ribbon graph with the same picture: two arcs at a junction make
one arc, and an arc that goes on as itself makes a circle. The free ends are away from every set in
which the unattached ends of the arrangement are at junctions.

## Main results

* `Canon.Skein.RibbonArrangement.IsJoinable.exists_graph`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Increasing germs at the two ends of the unit interval that fix them are those of one change
of parameter of the interval. -/
theorem exists_fixing_ends {f₀ f₁ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ f₀) (h₀' : ∀ x, 0 < deriv f₀ x)
    (h₁ : ContDiff ℝ ∞ f₁) (h₁' : ∀ x, 0 < deriv f₁ x) (e₀ : f₀ 0 = 0) (e₁ : f₁ 1 = 1) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ x, 0 < deriv σ x) ∧ σ 0 = 0 ∧ σ 1 = 1 ∧
      σ =ᶠ[𝓝 0] f₀ ∧ σ =ᶠ[𝓝 1] f₁ ∧ MapsTo σ (Icc 0 1) (Icc 0 1) ∧
      SurjOn σ (Icc 0 1) (Icc 0 1) := by
  obtain ⟨σ, hσ, hσ', e, he, ha, hb⟩ :=
    Plumbing.exists_increasing_interpolation zero_lt_one h₀ h₁ h₀' h₁' (by rw [e₀, e₁]; norm_num)
  have g₀ : σ 0 = 0 := (ha 0 (by simpa using he.le)).trans e₀
  have g₁ : σ 1 = 1 := (hb 1 (by simpa using he.le)).trans e₁
  have hev : ∀ {a : ℝ} {f : ℝ → ℝ}, (∀ x, |x - a| ≤ e → σ x = f x) → σ =ᶠ[𝓝 a] f := fun h => by
    filter_upwards [Metric.ball_mem_nhds _ he] with x hx using h x (Metric.mem_ball.1 hx).le
  refine ⟨σ, hσ, hσ', g₀, g₁, hev ha, hev hb, fun x hx => ?_, ?_⟩
  · exact ⟨g₀ ▸ (strictMono_of_deriv_pos hσ').monotone hx.1,
      g₁ ▸ (strictMono_of_deriv_pos hσ').monotone hx.2⟩
  · intro y hy
    exact intermediate_value_Icc zero_le_one hσ.continuous.continuousOn (by rwa [g₀, g₁])

/-- An end of an arc is its first or its last. -/
lemma end_eq_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

namespace RibbonArrangement

variable {A B : RibbonArrangement κ Coupon I M}

/-- Arcs with the ends at a junction have a junction. -/
lemma IsJunction.of_hasEndAs {k l : A.Arc} (h : A.IsJunction k l) {k' l' : B.Arc}
    (hk : HasEndAs (B.arc k') (A.arc k) 1) (hl : HasEndAs (B.arc l') (A.arc l) 0)
    (hck : B.arcColour k' = A.arcColour k) (hcl : B.arcColour l' = A.arcColour l) :
    B.IsJunction k' l' := by
  obtain ⟨g, α, β, hc, hg, hα, hα', hα1, hβ, hβ', hβ0, hgk, hgl⟩ := h
  obtain ⟨ρ, hρ, hρ', hρ1, hek⟩ := hk
  obtain ⟨σ, hσ, hσ', hσ0, hel⟩ := hl
  simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one] at hρ1 hek hσ0 hel
  refine ⟨g, fun u => α (ρ u), fun u => β (σ u), by rw [hck, hcl, hc], hg, hα.comp hρ,
    fun x => ?_, by simp only [hρ1, hα1], hβ.comp hσ, fun x => ?_, by simp only [hσ0, hβ0],
    ?_, ?_⟩
  · rw [show (fun u => α (ρ u)) = α ∘ ρ from rfl,
      deriv_comp x (hα.differentiable (by simp) _) (hρ.differentiable (by simp) x)]
    exact mul_pos (hα' _) (hρ' x)
  · rw [show (fun u => β (σ u)) = β ∘ σ from rfl,
      deriv_comp x (hβ.differentiable (by simp) _) (hσ.differentiable (by simp) x)]
    exact mul_pos (hβ' _) (hσ' x)
  · have ht := tendsto_nhdsWithin_end (b := 1) hρ.continuous (strictMono_of_deriv_pos hρ')
      (by simpa using hρ1)
    simp only [Fin.val_one, Nat.cast_one] at ht
    filter_upwards [hek, ht.eventually hgk] with u hu hu'
    rw [hu, hu']
  · have ht := tendsto_nhdsWithin_end (b := 0) hσ.continuous (strictMono_of_deriv_pos hσ')
      (by simpa using hσ0)
    simp only [Fin.val_zero, Nat.cast_zero] at ht
    filter_upwards [hel, ht.eventually hgl] with u hu hu'
    rw [hu, hu']

/-- At a junction the two arcs can be run so that they follow one curve at unit speed. -/
lemma IsJunction.exists_germs {k l : A.Arc} (h : A.IsJunction k l) :
    ∃ (g : ℝ → TangentBundle I M) (f₀ f₁ : ℝ → ℝ), ContMDiffAt 𝓘(ℝ) I.tangent ∞ g 0 ∧
      ContDiff ℝ ∞ f₀ ∧ (∀ x, 0 < deriv f₀ x) ∧ f₀ 0 = 0 ∧
      ContDiff ℝ ∞ f₁ ∧ (∀ x, 0 < deriv f₁ x) ∧ f₁ 1 = 1 ∧
      (∀ᶠ u in 𝓝[≤] (1 : ℝ), A.arc k (f₁ u) = g (u - 1)) ∧
      ∀ᶠ u in 𝓝[≥] (0 : ℝ), A.arc l (f₀ u) = g u := by
  obtain ⟨g, α, β, -, hg, hα, hα', hα1, hβ, hβ', hβ0, hk, hl⟩ := h
  obtain ⟨G, hG, hG', hGα, -, hαG⟩ := exists_increasing_inverse hα hα' 1
  obtain ⟨F, hF, hF', hFβ, -, hβF⟩ := exists_increasing_inverse hβ hβ' 0
  rw [hα1] at hGα hαG
  rw [hβ0] at hFβ hβF
  have hs : ContDiff ℝ ∞ fun u : ℝ => G (u - 1) := hG.comp (contDiff_id.sub contDiff_const)
  have hs' : ∀ x : ℝ, 0 < deriv (fun u : ℝ => G (u - 1)) x := fun x => by
    rw [deriv_comp_sub_const]
    exact hG' _
  refine ⟨g, F, fun u => G (u - 1), hg.self_of_nhds, hF, hF', hFβ, hs, hs', by simp [hGα], ?_, ?_⟩
  · have ht := tendsto_nhdsWithin_end (b := 1) hs.continuous (strictMono_of_deriv_pos hs')
      (by simp [hGα])
    simp only [Fin.val_one, Nat.cast_one, nhdsWithin_Icc_eq_nhdsLE zero_lt_one] at ht
    rw [nhdsWithin_Icc_eq_nhdsLE zero_lt_one] at hk
    have h1 : Tendsto (fun u : ℝ => u - 1) (𝓝[≤] 1) (𝓝 0) :=
      ((continuous_id.sub continuous_const).tendsto' 1 0 (by simp)).mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually hk, h1.eventually hαG] with u hu hu'
    rw [hu, hu']
  · have ht := tendsto_nhdsWithin_end (b := 0) hF.continuous (strictMono_of_deriv_pos hF')
      (by simpa using hFβ)
    simp only [Fin.val_zero, Nat.cast_zero, nhdsWithin_Icc_eq_nhdsGE zero_lt_one] at ht
    rw [nhdsWithin_Icc_eq_nhdsGE zero_lt_one] at hl
    filter_upwards [ht.eventually hl, nhdsWithin_le_nhds hβF] with u hu hu'
    rw [hu, hu']

namespace IsJoinable

variable (hA : A.IsJoinable)
include hA

/-- An arc that goes on as itself can be replaced by a circle. -/
lemma exists_close {S : Set M} (hp : A.IsPairedIn S) {k : A.Arc} (hj : A.IsJunction k k) :
    ∃ B : RibbonArrangement κ Coupon I M, B.IsJoinable ∧ B.IsPairedIn S ∧
      Nat.card B.Arc < Nat.card A.Arc ∧ B.picture = A.picture := by
  classical
  obtain ⟨g, f₀, f₁, hg, hf₀, hf₀', e₀, hf₁, hf₁', e₁, hend, hstart⟩ := hj.exists_germs
  obtain ⟨σ, hσ, hσ', hσ0, hσ1, hσf₀, hσf₁, hσm, hσs⟩ :=
    exists_fixing_ends hf₀ hf₀' hf₁ hf₁' e₀ e₁
  have hI := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  have ha := (hA.arc_regular k).comp hσ hσ' hσm hI
  obtain ⟨C, hC, hper, hCa⟩ := exists_periodic_band ha hg
    (by filter_upwards [hend, nhdsWithin_le_nhds hσf₁] with u hu hu'; rw [hu', hu])
    (by filter_upwards [hstart, nhdsWithin_le_nhds hσf₀] with u hu hu'; rw [hu', hu])
  have hsm := strictMono_of_deriv_pos hσ'
  have hsrc : ∀ t, C t = A.arc k (σ (Int.fract t)) := fun t => by
    refine Eq.trans ?_ (hCa ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)
    have := hper.sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one] at this
    exact this.symm
  have hfr : ∀ t, σ (Int.fract t) ∈ Icc (0 : ℝ) 1 ∧ σ (Int.fract t) < 1 := fun t =>
    ⟨hσm ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, hσ1 ▸ hsm (Int.fract_lt_one t)⟩
  have hne : ∀ (m : {m // m ≠ k}) t, ∀ u ∈ Icc (0 : ℝ) 1, (C t).proj ≠ (A.arc m.1 u).proj := by
    intro m t u hu he
    rw [hsrc] at he
    rcases hA.arc_meet _ _ _ (hfr t).1 u hu he with h | h | h
    · exact m.2 h.1.symm
    · exact (hfr t).2.ne h.1
    · exact m.2 (hA.junction_left_unique h.2.2 hj)
  let B : RibbonArrangement κ Coupon I M :=
    { Loop := Option A.Loop, Arc := {m // m ≠ k}, Square := A.Square
      finite_loop := inferInstance, finite_arc := inferInstance, finite_square := inferInstance
      loop := fun o => o.elim C A.loop, arc := fun m => A.arc m.1, square := A.square
      loopColour := fun o => o.elim (A.arcColour k) A.loopColour
      arcColour := fun m => A.arcColour m.1, label := A.label }
  have hJ : ∀ {m m' : {m // m ≠ k}}, A.IsJunction m.1 m'.1 → B.IsJunction m m' := fun h =>
    h.of_hasEndAs (.refl _ _) (.refl _ _) rfl rfl
  refine ⟨B, ?_, fun m => ⟨fun hn hm => ?_, fun hn hm => ?_⟩,
    Finite.card_subtype_lt (x := k) (by simp),
    ?_⟩
  · exact
    { loop_regular := fun o => by
        cases o with
        | none => exact hC
        | some i => exact hA.loop_regular i
      loop_periodic := fun o => by
        cases o with
        | none => exact hper
        | some i => exact hA.loop_periodic i
      loop_injective := fun o o' s t he => by
        cases o with
        | none =>
          cases o' with
          | none =>
            change (C s).proj = (C t).proj at he
            rw [hsrc, hsrc] at he
            rcases hA.arc_meet _ _ _ (hfr s).1 _ (hfr t).1 he with h | h | h
            · obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 (hsm.injective h.2)
              exact ⟨rfl, -z, by push_cast; linarith⟩
            · exact absurd h.1 (hfr s).2.ne
            · exact absurd h.2.1 (hfr t).2.ne
          | some j =>
            change (C s).proj = (A.loop j t).proj at he
            exact absurd (hsrc s ▸ he).symm (hA.loop_ne_arc j k t _ (hfr s).1)
        | some i =>
          cases o' with
          | none =>
            change (A.loop i s).proj = (C t).proj at he
            exact absurd (hsrc t ▸ he) (hA.loop_ne_arc i k s _ (hfr t).1)
          | some j =>
            obtain ⟨rfl, h⟩ := hA.loop_injective i j s t he
            exact ⟨rfl, h⟩
      arc_regular := fun m => hA.arc_regular _
      arc_meet := fun m m' s hs t ht he => by
        rcases hA.arc_meet _ _ s hs t ht he with h | h | h
        exacts [.inl ⟨Subtype.ext h.1, h.2⟩, .inr (.inl ⟨h.1, h.2.1, hJ h.2.2⟩),
          .inr (.inr ⟨h.1, h.2.1, hJ h.2.2⟩)]
      loop_ne_arc := fun o m s t ht => by
        cases o with
        | none => exact hne m s t ht
        | some i => exact hA.loop_ne_arc i _ s t ht
      smooth_square := hA.smooth_square
      immersed_square := hA.immersed_square
      injOn_square := hA.injOn_square
      loop_notMem_square := fun o s c => by
        cases o with
        | none =>
          show (C s).proj ∉ _
          rw [hsrc]
          rcases (hfr s).1.1.eq_or_lt with h | h
          · rw [← h]
            simpa [endPoint] using hA.end_notMem_square (k, 0)
              (hA.not_isAttached_of_junction hj).2 c
          · exact hA.arc_notMem_square k _ ⟨h, (hfr s).2⟩ c
        | some i => exact hA.loop_notMem_square i s c
      arc_notMem_square := fun m => hA.arc_notMem_square _
      end_notMem_square := fun q hq => hA.end_notMem_square (q.1.1, q.2) hq
      port_used := fun x => by
        obtain ⟨⟨m, b⟩, hq⟩ := hA.port_used x
        refine ⟨(⟨m, fun hm => ?_⟩, b), hq⟩
        subst hm
        have hn := hA.not_isAttached_of_junction hj
        obtain rfl | rfl := end_eq_zero_or_one b
        exacts [hn.2 ⟨x, hq⟩, hn.1 ⟨x, hq⟩]
      attached := fun m b c p he => hA.attached m.1 b c p he }
  · obtain ⟨l, hl⟩ := (hp m.1).1 hn hm
    exact ⟨⟨l, fun e => m.2 (hA.junction_left_unique (e ▸ hl) hj)⟩, hJ hl⟩
  · obtain ⟨l, hl⟩ := (hp m.1).2 hn hm
    exact ⟨⟨l, fun e => m.2 (hA.junction_right_unique (e ▸ hl) hj)⟩, hJ hl⟩
  · have hk : framedPoints C (A.arcColour k) univ =
        framedPoints (A.arc k) (A.arcColour k) (Icc 0 1) := by
      rw [framedPoints_univ hC hper, framedPoints_congr hCa,
        framedPoints_comp (hA.arc_regular k) hσ hσ' hσm hσs hI]
    refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) rfl
    · rintro (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
      · cases i with
        | none => exact .inr (mem_iUnion.2 ⟨k, hk ▸ hi⟩)
        | some i => exact .inl (mem_iUnion.2 ⟨i, hi⟩)
      · exact .inr (mem_iUnion.2 ⟨i.1, hi⟩)
    · rintro (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
      · exact .inl (mem_iUnion.2 ⟨some i, hi⟩)
      · by_cases e : i = k
        · subst e
          exact .inl (mem_iUnion.2 ⟨none,
            show d ∈ framedPoints C (A.arcColour i) univ from hk ▸ hi⟩)
        · exact .inr (mem_iUnion.2 ⟨⟨i, e⟩, hi⟩)

/-- Two arcs at a junction can be replaced by one arc. -/
lemma exists_join {S : Set M} (hp : A.IsPairedIn S) {k l : A.Arc} (hj : A.IsJunction k l)
    (hkl : k ≠ l) :
    ∃ B : RibbonArrangement κ Coupon I M, B.IsJoinable ∧ B.IsPairedIn S ∧
      Nat.card B.Arc < Nat.card A.Arc ∧ B.picture = A.picture := by
  classical
  obtain ⟨g, f₀, f₁, hg, hf₀, hf₀', e₀, hf₁, hf₁', e₁, hend, hstart⟩ := hj.exists_germs
  obtain ⟨σ, hσ, hσ', hσ0, hσ1, -, hσf₁, hσm, hσs⟩ :=
    exists_fixing_ends contDiff_id (fun x => by simp) hf₁ hf₁' (by simp) e₁
  obtain ⟨τ, hτ, hτ', hτ0, hτ1, hτf₀, -, hτm, hτs⟩ :=
    exists_fixing_ends hf₀ hf₀' contDiff_id (fun x => by simp) e₀ (by simp)
  have hI := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  have hak := (hA.arc_regular k).comp hσ hσ' hσm hI
  have hal := (hA.arc_regular l).comp hτ hτ' hτm hI
  obtain ⟨C, hC, hCk, hCl⟩ := exists_concat_band hak hal hg
    (by filter_upwards [hend, nhdsWithin_le_nhds hσf₁] with u hu hu'; rw [hu', hu])
    (by filter_upwards [hstart, nhdsWithin_le_nhds hτf₀] with u hu hu'; rw [hu', hu])
  have hd : ContDiff ℝ ∞ fun x : ℝ => 2 * x := contDiff_const.mul contDiff_id
  have hd' : ∀ x : ℝ, 0 < deriv (fun x : ℝ => 2 * x) x := fun x => by simp
  have hdm : MapsTo (fun x : ℝ => 2 * x) (Icc 0 1) (Icc 0 2) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  set new : ℝ → TangentBundle I M := fun x => C (2 * x)
  have hnew₁ : ∀ x ∈ Icc (0 : ℝ) 1, x ≤ 1 / 2 → new x = A.arc k (σ (2 * x)) := fun x hx h =>
    hCk ⟨by linarith [hx.1], by linarith⟩
  have hnew₂ : ∀ x ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ x → new x = A.arc l (τ (2 * x - 1)) := fun x hx h =>
    hCl ⟨by linarith, by linarith [hx.2]⟩
  let arc' : {m // m ≠ l} → ℝ → TangentBundle I M := fun m => if m.1 = k then new else A.arc m.1
  let top : {m // m ≠ l} → A.Arc := fun m => if m.1 = k then l else m.1
  have hcol : ∀ m, A.arcColour (top m) = A.arcColour m.1 := fun m => by
    by_cases h : m.1 = k
    · simp only [top, if_pos h, h]
      exact hj.colour_eq.symm
    · simp only [top, if_neg h]
  have htopk : ∀ m, top m ≠ k := fun m => by
    by_cases h : m.1 = k
    · simpa only [top, if_pos h] using hkl.symm
    · simpa only [top, if_neg h] using h
  have hend₀ : ∀ m : {m // m ≠ l}, HasEndAs (arc' m) (A.arc m.1) 0 := fun m => by
    by_cases h : m.1 = k
    · refine ⟨fun x => σ (2 * x), hσ.comp hd, fun x => ?_, by simp [hσ0], ?_⟩
      · rw [deriv_comp_mul_left, smul_eq_mul]
        exact mul_pos two_pos (hσ' _)
      · simp only [arc', if_pos h, Fin.val_zero, Nat.cast_zero]
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
          with x hx hx' using by rw [h]; exact hnew₁ x hx hx'
    · simpa only [arc', if_neg h] using HasEndAs.refl (A.arc m.1) 0
  have hend₁ : ∀ m : {m // m ≠ l}, HasEndAs (arc' m) (A.arc (top m)) 1 := fun m => by
    by_cases h : m.1 = k
    · refine ⟨fun x => τ (2 * x - 1), hτ.comp (hd.sub contDiff_const), fun x => ?_,
        by norm_num [hτ1], ?_⟩
      · rw [show (fun x => τ (2 * x - 1)) = τ ∘ fun x => 2 * x - 1 from rfl,
          deriv_comp x (hτ.differentiable (by simp) _) (by fun_prop)]
        refine mul_pos (hτ' _) ?_
        simp
      · simp only [arc', top, if_pos h, Fin.val_one, Nat.cast_one]
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (eventually_ge_nhds (show (1 / 2 : ℝ) < 1 by norm_num))]
          with x hx hx' using hnew₂ x hx hx'
    · simpa only [arc', top, if_neg h] using HasEndAs.refl (A.arc m.1) 1
  let B : RibbonArrangement κ Coupon I M :=
    { Loop := A.Loop, Arc := {m // m ≠ l}, Square := A.Square
      finite_loop := inferInstance, finite_arc := inferInstance, finite_square := inferInstance
      loop := A.loop, arc := arc', square := A.square
      loopColour := A.loopColour, arcColour := fun m => A.arcColour m.1, label := A.label }
  have hpt₀ : ∀ m : B.Arc, B.endPoint (m, 0) = A.endPoint (m.1, 0) := fun m =>
    congrArg (fun x : TangentBundle I M => x.proj) (hend₀ m).apply_eq
  have hpt₁ : ∀ m : B.Arc, B.endPoint (m, 1) = A.endPoint (top m, 1) := fun m =>
    congrArg (fun x : TangentBundle I M => x.proj) (hend₁ m).apply_eq
  have hatt₀ : ∀ m : B.Arc, A.IsAttached (m.1, 0) → B.IsAttached (m, 0) := fun m ⟨z, hz⟩ =>
    ⟨z, (hpt₀ m).trans hz⟩
  have hatt₁ : ∀ m : B.Arc, A.IsAttached (top m, 1) → B.IsAttached (m, 1) := fun m ⟨z, hz⟩ =>
    ⟨z, (hpt₁ m).trans hz⟩
  -- where a point of the new arcs comes from
  have hsrc : ∀ m : B.Arc, ∀ x ∈ Icc (0 : ℝ) 1, ∃ (m' : A.Arc) (x' : ℝ), x' ∈ Icc (0 : ℝ) 1 ∧
      B.arc m x = A.arc m' x' ∧ (x' = 0 → x = 0 ∧ m' = m.1) ∧
      (x' = 1 → (x = 1 ∧ m' = top m) ∨ (m.1 = k ∧ x = 1 / 2 ∧ m' = k)) ∧
      ((m.1 ≠ k ∧ m' = m.1 ∧ x' = x) ∨ (m.1 = k ∧ x ≤ 1 / 2 ∧ m' = k ∧ x' = σ (2 * x)) ∨
        (m.1 = k ∧ 1 / 2 < x ∧ m' = l ∧ x' = τ (2 * x - 1))) := by
    intro m x hx
    by_cases h : m.1 = k
    · by_cases hle : x ≤ 1 / 2
      · have h2 : 2 * x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith⟩
        refine ⟨k, σ (2 * x), hσm h2, by simpa only [B, arc', if_pos h] using hnew₁ x hx hle,
          fun e => ⟨?_, h.symm⟩, fun e => .inr ⟨h, ?_, rfl⟩, .inr (.inl ⟨h, hle, rfl, rfl⟩)⟩
        · linarith [(strictMono_of_deriv_pos hσ').injective (e.trans hσ0.symm)]
        · linarith [(strictMono_of_deriv_pos hσ').injective (e.trans hσ1.symm)]
      · push Not at hle
        have h2 : 2 * x - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.2]⟩
        refine ⟨l, τ (2 * x - 1), hτm h2,
          by simpa only [B, arc', if_pos h] using hnew₂ x hx hle.le, fun e => ?_,
          fun e => .inl ⟨?_, by simp only [top, if_pos h]⟩, .inr (.inr ⟨h, hle, rfl, rfl⟩)⟩
        · linarith [(strictMono_of_deriv_pos hτ').injective (e.trans hτ0.symm)]
        · linarith [(strictMono_of_deriv_pos hτ').injective (e.trans hτ1.symm)]
    · exact ⟨m.1, x, hx, by simp only [B, arc', if_neg h], fun e => ⟨e, rfl⟩,
        fun e => .inl ⟨e, by simp only [top, if_neg h]⟩, .inl ⟨h, rfl, rfl⟩⟩
  have hJ : ∀ {m m' : B.Arc}, A.IsJunction (top m) m'.1 → B.IsJunction m m' := fun {m m'} h =>
    h.of_hasEndAs (hend₁ m) (hend₀ m') (hcol m).symm rfl
  have hmeet : ∀ m m' : B.Arc, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ∀ (a a' : A.Arc) (s t : ℝ), (s = 1 → (x = 1 ∧ a = top m) ∨ (m.1 = k ∧ x = 1 / 2 ∧ a = k)) →
      (t = 0 → y = 0 ∧ a' = m'.1) → s = 1 → t = 0 → A.IsJunction a a' →
      x = 1 ∧ y = 0 ∧ B.IsJunction m m' := by
    intro m m' x _ y _ a a' s t hs ht es et hjj
    obtain ⟨hy, rfl⟩ := ht et
    rcases hs es with ⟨hx, rfl⟩ | ⟨-, -, rfl⟩
    · exact ⟨hx, hy, hJ hjj⟩
    · exact absurd (hA.junction_right_unique hjj hj) m'.2
  refine ⟨B, ?_, fun m => ⟨fun hn hm => ?_, fun hn hm => ?_⟩,
    Finite.card_subtype_lt (x := l) (by simp), ?_⟩
  · exact
    { loop_regular := hA.loop_regular
      loop_periodic := hA.loop_periodic
      loop_injective := hA.loop_injective
      arc_regular := fun m => by
        by_cases h : m.1 = k
        · simpa only [B, arc', if_pos h] using hC.comp hd hd' hdm hI
        · simpa only [B, arc', if_neg h] using hA.arc_regular m.1
      arc_meet := fun m m' x hx y hy he => by
        obtain ⟨a, s, hs, ha, hs0, hs1, hsrc₁⟩ := hsrc m x hx
        obtain ⟨a', t, ht, ha', ht0, ht1, hsrc₂⟩ := hsrc m' y hy
        rw [ha, ha'] at he
        rcases hA.arc_meet a a' s hs t ht he with ⟨rfl, rfl⟩ | ⟨es, et, hjj⟩ | ⟨es, et, hjj⟩
        · left
          rcases hsrc₁ with ⟨h1, e1, f1⟩ | ⟨h1, l1, e1, f1⟩ | ⟨h1, l1, e1, f1⟩ <;>
            rcases hsrc₂ with ⟨h2, e2, f2⟩ | ⟨h2, l2, e2, f2⟩ | ⟨h2, l2, e2, f2⟩
          · exact ⟨Subtype.ext (e1.symm.trans e2), f1.symm.trans f2⟩
          · exact absurd (e1.symm.trans e2) h1
          · exact absurd (e1.symm.trans e2) m.2
          · exact absurd (e2.symm.trans e1) h2
          · exact ⟨Subtype.ext (h1.trans h2.symm),
              by linarith [(strictMono_of_deriv_pos hσ').injective (f1.symm.trans f2)]⟩
          · exact absurd (e1.symm.trans e2) hkl
          · exact absurd (e2.symm.trans e1) m'.2
          · exact absurd (e2.symm.trans e1) hkl
          · exact ⟨Subtype.ext (h1.trans h2.symm),
              by linarith [(strictMono_of_deriv_pos hτ').injective (f1.symm.trans f2)]⟩
        · exact .inr (.inl (hmeet m m' x hx y hy a a' s t hs1 ht0 es et hjj))
        · obtain ⟨h1, h2, h3⟩ := hmeet m' m y hy x hx a' a t s ht1 hs0 et es hjj
          exact .inr (.inr ⟨h2, h1, h3⟩)
      loop_ne_arc := fun i m s t ht => by
        obtain ⟨a, t', ht', ha, -⟩ := hsrc m t ht
        rw [ha]
        exact hA.loop_ne_arc i a s t' ht'
      smooth_square := hA.smooth_square
      immersed_square := hA.immersed_square
      injOn_square := hA.injOn_square
      loop_notMem_square := hA.loop_notMem_square
      arc_notMem_square := fun m x hx c => by
        obtain ⟨a, x', hx', ha, h0, h1, -⟩ := hsrc m x (Ioo_subset_Icc_self hx)
        rw [ha]
        rcases hx'.1.eq_or_lt with h | h
        · exact absurd (h0 h.symm).1 hx.1.ne'
        rcases hx'.2.eq_or_lt with h' | h'
        · obtain ⟨-, -, rfl⟩ := (h1 h').resolve_left fun e => hx.2.ne e.1
          rw [h']
          simpa [endPoint] using hA.end_notMem_square (a, 1)
            (hA.not_isAttached_of_junction hj).1 c
        · exact hA.arc_notMem_square a x' ⟨h, h'⟩ c
      end_notMem_square := fun ⟨m, b⟩ => by
        revert b
        refine Fin.forall_fin_two.2 ⟨fun hq c => ?_, fun hq c => ?_⟩
        · rw [hpt₀]
          exact hA.end_notMem_square _ (mt (hatt₀ m) hq) c
        · rw [hpt₁]
          exact hA.end_notMem_square _ (mt (hatt₁ m) hq) c
      port_used := fun z => by
        obtain ⟨⟨a, b⟩, hq⟩ := hA.port_used z
        have hn := hA.not_isAttached_of_junction hj
        obtain rfl | rfl := end_eq_zero_or_one b
        · have hne : a ≠ l := fun e => hn.2 ⟨z, e ▸ hq⟩
          exact ⟨(⟨a, hne⟩, 0), (hpt₀ _).trans hq⟩
        · have hne : a ≠ k := fun e => hn.1 ⟨z, e ▸ hq⟩
          by_cases hl : a = l
          · refine ⟨(⟨k, hkl⟩, 1), (hpt₁ _).trans ?_⟩
            show A.endPoint (top ⟨k, hkl⟩, 1) = A.portAt z
            simpa only [top, if_pos rfl, ← hl] using hq
          · refine ⟨(⟨a, hl⟩, 1), (hpt₁ _).trans ?_⟩
            show A.endPoint (top ⟨a, hl⟩, 1) = A.portAt z
            simpa only [top, if_neg hne] using hq
      attached := fun m => by
        refine Fin.forall_fin_two.2 ⟨fun c p he => ?_, fun c p he => ?_⟩
        · exact (hend₀ m).attachesAt (hA.arc_regular _)
            (hA.attached m.1 0 c p ((hpt₀ m).symm.trans he))
        · refine (hend₁ m).attachesAt (hA.arc_regular _) ?_
          rw [show B.arcColour m = A.arcColour (top m) from (hcol m).symm]
          exact hA.attached (top m) 1 c p ((hpt₁ m).symm.trans he) }
  · obtain ⟨a, ha⟩ := (hp (top m)).1 (mt (hatt₁ m) hn) (hpt₁ m ▸ hm)
    exact ⟨⟨a, fun e => htopk m (hA.junction_left_unique (e ▸ ha) hj)⟩, hJ ha⟩
  · obtain ⟨a, ha⟩ := (hp m.1).2 (mt (hatt₀ m) hn) (hpt₀ m ▸ hm)
    have hak : a ≠ k := fun e => m.2 (hA.junction_right_unique (e ▸ ha) hj)
    by_cases hl : a = l
    · exact ⟨⟨k, hkl⟩, hJ (by simpa only [top, if_pos rfl, ← hl] using ha)⟩
    · exact ⟨⟨a, hl⟩, hJ (by simpa only [top, if_neg hak] using ha)⟩
  · have hds : SurjOn (fun x : ℝ => 2 * x) (Icc 0 1) (Icc 0 2) := fun y hy =>
      ⟨y / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by ring⟩
    have hshift : ContDiff ℝ ∞ fun x : ℝ => x - 1 := contDiff_id.sub contDiff_const
    have hsh : MapsTo (fun x : ℝ => x - 1) (Icc 1 2) (Icc 0 1) := fun x hx =>
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hshs : SurjOn (fun x : ℝ => x - 1) (Icc 1 2) (Icc 0 1) := fun y hy =>
      ⟨y + 1, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by ring⟩
    have hU : Icc (0 : ℝ) 1 ∪ Icc 1 2 = Icc 0 2 := Icc_union_Icc_eq_Icc zero_le_one one_le_two
    have hk : framedPoints new (A.arcColour k) (Icc 0 1) =
        framedPoints (A.arc k) (A.arcColour k) (Icc 0 1) ∪
          framedPoints (A.arc l) (A.arcColour l) (Icc 0 1) := by
      rw [← hj.colour_eq, framedPoints_comp hC hd hd' hdm hds hI, ← hU,
        framedPoints_union (hU.symm ▸ hC) hI (uniqueDiffOn_Icc one_lt_two),
        framedPoints_congr hCk, framedPoints_congr hCl,
        framedPoints_comp (hA.arc_regular k) hσ hσ' hσm hσs hI,
        framedPoints_comp hal hshift (fun x => by simp) hsh hshs (uniqueDiffOn_Icc one_lt_two),
        framedPoints_comp (hA.arc_regular l) hτ hτ' hτm hτs hI]
    refine Prod.ext (congrArg₂ (· ∪ ·) rfl (Set.ext fun d => ⟨fun h => ?_, fun h => ?_⟩)) rfl <;>
      obtain ⟨m, hm⟩ := mem_iUnion.1 h
    · by_cases e : m.1 = k
      · simp only [B, arc', if_pos e, e, hk] at hm
        exact hm.elim (fun h => mem_iUnion.2 ⟨k, h⟩) fun h => mem_iUnion.2 ⟨l, h⟩
      · simp only [B, arc', if_neg e] at hm
        exact mem_iUnion.2 ⟨m.1, hm⟩
    · by_cases e : m = k ∨ m = l
      · refine mem_iUnion.2 ⟨(⟨k, hkl⟩ : B.Arc), ?_⟩
        simp only [B, arc', if_pos rfl, hk]
        rcases e with rfl | rfl
        exacts [.inl hm, .inr hm]
      · push Not at e
        refine mem_iUnion.2 ⟨(⟨m, e.2⟩ : B.Arc), ?_⟩
        simpa only [B, arc', if_neg e.1] using hm

omit hA in
/-- A joinable arrangement makes up a ribbon graph with the same picture. Its free ends lie
outside every set in which the unattached ends of the arrangement are at junctions. -/
theorem exists_graph (hA : A.IsJoinable) {S : Set M} (hp : A.IsPairedIn S) :
    ∃ T : EmbeddedRibbonGraph κ Coupon I M, RibbonPicture.ofGraph T = A.picture ∧
      ∀ i b e, T.endpoint (i, b) = Sum.inr e → (T.edge i ((b : ℕ) : ℝ)).proj ∉ S := by
  suffices ∀ n, ∀ A : RibbonArrangement κ Coupon I M, Nat.card A.Arc = n → A.IsJoinable →
      A.IsPairedIn S →
      ∃ T : EmbeddedRibbonGraph κ Coupon I M, RibbonPicture.ofGraph T = A.picture ∧
        ∀ i b e, T.endpoint (i, b) = Sum.inr e → (T.edge i ((b : ℕ) : ℝ)).proj ∉ S from
    this _ A rfl hA hp
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hn hA hp
    by_cases h : ∃ k l, A.IsJunction k l
    · obtain ⟨k, l, hj⟩ := h
      obtain ⟨B, hB, hBp, hlt, hpic⟩ : ∃ B : RibbonArrangement κ Coupon I M, B.IsJoinable ∧
          B.IsPairedIn S ∧ Nat.card B.Arc < Nat.card A.Arc ∧ B.picture = A.picture := by
        by_cases hkl : k = l
        · subst hkl
          exact hA.exists_close hp hj
        · exact hA.exists_join hp hj hkl
      obtain ⟨T, hT, hfree⟩ := ih _ (hn ▸ hlt) B rfl hB hBp
      exact ⟨T, hT.trans hpic, hfree⟩
    · push Not at h
      exact hA.exists_graph_of_not_junction h hp

end IsJoinable

end RibbonArrangement

end Canon.Skein

end
