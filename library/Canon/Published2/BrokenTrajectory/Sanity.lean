import Canon.Published2.BrokenTrajectory
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Tests of the convergence to broken trajectories

* the components of the limit are determined by the paths, up to shifts of time;
* a sequence of gradient trajectories in the plane that breaks at a saddle point;
* it does not converge to one of the two components alone;
* in a uniform space the convergence of the shifted paths is the locally uniform one.
-/

namespace Published2.BrokenTrajectory.Sanity

open Filter Set Topology

section Unique

variable {X : Type*} [TopologicalSpace X] [T2Space X] {I : ℕ → Set ℝ} {u : ℕ → ℝ → X} {k : ℕ}
  {g : Fin (k + 1) → X} {w : Fin k → ℝ → X} {τ : Fin k → ℕ → ℝ}

/-- A limit of shifted paths that is not constant is a shift of one of the components. -/
private theorem exists_shift
    (hτ : ∀ i j, i < j → Tendsto (fun n => τ j n - τ i n) atTop atTop)
    (hw : ∀ i t, Tendsto (fun p : ℕ × ℝ => u p.1 (p.2 + τ i p.1)) (atTop ×ˢ 𝓝 t) (𝓝 (w i t)))
    (hn : ∀ i, ∀ U ∈ 𝓝 (g i), ∃ T, ∀ᶠ n in atTop, ∀ t ∈ I n,
      (∀ j : Fin k, j.castSucc < i → τ j n + T ≤ t) →
        (∀ j : Fin k, i ≤ j.castSucc → t ≤ τ j n - T) → u n t ∈ U)
    {v : ℝ → X} {σ : ℕ → ℝ} (hI : ∀ T, ∀ᶠ n in atTop, Icc (σ n - T) (σ n + T) ⊆ I n)
    (hv : ∀ t, Tendsto (fun p : ℕ × ℝ => u p.1 (p.2 + σ p.1)) (atTop ×ˢ 𝓝 t) (𝓝 (v t)))
    (hc : ∃ s t, v s ≠ v t) (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop) :
    ∃ i c, Tendsto (fun n => σ n - τ i n) F (𝓝 c) ∧ ∀ t, v t = w i (t + c) := by
  have hv' : ∀ t, Tendsto (fun n => u n (t + σ n)) F (𝓝 (v t)) := fun t =>
    (hv t).comp ((tendsto_id.mono_left hF).prodMk tendsto_const_nhds)
  by_contra! H
  have hD : ∀ i, Tendsto (fun n => σ n - τ i n) F atTop ∨
      Tendsto (fun n => σ n - τ i n) F atBot := by
    intro i
    have h1 := (F.map fun n => ((σ n - τ i n : ℝ) : EReal)).le_nhds_lim
    generalize (F.map fun n => ((σ n - τ i n : ℝ) : EReal)).lim = e at h1
    replace h1 : Tendsto (fun n => ((σ n - τ i n : ℝ) : EReal)) F (𝓝 e) := h1
    induction e with
    | bot => exact .inr (EReal.tendsto_coe_nhds_bot_iff.1 h1)
    | top => exact .inl (EReal.tendsto_coe_nhds_top_iff.1 h1)
    | coe c =>
      have h2 := EReal.tendsto_coe.1 h1
      obtain ⟨t, ht⟩ := H i c h2
      refine absurd (tendsto_nhds_unique (hv' t) ?_) ht
      have h3 := (hw i (t + c)).comp
        ((tendsto_id.mono_left hF).prodMk (h2.const_add t))
      refine h3.congr fun n => ?_
      simp [add_assoc]
  obtain ⟨m, hm, hmin⟩ := (wellFounded_lt (α := Fin (k + 1))).has_min
    {m | ∀ j : Fin k, m ≤ j.castSucc → Tendsto (fun n => σ n - τ j n) F atBot}
    ⟨Fin.last k, fun j hj => absurd hj (not_le.2 (Fin.castSucc_lt_last j))⟩
  have hm' : ∀ j : Fin k, j.castSucc < m → Tendsto (fun n => σ n - τ j n) F atTop := by
    intro j hj
    refine (hD j).resolve_right fun hb => hmin j.castSucc (fun j' hj' => ?_) hj
    rcases (Fin.castSucc_le_castSucc_iff.1 hj').eq_or_lt with rfl | h
    · exact hb
    · refine tendsto_atBot_mono' _ ?_ hb
      filter_upwards [hF ((hτ j j' h).eventually_ge_atTop 0)] with n h0
      linarith
  have hg : ∀ t, v t = g m := by
    intro t
    refine tendsto_nhds_unique (hv' t) fun U hU => ?_
    obtain ⟨T, hT⟩ := hn m U hU
    have h1 : ∀ᶠ n in F, ∀ j : Fin k, j.castSucc < m → τ j n + T ≤ t + σ n :=
      eventually_all.2 fun j => by
        by_cases hj : j.castSucc < m
        · filter_upwards [(hm' j hj).eventually_ge_atTop (T - t)] with n h0 _
          linarith
        · exact .of_forall fun n h => absurd h hj
    have h2 : ∀ᶠ n in F, ∀ j : Fin k, m ≤ j.castSucc → t + σ n ≤ τ j n - T :=
      eventually_all.2 fun j => by
        by_cases hj : m ≤ j.castSucc
        · filter_upwards [(hm j hj).eventually_le_atBot (-T - t)] with n h0 _
          linarith
        · exact .of_forall fun n h => absurd h hj
    change ∀ᶠ n in F, u n (t + σ n) ∈ U
    filter_upwards [hF hT, hF (hI |t|), h1, h2] with n h3 h4 h5 h6
    exact h3 _ (h4 ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩) h5 h6
  obtain ⟨s, t, hst⟩ := hc
  exact hst ((hg s).trans (hg t).symm)

omit [TopologicalSpace X] [T2Space X] in
private theorem strictMono_of_shift {F : Filter ℕ} [F.NeBot] (hF : F ≤ atTop) {k' : ℕ}
    {τ' : Fin k' → ℕ → ℝ} (hτ : ∀ i j, i < j → Tendsto (fun n => τ j n - τ i n) atTop atTop)
    (hτ' : ∀ i j, i < j → Tendsto (fun n => τ' j n - τ' i n) atTop atTop) {f : Fin k' → Fin k}
    {c : Fin k' → ℝ} (hf : ∀ j, Tendsto (fun n => τ' j n - τ (f j) n) F (𝓝 (c j))) :
    StrictMono f := by
  intro i j hij
  have h1 : Tendsto (fun n => τ (f j) n - τ (f i) n) F atTop := by
    have := ((hτ' i j hij).mono_left hF).atTop_add ((hf i).sub (hf j))
    refine this.congr fun n => ?_
    ring
  by_contra! h
  rcases h.eq_or_lt with h | h
  · rw [h] at h1
    obtain ⟨n, h2⟩ := (h1.eventually_ge_atTop 1).exists
    linarith
  · obtain ⟨n, h2, h3⟩ :=
      ((h1.eventually_ge_atTop 1).and (((hτ _ _ h).mono_left hF).eventually_ge_atTop 1)).exists
    linarith

/-- **The limit is unique.** If the same paths converge to two broken trajectories, these have the
same number of components, and each component is a shift in time of the one with the same index. -/
theorem components_unique {k' : ℕ} {g' : Fin (k' + 1) → X} {w' : Fin k' → ℝ → X}
    (h : ConvergesToBroken I u g w) (h' : ConvergesToBroken I u g' w') :
    ∃ e : k' = k, ∀ i, ∃ c, ∀ t, w' i t = w (Fin.cast e i) (t + c) := by
  obtain ⟨-, hc, τ, hτ, hI, hw, hn⟩ := h
  obtain ⟨-, hc', τ', hτ', hI', hw', hn'⟩ := h'
  have hF : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  choose f c hf hfc using fun j => exists_shift hτ hw hn (hI' j) (hw' j) (hc' j).1 _ hF
  choose f' c' hf' hfc' using fun j => exists_shift hτ' hw' hn' (hI j) (hw j) (hc j).1 _ hF
  have hmono := strictMono_of_shift hF hτ hτ' hf
  have hmono' := strictMono_of_shift hF hτ' hτ hf'
  obtain rfl : k' = k := le_antisymm
    (by simpa using Fintype.card_le_of_injective f hmono.injective)
    (by simpa using Fintype.card_le_of_injective f' hmono'.injective)
  refine ⟨rfl, fun i => ⟨c i, fun t => ?_⟩⟩
  rw [hfc i t, (hmono.le_apply (x := i)).antisymm' hmono.apply_le]
  rfl

end Unique

section Saddle

/-- With the logistic function `σ` the path `t ↦ (σ t, σ (t - c))` in the plane is a trajectory of a
gradient field, whose rest points are the corners of the unit square. -/
theorem hasDerivAt_sigmoid_prod (c t : ℝ) :
    HasDerivAt (fun t : ℝ => (t.sigmoid, (t - c).sigmoid))
      (t.sigmoid * (1 - t.sigmoid), (t - c).sigmoid * (1 - (t - c).sigmoid)) t :=
  (Real.hasDerivAt_sigmoid t).prodMk ((Real.hasDerivAt_sigmoid (t - c)).comp_sub_const t c)

/-- For `c = n → ∞` these trajectories from `(0, 0)` to `(1, 1)` break at the saddle `(1, 0)`: the
limit consists of two sides of the square. -/
theorem saddle_breaks : ConvergesToBroken (fun _ => univ)
    (fun (n : ℕ) (t : ℝ) => (t.sigmoid, (t - n).sigmoid)) ![(0, 0), (1, 0), (1, 1)]
    ![fun t => (t.sigmoid, 0), fun t => (1, t.sigmoid)] := by
  have h01 : Real.sigmoid 0 ≠ Real.sigmoid 1 := Real.sigmoid_injective.ne zero_ne_one
  have hb := Real.tendsto_sigmoid_atBot
  have ht := Real.tendsto_sigmoid_atTop
  refine ⟨fun _ => ordConnected_univ, ?_, ![fun _ => 0, fun n => n], ?_, by simp, ?_, ?_⟩
  · refine Fin.forall_fin_two.2 ⟨⟨⟨0, 1, ?_⟩, ?_, ?_⟩, ⟨0, 1, ?_⟩, ?_, ?_⟩
    · simpa using h01
    · exact hb.prodMk_nhds tendsto_const_nhds
    · exact ht.prodMk_nhds tendsto_const_nhds
    · simpa using h01
    · exact tendsto_const_nhds.prodMk_nhds hb
    · exact tendsto_const_nhds.prodMk_nhds ht
  · simp [Fin.forall_fin_two, tendsto_natCast_atTop_atTop]
  · refine Fin.forall_fin_two.2 ⟨fun t => ?_, fun t => ?_⟩
    · have h1 : Tendsto (fun p : ℕ × ℝ => p.2 + 0) (atTop ×ˢ 𝓝 t) (𝓝 t) := by
        simpa using tendsto_snd
      have h2 : Tendsto (fun p : ℕ × ℝ => p.2 + 0 - p.1) (atTop ×ˢ 𝓝 t) atBot :=
        h1.add_atBot (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp tendsto_fst))
      exact ((continuous_sigmoid.tendsto t).comp h1).prodMk_nhds (hb.comp h2)
    · have h1 : Tendsto (fun p : ℕ × ℝ => p.2 + p.1) (atTop ×ˢ 𝓝 t) atTop :=
        tendsto_snd.add_atTop (tendsto_natCast_atTop_atTop.comp tendsto_fst)
      have h2 : Tendsto (fun p : ℕ × ℝ => p.2 + p.1 - p.1) (atTop ×ˢ 𝓝 t) (𝓝 t) := by
        simpa using tendsto_snd
      exact (ht.comp h1).prodMk_nhds ((continuous_sigmoid.tendsto t).comp h2)
  · refine Fin.forall_fin_succ.2 ⟨fun U hU => ?_, Fin.forall_fin_two.2
      ⟨fun U hU => ?_, fun U hU => ?_⟩⟩ <;> obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hU
    · obtain ⟨T₁, h₁⟩ := eventually_atBot.1 (hb hA)
      obtain ⟨T₂, h₂⟩ := eventually_atBot.1 (hb hB)
      refine ⟨max (-T₁) (-T₂), .of_forall fun n t _ _ h => hAB ⟨h₁ t ?_, h₂ (t - n) ?_⟩⟩
      · have : t ≤ 0 - max (-T₁) (-T₂) := h 0 (by decide)
        linarith [le_max_left (-T₁) (-T₂)]
      · have : t ≤ n - max (-T₁) (-T₂) := h 1 (by decide)
        linarith [le_max_right (-T₁) (-T₂)]
    · obtain ⟨T₁, h₁⟩ := eventually_atTop.1 (ht hA)
      obtain ⟨T₂, h₂⟩ := eventually_atBot.1 (hb hB)
      refine ⟨max T₁ (-T₂), .of_forall fun n t _ h h' => hAB ⟨h₁ t ?_, h₂ (t - n) ?_⟩⟩
      · have : 0 + max T₁ (-T₂) ≤ t := h 0 (by decide)
        linarith [le_max_left T₁ (-T₂)]
      · have : t ≤ n - max T₁ (-T₂) := h' 1 (by decide)
        linarith [le_max_right T₁ (-T₂)]
    · obtain ⟨T₁, h₁⟩ := eventually_atTop.1 (ht hA)
      obtain ⟨T₂, h₂⟩ := eventually_atTop.1 (ht hB)
      refine ⟨max T₁ T₂, .of_forall fun n t _ h _ => hAB ⟨h₁ t ?_, h₂ (t - n) ?_⟩⟩
      · have : 0 + max T₁ T₂ ≤ t := h 0 (by decide)
        linarith [le_max_left T₁ T₂]
      · have : n + max T₁ T₂ ≤ t := h 1 (by decide)
        linarith [le_max_right T₁ T₂]

/-- The limit needs both components: the trajectories do not converge to the first side alone. -/
theorem not_convergesToBroken_one {g : Fin 2 → ℝ × ℝ} : ¬ ConvergesToBroken (fun _ => univ)
    (fun (n : ℕ) (t : ℝ) => (t.sigmoid, (t - n).sigmoid)) g ![fun t => (t.sigmoid, 0)] := fun h =>
  absurd (components_unique saddle_breaks h).1 (by decide)

/-- Rests are not counted: paths that stay at a point converge to the broken trajectory without
components, -/
theorem const_zero {X : Type*} [TopologicalSpace X] (x : X) :
    ConvergesToBroken (fun _ => univ) (fun _ _ => x) ![x] ![] :=
  ⟨fun _ => ordConnected_univ, nofun, nofun, nofun, nofun, nofun,
    fun i U hU => ⟨0, .of_forall fun _ _ _ _ _ => mem_of_mem_nhds (by simpa using hU)⟩⟩

/-- and not to one whose only component rests at the point. -/
theorem not_const_one : ¬ ConvergesToBroken (fun _ => univ) (fun _ _ => (0 : ℝ)) ![0, 0]
    ![fun _ => 0] := fun h =>
  absurd (components_unique (const_zero 0) h).1 (by decide)

end Saddle

/-- In a uniform space the convergence that is asked of the shifted paths is locally uniform
convergence to a continuous path. -/
theorem tendsto_prod_nhds_iff {X : Type*} [UniformSpace X] {F : ℕ → ℝ → X} {f : ℝ → X} :
    (∀ t, Tendsto (fun p : ℕ × ℝ => F p.1 p.2) (atTop ×ˢ 𝓝 t) (𝓝 (f t))) ↔
      Continuous f ∧ TendstoLocallyUniformly F f atTop := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  refine ⟨fun h => ?_, fun h t => ((h.1.tendsto t).comp tendsto_snd).congr_uniformity (h.2 t)⟩
  have hf : Continuous f := continuous_iff_continuousAt.2 fun t => by
    refine (closed_nhds_basis (f t)).tendsto_right_iff.2 fun U hU => ?_
    obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 (h t hU.1)
    filter_upwards [hq] with s hs
    refine hU.2.mem_of_tendsto ((h s).comp (tendsto_id.prodMk tendsto_const_nhds)) ?_
    exact hp.mono fun n hn => hpq hn hs
  exact ⟨hf, fun t => (((hf.tendsto t).comp tendsto_snd).prodMk_nhds (h t)).mono_right
    (nhds_le_uniformity _)⟩

end Published2.BrokenTrajectory.Sanity
