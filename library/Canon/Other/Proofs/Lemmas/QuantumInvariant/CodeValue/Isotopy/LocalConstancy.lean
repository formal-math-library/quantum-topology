import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.Blocking
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.LayoutPlanar
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Isotopy.Stable

/-!
# The value is locally constant along families of curves

Near any member of a smooth family of families of disjoint curves, members transverse to fixed
curves have one value with them. No genericity is asked of the family.

## Main results

* `CodeValue.exists_nhds_isCurveValue_eq`: local constancy.
-/

noncomputable section

open Set Function Module Filter
open scoped Manifold ContDiff Topology

namespace Canon.CodeValue

universe u

/-- Disjoint arcs of circles can be moved by periods into one period of each circle, one after
another. -/
theorem exists_translations {K : Type*} {m' : ℕ} (i : K → Fin m') (l r : K → ℝ)
    (hlr : ∀ c, l c < r c ∧ r c < l c + 1)
    (hdis : ∀ c c', i c = i c' → c ≠ c' → ∀ t ∈ Icc (l c) (r c), ∀ z : ℤ,
      t + z ∉ Icc (l c') (r c')) :
    ∃ z : K → ℤ, (∀ k, ∃ u, ∀ c, i c = k → u ≤ l c + z c ∧ r c + z c ≤ u + 1) ∧
      ∀ c c', i c = i c' → c ≠ c' →
        (l c + z c < l c' + z c' ∧ r c + z c ≤ l c' + z c') ∨
          (l c' + z c' < l c + z c ∧ r c' + z c' ≤ l c + z c) := by
  classical
  let U : Fin m' → ℝ := fun k => if h : ∃ c, i c = k then l h.choose else 0
  have hU : ∀ c, ∃ c₀, i c₀ = i c ∧ U (i c) = l c₀ := fun c =>
    ⟨_, (⟨c, rfl⟩ : ∃ c', i c' = i c).choose_spec, dif_pos ⟨c, rfl⟩⟩
  refine ⟨fun c => -toIcoDiv one_pos (U (i c)) (l c), ?_⟩
  set z : K → ℤ := fun c => -toIcoDiv one_pos (U (i c)) (l c)
  have hl : ∀ c, l c + z c ∈ Ico (U (i c)) (U (i c) + 1) := fun c => by
    have := toIcoMod_mem_Ico (one_pos : (0 : ℝ) < 1) (U (i c)) (l c)
    simpa [toIcoMod, z, sub_eq_add_neg] using this
  have hr : ∀ c, r c + z c ≤ U (i c) + 1 := fun c => by
    obtain ⟨c₀, hc₀, hUc⟩ := hU c
    have h := hl c
    rw [hUc] at h ⊢
    by_cases hcc : c₀ = c
    · subst hcc
      obtain ⟨h₁, h₂⟩ := h
      have : z c₀ = 0 := int_eq_zero_of_abs_lt (abs_lt.2 ⟨by linarith, by linarith⟩)
      rw [this, Int.cast_zero]
      linarith [(hlr c₀).2]
    · by_contra hlt
      refine hdis c₀ c hc₀ hcc (l c₀) (left_mem_Icc.2 (hlr c₀).1.le) (1 - z c) ?_
      push_cast
      exact ⟨by linarith [h.2], by linarith [not_le.1 hlt]⟩
  refine ⟨fun k => ⟨U k, ?_⟩, fun c c' hcc hne => ?_⟩
  · rintro c rfl
    exact ⟨(hl c).1, hr c⟩
  · have key : ∀ d d', i d = i d' → d ≠ d' → l d + z d ≤ l d' + z d' →
        r d + z d < l d' + z d' := fun d d' h hne hle => not_le.1 fun hle' => by
      refine hdis d' d h.symm hne.symm (l d') (left_mem_Icc.2 (hlr d').1.le) (z d' - z d) ?_
      push_cast
      exact ⟨by linarith, by linarith⟩
    rcases le_total (l c + z c) (l c' + z c') with h | h
    · have := key c c' hcc hne h
      exact .inl ⟨by linarith [(hlr c).1], this.le⟩
    · have := key c' c hcc.symm hne.symm h
      exact .inr ⟨by linarith [(hlr c').1], this.le⟩

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {m m' : ℕ} {f : Fin m → ℝ × ℝ → F}

omit [IsManifold (𝓡 2) ∞ F] in
/-- An angle in two periods is the same in both. -/
theorem bandAngle_eq_of_mem {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) {c c' : ℝ} {x : F}
    (hx : x ∈ range e) (h : bandAngle e c x ∈ Ico c' (c' + 1)) :
    bandAngle e c' x = bandAngle e c x := by
  obtain ⟨q, rfl⟩ := hx
  rw [bandAngle_apply he] at h ⊢
  rw [bandAngle_apply he, toIcoMod_eq_iff]
  exact ⟨h, toIcoDiv one_pos c q.1, (toIcoMod_add_toIcoDiv_zsmul one_pos c q.1).symm⟩

omit [IsManifold (𝓡 2) ∞ F] in
/-- Moving the period by an integer moves the angle along. -/
theorem bandAngle_add_int {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) (c : ℝ) (z : ℤ) {x : F}
    (hx : x ∈ range e) : bandAngle e (c + z) x = bandAngle e c x + z := by
  obtain ⟨q, rfl⟩ := hx
  rw [bandAngle_apply he, bandAngle_apply he, toIcoMod_eq_iff]
  have h := toIcoMod_mem_Ico (one_pos : (0 : ℝ) < 1) c q.1
  refine ⟨⟨by linarith [h.1], by linarith [h.2]⟩, toIcoDiv one_pos c q.1 - z, ?_⟩
  rw [sub_zsmul]
  have := toIcoMod_add_toIcoDiv_zsmul (one_pos : (0 : ℝ) < 1) c q.1
  simp only [zsmul_eq_mul, mul_one] at this ⊢
  linarith

variable [T2Space F] [CompactSpace F] [ConnectedSpace F] {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P]
  {k : Type u} [Field k] {E : CodeValue k}

/-- Near a member of a smooth family, all members transverse to the cores of disjoint bands have
one value with them, the families containing cut systems. -/
theorem exists_nhds_isCurveValue_eq (o : ManifoldOrientation (𝓡 2) F)
    (hf : ∀ j, IsAnnularBand (𝓡 2) (f j))
    (hdisj : Pairwise fun j j' => Disjoint (range (f j)) (range (f j')))
    (B : P → Fin m' → SimpleClosedCurve (𝓡 2) F)
    (hB : ∀ i, ContMDiff 𝓘(ℝ, P × ℝ) (𝓡 2) ∞ fun z : P × ℝ => B z.1 i z.2) (p₀ : P)
    (hBd : ∀ p, Pairwise fun i i' => Disjoint (B p i).range (B p i').range)
    (hA : ContainsCutSystem fun j => (hf j).parallel 0) (hBc : ∀ p, ContainsCutSystem (B p)) :
    ∃ U ∈ 𝓝 p₀, ∀ p ∈ U, ∀ q ∈ U, (∀ i j, ((hf j).parallel 0).IsTransverse (B p i)) →
      (∀ i j, ((hf j).parallel 0).IsTransverse (B q i)) → ∀ z z' : k,
        IsCurveValue E o (fun j => (hf j).parallel 0) (B p) z →
        IsCurveValue E o (fun j => (hf j).parallel 0) (B q) z' → z = z' := by
  classical
  have hb := hBd p₀
  set C := ⋃ i, (B p₀ i).range
  set a := fun j => (hf j).parallel 0 with ha
  have hband : ∀ {j j' x}, x ∈ range (f j) → x ∈ range (f j') → j = j' := fun {j j' x} h h' =>
    by_contra fun hne => disjoint_left.1 (hdisj hne) h h'
  have hcore : ∀ {j x}, x ∈ (a j).range → x ∈ range (f j) := fun {j x} ⟨t, ht⟩ => ⟨(t, 0), ht⟩
  -- curves that fill a core
  let Wh : Fin m → Prop := fun j => (a j).range ⊆ C
  have hfill : ∀ j : {j // Wh j}, ∃ (i : Fin m') (u : ℝ → ℝ) (R : Bool),
      (∀ t, a j.1 (u t) = B p₀ i t) ∧ (a j.1).range = (B p₀ i).range ∧ Differentiable ℝ u ∧
      (∀ t, deriv u t ≠ 0 ∧ (R = true ↔ deriv u t < 0)) ∧
      ∀ t, u (t + 1) = u t + if R then -1 else 1 := by
    rintro ⟨j, hj⟩
    obtain ⟨i, hi⟩ := exists_subset_range_of_isPreconnected _ hb
      (isPreconnected_range (a j).contMDiff_toFun.continuous) (range_nonempty _) hj
    obtain ⟨w, -, hw, -, hwb, -⟩ := exists_reparam hi
    have heq : (a j).range = (B p₀ i).range := subset_antisymm hi fun x ⟨t, ht⟩ => by
      obtain ⟨s, rfl⟩ := hwb.2 t
      exact ⟨s, (hw s).symm.trans ht⟩
    obtain ⟨u, R, hu, hud, -, hus, -, -, hush⟩ := exists_reparam heq.ge
    exact ⟨i, u, R, hu, heq, hud, hus, hush⟩
  choose σ u R hu hueq hud husgn hush using hfill
  -- stable intervals on the others
  have hpieces := fun j : {j // ¬Wh j} => exists_stableIntervals (hf j.1) (B p₀) hb j.2
  choose cut S hS hSdis hScov using hpieces
  let K₁ := Σ j : {j // ¬Wh j}, {q : ℝ × ℝ // q ∈ S j}
  choose iK lK rK hK using fun c : K₁ => (hS c.1 c.2.1 c.2.2).2.2.2
  have hqI : ∀ c : K₁, cut c.1 ≤ c.2.1.1 ∧ c.2.1.1 < c.2.1.2 ∧ c.2.1.2 ≤ cut c.1 + 1 := fun c =>
    ⟨(hS c.1 c.2.1 c.2.2).1, (hS c.1 c.2.1 c.2.2).2.1, (hS c.1 c.2.1 c.2.2).2.2.1⟩
  obtain ⟨zK, hwin, hsep⟩ := exists_translations iK lK rK
    (fun c => ⟨(hK c).lt, (hK c).lt_add_one⟩) fun c c' hcc hne t ht z ht' => by
      have h₁ := (hK c).mem t ht
      have h₂ := (hK c').mem _ ht'
      rw [apply_add_int, ← hcc] at h₂
      obtain ⟨⟨j, hj⟩, q, hq⟩ := c
      obtain ⟨⟨j', hj'⟩, q', hq'⟩ := c'
      obtain rfl : j = j' := hband h₁.1 h₂.1
      have hne' : q ≠ q' := fun h => hne (by subst h; rfl)
      rcases hSdis ⟨j, hj⟩ q hq q' hq' hne' with h | h <;>
        linarith [h₁.2.1, h₁.2.2, h₂.2.1, h₂.2.2]
  set l : K₁ → ℝ := fun c => lK c + zK c
  set r : K₁ → ℝ := fun c => rK c + zK c
  have hT : ∀ c : K₁, IsStableInterval (f c.1.1) (cut c.1) C (B p₀ (iK c)) (l c) (r c)
      c.2.1.1 c.2.1.2 := fun c => (hK c).translate (zK c)
  -- the blocks
  let D : BlockData m' m ({j // Wh j} ⊕ K₁) :=
    { upperCircle := Sum.elim σ iK
      lowerCircle := Sum.elim (fun j => j.1) fun c => c.1.1
      upperRank := Sum.elim (fun _ => 0) l
      lowerRank := Sum.elim (fun _ => 0) fun c => c.2.1.1 }
  let w : {j // Wh j} ⊕ K₁ → ℤ := Sum.elim (fun _ => 0) fun c =>
    signOf (bandHeight (f c.1.1) (B p₀ (iK c) (r c))) -
      signOf (bandHeight (f c.1.1) (B p₀ (iK c) (l c)))
  suffices key : ∀ᶠ p in 𝓝 p₀, (∀ i j, (a j).IsTransverse (B p i)) →
      ∃ S : Intervals ({j // Wh j} ⊕ K₁), IsBlocking f (B p) D S ∧ ∀ c,
        signOf (bandHeight (f (D.lowerCircle c)) (B p (D.upperCircle c) (S.right c))) -
          signOf (bandHeight (f (D.lowerCircle c)) (B p (D.upperCircle c) (S.left c))) = w c by
    obtain ⟨U, hU, hUkey⟩ := eventually_iff_exists_mem.1 key
    refine ⟨U, hU, fun p hp q hq htp htq z z' hz hz' => ?_⟩
    obtain ⟨Sp, hSp, hwp⟩ := hUkey p hp htp
    obtain ⟨Sq, hSq, hwq⟩ := hUkey q hq htq
    obtain ⟨np, _, _, _, _, _, hcp, rfl⟩ := hz
    obtain ⟨nq, _, _, _, _, _, hcq, rfl⟩ := hz'
    obtain ⟨Lp, hLp, hvp⟩ := hcp.exists_isCurveLayout
    obtain ⟨Lq, hLq, hvq⟩ := hcq.exists_isCurveLayout
    obtain ⟨Lp', bp, hLp', hbp, hwtp⟩ := hSp.exists_isBlockLayout o hf htp hLp
    obtain ⟨Lq', bq, hLq', hbq, hwtq⟩ := hSq.exists_isBlockLayout o hf htq hLq
    rw [← hvp, ← hvq, show E.value Lp.code = _ from hLp.value_eq hLp',
      show E.value Lq.code = _ from hLq.value_eq hLq']
    have haD : Pairwise fun j j' => Disjoint (a j).range (a j').range := fun j j' hne =>
      disjoint_left.2 fun x hx hx' => hne (hband (hcore hx) (hcore hx'))
    refine hbp.value_eq_of_weight hbq (hLp'.isPlanarPair haD (hBd p) htp hA (hBc p))
      (hLq'.isPlanarPair haD (hBd q) htq hA (hBc q)) fun c => ?_
    have h₁ := hwtp c
    have h₂ := hwtq c
    rw [hwp] at h₁
    rw [hwq] at h₂
    linarith
  -- conditions near the member
  have hsmA : ∀ {i j c} {p : P} {t : ℝ}, B p i t ∈ range (f j) →
      bandAngle (f j) c (B p i t) ≠ c →
      ContDiffAt ℝ ∞ (fun w : P × ℝ => bandAngle (f j) c (B w.1 i w.2)) (p, t) :=
    fun {i j c p t} h h' => contDiffAt_bandAngle_comp (hf j) (hB i (p, t)) h h'
  have hsmH : ∀ {i j} {p : P} {t : ℝ}, B p i t ∈ range (f j) →
      ContDiffAt ℝ ∞ (fun w : P × ℝ => bandHeight (f j) (B w.1 i w.2)) (p, t) :=
    fun {i j p t} h => contDiffAt_bandHeight_comp (hf j) (hB i (p, t)) h
  have hevR : ∀ {i j} {p : P} {t : ℝ}, B p i t ∈ range (f j) →
      ∀ᶠ w : P × ℝ in 𝓝 (p, t), B w.1 i w.2 ∈ range (f j) := fun {i j p t} h =>
    (hB i).continuous.continuousAt.eventually ((hf j).isOpen_range.mem_nhds h)
  have E1 : ∀ᶠ p in 𝓝 p₀, ∀ c : K₁, ∀ t ∈ Icc (l c) (r c), B p (iK c) t ∈ range (f c.1.1) ∧
      bandAngle (f c.1.1) (cut c.1) (B p (iK c) t) ∈ Ioo c.2.1.1 c.2.1.2 := by
    refine eventually_all.2 fun c => isCompact_Icc.eventually_forall_of_forall_eventually
      fun t ht => ?_
    obtain ⟨h₁, h₂⟩ := (hT c).mem t ht
    exact (hevR h₁).and ((hsmA h₁ ((hqI c).1.trans_lt h₂.1).ne').continuousAt.eventually
      (isOpen_Ioo.mem_nhds h₂))
  have E2 : ∀ᶠ p in 𝓝 p₀, ∀ c : K₁,
      (∀ t ∈ Icc (l c) (r c),
        deriv (fun s => bandAngle (f c.1.1) (cut c.1) (B p (iK c) s)) t ≠ 0) ∨
      ∀ t ∈ Icc (l c) (r c), deriv (fun s => bandHeight (f c.1.1) (B p (iK c) s)) t ≠ 0 := by
    refine eventually_all.2 fun c => ?_
    rcases (hT c).deriv_ne_zero with h | h
    · refine (isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_).mono
        fun p hp => Or.inl hp
      obtain ⟨h₁, h₂⟩ := (hT c).mem t ht
      exact (continuousAt_deriv_snd (hsmA h₁ ((hqI c).1.trans_lt h₂.1).ne')).eventually_ne
        (h t ht)
    · refine (isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_).mono
        fun p hp => Or.inr hp
      exact (continuousAt_deriv_snd (hsmH ((hT c).mem t ht).1)).eventually_ne (h t ht)
  have E3 : ∀ᶠ p in 𝓝 p₀, ∀ c : K₁, ∀ t ∈ ({l c, r c} : Finset ℝ),
      bandHeight (f c.1.1) (B p (iK c) t) ≠ 0 ∧
        signOf (bandHeight (f c.1.1) (B p (iK c) t)) =
          signOf (bandHeight (f c.1.1) (B p₀ (iK c) t)) := by
    refine eventually_all.2 fun c =>
      (eventually_all_finite (Finset.finite_toSet _)).2 fun t ht => ?_
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at ht
    have hmem : t ∈ Icc (l c) (r c) ∧ bandHeight (f c.1.1) (B p₀ (iK c) t) ≠ 0 := by
      rcases ht with rfl | rfl
      · exact ⟨left_mem_Icc.2 (hT c).lt.le, (hT c).height_left⟩
      · exact ⟨right_mem_Icc.2 (hT c).lt.le, (hT c).height_right⟩
    have hc : ContinuousAt (fun p => bandHeight (f c.1.1) (B p (iK c) t)) p₀ :=
      (hsmH ((hT c).mem t hmem.1).1).continuousAt.comp
        (f := fun p : P => (p, t)) (continuous_id.prodMk continuous_const).continuousAt
    rcases hmem.2.lt_or_gt with h | h
    · exact (hc.eventually (gt_mem_nhds h)).mono fun p hp => ⟨hp.ne, by
        simp [signOf, hp.not_gt, h.not_gt]⟩
    · exact (hc.eventually (lt_mem_nhds h)).mono fun p hp => ⟨hp.ne', by simp [signOf, hp, h]⟩
  let ξ : {j // Wh j} → P → ℝ → ℝ := fun j p t =>
    bandAngle (f j.1) (u j t - 1 / 2) (B p (σ j) t)
  let d : {j // Wh j} → ℤ := fun j => if R j then -1 else 1
  have hu0 : ∀ j t, B p₀ (σ j) t = f j.1 (u j t, 0) := fun j t => (hu j t).symm
  have hξ0 : ∀ j t, ξ j p₀ t = u j t := fun j t => by
    simp only [ξ, hu0, bandAngle_apply (hf j.1)]
    rw [toIcoMod_eq_self]
    constructor <;> linarith
  have E4 : ∀ᶠ p in 𝓝 p₀, ∀ j : {j // Wh j}, ∀ t ∈ Icc (0 : ℝ) 1,
      B p (σ j) t ∈ range (f j.1) ∧ 0 < (d j : ℝ) * deriv (ξ j p) t := by
    refine eventually_all.2 fun j => isCompact_Icc.eventually_forall_of_forall_eventually
      fun t _ => ?_
    set c := u j t - 1 / 2
    have hr : B p₀ (σ j) t ∈ range (f j.1) := ⟨_, (hu0 j t).symm⟩
    have hct : bandAngle (f j.1) c (B p₀ (σ j) t) = u j t := hξ0 j t
    have hA := hsmA (c := c) hr (by rw [hct]; simp only [c]; intro h; linarith)
    have heq : ∀ᶠ w : P × ℝ in 𝓝 (p₀, t),
        ξ j w.1 w.2 = bandAngle (f j.1) c (B w.1 (σ j) w.2) := by
      have huc : ContinuousAt (fun w : P × ℝ => u j w.2) (p₀, t) :=
        ((hud j).continuous.comp continuous_snd).continuousAt
      filter_upwards [hevR hr, hA.continuousAt.eventually (isOpen_Ioo.mem_nhds
        (show bandAngle (f j.1) c (B p₀ (σ j) t) ∈ Ioo (u j t - 1 / 4) (u j t + 1 / 4) by
          rw [hct]; constructor <;> linarith)),
        huc.eventually (isOpen_Ioo.mem_nhds
          (show u j t ∈ Ioo (u j t - 1 / 4) (u j t + 1 / 4) by constructor <;> linarith))]
        with w hw hwA hwu
      exact bandAngle_eq_of_mem (hf j.1) hw
        ⟨by linarith [hwA.1, hwu.2], by linarith [hwA.2, hwu.1]⟩
    have hder : ∀ᶠ w : P × ℝ in 𝓝 (p₀, t), deriv (ξ j w.1) w.2 =
        deriv (fun s => bandAngle (f j.1) c (B w.1 (σ j) s)) w.2 := by
      filter_upwards [heq.eventually_nhds] with w hw
      exact Filter.EventuallyEq.deriv_eq
        ((Continuous.tendsto (continuous_const.prodMk continuous_id) w.2).eventually hw)
    have h0 : 0 < (d j : ℝ) * deriv (fun s => bandAngle (f j.1) c (B p₀ (σ j) s)) t := by
      rw [← hder.self_of_nhds, show ξ j p₀ = u j from funext (hξ0 j)]
      have := husgn j t
      rcases hR : R j <;> simp only [d, hR] at this ⊢
      · have h' : 0 ≤ deriv (u j) t := not_lt.1 fun h => by simp [h] at this
        simpa using h'.lt_of_ne this.1.symm
      · simpa using this.2.1 trivial
    refine (hevR hr).and ?_
    filter_upwards [hder, (continuousAt_const.mul (continuousAt_deriv_snd hA)).eventually
      (lt_mem_nhds h0)] with w hw hw'
    rw [hw]
    exact hw'
  let Cov : Fin m' → Fin m → ℝ → Prop := fun i j t =>
    (∃ h : Wh j, σ ⟨j, h⟩ = i) ∨
      ∃ c : K₁, iK c = i ∧ c.1.1 = j ∧ ∃ z : ℤ, t + z ∈ Ioo (l c) (r c)
  have E5 : ∀ᶠ p in 𝓝 p₀, ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, B p i t ∈ (a j).range → Cov i j t := by
    refine eventually_all.2 fun i => eventually_all.2 fun j =>
      isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    by_cases hin : B p₀ i t ∈ (a j).range
    · by_cases hj : Wh j
      · refine .of_forall fun w _ => .inl ⟨hj, by_contra fun hne => ?_⟩
        exact disjoint_left.1 (hb hne) (hueq ⟨j, hj⟩ ▸ hin) ⟨t, rfl⟩
      · obtain ⟨x, hx⟩ := hin
        obtain ⟨q, hq, z, hz⟩ := hScov ⟨j, hj⟩ x (mem_iUnion.2 ⟨i, t, hx.symm⟩)
        set c : K₁ := ⟨⟨j, hj⟩, q, hq⟩
        obtain ⟨t', ht', htx⟩ := (hT c).complete (x + z) (Ioo_subset_Icc_self hz) (by
          show f j (x + z, 0) ∈ C
          rw [(hf j).apply_add_int]
          exact mem_iUnion.2 ⟨i, t, hx.symm⟩)
        have htx' : B p₀ (iK c) t' = B p₀ i t := by
          rw [htx, show f c.1.1 (x + z, 0) = f j (x, 0) from (hf j).apply_add_int x 0 z]
          exact hx
        have hi : iK c = i :=
          by_contra fun hne => disjoint_left.1 (hb hne) ⟨t', htx'⟩ ⟨t, rfl⟩
        rw [hi] at htx'
        obtain ⟨z', hz'⟩ := (B p₀ i).injective_mod _ _ htx'.symm
        have hev : ∀ᶠ w : P × ℝ in 𝓝 (p₀, t), w.2 + z' ∈ Ioo (l c) (r c) :=
          (continuous_snd.add continuous_const).continuousAt.eventually
            (isOpen_Ioo.mem_nhds (show t + (z' : ℝ) ∈ _ from hz'.symm ▸ ht'))
        exact hev.mono fun w hw _ => .inr ⟨c, hi, rfl, z', hw⟩
    · have hout : ∀ᶠ w : P × ℝ in 𝓝 (p₀, t), B w.1 i w.2 ∈ (a j).rangeᶜ :=
        (hB i).continuous.continuousAt.eventually
          ((a j).isCompact_range.isClosed.isOpen_compl.mem_nhds (x := B p₀ i t) hin)
      exact hout.mono fun w hw h => absurd h hw
  filter_upwards [E1, E2, E3, E4, E5] with p hE1 hE2 hE3 hE4 hE5 htp
  -- a member near by: the filling curves
  have hper : ∀ (j : {j // Wh j}) (t : ℝ), B p (σ j) t ∈ range (f j.1) → ξ j p (t + 1) =
      ξ j p t + d j := fun j t ht => by
    simp only [ξ]
    rw [(B p (σ j)).periodic t, hush, ← bandAngle_add_int (hf j.1) _ _ ht]
    congr 1
    simp only [d]
    split_ifs <;> push_cast <;> ring
  have hfract : ∀ t : ℝ, Int.fract t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hW1 : ∀ (j : {j // Wh j}) (t : ℝ), B p (σ j) t ∈ range (f j.1) := fun j t => by
    rw [← Int.fract_add_floor t, apply_add_int]
    exact (hE4 j _ (hfract t)).1
  have hW2 : ∀ (j : {j // Wh j}) (t : ℝ), 0 < (d j : ℝ) * deriv (ξ j p) t := fun j => by
    have hshift : (fun s => ξ j p (s + 1)) = fun s => ξ j p s + d j :=
      funext fun s => hper j s (hW1 j s)
    have h1 : Periodic (deriv (ξ j p)) 1 := fun t => by
      rw [← deriv_comp_add_const, hshift, deriv_add_const]
    intro t
    have := (hE4 j _ (hfract t)).2
    rwa [Int.fract, show t - ⌊t⌋ = t - ⌊t⌋ • (1 : ℝ) by simp, h1.sub_zsmul_eq] at this
  have hW3 : ∀ j : {j // Wh j}, Differentiable ℝ (ξ j p) := fun j t =>
    differentiableAt_of_deriv_ne_zero fun h => by simpa [h] using hW2 j t
  have hst : ∀ j : {j // Wh j}, ∃ t, bandHeight (f j.1) (B p (σ j) t) ≠ 0 := fun j => by
    obtain ⟨t, ht, ht'⟩ := (Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).exists_notMem_finite
      (finite_crossings o (htp (σ j) j.1) 0 1)
    exact ⟨t, fun h0 => ht' ⟨Ioo_subset_Icc_self ht,
      (hf j.1).mem_range_parallel_iff.2 ⟨hW1 j t, h0⟩⟩⟩
  choose T hT₀ using hst
  let S : Intervals ({j // Wh j} ⊕ K₁) :=
    { left := Sum.elim T l
      right := Sum.elim (fun j => T j + 1) r
      low := Sum.elim (fun j => min (ξ j p (T j)) (ξ j p (T j + 1))) fun c => c.2.1.1
      high := Sum.elim (fun j => max (ξ j p (T j)) (ξ j p (T j + 1))) fun c => c.2.1.2
      lift := Sum.elim (fun j => ξ j p) fun c t => bandAngle (f c.1.1) (cut c.1) (B p (iK c) t) }
  have hmon : ∀ j : {j // Wh j}, StrictMono (ξ j p) ∨ StrictAnti (ξ j p) := fun j => by
    rcases hR : R j
    · refine .inl (strictMono_of_deriv_pos fun t => ?_)
      simpa [d, hR] using hW2 j t
    · refine .inr (strictAnti_of_deriv_neg fun t => ?_)
      simpa [d, hR] using hW2 j t
  -- no interval of another kind shares the circle of a filling curve
  have hσK : ∀ (j : {j // Wh j}) (c : K₁), iK c ≠ σ j := fun j c h => by
    have h₁ := ((hT c).mem _ (left_mem_Icc.2 (hT c).lt.le)).1
    rw [h] at h₁
    have h₂ := hband h₁ (hcore (hueq j ▸ ⟨_, rfl⟩ : B p₀ (σ j) (l c) ∈ (a j.1).range))
    exact c.1.2 (h₂ ▸ j.2)
  refine ⟨S, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro (j | c)
    · exact lt_add_one _
    · exact (hT c).lt
  · intro i
    by_cases hi : ∃ j, σ j = i
    · obtain ⟨j, rfl⟩ := hi
      refine ⟨T j, ?_⟩
      rintro (j' | c) hc
      · obtain rfl : j' = j := Subtype.ext (hband (hcore ⟨0, rfl⟩)
          (hcore (show a j'.1 0 ∈ (a j.1).range by
            rw [hueq j, ← show σ j' = σ j from hc, ← hueq j']; exact ⟨0, rfl⟩)))
        exact ⟨le_rfl, le_rfl⟩
      · exact absurd hc (hσK j c)
    · obtain ⟨w₀, hw₀⟩ := hwin i
      refine ⟨w₀, ?_⟩
      rintro (j' | c) hc
      · exact absurd ⟨j', hc⟩ hi
      · exact hw₀ c hc
  · intro j
    by_cases hj : Wh j
    · refine ⟨min (ξ ⟨j, hj⟩ p (T ⟨j, hj⟩)) (ξ ⟨j, hj⟩ p (T ⟨j, hj⟩ + 1)), ?_⟩
      rintro (⟨j', hj'⟩ | c) hc
      · obtain rfl : j' = j := hc
        refine ⟨le_rfl, ?_⟩
        show max _ _ ≤ min _ _ + 1
        rw [hper _ _ (hW1 _ _)]
        simp only [d]
        split_ifs <;> simp
      · obtain rfl : c.1.1 = j := hc
        exact absurd hj c.1.2
    · refine ⟨cut ⟨j, hj⟩, ?_⟩
      rintro (⟨j', hj'⟩ | c) hc
      · obtain rfl : j' = j := hc
        exact absurd hj' hj
      · obtain ⟨⟨j', hj'⟩, q, hq⟩ := c
        obtain rfl : j' = j := hc
        exact ⟨(hqI ⟨⟨j', hj'⟩, q, hq⟩).1, (hqI ⟨⟨j', hj'⟩, q, hq⟩).2.2⟩
  · rintro (j | c) (j' | c') hcc hne
    · refine absurd (congrArg Sum.inl (Subtype.ext (hband (hcore ⟨0, rfl⟩)
          (hcore (show a j.1 0 ∈ (a j'.1).range by
            rw [hueq j', ← show σ j = σ j' from hcc, ← hueq j]; exact ⟨0, rfl⟩))))) hne
    · exact absurd hcc.symm (hσK j c')
    · exact absurd hcc (hσK j' c)
    · exact hsep c c' hcc fun h => hne (congrArg _ h)
  · rintro (j | c) (j' | c') hcc hne
    · exact absurd (congrArg Sum.inl (Subtype.ext hcc)) hne
    · exact absurd (show Wh c'.1.1 from (show j.1 = c'.1.1 from hcc) ▸ j.2) c'.1.2
    · exact absurd (show Wh c.1.1 from (show c.1.1 = j'.1 from hcc) ▸ j'.2) c.1.2
    · obtain ⟨⟨j, hj⟩, q, hq⟩ := c
      obtain ⟨⟨j', hj'⟩, q', hq'⟩ := c'
      obtain rfl : j = j' := hcc
      have hne' : q ≠ q' := fun h => hne (by subst h; rfl)
      have h₁ := (hqI ⟨⟨j, hj⟩, q, hq⟩).2.1
      have h₂ := (hqI ⟨⟨j, hj'⟩, q', hq'⟩).2.1
      rcases hSdis ⟨j, hj⟩ q hq q' hq' hne' with h | h
      · exact .inl ⟨show q.1 < q'.1 by linarith, h⟩
      · exact .inr ⟨show q'.1 < q.1 by linarith, h⟩
  · rintro (j | c) t ht
    · exact apply_bandAngle_bandHeight (hf j.1) _ (hW1 j t)
    · exact apply_bandAngle_bandHeight (hf c.1.1) _ (hE1 c t ht).1
  · rintro (j | c) t ht
    · exact hW3 j t
    · obtain ⟨h₁, h₂⟩ := hE1 c t (Ioo_subset_Icc_self ht)
      exact (contDiffAt_bandAngle_comp (hf c.1.1) ((B p (iK c)).contMDiff_toFun t) h₁
        ((hqI c).1.trans_lt h₂.1).ne').differentiableAt (by simp)
  · rintro (j | c) t ht h0
    · have htI : t ∈ Ioo (T j) (T j + 1) :=
        ⟨ht.1.lt_of_ne fun h => hT₀ j (by rw [show T j = t from h]; exact h0),
          ht.2.lt_of_ne fun h => hT₀ j (by
            rw [← (B p (σ j)).periodic (T j), ← show t = T j + 1 from h]; exact h0)⟩
      refine ⟨htI, ?_⟩
      rcases hmon j with hm | hm
      · exact ⟨(min_le_left _ _).trans_lt (hm htI.1), (hm htI.2).trans_le (le_max_right _ _)⟩
      · exact ⟨(min_le_right _ _).trans_lt (hm htI.2), (hm htI.1).trans_le (le_max_left _ _)⟩
    · exact ⟨⟨ht.1.lt_of_ne fun h => (hE3 c (l c) (by simp)).1 (by
          rw [show l c = t from h]; exact h0),
        ht.2.lt_of_ne fun h => (hE3 c (r c) (by simp)).1 (by
          rw [← show t = r c from h]; exact h0)⟩, (hE1 c t ht).2⟩
  · rintro (j | c)
    · exact (hmon j).elim (fun h => .inl (h.strictMonoOn _)) fun h =>
        .inr (.inl (h.strictAntiOn _))
    · rcases hE2 c with h | h
      · exact (strictMonoOn_or_strictAntiOn_of_deriv_ne_zero h).elim .inl (.inr ∘ .inl)
      · exact .inr (.inr fun s hs t ht =>
          injOn_of_deriv_ne_zero h hs.1 ht.1 (hs.2.trans ht.2.symm))
  · intro i j s t hst
    have hfr : B p i (Int.fract t) ∈ (a j).range := by
      refine ⟨s, ?_⟩
      rw [← apply_add_int (B p i) (Int.fract t) ⌊t⌋, Int.fract_add_floor]
      exact hst.symm
    rcases hE5 i j _ (hfract t) hfr with ⟨hj, hi⟩ | ⟨c, hi, hj, z, hz⟩
    · refine ⟨.inl ⟨j, hj⟩, hi, rfl, ⌈T ⟨j, hj⟩ - t⌉, ?_⟩
      show _ ∈ Icc (T ⟨j, hj⟩) (T ⟨j, hj⟩ + 1)
      constructor <;> linarith [Int.le_ceil (T ⟨j, hj⟩ - t), Int.ceil_lt_add_one (T ⟨j, hj⟩ - t)]
    · refine ⟨.inr c, hi, hj, z - ⌊t⌋, Ioo_subset_Icc_self ?_⟩
      show t + ((z - ⌊t⌋ : ℤ) : ℝ) ∈ Ioo (l c) (r c)
      rw [Int.fract] at hz
      push_cast
      rwa [show t + ((z : ℝ) - ⌊t⌋) = t - ⌊t⌋ + z by ring]
  · rintro (j | c)
    · show signOf _ - signOf _ = 0
      rw [show S.right (.inl j) = T j + 1 from rfl, show S.left (.inl j) = T j from rfl,
        (B p (D.upperCircle (.inl j))).periodic]
      exact sub_self _
    · show signOf _ - signOf _ = _
      simp only [S, D, w, Sum.elim_inr]
      rw [(hE3 c (r c) (by simp)).2, (hE3 c (l c) (by simp)).2]

end Canon.CodeValue

end
