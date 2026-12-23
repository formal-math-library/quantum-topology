import Canon.Other.Proofs.Lemmas.Skein.Positivity.Patch

/-!
# Taut diagrams have neither null chains nor singular bigons

A null chain of a diagram is cut off by a turn at its crossing, and the two sides of a singular
bigon are exchanged by two bypasses. In both cases the curves keep their values, so the diagram
deforms to the new one, which has fewer crossings.

## Main results

* `Canon.MarkedSurface.CurveDiagram.IsTaut.hasNoNullSegment`;
* `Canon.MarkedSurface.CurveDiagram.IsTaut.not_hasSingularBigon`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.CurveDiagram

variable {S : MarkedSurface} {D : CurveDiagram S}

/-- A taut diagram deforms to no diagram whose crossings are some of its own but not all. -/
lemma IsTaut.false_of_deforms (hT : D.IsTaut) {D' : CurveDiagram S} (h : D.Deforms D')
    {x : S.carrier} (hx : x ∈ D.crossingPoints)
    (hsub : D'.crossingPoints ⊆ D.crossingPoints \ {x}) : False :=
  ((ncard_le_ncard hsub (D.finite_crossingPoints.subset sdiff_subset)).trans_lt
    (ncard_sdiff_singleton_lt_of_mem hx D.finite_crossingPoints)).not_ge (hT.2 D' h)

/-- A curve of a diagram has its own value, seen from some base point. -/
lemma exists_hasSameValue_curve (D : CurveDiagram S) (k : Fin D.numCurves) :
    ∃ x₀, D.HasSameValue x₀ k (D.curve k) (D.curve k) := by
  have hne : (innerDomain (D.isArc k)).Nonempty :=
    ⟨1 / 2, by cases D.isArc k <;> norm_num [innerDomain]⟩
  obtain ⟨x₀, hx₀⟩ := D.exists_runsIn (isPreconnected_innerDomain _) hne subset_rfl
  exact ⟨x₀, hasSameValue_refl hx₀⟩

/-- **A taut diagram has no null segment.** -/
theorem IsTaut.hasNoNullSegment (hT : D.IsTaut) : D.HasNoNullSegment := by
  classical
  intro i s t hst hts hs ht hn
  obtain ⟨x₀, hr, hcl, hv⟩ := id hn
  have hsI : s ∈ uIcc s t := left_mem_uIcc
  have hrun : RunsIn x₀ (D.curve i) (innerDomain (D.isArc i)) :=
    D.runsIn_curve (isPreconnected_innerDomain _) subset_rfl hs (hr.2 s hsI).2
  rcases hts.eq_or_lt with rfl | hts
  · -- a null loop
    have hA : D.isArc i = false := by
      by_contra hA
      rw [Bool.not_eq_false] at hA
      rw [hA] at hs ht
      linarith [hs.1, ht.2]
    have hu : RunsIn x₀ (D.curve i) univ := by rwa [hA] at hrun
    have hper := D.isTransverse.periodic hA
    have hc := isConj_segmentValue_period hu hper s
    rw [hv, isConj_one_left] at hc
    exact hT.1 i hA ((isNullSegment_iff (hu.mono (subset_univ _))
      (by simpa using (hper 0).symm)).2 hc)
  -- the crossing of a null chain
  have hne : ¬(i = i ∧ ∃ z : ℤ, t = s + z) := fun ⟨_, z, hz⟩ => by
    have h1 : (z : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have h2 : ((0 : ℤ) : ℝ) < z := by push_cast; linarith
    rw [Int.cast_lt] at h1 h2
    omega
  obtain ⟨φ, m, ρ, W, -⟩ := D.exists_strandWindow hs ht hcl hne (univ_mem (f := 𝓝 (D.curve i s)))
  set δ := min (ρ / 8) ((1 - (t - s)) / 4)
  have hδ : 0 < δ := lt_min (by linarith [W.radius_pos]) (by linarith)
  have hδρ : 4 * δ < ρ := by linarith [min_le_left (ρ / 8) ((1 - (t - s)) / 4), W.radius_pos]
  have hlen : t - s + 2 * δ < 1 := by linarith [min_le_right (ρ / 8) ((1 - (t - s)) / 4)]
  obtain ⟨q, hq, hlo, hhi, hval⟩ := exists_short_bypass W hδ hδρ hst
  set lo := s - δ with hlo'
  set hi := t + δ with hhi'
  set B := D.isArc i with hB
  have hlh : lo < hi := by linarith
  have hlo₁ : lo ∈ innerDomain B := W.mem_left _ (by rw [abs_lt]; constructor <;> linarith)
  have hhi₁ : hi ∈ innerDomain B := W.mem_right _ (by rw [abs_lt]; constructor <;> linarith)
  have hin : Icc lo hi ⊆ innerDomain B :=
    (isPreconnected_innerDomain _).ordConnected.out hlo₁ hhi₁
  have hlen' : hi ≤ lo + 1 := by linarith
  -- the value is kept
  obtain ⟨hrq, hvq⟩ := hval x₀ (by convert (hr.2 s hsI).2 using 2; exact W.apply_zero)
  have hf := D.isCurveLike_curve i
  have hIcc : ∀ {p}, p ∈ Icc lo hi → p ∈ Icc lo hi := id
  have hm := fun p r u (hp : p ∈ Icc lo hi) (hr' : r ∈ Icc lo hi) (hu : u ∈ Icc lo hi) =>
    segmentValue_mul hp hr' hu (hrun.mono hin)
  have hsI' : s ∈ Icc lo hi := ⟨by linarith, by linarith⟩
  have htI : t ∈ Icc lo hi := ⟨by linarith, by linarith⟩
  have hveq : segmentValue x₀ q lo hi = segmentValue x₀ (D.curve i) lo hi := by
    rw [hvq, ← hm lo s hi (left_mem_Icc.2 hlh.le) hsI' (right_mem_Icc.2 hlh.le),
      ← hm s t hi hsI' htI (right_mem_Icc.2 hlh.le), hv, one_mul]
  have hsame := HasSameValue.patch hf hq hlen' hin hlo hhi hlh hrun hrq hveq
  set g := replacePiece B lo hi (D.curve i) q
  set c : Fin D.numCurves → ℝ → S.carrier := update D.curve i g with hc
  have hlike : ∀ k, D.IsCurveLike k (c k) := fun k => by
    by_cases hk : k = i
    · subst hk; rw [hc, update_self]; exact hf.patch hq hlen' hin hlo hhi
    · rw [hc, update_of_ne hk]; exact D.isCurveLike_curve k
  let A : Bool → Fin D.numCurves → ℝ → Prop := fun w k r =>
    bif w then k = i ∧ (r ∈ Ioo lo s ∨ r ∈ Ioo t hi) else k = i → OffPiece B lo hi r
  let src : Fin D.numCurves → ℝ → Bool → Prop := fun k u w =>
    bif w then k = i ∧ ∃ z, IsShift B z ∧ u + (z : ℤ) ∈ Ioo lo hi
    else k = i → OffPiece B lo hi u
  have hout : ∀ k, ∀ u ∈ innerDomain (D.isArc k), src k u false →
      D.RunsAlong k u (c k) u := fun k u hu hsrc => by
    by_cases hk : k = i
    · subst hk
      rw [hc, update_self]
      exact (runsAlong_self hu).congr (patch_eventuallyEq_off hf hlen' hlo hhi (hsrc rfl))
    · rw [hc, update_of_ne hk]
      exact runsAlong_self hu
  have hsrc : ∀ k u, src k u false ∨ src k u true := fun k u => by
    by_cases hk : k = i
    · rcases offPiece_or_exists B lo hi u with h | h
      exacts [.inl fun _ => h, .inr ⟨hk, h⟩]
    · exact .inl fun h => absurd h hk
  obtain ⟨hc', hcross⟩ := D.exists_diagram_of_sources (c := c) (fun k => (hlike k).periodic)
    (fun k => (hlike k).contMDiffOn) (fun k => (hlike k).velocity_ne_zero)
    (fun k => (hlike k).end_eq) (fun k => (hlike k).mem_freePoints) A
    (fun w => bif w then φ '' {w | w m < 0 ∧ 0 < w (1 - m)} else ∅) src
    (fun k u hu => by
      rcases hsrc k u with h | ⟨hk, z, hz, hm'⟩
      · exact ⟨false, h, .inl ⟨k, u, h, hout k u hu h⟩⟩
      subst hk
      refine ⟨true, ⟨rfl, z, hz, hm'⟩, ?_⟩
      have e : c k u = q (u + z) := by rw [hc, update_self]; exact replacePiece_of_mem hlen' hz hm'
      rcases hq.cases _ hm' with ⟨l, r, hA, hr'⟩ | ⟨hC, ho⟩
      · exact .inl ⟨l, r, hA, by rw [hc, update_self]; exact runsAlong_patch hq hlen' hz hm' hr'⟩
      · exact .inr (by rw [e]; exact ⟨hC, ho⟩))
    (fun w k l u hu v hv' h₁ h₂ he hne' => by
      cases w
      · exact ⟨k, u, l, v, h₁, h₂, hout k u hu h₁, hout l v hv' h₂, hne'⟩
      obtain ⟨rfl, z, hz, hm₁⟩ := h₁
      obtain ⟨rfl, z', hz', hm₂⟩ := h₂
      simp only [hc, update_self, g] at he ⊢
      rw [replacePiece_of_mem hlen' hz hm₁, replacePiece_of_mem hlen' hz' hm₂] at he
      obtain ⟨p, r, p', r', hA, hA', hp, hp', hne''⟩ := hq.separated _ hm₁ _ hm₂
        (fun e => hne' ⟨rfl, z - z', by push_cast; linarith⟩) he
      exact ⟨p, r, p', r', hA, hA', runsAlong_patch hq hlen' hz hm₁ hp,
        runsAlong_patch hq hlen' hz' hm₂ hp', hne''⟩)
    (fun w w' hww k r hr₁ r' hr₂ hA hA' z hz => by
      cases w <;> cases w'
      · exact hww rfl
      · obtain ⟨rfl, h⟩ := hA'
        refine hA rfl z (isShift_of_mem_innerDomain hr₁ (hz ▸ hr₂)) (hz ▸ ?_)
        rcases h with h | h <;> constructor <;> linarith [h.1, h.2]
      · obtain ⟨rfl, h⟩ := hA
        have e : r' + ((-z : ℤ) : ℝ) = r := by push_cast; linarith
        refine hA' rfl (-z) (isShift_of_mem_innerDomain hr₂ (e ▸ hr₁)) (e ▸ ?_)
        rcases h with h | h <;> constructor <;> linarith [h.1, h.2]
      · exact hww rfl)
    (fun w w' hww => by cases w <;> cases w' <;> simp_all)
  refine hT.false_of_deforms (Deforms.of_hasSameValue hc' fun k => ?_)
    ⟨i, i, s, hs, t, ht, rfl, hcl.symm, hne⟩ fun y hy => ⟨(hcross hy).1, fun hy' => ?_⟩
  · by_cases hk : k = i
    · subst hk; exact ⟨x₀, by rw [hc, update_self]; exact hsame⟩
    · rw [hc, update_of_ne hk]; exact D.exists_hasSameValue_curve k
  · obtain ⟨-, w, k, r, hA, hr', he⟩ := hcross hy
    rw [mem_singleton_iff.1 hy'] at he
    obtain ⟨z, hz⟩ := W.eq_of_apply_eq_zero (innerDomain_subset _ hr') (he.trans W.apply_zero.symm)
    have hk : k = i := hz.elim And.left And.left
    subst hk
    cases w
    · rcases hz with ⟨-, h⟩ | ⟨-, h⟩
      · exact hA rfl z (isShift_of_mem_innerDomain hr' (h ▸ hs)) (h ▸ ⟨by linarith, by linarith⟩)
      · exact hA rfl z (isShift_of_mem_innerDomain hr' (h ▸ ht)) (h ▸ ⟨by linarith, by linarith⟩)
    · obtain ⟨-, hr''⟩ := hA
      rcases hz with ⟨-, h⟩ | ⟨-, h⟩ <;>
        obtain rfl := eq_zero_of_add_eq h.symm (by
          rw [abs_lt]; rcases hr'' with e | e <;> constructor <;> linarith [e.1, e.2]) <;>
        simp only [Int.cast_zero, add_zero] at h <;>
        rcases hr'' with e | e <;> linarith [e.1, e.2]

/-- Parameters in two intervals of one curve, none a translate of one of the other, have room
around them. -/
private lemma exists_room {a b c d : ℝ} (h₁ : a ≤ b) (h₂ : c ≤ d)
    (h : ∀ r ∈ Icc a b, ∀ r' ∈ Icc c d, ∀ z : ℤ, r' ≠ r + z) :
    ∃ η > 0, ∀ δ ≤ η, ∀ r ∈ Icc (a - δ) (b + δ), ∀ r' ∈ Icc (c - δ) (d + δ),
      ∀ z : ℤ, r' ≠ r + z := by
  set N := ⌊c - b⌋
  have hl : (N : ℝ) < c - b := lt_of_le_of_ne (Int.floor_le _) fun e => by
    refine h b (right_mem_Icc.2 h₁) c (left_mem_Icc.2 h₂) N ?_
    linarith
  have hu : d - a < N + 1 := by
    by_contra hu
    rw [not_lt] at hu
    -- the integer after the floor is a difference of the two intervals
    have hN : c - b < N + 1 := Int.lt_floor_add_one _
    rcases le_or_gt ((N : ℝ) + 1) (d - b) with h3 | h3
    · exact h b (right_mem_Icc.2 h₁) (b + ((N : ℝ) + 1)) ⟨by linarith, by linarith⟩ (N + 1)
        (by push_cast; ring)
    · exact h (d - ((N : ℝ) + 1)) ⟨by linarith, by linarith⟩ d (right_mem_Icc.2 h₂) (N + 1)
        (by push_cast; ring)
  refine ⟨min (c - b - N) (N + 1 - (d - a)) / 3,
    div_pos (lt_min (by linarith) (by linarith)) (by norm_num), fun δ hδ r hr r' hr' z hz => ?_⟩
  have h4 := min_le_left (c - b - N) (N + 1 - (d - a))
  have h5 := min_le_right (c - b - N) (N + 1 - (d - a))
  have h1 : (N : ℝ) < z := by linarith [hr.1, hr.2, hr'.1, hr'.2]
  have h2 : (z : ℝ) < ((N + 1 : ℤ) : ℝ) := by push_cast; linarith [hr.1, hr.2, hr'.1, hr'.2]
  rw [Int.cast_lt] at h1 h2
  omega

/-- Two bypasses, one from each side of a bigon to the other, give fewer crossings. -/
private lemma IsTaut.false_of_bigon (hT : D.IsTaut) {i j : Fin D.numCurves} {a b c d : ℝ}
    (hab : a < b) (hab₁ : |b - a| < 1) (hcd₁ : |d - c| < 1)
    (hI : uIcc a b ⊆ innerDomain (D.isArc i)) (hJ : uIcc c d ⊆ innerDomain (D.isArc j))
    (hP : D.curve i a = D.curve j c) (hQ : D.curve i b = D.curve j d)
    (hPQ : D.curve i a ≠ D.curve i b)
    (hdisj : i = j → ∀ r ∈ uIcc a b, ∀ r' ∈ uIcc c d, ∀ z : ℤ, r' ≠ r + z)
    {x₀ : S.freePoints} (hri : RunsIn x₀ (D.curve i) (uIcc a b))
    (hrj : RunsIn x₀ (D.curve j) (uIcc c d))
    (hv : segmentValue x₀ (D.curve i) a b = segmentValue x₀ (D.curve j) c d) : False := by
  classical
  have hcd : c ≠ d := fun e => hPQ (hP.trans (by rw [e, ← hQ]))
  have hne₁ : ¬(i = j ∧ ∃ z : ℤ, c = a + z) := fun ⟨e, z, hz⟩ =>
    hdisj e a left_mem_uIcc c left_mem_uIcc z hz
  have hne₂ : ¬(i = j ∧ ∃ z : ℤ, d = b + z) := fun ⟨e, z, hz⟩ =>
    hdisj e b right_mem_uIcc d right_mem_uIcc z hz
  obtain ⟨U, V, hU, hV, hUP, hVQ, hUV⟩ := t2_separation hPQ
  obtain ⟨φ, m, ρ, W, hWU⟩ := D.exists_strandWindow (hI left_mem_uIcc) (hJ left_mem_uIcc) hP hne₁
    (hU.mem_nhds hUP)
  obtain ⟨φ', m', ρ', W', hWV⟩ := D.exists_strandWindow (hI right_mem_uIcc) (hJ right_mem_uIcc) hQ
    hne₂ (hV.mem_nhds hVQ)
  have hdis : Disjoint (range φ) (range φ') := hUV.mono hWU hWV
  -- the room
  set c' := min c d with hc'
  set d' := max c d with hd'
  have hcd' : c' < d' := min_lt_max.2 hcd
  have hu₁ : uIcc a b = Icc a b := uIcc_of_le hab.le
  have hu₂ : uIcc c d = Icc c' d' := rfl
  have hl₂ : |d - c| = d' - c' := (max_sub_min_eq_abs c d).symm
  obtain ⟨η, hη, hroom⟩ : ∃ η > 0, i = j → ∀ δ ≤ η, ∀ r ∈ Icc (a - δ) (b + δ),
      ∀ r' ∈ Icc (c' - δ) (d' + δ), ∀ z : ℤ, r' ≠ r + z := by
    by_cases e : i = j
    · obtain ⟨η, hη, h⟩ := exists_room hab.le hcd'.le (hu₁ ▸ hu₂ ▸ hdisj e)
      exact ⟨η, hη, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h e⟩
  rw [abs_of_pos (sub_pos.2 hab)] at hab₁
  rw [hl₂] at hcd₁
  obtain ⟨δ, hδ, hδη, hρ₁, hρ₂, hL₁, hL₂, hl₁, hl₃⟩ : ∃ δ > 0, δ ≤ η ∧ 4 * δ < ρ ∧ 4 * δ < ρ' ∧
      8 * δ ≤ b - a ∧ 8 * δ ≤ d' - c' ∧ b - a + 2 * δ < 1 ∧ d' - c' + 2 * δ < 1 := by
    have hev : ∀ {k r : ℝ}, 0 < r → ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ * k < r := fun hr =>
      nhdsWithin_le_nhds ((continuous_id.mul continuous_const).continuousAt.eventually_lt
        continuousAt_const (by simpa using hr))
    obtain ⟨δ, h0, h1, h2, h3, h4, h5, h6, h7⟩ := ((eventually_mem_nhdsWithin :
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi (0 : ℝ)).and ((hev (k := 1) hη).and
        ((hev (k := 4) W.radius_pos).and ((hev (k := 4) W'.radius_pos).and
          ((hev (k := 8) (sub_pos.2 hab)).and ((hev (k := 8) (sub_pos.2 hcd')).and
            ((hev (k := 2) (sub_pos.2 hab₁)).and (hev (k := 2) (sub_pos.2 hcd₁))))))))).exists
    exact ⟨δ, h0, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩
  have hroom' := fun e => hroom e δ hδη
  set I₁ := Ioo (a - δ) (b + δ) with hI₁
  set I₂ := Ioo (c' - δ) (d' + δ) with hI₂
  have harm₁ : ∀ r, (r ∈ Ioo (a - δ) a ∨ r ∈ Ioo b (b + δ)) → r ∈ Icc (a - δ) (b + δ) :=
    fun r h => by rcases h with h | h <;> constructor <;> linarith [h.1, h.2]
  have harm₂ : ∀ r, (r ∈ Ioo (c' - δ) c' ∨ r ∈ Ioo d' (d' + δ)) → r ∈ Icc (c' - δ) (d' + δ) :=
    fun r h => by rcases h with h | h <;> constructor <;> linarith [h.1, h.2]
  -- the bypass of the first side
  obtain ⟨e, he, hd⟩ : ∃ e : ℝ, e ^ 2 = 1 ∧
      (e = 1 ∧ c' = c ∧ d' = d ∨ e = -1 ∧ c' = d ∧ d' = c) := by
    rcases lt_or_gt_of_ne hcd with h | h
    · exact ⟨1, by norm_num, .inl ⟨rfl, min_eq_left h.le, max_eq_right h.le⟩⟩
    · exact ⟨-1, by norm_num, .inr ⟨rfl, min_eq_right h.le, max_eq_left h.le⟩⟩
  obtain ⟨q₁, hq₁, hlo₁, hhi₁, hval₁⟩ := exists_side_bypass W W' hdis hδ hρ₁ hρ₂ hab hl₁ he
    (L := d' - c') (by rcases hd with ⟨rfl, e₁, e₂⟩ | ⟨rfl, e₁, e₂⟩ <;> rw [e₁, e₂] <;> ring)
    hL₂ hcd₁ hJ (fun e r hr r' hr' z => hroom' e r (harm₁ r hr) r'
      (by rw [hu₂] at hr'; constructor <;> linarith [hr'.1, hr'.2]) z)
  set C₁ := φ '' {w | w m < 0 ∧ 0 < e * w (1 - m)} ∪ φ' '' {w | e * w (1 - m') < 0 ∧ 0 < w m'}
  -- the bypass of the second side
  have hsep₂ : j = i → ∀ r, (r ∈ Ioo (c' - δ) c' ∨ r ∈ Ioo d' (d' + δ)) → ∀ r' ∈ Icc a b,
      ∀ z : ℤ, r' ≠ r + z := fun e r hr r' hr' z hz =>
    hroom' e.symm r' ⟨by linarith [hr'.1], by linarith [hr'.2]⟩ r (harm₂ r hr) (-z)
      (by push_cast; linarith)
  obtain ⟨q₂, C₂, hq₂, hlo₂, hhi₂, hC₁₂, hval₂⟩ : ∃ q₂ C₂,
      D.IsTrack (fun k r => k = j ∧ (r ∈ Ioo (c' - δ) c' ∨ r ∈ Ioo d' (d' + δ)) ∨
        k = i ∧ r ∈ Ioo a b) C₂ q₂ (c' - δ) (d' + δ) ∧
      q₂ =ᶠ[𝓝 (c' - δ)] D.curve j ∧ q₂ =ᶠ[𝓝 (d' + δ)] D.curve j ∧ Disjoint C₁ C₂ ∧
      ∀ x₀ : S.freePoints, RunsIn x₀ (D.curve i) (uIcc a b) → RunsIn x₀ (D.curve j) (uIcc c d) →
        segmentValue x₀ (D.curve i) a b = segmentValue x₀ (D.curve j) c d →
        RunsIn x₀ q₂ (Icc (c' - δ) (d' + δ)) ∧ segmentValue x₀ q₂ (c' - δ) (d' + δ) =
          segmentValue x₀ (D.curve j) (c' - δ) c' * segmentValue x₀ (D.curve j) c' d' *
            segmentValue x₀ (D.curve j) d' (d' + δ) := by
    have hex : ∀ {p : EuclideanSpace ℝ (Fin 2) → S.carrier}, Function.Injective p →
        ∀ {s t : Set (EuclideanSpace ℝ (Fin 2))}, (∀ w ∈ s, w ∈ t → False) →
          Disjoint (p '' s) (p '' t) := fun hp _ _ h =>
      (disjoint_image_iff hp).2 (disjoint_left.2 h)
    have hranges : ∀ {s t : Set (EuclideanSpace ℝ (Fin 2))}, Disjoint (φ '' s) (φ' '' t) :=
      fun {_ _} => hdis.mono (image_subset_range _ _) (image_subset_range _ _)
    rcases hd with ⟨rfl, e₁, e₂⟩ | ⟨rfl, e₁, e₂⟩
    · rw [e₁, e₂] at hl₃ hsep₂ ⊢
      obtain ⟨q, hq, h1, h2, h3⟩ := exists_side_bypass W.symm W'.symm hdis hδ hρ₁ hρ₂
        (by rw [e₁, e₂] at hcd'; exact hcd') hl₃ (e := 1) (L := b - a) (by norm_num) (by ring)
        hL₁ hab₁ hI (fun e r hr r' hr' z => hsep₂ e r hr r' (hu₁ ▸ hr') z)
      rw [uIoo_of_lt hab] at hq
      simp only [sub_sub_cancel, one_mul] at hq
      refine ⟨q, _, hq, h1, h2, ?_, fun x₀ hri hrj hv => ?_⟩
      · simp only [C₁, one_mul, disjoint_union_left, disjoint_union_right]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> first
          | exact hranges
          | exact hranges.symm
          | exact hex W.isPlanarWindow.2.1 fun w ⟨h, h'⟩ ⟨h₁, h₁'⟩ => by linarith
          | exact hex W'.isPlanarWindow.2.1 fun w ⟨h, h'⟩ ⟨h₁, h₁'⟩ => by linarith
      · obtain ⟨hr, hv'⟩ := h3 x₀ hri
        exact ⟨hr, by rw [hv', hv]⟩
    · rw [e₁, e₂] at hl₃ hsep₂ ⊢
      obtain ⟨q, hq, h1, h2, h3⟩ := exists_side_bypass W'.symm W.symm hdis.symm hδ hρ₂ hρ₁
        (by rw [e₁, e₂] at hcd'; exact hcd') hl₃ (e := -1) (L := b - a) (by norm_num) (by ring)
        hL₁ hab₁ (uIcc_comm a b ▸ hI)
        (fun e r hr r' hr' z => hsep₂ e r hr r' (by rwa [uIcc_comm, hu₁] at hr') z)
      rw [uIoo_comm, uIoo_of_lt hab] at hq
      simp only [sub_sub_cancel, neg_one_mul, Left.neg_neg_iff, Left.neg_pos_iff] at hq
      refine ⟨q, _, hq, h1, h2, ?_, fun x₀ hri hrj hv => ?_⟩
      · simp only [C₁, neg_one_mul, Left.neg_neg_iff, Left.neg_pos_iff, disjoint_union_left,
          disjoint_union_right]
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> first
          | exact hranges
          | exact hranges.symm
          | exact hex W.isPlanarWindow.2.1 fun w ⟨h, h'⟩ ⟨h₁, h₁'⟩ => by linarith
          | exact hex W'.isPlanarWindow.2.1 fun w ⟨h, h'⟩ ⟨h₁, h₁'⟩ => by linarith
      · obtain ⟨hr, hv'⟩ := h3 x₀ (uIcc_comm a b ▸ hri)
        refine ⟨hr, ?_⟩
        rw [hv', segmentValue_swap hri, hv, ← segmentValue_swap hrj]
  -- the new curves
  have hlen₁ : b + δ ≤ a - δ + 1 := by linarith
  have hlen₂ : d' + δ ≤ c' - δ + 1 := by linarith
  have hin₁ : Icc (a - δ) (b + δ) ⊆ innerDomain (D.isArc i) :=
    (isPreconnected_innerDomain _).ordConnected.out
      (W.mem_left _ (by rw [abs_lt]; constructor <;> linarith))
      (W'.mem_left _ (by rw [abs_lt]; constructor <;> linarith))
  have hin₂ : Icc (c' - δ) (d' + δ) ⊆ innerDomain (D.isArc j) := by
    have h1 : ∀ r, |r - c| < 2 * ρ ∨ |r - d| < 2 * ρ' → r ∈ innerDomain (D.isArc j) :=
      fun r hr => hr.elim (W.mem_right r) (W'.mem_right r)
    refine (isPreconnected_innerDomain _).ordConnected.out (h1 _ ?_) (h1 _ ?_) <;>
      rcases hd with ⟨-, e₁, e₂⟩ | ⟨-, e₁, e₂⟩ <;> rw [e₁, e₂] at * <;>
      simp only [abs_lt] <;>
      first
        | exact .inl ⟨by linarith, by linarith⟩
        | exact .inr ⟨by linarith, by linarith⟩
  set g₁ := replacePiece (D.isArc i) (a - δ) (b + δ) (D.curve i) q₁
  set c₁ : Fin D.numCurves → ℝ → S.carrier := update D.curve i g₁ with hc₁
  have hlike₁ : ∀ k, D.IsCurveLike k (c₁ k) := fun k => by
    by_cases hk : k = i
    · subst hk; rw [hc₁, update_self]
      exact (D.isCurveLike_curve k).patch hq₁ hlen₁ hin₁ hlo₁ hhi₁
    · rw [hc₁, update_of_ne hk]; exact D.isCurveLike_curve k
  have hoff₁ : ∀ k u, (k = i → OffPiece (D.isArc i) (a - δ) (b + δ) u) →
      c₁ k =ᶠ[𝓝 u] D.curve k := fun k u h => by
    by_cases hk : k = i
    · subst hk; rw [hc₁, update_self]
      exact patch_eventuallyEq_off (D.isCurveLike_curve k) hlen₁ hlo₁ hhi₁ (h rfl)
    · rw [hc₁, update_of_ne hk]
  have hoffI₂ : ∀ u ∈ Icc (c' - δ) (d' + δ), ∀ k, k = j → k = i →
      OffPiece (D.isArc i) (a - δ) (b + δ) u := fun u hu k hkj hki z _ hm =>
    hroom' (hki.symm.trans hkj) _ (Ioo_subset_Icc_self hm) u hu (-z) (by push_cast; ring)
  have hlo₂' : q₂ =ᶠ[𝓝 (c' - δ)] c₁ j := hlo₂.trans (hoff₁ j _ fun h =>
    hoffI₂ _ (left_mem_Icc.2 (by linarith)) j rfl h).symm
  have hhi₂' : q₂ =ᶠ[𝓝 (d' + δ)] c₁ j := hhi₂.trans (hoff₁ j _ fun h =>
    hoffI₂ _ (right_mem_Icc.2 (by linarith)) j rfl h).symm
  set g₂ := replacePiece (D.isArc j) (c' - δ) (d' + δ) (c₁ j) q₂
  set c₂ : Fin D.numCurves → ℝ → S.carrier := update c₁ j g₂ with hc₂
  have hlike₂ : ∀ k, D.IsCurveLike k (c₂ k) := fun k => by
    by_cases hk : k = j
    · subst hk; rw [hc₂, update_self]
      exact (hlike₁ k).patch hq₂ hlen₂ hin₂ hlo₂' hhi₂'
    · rw [hc₂, update_of_ne hk]; exact hlike₁ k
  -- where the new curves run
  let src : Fin D.numCurves → ℝ → Option Bool → Prop := fun k u w => match w with
    | none => (k = i → OffPiece (D.isArc i) (a - δ) (b + δ) u) ∧
        (k = j → OffPiece (D.isArc j) (c' - δ) (d' + δ) u)
    | some true => k = i ∧ ∃ z, IsShift (D.isArc i) z ∧ u + (z : ℤ) ∈ I₁
    | some false => k = j ∧ ∃ z, IsShift (D.isArc j) z ∧ u + (z : ℤ) ∈ I₂
  let A : Option Bool → Fin D.numCurves → ℝ → Prop := fun w k r => match w with
    | none => src k r none
    | some true => k = i ∧ (r ∈ Ioo (a - δ) a ∨ r ∈ Ioo b (b + δ)) ∨ k = j ∧ r ∈ uIoo c d
    | some false => k = j ∧ (r ∈ Ioo (c' - δ) c' ∨ r ∈ Ioo d' (d' + δ)) ∨ k = i ∧ r ∈ Ioo a b
  have hnone : ∀ k, ∀ u ∈ innerDomain (D.isArc k), src k u none →
      D.RunsAlong k u (c₂ k) u := fun k u hu h => by
    by_cases hk : k = j
    · subst hk; rw [hc₂, update_self]
      exact (runsAlong_self hu).congr ((patch_eventuallyEq_off (hlike₁ k) hlen₂ hlo₂' hhi₂'
        (h.2 rfl)).trans (hoff₁ k u h.1))
    · rw [hc₂, update_of_ne hk]
      exact (runsAlong_self hu).congr (hoff₁ k u h.1)
  have hev₁ : ∀ {u : ℝ} {z : ℤ}, u ∈ innerDomain (D.isArc i) → IsShift (D.isArc i) z →
      u + z ∈ I₁ → c₂ i =ᶠ[𝓝 u] g₁ := fun {u z} _ hz hm => by
    by_cases hk : i = j
    · have h2 : c₂ i = g₂ := by rw [hc₂, hk, update_self]
      have h1 : c₁ j = g₁ := by rw [hc₁, ← hk, update_self]
      rw [h2, ← h1]
      refine patch_eventuallyEq_off (hlike₁ j) hlen₂ hlo₂' hhi₂' fun z' _ hm' => ?_
      exact hroom' hk _ (Ioo_subset_Icc_self hm) _ (Ioo_subset_Icc_self hm') (z' - z)
        (by push_cast; ring)
    · rw [hc₂, update_of_ne hk, hc₁, update_self]
  have halong₁ : ∀ {u : ℝ} {z : ℤ} {l : Fin D.numCurves} {r : ℝ}, u ∈ innerDomain (D.isArc i) →
      IsShift (D.isArc i) z → u + z ∈ I₁ → D.RunsAlong l r q₁ (u + z) →
      D.RunsAlong l r (c₂ i) u := fun hu hz hm hr =>
    (runsAlong_patch hq₁ hlen₁ hz hm hr).congr (hev₁ hu hz hm)
  have hpt₁ : ∀ {u : ℝ} {z : ℤ}, u ∈ innerDomain (D.isArc i) → IsShift (D.isArc i) z →
      u + z ∈ I₁ → c₂ i u = q₁ (u + z) := fun hu hz hm =>
    (hev₁ hu hz hm).eq_of_nhds.trans (replacePiece_of_mem hlen₁ hz hm)
  have halong₂ : ∀ {u : ℝ} {z : ℤ} {l : Fin D.numCurves} {r : ℝ},
      IsShift (D.isArc j) z → u + z ∈ I₂ → D.RunsAlong l r q₂ (u + z) →
      D.RunsAlong l r (c₂ j) u := fun hz hm hr => by
    rw [hc₂, update_self]; exact runsAlong_patch hq₂ hlen₂ hz hm hr
  have hpt₂ : ∀ {u : ℝ} {z : ℤ}, IsShift (D.isArc j) z → u + z ∈ I₂ →
      c₂ j u = q₂ (u + z) := fun hz hm => by
    rw [hc₂, update_self]; exact replacePiece_of_mem hlen₂ hz hm
  have hA₁ : ∀ {k r}, A (some true) k r →
      k = i ∧ r ∈ I₁ ∧ r ∉ Icc a b ∨ k = j ∧ r ∈ Ioo c' d' := by
    rintro k r (⟨hk, hr⟩ | ⟨hk, hr⟩)
    · refine .inl ⟨hk, ?_, fun h => ?_⟩ <;> rcases hr with hr | hr
      all_goals first
        | exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
        | linarith [hr.1, hr.2, h.1, h.2]
    · exact .inr ⟨hk, hr⟩
  have hA₂ : ∀ {k r}, A (some false) k r →
      k = j ∧ r ∈ I₂ ∧ r ∉ Icc c' d' ∨ k = i ∧ r ∈ Ioo a b := by
    rintro k r (⟨hk, hr⟩ | ⟨hk, hr⟩)
    · refine .inl ⟨hk, ?_, fun h => ?_⟩ <;> rcases hr with hr | hr
      all_goals first
        | exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
        | linarith [hr.1, hr.2, h.1, h.2]
    · exact .inr ⟨hk, hr⟩
  have hnone₁₂ : ∀ {k : Fin D.numCurves} {r r' : ℝ} {z : ℤ} {w : Bool},
      r ∈ innerDomain (D.isArc k) → r' ∈ innerDomain (D.isArc k) →
      A none k r → A (some w) k r' → r' ≠ r + z := by
    intro k r r' z w hr hr' h h' hz
    have hsh := isShift_of_mem_innerDomain hr (hz ▸ hr')
    cases w
    · rcases hA₂ h' with ⟨rfl, hm, -⟩ | ⟨rfl, hm⟩
      · exact h.2 rfl z hsh (hz ▸ hm)
      · exact h.1 rfl z hsh (hz ▸ ⟨by linarith [hm.1], by linarith [hm.2]⟩)
    · rcases hA₁ h' with ⟨rfl, hm, -⟩ | ⟨rfl, hm⟩
      · exact h.1 rfl z hsh (hz ▸ hm)
      · exact h.2 rfl z hsh (hz ▸ ⟨by linarith [hm.1], by linarith [hm.2]⟩)
  have h₁₂ : ∀ {k : Fin D.numCurves} {r r' : ℝ} {z : ℤ},
      A (some true) k r → A (some false) k r' → r' ≠ r + z := by
    intro k r r' z h h' hz
    rcases hA₁ h with ⟨hk, hm, hn⟩ | ⟨hk, hm⟩ <;> rcases hA₂ h' with ⟨hk', hm', hn'⟩ | ⟨hk', hm'⟩
    · exact hroom' (hk.symm.trans hk') r (Ioo_subset_Icc_self hm) r' (Ioo_subset_Icc_self hm') z hz
    · obtain rfl := eq_zero_of_add_eq hz
        (by rw [abs_lt]; constructor <;> linarith [hm.1, hm.2, hm'.1, hm'.2])
      exact hn (by simp only [Int.cast_zero, add_zero] at hz; exact hz ▸ Ioo_subset_Icc_self hm')
    · obtain rfl := eq_zero_of_add_eq hz
        (by rw [abs_lt]; constructor <;> linarith [hm.1, hm.2, hm'.1, hm'.2])
      exact hn' (by simp only [Int.cast_zero, add_zero] at hz; exact hz ▸ Ioo_subset_Icc_self hm)
    · exact hroom' (hk'.symm.trans hk) r' ⟨by linarith [hm'.1], by linarith [hm'.2]⟩ r
        ⟨by linarith [hm.1], by linarith [hm.2]⟩ (-z) (by push_cast; linarith)
  obtain ⟨hc', hcross⟩ := D.exists_diagram_of_sources (c := c₂) (fun k => (hlike₂ k).periodic)
    (fun k => (hlike₂ k).contMDiffOn) (fun k => (hlike₂ k).velocity_ne_zero)
    (fun k => (hlike₂ k).end_eq) (fun k => (hlike₂ k).mem_freePoints) A
    (fun w => match w with | none => ∅ | some true => C₁ | some false => C₂) src
    (fun k u hu => by
      by_cases h₂ : src k u (some false)
      · obtain ⟨rfl, z, hz, hm⟩ := id h₂
        refine ⟨some false, h₂, ?_⟩
        rcases hq₂.cases _ hm with ⟨l, r, hA, hr⟩ | ⟨hC, ho⟩
        · exact .inl ⟨l, r, hA, halong₂ hz hm hr⟩
        · exact .inr (by rw [hpt₂ hz hm]; exact ⟨hC, ho⟩)
      by_cases h₁ : src k u (some true)
      · obtain ⟨rfl, z, hz, hm⟩ := id h₁
        refine ⟨some true, h₁, ?_⟩
        rcases hq₁.cases _ hm with ⟨l, r, hA, hr⟩ | ⟨hC, ho⟩
        · exact .inl ⟨l, r, hA, halong₁ hu hz hm hr⟩
        · exact .inr (by rw [hpt₁ hu hz hm]; exact ⟨hC, ho⟩)
      have h : src k u none :=
        ⟨fun hk z hz hm => h₁ ⟨hk, z, hz, hm⟩, fun hk z hz hm => h₂ ⟨hk, z, hz, hm⟩⟩
      exact ⟨none, h, .inl ⟨k, u, h, hnone k u hu h⟩⟩)
    (fun w k l u hu v hv' h₁ h₂ he hne' => by
      match w with
      | none => exact ⟨k, u, l, v, h₁, h₂, hnone k u hu h₁, hnone l v hv' h₂, hne'⟩
      | some true =>
        obtain ⟨rfl, z, hz, hm₁⟩ := h₁
        obtain ⟨rfl, z', hz', hm₂⟩ := h₂
        rw [hpt₁ hu hz hm₁, hpt₁ hv' hz' hm₂] at he
        obtain ⟨p, r, p', r', hA, hA', hp, hp', hne''⟩ := hq₁.separated _ hm₁ _ hm₂
          (fun e => hne' ⟨rfl, z - z', by push_cast; linarith⟩) he
        exact ⟨p, r, p', r', hA, hA', halong₁ hu hz hm₁ hp, halong₁ hv' hz' hm₂ hp', hne''⟩
      | some false =>
        obtain ⟨rfl, z, hz, hm₁⟩ := h₁
        obtain ⟨rfl, z', hz', hm₂⟩ := h₂
        rw [hpt₂ hz hm₁, hpt₂ hz' hm₂] at he
        obtain ⟨p, r, p', r', hA, hA', hp, hp', hne''⟩ := hq₂.separated _ hm₁ _ hm₂
          (fun e => hne' ⟨rfl, z - z', by push_cast; linarith⟩) he
        exact ⟨p, r, p', r', hA, hA', halong₂ hz hm₁ hp, halong₂ hz' hm₂ hp', hne''⟩)
    (fun w w' hww k r hr r' hr' hA hA' z hz => by
      match w, w' with
      | none, none => exact hww rfl
      | none, some w' => exact hnone₁₂ hr hr' hA hA' hz
      | some w, none => exact hnone₁₂ (z := -z) hr' hr hA' hA (by push_cast; linarith)
      | some true, some false => exact h₁₂ hA hA' hz
      | some false, some true => exact h₁₂ (z := -z) hA' hA (by push_cast; linarith)
      | some true, some true => exact hww rfl
      | some false, some false => exact hww rfl)
    (fun w w' hww => by
      match w, w' with
      | none, _ => exact disjoint_bot_left
      | some _, none => exact disjoint_bot_right
      | some true, some false => exact hC₁₂
      | some false, some true => exact hC₁₂.symm
      | some true, some true => exact absurd rfl hww
      | some false, some false => exact absurd rfl hww)
  -- the values are kept
  have hrunI : RunsIn x₀ (D.curve i) (innerDomain (D.isArc i)) :=
    D.runsIn_curve (isPreconnected_innerDomain _) subset_rfl (hI left_mem_uIcc)
      (hri.2 a left_mem_uIcc).2
  have hrunJ : RunsIn x₀ (D.curve j) (innerDomain (D.isArc j)) :=
    D.runsIn_curve (isPreconnected_innerDomain _) subset_rfl (hJ left_mem_uIcc)
      (hrj.2 c left_mem_uIcc).2
  obtain ⟨hrq₁, hvq₁⟩ := hval₁ x₀ hrj
  obtain ⟨hrq₂, hvq₂⟩ := hval₂ x₀ hri hrj hv
  have hm₃ : ∀ {k : Fin D.numCurves} {p p' r' r : ℝ},
      RunsIn x₀ (D.curve k) (innerDomain (D.isArc k)) → Icc p r ⊆ innerDomain (D.isArc k) →
      p' ∈ Icc p r → r' ∈ Icc p r →
      segmentValue x₀ (D.curve k) p p' * segmentValue x₀ (D.curve k) p' r' *
        segmentValue x₀ (D.curve k) r' r = segmentValue x₀ (D.curve k) p r :=
    fun {k p p' r' r} hr hs hp' hr' => by
    have hpr : p ≤ r := hp'.1.trans hp'.2
    rw [mul_assoc, segmentValue_mul hp' hr' (right_mem_Icc.2 hpr) (hr.mono hs),
      segmentValue_mul (left_mem_Icc.2 hpr) hp' (right_mem_Icc.2 hpr) (hr.mono hs)]
  have hs₁ : D.HasSameValue x₀ i (D.curve i) g₁ :=
    HasSameValue.patch (D.isCurveLike_curve i) hq₁ hlen₁ hin₁ hlo₁ hhi₁ (by linarith) hrunI hrq₁
      (by rw [hvq₁, ← hv, hm₃ hrunI hin₁ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩])
  have hs₁' : D.HasSameValue x₀ j (D.curve j) (c₁ j) := by
    by_cases hk : j = i
    · subst hk; rw [hc₁, update_self]; exact hs₁
    · rw [hc₁, update_of_ne hk]; exact hasSameValue_refl hrunJ
  have hsub₂ : uIcc (c' - δ) (d' + δ) = Icc (c' - δ) (d' + δ) := uIcc_of_le (by linarith)
  have hs₂ : D.HasSameValue x₀ j (c₁ j) g₂ := by
    refine HasSameValue.patch (hlike₁ j) hq₂ hlen₂ hin₂ hlo₂' hhi₂' (by linarith) hs₁'.2.1 hrq₂ ?_
    rw [hvq₂, hm₃ hrunJ hin₂ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩,
      segmentValue_congr (g := c₁ j) (hsub₂ ▸ hrunJ.mono hin₂) fun t ht =>
        (hoff₁ j t fun h => hoffI₂ t (hsub₂ ▸ ht) j rfl h).eq_of_nhds.symm]
  refine hT.false_of_deforms (Deforms.of_hasSameValue hc' fun k => ?_)
    ⟨i, j, a, hI left_mem_uIcc, c, hJ left_mem_uIcc, rfl, hP.symm, hne₁⟩
    fun y hy => ⟨(hcross hy).1, fun hy' => ?_⟩
  · by_cases hk : k = j
    · subst hk; exact ⟨x₀, by rw [hc₂, update_self]; exact hs₁'.trans hs₂⟩
    by_cases hk' : k = i
    · subst hk'; exact ⟨x₀, by rw [hc₂, update_of_ne hk, hc₁, update_self]; exact hs₁⟩
    · rw [hc₂, update_of_ne hk, hc₁, update_of_ne hk']; exact D.exists_hasSameValue_curve k
  · obtain ⟨-, w, k, r, hA, hr', he'⟩ := hcross hy
    rw [mem_singleton_iff.1 hy'] at he'
    obtain ⟨z, hz⟩ := W.eq_of_apply_eq_zero (innerDomain_subset _ hr')
      (he'.trans W.apply_zero.symm)
    have hc_mem : c ∈ Icc c' d' := hu₂ ▸ left_mem_uIcc
    match w with
    | none =>
      rcases hz with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact hA.1 rfl z (isShift_of_mem_innerDomain hr' (h ▸ hI left_mem_uIcc))
          (h ▸ ⟨by linarith, by linarith⟩)
      · exact hA.2 rfl z (isShift_of_mem_innerDomain hr' (h ▸ hJ left_mem_uIcc))
          (h ▸ ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩)
    | some true =>
      rcases hA₁ hA with ⟨rfl, hm, hn⟩ | ⟨rfl, hm⟩ <;> rcases hz with ⟨hk, h⟩ | ⟨hk, h⟩
      · obtain rfl := eq_zero_of_add_eq h.symm
          (by rw [abs_lt]; constructor <;> linarith [hm.1, hm.2])
        exact hn (by simp only [Int.cast_zero, add_zero] at h; constructor <;> linarith)
      · exact hroom' hk r (Ioo_subset_Icc_self hm) c
          ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩ z h.symm
      · exact hroom' hk.symm a ⟨by linarith, by linarith⟩ r
          ⟨by linarith [hm.1], by linarith [hm.2]⟩ (-z) (by push_cast; linarith)
      · obtain rfl := eq_zero_of_add_eq h.symm
          (by rw [abs_lt]; constructor <;> linarith [hm.1, hm.2, hc_mem.1, hc_mem.2])
        simp only [Int.cast_zero, add_zero] at h
        rcases hd with ⟨-, e₁, -⟩ | ⟨-, -, e₂⟩ <;> linarith [hm.1, hm.2]
    | some false =>
      rcases hA₂ hA with ⟨rfl, hm, hn⟩ | ⟨rfl, hm⟩ <;> rcases hz with ⟨hk, h⟩ | ⟨hk, h⟩
      · exact hroom' hk.symm a ⟨by linarith, by linarith⟩ r (Ioo_subset_Icc_self hm) (-z)
          (by push_cast; linarith)
      · obtain rfl := eq_zero_of_add_eq h.symm
          (by rw [abs_lt]; constructor <;> linarith [hm.1, hm.2, hc_mem.1, hc_mem.2])
        exact hn (by simp only [Int.cast_zero, add_zero] at h; exact h ▸ hc_mem)
      · obtain rfl := eq_zero_of_add_eq h.symm
          (by rw [abs_lt]; constructor <;> linarith [hm.1, hm.2])
        simp only [Int.cast_zero, add_zero] at h
        linarith [hm.1]
      · exact hroom' hk r ⟨by linarith [hm.1], by linarith [hm.2]⟩ c
          ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩ z h.symm

/-- **A taut diagram has no singular bigon.** -/
theorem IsTaut.not_hasSingularBigon (hT : D.IsTaut) : ¬D.HasSingularBigon := by
  rintro ⟨i, j, a, b, c, d, h1, h2, h3, h4, h5, h6, h7, h8, x₀, h9, h10, h11⟩
  rcases lt_trichotomy a b with h | h | h
  · exact hT.false_of_bigon h h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  · exact h7 (by rw [h])
  · exact hT.false_of_bigon h (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
      (uIcc_comm a b ▸ h3) (uIcc_comm c d ▸ h4) h6 h5 h7.symm
      (uIcc_comm a b ▸ uIcc_comm c d ▸ h8) (uIcc_comm a b ▸ h9) (uIcc_comm c d ▸ h10)
      (by rw [segmentValue_swap h9, segmentValue_swap h10, h11])

end Canon.MarkedSurface.CurveDiagram
