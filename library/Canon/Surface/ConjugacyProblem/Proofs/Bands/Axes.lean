/-
The band sums between two consecutive crossings of a curve with a multicurve.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Bands.Loop

/-!
# The band sums of an arc

An arc of a curve between crossings with `c` and `d`, disjoint or equal, gives either one band
sum of the two lines through its lifted ends or, when `c = d` and it returns to the same side,
the two band sums with the arcs of `c`.  The same side is shown by a connected set off the first
line which holds points of both lifted ends, the second pulled back.

## Main results

* `NormalSurfaces.Conjugacy.exists_axes`
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Topology Interval

namespace NormalSurfaces.Conjugacy

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] {E : Type}
  [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → F}

omit [T2Space F] [CompactSpace F] [IsManifold (𝓡 2) ∞ F] in
/-- Lifts of a band along two lifts of its core, the second moved by the transformation of that
lift. -/
theorem exists_lineBands (hp : IsCoveringMap p) {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    {c : SimpleClosedCurve (𝓡 2) F} (hc : ∀ t, e (t, 0) = c t) {L₁ L₂ : C(ℝ, E)}
    (hL₁ : ∀ t, p (L₁ t) = c t) (hL₂ : ∀ t, p (L₂ t) = c t) {h₂ : deckTransformations p}
    (hh₂ : ∀ t, L₂ (t + 1) = h₂ • L₂ t) (x₁ : ℝ) :
    ∃ (B₁ B₂ : C(ℝ × ℝ, E)) (k : deckTransformations p), (∀ q, p (B₁ q) = e q) ∧
      (∀ t, B₁ (t, 0) = L₁ t) ∧ (∀ t, k • L₁ t = L₂ t) ∧ (∀ q, B₂ q = k • B₁ q) ∧
      (∀ q, p (B₂ q) = e q) ∧ (∀ t, B₂ (t, 0) = L₂ t) ∧
      ∀ t r, B₂ (t + 1, r) = h₂ • B₂ (t, r) := by
  obtain ⟨B₁, ⟨hB0, hB⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨e, he.contMDiff.continuous⟩ (x₁, (0 : ℝ)) (L₁ x₁) (by rw [hL₁]; exact (hc x₁).symm)
  have hB₁ : ∀ q, p (B₁ q) = e q := congrFun hB
  have hB₁L : ∀ t, B₁ (t, 0) = L₁ t := congrFun (hp.eq_of_comp_eq
    (g₁ := fun t : ℝ => B₁ (t, (0 : ℝ))) (g₂ := L₁) (by fun_prop) L₁.continuous
    (funext fun t => by
      show p (B₁ (t, 0)) = p (L₁ t)
      rw [hB₁, hL₁, hc]) x₁ hB0)
  obtain ⟨k, hk0⟩ := exists_deckTransformation_apply_eq hp
    (show p (L₂ 0) = p (L₁ 0) by rw [hL₁, hL₂])
  have hk : ∀ t, k • L₁ t = L₂ t := congrFun (hp.eq_of_comp_eq
    (k.1.continuous.comp L₁.continuous) L₂.continuous (funext fun t => by
      show p (k • L₁ t) = p (L₂ t)
      rw [show p (k • L₁ t) = p (L₁ t) from k.2 _, hL₁, hL₂]) 0 hk0)
  let B₂ : C(ℝ × ℝ, E) := ⟨fun q => k • B₁ q, k.1.continuous.comp B₁.continuous⟩
  have hB₂ : ∀ q, p (B₂ q) = e q := fun q => (k.2 _).trans (hB₁ q)
  have hB₂L : ∀ t, B₂ (t, 0) = L₂ t := fun t => by
    show k • B₁ (t, 0) = _
    rw [hB₁L, hk]
  have hB₂per : ∀ t r, B₂ (t + 1, r) = h₂ • B₂ (t, r) := fun t r => congrFun (hp.eq_of_comp_eq
    (g₁ := fun q : ℝ × ℝ => B₂ (q.1 + 1, q.2)) (g₂ := fun q => h₂ • B₂ q) (by fun_prop)
    (h₂.1.continuous.comp B₂.continuous) (funext fun q => by
      show p (B₂ (q.1 + 1, q.2)) = p (h₂ • B₂ q)
      rw [show p (h₂ • B₂ q) = p (B₂ q) from h₂.2 _, hB₂, hB₂, he.periodic]) (0, (0 : ℝ)) (by
      show B₂ (0 + 1, 0) = h₂ • B₂ (0, 0)
      rw [hB₂L, hB₂L, hh₂])) (t, r)
  exact ⟨B₁, B₂, k, hB₁, hB₁L, hk, fun q => rfl, hB₂, hB₂L, hB₂per⟩

omit [CompactSpace F] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- Near the core a parallel is transverse to a curve and misses a compact piece of it off the
core. -/
theorem eventually_parallel_avoids (o : ManifoldOrientation (𝓡 2) F) {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) {c η : SimpleClosedCurve (𝓡 2) F} (hc : ∀ t, e (t, 0) = c t)
    (htc' : (he.parallel 0).IsTransverse η) {u v δ : ℝ} (hδ : 0 < δ)
    (hfree : ∀ t ∈ Icc u v, η t ∉ c.range) :
    ∀ᶠ r in 𝓝 (0 : ℝ), (he.parallel r).IsTransverse η ∧ |r| < δ ∧
      ∀ q ∈ Icc u v ×ˢ Icc (0 : ℝ) 1, η q.1 ≠ e (q.2, r) := by
  have hmid : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ q ∈ Icc u v ×ˢ Icc (0 : ℝ) 1,
      η q.1 ≠ e (q.2, r) := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun q hq => ?_
    have hη : η q.1 ∉ c.range := hfree _ hq.1
    have hcont : Continuous fun z : ℝ × ℝ × ℝ => (η z.2.1, e (z.2.2, z.1)) :=
      (η.contMDiff_toFun.continuous.comp (by fun_prop)).prodMk
        (he.contMDiff.continuous.comp (by fun_prop))
    exact (hcont.continuousAt (x := ((0 : ℝ), q))).eventually_mem
      (isClosed_diagonal.isOpen_compl.mem_nhds
      (show (η q.1, e (q.2, (0 : ℝ))) ∉ diagonal F from fun h =>
        hη ⟨q.2, (hc q.2).symm.trans (show η q.1 = e (q.2, 0) from h).symm⟩))
  exact ((he.eventually_ncard_eq o htc').and ((eventually_abs_sub_lt (0 : ℝ) hδ).and hmid)).mono
    fun r h => ⟨h.1.1, by simpa using h.2.1, h.2.2⟩

omit [T2Space F] [CompactSpace F] [IsManifold (𝓡 2) ∞ F] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] in
/-- The lift of a side of a band is connected and misses the lift of the core. -/
theorem isPreconnected_disjoint_bandSide {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    {c : SimpleClosedCurve (𝓡 2) F} (hc : ∀ t, e (t, 0) = c t) {B : C(ℝ × ℝ, E)}
    (hB : ∀ q, p (B q) = e q) {L₁ : C(ℝ, E)} (hL₁ : ∀ t, p (L₁ t) = c t) (σ : ℝ) :
    IsPreconnected (B '' (univ ×ˢ {r | 0 < σ * r})) ∧
      Disjoint (B '' (univ ×ˢ {r | 0 < σ * r})) (range L₁) := by
  refine ⟨?_, ?_⟩
  · exact (convex_univ.prod (convex_Ioi (0 : ℝ) |>.linear_preimage
      (LinearMap.mul ℝ ℝ σ))).isPreconnected.image _ B.continuous.continuousOn
  · refine disjoint_left.2 ?_
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩ ⟨t, ht⟩
    have h1 : e (t, 0) = e q := by rw [hc, ← hL₁, ht, hB]
    have h2 : 0 = q.2 := (he.injective_mod _ _ h1).1
    exact (lt_irrefl (0 : ℝ)) (by simpa [← h2] using (show 0 < σ * q.2 from hq))

/-- The band sums of one curve along an arc which leaves it to a side and returns to one. -/
theorem exists_axes_self (o : ManifoldOrientation (𝓡 2) F) (hp : IsCoveringMap p)
    {c η : SimpleClosedCurve (𝓡 2) F} (htc : η.IsTransverse c) {Y L₁ L₂ : C(ℝ, E)}
    (hY : ∀ t, p (Y t) = η t) (hL₁ : ∀ t, p (L₁ t) = c t) (hL₂ : ∀ t, p (L₂ t) = c t)
    {h₁ h₂ : deckTransformations p} (hh₁ : ∀ t, L₁ (t + 1) = h₁ • L₁ t)
    (hh₂ : ∀ t, L₂ (t + 1) = h₂ • L₂ t) {a b x₁ x₂ : ℝ} (hx : |x₂ - x₁| < 1) (hab : a < b)
    (hba : b ≤ a + 1) (ha : Y a = L₁ x₁) (hb : Y b = L₂ x₂)
    (hfree : ∀ t ∈ Ioo a b, η t ∉ c.range) :
    (∃ κ₁ κ₂ : ℤ, (κ₁ = 1 ∨ κ₁ = -1) ∧ (κ₂ = 1 ∨ κ₂ = -1) ∧
      HasCurve p (h₁ ^ κ₁ * h₂ ^ κ₂)) ∨
    ∃ (k : deckTransformations p) (n : ℤ), (n = 1 ∨ n = -1) ∧ (∀ t, k • L₁ t = L₂ t) ∧
      HasCurve p k ∧ HasCurve p (h₂ ^ n * k) ∧
        ∃ (H : Set E) (v v' : ℝ), IsPreconnected H ∧ Disjoint H (range L₁) ∧ v ∈ Ioo a b ∧
          v' ∈ Ioo a b ∧ Y v ∈ H ∧ k⁻¹ • Y v' ∈ H := by
  obtain ⟨e, he, hcore, -⟩ := exists_annularBand_subset o isOpen_univ (subset_univ c.range)
  have hc : ∀ t, e (t, 0) = c t := fun t => congrFun (congrArg SimpleClosedCurve.toFun hcore) t
  obtain ⟨B₁, B₂, k, hB₁, hB₁L, hk, hB₂k, hB₂, hB₂L, hB₂per⟩ :=
    exists_lineBands hp he hc hL₁ hL₂ hh₂ x₁
  have htc' : (he.parallel 0).IsTransverse η := by rw [hcore]; exact htc.symm
  set y := fun t => bandHeight e (η t) with hy
  have hya : Y a = B₁ (x₁, 0) := by rw [hB₁L, ha]
  have hyb : Y b = B₂ (x₂, 0) := by rw [hB₂L, hb]
  obtain ⟨ρa, δa, hρa, hρa', hδa, hsecta, hsigna, -, -, -⟩ := exists_crossingSection hp he hB₁
    htc' hY hya (ρ₀ := (b - a) / 3) (by linarith)
  obtain ⟨ρb, δb, hρb, hρb', hδb, hsectb, hsignb, hinjb, hsurjb, -⟩ := exists_crossingSection hp
    he hB₂ htc' hY hyb (ρ₀ := (b - a) / 3) (by linarith)
  set σa := deriv y a
  set σb := deriv y b
  have hamem : a + ρa ∈ Icc (a - ρa) (a + ρa) := ⟨by linarith, le_rfl⟩
  have hbmem : b - ρb ∈ Icc (b - ρb) (b + ρb) := ⟨le_rfl, by linarith⟩
  have hA := hsigna (a + ρa) hamem (by linarith)
  have hB' := hsignb (b - ρb) hbmem (by linarith)
  rw [add_sub_cancel_left] at hA
  rw [sub_sub_cancel_left, mul_neg, Left.neg_pos_iff] at hB'
  have hσa : 0 < σa * y (a + ρa) := (mul_pos_iff_of_pos_right hρa).1 hA
  have hσb : σb * y (b - ρb) < 0 := (mul_neg_iff.1 hB').elim
    (fun h => absurd hρb h.2.not_gt) fun h => h.1
  have hσne : σa ≠ 0 ∧ σb ≠ 0 :=
    ⟨fun h => by simp [h] at hσa, fun h => by simp [h] at hσb⟩
  rcases (mul_ne_zero hσne.1 hσne.2).lt_or_gt with hop | hop
  · -- back to the same side
    right
    have hlt : b < a + 1 := by
      refine hba.lt_of_ne fun e1 => ?_
      have hper : (fun t => y (t + 1)) = y :=
        funext fun t => congrArg (bandHeight e) (η.periodic t)
      have : σb = σa := by
        show deriv y b = deriv y a
        conv_rhs => rw [← hper]
        rw [deriv_comp_add_const, ← e1]
      rw [this] at hop
      nlinarith [mul_self_nonneg σa]
    have hne : x₁ ≠ x₂ := fun e1 => by
      have h1 : η a = η b := by rw [← hY, ← hY, ha, hb, hL₁, hL₂, e1]
      linarith [eq_of_abs_sub_lt η.injective_mod h1 (abs_lt.2 ⟨by linarith, by linarith⟩)]
    obtain ⟨n, hn, hn1, hn2⟩ := exists_longWay_of_abs_sub_lt
      (show |x₁ - x₂| < 1 by rwa [abs_sub_comm]) hne.symm
    refine ⟨k, n, hn, hk, hasCurve_arc hp hY hL₂ hab hlt hfree hb hne.symm
      (by rwa [abs_sub_comm]) (by rw [ha, hk]),
      hasCurve_arc hp hY hL₂ hab hlt hfree hb hn1 hn2 ?_, ?_⟩
    · rw [mul_smul, ha, hk, deckTransformations_apply_add_int h₂ hh₂]
    refine ⟨B₁ '' (univ ×ˢ {r | 0 < σa * r}), a + ρa, b - ρb, ?_, ?_, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · exact (isPreconnected_disjoint_bandSide he hc hB₁ hL₁ σa).1
    · exact (isPreconnected_disjoint_bandSide he hc hB₁ hL₁ σa).2
    · obtain ⟨T, -, hT⟩ := hsecta _ hamem
      exact ⟨(T, y (a + ρa)), ⟨trivial, hσa⟩, hT.symm⟩
    · obtain ⟨T, -, hT⟩ := hsectb _ hbmem
      refine ⟨(T, y (b - ρb)), ⟨trivial, show 0 < σa * y (b - ρb) from ?_⟩,
        by rw [hT, hB₂k, inv_smul_smul]⟩
      have : 0 < σa * σb * (σb * y (b - ρb)) := mul_pos_of_neg_of_neg hop hσb
      nlinarith [mul_self_pos.2 hσne.2]
  · -- to the other side
    left
    have hev := eventually_parallel_avoids o he hc htc' (u := a + ρa) (v := b - ρb) hδb
      fun t ht => hfree t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have htend : Tendsto (fun s : ℝ => -σb * s) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const_mul (-σb)).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
    obtain ⟨s, ⟨htr, hsr, hmidr⟩, hs⟩ := ((htend.eventually hev).and self_mem_nhdsWithin).exists
    set r := -σb * s with hr
    have hrσ : σb * r < 0 := by
      rw [hr]
      nlinarith [mul_pos (mul_self_pos.2 hσne.2) (show (0 : ℝ) < s from hs)]
    obtain ⟨v, hv, hvr⟩ := hsurjb r hsr
    have hvmem := Ioo_subset_Icc_self hv
    have hvb : v < b := by
      have hne : v ≠ b := fun e1 => by
        have : r = 0 := by rw [← hvr, e1, ← hY, hyb, hB₂, he.bandHeight_apply]
        simp [this] at hrσ
      have := hsignb v hvmem hne
      rw [hvr] at this
      nlinarith
    obtain ⟨T, -, hT⟩ := hsectb v hvmem
    rw [hvr] at hT
    have hr0 : r ≠ 0 := fun h => by simp [h] at hrσ
    refine exists_hasCurve_bandSum o hp (d := he.parallel r) (L₂ := ⟨fun t => B₂ (t, r),
      by fun_prop⟩) htc htr.symm ?_ hY hL₁ (fun t => hB₂ (t, r)) hh₁
      (fun t => hB₂per t r) (x₂ := T) (show a < v by linarith [hv.1]) (by linarith) ha hT
      fun t ht => ⟨hfree t ⟨ht.1, ht.2.trans hvb⟩, fun hpar => ?_⟩
    · have := (he.disjoint_parallel hr0).symm
      rwa [hcore] at this
    obtain ⟨hte, htr'⟩ := he.mem_range_parallel_iff.1 hpar
    rcases le_or_gt t (a + ρa) with h1 | h1
    · have := hsigna t ⟨by linarith [ht.1], h1⟩ ht.1.ne'
      rw [htr'] at this
      have h3 : 0 < σa * r := pos_of_mul_pos_left this (sub_nonneg.2 ht.1.le)
      nlinarith [mul_neg_of_pos_of_neg h3 hrσ, mul_self_nonneg r]
    rcases le_or_gt (b - ρb) t with h2 | h2
    · exact ht.2.ne (hinjb ⟨h2, by linarith [ht.2]⟩ hvmem (htr'.trans hvr.symm))
    obtain ⟨T', hT'⟩ := hpar
    obtain ⟨T'', hT''I, hTT⟩ := (he.parallel r).periodic.exists_mem_Ico₀ one_pos T'
    exact hmidr (t, T'') ⟨⟨h1.le, h2.le⟩, ⟨hT''I.1, hT''I.2.le⟩⟩ (hT'.symm.trans hTT)

/-- **The band sums of an arc.** -/
theorem exists_axes (o : ManifoldOrientation (𝓡 2) F) (hp : IsCoveringMap p)
    {c d η : SimpleClosedCurve (𝓡 2) F} (htc : η.IsTransverse c) (htd : η.IsTransverse d)
    (hcd : c = d ∨ Disjoint c.range d.range) {Y L₁ L₂ : C(ℝ, E)} (hY : ∀ t, p (Y t) = η t)
    (hL₁ : ∀ t, p (L₁ t) = c t) (hL₂ : ∀ t, p (L₂ t) = d t) {h₁ h₂ : deckTransformations p}
    (hh₁ : ∀ t, L₁ (t + 1) = h₁ • L₁ t) (hh₂ : ∀ t, L₂ (t + 1) = h₂ • L₂ t) {a b x₁ x₂ : ℝ}
    (hx : |x₂ - x₁| < 1) (hab : a < b) (hba : b ≤ a + 1) (ha : Y a = L₁ x₁) (hb : Y b = L₂ x₂)
    (hfree : ∀ t ∈ Ioo a b, η t ∉ c.range ∧ η t ∉ d.range) :
    (∃ κ₁ κ₂ : ℤ, (κ₁ = 1 ∨ κ₁ = -1) ∧ (κ₂ = 1 ∨ κ₂ = -1) ∧
      HasCurve p (h₁ ^ κ₁ * h₂ ^ κ₂)) ∨
    c = d ∧ ∃ (k : deckTransformations p) (n : ℤ), (n = 1 ∨ n = -1) ∧
      (∀ t, k • L₁ t = L₂ t) ∧ HasCurve p k ∧ HasCurve p (h₂ ^ n * k) ∧
        ∃ (H : Set E) (v v' : ℝ), IsPreconnected H ∧ Disjoint H (range L₁) ∧ v ∈ Ioo a b ∧
          v' ∈ Ioo a b ∧ Y v ∈ H ∧ k⁻¹ • Y v' ∈ H := by
  rcases hcd with rfl | hcd
  · exact (exists_axes_self o hp htc hY hL₁ hL₂ hh₁ hh₂ hx hab hba ha hb
      fun t ht => (hfree t ht).1).imp_right fun h => ⟨rfl, h⟩
  · left
    refine exists_hasCurve_bandSum o hp htc htd hcd hY hL₁ hL₂ hh₁ hh₂ hab
      (hba.lt_of_ne fun e1 => ?_) ha hb hfree
    refine disjoint_left.1 hcd ⟨x₁, ?_⟩ ⟨x₂, rfl⟩
    rw [← hL₁, ← hL₂, ← ha, ← hb, hY, hY, e1, η.periodic]

end NormalSurfaces.Conjugacy

end
