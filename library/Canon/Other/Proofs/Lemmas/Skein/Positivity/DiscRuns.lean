import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.FrameCutExists
import Canon.Other.Proofs.Lemmas.Skein.Positivity.DiscRim
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Trails

/-!
# Runs of a diagram between boundary points of an open set

A run is an interval of parameters of one curve whose interior has its points in an open set. Runs
that meet at a point which is no crossing from different sides join to one run. When the curves
leave an open set only at given points, each on one side, the runs inside pair these points off,
and runs pass to every diagram that has the same points there.

## Main definitions

* `Canon.MarkedSurface.CurveDiagram.IsSpan`, `Canon.MarkedSurface.CurveDiagram.Runs`;
* `Canon.MarkedSurface.CurveDiagram.IsSided`, `Canon.MarkedSurface.CurveDiagram.IsBoundary`;
* `Canon.MarkedSurface.CurveDiagram.loopsIn`.

## Main statements

* `Canon.MarkedSurface.CurveDiagram.Runs.trans`, `Canon.MarkedSurface.CurveDiagram.Runs.transfer`;
* `Canon.MarkedSurface.CurveDiagram.IsBoundary.exists_pairing`.
-/

noncomputable section

open Set Filter Metric Function
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

/-- Near the left end of an open interval between different numbers one is on the side of the
other end. -/
lemma nhdsWithin_uIoo_left {s t : ℝ} :
    (s < t → 𝓝[uIoo s t] s = 𝓝[>] s) ∧ (t < s → 𝓝[uIoo s t] s = 𝓝[<] s) :=
  ⟨fun h => by rw [uIoo_of_lt h, nhdsWithin_Ioo_eq_nhdsGT h],
    fun h => by rw [uIoo_of_gt h, nhdsWithin_Ioo_eq_nhdsLT h]⟩

namespace CurveDiagram

variable {S : MarkedSurface} {D E : CurveDiagram S}

/-- A point that is no crossing is passed at one place only. -/
lemma place_unique {i j : Fin D.numCurves} {s t : ℝ} (hs : s ∈ innerDomain (D.isArc i))
    (ht : t ∈ innerDomain (D.isArc j)) (h : D.curve i s ∉ D.crossingPoints)
    (he : D.curve i s = D.curve j t) :
    i = j ∧ ∃ z : ℤ, (D.isArc i = true → z = 0) ∧ t = s + z := by
  by_cases hij : i = j ∧ ∃ k : ℤ, t = s + k
  · obtain ⟨rfl, z, rfl⟩ := hij
    refine ⟨rfl, z, fun hA => ?_, rfl⟩
    rw [hA] at hs ht
    have h1 : (z : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.1, ht.2]
    have h2 : ((-1 : ℤ) : ℝ) < z := by push_cast; linarith [hs.2, ht.1]
    rw [Int.cast_lt] at h1 h2
    omega
  · exact absurd ⟨i, j, s, hs, t, ht, rfl, he.symm, hij⟩ h

/-- Between the parameters `s` and `t` the curve `i` runs in `U`, near `s` in `A` and near `t` in
`B`. -/
def IsSpan (D : CurveDiagram S) (U A B : Set S.carrier) (i : Fin D.numCurves) (s t : ℝ) : Prop :=
  s ≠ t ∧ uIcc s t ⊆ innerDomain (D.isArc i) ∧ MapsTo (D.curve i) (uIoo s t) U ∧
    (∀ᶠ u in 𝓝[uIoo s t] s, D.curve i u ∈ A) ∧ ∀ᶠ u in 𝓝[uIoo s t] t, D.curve i u ∈ B

/-- A curve runs in `U` from `p`, near which it is in `A`, to `q`, near which it is in `B`. -/
def Runs (D : CurveDiagram S) (U A B : Set S.carrier) (p q : S.carrier) : Prop :=
  ∃ i s t, D.IsSpan U A B i s t ∧ D.curve i s = p ∧ D.curve i t = q

variable {U V W A B : Set S.carrier} {i : Fin D.numCurves} {s t : ℝ} {p q : S.carrier}

lemma IsSpan.symm (h : D.IsSpan U A B i s t) : D.IsSpan U B A i t s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1.symm, by rwa [uIcc_comm], by rwa [uIoo_comm], by rwa [uIoo_comm],
    by rwa [uIoo_comm]⟩

/-- Spans in smaller sets are spans in larger ones. -/
lemma IsSpan.mono {U' A' B' : Set S.carrier} (h : D.IsSpan U A B i s t) (hU : U ⊆ U')
    (hA : A ⊆ A') (hB : B ⊆ B') : D.IsSpan U' A' B' i s t :=
  ⟨h.1, h.2.1, h.2.2.1.mono_right hU, h.2.2.2.1.mono fun _ hu => hA hu,
    h.2.2.2.2.mono fun _ hu => hB hu⟩

/-- An interval that runs in a set is a span in it. -/
lemma isSpan_of_mapsTo (hne : s ≠ t) (hin : uIcc s t ⊆ innerDomain (D.isArc i))
    (hm : MapsTo (D.curve i) (uIoo s t) U) : D.IsSpan U U U i s t :=
  ⟨hne, hin, hm, eventually_mem_nhdsWithin.mono hm, eventually_mem_nhdsWithin.mono hm⟩

/-- Spans move along with the periods. -/
lemma IsSpan.shift (h : D.IsSpan U A B i s t) {z : ℤ} (hz : D.isArc i = true → z = 0) :
    D.IsSpan U A B i (s + z) (t + z) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hc : ∀ u, D.curve i u = D.curve i (u - z) := fun u => by
    rw [← D.isTransverse.apply_add_int hz (u - z), sub_add_cancel]
  have hI : ∀ {x : ℝ}, x ∈ uIoo (s + z) (t + z) → x - z ∈ uIoo s t := fun {x} hx => by
    rw [← Ioo_min_max] at hx ⊢
    rw [min_add_add_right, max_add_add_right] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hT : ∀ x : ℝ, Tendsto (fun u : ℝ => u - z) (𝓝[uIoo (s + z) (t + z)] (x + z))
      (𝓝[uIoo s t] x) := fun x =>
    tendsto_nhdsWithin_iff.2
      ⟨((continuous_id.sub continuous_const).tendsto' (x + z) x (by simp)).mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun u hu => hI hu⟩
  refine ⟨by simpa using h1, fun x hx => ?_, fun x hx => hc x ▸ h3 (hI hx), ?_, ?_⟩
  · cases hA : D.isArc i
    · trivial
    · simp only [hz hA, Int.cast_zero, add_zero] at hx
      exact hA ▸ h2 hx
  · exact ((hT s).eventually h4).mono fun u hu => by rwa [hc u]
  · exact ((hT t).eventually h5).mono fun u hu => by rwa [hc u]

/-- A span with ends on a curve can be moved to start at any parameter of its first end. -/
lemma Runs.exists_span (h : D.Runs U A B p q) (hp : p ∉ D.crossingPoints) {j : Fin D.numCurves}
    {r : ℝ} (hr : r ∈ innerDomain (D.isArc j)) (he : D.curve j r = p) :
    ∃ t, D.IsSpan U A B j r t ∧ D.curve j t = q := by
  obtain ⟨i, s, t, hs, e1, e2⟩ := h
  obtain ⟨rfl, z, hz, rfl⟩ :=
    place_unique (hs.2.1 left_mem_uIcc) hr (e1.symm ▸ hp) (e1.trans he.symm)
  exact ⟨t + z, hs.shift hz, (D.isTransverse.apply_add_int hz t).trans e2⟩

lemma Runs.symm (h : D.Runs U A B p q) : D.Runs U B A q p := by
  obtain ⟨i, s, t, hs, e1, e2⟩ := h
  exact ⟨i, t, s, hs.symm, e2, e1⟩

lemma Runs.mono {U' A' B' : Set S.carrier} (h : D.Runs U A B p q) (hU : U ⊆ U') (hA : A ⊆ A')
    (hB : B ⊆ B') : D.Runs U' A' B' p q := by
  obtain ⟨i, s, t, hs, e1, e2⟩ := h
  exact ⟨i, s, t, hs.mono hU hA hB, e1, e2⟩

/-- Two spans from the two sides of a parameter form one span. -/
lemma IsSpan.trans {m : ℝ} (h : D.IsSpan U A W i s t) (h' : D.IsSpan U V B i t m)
    (hd : Disjoint W V) (hq : D.curve i t ∈ U) : D.IsSpan U A B i s m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨g1, g2, g3, g4, g5⟩ := h'
  -- the two spans lie on different sides
  have hsides : (s < t ∧ t < m) ∨ (m < t ∧ t < s) := by
    rcases h1.lt_or_gt with hs | hs <;> rcases g1.lt_or_gt with hm | hm
    · exact .inl ⟨hs, hm⟩
    · exfalso
      rw [uIoo_comm, nhdsWithin_uIoo_left.2 hs] at h5
      rw [nhdsWithin_uIoo_left.2 hm] at g4
      obtain ⟨u, hu, hu'⟩ := (h5.and g4).exists
      exact hd.le_bot ⟨hu, hu'⟩
    · exfalso
      rw [uIoo_comm, nhdsWithin_uIoo_left.1 hs] at h5
      rw [nhdsWithin_uIoo_left.1 hm] at g4
      obtain ⟨u, hu, hu'⟩ := (h5.and g4).exists
      exact hd.le_bot ⟨hu, hu'⟩
    · exact .inr ⟨hm, hs⟩
  have hsub : uIoo s m ⊆ uIoo s t ∪ {t} ∪ uIoo t m := fun u hu => by
    rcases lt_trichotomy u t with hu' | rfl | hu'
    · rcases hsides with ⟨a, b⟩ | ⟨a, b⟩
      · rw [uIoo_of_lt (a.trans b)] at hu
        exact .inl (.inl (mem_uIoo_of_lt hu.1 hu'))
      · rw [uIoo_of_gt (a.trans b)] at hu
        exact .inr (mem_uIoo_of_gt hu.1 hu')
    · exact .inl (.inr rfl)
    · rcases hsides with ⟨a, b⟩ | ⟨a, b⟩
      · rw [uIoo_of_lt (a.trans b)] at hu
        exact .inr (mem_uIoo_of_lt hu' hu.2)
      · rw [uIoo_of_gt (a.trans b)] at hu
        exact .inl (.inl (mem_uIoo_of_gt hu' hu.2))
  refine ⟨?_, uIcc_subset_uIcc_union_uIcc.trans (union_subset h2 g2), fun u hu => ?_, ?_, ?_⟩
  · rcases hsides with ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
  · rcases hsub hu with (hu' | hu') | hu'
    exacts [h3 hu', (mem_singleton_iff.1 hu').symm ▸ hq, g3 hu']
  · rcases hsides with ⟨a, b⟩ | ⟨a, b⟩
    · rw [nhdsWithin_uIoo_left.1 (a.trans b)]; rwa [nhdsWithin_uIoo_left.1 a] at h4
    · rw [nhdsWithin_uIoo_left.2 (a.trans b)]; rwa [nhdsWithin_uIoo_left.2 b] at h4
  · rw [uIoo_comm]
    rw [uIoo_comm] at g5
    rcases hsides with ⟨a, b⟩ | ⟨a, b⟩
    · rw [nhdsWithin_uIoo_left.2 (a.trans b)]; rwa [nhdsWithin_uIoo_left.2 b] at g5
    · rw [nhdsWithin_uIoo_left.1 (a.trans b)]; rwa [nhdsWithin_uIoo_left.1 a] at g5

/-- **Runs from the two sides of a point that is no crossing form one run.** -/
theorem Runs.trans {m : S.carrier} (h : D.Runs U A W p q) (h' : D.Runs U V B q m)
    (hd : Disjoint W V) (hq : q ∉ D.crossingPoints) (hqU : q ∈ U) : D.Runs U A B p m := by
  obtain ⟨i, s, t, hs, e1, rfl⟩ := h
  obtain ⟨m', hm, e2⟩ := h'.exists_span hq (hs.2.1 right_mem_uIcc) rfl
  exact ⟨i, s, m', hs.trans hm hd hqU, e1, e2⟩

/-- A run from a point back to it fills a loop. -/
theorem Runs.closed (h : D.Runs U A B q q) (hq : q ∉ D.crossingPoints) :
    ∃ i, D.isArc i = false ∧ (∃ s, D.curve i s = q) ∧ ∀ u, D.curve i u ∈ insert q U := by
  obtain ⟨i, s, t, ⟨hne, hin, hm, -, -⟩, rfl, e⟩ := h
  obtain ⟨-, z, hz, rfl⟩ :=
    place_unique (hin left_mem_uIcc) (hin right_mem_uIcc) hq e.symm
  have hz0 : z ≠ 0 := fun h => hne (by simp [h])
  have hA : D.isArc i = false := by
    cases hA : D.isArc i
    · rfl
    · exact absurd (hz hA) hz0
  refine ⟨i, hA, ⟨s, rfl⟩, fun u => ?_⟩
  set l := min s (s + z)
  have hl : D.curve i l = D.curve i s := by
    rcases min_choice s (s + (z : ℝ)) with h | h <;> simp only [l, h, e]
  have hlen : l + 1 ≤ max s (s + z) := by
    rcases lt_or_gt_of_ne hz0 with h | h
    · have h1 : (z : ℝ) ≤ ((-1 : ℤ) : ℝ) := Int.cast_le.2 (by omega)
      push_cast at h1
      simp only [l, min_eq_right (show s + (z : ℝ) ≤ s by linarith),
        max_eq_left (show s + (z : ℝ) ≤ s by linarith)]
      linarith
    · have h1 : ((1 : ℤ) : ℝ) ≤ (z : ℝ) := Int.cast_le.2 (by omega)
      push_cast at h1
      simp only [l, min_eq_left (show s ≤ s + (z : ℝ) by linarith),
        max_eq_right (show s ≤ s + (z : ℝ) by linarith)]
      linarith
  have hu : D.curve i u = D.curve i (l + Int.fract (u - l)) := by
    rw [← D.isTransverse.apply_add_int (i := i) (z := ⌊u - l⌋) (by simp [hA]) (l + _)]
    congr 1
    linarith [Int.fract_add_floor (u - l)]
  rw [hu]
  rcases (Int.fract_nonneg (u - l)).eq_or_lt with h | h
  · rw [← h, add_zero, hl]; exact mem_insert _ _
  · refine mem_insert_of_mem _ (hm ?_)
    rw [← Ioo_min_max]
    exact ⟨by linarith, by linarith [Int.fract_lt_one (u - l)]⟩

/-! ### Lifts -/

/-- A lift of an interval with injective parameter is a span where the lifted path is. -/
lemma isSpan_of_lift {f : ℝ → S.carrier} {w : ℝ → ℝ} {a b : ℝ} (hab : a ≠ b)
    (hw : ContinuousOn w (uIcc a b))
    (hmono : StrictMonoOn w (uIcc a b) ∨ StrictAntiOn w (uIcc a b))
    (hl : ∀ r ∈ uIcc a b, w r ∈ innerDomain (D.isArc i) ∧ D.curve i (w r) = f r)
    (hm : MapsTo f (uIoo a b) U) (hA : ∀ᶠ r in 𝓝[uIoo a b] a, f r ∈ A)
    (hB : ∀ᶠ r in 𝓝[uIoo a b] b, f r ∈ B) : D.IsSpan U A B i (w a) (w b) := by
  have hinj : InjOn w (uIcc a b) := hmono.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have himg : ∀ {a' b'}, a' ∈ uIcc a b → b' ∈ uIcc a b → ∀ y ∈ uIoo (w a') (w b'),
      ∃ r ∈ uIoo a' b', w r = y := fun {a' b'} ha hb y hy => by
    obtain ⟨r, hr, rfl⟩ := intermediate_value_uIcc (hw.mono (uIcc_subset_uIcc ha hb))
      (uIoo_subset_uIcc_self hy)
    refine ⟨r, ?_, rfl⟩
    rw [← Ioo_min_max]
    refine ⟨hr.1.lt_of_ne' fun e => ?_, hr.2.lt_of_ne fun e => ?_⟩
    · rcases min_choice a' b' with h | h <;> rw [e, h] at hy <;>
        first | exact left_notMem_uIoo hy | exact right_notMem_uIoo hy
    · rcases max_choice a' b' with h | h <;> rw [e, h] at hy <;>
        first | exact left_notMem_uIoo hy | exact right_notMem_uIoo hy
  have hsub : ∀ {a' b'}, a' ∈ uIcc a b → b' ∈ uIcc a b → uIoo a' b' ⊆ uIcc a b := fun ha hb =>
    uIoo_subset_uIcc_self.trans (uIcc_subset_uIcc ha hb)
  have hev : ∀ x y, x ∈ uIcc a b → y ∈ uIcc a b → x ≠ y → ∀ C : Set S.carrier,
      (∀ᶠ r in 𝓝[uIoo x y] x, f r ∈ C) →
        ∀ᶠ u in 𝓝[uIoo (w x) (w y)] (w x), D.curve i u ∈ C := by
    intro x y hx hy hxy C hC
    obtain ⟨c, hc, hcC⟩ : ∃ c ∈ uIoo x y, ∀ r ∈ uIoo x c, f r ∈ C := by
      rcases hxy.lt_or_gt with h | h
      · rw [nhdsWithin_uIoo_left.1 h] at hC
        obtain ⟨c, hc, hcC⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hC
        obtain ⟨d, hd1, hd2⟩ := exists_between (lt_min (mem_Ioi.1 hc) h)
        refine ⟨d, mem_uIoo_of_lt hd1 (hd2.trans_le (min_le_right _ _)), fun r hr => hcC ?_⟩
        rw [uIoo_of_lt hd1] at hr
        exact ⟨hr.1, hr.2.trans (hd2.trans_le (min_le_left _ _))⟩
      · rw [nhdsWithin_uIoo_left.2 h] at hC
        obtain ⟨c, hc, hcC⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hC
        obtain ⟨d, hd1, hd2⟩ := exists_between (max_lt (mem_Iio.1 hc) h)
        refine ⟨d, mem_uIoo_of_gt ((le_max_right _ _).trans_lt hd1) hd2, fun r hr => hcC ?_⟩
        rw [uIoo_of_gt hd2] at hr
        exact ⟨((le_max_left _ _).trans_lt hd1).trans hr.1, hr.2⟩
    have hcI := hsub hx hy hc
    have hwc : w c ∈ uIoo (w x) (w y) := by
      rw [← Ioo_min_max] at hc ⊢
      rcases hxy.lt_or_gt with h | h
      · rw [min_eq_left h.le, max_eq_right h.le] at hc
        rcases hmono with hh | hh
        · exact mem_uIoo_of_lt (hh hx hcI hc.1) (hh hcI hy hc.2)
        · exact mem_uIoo_of_gt (hh hcI hy hc.2) (hh hx hcI hc.1)
      · rw [min_eq_right h.le, max_eq_left h.le] at hc
        rcases hmono with hh | hh
        · exact mem_uIoo_of_gt (hh hy hcI hc.1) (hh hcI hx hc.2)
        · exact mem_uIoo_of_lt (hh hcI hx hc.2) (hh hy hcI hc.1)
    have hnhds : uIoo (w x) (w c) ∈ 𝓝[uIoo (w x) (w y)] (w x) := by
      have hne : w x ≠ w c := fun e => left_notMem_uIoo (e ▸ hwc)
      rw [← Ioo_min_max] at hwc
      rcases lt_or_gt_of_ne hne with h | h
      · have hy' : w x < w y := by
          rcases le_or_gt (w y) (w x) with hle | hgt
          · linarith [hwc.2, max_eq_left hle]
          · exact hgt
        rw [nhdsWithin_uIoo_left.1 hy', uIoo_of_lt h]
        exact Ioo_mem_nhdsGT h
      · have hy' : w y < w x := by
          rcases le_or_gt (w x) (w y) with hle | hgt
          · linarith [hwc.1, min_eq_left hle]
          · exact hgt
        rw [nhdsWithin_uIoo_left.2 hy', uIoo_of_gt h]
        exact Ioo_mem_nhdsLT h
    refine mem_of_superset hnhds fun u hu => ?_
    obtain ⟨r, hr, rfl⟩ := himg hx hcI u hu
    show D.curve i (w r) ∈ C
    rw [(hl r (hsub hx hcI hr)).2]
    exact hcC r hr
  refine ⟨fun e => hab (hinj left_mem_uIcc right_mem_uIcc e), fun u hu => ?_, fun u hu => ?_,
    hev a b left_mem_uIcc right_mem_uIcc hab A hA, ?_⟩
  · obtain ⟨r, hr, rfl⟩ := intermediate_value_uIcc hw hu
    exact (hl r hr).1
  · obtain ⟨r, hr, rfl⟩ := himg left_mem_uIcc right_mem_uIcc u hu
    rw [(hl r (uIoo_subset_uIcc_self hr)).2]
    exact hm hr
  · rw [uIoo_comm] at hB ⊢
    exact hev b a right_mem_uIcc left_mem_uIcc hab.symm B hB

/-- **A run passes to a diagram with the same points there.** -/
theorem Runs.transfer (h : D.Runs U A B p q)
    (himg : ∀ y ∈ D.image, y ∈ insert p (insert q U) → y ∈ E.image) : E.Runs U A B p q := by
  obtain ⟨i, s, t, ⟨hne, hin, hm, hA, hB⟩, rfl, rfl⟩ := h
  have hIcc : Icc (min s t) (max s t) = uIcc s t := rfl
  obtain ⟨k, w, hw, hmono, hl, -⟩ :=
    exists_lift_Icc (D := E) (E := D) (i := i) (min_lt_max.2 hne) (hIcc ▸ hin) fun r hr => by
      rw [hIcc] at hr
      refine himg _ (apply_mem_image i (innerDomain_subset _ (hin hr))) ?_
      by_cases h1 : r = s
      · exact .inl (by rw [h1])
      by_cases h2 : r = t
      · exact .inr (.inl (by rw [h2]))
      refine .inr (.inr (hm ?_))
      rw [← Ioo_min_max]
      refine ⟨hr.1.lt_of_ne' fun e => ?_, hr.2.lt_of_ne fun e => ?_⟩
      · rcases min_choice s t with h | h <;> simp_all
      · rcases max_choice s t with h | h <;> simp_all
  exact ⟨k, w s, w t, isSpan_of_lift hne hw hmono hl hm hA hB, (hl s left_mem_uIcc).2,
    (hl t right_mem_uIcc).2⟩

/-! ### One-sided points -/

/-- At its place of the point `b`, which is no crossing, the curve is in `V` on one side and
outside on the other. -/
def IsSided (D : CurveDiagram S) (V : Set S.carrier) (b : S.carrier) : Prop :=
  b ∉ D.crossingPoints ∧ ∃ i, ∃ s ∈ innerDomain (D.isArc i), D.curve i s = b ∧ ∃ ε ≠ (0 : ℝ),
    ∀ x ∈ Ioo (0 : ℝ) 1, D.curve i (s + x * ε) ∈ V ∧ D.curve i (s - x * ε) ∉ V

/-- A span in `V` from a one-sided place leaves it on that side. -/
lemma side_pos {V : Set S.carrier} {ε : ℝ} (hε : ε ≠ 0)
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, D.curve i (s + x * ε) ∈ V ∧ D.curve i (s - x * ε) ∉ V)
    (hspan : D.IsSpan U V B i s t) : 0 < (t - s) * ε := by
  by_contra hneg
  have hlt : (t - s) * ε < 0 := (not_lt.1 hneg).lt_of_ne
    (mul_ne_zero (sub_ne_zero.2 hspan.1.symm) hε)
  have hev := hspan.2.2.2.1
  have key : ∀ᶠ u in 𝓝[uIoo s t] s, D.curve i u ∉ V := by
    have hset : {u | |u - s| < |ε|} ∩ uIoo s t ∈ 𝓝[uIoo s t] s :=
      inter_mem (nhdsWithin_le_nhds ((isOpen_lt (by fun_prop) continuous_const).mem_nhds
        (by simpa using abs_pos.2 hε))) self_mem_nhdsWithin
    refine mem_of_superset hset fun u ⟨hu, hu'⟩ => ?_
    have hpos : 0 < (s - u) / ε := by
      rcases mul_neg_iff.1 hlt with ⟨a, b⟩ | ⟨a, b⟩
      · rw [uIoo_of_lt (by linarith : s < t)] at hu'
        exact div_pos_of_neg_of_neg (by linarith [hu'.1]) b
      · rw [uIoo_of_gt (by linarith : t < s)] at hu'
        exact div_pos (by linarith [hu'.2]) b
    have h1 : (s - u) / ε < 1 := by
      refine (le_abs_self _).trans_lt ?_
      rw [abs_div, div_lt_one (abs_pos.2 hε), abs_sub_comm]
      exact hu
    have := (h _ ⟨hpos, h1⟩).2
    rwa [div_mul_cancel₀ _ hε, sub_sub_cancel] at this
  have hne : (𝓝[uIoo s t] s).NeBot := by
    rcases hspan.1.lt_or_gt with h | h
    · rw [nhdsWithin_uIoo_left.1 h]; infer_instance
    · rw [nhdsWithin_uIoo_left.2 h]; infer_instance
  obtain ⟨u, hu, hu'⟩ := (hev.and key).exists
  exact hu' hu

/-- A run in `V` from a one-sided point does not come back to it. -/
theorem IsSided.not_runs_self (h : D.IsSided V p) : ¬D.Runs V V V p p := by
  obtain ⟨hp, i, s, hs, e, ε, hε, hside⟩ := h
  intro hrun
  obtain ⟨t, hspan, ht⟩ := hrun.exists_span hp hs e
  obtain ⟨-, z, hz, rfl⟩ :=
    place_unique hs (hspan.2.1 right_mem_uIcc) (e.symm ▸ hp) (e.trans ht.symm)
  have h1 := side_pos hε hside hspan
  have hz' : D.isArc i = true → -z = 0 := fun hA => by simp [hz hA]
  have h2 := side_pos hε hside (t := s - z) (by
    simpa [sub_eq_add_neg] using hspan.symm.shift hz')
  simp at h1 h2
  linarith

/-- Runs in `V` from one one-sided point to points outside `V` end at one point. -/
theorem IsSided.runs_unique {c c' : S.carrier} (h : D.IsSided V p) (h₁ : D.Runs V V V p c)
    (h₂ : D.Runs V V V p c') (hc : c ∉ V) (hc' : c' ∉ V) : c = c' := by
  obtain ⟨hp, i, s, hs, e, ε, hε, hside⟩ := h
  obtain ⟨t, ht, rfl⟩ := h₁.exists_span hp hs e
  obtain ⟨t', ht', rfl⟩ := h₂.exists_span hp hs e
  have h1 := side_pos hε hside ht
  have h2 := side_pos hε hside ht'
  rcases lt_trichotomy t t' with hlt | rfl | hlt
  · rcases mul_pos_iff.1 h1 with ⟨a, b⟩ | ⟨a, b⟩
    · exact absurd (ht'.2.2.1 (mem_uIoo_of_lt (by linarith) hlt)) hc
    · rcases mul_pos_iff.1 h2 with ⟨a', b'⟩ | ⟨a', b'⟩
      · linarith
      · exact absurd (ht.2.2.1 (mem_uIoo_of_gt hlt (by linarith))) hc'
  · rfl
  · rcases mul_pos_iff.1 h2 with ⟨a, b⟩ | ⟨a, b⟩
    · exact absurd (ht.2.2.1 (mem_uIoo_of_lt (by linarith) hlt)) hc'
    · rcases mul_pos_iff.1 h1 with ⟨a', b'⟩ | ⟨a', b'⟩
      · linarith
      · exact absurd (ht'.2.2.1 (mem_uIoo_of_gt hlt (by linarith))) hc

/-- A one-sided point stays one-sided in a diagram with the same points nearby. -/
theorem IsSided.transfer (h : D.IsSided V p) (hp : p ∉ E.crossingPoints) {N : Set S.carrier}
    (hN : N ∈ 𝓝 p) (himg : ∀ y ∈ D.image, y ∈ N → y ∈ E.image) : E.IsSided V p := by
  obtain ⟨-, i, s, hs, rfl, ε, hε, hside⟩ := h
  have hnear : ∀ᶠ x in 𝓝 (0 : ℝ), D.curve i (s + x * ε) ∈ N ∧
      s + x * ε ∈ innerDomain (D.isArc i) := by
    have hc : Tendsto (fun x : ℝ => s + x * ε) (𝓝 0) (𝓝 s) :=
      (Continuous.tendsto' (by fun_prop) 0 s (by simp))
    have hcont : ContinuousAt (D.curve i) s := (D.isTransverse.continuousOn i).continuousAt
      (mem_of_superset ((isOpen_innerDomain _).mem_nhds hs) (innerDomain_subset _))
    exact hc.eventually ((hcont.eventually_mem hN).and
      (((isOpen_innerDomain _).mem_nhds hs)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  set d := min (δ / 2) (1 / 2)
  have hd : 0 < d := lt_min (by linarith) (by norm_num)
  set a := s - d * |ε|
  set b := s + d * |ε|
  have hdε : 0 < d * |ε| := mul_pos hd (abs_pos.2 hε)
  have hmem : ∀ r ∈ Icc a b, ∃ x, |x| ≤ d ∧ r = s + x * ε := fun r hr => by
    refine ⟨(r - s) / ε, ?_, by rw [div_mul_cancel₀ _ hε]; ring⟩
    rw [abs_div, div_le_iff₀ (abs_pos.2 hε), abs_le]
    constructor <;> [linarith [hr.1]; linarith [hr.2]]
  have hgood : ∀ r ∈ Icc a b, D.curve i r ∈ N ∧ r ∈ innerDomain (D.isArc i) := fun r hr => by
    obtain ⟨x, hx, rfl⟩ := hmem r hr
    exact hball (by
      rw [dist_zero_right, Real.norm_eq_abs]
      linarith [min_le_left (δ / 2) (1 / 2)])
  obtain ⟨k, w, hw, hmono, hl, -⟩ := exists_lift_Icc (D := E) (E := D) (i := i)
    (show a < b by simp only [a, b]; linarith) (fun r hr => (hgood r hr).2) fun r hr =>
      himg _ (apply_mem_image i (innerDomain_subset _ (hgood r hr).2)) (hgood r hr).1
  have hsI : s ∈ Icc a b := ⟨by simp only [a]; linarith, by simp only [b]; linarith⟩
  -- the point at the end of the side in `V`, and the one at the other end
  have hI : ∀ x, |x| ≤ d → s + x * ε ∈ Icc a b := fun x hx => by
    have : |x * ε| ≤ d * |ε| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg ε)
    obtain ⟨h1, h2⟩ := abs_le.1 this
    exact ⟨by simp only [a]; linarith, by simp only [b]; linarith⟩
  have hp' := hI d (abs_of_pos hd).le
  have hm' := hI (-d) (by rw [abs_neg]; exact (abs_of_pos hd).le)
  set P := w (s + d * ε) - w s
  set M := w s - w (s + -d * ε)
  have hPM : 0 < P * M := by
    rcases hε.lt_or_gt with he | he
    · rcases hmono with hh | hh
      · exact mul_pos_of_neg_of_neg (sub_neg.2 (hh hp' hsI (by nlinarith)))
          (sub_neg.2 (hh hsI hm' (by nlinarith)))
      · exact mul_pos (sub_pos.2 (hh hp' hsI (by nlinarith)))
          (sub_pos.2 (hh hsI hm' (by nlinarith)))
    · rcases hmono with hh | hh
      · exact mul_pos (sub_pos.2 (hh hsI hp' (by nlinarith)))
          (sub_pos.2 (hh hm' hsI (by nlinarith)))
      · exact mul_pos_of_neg_of_neg (sub_neg.2 (hh hsI hp' (by nlinarith)))
          (sub_neg.2 (hh hm' hsI (by nlinarith)))
  -- every value between is taken on that side
  have hval : ∀ e, |e| = d → ∀ y ∈ uIoo (w s) (w (s + e * ε)),
      ∃ x ∈ Ioo (0 : ℝ) 1, E.curve k y = D.curve i (s + x * (e / d) * ε) := fun e he y hy => by
    obtain ⟨r, hr, rfl⟩ := intermediate_value_uIcc (hw.mono (Icc_subset_Icc
      (le_min hsI.1 (hI e he.le).1) (max_le hsI.2 (hI e he.le).2))) (uIoo_subset_uIcc_self hy)
    have he0 : e * ε ≠ 0 := mul_ne_zero (fun h => by simp [h] at he; linarith) hε
    obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Icc (0 : ℝ) 1, s + θ * (e * ε) = r := by
      rw [← segment_eq_uIcc, segment_eq_image'] at hr
      obtain ⟨θ, hθ, rfl⟩ := hr
      exact ⟨θ, hθ, by simp [smul_eq_mul]⟩
    have hθ0 : θ ≠ 0 := fun h => by simp [h] at hy
    have hθ1 : θ ≠ 1 := fun h => by simp [h] at hy
    refine ⟨θ * d, ⟨mul_pos (hθ.1.lt_of_ne' hθ0) hd, ?_⟩, ?_⟩
    · nlinarith [hθ.2, hθ.1, min_le_right (δ / 2) (1 / 2), hd]
    · rw [(hl _ ((uIcc_subset_Icc hsI (hI e he.le)) (by
        rw [← segment_eq_uIcc, segment_eq_image']; exact ⟨θ, hθ, by simp [smul_eq_mul]⟩))).2]
      congr 1
      field_simp
  set ε' := if |P| ≤ |M| then P else M with hε'
  have hε0 : ε' ≠ 0 := by
    rcases mul_pos_iff.1 hPM with ⟨p0, m0⟩ | ⟨p0, m0⟩ <;> simp only [hε'] <;> split <;>
      [exact p0.ne'; exact m0.ne'; exact p0.ne; exact m0.ne]
  have hle : ∀ x ∈ Ioo (0 : ℝ) 1, w s + x * ε' ∈ uIoo (w s) (w (s + d * ε)) ∧
      w s - x * ε' ∈ uIoo (w s) (w (s + -d * ε)) := fun x hx => by
    have hp : w (s + d * ε) = w s + P := by simp only [P]; ring
    have hm : w (s + -d * ε) = w s - M := by simp only [M]; ring
    rw [hp, hm]
    rcases mul_pos_iff.1 hPM with ⟨p0, m0⟩ | ⟨p0, m0⟩
    · have : 0 < ε' ∧ ε' ≤ P ∧ ε' ≤ M := by
        simp only [hε', abs_of_pos p0, abs_of_pos m0]; split <;> exact ⟨by assumption, by linarith,
          by linarith⟩
      exact ⟨mem_uIoo_of_lt (by nlinarith [hx.1]) (by nlinarith [hx.2]),
        mem_uIoo_of_gt (by nlinarith [hx.2]) (by nlinarith [hx.1])⟩
    · have : ε' < 0 ∧ P ≤ ε' ∧ M ≤ ε' := by
        simp only [hε', abs_of_neg p0, abs_of_neg m0]; split <;> exact ⟨by assumption, by linarith,
          by linarith⟩
      exact ⟨mem_uIoo_of_gt (by nlinarith [hx.2]) (by nlinarith [hx.1]),
        mem_uIoo_of_lt (by nlinarith [hx.1]) (by nlinarith [hx.2])⟩
  refine ⟨hp, k, w s, (hl s hsI).1, (hl s hsI).2, ε', hε0, fun x hx => ⟨?_, ?_⟩⟩
  · obtain ⟨y, hy, e⟩ := hval d (abs_of_pos hd) _ (hle x hx).1
    rw [e, div_self hd.ne', mul_one]
    exact (hside y hy).1
  · obtain ⟨y, hy, e⟩ := hval (-d) (by rw [abs_neg, abs_of_pos hd]) _ (hle x hx).2
    rw [e, neg_div, div_self hd.ne', mul_neg, mul_one, neg_mul, ← sub_eq_add_neg]
    exact (hside y hy).2

/-- A function that is monotone at a parameter and small exactly in `V` makes its point
one-sided. -/
theorem isSided_of_sign {g : ℝ → ℝ} {d : ℝ} (hd : d ≠ 0) (hs : s ∈ innerDomain (D.isArc i))
    (hc : D.curve i s ∉ D.crossingPoints)
    (hsign : ∀ᶠ u in 𝓝[≠] s, 0 < (g u - g s) * (u - s) * d)
    (hV : ∀ᶠ u in 𝓝[≠] s, D.curve i u ∈ V ↔ g u < g s) : D.IsSided V (D.curve i s) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hsign.and hV)
  refine ⟨hc, i, s, hs, rfl, if 0 < d then -δ else δ, by split <;> linarith, fun x hx => ?_⟩
  have hxδ : 0 < x * δ ∧ x * δ < δ := ⟨mul_pos hx.1 hδ, by nlinarith [hx.2]⟩
  have hin : ∀ e, |e| = x * δ → 0 < (g (s + e) - g s) * e * d ∧
      (D.curve i (s + e) ∈ V ↔ g (s + e) < g s) := fun e he => by
    have := hball (a := s + e) ⟨by simpa [Real.dist_eq, he] using hxδ.2, fun h => by
      simp at h; rw [h, abs_zero] at he; linarith⟩
    simpa using this
  obtain ⟨p1, p2⟩ := hin (x * δ) (abs_of_pos hxδ.1)
  obtain ⟨m1, m2⟩ := hin (-(x * δ)) (by rw [abs_neg]; exact abs_of_pos hxδ.1)
  rcases hd.lt_or_gt with hd' | hd'
  · rw [if_neg hd'.not_gt]
    refine ⟨p2.2 ?_, fun h => ?_⟩
    · by_contra hge
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 (not_lt.1 hge)) hxδ.1.le)
        (neg_nonneg.2 hd'.le)]
    · rw [sub_eq_add_neg] at h
      nlinarith [mul_pos (mul_pos (sub_pos.2 (m2.1 h)) hxδ.1) (neg_pos.2 hd')]
  · rw [if_pos hd', mul_neg, sub_neg_eq_add]
    refine ⟨m2.2 ?_, fun h => ?_⟩
    · by_contra hge
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 (not_lt.1 hge)) hxδ.1.le) hd'.le]
    · nlinarith [mul_pos (mul_pos (sub_pos.2 (p2.1 h)) hxδ.1) hd']

/-! ### Pairings of boundary points -/

/-- The curves of `D` leave the open set `V`, which is relatively compact in the free points, only
at the points `pt k`, which are different and one-sided. -/
structure IsBoundary (D : CurveDiagram S) (V : Set S.carrier) {κ : Type*} (pt : κ → S.carrier) :
    Prop where
  injective : Injective pt
  isOpen : IsOpen V
  closure_subset : closure V ⊆ S.freePoints
  notMem : ∀ k, pt k ∉ V
  exit_mem : ∀ y ∈ D.image, y ∈ closure V → y ∈ V ∨ y ∈ range pt
  isSided : ∀ k, D.IsSided V (pt k)

variable {κ : Type*} {pt : κ → S.carrier}

/-- A one-sided boundary point runs to one. -/
lemma IsBoundary.exists_runs (h : D.IsBoundary V pt) (k : κ) :
    ∃ k', D.Runs V V V (pt k) (pt k') := by
  obtain ⟨hp, i, s, hs, hk, ε, hε, hside⟩ := h.isSided k
  have hsV : D.curve i s ∉ V := hk ▸ h.notMem k
  -- a parameter inside near the point
  set t := s + ε / 2 with ht_def
  have ht : ∀ r ∈ uIoo s t, D.curve i r ∈ V := fun r hr => by
    have := (hside ((r - s) / ε) ?_).1
    · rwa [div_mul_cancel₀ _ hε, add_sub_cancel] at this
    rcases hε.lt_or_gt with he | he
    · rw [uIoo_of_gt (by linarith : t < s)] at hr
      exact ⟨div_pos_of_neg_of_neg (by linarith [hr.2]) he,
        by rw [div_lt_one_of_neg he]; linarith [hr.1]⟩
    · rw [uIoo_of_lt (by linarith : s < t)] at hr
      exact ⟨div_pos (by linarith [hr.1]) he, by rw [div_lt_one he]; linarith [hr.2]⟩
  have htV : D.curve i t ∈ V := by
    have := (hside (1 / 2) ⟨by norm_num, by norm_num⟩).1
    rwa [show s + 1 / 2 * ε = t by rw [ht_def]; ring] at this
  -- parameters outside on either side
  obtain ⟨l, u, hlt, htu, hlu, hl, hu⟩ : ∃ l u, l ≤ t ∧ t ≤ u ∧
      Icc l u ⊆ paramDomain (D.isArc i) ∧ D.curve i l ∉ V ∧ D.curve i u ∉ V := by
    cases hA : D.isArc i
    · have hper : ∀ m : ℤ, D.curve i (s + m) = D.curve i s := fun m => by
        simpa using (D.isTransverse.1 i hA).int_mul m s
      refine ⟨s + (⌊t - s⌋ : ℤ), s + (⌊t - s⌋ + 1 : ℤ), by linarith [Int.floor_le (t - s)], ?_,
        fun x _ => trivial, by rwa [hper], by rwa [hper]⟩
      push_cast
      linarith [Int.lt_floor_add_one (t - s)]
    · have hend : ∀ b, D.curve i (endParam b) ∉ V := fun b hb =>
        (h.closure_subset (subset_closure hb)).2 (D.isTransverse.2.2.2.1 i hA b).1
      have htI : t ∈ Icc (0 : ℝ) 1 := by
        rw [hA] at hs
        have hin : ∀ r ∈ uIoo s t, r ≠ 0 ∧ r ≠ 1 := fun r hr =>
          ⟨fun e => hend false (by simpa [endParam, e] using ht r hr),
            fun e => hend true (by simpa [endParam, e] using ht r hr)⟩
        constructor <;> by_contra hout <;> rw [not_le] at hout
        · exact (hin 0 (mem_uIoo_of_gt hout hs.1)).1 rfl
        · exact (hin 1 (mem_uIoo_of_lt hs.2 hout)).2 rfl
      exact ⟨0, 1, htI.1, htI.2, subset_rfl, hend false, hend true⟩
  have hc := (D.isTransverse.continuousOn i).mono hlu
  set C := Icc l u ∩ D.curve i ⁻¹' Vᶜ
  have hC : IsCompact C := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc h.isOpen.isClosed_compl) inter_subset_left
  obtain ⟨a, ha⟩ := (hC.inter_right isClosed_Iic).exists_isGreatest
    (s := C ∩ Iic t) ⟨l, ⟨left_mem_Icc.2 (hlt.trans htu), hl⟩, hlt⟩
  obtain ⟨b, hb⟩ := (hC.inter_right isClosed_Ici).exists_isLeast
    (s := C ∩ Ici t) ⟨u, ⟨right_mem_Icc.2 (hlt.trans htu), hu⟩, htu⟩
  have hat : a < t := ha.1.2.lt_of_ne fun e => ha.1.1.2 (e ▸ htV)
  have htb : t < b := hb.1.2.lt_of_ne fun e => hb.1.1.2 (e.symm ▸ htV)
  have hIcc : Icc a b ⊆ Icc l u := Icc_subset_Icc ha.1.1.1.1 hb.1.1.1.2
  have hmid : MapsTo (D.curve i) (Ioo a b) V := fun r hr => by
    by_contra hout
    rcases le_total r t with h' | h'
    · exact (ha.2 ⟨⟨hIcc (Ioo_subset_Icc_self hr), hout⟩, h'⟩).not_gt hr.1
    · exact (hb.2 ⟨⟨hIcc (Ioo_subset_Icc_self hr), hout⟩, h'⟩).not_gt hr.2
  have hend : ∀ r ∈ ({a, b} : Set ℝ), r ∈ innerDomain (D.isArc i) ∧
      ∃ k', D.curve i r = pt k' := fun r hr => by
    have hrI : r ∈ Icc a b := by rcases hr with rfl | rfl <;> constructor <;> linarith
    have hp := hlu (hIcc hrI)
    have hout : D.curve i r ∉ V := by
      rcases hr with rfl | rfl
      exacts [ha.1.1.2, hb.1.1.2]
    have hcl : D.curve i r ∈ closure V := by
      refine closure_mono (image_subset_iff.2 hmid)
        (((hc r (hIcc hrI)).mono (Ioo_subset_Icc_self.trans hIcc)).mem_closure_image ?_)
      rwa [closure_Ioo (hat.trans htb).ne]
    refine ⟨?_, ?_⟩
    · rcases mem_innerDomain_or_eq_endParam hp with hi | ⟨hA, e, rfl⟩
      · exact hi
      · exact absurd (D.isTransverse.2.2.2.1 i hA e).1 (h.closure_subset hcl).2
    · obtain ⟨k', hk'⟩ := (h.exit_mem _ (apply_mem_image i hp) hcl).resolve_left hout
      exact ⟨k', hk'.symm⟩
  have hin : Icc a b ⊆ innerDomain (D.isArc i) := fun r hr => by
    rcases mem_innerDomain_or_eq_endParam (hlu (hIcc hr)) with hi | ⟨hA, e, rfl⟩
    · exact hi
    rcases hr.1.eq_or_lt with e' | h1
    · exact e' ▸ (hend a (by simp)).1
    rcases hr.2.eq_or_lt with e' | h2
    · exact e'.symm ▸ (hend b (by simp)).1
    exact absurd (D.isTransverse.2.2.2.1 i hA e).1
      (h.closure_subset (subset_closure (hmid ⟨h1, h2⟩))).2
  have hspan : D.IsSpan V V V i a b := isSpan_of_mapsTo (hat.trans htb).ne
    (by rwa [uIcc_of_le (hat.trans htb).le]) (by rwa [uIoo_of_lt (hat.trans htb)])
  -- the point is one of the ends
  have hs' : a = s ∨ b = s := by
    by_contra hne
    rw [not_or] at hne
    rcases lt_trichotomy s t with hst | hst | hst
    · rcases lt_or_gt_of_ne hne.1 with h1 | h1
      · exact hsV (hmid ⟨h1, hst.trans htb⟩)
      · exact ha.1.1.2 (ht a (mem_uIoo_of_lt h1 hat))
    · exact hsV (hst ▸ htV)
    · rcases lt_or_gt_of_ne hne.2 with h1 | h1
      · exact hb.1.1.2 (ht b (mem_uIoo_of_gt htb h1))
      · exact hsV (hmid ⟨hat.trans hst, h1⟩)
  rcases hs' with rfl | rfl
  · obtain ⟨k', hk'⟩ := (hend b (by simp)).2
    exact ⟨k', i, a, b, hspan, hk, hk'⟩
  · obtain ⟨k', hk'⟩ := (hend a (by simp)).2
    exact ⟨k', i, b, a, hspan.symm, hk, hk'⟩

/-- **The runs inside pair off the boundary points.** -/
theorem IsBoundary.exists_pairing (h : D.IsBoundary V pt) :
    ∃ π : κ → κ, Involutive π ∧ (∀ k, π k ≠ k) ∧ ∀ k, D.Runs V V V (pt k) (pt (π k)) := by
  choose π hπ using h.exists_runs
  exact ⟨π, fun k => h.injective ((h.isSided (π k)).runs_unique (hπ (π k)) (hπ k).symm
    (h.notMem _) (h.notMem _)), fun k e => (h.isSided k).not_runs_self (by
      simpa [e] using hπ k), hπ⟩

/-- The pairing of the boundary points by runs is unique. -/
theorem IsBoundary.pairing_unique (h : D.IsBoundary V pt) {k a b : κ}
    (ha : D.Runs V V V (pt k) (pt a)) (hb : D.Runs V V V (pt k) (pt b)) : a = b :=
  h.injective ((h.isSided k).runs_unique ha hb (h.notMem _) (h.notMem _))

/-- At the rim of a disc to which a diagram is transverse its points are one-sided. -/
theorem IsRimTransverse.isSided {φ : EuclideanSpace ℝ (Fin 2) → S.carrier} {r : ℝ}
    (hφ : IsPlanarWindow S φ) (hD : D.IsRimTransverse φ r) {x : S.carrier}
    (hx : x ∈ φ '' sphere 0 r) (hxD : x ∈ D.image) : D.IsSided (φ '' ball 0 r) x := by
  obtain ⟨i, u, hu, rfl⟩ : ∃ i, ∃ u ∈ paramDomain (D.isArc i), D.curve i u = x := by
    simpa [CurveDiagram.image, component] using hxD
  have hu' : u ∈ innerDomain (D.isArc i) := by
    rcases mem_innerDomain_or_eq_endParam hu with h | ⟨hA, b, rfl⟩
    · exact h
    · obtain ⟨z, -, hz⟩ := hx
      exact absurd (hz ▸ (D.isTransverse.2.2.2.1 i hA b).1) (hφ.2.2 z).2.1
  obtain ⟨z, hz, hzu⟩ := hx
  set g : ℝ → ℝ := fun u => ‖invFun φ (D.curve i u)‖ ^ 2
  have hg0 : g u = r ^ 2 := by
    simp only [g, ← hzu, leftInverse_invFun hφ.2.1 z, mem_sphere_zero_iff_norm.1 hz]
  have hd : HasDerivAt g (deriv g u) u :=
    (((contDiffAt_coord hφ hu' (hzu ▸ mem_range_self z)).norm_sq (𝕜 := ℝ)).differentiableAt
      (by simp)).hasDerivAt
  have hd0 := hD.2 i u hu' ⟨z, hz, hzu⟩
  refine isSided_of_sign (g := g) hd0 hu' (hzu ▸ hD.1 z hz) ?_ ?_
  · filter_upwards [((hasDerivAt_iff_tendsto_slope.1 hd).eventually
      (show {y | 0 < y * deriv g u} ∈ 𝓝 (deriv g u) from (isOpen_lt continuous_const
        (by fun_prop)).mem_nhds (mul_self_pos.2 hd0))), self_mem_nhdsWithin] with v hv hne
    simp only [slope_def_field] at hv
    have hv0 : v - u ≠ 0 := sub_ne_zero.2 hne
    have := mul_pos hv (mul_self_pos.2 hv0)
    rwa [show (g v - g u) / (v - u) * deriv g u * ((v - u) * (v - u)) =
      (g v - g u) * (v - u) * deriv g u by field_simp] at this
  · have hev : ∀ᶠ v in 𝓝 u, D.curve i v ∈ range φ :=
      ((D.isTransverse.continuousOn i).continuousAt (mem_of_superset
        ((isOpen_innerDomain _).mem_nhds hu') (innerDomain_subset _))).eventually_mem
        (hφ.isOpenMap.isOpen_range.mem_nhds (hzu ▸ mem_range_self z))
    filter_upwards [nhdsWithin_le_nhds hev] with v hv
    obtain ⟨y, hy⟩ := hv
    simp only [g] at hg0 ⊢
    rw [hg0, ← hy, leftInverse_invFun hφ.2.1 y, hφ.2.1.mem_set_image, mem_ball_zero_iff]
    have hr0 : 0 ≤ r := (norm_nonneg z).trans (mem_sphere_zero_iff_norm.1 hz).le
    exact (sq_lt_sq₀ (norm_nonneg _) hr0).symm

/-- The rim points of a disc to which a diagram is transverse bound it. -/
theorem IsRimTransverse.isBoundary {φ : EuclideanSpace ℝ (Fin 2) → S.carrier} {r : ℝ}
    (hφ : IsPlanarWindow S φ) (hD : D.IsRimTransverse φ r) {κ : Type*} {P : κ → S.carrier}
    (hP : Injective P) (hrim : range P = D.image ∩ φ '' sphere 0 r) :
    D.IsBoundary (φ '' ball 0 r) P where
  injective := hP
  isOpen := isOpen_image_ball hφ
  closure_subset := (closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall 0 r).image hφ.1.continuous).isClosed).trans
      (image_subset_iff.2 fun z _ => hφ.mem_freePoints z)
  notMem k h := (disjoint_image_ball_sphere hφ).le_bot ⟨h, (hrim.le (mem_range_self k)).2⟩
  exit_mem y hy hcl := by
    obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall 0 r).image hφ.1.continuous).isClosed hcl
    rcases (mem_closedBall.1 hz).eq_or_lt with h | h
    · exact .inr (hrim.ge ⟨hy, z, mem_sphere.2 h, rfl⟩)
    · exact .inl ⟨z, mem_ball.2 h, rfl⟩
  isSided k := hD.isSided hφ (hrim.le (mem_range_self k)).2 (hrim.le (mem_range_self k)).1

/-- The number of loops of a diagram inside a set. -/
def loopsIn (D : CurveDiagram S) (U : Set S.carrier) : ℕ :=
  {i | D.isArc i = false ∧ ∀ u, D.curve i u ∈ U}.ncard

end CurveDiagram

end Canon.MarkedSurface
