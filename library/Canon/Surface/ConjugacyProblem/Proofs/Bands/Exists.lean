/-
The band sums of a curve with a multicurve.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Bands.Count
import Canon.Surface.ConjugacyProblem.Proofs.Segment.Systole
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Count
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Defs

/-!
# Band sums of a curve with a multicurve

A curve in minimal position with a multicurve is cut by it into passages.  The classes of the band
sums of all passages are boundedly many against the crossings and miss the multicurve.  A common
point of the curve with a third one lifts to a wall over the third which crosses the lift of the
curve once.  Either it meets one of the lines at the ends of its passage, and these walls are
counted by intersections and twists, or it separates them and is seen by the classes of the
passage.

## Main definitions

* `NormalSurfaces.Conjugacy.MarkedSurface.IsCrossingSystem`: lines at the crossings of one period.

## Main results

* `NormalSurfaces.Conjugacy.MarkedSurface.exists_bands`: the law of band sums.
-/

noncomputable section

open Set Function Filter Surface Topology Canon
open scoped Manifold ContDiff Topology Pointwise

namespace NormalSurfaces.Conjugacy

/-- A periodic set finite in a period cuts the line into gaps, which start in one period up to
translation. -/
theorem exists_gaps {T : Set ℝ} (hT : ∀ (n : ℤ) {t : ℝ}, t ∈ T → t + n ∈ T)
    (hfin : (T ∩ Ico 0 1).Finite) (hne : T.Nonempty) :
    ∃ next : ℝ → ℝ, (∀ a ∈ T, a < next a ∧ next a ≤ a + 1 ∧ next a ∈ T ∧
        ∀ s ∈ Ioo a (next a), s ∉ T) ∧
      ∀ t ∉ T, ∃ a ∈ T ∩ Ico 0 1, ∃ q : ℤ, t - q ∈ Ioo a (next a) := by
  have hloc : ∀ u v : ℝ, (T ∩ Icc u v).Finite := fun u v => by
    refine ((((Finset.Icc ⌊u⌋ ⌊v⌋).finite_toSet.prod hfin).image
      fun q : ℤ × ℝ => q.2 + q.1)).subset fun t ht => ?_
    refine ⟨(⌊t⌋, Int.fract t), ⟨Finset.mem_coe.2 (Finset.mem_Icc.2
      ⟨Int.floor_le_floor ht.2.1, Int.floor_le_floor ht.2.2⟩), ?_, Int.fract_nonneg t,
      Int.fract_lt_one t⟩, Int.fract_add_floor t⟩
    rw [← Int.self_sub_floor, sub_eq_add_neg, ← Int.cast_neg]
    exact hT _ ht.1
  have hnext : ∀ a ∈ T, ∃ b, a < b ∧ b ≤ a + 1 ∧ b ∈ T ∧ ∀ s ∈ Ioo a b, s ∉ T := by
    intro a ha
    obtain ⟨b, ⟨hbT, hab, hb1⟩, hmin⟩ := Set.exists_min_image (T ∩ Ioc a (a + 1)) id
      ((hloc a (a + 1)).subset (inter_subset_inter_right T Ioc_subset_Icc_self))
      ⟨a + 1, by simpa using hT 1 ha, by simp, le_rfl⟩
    exact ⟨b, hab, hb1, hbT, fun s hs hsT =>
      (hmin s ⟨hsT, hs.1, hs.2.le.trans hb1⟩).not_gt hs.2⟩
  choose! next hn using hnext
  refine ⟨next, hn, fun t ht => ?_⟩
  obtain ⟨s, hs⟩ := hne
  obtain ⟨a, ⟨haT, hat, hat'⟩, hmax⟩ := Set.exists_max_image (T ∩ Ico (t - 1) t) id
    ((hloc (t - 1) t).subset (inter_subset_inter_right T Ico_subset_Icc_self))
    ⟨s + (⌈t - s⌉ - 1 : ℤ), hT _ hs, by push_cast; linarith [Int.le_ceil (t - s)],
      by push_cast; linarith [Int.ceil_lt_add_one (t - s)]⟩
  have ha' : a - ⌊a⌋ ∈ T := by
    rw [sub_eq_add_neg, ← Int.cast_neg]
    exact hT _ haT
  refine ⟨a - ⌊a⌋, ⟨ha', sub_nonneg.2 (Int.floor_le a), by linarith [Int.lt_floor_add_one a]⟩,
    ⌊a⌋, by linarith, ?_⟩
  obtain ⟨hlt, -, hbT, -⟩ := hn _ ha'
  by_contra h
  rw [not_lt] at h
  rcases h.lt_or_eq with h | h
  · have := hmax (next (a - ⌊a⌋) + ⌊a⌋) ⟨hT _ hbT, by linarith, by linarith⟩
    simp only [id_eq] at this
    linarith
  · exact ht ((show next (a - ⌊a⌋) + ⌊a⌋ = t by linarith) ▸ hT ⌊a⌋ hbT)

namespace MarkedSurface

variable {G : ℕ} {M : MarkedSurface G} {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] {p : E → M.carrier} (hp : IsCoveringMap p) (hps : Surjective p)

include hp hps

/-- A line over a curve through a point over it, at a parameter in the first period. -/
theorem exists_line_at (γ : SimpleClosedCurve (𝓡 2) M.carrier) {u : E} (hu : p u ∈ γ.range) :
    ∃ (L : Line p) (x : ℝ), x ∈ Ico 0 1 ∧ L.curve = γ ∧ L.lift x = u := by
  obtain ⟨L, hL, t, ht⟩ := exists_line_mem hp hps γ hu
  refine ⟨L.elt ^ ⌊t⌋ • L, Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, hL, ?_⟩
  show L.elt ^ ⌊t⌋ • L.lift (Int.fract t) = u
  rw [← L.lift_add_int, Int.fract_add_floor, ht]

/-- **Walls meeting two crossing lines.**  They are at most the intersections times the twist. -/
theorem encard_walls_meeting_le {c x y : M.Curve} {L Y : Line p} (hL : M.Carries L.curve c.1)
    (hY : M.Carries Y.curve y.1) (hLY : InPosition L Y) (hne : (L.range ∩ Y.range).Nonempty)
    {ξ : SimpleClosedCurve (𝓡 2) M.carrier} (hξ : M.Carries ξ x.1)
    (hξL : ξ.IsTransverse L.curve) (hL₁ : ξ.IsMinimalWith L.curve) (hL₂ : L.curve.IsMinimalWith ξ)
    (hξY : ξ.IsTransverse Y.curve) (hY₁ : ξ.IsMinimalWith Y.curve)
    (hY₂ : Y.curve.IsMinimalWith ξ) {W : TwoSidedFamily Unit M.carrier E} (hWp : W.proj = p)
    (hWs : ∀ i, W.set i = ξ.range) :
    {D : W.Wall | (∃ t, L.lift t ∈ D.1.2) ∧ ∃ t, Y.lift t ∈ D.1.2}.encard ≤
      ((M.inter c x * ((twist p hp hps c x y).natAbs + 9) : ℕ) : ℕ∞) := by
  classical
  obtain ⟨o⟩ := M.nonempty_orientation
  subst hWp
  set S := (finite_inter_range o hξL.symm).toFinset with hSdef
  have hScard : S.card = M.inter c x := by
    rw [hSdef, ← ncard_eq_toFinset_card _ (finite_inter_range o hξL.symm),
      inter_eq_ncard hL hξ hξL.symm hL₂]
  -- the line over the curve through the first lift of a common point
  have hX : ∀ z ∈ S, ∃ (t : ℝ) (X : Line W.proj), L.curve t = z ∧ X.curve = ξ ∧
      L.lift t ∈ X.range := fun z hz => by
    obtain ⟨⟨t, rfl⟩, hzξ⟩ := (Set.Finite.mem_toFinset _).1 hz
    obtain ⟨X, hX, hm⟩ := exists_line_mem hp hps ξ (u := L.lift t) (by rwa [L.proj])
    exact ⟨t, X, rfl, hX, hm⟩
  have : Nonempty (Line W.proj) := ⟨L⟩
  choose! τ X hτ hXc hXm using hX
  have hmeets : ∀ z ∈ S,
      {m : ℤ | (L.elt ^ m • (X z).range ∩ Y.range).Nonempty}.Finite ∧
      {m : ℤ | (L.elt ^ m • (X z).range ∩ Y.range).Nonempty}.ncard ≤
        (twist W.proj hp hps c x y).natAbs + 9 := by
    intro z hz
    have hLX : InPosition L (X z) :=
      ⟨by rw [hXc z hz]; exact hξL.symm, by rw [hXc z hz]; exact hL₂, by rw [hXc z hz]; exact hL₁,
        hL.not_null, by rw [hXc z hz]; exact hξ.not_null⟩
    have hXY : InPosition (X z) Y :=
      ⟨by rw [hXc z hz]; exact hξY, by rw [hXc z hz]; exact hY₁, by rw [hXc z hz]; exact hY₂,
        by rw [hXc z hz]; exact hξ.not_null, hY.not_null⟩
    have hXL : (L.range ∩ (X z).range).Nonempty := ⟨_, mem_range_self _, hXm z hz⟩
    refine ⟨finite_meets hp hps hLX hLY hXY hXL hne, ?_⟩
    rw [ncard_meets_eq_natAbs_lineTwist hp hps hLX hLY hXY hXL hne (h := Y.elt) (.inl rfl)]
    refine (natAbs_lineTwist_bounds hp hps ?_ hL (by rw [hXc z hz]; exact hξ) hY
      ((hLX.crosses_iff o hp hps).2 hXL) ((hLY.crosses_iff o hp hps).2 hne) (.inl rfl)).1
    rw [← hScard]
    exact Finset.card_ne_zero.2 ⟨z, hz⟩
  -- each wall is the translate of one of these
  have hrep : ∀ D : W.Wall, (∃ t, L.lift t ∈ D.1.2) ∧ (∃ t, Y.lift t ∈ D.1.2) →
      ∃ (z : M.carrier) (m : ℤ), z ∈ S ∧ (L.elt ^ m • (X z).range ∩ Y.range).Nonempty ∧
        L.elt ^ m • L.lift (τ z) ∈ D.1.2 := by
    rintro D ⟨⟨s, hs⟩, r, hr⟩
    have hsξ : L.curve s ∈ ξ.range := by
      rw [← L.proj, ← hWs D.1.1]
      exact D.proj_mem hs
    have hz : L.curve s ∈ S := (Set.Finite.mem_toFinset _).2 ⟨mem_range_self s, hsξ⟩
    obtain ⟨m, hm⟩ := L.curve.injective_mod (τ (L.curve s)) s (hτ _ hz)
    have hmem : L.elt ^ m • L.lift (τ (L.curve s)) ∈ D.1.2 := by
      rwa [← L.lift_add_int, ← hm]
    refine ⟨L.curve s, m, hz, ⟨Y.lift r, ?_, mem_range_self r⟩, hmem⟩
    obtain ⟨v, hv⟩ := hXm _ hz
    rw [← Line.smul_range, ← (L.elt ^ m • X (L.curve s)).component_eq hp v,
      show (L.elt ^ m • X (L.curve s)).lift v = L.elt ^ m • (X (L.curve s)).lift v from rfl, hv,
      Line.smul_curve, hXc _ hz, ← hWs D.1.1, ← D.eq_connectedComponentIn hmem]
    exact hr
  choose! fz fm hfS hfM hfD using hrep
  set P : Finset (Σ _ : M.carrier, ℤ) := S.sigma fun z =>
    if hz : z ∈ S then (hmeets z hz).1.toFinset else ∅ with hP
  refine (encard_le_encard_of_injOn (f := fun D => (⟨fz D, fm D⟩ : Σ _ : M.carrier, ℤ))
    (t := (P : Set (Σ _ : M.carrier, ℤ))) (fun D hD => ?_) fun D hD V hV he => ?_).trans ?_
  · refine Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨hfS D hD, ?_⟩)
    rw [dif_pos (hfS D hD)]
    exact (Set.Finite.mem_toFinset _).2 (hfM D hD)
  · obtain ⟨e1, e2⟩ := Sigma.mk.inj_iff.1 he
    have e2 := eq_of_heq e2
    refine TwoSidedFamily.Wall.eq_of_mem (Subsingleton.elim _ _) (hfD D hD) ?_
    rw [e1, e2]
    exact hfD V hV
  · rw [encard_coe_eq_coe_finsetCard, Nat.cast_le, hP, Finset.card_sigma, ← hScard, ← smul_eq_mul]
    refine Finset.sum_le_card_nsmul S _ _ fun z hz => ?_
    rw [dif_pos hz, ← ncard_eq_toFinset_card _ (hmeets z hz).1]
    exact (hmeets z hz).2

/-- The times at which the curve of a family meets the members. -/
def crossingTimes {C : Finset M.Curve} (d : C ⊕ Unit → SimpleClosedCurve (𝓡 2) M.carrier) :
    Set ℝ :=
  {t | ∃ c : C, d (.inr ()) t ∈ (d (.inl c)).range}

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] hp hps in
/-- A minimal family of the members and the curve, a lift of the curve, and at each crossing the
member, a lift of it through the lifted crossing and the next crossing. -/
structure IsCrossingSystem {C : Finset M.Curve} (y : M.Curve)
    (d : C ⊕ Unit → SimpleClosedCurve (𝓡 2) M.carrier) (Y : Line p) (A : Finset ℝ)
    (next : ℝ → ℝ) (col : ℝ → C) (L : ℝ → Line p) (pos : ℝ → ℝ) : Prop where
  /-- The family is minimal. -/
  minimal : SimpleClosedCurve.IsMinimalFamily d
  /-- The members carry the multicurve. -/
  carries : ∀ c : C, M.Carries (d (.inl c)) c.1.1
  /-- The last curve carries the class. -/
  carries' : M.Carries (d (.inr ())) y.1
  /-- The line is over the curve. -/
  curve : Y.curve = d (.inr ())
  /-- The crossings of one period. -/
  mem_iff : ∀ a, a ∈ A ↔ a ∈ crossingTimes d ∧ a ∈ Ico 0 1
  /-- The next crossing. -/
  next_spec : ∀ a ∈ crossingTimes d, a < next a ∧ next a ≤ a + 1 ∧ next a ∈ crossingTimes d ∧
    ∀ s ∈ Ioo a (next a), s ∉ crossingTimes d
  /-- Every other time is in a gap from a crossing of one period, up to translation. -/
  cover : ∀ t ∉ crossingTimes d, ∃ a ∈ A, ∃ q : ℤ, t - q ∈ Ioo a (next a)
  /-- The parameters are in the first period. -/
  pos_mem : ∀ t ∈ crossingTimes d, pos t ∈ Ico 0 1
  /-- The lines are over the members. -/
  line_curve : ∀ t ∈ crossingTimes d, (L t).curve = d (.inl (col t))
  /-- The lines pass the lifted crossings. -/
  lift_pos : ∀ t ∈ crossingTimes d, (L t).lift (pos t) = Y.lift t
  /-- Each member is crossed at most as often as it meets the curve. -/
  card_fibre : ∀ c : C, (A.filter fun a => col a = c).card ≤ M.inter c.1 y

/-- **Crossing systems exist** for a curve which crosses the multicurve. -/
theorem exists_crossingSystem {C : Finset M.Curve} (hC : ∀ c ∈ C, ∀ c' ∈ C, M.inter c c' = 0)
    {y : M.Curve} (hw0 : ∑ c ∈ C, M.inter c y ≠ 0) :
    ∃ d Y A next col L pos, IsCrossingSystem (p := p) (C := C) y d Y A next col L pos := by
  classical
  obtain ⟨o⟩ := M.nonempty_orientation
  obtain ⟨d, hd, hdcar⟩ := M.exists_minimalFamily_carries
    (Sum.elim (fun c : C => c.1) fun _ : Unit => y)
  have hdc : ∀ c : C, M.Carries (d (.inl c)) c.1.1 := fun c => hdcar (.inl c)
  have hdy : M.Carries (d (.inr ())) y.1 := hdcar (.inr ())
  have hne : ∀ c : C, (Sum.inr () : C ⊕ Unit) ≠ .inl c := fun c => by simp
  have hwc : ∀ c : C, M.inter c.1 y = ((d (.inl c)).range ∩ (d (.inr ())).range).ncard :=
    fun c => inter_eq_ncard (hdc c) hdy (hd.transverse (hne c).symm) (hd.minimal (hne c).symm)
  set η := d (.inr ())
  obtain ⟨u₀, hu₀⟩ := hps (η 0)
  obtain ⟨Y, hYc, -⟩ := exists_line_mem hp hps η (u := u₀) ⟨0, hu₀.symm⟩
  have hY : ∀ t, p (Y.lift t) = η t := fun t => by rw [Y.proj, hYc]
  set T := {t : ℝ | ∃ c : C, η t ∈ (d (.inl c)).range}
  have hper : ∀ (n : ℤ) t, η (t + n) = η t := fun n t => by
    simpa using (show Periodic η.toFun 1 from η.periodic).int_mul n t
  have hT : ∀ (n : ℤ) {t : ℝ}, t ∈ T → t + n ∈ T := fun n t ⟨c, hc⟩ =>
    ⟨c, by rwa [hper]⟩
  have huniq : ∀ {c c' : C} {v : M.carrier}, v ∈ (d (.inl c)).range → v ∈ (d (.inl c')).range →
      c = c' := fun {c c' v} h h' => by
    by_contra hcc
    exact disjoint_left.1 (disjoint_members hd hC hdc hcc) h h'
  have hfib : ∀ c : C, (({t : ℝ | η t ∈ (d (.inl c)).range} ∩ Ico 0 1).encard : ℕ∞) ≤
      (M.inter c.1 y : ℕ) := fun c => by
    rw [hwc, (finite_inter_range o (hd.transverse (hne c).symm)).cast_ncard_eq]
    refine encard_le_encard_of_injOn (f := η.toFun) (fun t ht => ?_)
      ((η.injOn_Ico 0).mono fun t ht => ?_)
    · exact ⟨ht.1, mem_range_self t⟩
    · show (0 : ℝ) ≤ t ∧ t < 0 + 1
      rw [zero_add]
      exact ht.2
  have hfibfin : ∀ c : C, ({t : ℝ | η t ∈ (d (.inl c)).range} ∩ Ico 0 1).Finite := fun c =>
    finite_of_encard_le_coe (hfib c)
  have hTfin : (T ∩ Ico 0 1).Finite := (finite_iUnion hfibfin).subset
    fun t ⟨⟨c, hc⟩, ht⟩ => mem_iUnion.2 ⟨c, hc, ht⟩
  have hTne : T.Nonempty := by
    obtain ⟨c, hc, hcy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw0
    rw [hwc ⟨c, hc⟩] at hcy
    obtain ⟨_, hv, t, rfl⟩ := nonempty_of_ncard_ne_zero hcy
    exact ⟨t, ⟨c, hc⟩, hv⟩
  obtain ⟨next, hnext, hcover⟩ := exists_gaps hT hTfin hTne
  -- the lines at the crossings
  have hlines : ∀ t ∈ T, ∃ (c : C) (L : Line p) (s : ℝ), s ∈ Ico 0 1 ∧ L.curve = d (.inl c) ∧
      L.lift s = Y.lift t := fun t ⟨c, hc⟩ => ⟨c, exists_line_at hp hps _ (by rwa [hY])⟩
  have : Nonempty C := ⟨hTne.some_mem.choose⟩
  have : Nonempty (Line p) := ⟨Y⟩
  choose! col L pos hpos hLc hLY using hlines
  set A := hTfin.toFinset
  have hAT : ∀ {a}, a ∈ A → a ∈ T := fun ha => ((Set.Finite.mem_toFinset _).1 ha).1
  have hfibA : ∀ c : C, (A.filter fun a => col a = c).card ≤ M.inter c.1 y := fun c => by
    refine ENat.natCast_le_natCast.1 (le_trans ?_ (hfib c))
    rw [← encard_coe_eq_coe_finsetCard]
    refine encard_le_encard fun a ha => ?_
    obtain ⟨haA, rfl⟩ := Finset.mem_filter.1 ha
    refine ⟨⟨pos a, ?_⟩, ((Set.Finite.mem_toFinset _).1 haA).2⟩
    show d (.inl (col a)) (pos a) = η a
    rw [← hLc a (hAT haA), ← (L a).proj, hLY a (hAT haA), hY]
  exact ⟨d, Y, A, next, col, L, pos, hd, hdc, hdy, hYc, fun a => hTfin.mem_toFinset, hnext,
    fun t ht => (hcover t ht).imp fun a h => ⟨hTfin.mem_toFinset.2 h.1, h.2⟩, hpos, hLc, hLY,
    hfibA⟩

namespace IsCrossingSystem

variable {C : Finset M.Curve} {y : M.Curve} {d : C ⊕ Unit → SimpleClosedCurve (𝓡 2) M.carrier}
  {Y : Line p} {A : Finset ℝ} {next : ℝ → ℝ} {col : ℝ → C} {L : ℝ → Line p} {pos : ℝ → ℝ}
  (hS : IsCrossingSystem y d Y A next col L pos)

include hS

/-- The classes of the passages. -/
theorem exists_classes (F₀ : Finset M.Curve) (hC : ∀ c ∈ C, ∀ c' ∈ C, M.inter c c' = 0) :
    ∀ a ∈ A, ∃ Z : Finset M.Curve, Z.card ≤ 2 ∧
      (∀ z ∈ Z, (∀ c ∈ C, M.inter c z = 0) ∧
        ∀ q, M.inter q z ≤ 2 * (M.inter q y + (M.curveData F₀).weight C q)) ∧
      ∀ x ∉ C, ∀ ξ : SimpleClosedCurve (𝓡 2) M.carrier, M.Carries ξ x.1 →
        ∀ W : TwoSidedFamily Unit M.carrier E, W.proj = p → (∀ i, W.set i = ξ.range) →
          {D : W.Wall | (∀ t, (L a).lift t ∉ D.1.2) ∧ (∀ t, (L (next a)).lift t ∉ D.1.2) ∧
            W.configuration.side D ((L a).lift (pos a)) ≠
              W.configuration.side D ((L (next a)).lift (pos (next a)))}.encard ≤
            ((2 * ∑ z ∈ Z, M.inter x z : ℕ) : ℕ∞) := by
  intro a ha
  have haT := ((hS.mem_iff a).1 ha).1
  obtain ⟨hab, hba, hbT, hfree⟩ := hS.next_spec a haT
  have h₁ := hS.pos_mem a haT
  have h₂ := hS.pos_mem _ hbT
  exact exists_passageClasses F₀ hp hps hC hS.minimal hS.carries hS.carries'
    { lift := fun t => by rw [Y.proj, hS.curve]
      lift₁ := fun t => by rw [(L a).proj, hS.line_curve a haT]
      lift₂ := fun t => by rw [(L (next a)).proj, hS.line_curve _ hbT]
      move₁ := (L a).add_one
      move₂ := (L (next a)).add_one
      near := by rw [abs_sub_lt_iff]; constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
      lt := hab
      le := hba
      start := (hS.lift_pos a haT).symm
      finish := (hS.lift_pos _ hbT).symm
      free := fun t ht c hc => hfree t ht ⟨c, hc⟩ }

/-- Each point in common with a third curve gives a wall at one passage. -/
theorem exists_wall_at_passage (hC : ∀ c ∈ C, ∀ c' ∈ C, M.inter c c' = 0)
    {ξ : SimpleClosedCurve (𝓡 2) M.carrier} {W : TwoSidedFamily Unit M.carrier E}
    (hWp : W.proj = p) (hWs : ∀ i, W.set i = ξ.range)
    (hoff : ∀ {t}, t ∈ crossingTimes d → d (.inr ()) t ∉ ξ.range)
    (hflip : ∀ {D : W.Wall} {a t b : ℝ}, a < t → t < b → Y.lift t ∈ D.1.2 →
      W.configuration.side D (Y.lift a) ≠ W.configuration.side D (Y.lift b)) :
    ∀ v ∈ (d (.inr ())).range ∩ ξ.range, ∃ a ∈ A, ∃ D ∈ ({D : W.Wall |
      (∃ t, (L a).lift t ∈ D.1.2) ∧ ∃ t, Y.lift t ∈ D.1.2} ∪
      {D | (∀ t, (L a).lift t ∉ D.1.2) ∧ (∀ t, (L (next a)).lift t ∉ D.1.2) ∧
        W.configuration.side D ((L a).lift (pos a)) ≠
          W.configuration.side D ((L (next a)).lift (pos (next a)))} : Set W.Wall),
      ∃ t, d (.inr ()) t = v ∧ Y.lift t ∈ D.1.2 := by
  subst hWp
  have hY : ∀ t, W.proj (Y.lift t) = d (.inr ()) t := fun t => by rw [Y.proj, hS.curve]
  have hper : ∀ (n : ℤ) t, d (.inr ()) (t + n) = d (.inr ()) t := fun n t => by
    simpa using (show Periodic (d (.inr ())).toFun 1 from (d (.inr ())).periodic).int_mul n t
  have huniq : ∀ {c c' : C} {v : M.carrier}, v ∈ (d (.inl c)).range → v ∈ (d (.inl c')).range →
      c = c' := fun {c c' v} h h' => by
    by_contra hcc
    exact disjoint_left.1 (disjoint_members hS.minimal hC hS.carries hcc) h h'
  rintro _ ⟨⟨t, rfl⟩, hv⟩
  obtain ⟨a, haA, q, hq⟩ := hS.cover t fun h => hoff h hv
  have ha := (hS.mem_iff a).1 haA
  obtain ⟨-, -, hbT, -⟩ := hS.next_spec a ha.1
  have hsub : d (.inr ()) (t - q) = d (.inr ()) t := by rw [← hper q (t - q), sub_add_cancel]
  obtain ⟨D, -, hD⟩ := TwoSidedFamily.exists_wall (F := W) (i := ()) (y := Y.lift (t - q))
    (by rw [hWs, hY, hsub]; exact hv)
  by_cases h₁ : ∃ s, (L a).lift s ∈ D.1.2
  · exact ⟨a, haA, D, .inl ⟨h₁, _, hD⟩, _, hsub, hD⟩
  by_cases h₂ : ∃ s, (L (next a)).lift s ∈ D.1.2
  · obtain ⟨s, hs⟩ := h₂
    set b := next a
    have hb' : b + (-⌊b⌋ : ℤ) ∈ crossingTimes d := by
      obtain ⟨c, hc⟩ := hbT
      exact ⟨c, by rwa [hper]⟩
    have hb'A : b + (-⌊b⌋ : ℤ) ∈ A := (hS.mem_iff _).2 ⟨hb',
      by push_cast; linarith [Int.floor_le b], by push_cast; linarith [Int.lt_floor_add_one b]⟩
    have hcol : col b = col (b + (-⌊b⌋ : ℤ)) := huniq (v := d (.inr ()) b)
      ⟨pos b, show d (.inl (col b)) (pos b) = d (.inr ()) b by
        rw [← hS.line_curve b hbT, ← (L b).proj, hS.lift_pos b hbT, hY]⟩
      ⟨pos (b + (-⌊b⌋ : ℤ)), show d (.inl (col (b + (-⌊b⌋ : ℤ)))) (pos _) = d (.inr ()) b by
        rw [← hS.line_curve _ hb', ← (L _).proj, hS.lift_pos _ hb', hY, hper]⟩
    have hr : (Y.elt ^ (-⌊b⌋ : ℤ) • L b).range = (L (b + (-⌊b⌋ : ℤ))).range := by
      refine Line.range_eq_of_mem hp (u := Y.lift (b + (-⌊b⌋ : ℤ)))
        (by rw [Line.smul_curve, hS.line_curve b hbT, hcol, hS.line_curve _ hb'])
        (hS.lift_pos _ hb' ▸ mem_range_self _) ?_
      rw [Y.lift_add_int, ← hS.lift_pos b hbT]
      exact mem_range_self (f := (Y.elt ^ (-⌊b⌋ : ℤ) • L b).lift) (pos b)
    obtain ⟨s', hs'⟩ : (Y.elt ^ (-⌊b⌋ : ℤ) • L b).lift s ∈ (L (b + (-⌊b⌋ : ℤ))).range :=
      hr ▸ mem_range_self s
    have hYD : Y.lift (t - q + (-⌊b⌋ : ℤ)) ∈ (moveWall (Y.elt ^ (-⌊b⌋ : ℤ)) D).1.2 := by
      rw [Y.lift_add_int]
      exact smul_mem_moveWall _ hD
    exact ⟨_, hb'A, moveWall (Y.elt ^ (-⌊b⌋ : ℤ)) D,
      .inl ⟨⟨s', hs'.symm ▸ smul_mem_moveWall _ hs⟩, _, hYD⟩, _,
      (hper _ _).trans hsub, hYD⟩
  · push Not at h₁ h₂
    refine ⟨a, haA, D, .inr ⟨h₁, h₂, ?_⟩, _, hsub, hD⟩
    rw [hS.lift_pos a ha.1, hS.lift_pos _ hbT]
    exact hflip hq.1 hq.2 hD

/-- **The count of a third curve.** -/
theorem inter_le (hC : ∀ c ∈ C, ∀ c' ∈ C, M.inter c c' = 0) {Z : ℝ → Finset M.Curve}
    (hZsep : ∀ a ∈ A, ∀ x ∉ C, ∀ ξ : SimpleClosedCurve (𝓡 2) M.carrier, M.Carries ξ x.1 →
      ∀ W : TwoSidedFamily Unit M.carrier E, W.proj = p → (∀ i, W.set i = ξ.range) →
        {D : W.Wall | (∀ t, (L a).lift t ∉ D.1.2) ∧ (∀ t, (L (next a)).lift t ∉ D.1.2) ∧
          W.configuration.side D ((L a).lift (pos a)) ≠
            W.configuration.side D ((L (next a)).lift (pos (next a)))}.encard ≤
          ((2 * ∑ z ∈ Z a, M.inter x z : ℕ) : ℕ∞))
    {x : M.Curve} (hx : x ∉ C) :
    M.inter x y ≤ ∑ c ∈ C, M.inter c y *
        (M.inter c x * ((twist p hp hps c x y).natAbs + 9)) +
      A.card * (2 * ∑ z ∈ A.biUnion Z, M.inter x z) := by
  classical
  obtain ⟨o⟩ := M.nonempty_orientation
  have hd := hS.minimal
  have hdc := hS.carries
  have hdy := hS.carries'
  have hYc := hS.curve
  have hLc := hS.line_curve
  have hLY := hS.lift_pos
  have hfibA := hS.card_fibre
  have hAT : ∀ {a}, a ∈ A → a ∈ crossingTimes d := fun {a} ha => ((hS.mem_iff a).1 ha).1
  have hne : ∀ c : C, (Sum.inr () : C ⊕ Unit) ≠ .inl c := fun c => by simp
  have hY : ∀ t, p (Y.lift t) = d (.inr ()) t := fun t => by rw [Y.proj, hYc]
  set T := crossingTimes d
  set η := d (.inr ())
  obtain ⟨ξ₀, hξ₀⟩ := x.2
  obtain ⟨ξ, hgen, hhom, hmin⟩ := exists_homotopic_isMinimalWith o hd hξ₀.not_null
  have hξ : M.Carries ξ x.1 := hξ₀.of_isHomotopicTo hhom
  obtain ⟨W, hWp, hWs, hflip⟩ := exists_wallFamily o ξ hp
  subst hWp
  have : Nonempty W.Wall := by
    obtain ⟨u, hu⟩ := hps (ξ 0)
    exact ⟨(TwoSidedFamily.exists_wall (F := W) (i := ()) (y := u)
      (by rw [hWs, hu]; exact mem_range_self 0)).choose⟩
  have hoff : ∀ {t}, t ∈ T → η t ∉ ξ.range := fun {t} ⟨c, hc⟩ h =>
    disjoint_left.1 (hgen.triple (.inr ()) (.inl c) (hne c)) ⟨h, mem_range_self t⟩ hc
  have honce : ∀ {D : W.Wall} {t t' : ℝ}, Y.lift t ∈ D.1.2 → Y.lift t' ∈ D.1.2 → t = t' := by
    intro D t t' ht ht'
    have h : η t ∈ ξ.range := by
      rw [← hY, ← hWs D.1.1]
      exact D.proj_mem ht
    refine eq_of_mem_component o (hgen.transverse (.inr ())) hξ.not_null (hmin _).2 hp hps hY
      Y.add_one h ?_
    rwa [← hWs D.1.1, ← D.eq_connectedComponentIn ht]
  set U : ℝ → Set W.Wall := fun a =>
    {D | (∃ t, (L a).lift t ∈ D.1.2) ∧ ∃ t, Y.lift t ∈ D.1.2} ∪
      {D | (∀ t, (L a).lift t ∉ D.1.2) ∧ (∀ t, (L (next a)).lift t ∉ D.1.2) ∧
        W.configuration.side D ((L a).lift (pos a)) ≠
          W.configuration.side D ((L (next a)).lift (pos (next a)))}
  have hUle : ∀ a ∈ A, (U a).encard ≤ ((M.inter (col a).1 x *
      ((twist W.proj hp hps (col a).1 x y).natAbs + 9) + 2 * ∑ z ∈ A.biUnion Z, M.inter x z : ℕ)
        : ℕ∞) := by
    intro a ha
    have hc := hLc a (hAT ha)
    rw [Nat.cast_add]
    refine (encard_union_le _ _).trans (add_le_add (encard_walls_meeting_le hp hps
      (hc ▸ hdc (col a)) (hYc ▸ hdy) ⟨?_, ?_, ?_, ?_, ?_⟩ ⟨_, mem_range_self (pos a), a,
      (hLY a (hAT ha)).symm⟩ hξ ?_ ?_ ?_ ?_ ?_ ?_ rfl hWs)
      ((hZsep a ha x hx ξ hξ W rfl hWs).trans (Nat.cast_le.2 (Nat.mul_le_mul_left 2
        (Finset.sum_le_sum_of_subset (Finset.subset_biUnion_of_mem Z ha))))))
    all_goals simp only [hc, hYc]
    exacts [hd.transverse (hne _).symm, hd.minimal (hne _).symm, hd.minimal (hne _),
      (hdc _).not_null, hdy.not_null, hgen.transverse _, (hmin _).1, (hmin _).2,
      hgen.transverse _, (hmin _).1, (hmin _).2]
  have hkey := hS.exists_wall_at_passage hp hps hC rfl hWs hoff fun {D a t b} hat htb hD =>
    hflip (hgen.transverse (.inr ())) hY hat htb hD fun s _ hs => honce hs hD
  choose! fa hfa fD hfD ft hft hfY using hkey
  have hfin : ∀ a ∈ A, (U a).Finite := fun a ha => finite_of_encard_le_coe (hUle a ha)
  set P : Finset (Σ _ : ℝ, W.Wall) := A.sigma fun a =>
    if ha : a ∈ A then (hfin a ha).toFinset else ∅ with hP
  have hxy : M.inter x y ≤ P.card := by
    rw [inter_comm, inter_eq_ncard hdy hξ (hgen.transverse (.inr ())).symm (hmin _).2,
      ← ncard_coe_finset]
    refine ncard_le_ncard_of_injOn (fun v => (⟨fa v, fD v⟩ : Σ _ : ℝ, W.Wall)) (fun v hv => ?_)
      (fun v hv v' hv' he => ?_) P.finite_toSet
    · refine Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨hfa v hv, ?_⟩)
      rw [dif_pos (hfa v hv)]
      exact (Set.Finite.mem_toFinset _).2 (hfD v hv)
    · rw [← hft v hv, ← hft v' hv',
        honce (hfY v hv) ((eq_of_heq (Sigma.mk.inj_iff.1 he).2) ▸ hfY v' hv')]
  set f : M.Curve → ℕ := fun c => M.inter c x * ((twist W.proj hp hps c x y).natAbs + 9) with hf
  set S := ∑ z ∈ A.biUnion Z, M.inter x z
  have hPle : P.card ≤ ∑ a ∈ A, (f (col a).1 + 2 * S) := by
    rw [hP, Finset.card_sigma]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [dif_pos ha, ← ncard_eq_toFinset_card _ (hfin a ha), ← ENat.natCast_le_natCast,
      (hfin a ha).cast_ncard_eq]
    exact hUle a ha
  have hsum : ∑ a ∈ A, f (col a).1 ≤ ∑ c ∈ C, M.inter c y * f c := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun a => col a) (t := Finset.univ)
      (fun a _ => Finset.mem_univ _), ← Finset.sum_coe_sort C fun c => M.inter c y * f c]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2],
      Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hfibA c)
  refine (hxy.trans hPle).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  exact add_le_add hsum le_rfl

end IsCrossingSystem

variable (F₀ : Finset M.Curve)

/-- **Band sums.**  A curve has boundedly many band sums with a multicurve, off it, which with the
twists along it bound the intersections with any other curve. -/
theorem exists_bands {H : ℕ} (hH : 32 ≤ H) {C : Finset M.Curve}
    (hC : (M.curveData F₀).IsMulti C) (y : M.Curve) :
    ∃ Z : Finset M.Curve, Z.card ≤ H * ((M.curveData F₀).weight C y + 1) ∧
      (∀ z ∈ Z, z ∈ C ∨ (M.curveData F₀).Off C z) ∧
      (∀ q, ∀ z ∈ Z, M.inter q z ≤ H * (M.inter q y + (M.curveData F₀).weight C q)) ∧
      ∀ x, x ∉ C → M.inter x y ≤ H * (((M.curveData F₀).weight C y + 1) *
        ∑ z ∈ Z, M.inter x z + ∑ c ∈ C, M.inter c x * M.inter c y *
          ((twist p hp hps c x y).natAbs + 1)) := by
  classical
  set w := (M.curveData F₀).weight C y
  have hwdef : w = ∑ c ∈ C, M.inter c y := rfl
  by_cases hw0 : w = 0
  · refine ⟨{y}, by rw [Finset.card_singleton]; nlinarith, fun z hz => ?_, fun q z hz => ?_,
      fun x _ => ?_⟩
    · rw [Finset.mem_singleton] at hz
      subst hz
      exact or_iff_not_imp_left.2 fun h => ⟨h, fun c hc => Finset.sum_eq_zero_iff.1
        (hwdef.symm.trans hw0) c hc⟩
    · rw [Finset.mem_singleton] at hz
      subst hz
      nlinarith
    · rw [Finset.sum_singleton, hw0, zero_add, one_mul]
      exact le_trans (Nat.le_add_right _ _) (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨d, Y, A, next, col, L, pos, hS⟩ := exists_crossingSystem hp hps hC (hwdef ▸ hw0)
  have hAcard : A.card ≤ w := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun a => col a)
      (fun a _ => Finset.mem_univ _), hwdef, ← Finset.sum_coe_sort C fun c => M.inter c y]
    exact Finset.sum_le_sum fun c _ => hS.card_fibre c
  choose! Z hZcard hZbase hZsep using hS.exists_classes hp hps F₀ hC
  refine ⟨A.biUnion Z, ?_, fun z hz => ?_, fun q z hz => ?_, fun x hx => ?_⟩
  · refine (Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul A _ 2 hZcard)).trans ?_
    rw [smul_eq_mul]
    nlinarith
  · obtain ⟨a, ha, hza⟩ := Finset.mem_biUnion.1 hz
    exact or_iff_not_imp_left.2 fun h => ⟨h, fun c hc => (hZbase a ha z hza).1 c hc⟩
  · obtain ⟨a, ha, hza⟩ := Finset.mem_biUnion.1 hz
    exact ((hZbase a ha z hza).2 q).trans (Nat.mul_le_mul_right _ (by omega))
  refine (hS.inter_le hp hps hC hZsep hx).trans ?_
  rw [mul_add, Finset.mul_sum C, add_comm]
  refine add_le_add ?_ (Finset.sum_le_sum fun c _ => ?_)
  · refine (Nat.mul_le_mul_right _ hAcard).trans ?_
    rw [mul_left_comm]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (Nat.le_succ w))
  · calc M.inter c y * (M.inter c x * ((twist p hp hps c x y).natAbs + 9))
        ≤ M.inter c y * (M.inter c x * (H * ((twist p hp hps c x y).natAbs + 1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (le_trans (by omega) (Nat.mul_le_mul_right _ hH)))
      _ = _ := by ring

end MarkedSurface

end NormalSurfaces.Conjugacy

end
