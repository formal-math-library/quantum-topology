/-
The side of a curve which may replace a curve of a maximal cut system.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.CutSide
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.StarCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGenus

/-!
# The side of a curve which replaces a curve of a cut system

Let the curve `T` replace the curve `i` of a maximal cut system and be disjoint from all its
curves.  A side of `T` off the system is a disc with holes, and exactly one of the holes goes onto
the curve `i`.  A circle in the disc about this hole again replaces the curve `i`.

## Main definitions and results

* `HandleCalculus.IsSlideChart`: the chart of a side.
* `HandleCalculus.IsSlideChart.existsUnique_hole`.
* `HandleCalculus.IsSlideChart.exists_cutVertex_circle`.
-/

open Set Function Metric Topology Canon
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {F : Type} [TopologicalSpace F] [ChartedSpace E2 F] {g n : ℕ}

/-- The map `e` of the disc with holes of radius `R` about the centres `q` is a chart of a side of
`T` off the system `x`, the hole `l` going onto the curve `idx l`. -/
structure IsSlideChart (x : CutVertex g F) (T : SimpleClosedCurve (𝓡 2) F) (idx : Fin n → Fin g)
    (q : Fin n → E2) (R : ℝ) (e : E2 → F) : Prop where
  /-- The chart is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ z ∈ holedDisc q R, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e z
  /-- It is injective inside. -/
  injOn : InjOn e (openHoledDisc q R)
  /-- The inside misses the curves. -/
  notMem : ∀ z ∈ openHoledDisc q R, (∀ l, e z ∉ (x.curve l).range) ∧ e z ∉ T.range
  /-- The outer circle goes onto `T`. -/
  image_outer : e '' sphere 0 3 = T.range
  /-- The outer circle is embedded. -/
  injOn_outer : InjOn e (sphere 0 3)
  /-- The inner circles go onto curves of the system. -/
  image_inner : ∀ l, e '' sphere (q l) R = (x.curve (idx l)).range
  /-- The inner circles are embedded. -/
  injOn_inner : ∀ l, InjOn e (sphere (q l) R)

/-- The curves of a system other than `i`, and the curve `T`. -/
def replacedSet (x : CutVertex g F) (T : SimpleClosedCurve (𝓡 2) F) (i : Fin g) : Set F :=
  T.range ∪ ⋃ (l) (_ : l ≠ i), (x.curve l).range

namespace IsSlideChart

variable {x : CutVertex g F} {T : SimpleClosedCurve (𝓡 2) F} {idx : Fin n → Fin g}
  {q : Fin n → E2} {R r : ℝ} {e : E2 → F} {i : Fin g}

/-- The inside of a side is open. -/
theorem isOpen_image (h : IsSlideChart x T idx q R e) : IsOpen (e '' openHoledDisc q R) :=
  Manifold.isOpen_image_of_isLocalDiffeomorphAt (isOpen_openHoledDisc q R) fun z hz =>
    h.isLocalDiffeomorphAt z ⟨ball_subset_closedBall hz.1, fun hm => hz.2 <| by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      exact mem_iUnion.2 ⟨l, ball_subset_closedBall hl⟩⟩

/-- The closure of the inside adds the curves of the boundary only. -/
theorem closure_image_subset [T2Space F] (h : IsSlideChart x T idx q R e) :
    closure (e '' openHoledDisc q R) ⊆
      e '' openHoledDisc q R ∪ T.range ∪ ⋃ l, (x.curve (idx l)).range := by
  have hK : IsCompact (e '' holedDisc q R) :=
    ((isCompact_closedBall _ _).diff (isOpen_iUnion fun _ => isOpen_ball)).image_of_continuousOn
      fun z hz => (h.isLocalDiffeomorphAt z hz).contMDiffAt.continuousAt.continuousWithinAt
  refine (closure_minimal (image_mono fun z hz => ?_) hK.isClosed).trans ?_
  · exact ⟨ball_subset_closedBall hz.1, fun hm => hz.2 <| by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      exact mem_iUnion.2 ⟨l, ball_subset_closedBall hl⟩⟩
  · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
    rcases (mem_closedBall.1 hz).lt_or_eq with h3 | h3
    · by_cases hm : z ∈ ⋃ l, closedBall (q l) R
      · obtain ⟨l, hl⟩ := mem_iUnion.1 hm
        refine .inr (mem_iUnion.2 ⟨l, (h.image_inner l).le (mem_image_of_mem e ?_)⟩)
        exact le_antisymm hl (not_lt.1 fun hlt => hz' (mem_iUnion.2 ⟨l, mem_ball.2 hlt⟩))
      · exact .inl (.inl (mem_image_of_mem e ⟨mem_ball.2 h3, hm⟩))
    · exact .inl (.inr (h.image_outer.le (mem_image_of_mem e (mem_sphere.2 h3))))

/-- The inside is connected. -/
theorem isPreconnected_image (h : IsSlideChart x T idx q R e) (hR : 0 < R) (hRr : R < r)
    (hq : ∀ l, ball (q l) r ⊆ ball 0 3) (hqd : Pairwise (Disjoint on fun l => ball (q l) r)) :
    IsPreconnected (e '' openHoledDisc q R) :=
  (isPreconnected_diff_closedBalls isOpen_ball (convex_ball _ _).isPreconnected hR hRr
    (fun l => .inl (hq l)) hqd).image e fun z hz =>
      (h.isLocalDiffeomorphAt z ⟨ball_subset_closedBall hz.1, fun hm => hz.2 <| by
        obtain ⟨l, hl⟩ := mem_iUnion.1 hm
        exact mem_iUnion.2 ⟨l, ball_subset_closedBall hl⟩⟩).contMDiffAt.continuousAt
          |>.continuousWithinAt

/-- If two holes go onto one curve, the inside with this curve is open. -/
theorem isOpen_union_of_two_holes [T2Space F] (h : IsSlideChart x T idx q R e)
    (hxT : ∀ l, Disjoint (x.curve l).range T.range) (hR : 0 < R) (hRr : R < r)
    (hq : ∀ l, ball (q l) r ⊆ ball 0 3) (hqd : Pairwise (Disjoint on fun l => ball (q l) r))
    {a b : Fin n} (hab : a ≠ b) (ha : idx a = i) (hb : idx b = i) :
    IsOpen (e '' openHoledDisc q R ∪ (x.curve i).range) := by
  set O := openHoledDisc q R
  set γ := x.curve i
  set Z := replacedSet x T i
  have hZ : IsClosed Z := T.isCompact_range.isClosed.union
    (isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ =>
      (x.curve l).isCompact_range.isClosed)
  have hγZ : ∀ y ∈ γ.range, y ∉ Z := fun y hy hy' => by
    rcases hy' with hy' | hy'
    · exact disjoint_left.1 (hxT i) hy hy'
    · obtain ⟨l, hl, hy'⟩ := mem_iUnion₂.1 hy'
      exact disjoint_left.1 (x.isCutSystem.1 (Ne.symm hl)) hy hy'
  have hcl : closure (e '' O) ⊆ e '' O ∪ γ.range ∪ Z := fun y hy => by
    rcases h.closure_image_subset hy with (hy | hy) | hy
    · exact .inl (.inl hy)
    · exact .inr (.inl hy)
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hy
      rcases eq_or_ne (idx l) i with he | he
      · rw [he] at hl
        exact .inl (.inr hl)
      · exact .inr (.inr (mem_iUnion₂.2 ⟨_, he, hl⟩))
  -- near a hole the points outside it are inside
  have houter : ∀ (c : Fin n) w, w ∈ ball (q c) r → R < dist w (q c) → w ∈ O := fun c w hw hwR => by
    refine ⟨hq c hw, fun hm => ?_⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 hm
    rcases eq_or_ne l c with rfl | hne
    · exact (not_le.2 hwR) hl
    · exact disjoint_left.1 (hqd hne) (closedBall_subset_ball hRr hl) hw
  have hsph : ∀ (c : Fin n), ∀ z ∈ sphere (q c) R, z ∈ holedDisc q R := fun c z hz => by
    have hzr : z ∈ ball (q c) r := closedBall_subset_ball hRr (sphere_subset_closedBall hz)
    refine ⟨ball_subset_closedBall (hq c hzr), fun hm => ?_⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 hm
    rcases eq_or_ne l c with rfl | hne
    · exact (mem_ball.1 hl).ne hz
    · exact disjoint_left.1 (hqd hne) (ball_subset_ball hRr.le hl) hzr
  refine isOpen_iff_mem_nhds.2 fun y hy => hy.elim
    (fun hy => Filter.mem_of_superset (h.isOpen_image.mem_nhds hy) subset_union_left) fun hy => ?_
  obtain ⟨z, hz, rfl⟩ := ((h.image_inner a).trans (by rw [ha])).ge hy
  obtain ⟨z', hz', hzz'⟩ := ((h.image_inner b).trans (by rw [hb])).ge hy
  -- a small disc about the point of the first hole
  obtain ⟨P, hzP, heP⟩ := h.isLocalDiffeomorphAt z (hsph a z hz)
  obtain ⟨δ₀, hδ₀, hδ₀P⟩ := Metric.isOpen_iff.1 P.open_source z hzP
  have hfar : IsClosed (e '' (sphere (q a) R \ ball z δ₀)) :=
    (((isCompact_sphere _ _).diff isOpen_ball).image_of_continuousOn fun w hw =>
      (h.isLocalDiffeomorphAt w
        (hsph a w hw.1)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  have hezfar : e z ∉ e '' (sphere (q a) R \ ball z δ₀) := fun ⟨w, ⟨hw, hw'⟩, e'⟩ =>
    hw' (h.injOn_inner a hw hz e' ▸ mem_ball_self hδ₀)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.nhds_basis_ball.mem_iff.1
    (Filter.inter_mem (Filter.inter_mem (ball_mem_nhds z hδ₀)
      (isOpen_ball.mem_nhds (closedBall_subset_ball hRr (sphere_subset_closedBall hz))))
      ((h.isLocalDiffeomorphAt z (hsph a z hz)).contMDiffAt.continuousAt.preimage_mem_nhds
        ((hfar.isOpen_compl.inter hZ.isOpen_compl).mem_nhds ⟨hezfar, hγZ _ hy⟩)))
  have hinj : InjOn e (ball z δ₀) := fun v hv w hw e' => P.toPartialEquiv.injOn (hδ₀P hv)
    (hδ₀P hw) ((heP (hδ₀P hv)).symm.trans (e'.trans (heP (hδ₀P hw))))
  have hcirc : ∀ w ∈ ball z δ, e w ∈ γ.range → dist w (q a) = R := fun w hw hwγ => by
    obtain ⟨s, hs, hse⟩ := ((h.image_inner a).trans (by rw [ha])).ge hwγ
    have hsδ : s ∈ ball z δ₀ := by_contra fun hs' => (hδsub hw).2.1 ⟨s, ⟨hs, hs'⟩, hse⟩
    exact hinj hsδ (hδsub hw).1.1 hse ▸ hs
  have hloc : ∀ w ∈ ball z δ, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e w := fun w hw =>
    ⟨P, hδ₀P (hδsub hw).1.1, heP⟩
  have hN : e '' ball z δ ∈ 𝓝 (e z) :=
    (Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_ball hloc).mem_nhds
      (mem_image_of_mem e (mem_ball_self hδ))
  -- an inside point at the second hole near it
  have hz'r : z' ∈ ball (q b) r := closedBall_subset_ball hRr (sphere_subset_closedBall hz')
  have hw' : ∃ w', w' ∈ ball (q b) r ∧ R < dist w' (q b) ∧ e w' ∈ e '' ball z δ := by
    obtain ⟨w', hw', hw''⟩ := mem_closure_iff_nhds.1
      (show z' ∈ closure (closedBall (q b) R)ᶜ by
        rw [closure_compl, interior_closedBall _ hR.ne']
        exact fun hm => (mem_ball.1 hm).ne hz')
      _ (Filter.inter_mem (isOpen_ball.mem_nhds hz'r)
        ((h.isLocalDiffeomorphAt z' (hsph b z' hz')).contMDiffAt.continuousAt.preimage_mem_nhds
          (hzz' ▸ hN)))
    exact ⟨w', hw'.1, not_le.1 hw'', hw'.2⟩
  obtain ⟨w', hw'r, hw'R, w, hw, hww'⟩ := hw'
  have hw'O := houter b w' hw'r hw'R
  have hwa : w ∈ ball (q a) R := by
    refine mem_ball.2 (not_le.1 fun hle => ?_)
    rcases hle.lt_or_eq with hlt | heq
    · obtain rfl := h.injOn (houter a w (hδsub hw).1.2 hlt) hw'O hww'
      exact disjoint_left.1 (hqd hab) (hδsub hw).1.2 hw'r
    · exact (h.notMem w' hw'O).1 i (hww' ▸ ((h.image_inner a).trans (by rw [ha])).le
        (mem_image_of_mem e (mem_sphere.2 heq.symm)))
  -- the disc inside the first hole goes inside
  have hA : e '' (ball z δ ∩ ball (q a) R) ⊆ e '' O := by
    refine (((convex_ball z δ).inter (convex_ball (q a) R)).isPreconnected.image e
      fun v hv => (hloc v hv.1).contMDiffAt.continuousAt.continuousWithinAt
      ).subset_left_of_subset_union h.isOpen_image isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure) ?_
        ⟨e w, mem_image_of_mem e ⟨hw, hwa⟩, hww' ▸ mem_image_of_mem e hw'O⟩
    rintro _ ⟨v, ⟨hv, hvR⟩, rfl⟩
    refine or_iff_not_imp_right.2 fun hc => ?_
    rcases hcl (not_not.1 hc) with (h1 | h1) | h1
    exacts [h1, absurd (hcirc v hv h1) (mem_ball.1 hvR).ne, absurd h1 (hδsub hv).2.2]
  refine Filter.mem_of_superset hN ?_
  rintro _ ⟨v, hv, rfl⟩
  rcases lt_trichotomy (dist v (q a)) R with hlt | heq | hgt
  · exact .inl (hA (mem_image_of_mem e ⟨hv, mem_ball.2 hlt⟩))
  · exact .inr (((h.image_inner a).trans (by rw [ha])).le (mem_image_of_mem e heq))
  · exact .inl (mem_image_of_mem e (houter a v (hδsub hv).1.2 hgt))

section

variable [T2Space F] (h : IsSlideChart x T idx q R e)
  (hxT : ∀ l, Disjoint (x.curve l).range T.range)
  (hy : IsPreconnected (replacedSet x T i)ᶜ)
include h hxT hy

/-- The inside with the replaced curve is not open. -/
theorem not_isOpen_union (hR : 0 < R) (hRr : R < r) (hq : ∀ l, ball (q l) r ⊆ ball 0 3)
    (hqd : Pairwise (Disjoint on fun l => ball (q l) r)) :
    ¬ IsOpen (e '' openHoledDisc q R ∪ (x.curve i).range) := fun hopen => by
  have hW : (⋃ l, (x.curve l).range)ᶜ \ T.range = e '' openHoledDisc q R := by
    refine Subset.antisymm ?_ fun y ⟨z, hz, e'⟩ => e' ▸ ⟨fun hm => ?_, (h.notMem z hz).2⟩
    · have hsub : (replacedSet x T i)ᶜ ⊆ e '' openHoledDisc q R ∪ (x.curve i).range := by
        refine hy.subset_left_of_subset_union hopen
          (isClosed_closure.union (x.curve i).isCompact_range.isClosed).isOpen_compl
          (disjoint_compl_right.mono_left (union_subset_union_left _ subset_closure))
          (fun y hyZ => or_iff_not_imp_right.2 fun hc => ?_)
          ⟨x.curve i 0, fun hm => ?_, .inr ⟨0, rfl⟩⟩
        · rcases not_not.1 hc with hc | hc
          · rcases h.closure_image_subset hc with (hc | hc) | hc
            · exact .inl hc
            · exact absurd (.inl hc) hyZ
            · obtain ⟨l, hl⟩ := mem_iUnion.1 hc
              rcases eq_or_ne (idx l) i with he | he
              · rw [he] at hl
                exact .inr hl
              · exact absurd (.inr (mem_iUnion₂.2 ⟨_, he, hl⟩)) hyZ
          · exact .inr hc
        · rcases hm with hm | hm
          · exact disjoint_left.1 (hxT i) ⟨0, rfl⟩ hm
          · obtain ⟨l, hl, hm⟩ := mem_iUnion₂.1 hm
            exact disjoint_left.1 (x.isCutSystem.1 (Ne.symm hl)) ⟨0, rfl⟩ hm
      intro y hyW
      refine (hsub fun hm => ?_).resolve_right fun hm => hyW.1 (mem_iUnion.2 ⟨i, hm⟩)
      rcases hm with hm | hm
      · exact hyW.2 hm
      · obtain ⟨l, -, hm⟩ := mem_iUnion₂.1 hm
        exact hyW.1 (mem_iUnion.2 ⟨l, hm⟩)
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      exact (h.notMem z hz).1 l hl
  exact x.maximal T hxT (hW ▸ h.isPreconnected_image hR hRr hq hqd)

/-- Exactly one hole goes onto the replaced curve. -/
theorem existsUnique_hole (hR : 0 < R) (hRr : R < r) (hq : ∀ l, ball (q l) r ⊆ ball 0 3)
    (hqd : Pairwise (Disjoint on fun l => ball (q l) r)) (hne : (openHoledDisc q R).Nonempty) :
    ∃! l, idx l = i := by
  refine existsUnique_of_exists_of_unique ?_ fun a b ha hb => by_contra fun hab =>
    h.not_isOpen_union hxT hy hR hRr hq hqd
      (h.isOpen_union_of_two_holes hxT hR hRr hq hqd hab ha hb)
  by_contra! hno
  obtain ⟨z, hz⟩ := hne
  have hnm : ∀ w ∈ e '' openHoledDisc q R, w ∉ replacedSet x T i := by
    rintro _ ⟨v, hv, rfl⟩ (hm | hm)
    · exact (h.notMem v hv).2 hm
    · obtain ⟨l, -, hm⟩ := mem_iUnion₂.1 hm
      exact (h.notMem v hv).1 l hm
  have hsub : (replacedSet x T i)ᶜ ⊆ e '' openHoledDisc q R := by
    refine hy.subset_left_of_subset_union h.isOpen_image isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure)
      (fun y hyZ => or_iff_not_imp_right.2 fun hc => ?_)
      ⟨e z, hnm _ (mem_image_of_mem e hz), mem_image_of_mem e hz⟩
    rcases h.closure_image_subset (not_not.1 hc) with (hc | hc) | hc
    · exact hc
    · exact absurd (.inl hc) hyZ
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hc
      exact absurd (.inr (mem_iUnion₂.2 ⟨_, hno l, hl⟩)) hyZ
  obtain ⟨v, hv, hve⟩ := hsub (show x.curve i 0 ∈ (replacedSet x T i)ᶜ from fun hm => by
    rcases hm with hm | hm
    · exact disjoint_left.1 (hxT i) ⟨0, rfl⟩ hm
    · obtain ⟨l, hl, hm⟩ := mem_iUnion₂.1 hm
      exact disjoint_left.1 (x.isCutSystem.1 (Ne.symm hl)) ⟨0, rfl⟩ hm)
  exact (h.notMem v hv).1 i (hve ▸ ⟨0, rfl⟩)

/-- A circle about the hole at the centre replaces the curve of this hole. -/
theorem exists_cutVertex_circle [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F]
    (o : ManifoldOrientation (𝓡 2) F) (hR : 0 < R) (hRr : R < r)
    (hq : ∀ l, ball (q l) r ⊆ ball 0 3) (hqd : Pairwise (Disjoint on fun l => ball (q l) r))
    {l₀ : Fin n} (hl₀ : idx l₀ = i) (hq0 : q l₀ = 0) {ρ : ℝ} (hρR : R < ρ) (hρ3 : ρ < 3)
    (hsep : ∀ l, ball (q l) r ⊆ ball 0 ρ ∨ Disjoint (ball (q l) r) (closedBall 0 ρ)) :
    ∃ z : CutVertex g F, (z.curve i).range = e '' sphere 0 ρ ∧
      ∀ l, l ≠ i → z.curve l = x.curve l := by
  classical
  have hρ : 0 < ρ := hR.trans hρR
  set O := openHoledDisc q R with hO
  set γ := x.curve i with hγdef
  have hsO : sphere 0 ρ ⊆ O := fun w hw => by
    refine ⟨mem_ball.2 (hw.trans_lt hρ3), fun hm => ?_⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 hm
    rcases hsep l with hs | hs
    · exact (mem_ball.1 (hs (closedBall_subset_ball hRr hl))).ne hw
    · exact disjoint_left.1 hs (closedBall_subset_ball hRr hl) (sphere_subset_closedBall hw)
  have hloc : ∀ w ∈ O, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ e w := fun w hw =>
    h.isLocalDiffeomorphAt w ⟨ball_subset_closedBall hw.1, fun hm => hw.2 <| by
      obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      exact mem_iUnion.2 ⟨l, ball_subset_closedBall hl⟩⟩
  -- the circle
  have hrs : range (starPoint (0 : E2) fun _ => ρ) = sphere 0 ρ := range_starPoint_const 0 hρ
  obtain ⟨S, hS⟩ := exists_curve_starPoint (f := e) (z := (0 : E2)) (r := fun _ => ρ)
    contDiff_const (fun _ => rfl) (fun _ => hρ)
    (fun t => hloc _ (hsO (hrs.le (mem_range_self t)))) (h.injOn.mono (hrs.le.trans hsO))
  have hSr : S.range = e '' sphere 0 ρ := by
    rw [SimpleClosedCurve.range, hS, range_comp, hrs]
  set z : Fin g → SimpleClosedCurve (𝓡 2) F := update x.curve i S with hzdef
  have hzS : z i = S := update_self _ _ _
  have hzx : ∀ l, l ≠ i → z l = x.curve l := fun l hl => update_of_ne hl _ _
  have hxS : ∀ l, Disjoint (x.curve l).range S.range := fun l => disjoint_right.2 fun w hw hwl => by
    obtain ⟨v, hv, rfl⟩ := hSr.le hw
    exact (h.notMem v (hsO hv)).1 l hwl
  have hdis : Pairwise fun a b => Disjoint (z a).range (z b).range := fun a b hab => by
    rcases eq_or_ne a i with rfl | ha
    · rw [hzS, hzx b hab.symm]
      exact (hxS b).symm
    · rcases eq_or_ne b i with rfl | hb
      · rw [hzS, hzx a hab]
        exact hxS a
      · rw [hzx a ha, hzx b hb]
        exact x.isCutSystem.1 hab
  -- the parts of the complement
  set W := (⋃ l, (z l).range)ᶜ with hWdef
  have hWiff : ∀ w, w ∈ W ↔ w ∉ S.range ∧ ∀ l, l ≠ i → w ∉ (x.curve l).range := fun w => by
    simp only [W, mem_compl_iff, mem_iUnion, not_exists]
    refine ⟨fun hw => ⟨hzS ▸ hw i, fun l hl => hzx l hl ▸ hw l⟩, fun ⟨h1, h2⟩ l => ?_⟩
    rcases eq_or_ne l i with rfl | hl
    · rw [hzS]
      exact h1
    · rw [hzx l hl]
      exact h2 l hl
  have hTW : T.range ⊆ W := fun w hw => (hWiff w).2 ⟨fun hm => by
    obtain ⟨v, hv, rfl⟩ := hSr.le hm
    exact (h.notMem v (hsO hv)).2 hw, fun l _ hm => disjoint_left.1 (hxT l) hm hw⟩
  have hγW : γ.range ⊆ W := fun w hw => (hWiff w).2 ⟨disjoint_left.1 (hxS i) hw,
    fun l hl hm => disjoint_left.1 (x.isCutSystem.1 hl) hm hw⟩
  have hRW : e '' (O \ sphere 0 ρ) ⊆ W := fun w ⟨v, hv, e'⟩ => e' ▸ (hWiff _).2 ⟨fun hm => by
    obtain ⟨v', hv', e''⟩ := hSr.le hm
    exact hv.2 (h.injOn (hsO hv') hv.1 e'' ▸ hv'), fun l _ => (h.notMem v hv.1).1 l⟩
  set A := e '' (ball 0 ρ \ ⋃ l, closedBall (q l) R) with hAdef
  set B := e '' ((ball 0 3 \ closedBall 0 ρ) \ ⋃ l, closedBall (q l) R) with hBdef
  have hAO : ball 0 ρ \ (⋃ l, closedBall (q l) R) ⊆ O \ sphere 0 ρ := fun w hw =>
    ⟨⟨ball_subset_ball hρ3.le hw.1, hw.2⟩, fun hs => (mem_ball.1 hw.1).ne hs⟩
  have hBO : (ball 0 3 \ closedBall 0 ρ) \ (⋃ l, closedBall (q l) R) ⊆ O \ sphere 0 ρ :=
    fun w hw => ⟨⟨hw.1.1, hw.2⟩, fun hs => hw.1.2 (sphere_subset_closedBall hs)⟩
  have hA : IsPreconnected A :=
    (isPreconnected_diff_closedBalls isOpen_ball (convex_ball _ _).isPreconnected hR hRr
      (fun l => (hsep l).imp_right fun hd => (hd.mono (closedBall_subset_ball hRr)
        ball_subset_closedBall)) hqd).image e fun w hw =>
        (hloc w (hAO hw).1).contMDiffAt.continuousAt.continuousWithinAt
  have hB : IsPreconnected B :=
    (isPreconnected_diff_closedBalls (isOpen_ball.sdiff isClosed_closedBall)
      (isPreconnected_diff_closedBall isOpen_ball (convex_ball _ _).isPreconnected hρ hρ3
        subset_rfl) hR hRr (fun l => (hsep l).elim
        (fun hs => .inr (disjoint_left.2 fun w hw hw' => hw'.2
          (ball_subset_closedBall (hs (closedBall_subset_ball hRr hw)))))
        fun hs => .inl (subset_sdiff.2 ⟨hq l, hs⟩)) hqd).image e fun w hw =>
        (hloc w (hBO hw).1).contMDiffAt.continuousAt.continuousWithinAt
  have hlim : ∀ (D : Set E2) (v : E2), v ∈ holedDisc q R → v ∈ closure D → e v ∈ closure (e '' D) :=
    fun D v hv hvD => ContinuousWithinAt.mem_closure_image
      (h.isLocalDiffeomorphAt v hv).contMDiffAt.continuousAt.continuousWithinAt hvD
  have hTB : T.range ⊆ closure B := fun w hw => by
    obtain ⟨v, hv, rfl⟩ := h.image_outer.ge hw
    have hv3 : v ∈ closure (ball (0 : E2) 3) := by
      rw [closure_ball _ (by norm_num : (3 : ℝ) ≠ 0)]
      exact sphere_subset_closedBall hv
    have hnot : ∀ l, v ∉ closedBall (q l) R := fun l hl =>
      (mem_ball.1 (hq l (closedBall_subset_ball hRr hl))).ne hv
    have hVo : IsOpen ((closedBall (0 : E2) ρ)ᶜ \ ⋃ l, closedBall (q l) R) :=
      isClosed_closedBall.isOpen_compl.sdiff
        (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
    refine hlim _ v ⟨sphere_subset_closedBall hv, fun hm => ?_⟩ (closure_mono (fun u hu => ?_)
      (hVo.inter_closure ⟨⟨fun hm => hρ3.not_ge (hv.symm.trans_le hm), fun hm => ?_⟩, hv3⟩))
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      exact hnot l (ball_subset_closedBall hl)
    · exact ⟨⟨hu.2, hu.1.1⟩, hu.1.2⟩
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      exact hnot l hl
  have hγA : γ.range ⊆ closure A := fun w hw => by
    obtain ⟨v, hv, rfl⟩ := ((h.image_inner l₀).trans (by rw [hl₀])).ge hw
    rw [hq0] at hv
    have hvD : v ∈ ball (0 : E2) ρ := mem_ball.2 (hv.trans_lt hρR)
    have hvr : v ∈ ball (q l₀) r := by
      rw [hq0]
      exact mem_ball.2 (hv.trans_lt hRr)
    have hnot : ∀ l, l ≠ l₀ → v ∉ closedBall (q l) R := fun l hl hm =>
      disjoint_left.1 (hqd hl) (closedBall_subset_ball hRr hm) hvr
    have hVo : IsOpen (ball (0 : E2) ρ \ ⋃ l : {l // l ≠ l₀}, closedBall (q l.1) R) :=
      isOpen_ball.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
    have hvC : v ∈ closure (closedBall (q l₀) R)ᶜ := by
      rw [closure_compl, interior_closedBall _ hR.ne', hq0]
      exact fun hm => (mem_ball.1 hm).ne hv
    refine hlim _ v ⟨ball_subset_closedBall (ball_subset_ball hρ3.le hvD), fun hm => ?_⟩
      (closure_mono (fun u hu => ?_) (hVo.inter_closure ⟨⟨hvD, fun hm => ?_⟩, hvC⟩))
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      rcases eq_or_ne l l₀ with rfl | hne
      · rw [hq0] at hl
        exact (mem_ball.1 hl).ne hv
      · exact hnot l hne (ball_subset_closedBall hl)
    · refine ⟨hu.1.1, fun hm => ?_⟩
      obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      rcases eq_or_ne l l₀ with rfl | hne
      · exact hu.2 hl
      · exact hu.1.2 (mem_iUnion.2 ⟨⟨l, hne⟩, hl⟩)
    · obtain ⟨⟨l, hl⟩, hm⟩ := mem_iUnion.1 hm
      exact hnot l hl hm
  -- the other sides
  set D := (⋃ l, (x.curve l).range)ᶜ \ T.range with hDdef
  set R' := D \ e '' O with hR'def
  have hR'W : R' ⊆ W := fun w hw => (hWiff w).2 ⟨fun hm => hw.2 (by
    obtain ⟨v, hv, rfl⟩ := hSr.le hm
    exact mem_image_of_mem e (hsO hv)), fun l _ hm => hw.1.1 (mem_iUnion.2 ⟨l, hm⟩)⟩
  have hclO : closure (e '' O) ∩ D ⊆ e '' O := fun w hw => by
    rcases h.closure_image_subset hw.1 with (hc | hc) | hc
    · exact hc
    · exact absurd hc hw.2.2
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hc
      exact absurd (mem_iUnion.2 ⟨idx l, hl⟩) hw.2.1
  have := ChartedSpace.locallyConnectedSpace E2 F
  have hDo : IsOpen D := (isClosed_iUnion_of_finite fun l =>
    (x.curve l).isCompact_range.isClosed).isOpen_compl.sdiff T.isCompact_range.isClosed
  have hR'T : IsPreconnected (R' ∪ T.range) := by
    refine isPreconnected_of_forall (T 0) fun w hw => ?_
    rcases hw with hw | hw
    swap
    · exact ⟨T.range, subset_union_right, mem_range_self 0, hw,
        isPreconnected_range T.contMDiff_toFun.continuous⟩
    set Q := connectedComponentIn D w
    have hQ : Q ⊆ R' := fun v hv => ⟨connectedComponentIn_subset _ _ hv, fun hvO => hw.2
      (isPreconnected_connectedComponentIn.subset_left_of_subset_union h.isOpen_image
        isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
        (fun u hu => or_iff_not_imp_right.2 fun hc =>
          hclO ⟨not_not.1 hc, connectedComponentIn_subset _ _ hu⟩)
        ⟨v, hv, hvO⟩ (mem_connectedComponentIn hw.1))⟩
    obtain ⟨p, hpQ, hpT⟩ : (closure Q ∩ T.range).Nonempty := by
      by_contra hne
      have hQo : IsOpen Q := hDo.connectedComponentIn
      have hsub : (⋃ l, (x.curve l).range)ᶜ ⊆ Q := by
        refine x.isCutSystem.2.isPreconnected.subset_left_of_subset_union hQo
          isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
          (fun u hu => or_iff_not_imp_right.2 fun hc => ?_)
          ⟨w, hw.1.1, mem_connectedComponentIn hw.1⟩
        have huD : u ∈ D := ⟨hu, fun hm => hne ⟨u, not_not.1 hc, hm⟩⟩
        obtain ⟨v, hvu, hvw⟩ := mem_closure_iff.1 (not_not.1 hc) _ hDo.connectedComponentIn
          (mem_connectedComponentIn huD)
        show u ∈ connectedComponentIn D w
        rw [connectedComponentIn_eq hvw, ← connectedComponentIn_eq hvu]
        exact mem_connectedComponentIn huD
      exact (connectedComponentIn_subset _ _ (hsub fun hm => by
        obtain ⟨l, hl⟩ := mem_iUnion.1 hm
        exact disjoint_left.1 (hxT l) hl (mem_range_self 0))).2 (mem_range_self 0)
    refine ⟨insert p Q ∪ T.range, union_subset (insert_subset (.inr hpT)
      (hQ.trans subset_union_left)) subset_union_right, .inr (mem_range_self 0),
      .inl (mem_insert_of_mem _ (mem_connectedComponentIn hw.1)), ?_⟩
    exact IsPreconnected.union p (mem_insert p Q) hpT (isPreconnected_connectedComponentIn
      |>.subset_closure (subset_insert p Q) (insert_subset hpQ subset_closure))
      (isPreconnected_range T.contMDiff_toFun.continuous)
  obtain ⟨p₀, hp₀γ, hp₀R⟩ : ∃ p ∈ γ.range, p ∈ closure R' := by
    by_contra! hno
    refine h.not_isOpen_union hxT hy hR hRr hq hqd (isOpen_iff_mem_nhds.2 fun w hw => hw.elim
      (fun hw => Filter.mem_of_superset (h.isOpen_image.mem_nhds hw) subset_union_left)
      fun hw => ?_)
    have hU : IsOpen (closure R' ∪ replacedSet x T i)ᶜ := (isClosed_closure.union
      (T.isCompact_range.isClosed.union (isClosed_iUnion_of_finite fun l =>
        isClosed_iUnion_of_finite fun _ => (x.curve l).isCompact_range.isClosed))).isOpen_compl
    refine Filter.mem_of_superset (hU.mem_nhds fun hm => ?_) fun u hu => ?_
    · rcases hm with hm | hm | hm
      · exact hno w hw hm
      · exact disjoint_left.1 (hxT i) hw hm
      · obtain ⟨l, hl, hm⟩ := mem_iUnion₂.1 hm
        exact disjoint_left.1 (x.isCutSystem.1 hl) hm hw
    · simp only [mem_compl_iff, mem_union, not_or] at hu
      by_contra hnot
      refine hu.1 (subset_closure ⟨⟨fun hm => ?_, fun hm => hu.2 (.inl hm)⟩,
        fun hm => hnot (.inl hm)⟩)
      obtain ⟨l, hl⟩ := mem_iUnion.1 hm
      rcases eq_or_ne l i with rfl | hne
      · exact hnot (.inr hl)
      · exact hu.2 (.inr (mem_iUnion₂.2 ⟨l, hne, hl⟩))
  have hWc : IsConnected W := by
    refine ⟨⟨T 0, hTW (mem_range_self 0)⟩, ?_⟩
    have hK₁ : IsPreconnected (B ∪ T.range) :=
      hB.subset_closure subset_union_left (union_subset subset_closure hTB)
    have hK₂ : IsPreconnected (A ∪ γ.range) :=
      hA.subset_closure subset_union_left (union_subset subset_closure hγA)
    have hK₃ : IsPreconnected (insert p₀ (R' ∪ T.range)) :=
      hR'T.subset_closure (subset_insert _ _)
        (insert_subset (closure_mono subset_union_left hp₀R) subset_closure)
    have hK : IsPreconnected ((insert p₀ (R' ∪ T.range) ∪ (A ∪ γ.range)) ∪ (B ∪ T.range)) :=
      IsPreconnected.union (T 0) (.inl (mem_insert_of_mem _ (.inr (mem_range_self 0))))
        (.inr (mem_range_self 0))
        (IsPreconnected.union p₀ (mem_insert _ _) (.inr hp₀γ) hK₃ hK₂) hK₁
    convert hK using 1
    refine Subset.antisymm (fun w hw => ?_) ?_
    · by_cases hwT : w ∈ T.range
      · exact .inr (.inr hwT)
      by_cases hwγ : w ∈ γ.range
      · exact .inl (.inr (.inr hwγ))
      obtain ⟨h1, h2⟩ := (hWiff w).1 hw
      have hwD : w ∈ D := ⟨fun hm => by
        obtain ⟨l, hl⟩ := mem_iUnion.1 hm
        rcases eq_or_ne l i with rfl | hne
        · exact hwγ hl
        · exact h2 l hne hl, hwT⟩
      by_cases hwO : w ∈ e '' O
      swap
      · exact .inl (.inl (mem_insert_of_mem _ (.inl ⟨hwD, hwO⟩)))
      obtain ⟨v, hv, rfl⟩ := hwO
      rcases lt_trichotomy (dist v 0) ρ with hlt | heq | hgt
      · exact .inl (.inr (.inl (mem_image_of_mem e ⟨mem_ball.2 hlt, hv.2⟩)))
      · exact absurd (hSr.ge (mem_image_of_mem e (mem_sphere.2 heq))) h1
      · exact .inr (.inl (mem_image_of_mem e ⟨⟨hv.1, fun hm => hgt.not_ge hm⟩, hv.2⟩))
    · refine union_subset (union_subset (insert_subset (hγW hp₀γ) (union_subset hR'W hTW))
        (union_subset ?_ hγW)) (union_subset ?_ hTW)
      · exact (image_mono hAO).trans hRW
      · exact (image_mono hBO).trans hRW
  -- genus
  let Sc : ClosedOrientedManifold 2 := { carrier := F, orientation := o }
  have : ConnectedSpace Sc.carrier := ‹ConnectedSpace F›
  obtain ⟨a, -⟩ := CutVertex.exists_diffeomorph_standardSurface (S := Sc) x
  have hχ := (StandardSurface.hasEulerChar_surface g).of_homeomorph a.toHomeomorph.symm
  exact ⟨⟨z, ⟨hdis, hWc⟩, IsCutSystem.not_isPreconnected_compl_sdiff (S := Sc) ⟨hdis, hWc⟩ hχ⟩,
    (congrArg SimpleClosedCurve.range hzS).trans hSr, hzx⟩

end

end IsSlideChart

end HandleCalculus

end
