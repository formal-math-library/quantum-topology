import Canon.TangleGeneral.Higher.Proofs.Birth.SlotSide
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.FrameWalls
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.InNewPart

/-!
# The slot of a straight start

The horizontal points of the member of a straight frame at a time are the points of its axis where
the profile of the time is critical.  Over the intervals of a straight start these are, at the time
zero, on the sides of the intervals of the point over the centre.  So the slot of the graph there is
that of the point over the centre.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.exists_critical_of_horizontal`: **horizontal points.**
* `TangleGeneral.Higher.IsStraightStart.critical_sides`: **they are on the sides of the centre.**
* `TangleGeneral.Higher.IsStraightStart.slotAt_startPoint`: **so the slots agree.**
* `TangleGeneral.Higher.IsStraightStart.sideOf_startPoint`: **the sides are those of the slot.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle
open CobordismGeneral (axisRestriction)
open CobordismLow.Sites (IsStraightFold spanFold)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous
open TangleGeneral.Generation (IsBetween side slotAt side_eq_one_iff OffBoundary newPart)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in the file of the frames.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Start

variable {k n i l : ℕ} {ι : Type} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i l} (h : IsStraightFrame R F) {ax : Fin (k + n)} {a₀ : ι}
  (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
  (hR : ∀ (t : ExtSimplex l) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R t.1 a₀ *ᵥ x) a = F.lift t.1 x r)
  {p : Fin (n + 1)} (hp : (p : ℕ) = i) {K' : Fin (k + (n + 1)) → ℕ}
  {J : ∀ b, IntSimplex (K' b) l}

include h hax hn hR hp in
/-- **A horizontal point of the member at a time is on the axis**, where the profile of the time is
critical. -/
theorem IsStraightFrame.exists_critical_of_horizontal (w : Fin (l + 1) → ℝ)
    (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K' l)
    (hM : σ.M = planeGraphSet F.centre F.plane (F.timedHeight ax w) J)
    {y : Fin (k + (n + 1)) → ℝ} {s : ExtSimplex l} (hy : ((0 : Fin 0 → ℝ), y, s) ∈ σ.M)
    (hor : ∀ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), y, s), v.2 (Fin.last (k + n)) = 0) :
    ∃ Y, y = F.axisPoint ax (StraightFrame.moveTime w s.1) Y s.1 ∧
      deriv (fun X ↦ F.profileAt (StraightFrame.moveTime w s.1) X s.1) Y = 0 := by
  set τ := StraightFrame.moveTime w s.1
  set o : ExtSimplex 0 := ExtSimplex.vertex 0
  obtain ⟨dom, φ, G, sg, T, hch, hφ₀, hG, -⟩ :=
    h.exists_chart_straightData hp hn hax a₀ (s := s) (hR s) w J
  rw [← hM] at hch
  obtain ⟨V, dom', φ', F', sh', -, hyV, -, hc, -, hF', -, hq⟩ :=
    exists_isBirthChart_near σ isOpen_univ (s₀ := s) (W₀ := univ) (by simpa using hch)
      isCompact_singleton (subset_univ {y}) fun _ e' ↦ (mem_singleton_iff.1 e').symm ▸ hy
  obtain ⟨x, hx, rfl⟩ := (hc.mem_iff y s).1 ⟨hy, hyV y rfl⟩
  have hcrit : fderiv ℝ (fun u ↦ F' (u, s.1)) x = 0 := ContinuousLinearMap.ext fun v ↦ by
    obtain ⟨u, hu, eu⟩ : fderiv ℝ (fun x ↦ φ' (x, s.1)) x v ∈
        verticalCoords σ.M ((0 : Fin 0 → ℝ), φ' (x, s.1), s) := by
      rw [hc.verticalCoords_eq_range inter_subset_left hx]
      exact ⟨_, rfl⟩
    have := hor u hu
    rw [show u.2 = _ from eu, hc.fderiv_coord hx _ fun x hx ↦ hc.last_eq _ hx] at this
    simpa using this
  obtain ⟨hsingle, hd⟩ := (hc.critical_iff s.1).1 hcrit
  obtain ⟨hxo, hφ⟩ := hq _ hx rfl
  refine ⟨x p, hφ.trans ?_, ?_⟩
  · rw [hsingle, Pi.single_eq_same]
    exact hφ₀ _
  · have e' : axisRestriction (fun u ↦ F' (u, s.1)) p = fun X ↦ F.profileAt τ X s.1 := by
      rw [show (fun u ↦ F' (u, s.1)) = fun u ↦ _ from funext hF']
      exact funext hG
    rwa [e'] at hd

namespace IsStraightStart

variable {K : Fin (k + (n + 1)) → ℕ} {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
  {ζ : (Fin (l + 1) → ℝ) → ℝ} (hS : IsStraightStart p ax σ J ζ F)
include hS h hax hn hR hp

/-- **The critical points of the axis at the time zero are on the sides of the point over the
centre**, over the span of the axis. -/
theorem critical_sides (hRc : ∀ a b, Continuous fun t : ExtSimplex l ↦ R t.1 a₀ a b)
    {s : ExtSimplex l} {Y : ℝ}
    (hY : Y ∈ Icc ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s))
    (hd : deriv (fun X ↦ F.profile (X, s.1)) Y = 0) (r : Fin (k + (n + 1))) (j : Fin (K' r + 1)) :
    (sideOf (F.startPoint ax r) (J r) j = true → F.axisPoint ax 0 Y s.1 r ≤ (J r).a j s) ∧
      (sideOf (F.startPoint ax r) (J r) j = false →
        (J r).b j s ≤ F.axisPoint ax 0 Y s.1 r) := by
  obtain ⟨hdown, hcax, hin, hsur, hlast⟩ := hS.spec h hax hn hR hp
  obtain ⟨t₁, t₂, hμ⟩ := hS.fold
  have hv := h.critical_mem_window_start hax hn hR hp hS.alongEnd hS.centre_mem hμ hdown s
  have hside : ∀ b, ∀ j, (sideOf (F.startPoint ax b) (J b) j = true →
        F.startPoint ax b s < (J b).a j s) ∧
      (sideOf (F.startPoint ax b) (J b) j = false → (J b).b j s < F.startPoint ax b s) := by
    intro b j
    rcases eq_or_ne b (Fin.last (k + n)) with rfl | hb
    · exact hlast.sideOf_spec (hsur.continuous _) s j
    · exact (hsur.avoids b hb).sideOf_spec (hsur.continuous b) s j
  have hcast : ∀ r : Fin (k + n), F.startPoint ax r.castSucc s = F.centre s.1 r := fun r ↦
    Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ r
  induction r using Fin.lastCases with
  | last =>
    have e : F.axisPoint ax 0 Y s.1 (Fin.last (k + n)) = F.profile (Y, s.1) := by
      simp [StraightFrame.axisPoint, StraightFrame.profileAt, pieceClock_zero]
    have hval : F.startPoint ax (Fin.last (k + n)) s = F.profile (F.centre s.1 ax, s.1) :=
      Fin.snoc_last (α := fun _ ↦ ℝ) _ _
    have hc := critical_side_straightFold hμ (hdown s).1 hv hd j
    exact ⟨fun e' ↦ e.le.trans (hc.1 (hval ▸ (hside _ j).1 e')).le,
      fun e' ↦ (hc.2 (hval ▸ (hside _ j).2 e')).le.trans e.ge⟩
  | cast r =>
    rcases eq_or_ne ((r : ℕ) + 1) (k + n) with hr | hr
    · obtain rfl : r = ax := Fin.ext (by omega)
      have hax' : (r.castSucc : Fin (k + (n + 1))) = axisDir k n :=
        Fin.ext (by simp [axisDir]; omega)
      obtain ⟨⟨h₁, h₂⟩, -⟩ := mem_of_deriv_nonpos_straightFold hμ (hdown s).1 hv hd.le
      obtain ⟨⟨h₃, h₄⟩, -⟩ :=
        mem_of_deriv_nonpos_straightFold hμ (hdown s).1 hv (hdown s).2
      have e : F.axisPoint r 0 Y s.1 r.castSucc = Y := by
        rw [h.axisPoint_zero hax hn hR hRc s Y r]
        show (F.centre s.1 - F.centre s.1 r • F.unitSpeed r 0 s.1) r +
          Y * F.unitSpeed r 0 s.1 r = Y
        simp [h.unitSpeed_axis hax hn hR]
      have hfirst : (J r.castSucc).b j s ≤ t₁ s ∨ t₂ s ≤ (J r.castSucc).a j s := by
        revert j
        rw [hax']
        exact fun j ↦ hμ.first s j
      have hlt := (J r.castSucc).lt j s
      rw [e]
      refine ⟨fun e' ↦ ?_, fun e' ↦ ?_⟩
      · rcases hfirst with e'' | e''
        · linarith [hcast r ▸ (hside _ j).1 e']
        · linarith
      · rcases hfirst with e'' | e''
        · linarith
        · linarith [hcast r ▸ (hside _ j).2 e']
    · obtain ⟨B, hB, hl, hr'⟩ := h.exists_isWalled_start hax hn hR hp hS.alongEnd
        (hS.centre_mem s) hRc (hS.margins s) (side := fun b ↦ sideOf (F.startPoint ax b) (J b))
        fun r _ j ↦ by
          have := hside r.castSucc j
          rwa [hcast r] at this
      have hY' : Y ∈ Icc B.left B.right := by rwa [hl, hr']
      rw [h.axisPoint_zero hax hn hR hRc s Y r]
      set P := (h.saddlePath hax hn hR hRc).member (s, (0 : unitInterval))
        (fun a b ↦ (J a).a b s) fun a b ↦ (J a).b b s
      show (_ → P.base Y r ≤ P.lo r.castSucc j) ∧ (_ → P.hi r.castSucc j ≤ P.base Y r)
      have := r.isLt
      by_cases hrow : IsLowerRow p r
      · have hg := hB.gap_nonneg
        exact ⟨fun e ↦ by linarith [(hB.row r hrow j Y hY').1 e],
          fun e ↦ by linarith [(hB.row r hrow j Y hY').2 e]⟩
      · have hun : IsUnread p r := by
          have : (r : ℕ) + 1 < k + n := lt_of_le_of_ne r.isLt hr
          simp only [IsLowerRow, IsUnread] at hrow ⊢
          omega
        have hroom : 0 ≤ B.room := by
          refine (abs_nonneg _).trans (hB.confined 0 (zero_mem _) (fun r' hr' ↦ ?_) ?_ r hun)
          · simp only [Pi.zero_apply, abs_zero]
            obtain ⟨n₁, n₂⟩ := hB.row_span r' hr' Y hY'
            have := (J r'.castSucc).lt 0 s
            have := (J r'.castSucc).b_mono 0 (Fin.last _) (Fin.zero_le _) s
            change -B.width ≤ (J r'.castSucc).a 0 s - _ at n₁
            change (J r'.castSucc).b (Fin.last _) s - _ ≤ B.width at n₂
            linarith
          · simp only [map_zero, abs_zero]
            obtain ⟨n₁, n₂⟩ := hB.high Y hY'
            have := (J (Fin.last (k + n))).lt 0 s
            have := (J (Fin.last (k + n))).b_mono 0 (Fin.last _) (Fin.zero_le _) s
            change (J (Fin.last (k + n))).b (Fin.last _) s - _ ≤ B.height at n₁
            change _ - (J (Fin.last (k + n))).a 0 s ≤ B.height at n₂
            linarith
        exact ⟨fun e ↦ by linarith [(hB.avoid r hun j Y hY').1 e],
          fun e ↦ by linarith [(hB.avoid r hun j Y hY').2 e]⟩

end IsStraightStart

end Start

variable {k n i : ℕ}

/-- **Points on the sides of surrounded ones have their slot**, when they are between the
intervals. -/
theorem slotAt_eq_of_sides {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {m : ℕ}
    {I : ∀ b, IntSimplex (d.unop b).len m} {c : Fin (k + (n + 1)) → ExtSimplex m → ℝ}
    (hc : ∀ b, Continuous (c b)) (hav : ∀ b, Avoids (c b) (I b)) {s : ExtSimplex m}
    {y : Fin (k + (n + 1)) → ℝ} (hy : ∀ b, IsBetween (I b) s (y b))
    (hside : ∀ b j, (sideOf (c b) (I b) j = true → y b ≤ (I b).a j s) ∧
      (sideOf (c b) (I b) j = false → (I b).b j s ≤ y b)) :
    slotAt I s y = slotAt I s fun b ↦ c b s := by
  funext b
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ ?_))
  suffices e : side (I b) s (y b) j = side (I b) s (c b s) j from
    congrArg (Fin.castOrderIso (TangleGeneral.Generation.two_eq_len b)) e
  have hb : ∀ t, IsBetween (I b) t (c b t) := fun t j hj ↦
    (hav b t j).elim (fun e ↦ e.not_ge hj.1) fun e ↦ e.not_ge hj.2
  have h₁ := sideOf_eq_true_iff hb (hc b) s j
  have h₂ : sideOf (c b) (I b) j = true ↔ side (I b) s (y b) j = 1 := by
    rw [side_eq_one_iff (hy b)]
    refine ⟨fun e ↦ ((hside b j).1 e).trans_lt ((I b).lt j s), fun e ↦ ?_⟩
    by_contra hf
    exact ((hside b j).2 (Bool.eq_false_iff.2 hf)).not_gt e
  have h₃ := h₂.symm.trans h₁
  omega

section Graph

variable {ι : Type} [Fintype ι] {ax : Fin (k + n)} {a₀ : ι}
  (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n) {p : Fin (n + 1)} (hp : (p : ℕ) = i)
  {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {V : Type} [TopologicalSpace V]
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {R : (Fin (L.unop.len + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i L.unop.len} (h : IsStraightFrame R F)
  (hR : ∀ (t : ExtSimplex L.unop.len) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
    (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R t.1 a₀ *ᵥ x) a = F.lift t.1 x r)
  (hRc : ∀ a b, Continuous fun t : ExtSimplex L.unop.len ↦ R t.1 a₀ a b)
  {K : Fin (k + (n + 1)) → ℕ} {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K L.unop.len}
  {ζ : (Fin (L.unop.len + 1) → ℝ) → ℝ} {J : ∀ b, IntSimplex (d.unop b).len L.unop.len}
  (hS : IsStraightStart p ax σ J ζ F)
  (hJ : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 0) J)
  {α : TwistAction k (n + 1) V} {kk' : Fin (k + (n + 1)) → ℕ}
  {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) kk' L.unop.len}
  {o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))}
  {ho : ∀ u, o u ∈ fibre ρ.M u}
  {hU : ∀ u : ExtSimplex L.unop.len, IsSourcePlane (F.plane u.1) ax
    (pathStart (markProj π V) (ρ.label ⟨(o u, u), ho u⟩))}

include hax hn hR hp hRc hS in
/-- **The horizontal points of the graph at the start have the slot of the point over the
centre.** -/
theorem IsStraightStart.slotAt_startPoint {y : Fin (k + (n + 1)) → ℝ}
    {s : ExtSimplex L.unop.len}
    (hy : (horizontalMarking (pathStart (markProj π V))).IsPoint (K := d) (L := L)
      (frameGraph h hJ α ρ o ho hU) y s) :
    slotAt J s y = slotAt J s fun b ↦ F.startPoint ax b s := by
  obtain ⟨Y, rfl, hd⟩ := h.exists_critical_of_horizontal hax hn hR hp (fun _ ↦ 0)
    (frameGraph h hJ α ρ o ho hU).toPBordSimplex rfl hy.1 hy.2
  have hw : StraightFrame.moveTime (fun _ ↦ 0) s.1 = (0 : ℝ) := by
    simp [StraightFrame.moveTime, acrossScale_zero]
  rw [hw] at hd hy ⊢
  have hd' : deriv (fun X ↦ F.profile (X, s.1)) Y = 0 := by
    simpa [StraightFrame.profileAt, pieceClock_zero] using hd
  have hb := (horizontalMarking (pathStart (markProj π V))).isBetween hy
  have hbox := (horizontalMarking (pathStart (markProj π V))).mem_box hy (axisDir k n)
  have hax' : (ax.castSucc : Fin (k + (n + 1))) = axisDir k n :=
    Fin.ext (by simp [axisDir]; omega)
  have hYax : F.axisPoint ax 0 Y s.1 (axisDir k n) = Y := by
    rw [← hax', h.axisPoint_zero hax hn hR hRc s Y ax]
    show (F.centre s.1 - F.centre s.1 ax • F.unitSpeed ax 0 s.1) ax +
      Y * F.unitSpeed ax 0 s.1 ax = Y
    simp [h.unitSpeed_axis hax hn hR]
  obtain ⟨-, -, -, hsur, hlast⟩ := hS.spec h hax hn hR hp
  refine slotAt_eq_of_sides hsur.continuous (fun b ↦ ?_) hb fun b j ↦
    hS.critical_sides h hax hn hR hp hRc (hYax ▸ Ioo_subset_Icc_self hbox) hd' b j
  rcases eq_or_ne b (Fin.last (k + n)) with rfl | hne
  exacts [hlast, hsur.avoids b hne]

end Graph

section Slot

variable {m : ℕ} {ι : Type} [Fintype ι] {ax : Fin (k + (m + 1))} {a₀ : ι}
  (hax : (ax : ℕ) + 1 = k + (m + 1)) {p : Fin (m + 2)} (hp : (p : ℕ) = i)
  {X : Type} [TopologicalSpace X] {π : C(X, Plane k (m + 2))}
  {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L L' : SimplexCategoryᵒᵖ}
  {R : (Fin (L.unop.len + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + (m + 1))) ℝ}
  {F : StraightFrame k (m + 1) i L.unop.len} (h : IsStraightFrame R F)
  (hR : ∀ (t : ExtSimplex L.unop.len) (a : Fin (i + 1)) (r : Fin (k + (m + 1))),
    i + 1 ≤ m + 1 + a → (r : ℕ) = k + (m + 1) + a - (i + 1) →
      ∀ x, (R t.1 a₀ *ᵥ x) a = F.lift t.1 x r)
  (hRc : ∀ a b, Continuous fun t : ExtSimplex L.unop.len ↦ R t.1 a₀ a b)
  {K : Fin (k + (m + 2)) → ℕ} {σ : PBordSimplex 0 (m + 2) (k + (m + 2)) K L.unop.len}
  {ζ : (Fin (L.unop.len + 1) → ℝ) → ℝ} {J : ∀ b, IntSimplex (d.unop b).len L.unop.len}
  (hS : IsStraightStart p ax σ J ζ F)
  {G₀ : MarkCondition k (m + 2) (Mark k (m + 1))}
  {U : Local.Sub (markedTangles π (Mark k (m + 1)))}
  (hs : IsCentredStep (newMarking π G₀) U)
  (hJ : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 0) J)
  {α : TwistAction k (m + 2) (Mark k (m + 1))} {kk' : Fin (k + (m + 2)) → ℕ}
  {ρ : LabelledSimplex (r := 0) (e := k) (n := m + 2) (pathStart (markProj π (Mark k (m + 1))))
    kk' L.unop.len}
  {o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (m + 2))))}
  {ho : ∀ u, o u ∈ fibre ρ.M u}
  {hU : ∀ u : ExtSimplex L.unop.len, IsSourcePlane (F.plane u.1) ax
    (pathStart (markProj π (Mark k (m + 1))) (ρ.label ⟨(o u, u), ho u⟩))}

include hax hR hp hRc hS in
/-- **The intervals of a straight start are on the sides of the slot of its graph**: about the
point over the centre those of the start of the slot are about the origin. -/
theorem IsStraightStart.sideOf_startPoint
    {Z : ((markedTangles π (Mark k (m + 1))).obj d).Subcomplex}
    (hmem : frameGraph h hJ α ρ o ho hU ∈ (Z ⊓ newPart hs.mem_of_simplicial d :
      ((markedTangles π (Mark k (m + 1))).obj d).Subcomplex).obj L)
    {t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d}
    (ht : ((hs.middleSlot Z).app L ⟨_, hmem⟩ :
      OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d) = t)
    (r : Fin (k + (m + 2))) :
    sideOf (F.startPoint ax r) (J r) =
      sideOf (fun _ : ExtSimplex L'.unop.len ↦ (0 : ℝ)) (startIntervals t.1 r) := by
  obtain ⟨⟨y, s⟩, hy⟩ := hs.exists_point ⟨_, hmem.2⟩
  have hn : 0 < m + 1 := Nat.succ_pos m
  obtain ⟨-, -, -, hsur, hlast⟩ := hS.spec h hax hn hR hp
  have hb : ∀ b t, IsBetween (J b) t (F.startPoint ax b t) := fun b t j hj ↦
    (show Avoids (F.startPoint ax b) (J b) by
      rcases eq_or_ne b (Fin.last (k + (m + 1))) with rfl | hne
      exacts [hlast, hsur.avoids b hne]) t j |>.elim (fun e ↦ e.not_ge hj.1) fun e ↦ e.not_ge hj.2
  exact sideOf_eq_startIntervals t.1 hb hsur.continuous
    ((hS.slotAt_startPoint (α := α) (hU := hU) hax hn hp h hR hRc hJ hy.1).symm.trans
      (hs.slotAt_eq_of_middleSlot ⟨_, hmem⟩ ht hy)) r

end Slot

end TangleGeneral.Higher

end
