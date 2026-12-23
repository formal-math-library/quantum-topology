import Canon.TangleGeneral.Higher.Proofs.Birth.StarChart
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightFrameMember
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightStage

/-!
# The members of the straight stage

Where one of the slopes of a frame reads the horizontal coordinates with a time, the graph at each
time of the straight path has at each parameter a birth chart: a sheet over the axis through the
centre, with the profile of that time along it.  So its members are stars when this profile is a
star fold over the intervals of the two last directions and the axis over it lies in the box.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.exists_isBirthChart`: the charts.
* `TangleGeneral.Higher.IsStraightFrame.isStarMember_frameGraph`: the stars.
-/

open Matrix Set HigherBord HigherTangle
open CobordismGeneral (axisRestriction)
open CobordismLow.Sites (IsStarFold spanFold)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart points)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l : ℕ} {p : Fin (n + 1)} {kk : Fin (k + (n + 1)) → ℕ} {ι : Type} [Fintype ι]
  {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i l} {ax : Fin (k + n)}

namespace StraightFrame

/-- The point of the axis at a time over a value of the axis coordinate. -/
def axisPoint (ax : Fin (k + n)) (F : StraightFrame k n i l) (τ Y : ℝ) (u : Fin (l + 1) → ℝ) :
    Fin (k + (n + 1)) → ℝ :=
  let z := F.lift u (straightPathAxis (F.rows u) (F.axis u) (pieceClock 1 τ))
  Fin.snoc (F.centre u + ((Y - F.centre u ax) / z ax) • z) (F.profileAt τ Y u)

end StraightFrame

namespace IsStraightFrame

variable (h : IsStraightFrame R F) (hn : 0 < n) (hp : (p : ℕ) = i)
  (hax : (ax : ℕ) + 1 = k + n) (a₀ : ι) {s : ExtSimplex l}
  (hR : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) →
    ∀ x, (R s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
include h hn hp hax hR

/-- **At each time the member has a chart**, with the profile of the time along the axis. -/
theorem exists_isBirthChart (w : Fin (l + 1) → ℝ) (J : ∀ a, IntSimplex (kk a) l) :
    ∃ dom φ G sh,
      IsBirthChart (l := 0) p
          (memberOverPoint (planeGraphSet F.centre F.plane (F.timedHeight ax w) J) s) dom φ G sh ∧
        (∀ Y, axisRestriction (fun x ↦ G (x, (ExtSimplex.vertex (l := 0) 0).1)) p Y =
          F.profileAt (StraightFrame.moveTime w s.1) Y s.1) ∧
        ∀ Y, ((Pi.single p Y, (ExtSimplex.vertex (l := 0) 0).1) ∈ dom ↔
            (F.axisPoint ax (StraightFrame.moveTime w s.1) Y s.1, s) ∈ boxFamily J) := by
  set τ := StraightFrame.moveTime w s.1
  set v := straightPathAxis (F.rows s.1) (F.axis s.1) (pieceClock 1 τ)
  obtain ⟨c₀, e, T, G, σ, he, hc₀, hTe, hsheet, hP₀, hT, hF, hG⟩ :=
    h.exists_memberSheet hp hn hR hax w 0
  refine ⟨_, _, _, σ, hsheet.isBirthChart_planeGraph hTe hP₀ hT (fun x ↦ hF x _),
    fun Y ↦ congrFun (hG _) Y, fun Y ↦ ?_⟩
  have hpos : c₀ + T (Pi.single p Y) = F.centre s.1 +
      ((Y - F.centre s.1 ax) / F.lift s.1 v ax) • F.lift s.1 v := by
    rw [CobordismGeneral.single_eq_smul, map_smul, hTe, hc₀, he,
      hR (Fin.last i) ax (by simp; omega) (by simp; omega)]
    module
  have heq : axisSheet p (affineBase (fun _ : Fin 1 → ℝ ↦ c₀) fun _ ↦ e) (fun _ ↦ T) G
      (Pi.single p Y, (ExtSimplex.vertex (l := 0) 0).1) = F.axisPoint ax τ Y s.1 := by
    funext r
    induction r using Fin.lastCases with
    | last =>
      refine (IsAxisSheet.axisSheet_last _).trans ((congrFun (hG _) Y).trans ?_)
      simp [StraightFrame.axisPoint, τ]
    | cast r =>
      refine (congrFun ((IsAxisSheet.horizontal_axisSheet_const hTe _ _).trans hpos) r).trans ?_
      simp [StraightFrame.axisPoint, v]
  show (axisSheet p _ _ _ (Pi.single p Y, _), s) ∈ boxFamily J ↔ _
  rw [heq]

omit hp in
/-- **A point of the axis in the box is over the span** of the profile. -/
theorem mem_spanFold_of_axisPoint_mem (w : Fin (l + 1) → ℝ) {J : ∀ a, IntSimplex (kk a) l} {Y : ℝ}
    (hb : (F.axisPoint ax (StraightFrame.moveTime w s.1) Y s.1, s) ∈ boxFamily J) :
    Y ∈ spanFold (lastTwoIntervals J)
      (fun z ↦ F.profileAt (StraightFrame.moveTime w z.2.1) z.1 z.2.1) s := by
  have hax₁ : axisDir k n = ax.castSucc := Fin.ext (by simp [axisDir]; omega)
  intro r
  fin_cases r
  · have := hb (axisDir k n)
    rw [hax₁] at this
    simp only [StraightFrame.axisPoint, Fin.snoc_castSucc] at this
    obtain ⟨hcone, -, -⟩ := h.straightPath_mem (StraightFrame.moveTime w s.1) s.1
    set v := straightPathAxis (F.rows s.1) (F.axis s.1)
      (pieceClock 1 (StraightFrame.moveTime w s.1))
    have hne : F.lift s.1 v ax ≠ 0 :=
      (hR (Fin.last i) ax (by simp; omega) (by simp; omega) v) ▸ (hcone a₀).2.1.ne'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hne,
      add_sub_cancel] at this
    rw [← hax₁] at this
    exact this
  · have := hb (Fin.last (k + n))
    simp only [StraightFrame.axisPoint] at this
    erw [Fin.snoc_last] at this
    exact this

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {kk' : Fin (k + (n + 1)) → ℕ} {w : Fin (l + 1) → ℝ} {J : ∀ a, IntSimplex (kk a) l}
  {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) kk' l}
  {α : TwistAction k (n + 1) V}

/-- **The members are stars** when the profile of the time is a star fold over the intervals of
the two last directions and the axis over it lies in the box. -/
theorem isStarMember_frameGraph (hJ : IsPlanePlaced F.centre F.plane (F.timedHeight ax w) J)
    (o : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))
    (ho : ∀ t, o t ∈ fibre ρ.M t)
    (hU : ∀ t : ExtSimplex l, IsSourcePlane (F.plane t.1) ax
      (pathStart (markProj π V) (ρ.label ⟨(o t, t), ho t⟩)))
    (hc : HasMemberCharts (frameGraph h hJ α ρ o ho hU).toPBordSimplex p)
    (hstar : IsStarFold (lastTwoIntervals J)
      (fun z ↦ F.profileAt (StraightFrame.moveTime w z.2.1) z.1 z.2.1)
      (spanFold (lastTwoIntervals J)
        fun z ↦ F.profileAt (StraightFrame.moveTime w z.2.1) z.1 z.2.1))
    (hin : ∀ Y, (Y, s) ∈ {z : ℝ × ExtSimplex l | z.1 ∈ spanFold (lastTwoIntervals J)
        (fun z ↦ F.profileAt (StraightFrame.moveTime w z.2.1) z.1 z.2.1) z.2} →
      (F.axisPoint ax (StraightFrame.moveTime w s.1) Y s.1, s) ∈ boxFamily J) :
    IsStarMember (simplexMembers (frameGraph h hJ α ρ o ho hU) s) := by
  obtain ⟨dom, φ, G, sh, hchart, hG, hdom⟩ := h.exists_isBirthChart hn hp hax a₀ hR w J
  exact isStarMember_of_isStarFold (frameGraph h hJ α ρ o ho hU) hn hc hchart hstar hG fun Y ↦
    (hdom Y).trans ⟨fun hb ↦ h.mem_spanFold_of_axisPoint_mem hn hax a₀ hR w hb, hin Y⟩

end IsStraightFrame

end TangleGeneral.Higher
