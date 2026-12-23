import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.DrawnStrips
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.StripScales
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TurnedCurves

/-!
# The strips of the second drawing of a turning family

Round the coupons of the second drawing of a turning family there are strips with scales and
angles, so that the curves with turned frames are those of the drawing with the legs in the strips
turned by the angles.

## Main statements

* `Canon.Skein.RibbonLevel.TurningFamily.exists_turned_strips`
-/

noncomputable section

open CategoryTheory Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Skein.RibbonLevel

universe u v

open RibbonGraphCategory (cubePoint)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V (𝓡 2) Plane} {T T' : SkeinDiagram X Y}

namespace TurningFamily

variable (F : TurningFamily T T') (S : F.graph.Shelling) {g' : ℝ → TurningTime}
  (hg' : Continuous g') {s' : ℝ}

/-- The separate time of a turning family is flat. -/
def straightTime (hs' : g' s' = .inr ()) : F.path.FlatTime F.frames (g' s') where
  corner := F.endCorner
  width := F.endWidth
  height := F.endHeight
  isFlatSquare c := by
    rw [show turningPathTime (g' s') = 1 by simp [hs', turningPathTime]]
    exact F.isFlatSquare_end c
  frame_eq c ρ := by rw [hs']; exact F.frame_straight c ρ

variable {g : ℝ → TurningTime} (hg : Continuous g) {s : ℝ} {l l' : List (TangleEnd V)}
  {d : SlicedTangle V (CouponColour V) l l'}

/-- The strips of the second drawing, with scales and angles, and the curves with turned frames
by them. -/
theorem exists_turned_strips (hs : g s = .inl 1) (hs' : g' s' = .inr ())
    (hd : IsDrawing (T'.picture.map cubePoint) d) :
    ∃ (Z : ∀ c, CouponStrip ((diagramStrands T).label c))
      (r ρ μ : Fin (diagramStrands T).numCoupons → ℝ) (gap : ℝ)
      (ψ : Fin (diagramStrands T).numCoupons → ℝ → ℝ),
      0 < gap ∧ (∀ c, (S.family g' hg').IsStrip s' c (Z c)) ∧
      (∀ c, (Z c).IsScale (r c) gap (ρ c) (μ c)) ∧
      (∀ c y₀, (Z c).IsAngle (r c) gap (μ c) (F.turns c) y₀ fun y => ψ c (y - y₀)) ∧
      (∀ c c', c ≠ c' →
        (Z c).radius + (Z c').radius < |(Z c).centre 1 - (Z c').centre 1|) ∧
      (∀ c q, ∀ t ∈ Icc (0 : ℝ) 1,
        |((S.family g' hg').curve q s' t).1 1 - (Z c).centre 1| ≤ (Z c).radius →
        ∀ p, (Z c).OnStrand ((S.family g' hg').curve q s' t).1 (.inr p) →
          (S.family g hg).curve q s t =
            ((Z c).centre + turnVector (ψ c (((S.family g' hg').curve q s' t).1 1 - (Z c).centre 1))
                (((S.family g' hg').curve q s' t).1 - (Z c).centre),
              turnVector (ψ c (((S.family g' hg').curve q s' t).1 1 - (Z c).centre 1))
                ((S.family g' hg').curve q s' t).2)) ∧
      ∀ q, ∀ t ∈ Icc (0 : ℝ) 1,
        (∀ c p, |((S.family g' hg').curve q s' t).1 1 - (Z c).centre 1| ≤ (Z c).radius →
          ¬(Z c).OnStrand ((S.family g' hg').curve q s' t).1 (.inr p)) →
        (S.family g hg).curve q s t = (S.family g' hg').curve q s' t := by
  set D := F.straightTime hs'
  have hfit : Fits T T' (F.path.loop · (turningPathTime (g' s')))
      (fun i => (F.path.edge i).curve (turningPathTime (g' s')))
      (F.path.square · (turningPathTime (g' s'))) := by
    rw [show turningPathTime (g' s') = 1 by simp [hs', turningPathTime]]
    exact F.endsAt
  choose Z hstrip hcentre hwidth hheight hradius using fun c =>
    DiagramPath.FlatTime.exists_strip (hτ := continuous_turningPathTime) S hg' D hfit hd c
  have hh : ∀ c, 0 < F.endHeight c := fun c => (F.isFlatSquare_end c).2.1
  have heps : ∀ c, 0 < S.eps c ∧ S.eps c < 2 / 5 := fun c => by
    have h1 := (S.isFine c).eps_pos
    have h2 := (S.isFine c).eps_lt
    exact ⟨h1, by nlinarith⟩
  choose ρ μ hscale using fun c => (Z c).exists_eventually_isScale
    (r := 2 / 5 * F.endHeight c) (by linarith [hh c])
    (by rw [hradius]; show _ < 9 / 20 * F.endHeight c; linarith [hh c])
  have hall : ∀ c, ∀ᶠ gap in 𝓝[>] (0 : ℝ), (Z c).IsScale (2 / 5 * F.endHeight c) gap (ρ c) (μ c) ∧
      ∀ y₀, (Z c).IsAngle (2 / 5 * F.endHeight c) gap (μ c) (F.turns c) y₀
        fun y => F.turns c * shellTime (S.delta c) (S.eps c) ((y - y₀) / F.endHeight c) :=
      fun c => by
    obtain ⟨gap, hgap⟩ := (hscale c).exists
    have := (Z c).eventually_isAngle (r := 2 / 5 * F.endHeight c) (μ := μ c)
      (by rw [hheight]; exact mul_lt_mul_of_pos_right (heps c).2 (hh c)) hgap.legError_pos
      (S.isFine c).delta_pos (heps c).1 (F.turns c)
    rw [hheight] at this
    exact (hscale c).and this
  obtain ⟨gap, hgap, hgap₀⟩ := ((eventually_all.2 hall).and self_mem_nhdsWithin).exists
  refine ⟨Z, fun c => 2 / 5 * F.endHeight c, ρ, μ, gap,
    fun c u => F.turns c * shellTime (S.delta c) (S.eps c) (u / F.endHeight c),
    hgap₀, hstrip, fun c => (hgap c).1, fun c => (hgap c).2, fun c c' hne => ?_,
    fun c q t ht hy p hp => ?_,
    fun q t ht hno => ?_⟩
  · have e : ∀ b, (Z b).centre 1 = F.endCorner b 1 + F.endHeight b / 2 := fun b => by
      rw [hcentre, D.centre_eq]
      simp [D, straightTime]
    rw [hradius, hradius, e, e]
    show 9 / 20 * F.endHeight c + 9 / 20 * F.endHeight c' < _
    have := hh c
    have := hh c'
    rcases D.disjoint_heights hfit hd hne with h | h <;>
      simp only [D, straightTime] at h
    · rw [abs_of_neg] <;> linarith
    · rw [abs_of_pos] <;> linarith
  · obtain ⟨σ, hσ, hpt⟩ := hp
    have hC : (Z c).centre = F.graph.centre c (.inr ()) := by
      rw [hcentre, hs']
      rfl
    have hleg : ((S.family g' hg').curve q s' t).1 = S.legPoint ⟨c, p⟩ (.inr ()) σ := by
      rw [← hs']
      refine hpt.trans (Eq.trans ?_ (D.legPoint_eq_add S ⟨c, p⟩ hσ).symm)
      rw [CouponStrip.legOffset, CouponStrip.legRise, hwidth, hheight, hcentre]
    have hang : ((S.family g' hg').curve q s' t).1 1 - (Z c).centre 1 =
        F.endHeight c * (σ * (centredPlace (T.graph.label c) p).2) := by
      simp [hpt, CouponStrip.legRise, hheight, D, straightTime]
    rw [(F.curve_turned S hg hg' hs hs' q ht).1 ⟨c, p⟩ σ hσ hleg, hang, hC]
    simp only [mul_div_cancel_left₀ _ (hh c).ne']
    rfl
  · by_cases hleg : ∃ p, ∃ σ ∈ Icc (0 : ℝ) 1,
        ((S.family g' hg').curve q s' t).1 = S.legPoint p (.inr ()) σ
    swap
    · exact (F.curve_turned S hg hg' hs hs' q ht).2 fun p σ hσ h => hleg ⟨p, σ, hσ, h⟩
    obtain ⟨⟨c, p⟩, σ, hσ, hx⟩ := hleg
    rw [(F.curve_turned S hg hg' hs hs' q ht).1 ⟨c, p⟩ σ hσ hx]
    have hpt : ((S.family g' hg').curve q s' t).1 =
        (Z c).centre + !₂[(Z c).legOffset p σ, (Z c).legRise p σ, 0] := by
      refine (hx.trans ?_).trans ((D.legPoint_eq_add S ⟨c, p⟩ hσ).trans ?_)
      · rw [hs']; rfl
      · rw [CouponStrip.legOffset, CouponStrip.legRise, hwidth, hheight, hcentre]
    have hfar := not_le.1 fun h => hno c p h ⟨σ, hσ, hpt⟩
    have hone : F.legAngle S ⟨c, p⟩ σ = F.turns c := by
      rw [legAngle, shellTime_eq_one (S.isFine c).delta_pos (heps c).1 ?_, mul_one]
      have e : ((S.family g' hg').curve q s' t).1 1 - (Z c).centre 1 =
          F.endHeight c * (σ * (centredPlace (T.graph.label c) p).2) := by
        simp [hpt, CouponStrip.legRise, hheight, D, straightTime]
      rw [e, hradius, abs_mul, abs_of_pos (hh c)] at hfar
      have h9 : 9 / 20 < |σ * (centredPlace (T.graph.label c) p).2| := by
        refine lt_of_mul_lt_mul_left ?_ (hh c).le
        linarith [show (D.height c) = F.endHeight c from rfl]
      rw [← sq_abs (σ * _)]
      exact pow_le_pow_left₀ (heps c).1.le (by linarith [(heps c).2]) 2
    show (_ + turnVector (F.legAngle S ⟨c, p⟩ σ) _, turnVector (F.legAngle S ⟨c, p⟩ σ) _) = _
    rw [hone, turnVector_intCast, turnVector_intCast, add_sub_cancel]

end TurningFamily

end Canon.Skein.RibbonLevel

end
