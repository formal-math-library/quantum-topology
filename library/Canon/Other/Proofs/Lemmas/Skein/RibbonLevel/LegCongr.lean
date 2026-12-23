import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ArcPieces

/-!
# Continued arcs at two times that differ only in the shells

When at two times the arcs, the centres, the differentials of the squares at the places and the
flat frames at the centres agree, the continued arcs agree except on their legs, and there each
point is the image of one point and one vector of the square under the two squares with shells.

## Main definitions

* `Canon.Skein.RibbonLevel.CouponGraph.IsLike`: times that differ only in the shells.

## Main statements

* `Canon.Skein.RibbonLevel.CouponGraph.Shelling.fullArc_congr`
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {A : Type w} [TopologicalSpace A] {K : Strands κ Coupon}

namespace CouponGraph

variable (G : CouponGraph A K)

/-- At the two times everything agrees except the shells round the centres. -/
structure IsLike (a a' : A) : Prop where
  loop : ∀ i, G.loop i a = G.loop i a'
  curve : ∀ i, (G.edge i).curve a = (G.edge i).curve a'
  velocity : ∀ i, (G.edge i).velocity a = (G.edge i).velocity a'
  centre : ∀ c, G.centre c a = G.centre c a'
  squareDeriv : ∀ c, (G.shell c).squareDeriv a = (G.shell c).squareDeriv a'
  frame_zero : ∀ c, (G.shell c).frame a 0 = (G.shell c).frame a' 0

namespace Shelling

variable {G} (S : G.Shelling) {a a' : A}

/-- A point and a framing on the leg to a place at two times, from one point and vector. -/
def IsCommonLeg (a a' : A) (p : Σ c, (K.label c).Port) (x x' : Point × Point) : Prop :=
  ∃ σ ∈ Icc (0 : ℝ) 1, ∃ e : ℝ,
    x = (S.legPoint p a σ,
      (G.shell p.1).mapDeriv (S.delta p.1) (S.eps p.1) a (legArg p σ) (e, 0)) ∧
    x' = (S.legPoint p a' σ,
      (G.shell p.1).mapDeriv (S.delta p.1) (S.eps p.1) a' (legArg p σ) (e, 0))

lemma withLeg_congr (hl : G.IsLike a a') (f : TimedArc A)
    (s : Stop K.label K.numBottom K.numTop) (h : StartsAt G.centre G.shell G.bottom G.top f s)
    (hf : f.curve a 0 = f.curve a' 0) (hv : f.velocity a 0 = f.velocity a' 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ p, s = .inl p ∧
        S.IsCommonLeg a a' p ((S.withLeg f s h).curve a t) ((S.withLeg f s h).curve a' t)) ∨
      ∃ u ∈ Icc (0 : ℝ) 1, (S.withLeg f s h).curve a t = f.curve a u ∧
        (S.withLeg f s h).curve a' t = f.curve a' u := by
  cases s with
  | inr x => exact Or.inr ⟨t, ht, rfl, rfl⟩
  | inl p =>
    let D := S.legData h
    rcases le_or_gt t (1 / 2) with hle | hgt
    · refine Or.inl ⟨p, rfl, legTime (D.speed a) (2 * t),
        legTime_mem (D.speed_pos a) ⟨by linarith [ht.1], by linarith⟩, D.width a (2 * t), ?_, ?_⟩
      · show TimedArc.joinCurve D.arc f a t = _
        rw [TimedArc.joinCurve_of_le a hle]
        rfl
      · have hs : D.speed a = D.speed a' := by
          show G.startSpeed f p a = G.startSpeed f p a'
          rw [startSpeed, startSpeed, hv, hl.squareDeriv]
        have hw : D.width a (2 * t) = D.width a' (2 * t) := by
          have hfr : D.framing a = D.framing a' := by
            show G.startFraming f p a = G.startFraming f p a'
            rw [startFraming, startFraming, hf, hl.squareDeriv]
          have h0 : D.shell.frame a 0 = D.shell.frame a' 0 := hl.frame_zero p.1
          rw [LegData.width, LegData.width, hfr, h0]
        show TimedArc.joinCurve D.arc f a' t = _
        rw [TimedArc.joinCurve_of_le a' hle, hs, hw]
        rfl
    · exact Or.inr ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩,
        TimedArc.joinCurve_of_ge (S.legData_arc_curve_one h) a hgt.le,
        TimedArc.joinCurve_of_ge (S.legData_arc_curve_one h) a' hgt.le⟩

/-- At like times a continued arc is on common legs, or on one point of the arc. -/
theorem fullArc_congr (hl : G.IsLike a a') (i : Fin K.numEdges) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ p, S.IsCommonLeg a a' p ((S.fullArc i).curve a t) ((S.fullArc i).curve a' t)) ∨
      ∃ u ∈ Icc (0 : ℝ) 1, (S.fullArc i).curve a t = (G.edge i).curve a u ∧
        (S.fullArc i).curve a' t = (G.edge i).curve a u := by
  have hone : ∀ b, (S.tailArc i).reverse.curve b 0 = (G.edge i).curve b 1 ∧
      (S.tailArc i).reverse.velocity b 0 =
        -(restRate (K.tail i).1 • (G.edge i).velocity b 1) := fun b => by
    simp [tailArc, S.withLeg_one (G.edge i) (K.tail i).1 (G.start_tail i) b]
  rcases S.withLeg_congr hl _ _ (S.startsAt_tailArc i)
      (by rw [(hone a).1, (hone a').1, hl.curve i]) (by rw [(hone a).2, (hone a').2, hl.velocity i])
      (TimedArc.mapsTo_one_sub ht) with ⟨p, -, h⟩ | ⟨u, hu, hu₁, hu₂⟩
  · exact Or.inl ⟨p, h⟩
  · rcases S.withLeg_congr hl _ _ (G.start_tail i) (by rw [hl.curve i]) (by rw [hl.velocity i])
        (TimedArc.mapsTo_one_sub hu) with ⟨p, -, h⟩ | ⟨w, hw, hw₁, hw₂⟩
    · refine Or.inl ⟨p, ?_⟩
      show S.IsCommonLeg a a' p ((S.backArc i).curve a (1 - t)) ((S.backArc i).curve a' (1 - t))
      rw [show (S.backArc i).curve a (1 - t) = _ from hu₁,
        show (S.backArc i).curve a' (1 - t) = _ from hu₂]
      exact h
    · refine Or.inr ⟨w, hw, hu₁.trans hw₁, (hu₂.trans hw₂).trans ?_⟩
      rw [hl.curve i]

end Shelling

end CouponGraph

end Canon.Skein.RibbonLevel

end
