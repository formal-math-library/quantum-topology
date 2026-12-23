import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.SameWord
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ShelledFamily
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TurningFamily
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TurnedPolygons
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.TurningStrips

/-!
# Taking the turns out at the end of a turning family

The polygons of the second drawing of a turning family and those at the time of the turned frames
differ by legs turned in strips round the coupons, so near them regular layouts have one word.

## Main statements

* `Canon.Skein.RibbonLevel.TurningFamily.eventually_sameWord_turned`
-/

noncomputable section

open CategoryTheory Set Filter
open scoped Manifold

namespace Canon.Skein.RibbonLevel

open SlicedTangle RibbonGraphCategory

universe u v

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {X Y : SkeinObject V (𝓡 2) Plane} {T T' : SkeinDiagram X Y}

namespace TurningFamily

variable (F : TurningFamily T T') (S : F.graph.Shelling)

/-- With many pieces regular layouts near the polygons with turned frames and near those of the
second drawing have one word, given that regular layouts near one fine layout have. -/
theorem eventually_sameWord_turned
    (hnear : ∀ {S : Shape V (CouponColour V)} (L : Layout S) (η : ℝ), 0 < η →
      (∀ L', L.IsNear L' η → L'.IsAdmissible ∧ L'.IsFine) →
      ∀ L₁ L₂, L.IsNear L₁ η → L.IsNear L₂ η → L₁.IsRegular → L₂.IsRegular → SameWord L₁ L₂)
    {g g' : ℝ → TurningTime} (hg : Continuous g) (hg' : Continuous g') {s s' : ℝ}
    (hs : g s = .inl 1) (hs' : g' s' = .inr ()) {l l' : List (TangleEnd V)}
    {d : SlicedTangle V (CouponColour V) l l'} (hd : IsDrawing (T'.picture.map cubePoint) d) :
    ∀ᶠ N in atTop, ∃ η > 0, ∀ L L', ((S.family g hg).polygon N s).IsNear L η →
      ((S.family g' hg').polygon N s').IsNear L' η → L.IsRegular → L'.IsRegular →
        SameWord L L' := by
  obtain ⟨Z, r, ρ, μ, gap, ψ, hgap, hZ, hsc, hψ, apart, hturn, hsame⟩ :=
    F.exists_turned_strips S hg' hg hs hs' hd
  have hgood : ∀ {g : ℝ → TurningTime} (hg : Continuous g) (s : ℝ), ∀ᶠ N in atTop, ∃ η > 0,
      ∀ L, ((S.family g hg).polygon N s).IsNear L η → L.IsAdmissible ∧ L.IsFine := by
    intro g hg s
    have h := Strands.Family.eventually_isAdmissible (F := S.family (fun _ => g s) continuous_const)
      fun u _ => S.isRibbon_family continuous_const u
    exact h.mono fun N ⟨η, hη, hA⟩ =>
      ⟨η, hη, fun L hL => hA 0 (left_mem_Icc.2 zero_le_one) L hL⟩
  refine (Strands.Family.eventually_wordIsotopic_of_turned (F := S.family g hg)
    (F' := S.family g' hg') (fun N L η hη h L₁ L₂ h₁ h₂ r₁ r₂ =>
      (hnear L η hη h L₁ L₂ h₁ h₂ r₁ r₂).2.2.cast (by rw [h₁.1]) (by rw [h₁.2.1]))
    (S.isRibbon_family hg s) (S.isRibbon_family hg' s') (hgood hg s) (hgood hg' s')
    hgap hZ hsc hψ apart (F.shows_straight S hg' hs' hd).1
    (fun c => ?_) rfl rfl hturn hsame).mono fun N ⟨η, hη, h⟩ =>
      ⟨η, hη, fun L L' hL hL' hr hr' => ?_⟩
  · show F.graph.centre c (g s) = F.graph.centre c (g' s')
    rw [hs, hs', F.isLike.centre]
  · refine ⟨hL'.1.trans hL.1.symm, hL'.2.1.trans hL.2.1.symm, ?_⟩
    have := h L L' hL hL' hr hr'
    exact this.cast (congrArg (levelEnds _) hL.1.symm) (congrArg (levelEnds _) hL.2.1.symm)

end TurningFamily

end Canon.Skein.RibbonLevel

end
