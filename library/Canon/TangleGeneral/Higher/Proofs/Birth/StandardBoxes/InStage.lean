import Canon.TangleGeneral.Higher.Proofs.Birth.DescentKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.FramePath
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.InKeep

/-!
# Walls in as a stage

Graphs of straight members at the time zero over intervals which move in from far walls to given
ones stay in the part at the births when their profiles keep straight folds and the axis is within
the other spans at both ends.

## Main results

* `TangleGeneral.Higher.IsStraightFrame.frameGraph_in_mem_birthPart`: **the part is kept.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle
open CobordismLow.Sites (IsStraightFold spanFold)
open TangleGeneral.Local (Sub)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open scoped ContDiff unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.IsStraightFrame

variable {k n i : ℕ} {p : Fin (n + 1)} {ι : Type} [Fintype ι] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))}
  {Q : CobordismGeneral.CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {L : SimplexCategoryᵒᵖ} {R : (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {F : StraightFrame k n i L.unop.len} {ax : Fin (k + n)}
  {J₀ J₁ : ∀ a, IntSimplex (d.unop a).len L.unop.len} {kk' : Fin (k + (n + 1)) → ℕ}
  {ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) kk'
    L.unop.len}
  {α : TwistAction k (n + 1) (Mark k n)}
  (w : Fin (L.unop.len + 1) → ℝ)

/-- **On the way in the graphs are in the part at the births**, when their profiles are straight
folds over the moving intervals and at both ends the axis is within the spans across. -/
theorem frameGraph_in_mem_birthPart (h : IsStraightFrame R F)
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hn : 0 < n) (hp : (p : ℕ) = i)
    (hax : (ax : ℕ) + 1 = k + n) (a₀ : ι)
    (hR : ∀ (t : ExtSimplex L.unop.len) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
      (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R t.1 a₀ *ᵥ x) a = F.lift t.1 x r)
    (hJ : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 0) (inIntervals p J₀ J₁ w))
    (o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))
    (ho : ∀ t, o t ∈ fibre ρ.M t)
    (hU : ∀ t : ExtSimplex L.unop.len, IsSourcePlane (F.plane t.1) ax
      (pathStart (markProj π (Mark k n)) (ρ.label ⟨(o t, t), ho t⟩)))
    (hB : B.Mem (K := d) (l := L) (frameGraph h hJ α ρ o ho hU))
    {t₁ t₂ : C(ExtSimplex L.unop.len, ℝ)}
    (hμ : IsStraightFold (lastTwoIntervals (inIntervals p J₀ J₁ w))
      (fun z ↦ F.profile (z.1, z.2.1)) t₁ t₂)
    (hbase₀ : ∀ (t : ExtSimplex L.unop.len),
      ∀ Y ∈ spanFold (lastTwoIntervals (inIntervals p J₀ J₁ w))
        (fun z ↦ F.profile (z.1, z.2.1)) t,
      ∀ r : Fin (k + n), (r : ℕ) + 1 < k + n → F.axisPoint ax 0 Y t.1 r.castSucc ∈
        Ioo ((J₀ r.castSucc).a 0 t) ((J₀ r.castSucc).b (Fin.last _) t))
    (hbase₁ : ∀ (t : ExtSimplex L.unop.len) (Y : ℝ), F.profile (Y, t.1) ∈
        Ioo ((J₁ (Fin.last (k + n))).a 0 t) ((J₁ (Fin.last (k + n))).b (Fin.last _) t) →
      ∀ r : Fin (k + n), (r : ℕ) + 1 < k + n → F.axisPoint ax 0 Y t.1 r.castSucc ∈
        Ioo ((J₁ r.castSucc).a 0 t) ((J₁ r.castSucc).b (Fin.last _) t))
    (hdata : ∀ t, ∃ dom φ G sh, IsBirthChart (l := 0) p
        (memberOverPoint (frameGraph h hJ α ρ o ho hU).M t) dom φ G sh ∧
      HasMemberAxisData p Q (simplexMembers (frameGraph h hJ α ρ o ho hU) t) dom φ G) :
    frameGraph h hJ α ρ o ho hU ∈ (birthPart π p Q B IsStarMember d).obj L := by
  have hτ : ∀ t : ExtSimplex L.unop.len, StraightFrame.moveTime (fun _ ↦ 0) t.1 = 0 := fun t ↦ by
    simp [StraightFrame.moveTime, acrossScale_zero]
  have hg : (fun z : ℝ × ExtSimplex L.unop.len ↦
      F.profileAt (StraightFrame.moveTime (fun _ ↦ 0) z.2.1) z.1 z.2.1) =
      fun z ↦ F.profile (z.1, z.2.1) := funext fun z ↦ by
    simp [hτ, StraightFrame.profileAt, pieceClock_zero]
  have hg0 : (fun z : ℝ × ExtSimplex L.unop.len ↦ F.profileAt 0 z.1 z.2.1) =
      fun z ↦ F.profile (z.1, z.2.1) := funext fun z ↦ by
    simp [StraightFrame.profileAt, pieceClock_zero]
  refine h.frameGraph_mem_birthPart_of_exists hπ hn hp hax a₀ hR hJ o ho hU hB ?_
    (fun t Y hY ↦ ?_) hdata
  · rw [hg]
    exact hμ.isStarFold
  · rw [hg] at hY
    rw [hτ]
    refine h.axisPoint_mem_inIntervals hax hn hR (hbase₀ t Y hY) (fun hl ↦ hbase₁ t Y ?_)
      (hg0 ▸ hY)
    simpa [StraightFrame.profileAt, pieceClock_zero] using hl

end TangleGeneral.Higher.IsStraightFrame
