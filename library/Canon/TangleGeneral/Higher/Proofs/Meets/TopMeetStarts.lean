import Canon.TangleGeneral.Higher.Proofs.Birth.SlotReach
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.StartSlot

/-!
# The straight starts of walls in at a meet

A straight start has what walls in to the starts of a meet ask of the frames at the inflections:
a straight fold which does not rise at the centre, within the span, and intervals which avoid and
surround the point over the centre.  Where a deformation reached from the squeeze ends at its
graph, the intervals are about this point on the sides on which those of the start of the slot of
the datum are about the origin.

## Main results

* `TangleGeneral.Higher.IsStraightStart.walled_in_fields`: **the starts of walls in.**
* `TangleGeneral.Higher.IsStraightStart.sideOf_startPoint_of_isReached`: **their sides.**
-/

open CategoryTheory Simplicial Opposite Matrix Set HigherBord HigherTangle CobordismGeneral
open CobordismLow.Sites (IsStraightFold)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (OffBoundary newPart)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in the file of the frames.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.IsStraightStart

/-- **What walls in ask of a start**: the fold, the centres in the span, the model and the point
over the centre avoided and surrounded. -/
theorem walled_in_fields {k n i l : ℕ} {ι : Type} [Fintype ι]
    {R : (Fin (l + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    {F : StraightFrame k n i l} {p : Fin (n + 1)} {ax : Fin (k + n)} {a₀ : ι}
    {K K' : Fin (k + (n + 1)) → ℕ} {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
    {J : ∀ b, IntSimplex (K' b) l} {ζ : (Fin (l + 1) → ℝ) → ℝ}
    (hS : IsStraightStart p ax σ J ζ F) (h : IsStraightFrame R F)
    (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
    (hR : ∀ (s : ExtSimplex l) (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a →
      (r : ℕ) = k + n + a - (i + 1) → ∀ x, (R s.1 a₀ *ᵥ x) a = F.lift s.1 x r)
    (hp : (p : ℕ) = i) :
    (∃ t₁ t₂, IsStraightFold (lastTwoIntervals J) (fun z ↦ F.profile (z.1, z.2.1)) t₁ t₂) ∧
      (∀ s : ExtSimplex l,
        (IsInflectedProfile (fun x ↦ F.profile (x, s.1)) (F.centre s.1 ax) ∧
            deriv (fun x ↦ F.profile (x, s.1)) (F.centre s.1 ax) ≤ 0) ∧
          F.centre s.1 ax ∈
            Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s)) ∧
      F.model = modelProfile F.profile ∧
      Avoids (F.startPoint ax (Fin.last (k + n))) (J (Fin.last (k + n))) ∧
      Continuous (F.startPoint ax (Fin.last (k + n))) ∧ IsSurrounded (F.startPoint ax) J := by
  obtain ⟨hdown, hc, -, hsur, hav⟩ := hS.spec h hax hn hR hp
  exact ⟨hS.fold, fun s ↦ ⟨hdown s, by rw [hc]; exact hS.centre_mem s⟩, hS.model_eq, hav,
    hsur.continuous _, hsur⟩

variable {k m i : ℕ} {ι : Type} [Fintype ι] {ax : Fin (k + (m + 1))} {a₀ : ι}
  {p : Fin (m + 2)} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (m + 2))}
  {Q : CriticalData (m + 2) (FramedLabel (k + (m + 1)) (m + 1)) → Prop}
  {B : Sub (markedTangles π (Mark k (m + 1)))} {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {G G₀ : MarkCondition k (m + 2) (Mark k (m + 1))}
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (m + 2)) (hQ : IsOpenCondition Q)
  (hB : memberwiseSub (HasBirthFormNear p Q) (fun g _ h ↦ h.restrict g) ≤ B) (hm : 1 ≤ m + 1)
  (hG : IsGoodOffHorizontal π G)
  {P : ∀ {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k (m + 1))).obj K).obj L → Prop}
  {hP : (newMarking π G₀).IsCentreCondition P}
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k (m + 1))).obj d).obj L), B.Mem z → P z)
  (hs : IsCentredStep (newMarking π G₀) (oneNewSub π G hP))
  {S : SimplexData ((birthPart π p Q B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
    ((markedTangles π (Mark k (m + 1))).obj d).Subcomplex) : SSet)}
  {last : S.Stage} {L L' : SimplexCategoryᵒᵖ}
  {R : (Fin (L.unop.len + 1) → ℝ) → ι → Matrix (Fin (i + 1)) (Fin (k + (m + 1))) ℝ}
  {F : StraightFrame k (m + 1) i L.unop.len}
  {K : Fin (k + (m + 2)) → ℕ} {σ : PBordSimplex 0 (m + 2) (k + (m + 2)) K L.unop.len}
  {ζ : (Fin (L.unop.len + 1) → ℝ) → ℝ} {J : ∀ b, IntSimplex (d.unop b).len L.unop.len}

/-- **The sides of a start at the end of a reached deformation are those of the slot of the
datum.** -/
theorem sideOf_startPoint_of_isReached
    (hreach : SimplexData.Stage.IsReached (birthNewSqueeze hπ hQ hB hm hG hBP hs S) last)
    (hS : IsStraightStart p ax σ J ζ F) (h : IsStraightFrame R F)
    (hax : (ax : ℕ) + 1 = k + (m + 1)) (hp : (p : ℕ) = i)
    (hR : ∀ (t : ExtSimplex L.unop.len) (a : Fin (i + 1)) (r : Fin (k + (m + 1))),
      i + 1 ≤ m + 1 + a → (r : ℕ) = k + (m + 1) + a - (i + 1) →
        ∀ x, (R t.1 a₀ *ᵥ x) a = F.lift t.1 x r)
    (hRc : ∀ a b, Continuous fun t : ExtSimplex L.unop.len ↦ R t.1 a₀ a b)
    (hJ : IsPlanePlaced F.centre F.plane (F.timedHeight ax fun _ ↦ 0) J)
    {α : TwistAction k (m + 2) (Mark k (m + 1))} {kk' : Fin (k + (m + 2)) → ℕ}
    {ρ : LabelledSimplex (r := 0) (e := k) (n := m + 2) (pathStart (markProj π (Mark k (m + 1))))
      kk' L.unop.len}
    {o : C(ExtSimplex L.unop.len, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (m + 2))))}
    {ho : ∀ u, o u ∈ fibre ρ.M u}
    {hU : ∀ u : ExtSimplex L.unop.len, IsSourcePlane (F.plane u.1) ax
      (pathStart (markProj π (Mark k (m + 1))) (ρ.label ⟨(o u, u), ho u⟩))}
    (D : S.Data L)
    (hgraph : (S.toSimplex (last.deform (fun _ ↦ 1) D)).1 = frameGraph h hJ α ρ o ho hU)
    (r : Fin (k + (m + 2))) :
    sideOf (F.startPoint ax r) (J r) =
      sideOf (fun _ : ExtSimplex L'.unop.len ↦ (0 : ℝ))
        (startIntervals (((hs.middleSlot (birthPart π p Q B IsStarMember d)).app L
          (S.toSimplex D) : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) d)).1
            r) := by
  have hmem : frameGraph h hJ α ρ o ho hU ∈
      (birthPart π p Q B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k (m + 1))).obj d).Subcomplex).obj L :=
    hgraph ▸ (S.toSimplex (last.deform (fun _ ↦ 1) D)).2
  refine hS.sideOf_startPoint hax hp h hR hRc hs hJ hmem ?_ r
  rw [show (⟨_, hmem⟩ : ((birthPart π p Q B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
    ((markedTangles π (Mark k (m + 1))).obj d).Subcomplex) : SSet).obj L) =
      S.toSimplex (last.deform (fun _ ↦ 1) D) from Subtype.ext hgraph.symm]
  exact app_deform_one_eq_of_isReached_birthNewSqueeze hπ hQ hB hm hG hBP hs S hreach _ D

end TangleGeneral.Higher.IsStraightStart

end
