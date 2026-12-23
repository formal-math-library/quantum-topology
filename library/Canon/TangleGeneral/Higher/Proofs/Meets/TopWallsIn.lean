import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.CubicFold
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.StraightIn
import Canon.TangleGeneral.Higher.Proofs.Meets.TopEndWalls

/-!
# Walls in after straight moves which end at scaled cubics

At the top axis a straight move ends at the cubic of the model scaled by a natural width.  Over
zoomed walls out whose radius exceeds this width times the zoomed levels of the last time this
cubic is beyond the levels, so between walls over the targets the intervals move in to them in the
new part at the births.

## Main results

* `TangleGeneral.Higher.FrameChoice.exists_cubicWallsIn`: **walls in after such a move.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open CobordismLow.Sites (pairProfile)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open scoped ContDiff unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

section Move

variable {k n i : ℕ} {p : Fin (n + 1)} {ι : Type} [Fintype ι] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))}
  {Q : CobordismGeneral.CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (hs : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  {S : SimplexData ((birthPart π p Q B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
    ((markedTangles π (Mark k n)).obj d).Subcomplex) : SSet)}
  {ax : Fin (k + n)} {a₀ : ι}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (C : FrameChoice S ax R) (hn : 0 < n) (hax : (ax : ℕ) + 1 = k + n)
  (hR : ∀ {L} (D : S.Data L) (t : ExtSimplex L.unop.len) (a : Fin (i + 1)) (r : Fin (k + n)),
    i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) →
      ∀ x, (R D t.1 a₀ *ᵥ x) a = (C.frame D).lift t.1 x r)
  (hRc : ∀ {L} (D : S.Data L) a b,
    Continuous fun t : ExtSimplex L.unop.len ↦ R D t.1 a₀ a b)
  (hRcongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' →
    ∀ t : ExtSimplex L.unop.len, R D t.1 a₀ = R D' t.1 a₀)
  (hRnat : ∀ {L L'} (φ : L ⟶ L') (D : S.Data L) (t : ExtSimplex L'.unop.len),
    R (S.comap φ D) t.1 a₀ = R D (ExtSimplex.map φ.unop.toOrderHom t).1 a₀)

include hRcongr in
/-- The paths of the frames depend on the simplices alone. -/
theorem FrameChoice.saddlePath_congr {L : SimplexCategoryᵒᵖ} {D D' : S.Data L}
    (h : S.toSimplex D = S.toSimplex D') :
    (C.isStraightFrame D).saddlePath hax hn (hR D) (hRc D) =
      (C.isStraightFrame D').saddlePath hax hn (hR D') (hRc D') :=
  (C.isStraightFrame D').saddlePath_comap (C.isStraightFrame D) hax hn (hR D') (hR D) (hRc D')
    (hRc D) (ContinuousMap.id _) (fun s ↦ ((C.congr h).2.2 s).2) (hRcongr h)

include hRnat in
/-- They pull back. -/
theorem FrameChoice.saddlePath_natural {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (D : S.Data L) :
    (C.isStraightFrame (S.comap φ D)).saddlePath hax hn (hR _) (hRc _) =
      ((C.isStraightFrame D).saddlePath hax hn (hR D) (hRc D)).comap (simplexParameter φ) :=
  (C.isStraightFrame D).saddlePath_comap (C.isStraightFrame _) hax hn (hR D) (hR _) (hRc D)
    (hRc _) (simplexParameter φ) (fun s ↦ ((C.natural φ D).2.2 s).2) (hRnat φ D)

variable (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hp : (p : ℕ) = i)
  (G : InTargets S d) {R' : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  (T : StraightStarts S d a₀ R') (g f : NaturalFunction (birthPart π p Q B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d : ((markedTangles π (Mark k n)).obj d).Subcomplex))
  (c : ∀ {L}, S.Data L → Fin (k + (n + 1)) → ExtSimplex L.unop.len → ℝ)

include hBP hall hπ in
/-- **Walls in after straight moves which end at scaled cubics**: from the zoomed walls out to the
targets, in the new part at the births, when the radius is above that for the cubics, their
critical values are in the zoomed gap, the ends are between walls within the width, and a chart
at each parameter has the data. -/
theorem FrameChoice.exists_cubicWallsIn
    (hg : ∀ {L} (D : S.Data L) s,
      (G.foldReach T).value (S.toSimplex D) s ≤ g.value (S.toSimplex D) s)
    (hC : ∀ {L} (D : S.Data L), C.intervals D = G.zoomedOut T g ax
      (fun D ↦ (C.isStraightFrame D).saddlePath hax hn (hR D) (hRc D))
      (fun D ↦ (C.isStraightFrame D).isSaddle_saddlePath hax hn (hR D) hp (hRc D))
      (C.saddlePath_congr hs hn hax hR hRc hRcongr)
      (C.saddlePath_natural hs hn hax hR hRc hRnat) f hn hp hax D (c D))
    (e g₁ g₂ : ∀ {L}, S.Data L → ExtSimplex L.unop.len → ℝ)
    (hmodel : ∀ {L} (D : S.Data L) (t : ExtSimplex L.unop.len) Y,
      (C.frame D).model (Y, t.1) = pairProfile 0 (Y / e D t))
    (hcubic : ∀ {L} (D : S.Data L) (t : ExtSimplex L.unop.len),
      0 < e D t ∧ 4 * e D t ≤ G.width.value (S.toSimplex D) t ∧ g₁ D t < -1 ∧ 1 < g₂ D t)
    (hgap : ∀ {L} (D : S.Data L) (t : ExtSimplex L.unop.len),
      let J := zoomIntervals (G.smooth_shift D) (G.smooth_size D) (G.pos D) (T.intervals D)
        (Fin.last (k + n))
      (J.a 0 t ≤ g₁ D t ∧ g₂ D t ≤ J.b (Fin.last _) t) ∧
        ∀ j, (sideOf (c D (Fin.last (k + n))) (T.intervals D (Fin.last (k + n))) j = true →
            g₂ D t ≤ J.a j t) ∧
          (sideOf (c D (Fin.last (k + n))) (T.intervals D (Fin.last (k + n))) j = false →
            J.b j t ≤ g₁ D t))
    (hend : ∀ {L} (D : S.Data L) t, ∃ B₀ : WallBudget,
      let E := ((C.isStraightFrame D).saddlePath hax hn (hR D) (hRc D)).member (t, 1)
        (fun r j ↦ (G.target D r).a j t) fun r j ↦ (G.target D r).b j t
      IsWalled p (fun r ↦ sideOf (c D r) (T.intervals D r)) B₀ E ∧
        IsWalledFold (fun r ↦ sideOf (c D r) (T.intervals D r)) E ∧
          -G.width.value (S.toSimplex D) t ≤ B₀.left ∧ B₀.right ≤ G.width.value (S.toSimplex D) t)
    (hends : ∀ {L} (D : S.Data L) r, sideOf (c D r) (T.intervals D r) 0 = false ∧
      sideOf (c D r) (T.intervals D r) (Fin.last _) = true)
    (hle : memberwiseSub (HasBirthFormNear p Q) (fun g' _ h ↦ h.restrict g') ≤ B)
    (hdata : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L) hJ t,
      let Γ := frameGraph (C.isStraightFrame D) (ax := ax) (w := fun _ ↦ 1)
        (J := inIntervals p (C.intervals D) (G.target D) w) hJ C.action (C.source D) (C.point D)
        (C.point_mem D) (C.isSource D)
      ∃ dom φ G' sh, IsBirthChart (l := 0) p (memberOverPoint Γ.M t) dom φ G' sh ∧
        HasMemberAxisData p Q (simplexMembers Γ t) dom φ G') :
    ∃ M : IntervalMove C.toGraphChoice.heldEnd,
      (∀ {L} (D : S.Data L), M.intervals (fun _ ↦ 0) D = C.intervals D) ∧
      ∀ {L} (D : S.Data L), M.intervals (fun _ ↦ 1) D = G.target D := by
  have hin : ∀ {L} (D : S.Data L), IsWalledIn p
      ((C.isStraightFrame D).saddlePath hax hn (hR D) (hRc D)) 1
      (fun r ↦ sideOf (c D r) (T.intervals D r)) (C.intervals D) (G.target D) := fun {L} D ↦ by
    have hprof : ∀ t Y, ((C.isStraightFrame D).saddlePath hax hn (hR D) (hRc D)).profile
        (Y, (t, 1)) = (C.frame D).model (Y, t.1) := fun t Y ↦
      ((C.isStraightFrame D).saddlePath_one hax hn (hR D) (hRc D) t
        (K := fun _ ↦ 0) (fun _ _ ↦ 0) fun _ _ ↦ 0).2.2.2.1 Y
    rw [hC D]
    refine G.isWalledIn T g ax
      (fun D ↦ (C.isStraightFrame D).saddlePath hax hn (hR D) (hRc D))
      (fun D ↦ (C.isStraightFrame D).isSaddle_saddlePath hax hn (hR D) hp (hRc D))
      (C.saddlePath_congr hs hn hax hR hRc hRcongr)
      (C.saddlePath_natural hs hn hax hR hRc hRnat) f hn hp hax D (c D) (1 : I) (fun t ↦ ?_)
      (hend D) (hends D)
    obtain ⟨x₀, -, hi, -⟩ := (C.isStraightFrame D).inflected t.1
    obtain ⟨he, hw, h₁, h₂⟩ := hcubic D t
    refine G.isWalledFold_zoomedOut T g ax
      (fun D ↦ (C.isStraightFrame D).saddlePath hax hn (hR D) (hRc D))
      (fun D ↦ (C.isStraightFrame D).isSaddle_saddlePath hax hn (hR D) hp (hRc D))
      (C.saddlePath_congr hs hn hax hR hRc hRcongr)
      (C.saddlePath_natural hs hn hax hR hRc hRnat) f hn hp hax D (c D) (1 : I) (x₀ := x₀) he hw
      (fun Y ↦ (hprof t Y).trans (hmodel D t Y)) ?_ (hg D t) ⟨h₁, h₂⟩ (hgap D t).1 (hgap D t).2
    simpa only [hprof] using hi
  exact ⟨C.wallsInMove hs hBP hall hπ hn hp hax hR hRc G.target (fun h ↦ (G.congr h).1)
    (fun φ D ↦ (G.natural φ D).1) (fun D r ↦ sideOf (c D r) (T.intervals D r)) hin
    (fun w D ↦ hle _ fun t ↦ by
      obtain ⟨dom, φ, G', sh, hb, hd⟩ := hdata w D _ t
      exact hasBirthFormNear_of_memberChart hπ hb hd) (fun w D ↦ hdata w D _),
    fun D ↦ inIntervals_zero p _ _, fun D ↦ inIntervals_one p _ _⟩

end Move

end TangleGeneral.Higher
