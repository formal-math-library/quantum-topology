import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.TailNumbers
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.ZoomGap
import Canon.TangleGeneral.Higher.Proofs.Meets.DualTailIn

/-!
# The numbers of walls out at the new leg of a meet

Walls out from straight starts with the radius and number of the tail are, once zoomed by the
shifts and sizes of targets, the walls out these targets ask for, and their window holds them
along the axis.  Where the zooms go in the last time to the values at the inflections by the
cubes of the radii, the gap around the critical values reaches beyond one, so moves of framings
over them which end at the chosen maps of a meet are between walls at the corners of walls in.

## Main results

* `TangleGeneral.Higher.InTargets.zoomIntervals_wallsAt`: **the zoomed walls are those asked for.**
* `TangleGeneral.Higher.InTargets.zoomedOut_mem_window`: the window holds them along the axis.
* `TangleGeneral.Higher.DualChoice.isWalledIn_meet_starts`: **walls at the corners.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (pathStart Labelled)
open scoped ContDiff unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i : ℕ} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {X : SSet.{0}}
  {κ : Type} [Fintype κ] {a₁ : κ}
  {R : ∀ {L}, (SimplexData.self X).Data L → (Fin (L.unop.len + 1) → ℝ) → κ →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
  {S : SimplexData X}

namespace InTargets

variable (G : InTargets S d) (T₀ : StraightStarts (SimplexData.self X) d a₁ R)
  (g f : NaturalFunction X) {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n) (hn : 0 < n)
  {p : Fin (n + 1)} (hp : (p : ℕ) = i) {sgn : ℝ} {T' : Type} [TopologicalSpace T']
  [CompactSpace T'] (Q : ∀ {L}, S.Data L → SaddlePath k n (ExtSimplex L.unop.len) T')
  (hQ : ∀ {L} (D : S.Data L), (Q D).IsSaddle p sgn)
  (hQc : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → Q D = Q D')
  (hQn : ∀ {L L'} (e : L ⟶ L') (D : S.Data L),
    Q (S.comap e D) = (Q D).comap (simplexParameter e))

/-- **The walls of the starts zoomed by maps with the values of the targets over the simplex are
the zoomed walls out of the targets.** -/
theorem zoomIntervals_wallsAt {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    {b a : (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1)) → ℝ} (hb : ContDiff ℝ ∞ b)
    (ha : ContDiff ℝ ∞ a) (hpos : ∀ w r, 0 < a w r)
    (heq : ∀ s : ExtSimplex L.unop.len, b s.1 = G.shift D s.1 ∧ a s.1 = G.size D s.1) :
    zoomIntervals hb ha hpos (T₀.wallsAt (G.radiusBound g)
        (G.numberBound (T₀.onData S) g ax Q hQ hQc hQn f) hax hn hp (fun _ ↦ 1) (S.toSimplex D)) =
      G.zoomedOut (T₀.onData S) g ax Q hQ hQc hQn f hn hp hax D
        ((T₀.frame (S.toSimplex D)).startPoint ax) := by
  rw [G.zoomedOut_onData T₀ g f hax hn hp Q hQ hQc hQn D]
  funext r
  refine IntSimplex.ext (funext fun j ↦ funext fun s ↦ ?_) (funext fun j ↦ funext fun s ↦ ?_) <;>
    simp only [(zoomIntervals_eq _ _ _ _ _ _ _).1, (zoomIntervals_eq _ _ _ _ _ _ _).2,
      (heq s).1, (heq s).2]

/-- **The window holds the zoomed walls out along the axis.** -/
theorem zoomedOut_mem_window {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (c : Fin (k + (n + 1)) → ExtSimplex L.unop.len → ℝ) (t : ExtSimplex L.unop.len) :
    let J := G.zoomedOut (T₀.onData S) g ax Q hQ hQc hQn f hn hp hax D c ax.castSucc
    let W := G.window (T₀.onData S) g ax D
    W.left t ≤ J.a 0 t ∧ J.b (Fin.last _) t ≤ W.right t := by
  intro J W
  obtain ⟨hM, hN, hM₀, hN₀⟩ :=
    G.numbers_nonneg (T₀.onData S) g ax Q hQ hQc hQn f hn hp hax D
  have hb := fun j ↦ (outPlaces_bounds (p := p) (c := c) (J := (T₀.onData S).intervals D) hN hM
    hN₀ hM₀ hn ax j t).1 hax
  obtain ⟨h₁, h₂⟩ := (G.window_holds (T₀.onData S) g ax hax D t).1 ax hax
  simp only [J, zoomedOut, (zoomIntervals_eq _ _ _ _ _ _ _).1, (zoomIntervals_eq _ _ _ _ _ _ _).2]
  exact ⟨h₁.trans (div_le_div_of_nonneg_right (sub_le_sub_right (hb 0).1 _) (G.pos D t.1 _).le),
    (div_le_div_of_nonneg_right (sub_le_sub_right (hb _).2 _) (G.pos D t.1 _).le).trans h₂⟩

end InTargets

section Meet

variable {k m : ℕ} {p : Fin (m + 1 + 1)} {ι : Type*} [Finite ι]
  {g : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} (hone : ∃ a, g a = 1)
  {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {V W : Type} [TopologicalSpace V] [TopologicalSpace W] {π : C(W, Plane k (m + 1 + 1))}
  {Z : ((Labelled (r := 0) (e := k) (n := m + 1 + 1) (pathStart (markProj π V))).obj
    d).Subcomplex}
  {S : SimplexData (Z : SSet)} {ax : Fin (k + (m + 1))}
  {κ : Type} [Fintype κ] {R₀ : κ → Matrix (Fin ((p : ℕ) + 1)) (Fin (k + (m + 1))) ℝ} {a₀ : κ}
  (C : DualChoice S ax R₀ a₀) (hax : (ax : ℕ) + 1 = k + (m + 1)) (hm : 0 < m + 1)
  (hR₀ : ∀ (a : Fin ((p : ℕ) + 1)) (r : Fin (k + (m + 1))), (p : ℕ) + 1 ≤ m + 1 + a →
    (r : ℕ) = k + (m + 1) + a - ((p : ℕ) + 1) → ∀ y, (R₀ a₀ *ᵥ y) a = y r)
  {u : ∀ {L}, S.Data L → (meetFrameSet p g : SSet.{0}).obj L}
  (G : InTargets (n := m + 1) S d) {κ' : Type} [Fintype κ'] {a₁ : κ'}
  {R : ∀ {L}, (SimplexData.self (Z : SSet)).Data L → (Fin (L.unop.len + 1) → ℝ) → κ' →
    Matrix (Fin ((p : ℕ) + 1)) (Fin (k + (m + 1))) ℝ}
  (T₀ : StraightStarts (SimplexData.self (Z : SSet)) d a₁ R) (g₁ f₀ : NaturalFunction (Z : SSet))
  (slot : ∀ {L}, S.Data L → (d.unop ⟶ HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))))

/-- **Walls at the corners of walls in to the starts of a meet from straight starts**, with the
radius of the tail, where the zooms go in the last time to the values at the inflections by the
cubes of the radii and the intervals are on the sides of the start points in their slots. -/
theorem DualChoice.isWalledIn_meet_starts (hp : (p : ℕ) ≤ m) (hR : R₀ a₀ = slopeMatrix p 1)
    {L : SimplexCategoryᵒᵖ} (D : S.Data L) {K : Fin (k + (m + 1 + 1)) → ℕ}
    {o : PBordSimplex 0 (m + 1 + 1) (k + (m + 1 + 1)) K L.unop.len}
    {ζ : (Fin (L.unop.len + 1) → ℝ) → ℝ}
    (hT : IsStraightStart p ax o (T₀.intervals (S.toSimplex D)) ζ (T₀.frame (S.toSimplex D)))
    (he : ∀ s, IsMeetEndAt hone (C.ends D) (u D) s)
    (htarget : G.target D = meetEndIntervals hone (u D) (slot D))
    (hwidth : ∀ s, 4 * axisEntry (meetMap p hone (startDir (smoothPoint (u D) s).1)) ≤
      G.width.value (S.toSimplex D) s)
    (hint : C.intervals D = G.zoomedOut (T₀.onData S) (G.tailRadius T₀ g₁) ax
      (C.saddle hax hm hR₀) (C.isSaddle_saddle hax hm hR₀) (C.saddle_congr hax hm hR₀)
      (C.saddle_natural hax hm hR₀) f₀ hm rfl hax D ((T₀.frame (S.toSimplex D)).startPoint ax))
    (hzoom : ∀ s : ExtSimplex L.unop.len, (T₀.frame (S.toSimplex D)).endSlope s.1 < 0 ∧
      G.shift D s.1 (Fin.last (k + (m + 1))) = (T₀.frame (S.toSimplex D)).endValue s.1 ∧
      G.size D s.1 (Fin.last (k + (m + 1))) =
        inflectionRadius ((T₀.frame (S.toSimplex D)).endSlope s.1) ^ 3)
    (hside : ∀ r, sideOf ((T₀.frame (S.toSimplex D)).startPoint ax r)
        (T₀.intervals (S.toSimplex D) r) =
      sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals (slot D) r)) :
    IsWalledIn p ((C.isDualEnds D).saddlePath hax hm hR₀) 1
      (fun r ↦ sideOf ((T₀.frame (S.toSimplex D)).startPoint ax r)
        (T₀.intervals (S.toSimplex D) r))
      (C.intervals D) (meetEndIntervals hone (u D) (slot D)) := by
  have hF := T₀.isStraightFrame (S.toSimplex D)
  obtain ⟨hdown, hcentre, -, hsur, hav⟩ :=
    hT.spec hF hax hm (T₀.reads (S.toSimplex D)) rfl
  obtain ⟨t₁, t₂, hμ⟩ := hT.fold
  have hspan : ∀ s : ExtSimplex L.unop.len, (T₀.frame (S.toSimplex D)).centre s.1 ax ∈
      Ioo ((T₀.intervals (S.toSimplex D) (axisDir k (m + 1))).a 0 s)
        ((T₀.intervals (S.toSimplex D) (axisDir k (m + 1))).b (Fin.last _) s) := fun s ↦ by
    rw [hcentre]
    exact hT.centre_mem s
  have hcont := hsur.continuous (Fin.last (k + (m + 1)))
  exact C.isWalledIn_meet hone hax hm hR₀ G (T₀.onData S) _ f₀ slot hp hR D he htarget hwidth hint
    (fun s ↦ (G.tailRadius_spec T₀ g₁ _ s).2.2.1) hside
    (fun r ↦ hF.sideOf_startPoint_ends hμ hdown hspan hT.model_eq hav hcont
      (hzoom (ExtSimplex.vertex 0)).1 hsur r)
    fun t ↦ hF.exists_zoomed_gap hμ hdown hspan hT.model_eq hav hcont (hzoom t).1 _ _ _
      (hzoom t).2.1 (hzoom t).2.2

end Meet

end TangleGeneral.Higher

end
