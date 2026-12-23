import Canon.TangleGeneral.Higher.Proofs.Meets.LegParameters
import Canon.TangleGeneral.Higher.Proofs.Meets.LegPlaced

/-!
# The zoom of the straight move of a leg at a meet

Over a simplex the weight of the normalising zoom of data at inflections is, at the time one, the
weight of the frame over the last size, whatever the intervals of the straight move.  So the
restart at that weight has the saddles which the number of walls out of the tail serves.  Its
shift and sizes are those of the targets, so zoomed walls out at the numbers of the tail are its
intervals when the straight move ends between these walls.

## Main results

* `TangleGeneral.Higher.FrameChoice.zoomedWeight_inflectionZoom`: **the weight.**
* `TangleGeneral.Higher.FrameChoice.intervals_inflectionZoom_eq_legTailOut`: **its intervals.**
-/

open CategoryTheory Simplicial Opposite Matrix HigherBord HigherTangle
open TangleGeneral.Generation.OpenCurve (simplexPoint_val)
open TangleGeneral.Labels (baseMap LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous
open scoped ContDiff

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.FrameChoice

variable {k m : ℕ} {p : Fin (m + 1 + 1)} {ι : Type} [Fintype ι] {hi : (p : ℕ) + 1 ≤ m + 1}
  {A : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ}
  {d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles (baseMap 0 k (m + 2)) (Mark k (m + 1))).obj d).Subcomplex}
  (S : SimplexData (Z : SSet.{0}))
  (r : (Z : SSet.{0}) ⟶ (Labelled (r := 0) (e := k) (n := m + 2)
    (pathStart (markProj (baseMap 0 k (m + 2)) (Mark k (m + 1))))).obj d)
  (hn : 1 ≤ m + 1)
  (b : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet.{0}).obj L →
    C(ExtSimplex L.unop.len, Mark k (m + 1)))
  (hb : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet.{0}).obj L)
    (s : ExtSimplex L'.unop.len),
    b ((Z : SSet.{0}).map f z) s = b z (ExtSimplex.map f.unop.toOrderHom s))
  (I : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet.{0}).obj L →
    ∀ a, IntSimplex (d.unop a).len L.unop.len)
  (hI : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet.{0}).obj L),
    I ((Z : SSet.{0}).map f z) = fun a ↦ (I z a).spatial f.unop.toOrderHom)
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet.{0}).obj L →
    ExtSimplex L.unop.len → BirthPoint k (m + 1)}
  {g : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet.{0}).obj L →
    ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {μ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet.{0}).obj L → ExtSimplex L.unop.len → ℝ}
  (h : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet.{0}).obj L),
    IsFrameData (k := k) (n := m + 1) (Fin.last (k + m)) hi A p (r.app L z) (b z) (D z) (g z)
      (μ z))
  (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet.{0}).obj L)
    (s : ExtSimplex L'.unop.len),
    D ((Z : SSet.{0}).map f z) s = D z (ExtSimplex.map f.unop.toOrderHom s) ∧
      (∀ Y, g ((Z : SSet.{0}).map f z) (Y, s.1) =
        g z (Y, (ExtSimplex.map f.unop.toOrderHom s).1)) ∧
      μ ((Z : SSet.{0}).map f z) s = μ z (ExtSimplex.map f.unop.toOrderHom s))
  (hax : ((Fin.last (k + m) : Fin (k + (m + 1))) : ℕ) + 1 = k + (m + 1))
  (hplaced : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet.{0}).obj L),
    let F := inflectionFrame (k := k) (n := m + 1) (Fin.last (k + m)) hi A
      (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)
    IsPlanePlaced F.centre F.plane (F.timedHeight (Fin.last (k + m) : Fin (k + (m + 1))) w) (I z))
  (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (z : (Z : SSet.{0}).obj L),
    frameGraph ((h z).isStraightFrame hn) (hplaced w z) (markTwistAction k (m + 1))
      (markedFamily r b z)
      (inflectionSource hn (h z).hasMemberCharts (h z).exists_inflection)
      (inflectionSource_mem hn (h z).hasMemberCharts (h z).exists_inflection)
      ((h z).isSource hn hax) ∈ Z.obj L)
  {a₀ : ι} (hA : A a₀ = 1)

/-- **At the time one the weight of the zoom is that of the zoomed end.** -/
theorem zoomedWeight_inflectionZoom {L : SimplexCategoryᵒᵖ} (E : S.Data L)
    (x : ExtSimplex L.unop.len) :
    (inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).zoomedWeight E x.1 =
      legZoomedWeight (A := A) (hi := hi) (D := D) (g := g) (μ := μ) r (S.toSimplex E) x.1 := by
  rw [GraphZoom.zoomedWeight, size_inflectionZoom_one]
  rfl

/-- **At the time one the shift of the zoom is that of the normalised end.** -/
theorem shift_inflectionZoom_one {L : SimplexCategoryᵒᵖ} (E : S.Data L)
    (x : ExtSimplex L.unop.len) :
    (inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).shift (fun _ ↦ 1) E x.1 =
      (inflectionFrame (k := k) (n := m + 1) (Fin.last (k + m)) hi A
        (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E))) (D (S.toSimplex E))
        (g (S.toSimplex E)) (μ (S.toSimplex E))).normalisingShift
          (Fin.last (k + m) : Fin (k + (m + 1))) x.1 := by
  let F := ofFrameData S r hn b hb I hI (markTwistAction k (m + 1)) h hnat hax hplaced hmem
  refine (F.weightedZoom_shift_size (fun E v ↦ (h (S.toSimplex E)).endAxis_ne_zero hn hax hA v)
    (fun E v ↦ ((h (S.toSimplex E)).endNumbers_spec hn v).1) _
    (fun E ↦ inflectionBase (r.app _ (S.toSimplex E)))
    (fun E ↦ contDiff_inflectionBase hn (h (S.toSimplex E)).hasMemberCharts
      (h (S.toSimplex E)).exists_inflection)
    (fun E x ↦ inflectionSource_eq_euclidVectorL hn (h (S.toSimplex E)).hasMemberCharts
      (h (S.toSimplex E)).exists_inflection x) E x
    (t := dataWeights (D (S.toSimplex E))) ?_).1
  show halfWeightFactor (D (S.toSimplex E) (toSimplex x.1)).mark.2.2 = _
  rw [toSimplex_val, dataWeights, simplexPoint_val]

variable (u : (Z : SSet.{0}) ⟶ (meetFrameSet p A : SSet.{0}))
  (hrange : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet.{0}).obj L) (s : ExtSimplex L.unop.len),
    let F := inflectionFrame (k := k) (n := m + 1) (Fin.last (k + m)) hi A
      (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z) (μ z)
    LinearMap.range (startDir (smoothPoint (u.app L z) s).1).toLinearMap = LinearMap.range
      (zoomedPlane (F.weightedNormalSize (dataWeights (D z))) F.plane s.1).toLinearMap)
  {M : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet.{0}).obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ}
  (hM : ∀ {L} (z : (Z : SSet.{0}).obj L), ContDiff ℝ ∞ (M z) ∧ ∀ v, 0 < M z v)

variable (hzoom : ∀ {L} (w : Fin (L.unop.len + 1) → ℝ) (E : S.Data L),
    (inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).labelled w E ∈ Z.obj L)
  (J : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet.{0}).obj L →
    ∀ a, IntSimplex (d.unop a).len L.unop.len)
  (hJ : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet.{0}).obj L),
    J ((Z : SSet.{0}).map f z) = fun a ↦ (J z a).spatial f.unop.toOrderHom)
  (slot : ∀ {L}, S.Data L → (d.unop ⟶ HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))))
  (hslot : ∀ {L} {E E' : S.Data L}, S.toSimplex E = S.toSimplex E' → slot E = slot E')
  (hslot' : ∀ {L L'} (f : L ⟶ L') (E : S.Data L), slot (S.comap f E) = slot E)
  (g₀ f₀ : NaturalFunction (Z : SSet.{0}))
  (hMmap : ∀ {L L'} (f : L ⟶ L') (z : (Z : SSet.{0}).obj L) (s : ExtSimplex L'.unop.len),
    M ((Z : SSet.{0}).map f z) s.1 = M z (ExtSimplex.map f.unop.toOrderHom s).1)

/-- **Where the straight move ends between the walls at the numbers of the tail, the intervals of
the zoomed end are the zoomed walls out.** -/
theorem intervals_inflectionZoom_eq_legTailOut
    (hwall : ∀ {L} (z : (Z : SSet.{0}).obj L),
      let T₀ := legStarts hA r h hnat J hJ
      I z = T₀.wallsAt (legTailRadius hA S r h hnat J hJ u slot hslot hslot' g₀)
        (legTailNumber hA S r h hnat J hJ u slot hslot hslot' g₀ M hM hMmap hrange f₀)
        (ax := (Fin.last (k + m) : Fin (k + (m + 1)))) (by simp; omega) (Nat.succ_pos m) (p := p)
        rfl (fun _ ↦ 1) z)
    {L : SimplexCategoryᵒᵖ} (E : S.Data L) :
    ((inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA).toGraphChoice hzoom).intervals
        (fun _ ↦ 1) E =
      legTailOut hA S r h hnat J hJ u slot hslot hslot' g₀ M hM hMmap hrange f₀ E := by
  let G := inflectionZoom S r hn b hb I hI h hnat hax hplaced hmem hA
  show zoomIntervals (G.contDiff_shift (fun _ ↦ 1) E) (G.contDiff_size (fun _ ↦ 1) E)
    (G.size_pos (fun _ ↦ 1) E) (I (S.toSimplex E)) = _
  rw [hwall]
  exact zoomIntervals_legTailWalls hA S r h hnat J hJ u slot hslot hslot' g₀ M hM hMmap hrange f₀
    E _ _ _ fun s ↦
      ⟨shift_inflectionZoom_one S r hn b hb I hI h hnat hax hplaced hmem hA E s,
        size_inflectionZoom_one S r hn b hb I hI h hnat hax hplaced hmem hA E s⟩

end TangleGeneral.Higher.FrameChoice

end
