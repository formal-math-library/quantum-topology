import Canon.TangleGeneral.Higher.Proofs.Birth.BirthStartFields
import Canon.TangleGeneral.Higher.Proofs.Birth.FrameReadings
import Canon.TangleGeneral.Higher.Proofs.Birth.NormalisedStart

/-!
# The ends of the move of framings at the birth leg

For data of a frame at the inflection, the fields at the end of the straight move normalised with
the weights of the data start moves of framings for the timed rows of the matrices: the projections
at the start are the scaled plane maps, and they restrict these rows so that the scale of the frame
is small for them.  These ends begin where the zoom of the straight move with the factors of these
weights stops, and commute with maps of vertices as the data and the fields at the end do.

## Main definitions

* `TangleGeneral.Higher.dataWeights`: the weights of data at all parameters.
* `TangleGeneral.Higher.legDualEnds`: **the ends.**
* `TangleGeneral.Higher.legStartProjection`: **the projections at their start.**

## Main results

* `TangleGeneral.Higher.IsFrameData.isDualEnds_legDualEnds`: **they are ends of moves.**
* `TangleGeneral.Higher.IsFrameData.legStartProjection_spec`, `scale_le_legStartScale`:
  **what the restart at them asks.**
* `TangleGeneral.Higher.FrameChoice.normalisedEnds_start`: **they begin where the zoom stops.**
* `TangleGeneral.Higher.legDualEnds_fixed_map`: **they are natural.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i l m : ℕ} {ι : Type} [Fintype ι] (ax : Fin (k + n)) (hi : i + 1 ≤ n)
  (A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)

/-- The weights of data at all parameters. -/
def dataWeights (D : ExtSimplex l → BirthPoint k n) (u : Fin (l + 1) → ℝ) :
    Fin (k + (n + 1)) → ℝ :=
  (D (simplexPoint u)).mark.2.2

section Ends

variable {K : Fin (k + (n + 1)) → ℕ} (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
  (D : ExtSimplex l → BirthPoint k n) (g : ℝ × (Fin (l + 1) → ℝ) → ℝ) (μ : ExtSimplex l → ℝ)
  (M : (Fin (l + 1) → ℝ) → ℝ) (endProfile : ℝ × (Fin (l + 1) → ℝ) → ℝ)
  (endFraming : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (i + 1)) ℝ)
  (endProduct : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
  (endScale endFactor : (Fin (l + 1) → ℝ) → ℝ)

/-- **The ends of the move of framings** at the normalised end of the straight move of the data,
with weight `M` at the start and given fields at the end. -/
def legDualEnds : DualEnds k n i l :=
  (inflectionFrame ax hi A σ D g μ).normalisedEnds ax hi (dataWeights D) M endProfile endFraming
    endProduct endScale endFactor

/-- **The projections at their start**: the plane maps between the scaled coordinates. -/
def legStartProjection (u : Fin (l + 1) → ℝ) : Matrix (Fin (k + n)) (Fin (k + n)) ℝ :=
  StraightFrame.startProjection
    ((inflectionFrame ax hi A σ D g μ).weightedNormalSize (dataWeights D))
    (fun u ↦ (D (simplexPoint u)).planeMap hi) u

variable {σ D g μ M endProfile endFraming endProduct endScale endFactor}
  {σ' : PBordSimplex 0 (n + 1) (k + (n + 1)) K m}
  {D' : ExtSimplex m → BirthPoint k n} {g' : ℝ × (Fin (m + 1) → ℝ) → ℝ} {μ' : ExtSimplex m → ℝ}
  {M' : (Fin (m + 1) → ℝ) → ℝ} {endProfile' : ℝ × (Fin (m + 1) → ℝ) → ℝ}
  {endFraming' : (Fin (m + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (i + 1)) ℝ}
  {endProduct' : (Fin (m + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {endScale' endFactor' : (Fin (m + 1) → ℝ) → ℝ}

/-- **They commute with maps of vertices** where the data and the fields at the end do. -/
theorem legDualEnds_fixed_map {f : Fin (m + 1) → Fin (l + 1)}
    (hM : σ'.M = Total.map f ⁻¹' σ.M)
    (hI : ∀ s, (σ'.I (Fin.last (k + n))).a 0 s =
      (σ.I (Fin.last (k + n))).a 0 (ExtSimplex.map f s))
    {s : ExtSimplex m} (hD : D' s = D (ExtSimplex.map f s))
    (hg : ∀ X, g' (X, s.1) = g (X, (ExtSimplex.map f s).1))
    (hμ : μ' s = μ (ExtSimplex.map f s))
    (hweight : M' s.1 = M (ExtSimplex.map f s).1)
    (hprofile : ∀ X, endProfile' (X, s.1) = endProfile (X, (ExtSimplex.map f s).1))
    (hframing : endFraming' s.1 = endFraming (ExtSimplex.map f s).1)
    (hproduct : endProduct' s.1 = endProduct (ExtSimplex.map f s).1)
    (hscale : endScale' s.1 = endScale (ExtSimplex.map f s).1)
    (hfactor : endFactor' s.1 = endFactor (ExtSimplex.map f s).1) :
    (legDualEnds ax hi A σ' D' g' μ' M' endProfile' endFraming' endProduct' endScale'
        endFactor').fixed s.1 =
      (legDualEnds ax hi A σ D g μ M endProfile endFraming endProduct endScale
        endFactor).fixed (ExtSimplex.map f s).1 :=
  StraightFrame.normalisedEnds_fixed_congr ax hi
    (inflectionFrame_fixed_map ax hi A hM hI hD hg hμ)
    (by simp only [dataWeights, simplexPoint_val, hD]) hweight hprofile hframing hproduct hscale
    hfactor

end Ends

namespace IsFrameData

variable {ax hi A} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}
  {b : C(ExtSimplex l, Mark k n)} {D : ExtSimplex l → BirthPoint k n}
  {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} {μ : ExtSimplex l → ℝ}
  (h : IsFrameData ax hi A p σ b D g μ)
include h

omit [Fintype ι] in
/-- The weights are smooth. -/
theorem contDiff_dataWeights : ContDiff ℝ ∞ (dataWeights D) :=
  contDiff_pi.2 fun r ↦ contDiff_comp_simplexPoint (h.isSmoothFamily.weight r)

/-- The plane maps are as the start fields ask. -/
theorem planeMap_spec (u : Fin (l + 1) → ℝ) :
    let F := inflectionFrame ax hi A σ.toPBordSimplex D g μ
    let B := LinearMap.toMatrix' (F.read u).toLinearMap
    let P := (D (simplexPoint u)).planeMap hi
    P * P = P ∧ Pᵀ * (Bᵀ * B) = Bᵀ * B * P ∧ F.rows u * B * P = F.rows u * B :=
  birthFrame_planeMap_spec (g := A) (μ := g)
    (c := (inflectionFrame ax hi A σ.toPBordSimplex D g μ).centre) (h.isAllowed _)

variable (hn : 1 ≤ n)
include hn

/-- The sizes are positive. -/
theorem legSize_pos (u : Fin (l + 1) → ℝ) (r : Fin (k + (n + 1))) :
    0 < (inflectionFrame ax hi A σ.toPBordSimplex D g μ).weightedNormalSize (dataWeights D) u r :=
  StraightFrame.weightedNormalSize_pos (fun u ↦ (h.endNumbers_spec hn u).1) u r

/-- The slopes of the frame in the scaled coordinates are multiples of the timed rows of the
matrices, restricted by the projections and divided by the factors. -/
theorem slope_mul_scaledRead (u : Fin (l + 1) → ℝ) (c : ι) :
    let F := inflectionFrame ax hi A σ.toPBordSimplex D g μ
    birthSlopeAt ax hi D A u c * F.scaledRead (F.weightedNormalSize (dataWeights D)) u =
      inflectionRadius (F.endSlope u) • (diagonal (rowWeightFactor hi (dataWeights D u))⁻¹ *
        ((timedSelection hi : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) * A c) *
        legStartProjection ax hi A σ.toPBordSimplex D g μ u) :=
  birthSlopeAt_mul_scaledRead (μ := g)
    (c := (inflectionFrame ax hi A σ.toPBordSimplex D g μ).centre) (h.isAllowed _)
    (h.legSize_pos hn u)
    (fun r ↦ by
      simp [StraightFrame.weightedNormalSize, normalSize, dataWeights, halfWeightFactor]
      field_simp) c

variable (hax : (ax : ℕ) + 1 = k + n) {a₀ : ι} (hA : A a₀ = 1)

include hax hA in
/-- **They are ends of moves of framings**, for fields at the end of such moves. -/
theorem isDualEnds_legDualEnds {M : (Fin (l + 1) → ℝ) → ℝ}
    {endProfile : ℝ × (Fin (l + 1) → ℝ) → ℝ}
    {endFraming : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (i + 1)) ℝ}
    {endProduct : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    {endScale endFactor : (Fin (l + 1) → ℝ) → ℝ}
    (hM : ContDiff ℝ ∞ M) (hM₀ : ∀ u, 0 < M u) (hprofile : ContDiff ℝ ∞ endProfile)
    (hinflected : ∀ u, IsInflectedProfile (fun Y ↦ endProfile (Y, u)) 0)
    (hframing : ∀ a c, ContDiff ℝ ∞ fun u ↦ endFraming u a c)
    (hproduct : ∀ a c, ContDiff ℝ ∞ fun u ↦ endProduct u a c)
    (hscale : ContDiff ℝ ∞ endScale) (hscale₀ : ∀ u, 0 < endScale u)
    (hfactor : ContDiff ℝ ∞ endFactor) (hfactor₀ : ∀ u, 0 < endFactor u)
    (hposDef : ∀ u, (endProduct u).PosDef)
    (hplane : ∀ (s : ExtSimplex l) z,
      let F := inflectionFrame ax hi A σ.toPBordSimplex D g μ
      zoomedPlane (F.weightedNormalSize (dataWeights D)) F.plane s.1 (endFraming s.1 *ᵥ z) =
        endFraming s.1 *ᵥ z)
    (hpair : ∀ u a z, z ≠ 0 →
      0 < ((timedSelection hi : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) * A a) *ᵥ
        (endFraming u *ᵥ z) ⬝ᵥ z)
    (hallowed : ∀ u a y, y ≠ 0 →
      let B := dualRows ((timedSelection hi : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) * A a₀)
        (endFraming u)
      let z := y - (endFraming u * B) *ᵥ y
      let G := splitProduct (endFraming u) B (endProduct u)
      z ⬝ᵥ G *ᵥ z - endScale u *
          (B *ᵥ y ⬝ᵥ B *ᵥ y - (B *ᵥ y) (Fin.last i) * (B *ᵥ y) (Fin.last i)) ≤ 0 →
        0 < ((timedSelection hi : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) * A a) *ᵥ y ⬝ᵥ B *ᵥ y) :
    IsDualEnds (fun a ↦ timedSelection hi * A a) a₀
      (legDualEnds ax hi A σ.toPBordSimplex D g μ M endProfile endFraming endProduct endScale
        endFactor) :=
  (h.isStraightFrame hn).isDualEnds_normalisedEnds (h.endAxis_ne_zero hn hax hA)
    (fun u ↦ (h.endNumbers_spec hn u).1) h.contDiff_dataWeights
    (fun u ↦ (h.planeMap_spec u).2.1) (fun u ↦ (h.planeMap_spec u).2.2)
    (fun u c ↦ h.slope_mul_scaledRead hn u c) hM hM₀ hprofile hinflected hframing hproduct hscale
    hscale₀ hfactor hfactor₀ hposDef hplane hpair hallowed

variable (M : (Fin (l + 1) → ℝ) → ℝ) (endProfile : ℝ × (Fin (l + 1) → ℝ) → ℝ)
  (endFraming : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (i + 1)) ℝ)
  (endProduct : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
  (endScale endFactor : (Fin (l + 1) → ℝ) → ℝ) (u : Fin (l + 1) → ℝ)

/-- **The projections at the start are as the restart asks**: orthogonal for the product, keeping
the rows. -/
theorem legStartProjection_spec :
    let E := legDualEnds ax hi A σ.toPBordSimplex D g μ M endProfile endFraming endProduct
      endScale endFactor
    let P := legStartProjection ax hi A σ.toPBordSimplex D g μ u
    P * P = P ∧ Pᵀ * E.startProduct u = E.startProduct u * P ∧
      E.startRows u * P = E.startRows u :=
  ⟨StraightFrame.startProjection_mul_self (h.legSize_pos hn)
      (fun u ↦ (h.planeMap_spec u).1) u,
    StraightFrame.startProjection_orth (h.legSize_pos hn)
      (fun u ↦ (h.planeMap_spec u).2.1) u,
    StraightFrame.startRows_mul_startProjection (h.legSize_pos hn)
      (fun u ↦ (h.planeMap_spec u).2.2) u⟩

/-- **The scale of the frame is small for the restricted rows** over the factors. -/
theorem scale_le_legStartScale :
    let E := legDualEnds ax hi A σ.toPBordSimplex D g μ M endProfile endFraming endProduct
      endScale endFactor
    let P := legStartProjection ax hi A σ.toPBordSimplex D g μ u
    let e := rowWeightFactor hi (dataWeights D u)
    (inflectionFrame ax hi A σ.toPBordSimplex D g μ).scale u ≤ slopeScale
      (fun a ↦ diagonal e⁻¹ * ((timedSelection hi : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) * A a *
        P * orthoBasis (E.startProduct u)))
      (diagonal e * (E.startRows u * orthoBasis (E.startProduct u))) :=
  (h.isStraightFrame hn).scale_le_startScale (h.legSize_pos hn)
    (fun _ _ ↦ Real.exp_pos _) (fun u ↦ inflectionRadius_pos (h.endNumbers_spec hn u).1)
    (fun u c ↦ h.slope_mul_scaledRead hn u c) u

end IsFrameData

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)} {ax} {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (i + 1)) (Fin (k + n)) ℝ} (C : FrameChoice S ax R)
  (hne : ∀ {L} (D : S.Data L) u,
    (C.frame D).lift u (dualRow ((C.frame D).rows u) (Fin.last i)) ax ≠ 0)
  (hneg : ∀ {L} (D : S.Data L) u, (C.frame D).endSlope u < 0)
  (hcubic : ∀ {L} (D : S.Data L) u Y, (C.frame D).model (Y, u) =
    inflectionCubic ((C.frame D).endInflection u) ((C.frame D).endValue u)
      ((C.frame D).endSlope u) Y)
  (K : CoordinateFactors k n S)
  (base : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
  (hbase : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (base D))
  (hpoint : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
    C.point D s = euclidVectorL (k + (n + 1)) (base D s.1))

include hcubic in
/-- **Ends at the normalised ends begin where the zoom with the factors of their weights stops.** -/
theorem FrameChoice.normalisedEnds_start {L : SimplexCategoryᵒᵖ} (D : S.Data L)
    (t : (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1)) → ℝ) (s : ExtSimplex L.unop.len)
    (ht : K.factor D s.1 = halfWeightFactor (t s.1))
    (M : (Fin (L.unop.len + 1) → ℝ) → ℝ) (endProfile : ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ)
    (endFraming : (Fin (L.unop.len + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (i + 1)) ℝ)
    (endProduct : (Fin (L.unop.len + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (endScale endFactor : (Fin (L.unop.len + 1) → ℝ) → ℝ) :
    let G := (C.endNumbers hne hneg).weightedZoom K C.toGraphChoice base hbase hpoint
    let a := G.size (fun _ ↦ 1) D
    let b := G.shift (fun _ ↦ 1) D
    let E := (C.frame D).normalisedEnds ax hi t M endProfile endFraming endProduct endScale
      endFactor
    E.centre s.1 = zoomedCentre b a (C.frame D).centre s.1 ∧
      E.plane s.1 = zoomedPlane a (C.frame D).plane s.1 ∧
      E.startRows s.1 = (C.frame D).startRows a (fun u ↦ rowWeightFactor hi (t u)) s.1 ∧
      E.startProduct s.1 = (C.frame D).startProduct a s.1 ∧
      ∀ Y, E.startProfile (Y, s.1) =
        ((C.frame D).model (b s.1 ax.castSucc + a s.1 ax.castSucc * Y, s.1) -
          b s.1 (Fin.last (k + n))) / a s.1 (Fin.last (k + n)) := by
  intro G a b E
  obtain ⟨hb, ha⟩ := C.weightedZoom_shift_size hne hneg K base hbase hpoint D s ht
  refine ⟨?_, ?_, ?_, ?_, fun Y ↦ ?_⟩
  · funext r
    simp only [E, StraightFrame.normalisedEnds, zoomedCentre, G, a, b, ha, hb]
  · simp only [E, StraightFrame.normalisedEnds, zoomedPlane, G, a, ha]
  · simp only [E, StraightFrame.normalisedEnds, StraightFrame.startRows,
      StraightFrame.scaledRead, G, a, ha]
  · simp only [E, StraightFrame.normalisedEnds, StraightFrame.startProduct,
      StraightFrame.scaledRead, G, a, ha]
  · simp only [G, a, b, ha, hb]
    exact (StraightFrame.model_normalising (hne D) (hneg D) (hcubic D) s.1 Y).symm

end TangleGeneral.Higher

end
