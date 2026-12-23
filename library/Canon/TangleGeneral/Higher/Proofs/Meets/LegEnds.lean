import Canon.TangleGeneral.Higher.Proofs.Birth.LegDualStart
import Canon.TangleGeneral.Higher.Proofs.Meets.EndAllowed
import Canon.TangleGeneral.Higher.Proofs.Meets.EndCorners
import Canon.TangleGeneral.Higher.Proofs.Meets.EndPlane
import Canon.TangleGeneral.Higher.Proofs.Meets.EndValue
import Canon.TangleGeneral.Higher.Proofs.Meets.LegParameters
import Canon.TangleGeneral.Higher.Proofs.Meets.MeetPlane

/-!
# The ends of the moves of framings of the chain at the meets

At parameters of a meet the fields at the normalised straight end of data at the inflection go to
those of the chosen maps: the cubic before the map, its framing, the product read by the carried
mark on the lifts along the slope of the zoomed values along the fold, which are the planes of the
zoomed sources, the scale of the flat weights, and a given factor at both times.

## Main definitions

* `TangleGeneral.Higher.legEndSlope`: the slope of the zoomed values along the fold.
* `TangleGeneral.Higher.legEndProfile`, `legEndFraming`, `legEndProduct`: the fields at the end.
* `TangleGeneral.Higher.legMeetEnds`: **the ends.**

## Main results

* `TangleGeneral.Higher.IsFrameData.isDualEnds_legMeetEnds`: **they are ends of moves.**
* `TangleGeneral.Higher.isMeetEndAt_legMeetEnds`: **they end at the models of the chosen maps.**
* `TangleGeneral.Higher.legEndSlope_map`, `legMeetEnds_fixed_map`: **they are natural.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Generation (chirality)
open TangleGeneral.Generation.OpenCurve (simplexPoint)
open CobordismLow.Sites (pairProfile)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)} {ι : Type} [Fintype ι]
  (A : ι → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ)
  (hi : (p : ℕ) + 1 ≤ m + 1) (hone : ∃ a, A a = 1) {L L' : SimplexCategoryᵒᵖ}

section Fields

variable {K : Fin (k + (m + 2)) → ℕ}
  (σ : PBordSimplex 0 (m + 1 + 1) (k + (m + 2)) K L.unop.len)
  (D : ExtSimplex L.unop.len → BirthPoint k (m + 1)) (g : ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (μ : ExtSimplex L.unop.len → ℝ) (c : (Fin (L.unop.len + 1) → ℝ) → ℝ)
  (z : (meetFrameSet p A : SSet.{0}).obj L)

/-- **The slope of the zoomed sources** at the inflections: that of the values along the fold
there, times the size along the axis over the last one. -/
def legEndSlope (u : Fin (L.unop.len + 1) → ℝ) : ℝ :=
  let a := (inflectionFrame (k := k) (n := m + 1) (Fin.last (k + m)) hi A σ D g
    μ).weightedNormalSize (dataWeights D) u
  deriv (fun Y ↦ foldValue σ (Y, simplexPoint u)) (foldInflection σ (simplexPoint u)) *
    a (Fin.last (k + m) : Fin (k + (m + 1))).castSucc / a (Fin.last (k + (m + 1)))

/-- **The profile at the end**: the cubic before the chosen map. -/
def legEndProfile (x : ℝ × (Fin (L.unop.len + 1) → ℝ)) : ℝ :=
  pairAxisProfile true (fun _ ↦ 0) (x.1 / axisEntry (meetValue hone z x.2), x.2)

/-- **The framing at the end**: that of the chosen map. -/
def legEndFraming (u : Fin (L.unop.len + 1) → ℝ) :
    Matrix (Fin (k + (m + 1))) (Fin ((p : ℕ) + 1)) ℝ :=
  meetEndFraming (startValue id z u) (startValue (meetFraming (p := p) hone) z u)

/-- **The product at the end**: that of the carried mark on the lifts along given slopes. -/
def legEndProduct (u : Fin (L.unop.len + 1) → ℝ) :
    Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ :=
  meetValueProduct (startValue id z u) (startValue (meetFraming (p := p) hone) z u)
    (startValue (meetMapFactor p hone) z u) (c u)

/-- **The ends at the meet** over the normalised straight end of the data. -/
def legMeetEnds (M : (Fin (L.unop.len + 1) → ℝ) → ℝ) : DualEnds k (m + 1) (p : ℕ) L.unop.len :=
  legDualEnds (k := k) (n := m + 1) (Fin.last (k + m)) hi A σ D g μ M (legEndProfile A hone z)
    (legEndFraming A hone z) (legEndProduct A hone (legEndSlope A hi σ D g μ) z)
    (fun _ ↦ (3 * ((m : ℝ) + 2))⁻¹) M

/-- The profile at the end is the standard one over the entry along the axis. -/
theorem legEndProfile_eq (x : ℝ × (Fin (L.unop.len + 1) → ℝ)) :
    legEndProfile A hone z x = pairProfile 0 (x.1 / axisEntry (meetValue hone z x.2)) := by
  simp [legEndProfile, pairAxisProfile, chirality]

include hi in
/-- **The framing at the end pairs positively** with the slopes of the meet. -/
theorem pairing_legEndFraming (u : Fin (L.unop.len + 1) → ℝ) (a : ι)
    (w : Fin ((p : ℕ) + 1) → ℝ) (hw : w ≠ 0) :
    0 < slopeMatrix p (A a) *ᵥ (legEndFraming A hone z u *ᵥ w) ⬝ᵥ w :=
  pairing_meetEndFraming _ _ (Nat.le_of_succ_le_succ hi)
    ((meetMap_spec hone (smoothPoint z (toSimplex u)).2).1 a) w hw

/-- **The product at the end is an inner product.** -/
theorem posDef_legEndProduct (u : Fin (L.unop.len + 1) → ℝ) :
    (legEndProduct A hone c z u).PosDef := by
  obtain ⟨a, ha⟩ := id hone
  have h := meetMap_spec hone (smoothPoint z (toSimplex u)).2
  exact posDef_meetValueProduct (ha ▸ h.1 a) h.2.1

include hi in
/-- **The slopes allow the model at the end.** -/
theorem legEnd_allowed (u : Fin (L.unop.len + 1) → ℝ) (a : ι)
    (y : Fin (k + (m + 1)) → ℝ) (hy : y ≠ 0) :
    let B := dualRows (slopeMatrix p 1) (legEndFraming A hone z u)
    let r := y - (legEndFraming A hone z u * B) *ᵥ y
    let G := splitProduct (legEndFraming A hone z u) B (legEndProduct A hone c z u)
    r ⬝ᵥ G *ᵥ r - (3 * ((m : ℝ) + 2))⁻¹ * (B *ᵥ y ⬝ᵥ B *ᵥ y -
        (B *ᵥ y) (Fin.last (p : ℕ)) * (B *ᵥ y) (Fin.last (p : ℕ))) ≤ 0 →
      0 < slopeMatrix p (A a) *ᵥ y ⬝ᵥ B *ᵥ y := by
  intro B r G hle
  have hp : (p : ℕ) ≤ m := Nat.le_of_succ_le_succ hi
  obtain ⟨a₁, ha₁⟩ := id hone
  have hDir := (smoothPoint z (toSimplex u)).2
  have h := meetMap_spec hone hDir
  have h1 := ha₁ ▸ h.1 a₁
  have hr : r (Fin.last (k + m)) = 0 := sub_meetEndFraming_mulVec_last hp h1 y
  set P := legEndFraming A hone z u
  have hε : (0 : ℝ) ≤ (3 * ((m : ℝ) + 2))⁻¹ := by positivity
  have hε' : (3 * ((m : ℝ) + 2))⁻¹ ≤ meetConeBound :=
    (inv_le_one_of_one_le₀ (by nlinarith [(m : ℕ).cast_nonneg (α := ℝ)])).trans
      (by norm_num [meetConeBound])
  refine meetEnd_allowed hp hone hDir a (c := 0) hε hε' (by simp [meetConeBound]) hy
    (le_of_eq_of_le ?_ hle)
  rw [zero_mul, add_zero]
  refine congrArg (· - _) ?_
  have hPr : (P * B) *ᵥ r = 0 := by
    have hu : IsUnit (slopeMatrix p 1 * P).det :=
      isUnit_det_mul_framing (pairing_meetEndFraming _ _ hp h1)
    have hBP : B * P = 1 := by
      simp only [B, dualRows]
      rw [Matrix.mul_assoc, nonsing_inv_mul _ hu]
    simp only [r]
    rw [← mulVec_mulVec, mulVec_sub, mulVec_mulVec _ _ (P * _), ← Matrix.mul_assoc, hBP,
      Matrix.one_mul, sub_self, mulVec_zero]
  have hsplit : ∀ G₀, r ⬝ᵥ splitProduct P B G₀ *ᵥ r = r ⬝ᵥ G₀ *ᵥ r := fun G₀ ↦ by
    rw [dotProduct_splitProduct, hPr, zero_dotProduct, zero_add, sub_zero]
  exact (hsplit _).trans ((dotProduct_meetValueProduct_of_last hr).symm.trans (hsplit _).symm)

/-- **The profile at the end has its inflection at zero.** -/
theorem isInflectedProfile_legEndProfile (u : Fin (L.unop.len + 1) → ℝ) :
    IsInflectedProfile (fun Y ↦ legEndProfile A hone z (Y, u)) 0 := by
  simp only [legEndProfile_eq]
  exact isInflectedProfile_pairProfile_div
    (exists_isRowPositive_meetValue hone z u).choose_spec.axisEntry_pos

/-- **It is smooth.** -/
theorem contDiff_legEndProfile : ContDiff ℝ ∞ (legEndProfile A hone z) := by
  rw [funext (legEndProfile_eq A hone z)]
  have hentry : ContDiff ℝ ∞ fun u ↦ axisEntry (meetValue hone z u) :=
    contDiff_pi.1 ((contDiff_meetValue hone z).clm_apply contDiff_const) _
  exact (show ContDiff ℝ ∞ (pairProfile 0) by unfold pairProfile; fun_prop).comp
    (contDiff_fst.div (hentry.comp contDiff_snd) fun x ↦
      (exists_isRowPositive_meetValue hone z x.2).choose_spec.axisEntry_pos.ne')

/-- **The framing at the end is smooth.** -/
theorem contDiff_legEndFraming (a : Fin (k + (m + 1))) (c : Fin ((p : ℕ) + 1)) :
    ContDiff ℝ ∞ fun u ↦ legEndFraming A hone z u a c := by
  obtain ⟨hLs, -, -⟩ :=
    (exists_contDiffOn_shiftedSlope (p := p) hone meetConeBound).choose_spec.choose_spec
  have hU := isOpen_meetFrames (k := k) p A
  simp only [legEndFraming, meetEndFraming, submatrix_apply, LinearMap.toMatrix'_apply]
  exact (contDiff_apply ℝ ℝ a).comp (((contDiff_startValue hU contDiffOn_id z).clm_comp
    (contDiff_startValue hU hLs z)).clm_apply contDiff_const)

/-- **So is the product.** -/
theorem contDiff_legEndProduct (hc : ContDiff ℝ ∞ c) (a a' : Fin (k + (m + 1))) :
    ContDiff ℝ ∞ fun u ↦ legEndProduct A hone c z u a a' := by
  obtain ⟨a₁, ha₁⟩ := id hone
  have hshift : ContDiff ℝ ∞ fun u ↦ axisShift (meetValue hone z u) :=
    contDiff_iff_contDiffAt.2 fun u ↦
      (contDiffAt_axisShift (exists_isRowPositive_meetValue hone z u).choose_spec).comp u
        (contDiff_meetValue hone z).contDiffAt
  have hsheared : ∀ b e, ContDiff ℝ ∞ fun u ↦ LinearMap.toMatrix'
      (shearedMap (startValue id z u) (startValue (meetFraming (p := p) hone) z u)
        (startValue (meetMapFactor p hone) z u)).toLinearMap b e := fun b e ↦ by
    simp only [LinearMap.toMatrix'_apply]
    exact (contDiff_apply ℝ ℝ b).comp
      (((contDiff_meetValue hone z).clm_comp hshift).clm_apply contDiff_const)
  refine contDiff_meetValueProduct (fun b e ↦ contDiff_iff_contDiffAt.2 fun u ↦ ?_) hc a a'
  have h := meetMap_spec hone (smoothPoint z (toSimplex u)).2
  have hinv := contDiffAt_inv_apply (fun b e ↦ (hsheared b e).contDiffAt)
    (isUnit_det_shearedMap (ha₁ ▸ h.1 a₁) h.2.1)
  exact contDiffAt_mul_apply (fun b e ↦ hinv e b) hinv b e

end Fields

variable {A hi} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (m + 1 + 1))}
  {K : Fin (k + (m + 2)) → ℕ}
  {σ : LabelledSimplex (r := 0) (e := k) (n := m + 1 + 1)
    (pathStart (markProj π (Mark k (m + 1)))) K L.unop.len}
  {b : C(ExtSimplex L.unop.len, Mark k (m + 1))} {D : ExtSimplex L.unop.len → BirthPoint k (m + 1)}
  {g : ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ} {μ : ExtSimplex L.unop.len → ℝ}
  {z : (meetFrameSet p A : SSet.{0}).obj L}

/-- **The slope of the zoomed sources is smooth.** -/
theorem IsFrameData.contDiff_legEndSlope
    (h : IsFrameData (k := k) (n := m + 1) (Fin.last (k + m)) hi A p σ b D g μ)
    {a₀ : ι} (hA : A a₀ = 1) : ContDiff ℝ ∞ (legEndSlope A hi σ.toPBordSimplex D g μ) := by
  have hn : 1 ≤ m + 1 := Nat.succ_pos m
  have hsize := contDiff_pi.1 ((h.isStraightFrame hn).contDiff_normalisingShift_size
    (h.endAxis_ne_zero hn (by simp; omega) hA) (fun u ↦ (h.endNumbers_spec hn u).1)
    h.contDiff_dataWeights).2
  exact ((contDiff_comp_simplexPoint (h.hasMemberCharts.isSmooth_deriv_foldValue_inflection hn
    h.exists_inflection)).mul (hsize _)).div (hsize _) fun u ↦ (h.legSize_pos hn u _).ne'

/-- **They are ends of moves of framings**, where the frames span the zoomed plane. -/
theorem IsFrameData.isDualEnds_legMeetEnds
    (h : IsFrameData (k := k) (n := m + 1) (Fin.last (k + m)) hi A p σ b D g μ)
    {a₀ : ι} (hA : A a₀ = 1)
    {M : (Fin (L.unop.len + 1) → ℝ) → ℝ} (hM : ContDiff ℝ ∞ M) (hM₀ : ∀ u, 0 < M u)
    (hrange : ∀ s : ExtSimplex L.unop.len,
      let F := inflectionFrame (k := k) (n := m + 1) (Fin.last (k + m)) hi A σ.toPBordSimplex D g μ
      LinearMap.range (startDir (smoothPoint z s).1).toLinearMap =
        LinearMap.range
          (zoomedPlane (F.weightedNormalSize (dataWeights D)) F.plane s.1).toLinearMap) :
    IsDualEnds (fun a ↦ (timedSelection hi : Matrix (Fin ((p : ℕ) + 1)) _ ℝ) * A a) a₀
      (legMeetEnds A hi hone σ.toPBordSimplex D g μ z M) := by
  have hn : 1 ≤ m + 1 := Nat.succ_pos m
  have hplane := (h.isStraightFrame hn).isPlaneField.zoomed
    ((h.isStraightFrame hn).contDiff_normalisingShift_size
      (h.endAxis_ne_zero hn (by simp; omega) hA) (fun u ↦ (h.endNumbers_spec hn u).1)
      h.contDiff_dataWeights).2 (fun u r ↦ h.legSize_pos hn u r)
  refine h.isDualEnds_legDualEnds hn (by simp; omega) hA hM hM₀ (contDiff_legEndProfile A hone z)
    (isInflectedProfile_legEndProfile A hone z) (contDiff_legEndFraming A hone z)
    (contDiff_legEndProduct A hone _ z (h.contDiff_legEndSlope hA)) contDiff_const
    (fun _ ↦ by positivity) hM hM₀ (posDef_legEndProduct A hone _ z) (fun s w ↦ ?_) ?_ ?_
  · rw [legEndFraming, startValue, startValue, toSimplex_val]
    exact plane_meetEndFraming (hplane.idem s) (hrange s) _ (Nat.le_of_succ_le_succ hi) w
  · simpa only [timedSelection_mul_eq_slopeMatrix hi] using pairing_legEndFraming A hi hone z
  · simpa only [timedSelection_mul_eq_slopeMatrix hi, hA] using legEnd_allowed A hi hone _ z

/-- **They end at the models of the chosen maps**, where the centre of the zoomed end vanishes and
the factor is that of the flat weights or more. -/
theorem isMeetEndAt_legMeetEnds (σ : PBordSimplex 0 (m + 1 + 1) (k + (m + 2)) K L.unop.len)
    (M : (Fin (L.unop.len + 1) → ℝ) → ℝ) (s : ExtSimplex L.unop.len)
    (hcentre : let F := inflectionFrame (k := k) (n := m + 1) (Fin.last (k + m)) hi A σ D g μ
      zoomedCentre (F.normalisingShift (Fin.last (k + m))) (F.weightedNormalSize (dataWeights D))
        F.centre s.1 = 0) (hfactor : 6 * ((m : ℝ) + 2) ≤ M s.1) :
    IsMeetEndAt hone (legMeetEnds A hi hone σ D g μ z M) z s where
  centre := hcentre
  framing := by
    show legEndFraming A hone z s.1 = _
    simp only [legEndFraming, startValue, toSimplex_val, id]
  product r hr := by
    show r ⬝ᵥ legEndProduct A hone _ z s.1 *ᵥ r = _
    simp only [legEndProduct, startValue, toSimplex_val, id]
    exact dotProduct_meetValueProduct_of_last hr
  scale := rfl
  factor := hfactor
  profile Y := by
    show legEndProfile A hone z (Y, s.1) = _
    rw [legEndProfile, meetValue_eq]

/-- **The slope of the zoomed sources commutes with maps of vertices** where the data do. -/
theorem legEndSlope_map (φ : L ⟶ L')
    {σ : PBordSimplex 0 (m + 1 + 1) (k + (m + 2)) K L.unop.len}
    {σ' : PBordSimplex 0 (m + 1 + 1) (k + (m + 2)) K L'.unop.len}
    {D' : ExtSimplex L'.unop.len → BirthPoint k (m + 1)}
    {g' : ℝ × (Fin (L'.unop.len + 1) → ℝ) → ℝ} {μ' : ExtSimplex L'.unop.len → ℝ}
    (hσ : σ'.M = Total.map φ.unop.toOrderHom ⁻¹' σ.M)
    (hI : ∀ s, (σ'.I (Fin.last (k + (m + 1)))).a 0 s =
      (σ.I (Fin.last (k + (m + 1)))).a 0 (ExtSimplex.map φ.unop.toOrderHom s))
    {s : ExtSimplex L'.unop.len} (hD : D' s = D (ExtSimplex.map φ.unop.toOrderHom s))
    (hg : ∀ Y, g' (Y, s.1) = g (Y, (ExtSimplex.map φ.unop.toOrderHom s).1))
    (hμ : μ' s = μ (ExtSimplex.map φ.unop.toOrderHom s)) :
    legEndSlope A hi σ' D' g' μ' s.1 =
      legEndSlope A hi σ D g μ (ExtSimplex.map φ.unop.toOrderHom s).1 := by
  have ht : dataWeights D' s.1 = dataWeights D (ExtSimplex.map φ.unop.toOrderHom s).1 := by
    simp only [dataWeights, Generation.OpenCurve.simplexPoint_val, hD]
  have hF := inflectionFrame_fixed_map (k := k) (n := m + 1) (Fin.last (k + m)) hi A hσ hI hD hg
    hμ
  have hsize : (inflectionFrame (k := k) (n := m + 1) (Fin.last (k + m)) hi A σ' D' g'
      μ').weightedNormalSize (dataWeights D') s.1 =
      (inflectionFrame (k := k) (n := m + 1) (Fin.last (k + m)) hi A σ D g μ).weightedNormalSize
        (dataWeights D) (ExtSimplex.map φ.unop.toOrderHom s).1 := by
    have e : ∀ {l : ℕ} (F : StraightFrame k (m + 1) (p : ℕ) l) t u,
        F.weightedNormalSize t u = (F.fixed u).weightedNormalSize (fun _ ↦ t u) 0 :=
      fun _ _ _ ↦ rfl
    rw [e, e _ _ (ExtSimplex.map φ.unop.toOrderHom s).1, hF, ht]
  simp only [legEndSlope, Generation.OpenCurve.simplexPoint_val, hsize,
    foldInflection_map hσ hI, foldValue_map hσ hI]

/-- **They commute with maps of vertices** where the data, the parameters and the factor do. -/
theorem legMeetEnds_fixed_map (φ : L ⟶ L')
    {σ : PBordSimplex 0 (m + 1 + 1) (k + (m + 2)) K L.unop.len}
    {σ' : PBordSimplex 0 (m + 1 + 1) (k + (m + 2)) K L'.unop.len}
    {D' : ExtSimplex L'.unop.len → BirthPoint k (m + 1)}
    {g' : ℝ × (Fin (L'.unop.len + 1) → ℝ) → ℝ} {μ' : ExtSimplex L'.unop.len → ℝ}
    {z' : (meetFrameSet p A : SSet.{0}).obj L'} (hz : z' = (meetFrameSet p A : SSet.{0}).map φ z)
    {M : (Fin (L.unop.len + 1) → ℝ) → ℝ} {M' : (Fin (L'.unop.len + 1) → ℝ) → ℝ}
    (hσ : σ'.M = Total.map φ.unop.toOrderHom ⁻¹' σ.M)
    (hI : ∀ s, (σ'.I (Fin.last (k + (m + 1)))).a 0 s =
      (σ.I (Fin.last (k + (m + 1)))).a 0 (ExtSimplex.map φ.unop.toOrderHom s))
    {s : ExtSimplex L'.unop.len} (hD : D' s = D (ExtSimplex.map φ.unop.toOrderHom s))
    (hg : ∀ Y, g' (Y, s.1) = g (Y, (ExtSimplex.map φ.unop.toOrderHom s).1))
    (hμ : μ' s = μ (ExtSimplex.map φ.unop.toOrderHom s))
    (hM : M' s.1 = M (ExtSimplex.map φ.unop.toOrderHom s).1) :
    (legMeetEnds A hi hone σ' D' g' μ' z' M').fixed s.1 =
      (legMeetEnds A hi hone σ D g μ z M).fixed (ExtSimplex.map φ.unop.toOrderHom s).1 := by
  subst hz
  refine legDualEnds_fixed_map (k := k) (n := m + 1) (Fin.last (k + m)) hi A hσ hI hD hg hμ hM
    (fun Y ↦ ?_) ?_ ?_ rfl hM
  · simp only [legEndProfile, meetValue_map, pairAxisProfile]
  · simp only [legEndFraming, startValue_map]
  · simp only [legEndProduct, startValue_map]
    exact congrArg _ (legEndSlope_map φ hσ hI hD hg hμ)

end TangleGeneral.Higher

end
