import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.WindowCore
import Canon.Other.Proofs.Lemmas.Skein.MarkedStrands.Window
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftPath
import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.Relations

/-!
# Windows of a link in the slid surface

A resolution window shrinks to one whose closed square lies in the square of the first, with the
same resolution. The slide carries a window to a positive chart of the punctured surface. In a
window a strand has the direction of the path of the shape through its point.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}

/-- An odd increasing map of the line that fixes `[-3/4, 3/4]` and brings the rest nearer. -/
def shrinkLine (s : ℝ) : ℝ :=
  s - expNegInvGlue (s - 3 / 4) / 2 + expNegInvGlue (-s - 3 / 4) / 2

lemma contDiff_shrinkLine : ContDiff ℝ ∞ shrinkLine :=
  (contDiff_id.sub ((expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).div_const 2)).add
    ((expNegInvGlue.contDiff.comp (contDiff_id.neg.sub contDiff_const)).div_const 2)

lemma deriv_expNegInvGlue_le (x : ℝ) : deriv expNegInvGlue x < 1 := by
  rcases lt_trichotomy x 0 with hs | hs | hs
  · have : expNegInvGlue =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_le_nhds hs] with r hr using expNegInvGlue.zero_of_nonpos hr
    simp [this.deriv_eq]
  · rw [hs, IsLocalMin.deriv_eq_zero]
    · norm_num
    · exact Eventually.of_forall fun r => by
        rw [expNegInvGlue.zero]; exact expNegInvGlue.nonneg r
  · have he : HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
      have h1 := ((hasDerivAt_inv hs.ne').neg).exp
      rw [neg_neg] at h1
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [eventually_gt_nhds hs] with r hr
      simp [expNegInvGlue, not_le.2 hr]
    rw [he.deriv]
    have hu : 0 < x⁻¹ := inv_pos.2 hs
    have hlt : (x⁻¹) ^ 2 < Real.exp (x⁻¹) := by
      generalize x⁻¹ = u at hu ⊢
      have h3 := Real.sum_le_exp_of_nonneg hu.le 4
      simp [Finset.sum_range_succ, Nat.factorial] at h3
      nlinarith [mul_nonneg hu.le (sq_nonneg (u - 3 / 2))]
    rw [Real.exp_neg, ← inv_pow, inv_mul_lt_iff₀ (Real.exp_pos _), mul_one]
    exact hlt

lemma deriv_shrinkLine_pos (s : ℝ) : 0 < deriv shrinkLine s := by
  have h : ∀ y, HasDerivAt expNegInvGlue (deriv expNegInvGlue y) y := fun y =>
    ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) y).hasDerivAt
  have h2 : HasDerivAt (fun x => expNegInvGlue (-x - 3 / 4))
      (deriv expNegInvGlue (-s - 3 / 4) * -1) s :=
    HasDerivAt.comp (h₂ := expNegInvGlue) (h := fun x => -x - 3 / 4) s (h _)
      ((hasDerivAt_id' s).fun_neg.sub_const _)
  have hd : HasDerivAt shrinkLine
      (1 - deriv expNegInvGlue (s - 3 / 4) / 2 + deriv expNegInvGlue (-s - 3 / 4) * -1 / 2) s :=
    ((hasDerivAt_id' s).sub (((h _).comp_sub_const s _).div_const 2)).add
      (h2.div_const 2)
  rw [hd.deriv]
  linarith [deriv_expNegInvGlue_le (s - 3 / 4), deriv_expNegInvGlue_le (-s - 3 / 4)]

lemma shrinkLine_strictMono : StrictMono shrinkLine := strictMono_of_deriv_pos deriv_shrinkLine_pos

lemma shrinkLine_eq_self {s : ℝ} (h : |s| ≤ 3 / 4) : shrinkLine s = s := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [shrinkLine, expNegInvGlue.zero_of_nonpos (by linarith),
    expNegInvGlue.zero_of_nonpos (by linarith)]
  ring

lemma abs_shrinkLine_lt {s : ℝ} (h : |s| ≤ 1) : |shrinkLine s| < 1 := by
  have hp := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have e1 := shrinkLine_strictMono.monotone h2
  have e2 := shrinkLine_strictMono.monotone h1
  have g : expNegInvGlue (-(1 : ℝ) - 3 / 4) = 0 := expNegInvGlue.zero_of_nonpos (by norm_num)
  have g' : shrinkLine 1 < 1 ∧ -1 < shrinkLine (-1) := by
    simp only [shrinkLine]
    rw [g, show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num,
      show -(-(1 : ℝ)) - 3 / 4 = 1 / 4 by norm_num]
    constructor <;> linarith
  rw [abs_lt]
  constructor <;> linarith [g'.1, g'.2]

lemma shrinkLine_eq_zero {s : ℝ} : shrinkLine s = 0 ↔ s = 0 := by
  have h0 : shrinkLine 0 = 0 := shrinkLine_eq_self (by norm_num)
  exact ⟨fun h => shrinkLine_strictMono.injective (h.trans h0.symm), fun h => h ▸ h0⟩

/-- The shrinking map of the plane, coordinate by coordinate. -/
def shrinkPlane (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i => shrinkLine (z i)

@[simp] lemma shrinkPlane_apply (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    shrinkPlane z i = shrinkLine (z i) := rfl

lemma contDiff_shrinkPlane : ContDiff ℝ ∞ shrinkPlane :=
  contDiff_euclidean.2 fun i => contDiff_shrinkLine.comp (contDiff_piLp_apply 2)

lemma shrinkPlane_injective : Function.Injective shrinkPlane := fun x y e => by
  ext i
  exact shrinkLine_strictMono.injective (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v i) e)

lemma shrinkPlane_eq_self {z : EuclideanSpace ℝ (Fin 2)} (h : ∀ i, |z i| ≤ 3 / 4) :
    shrinkPlane z = z := by
  ext i
  exact shrinkLine_eq_self (h i)

lemma shrinkPlane_mem_modelSquare {z : EuclideanSpace ℝ (Fin 2)} (h : ∀ i, |z i| ≤ 1) :
    shrinkPlane z ∈ modelSquare := fun i => abs_shrinkLine_lt (h i)

lemma shrinkPlane_mem_crossingShape {z : EuclideanSpace ℝ (Fin 2)} :
    shrinkPlane z ∈ crossingShape ↔ z ∈ crossingShape := by
  simp [crossingShape, shrinkLine_eq_zero]

lemma abs_le_of_mem_coreDisc {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ coreDisc) (i : Fin 2) :
    |z i| ≤ 3 / 4 := by
  have h := (PiLp.norm_apply_le z i).trans (mem_closedBall_zero_iff.1 hz)
  rw [Real.norm_eq_abs] at h
  linarith

lemma fderiv_shrinkPlane (z : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ shrinkPlane z = stretch fun i => deriv shrinkLine (z i) := by
  refine HasFDerivAt.fderiv (hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun i =>
    HasFDerivAt.hasFDerivWithinAt ?_))
  refine ((contDiff_shrinkLine.differentiable (by simp) (z i)).hasDerivAt.comp_hasFDerivAt z
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 z i)).congr_fderiv ?_
  ext v
  simp

namespace IsPlanarWindow

variable (hφ : IsPlanarWindow S φ)
include hφ

lemma notMem_boundary (z : EuclideanSpace ℝ (Fin 2)) : φ z ∉ S.boundary :=
  ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hφ.2.2 z).1

/-- A window read through the shrinking map is a window. -/
lemma comp_shrinkPlane : IsPlanarWindow S (φ ∘ shrinkPlane) := by
  refine ⟨hφ.1.comp contDiff_shrinkPlane.contMDiff, hφ.2.1.comp shrinkPlane_injective, fun z => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hφ.2.2 (shrinkPlane z)
  refine ⟨h1, h2, ?_⟩
  have e : ∀ i, mfderiv (𝓡 2) (𝓡∂ 2) (φ ∘ shrinkPlane) z (EuclideanSpace.single i 1) =
      deriv shrinkLine (z i) • mfderiv (𝓡 2) (𝓡∂ 2) φ (shrinkPlane z)
        (EuclideanSpace.single i 1) := fun i => by
    rw [mfderiv_comp z ((hφ.1 _).mdifferentiableAt (by simp))
      (contDiff_shrinkPlane.differentiable (by simp) z).mdifferentiableAt, mfderiv_eq_fderiv,
      fderiv_shrinkPlane]
    refine Eq.trans (congrArg (mfderiv (𝓡 2) (𝓡∂ 2) φ (shrinkPlane z)) ?_) (map_smul _ _ _)
    show stretch (fun j => deriv shrinkLine (z j)) (EuclideanSpace.single i (1 : ℝ)) =
      deriv shrinkLine (z i) • EuclideanSpace.single i (1 : ℝ)
    ext j
    by_cases hj : j = i <;> simp [hj]
  rw [e, e]
  exact (h3.smul_smul_iff _ _).2 (mul_pos (deriv_shrinkLine_pos _) (deriv_shrinkLine_pos _))

/-- The coordinates of a window undo its differential. -/
lemma differential_coords_mfderiv (z v : EuclideanSpace ℝ (Fin 2)) :
    hφ.coords.differential (φ z) (mfderiv (𝓡 2) (𝓡∂ 2) φ z v) = v := by
  have h := ((hφ.coords.hasMFDerivAt (mem_range_self z)).comp z
    ((hφ.1 z).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [show hφ.coords.toFun ∘ φ = id from funext fun w => hφ.coords_apply w, mfderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

end IsPlanarWindow

/-- The shrunk window has the same resolution, and its closed square is in the old square. -/
lemma CurveDiagram.IsResolution.comp_shrinkPlane {D DA DB : CurveDiagram S}
    (h : CurveDiagram.IsResolution φ D DA DB) :
    CurveDiagram.IsResolution (φ ∘ shrinkPlane) D DA DB := by
  have hW := h.isCrossingWindow
  have hm : ∀ {z}, z ∈ modelSquare →
      ((φ ∘ shrinkPlane) z ∈ D.image ↔ z ∈ crossingShape) := fun hz =>
    (hW.mem_image_iff (shrinkPlane_mem_modelSquare fun i => (hz i).le)).trans
      shrinkPlane_mem_crossingShape
  have hW' : D.IsCrossingWindow (φ ∘ shrinkPlane) := by
    refine ⟨hW.1.comp_shrinkPlane, Set.ext fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨hD, z, hz, rfl⟩
      exact ⟨z, ⟨(hm hz).1 hD, hz⟩, rfl⟩
    · rintro ⟨z, ⟨hc, hz⟩, rfl⟩
      exact ⟨(hm hz).2 hc, z, hz, rfl⟩
  have hi : ∀ T ⊆ coreDisc, (φ ∘ shrinkPlane) '' T = φ '' T := fun T hT =>
    image_congr fun z hz => congrArg φ (shrinkPlane_eq_self (abs_le_of_mem_coreDisc (hT hz)))
  obtain ⟨hA, hB⟩ := hW.isResolution_iff.1 h
  refine hW'.isResolution_iff.2 ⟨?_, ?_⟩
  · rw [hi _ subset_rfl, hi _ inter_subset_right]; exact hA
  · rw [hi _ subset_rfl, hi _ inter_subset_right]; exact hB

/-- A strand in a window has the direction of the path of the shape through its point. -/
lemma HasShape.exists_piece_direction {P : PairShape} {X : CurveDiagram S} (h : HasShape φ P X)
    (hφ : IsPlanarWindow S φ) {z : EuclideanSpace ℝ (Fin 2)} (hz : ∀ i, |z i| < 19 / 20)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ X.directions (φ z)) :
    ∃ m s, P.piece m s = z ∧ ∃ r : ℝ,
      hφ.coords.differential (φ z) u = r • deriv (P.piece m) s := by
  obtain ⟨i, t₀, ht₀, hx₀, ρ, -, -, rfl⟩ := hu
  obtain ⟨t, ht, hx, hv⟩ : ∃ t ∈ Icc (0 : ℝ) 1, X.curve i t = φ z ∧
      curveVelocityWithin S (X.isArc i) (X.curve i) t =
        curveVelocityWithin S (X.isArc i) (X.curve i) t₀ := by
    rcases hi : X.isArc i with _ | _
    · obtain ⟨k, hk, -, hke⟩ := CurveDiagram.exists_unit_translate (D := X) i (t := t₀)
        (by simp [hi, innerDomain])
      exact ⟨_, hk, hke.trans hx₀, X.curveVelocityWithin_add_int hi t₀ k⟩
    · rw [hi] at ht₀
      exact ⟨t₀, ht₀, hx₀, rfl⟩
  have hcov := h.isCoveredNear_piece hφ (X.isRegularPath i) ht
    (fun y hy => X.apply_mem_image i (X.Icc_subset_paramDomain i hy))
    (hx ▸ mem_image_of_mem φ hz)
  have key : ∀ w, IsForward S (piecePath φ P) (fun _ => true) (X.curve i t) w →
      ∃ m s, P.piece m s = z ∧ ∃ r : ℝ,
        hφ.coords.differential (φ z) w = r • deriv (P.piece m) s := by
    rintro w ⟨m, t', ht', r, hm, rfl, -⟩
    refine ⟨m, pieceParam t', hφ.2.1 (hm.trans hx), r * (19 / 10), ?_⟩
    rw [velocity_piecePath hφ m ht', mul_smul]
    refine (map_smul _ r _).trans (congrArg (r • ·) ?_)
    rw [show z = P.piece m (pieceParam t') from (hφ.2.1 (hm.trans hx)).symm]
    exact hφ.differential_coords_mfderiv _ _
  rcases isForward_or_neg (ε := fun _ => true) (isRegularPath_piecePath hφ)
    (X.isRegularPath i) ht hcov with hf | hf
  · obtain ⟨m, s, hms, r, hr⟩ := key _ hf
    rw [X.curveVelocityWithin_true i ht, hv] at hr
    exact ⟨m, s, hms, ρ * r, by rw [map_smul, hr, smul_smul]⟩
  · obtain ⟨m, s, hms, r, hr⟩ := key _ hf
    rw [map_neg, X.curveVelocityWithin_true i ht, hv] at hr
    exact ⟨m, s, hms, -(ρ * r), by rw [map_smul, ← neg_neg (hφ.coords.differential _ _), hr,
      smul_neg, smul_smul, neg_smul]⟩

namespace ShiftBoxes

variable (B : ShiftBoxes S)

/-- A window carried by the slide into the punctured surface. -/
def slideWindow (hφ : IsPlanarWindow S φ) (z : EuclideanSpace ℝ (Fin 2)) : S.punctured :=
  ⟨B.slide (φ z), B.slide_notMem_marked (hφ.notMem_boundary z)⟩

/-- A slid window is a positive chart of the punctured surface. -/
lemma isPositivePlaneChart_slideWindow (hφ : IsPlanarWindow S φ) :
    Skein.IsPositivePlaneChart S.puncturedOrientation (B.slideWindow hφ) := by
  have hs : ∀ z, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ B.slide (φ z) := fun z =>
    B.contMDiffAt_slide (hφ.notMem_boundary z)
  set f : EuclideanSpace ℝ (Fin 2) → S.carrier := B.slide ∘ φ
  have hf : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ f := fun z => (hs z).comp z (hφ.1 z)
  have hψ : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ (B.slideWindow hφ) :=
    (ContMDiff.subtypeVal_comp_iff S.punctured _).1 hf
  have hd : ∀ z v, mfderiv (𝓡 2) (𝓡∂ 2) f z v =
      differential (𝓡∂ 2) (𝓡∂ 2) B.slide (φ z) (mfderiv (𝓡 2) (𝓡∂ 2) φ z v) := fun z v =>
    DFunLike.congr_fun (mfderiv_comp z ((hs z).mdifferentiableAt (by simp))
      ((hφ.1 z).mdifferentiableAt (by simp))) v
  have hbij : ∀ z, Function.Bijective (mfderiv (𝓡 2) (𝓡∂ 2) f z) := fun z => by
    let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (mfderiv (𝓡 2) (𝓡∂ 2) f z).toLinearMap
    have hinj : Function.Injective A := fun v w e => hφ.injective_mfderiv z
      (B.injective_differential_slide (hφ.notMem_boundary z)
        ((hd z v).symm.trans (e.trans (hd z w))))
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := A)).1 hinj⟩
  have hfo : IsOpenMap f := isOpenMap_of_bijective_mfderiv (hf.of_le (by simp)) hbij
  have hfinj : Function.Injective f := fun x y e => hφ.2.1
    (B.injOn_slide (hφ.notMem_boundary x) (hφ.notMem_boundary y) e)
  refine ⟨.of_continuous_injective_isOpenMap hψ.continuous
    (fun x y e => hfinj (congrArg Subtype.val e)) fun U hU => ?_, hψ, fun z => ?_⟩
  · have : B.slideWindow hφ '' U = Subtype.val ⁻¹' (f '' U) := Set.ext fun x =>
      ⟨fun ⟨y, hy, e⟩ => ⟨y, hy, congrArg Subtype.val e⟩,
        fun ⟨y, hy, e⟩ => ⟨y, hy, Subtype.ext e⟩⟩
    rw [this]
    exact (hfo U hU).preimage continuous_subtype_val
  · refine (Skein.isPositiveFrame_restrict_iff (o := S.orientation) (U := S.punctured)
      (hψ.mdifferentiableAt (by simp)) _).1 ?_
    have h := (B.isPositiveFrame_slide (hφ.notMem_boundary z) _ _).2 (hφ.2.2 z).2.2
    have h' : MarkedSurface.IsPositiveFrame (f z)
        (mfderiv (𝓡 2) (𝓡∂ 2) f z (EuclideanSpace.single 0 1))
        (mfderiv (𝓡 2) (𝓡∂ 2) f z (EuclideanSpace.single 1 1)) := by
      exact (congrArg₂ (MarkedSurface.IsPositiveFrame (f z)) (hd z _) (hd z _)).mpr h
    refine (congrArg (Canon.IsPositiveFrame _) (funext fun j => ?_)).mpr h'
    obtain ⟨k, rfl⟩ : ∃ k, Fin.cast finrank_euclideanSpace_fin.symm k = j :=
      ⟨Fin.cast finrank_euclideanSpace_fin j, by simp⟩
    fin_cases k <;> rfl

end ShiftBoxes

end Canon.MarkedSurface

end
