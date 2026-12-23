import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabIsotopy
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.EdgeColumn
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.ModelColumn
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Pushing a column over an edge along its chart

A column over a half plane chart of the model triangle goes to the slab as a chart away from the
edge. An increasing map of the first coordinate of the column that moves a compact interval only
extends to an isotopy of the slab supported in the column, which keeps the vertical of the column
where it is full.

## Main definitions

* `Canon.QuantumTrace.edgeSlab`, `columnField`: the column and its vertical in the slab.

## Main results

* `Canon.QuantumTrace.exists_edgePush`
-/

noncomputable section

open Set Filter Function Real
open scoped ContDiff Topology Manifold

namespace Canon.QuantumTrace

open Skein StripModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A column over a half plane chart carried to the slab. -/
def edgeSlab (ψ : EuclideanHalfSpace 2 → (surface false).punctured) (c r : ℝ) (q : E) : E :=
  slabPoint (coordAt false (column (ψ ∘ halfPlanePoint) c r q))

/-- The vertical of a column carried to the slab. -/
def columnField (r : ℝ) : E := !₂[r / 2, 0, 0]

variable {ψ : EuclideanHalfSpace 2 → (surface false).punctured} {c r : ℝ}

/-- The coordinates of a point of a column in the slab. -/
lemma edgeSlab_eq (q : E) : edgeSlab ψ c r q =
    !₂[(c + r * q 2 + slabShift (edgeCoord ψ (Skein.planePoint q))) / 2,
      (edgeCoord ψ (Skein.planePoint q)).2, (edgeCoord ψ (Skein.planePoint q)).1] := by
  rw [edgeSlab, coordAt_edgeColumn]
  rfl

/-- A column in the slab is affine along its vertical. -/
lemma edgeSlab_add_vertical (q : E) (s : ℝ) :
    edgeSlab ψ c r (q + s • Skein.vertical) = edgeSlab ψ c r q + s • columnField r := by
  have e : Skein.planePoint (q + s • Skein.vertical) = Skein.planePoint q :=
    plane_ext (by simp [Skein.planePoint, Skein.vertical])
      (by simp [Skein.planePoint, Skein.vertical])
  rw [edgeSlab_eq, edgeSlab_eq, e]
  ext i
  fin_cases i <;> simp [columnField, Skein.vertical]
  ring

/-- The framed points of a piece of a column in the slab. -/
theorem slabFramed_image_edgePiece (S : Set E) :
    slabFramed '' columnPiece (ψ ∘ halfPlanePoint) c r S =
      (fun q => (edgeSlab ψ c r q, columnField r)) '' S := by
  rw [columnPiece, image_image]
  refine image_congr fun q _ => Prod.ext ?_ ?_
  · rw [slabFramed, frameCoord_vertical]
    rfl
  · rw [slabFramed, frameCoord_vertical]
    ext i
    fin_cases i <;> simp [slabVector, columnField, Prod.mk_zero_zero]

section Coordinates

variable (hψ : IsPositiveHalfPlaneChart (surface false).puncturedOrientation ψ)
include hψ

/-- A column in the slab is smooth. -/
lemma contDiffOn_edgeSlab : ContDiffOn ℝ ∞ (edgeSlab ψ c r) {q | 0 ≤ q 0} := by
  have hp : ContDiffOn ℝ ∞ (fun q : E => edgeCoord ψ (Skein.planePoint q)) {q | 0 ≤ q 0} :=
    (contDiffOn_edgeCoord hψ).comp contDiff_modelPlanePoint.contDiffOn fun q hq =>
      show 0 ≤ Skein.planePoint q 0 by simpa [Skein.planePoint] using hq
  have h := contDiffOn_slabPoint.comp
    (hp.fst.prodMk (hp.snd.prodMk ((contDiff_const (c := c)).add ((contDiff_const (c := r)).mul
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)).contDiffOn))
    fun q _ => (edgeCoord_mem (Skein.planePoint q)).2
  exact h.congr fun q _ => by rw [edgeSlab, coordAt_edgeColumn]; rfl

/-- A column in the slab has distinct points. -/
lemma injOn_edgeSlab (hr : r ≠ 0) : InjOn (edgeSlab ψ c r) {q | 0 ≤ q 0} := fun p hp q hq h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (coordAt_injective false (slabPoint_injective h))
  have h1' := congrArg Subtype.val (hψ.1.injective h1)
  ext i
  fin_cases i
  · simpa [halfPlanePoint, max_eq_left (show 0 ≤ p 0 from hp),
      max_eq_left (show 0 ≤ q 0 from hq)] using
      congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h1'
  · simpa [halfPlanePoint] using congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h1'
  · simpa [column, hr] using h2

/-- Away from the edge a column keeps the orientation in the slab. -/
lemma det_fderiv_edgeSlab_pos (hr : 0 < r) {q : E} (hq : 0 < q 0) :
    0 < (fderiv ℝ (edgeSlab ψ c r) q).det := by
  set v := Skein.planePoint q
  have hv : 0 < v 0 := by simpa [v, Skein.planePoint] using hq
  have hnv : halfPlane ∈ 𝓝 v :=
    mem_of_superset ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds hv)
      fun w h => show (0 : ℝ) ≤ w 0 from le_of_lt h
  have hd : HasFDerivAt (edgeCoord ψ) (fderivWithin ℝ (edgeCoord ψ) halfPlane v) v :=
    ((contDiffOn_edgeCoord hψ).differentiableOn (by simp) v hv.le).hasFDerivWithinAt.hasFDerivAt hnv
  set D := fderivWithin ℝ (edgeCoord ψ) halfPlane v
  have hχ := ((contDiffAt_slabShift (edgeCoord_mem (ψ := ψ) v).2).differentiableAt
    (by simp)).hasFDerivAt.comp v hd
  set S := (fderiv ℝ slabShift (edgeCoord ψ v)).comp D
  have hdq : DifferentiableAt ℝ (edgeSlab ψ c r) q :=
    ((contDiffOn_edgeSlab hψ).contDiffAt (mem_of_superset
      ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds hq)
      fun w h => show (0 : ℝ) ≤ w 0 from le_of_lt h)).differentiableAt (by simp)
  have hcol : ∀ u : E, fderiv ℝ (edgeSlab ψ c r) q u =
      !₂[(r * u 2 + S (Skein.planePoint u)) / 2, (D (Skein.planePoint u)).2,
        (D (Skein.planePoint u)).1] := fun u => by
    have hl : HasDerivAt (fun s : ℝ => q + s • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add q
    have hlp : HasDerivAt (fun s : ℝ => v + s • Skein.planePoint u) (Skein.planePoint u) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Skein.planePoint u)).const_add v
    have hz : HasDerivAt (fun s : ℝ => c + r * (q 2 + s * u 2)) (r * u 2) 0 := by
      simpa using
        ((((hasDerivAt_id (0 : ℝ)).mul_const (u 2)).const_add (q 2)).const_mul r).const_add c
    have hE := hd.comp_hasDerivAt_of_eq (0 : ℝ) hlp (by simp)
    have hlin := ((((hz.add
      (hχ.comp_hasDerivAt_of_eq (0 : ℝ) hlp (by simp))).div_const 2).smul_const
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
      (((hasFDerivAt_snd (𝕜 := ℝ)).comp_hasDerivAt (0 : ℝ) hE).smul_const
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
      (((hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt (0 : ℝ) hE).smul_const
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
    rw [(hdq.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique
      (hlin.congr_of_eventuallyEq (.of_forall fun s => ?_))]
    · ext i
      fin_cases i <;> simp [S]
    · have e : Skein.planePoint (q + s • u) = v + s • Skein.planePoint u :=
        plane_ext (by simp [v, Skein.planePoint]) (by simp [v, Skein.planePoint])
      ext i
      fin_cases i <;> simp [edgeSlab_eq, e]
  have h0 : Skein.planePoint (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E) =
      Canon.planePoint 1 0 := plane_ext (by simp [Skein.planePoint]) (by simp [Skein.planePoint])
  have h1 : Skein.planePoint (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : E) =
      Canon.planePoint 0 1 := plane_ext (by simp [Skein.planePoint]) (by simp [Skein.planePoint])
  have h2 : Skein.planePoint (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : E) = 0 :=
    plane_ext (by simp [Skein.planePoint]) (by simp [Skein.planePoint])
  have hneg := edgeCoord_det_neg hψ (v := v) hv.le
  show 0 < LinearMap.det _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, hcol, h0, h1, h2]
  nlinarith [mul_pos hr (neg_pos.2 hneg)]

end Coordinates

/-- The line squeezed to an interval. -/
private def squeezeLine (a b t : ℝ) : ℝ := (a + b) / 2 + (b - a) / π * arctan t

/-- An interval stretched to the line. -/
private def stretchLine (a b y : ℝ) : ℝ := tan (π / (b - a) * (y - (a + b) / 2))

/-- The squeezed line is in the interval. -/
private lemma squeezeLine_mem {a b : ℝ} (h : a < b) (t : ℝ) : squeezeLine a b t ∈ Ioo a b := by
  have hπ := pi_pos
  have h1 := mul_lt_mul_of_pos_left (arctan_lt_pi_div_two t) (div_pos (sub_pos.2 h) hπ)
  have h2 := mul_lt_mul_of_pos_left (neg_pi_div_two_lt_arctan t) (div_pos (sub_pos.2 h) hπ)
  have e : (b - a) / π * (π / 2) = (b - a) / 2 := by field_simp
  rw [mul_neg] at h2
  rw [e] at h1 h2
  constructor <;> simp only [squeezeLine] <;> linarith

/-- Stretching undoes squeezing. -/
private lemma stretchLine_squeezeLine {a b : ℝ} (h : a < b) (t : ℝ) :
    stretchLine a b (squeezeLine a b t) = t := by
  rw [stretchLine, squeezeLine, add_sub_cancel_left, ← mul_assoc,
    show π / (b - a) * ((b - a) / π) = 1 by field_simp [sub_ne_zero.2 h.ne', pi_ne_zero], one_mul,
    tan_arctan]

/-- The angle of a point of an interval is between the right angles. -/
private lemma stretchLine_angle {a b y : ℝ} (h : y ∈ Ioo a b) :
    π / (b - a) * (y - (a + b) / 2) ∈ Ioo (-(π / 2)) (π / 2) := by
  have hab : a < b := h.1.trans h.2
  have h0 : 0 < π / (b - a) := div_pos pi_pos (sub_pos.2 hab)
  have e : π / (b - a) * ((b - a) / 2) = π / 2 := by field_simp [sub_ne_zero.2 hab.ne']
  rw [← e]
  constructor <;> nlinarith [mul_lt_mul_of_pos_left h.1 h0, mul_lt_mul_of_pos_left h.2 h0]

/-- Squeezing undoes stretching. -/
private lemma squeezeLine_stretchLine {a b y : ℝ} (h : y ∈ Ioo a b) :
    squeezeLine a b (stretchLine a b y) = y := by
  rw [squeezeLine, stretchLine, arctan_tan (stretchLine_angle h).1 (stretchLine_angle h).2,
    ← mul_assoc, show (b - a) / π * (π / (b - a)) = 1 by
      field_simp [sub_ne_zero.2 (h.1.trans h.2).ne', pi_ne_zero], one_mul, add_sub_cancel]

/-- Stretching is smooth on the interval. -/
private lemma contDiffAt_stretchLine {a b y : ℝ} (h : y ∈ Ioo a b) :
    ContDiffAt ℝ ∞ (stretchLine a b) y :=
  (contDiffAt_tan.2 (cos_pos_of_mem_Ioo (stretchLine_angle h)).ne').comp y
    (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const))

/-- Squeezing has positive derivative. -/
private lemma exists_hasDerivAt_squeezeLine {a b : ℝ} (h : a < b) (t : ℝ) :
    ∃ d > 0, HasDerivAt (squeezeLine a b) d t := by
  refine ⟨(b - a) / π * (1 / (1 + t ^ 2)), ?_, ((hasDerivAt_arctan t).const_mul _).const_add _⟩
  have := div_pos (sub_pos.2 h) pi_pos
  positivity

/-- A smooth plateau, one up to `3 / 4` and a little beyond and zero from `7 / 8`. -/
private def plateau (t : ℝ) : ℝ :=
  smoothTransition (10 * (7 / 8 - t)) * smoothTransition (10 * (7 / 8 + t))

/-- The plateau is full near the segment up to `3 / 4`. -/
private lemma plateau_eq_one {t : ℝ} (h : |t| ≤ 31 / 40) : plateau t = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [plateau, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith), one_mul]

/-- The plateau vanishes from `7 / 8`. -/
private lemma plateau_eq_zero {t : ℝ} (h : 7 / 8 ≤ |t|) : plateau t = 0 := by
  rcases le_abs'.1 h with h | h
  · rw [plateau, smoothTransition.zero_of_nonpos (show 10 * (7 / 8 + t) ≤ 0 by linarith), mul_zero]
  · rw [plateau, smoothTransition.zero_of_nonpos (show 10 * (7 / 8 - t) ≤ 0 by linarith), zero_mul]

/-- The plateau lies between zero and one. -/
private lemma plateau_mem (t : ℝ) : plateau t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

/-- The plateau is smooth. -/
private lemma contDiff_plateau : ContDiff ℝ ∞ plateau :=
  (smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))).mul
    (smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.add contDiff_id)))

/-- A supported family of an open set, carried back along an embedding onto the set with a smooth
inverse, gives a supported diffeotopy. -/
lemma isSupportedDiffeotopic_conj {R R' : E → E} {D K : Set E} {Γ : ℝ → E → E}
    (hRs : ContDiff ℝ ∞ R) (hR's : ContDiffOn ℝ ∞ R' D) (hRD : ∀ x, R x ∈ D)
    (hR'R : ∀ x, R' (R x) = x) (hRR' : ∀ y ∈ D, R (R' y) = y)
    (hRi : ∀ x, Injective (fderiv ℝ R x)) (hKc : IsCompact K) (hKD : K ⊆ D)
    (hΓs : ContDiff ℝ ∞ fun p : ℝ × E => Γ p.1 p.2) (hΓ0 : ∀ y, Γ 0 y = y)
    (hΓD : ∀ s, ∀ y ∈ D, Γ s y ∈ D) (hΓK : ∀ s y, y ∉ K → Γ s y = y)
    (hΓi : ∀ s, Injective (Γ s)) (hΓd : ∀ s y, Injective (fderiv ℝ (Γ s) y)) :
    IsSupportedDiffeotopic fun x => R' (Γ 1 (R x)) := by
  set G : ℝ → E → E := fun s x => R' (Γ s (R x))
  have hRG : ∀ s x, R (G s x) = Γ s (R x) := fun s x => hRR' _ (hΓD s _ (hRD x))
  have hGs : ContDiff ℝ ∞ fun p : ℝ × E => G p.1 p.2 :=
    hR's.comp_contDiff (hΓs.comp (contDiff_fst.prodMk (hRs.comp contDiff_snd)))
      fun p => hΓD _ _ (hRD _)
  refine ⟨G, R' '' K, hKc.image_of_continuousOn (hR's.continuousOn.mono hKD), hGs,
    fun s x hx => ?_, fun x => by simp [G, hΓ0, hR'R], rfl, fun s x y h => ?_, fun s x => ?_⟩
  · show R' _ = x
    rw [hΓK s _ fun h => hx ⟨_, h, hR'R x⟩, hR'R]
  · have := hΓi s (by rw [← hRG, ← hRG, h] : Γ s (R x) = Γ s (R y))
    rw [← hR'R x, this, hR'R]
  · have hG1 : Differentiable ℝ (G s) :=
      (hGs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have hΓ1 : Differentiable ℝ (Γ s) :=
      (hΓs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have h1 := ((hRs.differentiable (by simp) (G s x)).hasFDerivAt.comp x (hG1 x).hasFDerivAt)
    have h2 := (hΓ1 (R x)).hasFDerivAt.comp x (hRs.differentiable (by simp) x).hasFDerivAt
    rw [show R ∘ G s = Γ s ∘ R from funext (hRG s)] at h1
    intro u v huv
    refine hRi x (hΓd s (R x) ?_)
    have e := h1.unique h2
    exact ((DFunLike.congr_fun e u).symm.trans (congrArg (fderiv ℝ R (G s x)) huv)).trans
      (DFunLike.congr_fun e v)

/-- Space squeezed to a box. -/
private def boxPoint (lo hi : Fin 3 → ℝ) (x : E) : E :=
  WithLp.toLp 2 fun i => squeezeLine (lo i) (hi i) (x i)

/-- A box stretched to space. -/
private def boxInv (lo hi : Fin 3 → ℝ) (y : E) : E :=
  WithLp.toLp 2 fun i => stretchLine (lo i) (hi i) (y i)

/-- The open box. -/
private def openCuboid (lo hi : Fin 3 → ℝ) : Set E := {y | ∀ i, y i ∈ Ioo (lo i) (hi i)}

/-- Squeezing space is smooth. -/
private lemma contDiff_boxPoint (lo hi : Fin 3 → ℝ) : ContDiff ℝ ∞ (boxPoint lo hi) :=
  contDiff_euclidean.2 fun i => (contDiff_const.add (contDiff_const.mul contDiff_arctan)).comp
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

section Box

variable {lo hi : Fin 3 → ℝ} (hlh : ∀ i, lo i < hi i)
include hlh

/-- Squeezed space is in the box. -/
private lemma boxPoint_mem (x : E) : boxPoint lo hi x ∈ openCuboid lo hi :=
  fun i => squeezeLine_mem (hlh i) _

/-- Stretching undoes squeezing of space. -/
private lemma boxInv_boxPoint (x : E) : boxInv lo hi (boxPoint lo hi x) = x := by
  ext i
  exact stretchLine_squeezeLine (hlh i) _

/-- The differential of squeezed space is diagonal with positive entries. -/
private lemma exists_fderiv_boxPoint (x : E) :
    ∃ d : Fin 3 → ℝ, (∀ i, 0 < d i) ∧ ∀ u i, fderiv ℝ (boxPoint lo hi) x u i = d i * u i := by
  choose d hd0 hd using fun i : Fin 3 => exists_hasDerivAt_squeezeLine (hlh i) (x i)
  have hRs : DifferentiableAt ℝ (boxPoint lo hi) x :=
    (contDiff_boxPoint lo hi).differentiable (by simp) x
  refine ⟨d, hd0, fun u i => ?_⟩
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hRs.hasFDerivAt
  have h2 := (hd i).hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have := DFunLike.congr_fun (h1.unique h2) u
  simpa [mul_comm] using this

end Box

/-- Stretching a box is smooth. -/
private lemma contDiffOn_boxInv (lo hi : Fin 3 → ℝ) :
    ContDiffOn ℝ ∞ (boxInv lo hi) (openCuboid lo hi) := fun y hy =>
  (contDiffAt_euclidean.2 fun i =>
    ContDiffAt.comp (g := stretchLine (lo i) (hi i)) (f := fun z : E => z i) y
      (contDiffAt_stretchLine (hy i))
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).contDiffAt).contDiffWithinAt

/-- A squeezed box off the edge gives a chart of the slab in a column. -/
private lemma isSlabChart_boxPoint
    (hψ : IsPositiveHalfPlaneChart (surface false).puncturedOrientation ψ) (hr : 0 < r)
    {lo hi : Fin 3 → ℝ} (hlh : ∀ i, lo i < hi i) (h0 : 0 ≤ lo 0) :
    IsSlabChart (edgeSlab ψ c r ∘ boxPoint lo hi) := by
  have hD0 : ∀ x, 0 < boxPoint lo hi x 0 := fun x => h0.trans_lt (boxPoint_mem hlh x 0).1
  have hopen : IsOpen {q : E | 0 < q 0} := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
  have hes : ∀ q : E, 0 < q 0 → ContDiffAt ℝ ∞ (edgeSlab ψ c r) q := fun q hq =>
    ((contDiffOn_edgeSlab hψ).mono fun w hw => show (0 : ℝ) ≤ w 0 from le_of_lt hw).contDiffAt
      (hopen.mem_nhds hq)
  set R := boxPoint lo hi
  have hRs : ContDiff ℝ ∞ R := contDiff_boxPoint lo hi
  have hφs : ContDiff ℝ ∞ (edgeSlab ψ c r ∘ R) := contDiff_iff_contDiffAt.2 fun x =>
    (hes _ (hD0 x)).comp x hRs.contDiffAt
  have hdet : ∀ x, 0 < (fderiv ℝ (edgeSlab ψ c r ∘ R) x).det := fun x => by
    obtain ⟨d, hd0, hd⟩ := exists_fderiv_boxPoint hlh x
    rw [fderiv_comp x ((hes _ (hD0 x)).differentiableAt (by simp))
      (hRs.differentiable (by simp) x), ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    refine mul_pos (det_fderiv_edgeSlab_pos hψ hr (hD0 x)) ?_
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, R, hd]
    exact mul_pos (mul_pos (hd0 0) (hd0 1)) (hd0 2)
  refine ⟨.of_continuous_injective_isOpenMap hφs.continuous (fun x y h => ?_) ?_, hφs, hdet,
    fun x => ?_⟩
  · rw [← boxInv_boxPoint hlh x, ← boxInv_boxPoint hlh y]
    exact congrArg _ (injOn_edgeSlab hψ hr.ne' (hD0 x).le (hD0 y).le h)
  · refine isOpenMap_of_hasStrictFDerivAt_equiv
      (f' := fun x => (fderiv ℝ (edgeSlab ψ c r ∘ R) x).toContinuousLinearEquivOfDetNeZero
        (hdet x).ne') fun x => ?_
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hφs.contDiffAt.hasStrictFDerivAt (by simp)
  · simpa [edgeSlab_eq] using edgeCoord_fst_mem_Ioo hψ (v := Skein.planePoint (R x))
      (by simpa [Skein.planePoint] using hD0 x)

/-- A map of the first coordinate, faded out away from the middle of the column. -/
private def edgeShift (g : ℝ → ℝ) (s : ℝ) (y : E) : E :=
  y + (smoothTransition s * (plateau (y 1) * plateau (y 2)) * (g (y 0) - y 0)) •
    EuclideanSpace.single 0 (1 : ℝ)

/-- The factor by which the map is faded is a weight. -/
private lemma fade_mem (s u v : ℝ) :
    smoothTransition s * (plateau u * plateau v) ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (mul_nonneg (plateau_mem u).1 (plateau_mem v).1),
    mul_le_one₀ (smoothTransition.le_one _) (mul_nonneg (plateau_mem u).1 (plateau_mem v).1)
      (mul_le_one₀ (plateau_mem u).2 (plateau_mem v).1 (plateau_mem v).2)⟩

/-- The faded map changes the first coordinate only, along a convex combination. -/
private lemma edgeShift_spec (g : ℝ → ℝ) (s : ℝ) (y : E) :
    (∀ j : Fin 3, j ≠ 0 → edgeShift g s y j = y j) ∧
    ∃ k ∈ Icc (0 : ℝ) 1, edgeShift g s y 0 = (1 - k) * y 0 + k * g (y 0) :=
  ⟨fun j hj => by simp [edgeShift, hj],
    smoothTransition s * (plateau (y 1) * plateau (y 2)), fade_mem s (y 1) (y 2),
    by simp [edgeShift]; ring⟩

/-- The faded map is smooth. -/
private lemma contDiff_edgeShift {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun p : ℝ × E => edgeShift g p.1 p.2 := by
  have hj : ∀ j, ContDiff ℝ ∞ fun p : ℝ × E => p.2 j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp contDiff_snd
  exact contDiff_snd.add ((((smoothTransition.contDiff.comp contDiff_fst).mul
    ((contDiff_plateau.comp (hj 1)).mul (contDiff_plateau.comp (hj 2)))).mul
      ((hg.comp (hj 0)).sub (hj 0))).smul contDiff_const)

/-- The faded map of an increasing map is injective with injective differentials. -/
private lemma edgeShift_injective {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgd : ∀ t, 0 < deriv g t)
    (s : ℝ) : Injective (edgeShift g s) ∧ ∀ y, Injective (fderiv ℝ (edgeShift g s) y) := by
  have hp : ∀ k ∈ Icc (0 : ℝ) 1, ∀ t, 0 < (1 - k) + k * deriv g t := fun k hk t => by
    rcases hk.1.eq_or_lt with e | e
    · simp [← e]
    · linarith [mul_pos e (hgd t), hk.2]
  refine ⟨fun y z h => ?_, fun y => (injective_iff_map_eq_zero _).2 fun u hu => ?_⟩
  · have h1 : y 1 = z 1 := by
      rw [← (edgeShift_spec g s y).1 1 (by decide), h, (edgeShift_spec g s z).1 1 (by decide)]
    have h2 : y 2 = z 2 := by
      rw [← (edgeShift_spec g s y).1 2 (by decide), h, (edgeShift_spec g s z).1 2 (by decide)]
    obtain ⟨k, hk, ek⟩ := (edgeShift_spec g s z).2
    set f : ℝ → ℝ := fun t => t + smoothTransition s * (plateau (z 1) * plateau (z 2)) * (g t - t)
    have hf : StrictMono f := strictMono_of_hasDerivAt_pos
      (f' := fun t => 1 + smoothTransition s * (plateau (z 1) * plateau (z 2)) * (deriv g t - 1))
      (fun t => (hasDerivAt_id' t).add (((hg.differentiable (by simp) t).hasDerivAt.sub
        (hasDerivAt_id' t)).const_mul _))
      fun t => (hp _ (fade_mem s (z 1) (z 2)) t).trans_eq (by ring)
    have h0 := congrArg (fun w : E => w 0) h
    simp [edgeShift, h1, h2] at h0
    ext i
    fin_cases i
    exacts [hf.injective h0, h1, h2]
  have hd : HasFDerivAt (edgeShift g s) (fderiv ℝ (edgeShift g s) y) y :=
    (((contDiff_edgeShift hg).comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) y).hasFDerivAt
  have hc : ∀ j : Fin 3, j ≠ 0 → u j = 0 := fun j hj => by
    have h2 : HasFDerivAt (fun w : E => edgeShift g s w j) (EuclideanSpace.proj (𝕜 := ℝ) j) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.congr_of_eventuallyEq
        (.of_forall fun w => (edgeShift_spec g s w).1 j hj)
    have := DFunLike.congr_fun
      (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp y hd).unique h2) u
    simpa [hu] using this.symm
  have hu0 : u = u 0 • EuclideanSpace.single 0 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [hc 1 (by decide), hc 2 (by decide)]
  have hl : HasDerivAt (fun t : ℝ => y + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add y
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp))
  set k := smoothTransition s * (plateau (y 1) * plateau (y 2)) with hkdef
  have ht : HasDerivAt (fun t : ℝ => y 0 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
  have h2 := ht.fun_add (((((hg.differentiable (by simp) (y 0)).hasDerivAt).comp_of_eq (0 : ℝ) ht
    (by simp)).sub ht).const_mul k)
  have he := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun t => by
    simp [edgeShift, k]))
  have hk := hp k (fade_mem s (y 1) (y 2)) (y 0)
  have h00 := congrArg (fun w : E => w 0) hu
  rw [hu0, map_smul] at h00
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h00
  change (fderiv ℝ (edgeShift g s) y (EuclideanSpace.single 0 1)) 0 = _ at he
  rw [he, mul_eq_zero] at h00
  rcases h00 with h | h
  · rw [hu0, h, zero_smul]
  · linarith

/-- **Pushing a column along its chart.** An increasing map of the first coordinate that moves
only points of a compact subinterval of `(0, 1)` acts on the column through an isotopy of the slab
that fixes what is off the column. -/
theorem exists_edgePush (hψ : IsPositiveHalfPlaneChart (surface false).puncturedOrientation ψ)
    (hr : 0 < r) {g : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hg : ContDiff ℝ ∞ g) (hgd : ∀ t, 0 < deriv g t) (hgid : ∀ t, t ∉ Ioo a b → g t = t) :
    ∃ φ G, IsSlabChart φ ∧ IsSupportedDiffeotopic G ∧
      (∀ x : E × E, x.1 ∉ edgeSlab ψ c r '' halfBox →
        pushFramedPoint (extendById φ G) x = x) ∧
      ∀ q : E, 0 ≤ q 0 → |q 1| ≤ 3 / 4 → |q 2| ≤ 3 / 4 →
        pushFramedPoint (extendById φ G) (edgeSlab ψ c r q, columnField r) =
          (edgeSlab ψ c r (q + (g (q 0) - q 0) • EuclideanSpace.single 0 (1 : ℝ)),
            columnField r) := by
  set lo : Fin 3 → ℝ := ![a / 2, -1, -1] with hlo
  set hi : Fin 3 → ℝ := ![(1 + b) / 2, 1, 1] with hhi
  have hlh : ∀ i, lo i < hi i := fun i => by fin_cases i <;> simp [hlo, hhi] <;> linarith
  set R := boxPoint lo hi
  set R' := boxInv lo hi
  set D := openCuboid lo hi
  have hφ : IsSlabChart (edgeSlab ψ c r ∘ R) :=
    isSlabChart_boxPoint hψ hr hlh (by simp [hlo]; linarith)
  have hRR' : ∀ y ∈ D, R (R' y) = y := fun y hy => by
    ext i; exact squeezeLine_stretchLine (hy i)
  have hgm : StrictMono g := strictMono_of_deriv_pos hgd
  have hgI : ∀ t ∈ Ioo (lo 0) (hi 0), g t ∈ Ioo (lo 0) (hi 0) := fun t ht =>
    ⟨(hgid _ (by simp [hlo]; intro h; linarith)).symm.trans_lt (hgm ht.1),
      (hgm ht.2).trans_eq (hgid _ (by simp [hhi]; intro h; linarith))⟩
  have hΓD : ∀ s, ∀ y ∈ D, edgeShift g s y ∈ D := fun s y hy i => by
    obtain ⟨hj, k, ⟨k0, k1⟩, e⟩ := edgeShift_spec g s y
    by_cases hi' : i = 0
    · subst hi'
      rw [e]
      exact (convex_Ioo (lo 0) (hi 0)) (hy 0) (hgI _ (hy 0)) (by linarith) k0 (by ring)
    · rw [hj i hi']; exact hy i
  set K : Set E := {y | y 0 ∈ Icc a b ∧ |y 1| ≤ 7 / 8 ∧ |y 2| ≤ 7 / 8} with hK
  have hKD : K ⊆ D := fun y hy i => by
    obtain ⟨h0, h1, h2⟩ := hy
    rw [abs_le] at h1 h2
    fin_cases i <;> constructor <;> simp [hlo, hhi] <;> linarith [h0.1, h0.2]
  have hKc : IsCompact K := by
    have e : K = (fun z : ℝ × ℝ × ℝ => (!₂[z.1, z.2.1, z.2.2] : E)) ''
        (Icc a b ×ˢ Icc (-(7 / 8) : ℝ) (7 / 8) ×ˢ Icc (-(7 / 8) : ℝ) (7 / 8)) := by
      ext y
      constructor
      · rintro ⟨h0, h1, h2⟩
        exact ⟨(y 0, y 1, y 2), ⟨h0, abs_le.1 h1, abs_le.1 h2⟩, by ext i; fin_cases i <;> simp⟩
      · rintro ⟨z, ⟨h0, h1, h2⟩, rfl⟩
        exact ⟨by simpa using h0, abs_le.2 (by simpa using h1), abs_le.2 (by simpa using h2)⟩
    rw [e]
    exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> fun_prop))
  have hΓK : ∀ s y, y ∉ K → edgeShift g s y = y := fun s y hy => by
    simp only [hK, mem_ofPred_eq, not_and_or, not_le] at hy
    rcases hy with h | h | h
    · simp [edgeShift, hgid _ fun h' => h (Ioo_subset_Icc_self h')]
    all_goals simp [edgeShift, plateau_eq_zero h.le]
  have hG : IsSupportedDiffeotopic fun x => R' (edgeShift g 1 (R x)) :=
    isSupportedDiffeotopic_conj (contDiff_boxPoint lo hi) (contDiffOn_boxInv lo hi)
      (boxPoint_mem hlh) (boxInv_boxPoint hlh) hRR'
      (fun x => (injective_iff_map_eq_zero _).2 fun u hu => by
        obtain ⟨d, hd0, hd⟩ := exists_fderiv_boxPoint hlh x
        ext i
        have := hd u i
        rw [hu] at this
        simpa [(hd0 i).ne'] using this.symm)
      hKc hKD (contDiff_edgeShift hg) (fun y => by simp [edgeShift, smoothTransition.zero]) hΓD hΓK
      (fun s => (edgeShift_injective hg hgd s).1) fun s => (edgeShift_injective hg hgd s).2
  obtain ⟨g', C, hC, hg', hgC, -, he, -, -⟩ := id hG
  set Ψ := extendById (edgeSlab ψ c r ∘ R) fun x => R' (edgeShift g 1 (R x))
  have hΨd : Differentiable ℝ Ψ := by
    have h := (hφ.contDiff_extendById hg' hC hgC).comp (contDiff_const.prodMk contDiff_id)
      (f := fun x : E => ((1 : ℝ), x))
    simp only [Ψ, ← he]
    exact h.differentiable (by simp)
  have hfix : ∀ x, x ∉ edgeSlab ψ c r '' K → Ψ =ᶠ[𝓝 x] id := fun x hx => by
    have hcl := ((hKc.image_of_continuousOn
      ((contDiffOn_edgeSlab (c := c) (r := r) hψ).continuousOn.mono
      fun y hy => show (0 : ℝ) ≤ y 0 from ha.le.trans hy.1.1)).isClosed (X := E))
    filter_upwards [hcl.isOpen_compl.mem_nhds hx] with z hz
    by_cases hzr : z ∈ range (edgeSlab ψ c r ∘ R)
    · obtain ⟨w, rfl⟩ := hzr
      show extendById _ _ _ = _
      rw [extendById_apply hφ.isOpenEmbedding.injective, hΓK 1 _ fun h => hz ⟨_, h, rfl⟩,
        show R' (R w) = w from boxInv_boxPoint hlh w]
      rfl
    · exact extend_apply' _ _ _ hzr
  have hact : ∀ y : E, 0 ≤ y 0 →
      Ψ (edgeSlab ψ c r y) = edgeSlab ψ c r (edgeShift g 1 y) := fun y hy => by
    by_cases hyK : y ∈ K
    · have e : Ψ ((edgeSlab ψ c r ∘ R) (R' y)) =
          (edgeSlab ψ c r ∘ R) (R' (edgeShift g 1 (R (R' y)))) :=
        extendById_apply hφ.isOpenEmbedding.injective _ _
      simp only [comp_apply, hRR' y (hKD hyK), hRR' _ (hΓD 1 y (hKD hyK))] at e
      exact e
    · rw [hΓK 1 y hyK]
      refine (hfix _ ?_).self_of_nhds
      rintro ⟨z, hz, he⟩
      exact hyK (injOn_edgeSlab hψ hr.ne' (ha.le.trans hz.1.1) hy he ▸ hz)
  refine ⟨_, _, hφ, hG, fun x hx => pushFramedPoint_eq_self (hfix _ fun ⟨z, hz, he⟩ =>
    hx ⟨z, ⟨ha.le.trans hz.1.1, fun i => ?_⟩, he⟩), fun q hq h1 h2 => ?_⟩
  · obtain ⟨h0, h1, h2⟩ := hz
    fin_cases i
    · show |z 0| < 1
      rw [abs_of_pos (ha.trans_le h0.1)]; linarith [h0.2]
    · show |z 1| < 1
      linarith
    · show |z 2| < 1
      linarith
  set q' := q + (g (q 0) - q 0) • EuclideanSpace.single 0 (1 : ℝ)
  have hone : ∀ᶠ s : ℝ in 𝓝 0,
      edgeShift g 1 (q + s • Skein.vertical) = q' + s • Skein.vertical := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 40)] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    have p1 : plateau (q 1) = 1 := plateau_eq_one (by linarith)
    have p2 : plateau (q 2 + s) = 1 := plateau_eq_one ((abs_add_le _ _).trans (by linarith))
    simp [q', edgeShift, Skein.vertical, p1, p2, smoothTransition.one]
    abel
  have hline : ∀ᶠ s in 𝓝 (0 : ℝ),
      Ψ (edgeSlab ψ c r q + s • columnField r) = edgeSlab ψ c r q' + s • columnField r := by
    filter_upwards [hone] with s hs
    rw [← edgeSlab_add_vertical, hact _ (by simpa [Skein.vertical] using hq), hs,
      edgeSlab_add_vertical]
  refine Prod.ext (show Ψ (edgeSlab ψ c r q) = edgeSlab ψ c r q' by
    simpa using hline.self_of_nhds) ?_
  have hl : ∀ x : E, HasDerivAt (fun s : ℝ => x + s • columnField r) (columnField r) 0 :=
    fun x => by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (columnField r)).const_add x
  exact ((hΨd _).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hl _) (by simp)).unique
    ((hl _).congr_of_eventuallyEq hline)

end Canon.QuantumTrace

end
