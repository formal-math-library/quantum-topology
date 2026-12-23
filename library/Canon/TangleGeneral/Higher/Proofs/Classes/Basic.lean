import Canon.CobordismGeneral.Generation.Proofs.Classes.Basic
import Canon.TangleGeneral.Continuous.Proofs.Marked.Member
import Canon.TangleGeneral.FramedFunctions.Proofs.Reading
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

/-!
# Marks of framed functions on tangles of every dimension

A mark at a point of a tangle of dimension `n + 1` in `k + (n + 1)` coordinates is a list of
`n + 1` covectors of the coordinates together with an inner product of the coordinates, given by a
positive definite matrix, and a weight of every coordinate, by which coordinates are normalised
(the exponential of the weight is the factor of the square).  In the frames of a tangent space
which are orthonormal for this product the covectors are labels, and the classes of critical data
are read in all these frames.
Increasing affine changes of the coordinates keep the product and the values, when the covectors
and both sides of the matrix are divided by the scales and the weights are lowered by twice their
logarithms.

## Main definitions

* `TangleGeneral.Higher.Mark k n`, `Mark.scale`: covectors with inner products, and changes of
  scales.
* `TangleGeneral.Higher.IsOrthoFrame g f`: the frames orthonormal for an inner product.
* `TangleGeneral.Higher.HasFrameData Q U e w`: allowed data in all these frames.
* `TangleGeneral.Higher.classCondition Q hQ`: this as a condition on marked points.
* `TangleGeneral.Higher.filtrationCondition k n i`: the steps of the filtration by the index.
-/

open Set Filter Canon.Bordism CobordismGeneral HigherBord
open TangleGeneral.FramedFunctions (HasDataAt)
open scoped ContDiff Topology Matrix
open Matrix (diagonal mulVec mulVec_diagonal diagonal_mul mul_diagonal
  conjTranspose_eq_transpose_of_trivial)

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- The inner products of `m` coordinates, as positive definite matrices. -/
abbrev InnerProduct (m : ℕ) : Type :=
  {G : Matrix (Fin m) (Fin m) ℝ // G.PosDef}

/-- Covectors, and an inner product and weights of the coordinates. -/
abbrev Mark (k n : ℕ) : Type :=
  (Fin (n + 1) → Fin (k + (n + 1)) → ℝ) ×
    (InnerProduct (k + (n + 1)) × (Fin (k + (n + 1)) → ℝ))

/-- An inner product with both arguments divided by positive scales; a scale counts by its
absolute value and zero as one, so that the result is always an inner product. -/
def InnerProduct.scale {m : ℕ} (a : Fin m → ℝ) (G : InnerProduct m) : InnerProduct m :=
  ⟨(diagonal fun i ↦ Real.exp (-Real.log (a i))) * G.1 *
      diagonal fun i ↦ Real.exp (-Real.log (a i)), by
    have h := G.2.conjTranspose_mul_mul_same
      (B := diagonal fun i ↦ Real.exp (-Real.log (a i))) fun x y hxy ↦ funext fun i ↦ by
        simpa [mulVec_diagonal, (Real.exp_pos _).ne'] using congrFun hxy i
    simpa [conjTranspose_eq_transpose_of_trivial] using h⟩

/-- A change of scales divides covectors and both sides of the inner product and lowers weights
by twice the logarithms. -/
def Mark.scale (a : Fin (k + (n + 1)) → ℝ) (w : Mark k n) : Mark k n :=
  (fun i ↦ w.1 i / a, w.2.1.scale a, fun j ↦ w.2.2 j - 2 * Real.log (a j))

/-- The coordinates of a vector read with `k` coordinates of space. -/
def coordVector (v : Canon.Bordism.Ambient (n + 1)) : Fin (k + (n + 1)) → ℝ :=
  ((prependTimesEquiv k (n + 1)).symm v).2

/-- The value of an inner product. -/
def weightedDot {m : ℕ} (g : InnerProduct m) (u v : Fin m → ℝ) : ℝ :=
  u ⬝ᵥ g.1 *ᵥ v

/-- A scaled inner product on scaled vectors is the inner product. -/
theorem weightedDot_scale {m : ℕ} {a : Fin m → ℝ} (ha : ∀ i, 0 < a i) (g : InnerProduct m)
    (u v : Fin m → ℝ) : weightedDot (g.scale a) u v = weightedDot g (u / a) (v / a) := by
  simp only [weightedDot, InnerProduct.scale, dotProduct, mulVec, diagonal_mul, mul_diagonal,
    Real.exp_neg, Real.exp_log (ha _), Pi.div_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The values of the covectors on the vectors of a frame. -/
def readLabels (w : Mark k n) (f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) :
    Fin (n + 1) → Fin (n + 1) → ℝ :=
  fun a i ↦ w.1 a ⬝ᵥ coordVector (f i)

/-- A frame with `k` coordinates of space which is orthonormal for the inner product. -/
structure IsOrthoFrame (g : InnerProduct (k + (n + 1)))
    (f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) : Prop where
  /-- The vectors have `k` coordinates of space. -/
  eq_zero : ∀ i j, k ≤ j → (f i).1 j = 0
  /-- They are orthonormal. -/
  weightedDot_eq : ∀ i j, weightedDot g (coordVector (f i)) (coordVector (f j)) =
    if i = j then 1 else 0

/-- The data are allowed in every orthonormal frame at the point. -/
def HasFrameData (Q : CriticalData (n + 1) → Prop)
    (U : Set (Canon.Bordism.Ambient (k + (n + 1)))) (e : Canon.Bordism.Ambient (k + (n + 1)))
    (w : Mark k n) : Prop :=
  ∀ f, IsOrthoFrame w.2.1 f →
    HasDataAt Q (prependTimesEquiv k (n + 1) '' U) (prependTimesEquiv k (n + 1) e)
      (f, readLabels w f)

/-- The allowed data do not see a positive factor of the height or the slopes. -/
def IsScaleInvariant (Q : CriticalData (n + 1) → Prop) : Prop :=
  ∀ (J J' : CriticalData (n + 1)) (c : ℝ), 0 < c → (∀ u v, J'.hessian u v = c * J.hessian u v) →
    (∀ u, J'.cubic u = c * J.cubic u) → J'.label = J.label → Q J → Q J'

/-- More allowed data give more marked points. -/
theorem HasFrameData.mono {Q Q' : CriticalData (n + 1) → Prop} (h : ∀ J, Q J → Q' J)
    {U : Set (Canon.Bordism.Ambient (k + (n + 1)))} {e : Canon.Bordism.Ambient (k + (n + 1))}
    {w : Mark k n} (hd : HasFrameData Q U e w) : HasFrameData Q' U e w :=
  fun f hf c hc hcrit ↦ h _ (hd f hf c hc hcrit)

/-- A frame chart is continuous at its centre. -/
theorem eventually_chart {S : Set (Canon.Bordism.Ambient (n + 1))}
    {x : Canon.Bordism.Ambient (n + 1)} {v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)} (hc : IsFrameChart S x v c)
    {p : Canon.Bordism.Ambient (n + 1) → Prop} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∀ᶠ ξ in 𝓝 0, p (c ξ) :=
  (hc.continuousAt.tendsto.eventually (hc.apply_zero.symm ▸ hp))

/-- Allowed data read with `k` coordinates of space only depend on the set near the point. -/
theorem hasDataAt_congr_nhds {L : Type} {Q : CriticalData (n + 1) L → Prop}
    {U U' : Set (Canon.Bordism.Ambient (k + (n + 1)))} {e : Canon.Bordism.Ambient (k + (n + 1))}
    {v : (Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) × L} (h : ∀ᶠ y in 𝓝 e, y ∈ U ↔ y ∈ U')
    (hd : HasDataAt Q (prependTimesEquiv k (n + 1) '' U) (prependTimesEquiv k (n + 1) e) v) :
    HasDataAt Q (prependTimesEquiv k (n + 1) '' U') (prependTimesEquiv k (n + 1) e) v :=
  fun c hc hcrit ↦ by
  let P := prependTimesEquiv k (n + 1)
  have hP : ∀ᶠ y in 𝓝 (P e), y ∈ P '' U' → y ∈ P '' U := by
    filter_upwards [(P.symm.continuous.tendsto' (P e) e (P.symm_apply_apply e)).eventually h]
      with y hy ⟨z, hz, hzy⟩
    refine ⟨z, ?_, hzy⟩
    have : P.symm y = z := hzy ▸ P.symm_apply_apply z
    exact this ▸ hy.2 (this.symm ▸ hz)
  exact hd c { hc with
    eventually_mem := by
      filter_upwards [eventually_chart hc hP, hc.eventually_mem] with ξ hξ hξ'
      exact hξ hξ' } hcrit

/-- The condition only depends on the set near the point. -/
theorem HasFrameData.congr_nhds {Q : CriticalData (n + 1) → Prop}
    {U U' : Set (Canon.Bordism.Ambient (k + (n + 1)))} {e : Canon.Bordism.Ambient (k + (n + 1))}
    {w : Mark k n} (h : ∀ᶠ y in 𝓝 e, y ∈ U ↔ y ∈ U') (hd : HasFrameData Q U e w) :
    HasFrameData Q U' e w := fun f hf ↦ hasDataAt_congr_nhds h (hd f hf)

/-- An affine change of the coordinates on points with `k` coordinates of space read there. -/
def changePoint (a b : Fin (k + (n + 1)) → ℝ) (q : Canon.Bordism.Ambient (n + 1)) :
    Canon.Bordism.Ambient (n + 1) :=
  (fun j ↦ if h : j < k then a (Fin.castAdd (n + 1) ⟨j, h⟩) * q.1 j + b (Fin.castAdd (n + 1) ⟨j, h⟩)
    else q.1 j, fun i ↦ a (Fin.natAdd k i) * q.2 i + b (Fin.natAdd k i))

/-- It is the affine change of times. -/
theorem changePoint_prependTimesEquiv (a b : Fin (k + (n + 1)) → ℝ)
    (p : Canon.Bordism.Ambient (k + (n + 1))) :
    changePoint a b (prependTimesEquiv k (n + 1) p) =
      prependTimesEquiv k (n + 1) (affinePointTime a b p) := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  by_cases h : j < k <;> simp [changePoint, prependTimesEquiv_fst, affinePointTime, h]

/-- The coordinates of a changed vector are the scaled ones. -/
theorem coordVector_changePoint (a : Fin (k + (n + 1)) → ℝ) (v : Canon.Bordism.Ambient (n + 1)) :
    coordVector (changePoint a 0 v) = fun j ↦ a j * coordVector (k := k) v j := by
  obtain ⟨p, rfl⟩ := (prependTimesEquiv k (n + 1)).surjective v
  rw [changePoint_prependTimesEquiv, coordVector, coordVector,
    ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  simp [affinePointTime]

variable {a b : Fin (k + (n + 1)) → ℝ} {S : Set (Canon.Bordism.Ambient (n + 1))}
  {x : Canon.Bordism.Ambient (n + 1)} {v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
  {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)}

/-- A chart moves with the coordinates and its frame with the scales. -/
theorem isFrameChart_changePoint (hc : IsFrameChart S x v c) :
    IsFrameChart (changePoint a b '' S) (changePoint a b x) (fun i ↦ changePoint a 0 (v i))
      (fun ξ ↦ changePoint a b (c ξ)) where
  apply_zero := by rw [hc.apply_zero]
  eventually_mem := hc.eventually_mem.mono fun _ h ↦ mem_image_of_mem _ h
  contDiffAt_fst j := by
    by_cases h : j < k
    · simp only [changePoint, dif_pos h]
      exact (contDiffAt_const.mul (hc.contDiffAt_fst j)).add contDiffAt_const
    · simp only [changePoint, dif_neg h]
      exact hc.contDiffAt_fst j
  contDiffAt_snd := contDiffAt_pi.2 fun i ↦
    (contDiffAt_const.mul (contDiffAt_pi.1 hc.contDiffAt_snd i)).add contDiffAt_const
  fderiv_fst j u := by
    have hd := (hc.contDiffAt_fst j).differentiableAt (by simp)
    by_cases h : j < k
    · simp only [changePoint, dif_pos h, Pi.zero_apply, add_zero]
      rw [fderiv_add_const, fderiv_const_mul hd, smul_apply, hc.fderiv_fst, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
    · simp only [changePoint, dif_neg h]
      exact hc.fderiv_fst j u
  fderiv_snd u := funext fun i ↦ by
    have hcd := hc.contDiffAt_snd.differentiableAt (by simp)
    have hi : ∀ i, DifferentiableAt ℝ (fun ξ ↦ (c ξ).2 i) 0 := differentiableAt_pi.1 hcd
    simp only [changePoint, Pi.zero_apply, add_zero]
    rw [fderiv_pi fun j ↦ show DifferentiableAt ℝ
      (fun ξ ↦ a (Fin.natAdd k j) * (c ξ).2 j + b (Fin.natAdd k j)) 0 from
        ((differentiableAt_const _).mul (hi j)).add_const _]
    simp only [ContinuousLinearMap.coe_pi']
    rw [fderiv_add_const, fderiv_const_mul (hi i), smul_apply]
    have h := congrFun (hc.fderiv_snd u) i
    rw [fderiv_pi hi, ContinuousLinearMap.coe_pi'] at h
    simp only [h, smul_eq_mul, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- Undoing a change of coordinates. -/
theorem changePoint_inv (ha : ∀ i, a i ≠ 0) (b : Fin (k + (n + 1)) → ℝ)
    (q : Canon.Bordism.Ambient (n + 1)) :
    changePoint a⁻¹ (-(b / a)) (changePoint a b q) = q := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)
  · by_cases h : j < k
    · simp only [changePoint, dif_pos h, Pi.inv_apply, Pi.neg_apply, Pi.div_apply]
      field_simp [ha _]
      ring
    · simp only [changePoint, dif_neg h]
  · simp only [changePoint, Pi.inv_apply, Pi.neg_apply, Pi.div_apply]
    field_simp [ha _]
    ring

/-- A frame orthonormal for a scaled inner product, with the scales undone. -/
theorem IsOrthoFrame.changePoint {G : InnerProduct (k + (n + 1))}
    {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)} (ha : ∀ i, 0 < a i)
    (hf : IsOrthoFrame (G.scale a) f) : IsOrthoFrame G fun i ↦ Higher.changePoint a⁻¹ 0 (f i) := by
  refine ⟨fun i j hj ↦ by simp [Higher.changePoint, not_lt.2 hj, hf.eq_zero i j hj], fun i j ↦ ?_⟩
  rw [← hf.weightedDot_eq i j]
  simp only [coordVector_changePoint, weightedDot_scale ha]
  congr 1 <;> exact funext fun p ↦ inv_mul_eq_div _ _

/-- The labels read after the scales are those read before in the frame with the scales undone. -/
theorem readLabels_changePoint (w : Mark k n) (f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) :
    readLabels w (fun i ↦ changePoint a⁻¹ 0 (f i)) = readLabels (w.scale a) f :=
  funext fun r ↦ funext fun i ↦ by
    simp only [readLabels, coordVector_changePoint, dotProduct, Mark.scale, Pi.inv_apply,
      Pi.div_apply]
    exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- Data allowed before an increasing affine change of the coordinates are allowed after it, for
conditions which do not see positive factors of the height. -/
theorem hasDataAt_changePoint {L : Type} {Q : CriticalData (n + 1) L → Prop}
    (hQ : ∀ (J J' : CriticalData (n + 1) L) (c : ℝ), 0 < c →
      (∀ u v, J'.hessian u v = c * J.hessian u v) → (∀ u, J'.cubic u = c * J.cubic u) →
        J'.label = J.label → Q J → Q J')
    {U : Set (Canon.Bordism.Ambient (k + (n + 1)))} {e : Canon.Bordism.Ambient (k + (n + 1))}
    {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)} {l : L} (ha : ∀ i, 0 < a i)
    (h : HasDataAt Q (prependTimesEquiv k (n + 1) '' U) (prependTimesEquiv k (n + 1) e)
      (fun i ↦ changePoint a⁻¹ 0 (f i), l)) :
    HasDataAt Q (prependTimesEquiv k (n + 1) '' (affinePointTime a b '' U))
      (prependTimesEquiv k (n + 1) (affinePointTime a b e)) (f, l) := by
  intro c hc hcrit
  have ha' : ∀ i, a i ≠ 0 := fun i ↦ (ha i).ne'
  have himg :
      changePoint a⁻¹ (-(b / a)) '' (prependTimesEquiv k (n + 1) '' (affinePointTime a b '' U))
      = prependTimesEquiv k (n + 1) '' U := by
    simp only [image_image, ← changePoint_prependTimesEquiv, changePoint_inv ha']
  have hc' := isFrameChart_changePoint (a := a⁻¹) (b := -(b / a)) hc
  rw [himg, ← changePoint_prependTimesEquiv, changePoint_inv ha'] at hc'
  let la : ℝ := a (Fin.natAdd k (Fin.last n))
  have hla : 0 < la := ha _
  have hlast : (fun ξ ↦ (changePoint a⁻¹ (-(b / a)) (c ξ)).2 (Fin.last n)) =
      fun ξ ↦ la⁻¹ * (c ξ).2 (Fin.last n) + -(b (Fin.natAdd k (Fin.last n)) / la) := rfl
  have hfd : ∀ ξ, fderiv ℝ (fun η ↦ (changePoint a⁻¹ (-(b / a)) (c η)).2 (Fin.last n)) ξ =
      la⁻¹ • fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) ξ := fun ξ ↦ by
    rw [hlast, fderiv_add_const]
    exact congrFun (fderiv_const_smul_field la⁻¹ (f := fun η ↦ (c η).2 (Fin.last n))) ξ
  have h := h _ hc' (by rw [hfd, hcrit, smul_zero])
  refine hQ (criticalData (fun ξ ↦ changePoint a⁻¹ (-(b / a)) (c ξ)) l) _ la hla (fun u v ↦ ?_)
    (fun u ↦ ?_) rfl h
  · show fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) ξ v) 0 u = la *
      fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ (changePoint a⁻¹ (-(b / a)) (c η)).2 (Fin.last n)) ξ v)
        0 u
    simp only [hfd, smul_apply]
    rw [show fderiv ℝ (fun ξ ↦ la⁻¹ • fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) ξ v) 0 =
        la⁻¹ • fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) ξ v) 0 from
        congrFun (fderiv_const_smul_field la⁻¹) 0, smul_apply, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hla.ne', one_mul]
  · show iteratedDeriv 3 (fun r : ℝ ↦ (c (r • u)).2 (Fin.last n)) 0 = la *
      iteratedDeriv 3 (fun r : ℝ ↦ (changePoint a⁻¹ (-(b / a)) (c (r • u))).2 (Fin.last n)) 0
    rw [show (fun r : ℝ ↦ (changePoint a⁻¹ (-(b / a)) (c (r • u))).2 (Fin.last n)) =
        fun r ↦ -(b (Fin.natAdd k (Fin.last n)) / la) + la⁻¹ * (c (r • u)).2 (Fin.last n) from
        funext fun r ↦ add_comm _ _, iteratedDeriv_const_add three_pos,
      iteratedDeriv_const_mul_field, ← mul_assoc, mul_inv_cancel₀ hla.ne', one_mul]

/-- Increasing affine changes keep the condition for scale invariant data. -/
theorem HasFrameData.affine {Q : CriticalData (n + 1) → Prop} (hQ : IsScaleInvariant Q)
    {U : Set (Canon.Bordism.Ambient (k + (n + 1)))} {e : Canon.Bordism.Ambient (k + (n + 1))}
    {w : Mark k n} (ha : ∀ i, 0 < a i) (hd : HasFrameData Q U e w) :
    HasFrameData Q (affinePointTime a b '' U) (affinePointTime a b e) (w.scale a) := fun f hf ↦
  readLabels_changePoint (a := a) w f ▸ hasDataAt_changePoint hQ ha (hd _ (hf.changePoint ha))

/-- A class of scale invariant data as a condition on marked points. -/
def classCondition (k : ℕ) (Q : CriticalData (n + 1) → Prop) (hQ : IsScaleInvariant Q) :
    Continuous.MarkCondition k (n + 1) (Mark k n) where
  Good := HasFrameData Q
  scale := Mark.scale
  good_congr h hd := hd.congr_nhds h
  scale_one w := Prod.ext (funext fun i ↦ div_one _)
    (Prod.ext (Subtype.ext (by simp [Mark.scale, InnerProduct.scale]))
      (funext fun j ↦ by simp [Mark.scale]))
  continuous_scale {_ _ a v} ha ha' hv := by
    have hd : Continuous fun q ↦ diagonal fun j ↦ Real.exp (-Real.log (a q j)) :=
      (continuous_pi fun j ↦ Real.continuous_exp.comp
        (((continuous_apply j).comp ha).log fun q ↦ ha' q j).neg).matrix_diagonal
    exact (continuous_pi fun i ↦ continuous_pi fun j ↦
      (((continuous_apply j).comp ((continuous_apply i).comp (continuous_fst.comp hv))).div
        ((continuous_apply j).comp ha) fun q ↦ ha' q j)).prodMk
      ((((hd.matrix_mul (continuous_subtype_val.comp hv.snd.fst)).matrix_mul hd).subtype_mk
        _).prodMk (continuous_pi fun j ↦ ((continuous_apply j).comp hv.snd.snd).sub
          (continuous_const.mul (((continuous_apply j).comp ha).log fun q ↦ ha' q j))))
  good_affine _ _ ha hd := hd.affine hQ ha

/-- A positive factor of the height keeps the steps of the filtration by the index. -/
theorem isScaleInvariant_isInFiltration (i : ℕ) :
    IsScaleInvariant (CriticalData.IsInFiltration (n := n + 1) i) := by
  rintro J J' c hc hH hC hL ⟨j, hj, hJ⟩
  have hS : ∀ {m P}, J.IsSplitting m P → J'.IsSplitting m P := fun {m P} h ↦
    ⟨h.idempotent, h.symm, h.finrank_range, fun u w ↦ by simp [hH, h.orth u w],
      fun u hu ↦ by rw [hH]; exact mul_neg_of_pos_of_neg hc (h.neg u hu)⟩
  refine ⟨j, hj, hJ.imp (fun ⟨m, hm, h, P, hP, hpos, hind⟩ ↦
    ⟨m, hm, h, P, hS hP, fun u h1 h2 ↦ by rw [hH]; exact mul_pos hc (hpos u h1 h2),
      by rw [hL]; exact hind⟩) ?_⟩
  rintro ⟨m, hm, h, P, v, z, hP, hPv, hv, hker, hpos, hind, hz, hzl, hz1, hsign⟩
  refine ⟨m, hm, h, P, v, z, hS hP, hPv, hv, fun w ↦ by simp [hH, hker w],
    fun u h1 h2 h3 ↦ by rw [hH]; exact mul_pos hc (hpos u h1 h2 h3), by rw [hL]; exact hind, hz,
    fun i ↦ by rw [hL]; exact hzl i, by rw [hL]; exact hz1, ?_⟩
  rw [hC, mul_left_comm]
  exact mul_pos hc hsign

/-- **The filtration by the index:** step `0` allows no critical point of the height, step `i + 1`
those of index at most `i` framed by the covectors; step `n + 2` is that of framed functions. -/
def filtrationCondition (k n i : ℕ) : Continuous.MarkCondition k (n + 1) (Mark k n) :=
  classCondition k (CriticalData.IsInFiltration i) (isScaleInvariant_isInFiltration i)

/-- The steps increase. -/
theorem filtrationCondition_mono {i : ℕ} {U : Set (Canon.Bordism.Ambient (k + (n + 1)))}
    {e : Canon.Bordism.Ambient (k + (n + 1))} {w : Mark k n}
    (h : (filtrationCondition k n i).Good U e w) : (filtrationCondition k n (i + 1)).Good U e w :=
  HasFrameData.mono (fun J hJ ↦ hJ.succ J) h

end TangleGeneral.Higher
