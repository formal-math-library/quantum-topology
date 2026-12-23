import Canon.TangleGeneral.Higher.Proofs.Charts.Marked
import Canon.TangleGeneral.Higher.Proofs.Cover.Twist.Point

/-!
# Marks under linear changes of coordinates

An invertible matrix of the coordinates carries the covectors of a mark to those composed with its
inverse and the inner product to the congruent one.  When it keeps the last time, the data of
critical points of the last time are carried with the points: the Hessian and the cubic term stay,
and so do the labels read in the image of an orthonormal frame.

## Main definitions

* `TangleGeneral.Higher.Mark.pushMatrix M w`: the carried mark.
* `TangleGeneral.Higher.markTwistAction`: marks as values which maps of the times carry.
* `TangleGeneral.Higher.linearPointTime M b`: points with times changed.

## Main results

* `TangleGeneral.Higher.HasFrameData.linear`: the data are carried.
-/

open Set Filter Canon.Bordism CobordismGeneral HigherBord
open TangleGeneral.FramedFunctions (HasDataAt)
open scoped ContDiff Topology Matrix

noncomputable section

namespace TangleGeneral.Higher

variable {k n m : ℕ}

/-- The matrix of a map of the vectors of times. -/
def timesMatrix
    (A : EuclideanSpace ℝ (Fin 0 ⊕ Fin m) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin m)) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ A (EuclideanSpace.single (Sum.inr j) 1) (Sum.inr i)

/-- The matrix gives the times of the images. -/
theorem apply_eq_timesMatrix_mulVec
    (A : EuclideanSpace ℝ (Fin 0 ⊕ Fin m) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin m))
    (y : EuclideanSpace ℝ (Fin 0 ⊕ Fin m)) (i : Fin m) :
    A y (Sum.inr i) = (timesMatrix A *ᵥ fun j ↦ y (Sum.inr j)) i := by
  have hy : y = ∑ j : Fin m, y (Sum.inr j) • EuclideanSpace.single (Sum.inr j) (1 : ℝ) := by
    ext (a | a)
    · exact a.elim0
    · simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy]
  simp [map_sum, map_smul, timesMatrix, Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply]

/-- The matrix of a composite. -/
theorem timesMatrix_mul
    (A B : EuclideanSpace ℝ (Fin 0 ⊕ Fin m) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin m)) :
    timesMatrix (A * B) = timesMatrix A * timesMatrix B :=
  Matrix.ext fun i _ ↦ apply_eq_timesMatrix_mulVec A _ i

/-- The matrix of the identity. -/
theorem timesMatrix_one :
    timesMatrix (1 : EuclideanSpace ℝ (Fin 0 ⊕ Fin m) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin m)) =
      1 :=
  Matrix.ext fun i j ↦ by simp [timesMatrix, Matrix.one_apply]

/-- The matrix of an invertible map is invertible. -/
theorem isUnit_timesMatrix
    {A : EuclideanSpace ℝ (Fin 0 ⊕ Fin m) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin m)}
    (hA : IsUnit A) : IsUnit (timesMatrix A) := by
  obtain ⟨u, rfl⟩ := hA
  exact ⟨⟨timesMatrix u.1, timesMatrix u.inv, by rw [← timesMatrix_mul, u.val_inv, timesMatrix_one],
    by rw [← timesMatrix_mul, u.inv_val, timesMatrix_one]⟩, rfl⟩

/-- The matrices depend continuously on the maps. -/
theorem continuous_timesMatrix :
    Continuous (timesMatrix (m := m)) :=
  continuous_pi fun i ↦ continuous_pi fun _ ↦
    (EuclideanSpace.proj (Sum.inr i) : EuclideanSpace ℝ (Fin 0 ⊕ Fin m) →L[ℝ] ℝ).continuous.comp
      (continuous_id.clm_apply continuous_const)

open scoped Classical in
/-- The congruent inner product by the inverse of a matrix; a matrix without inverse keeps it. -/
def InnerProduct.pushMatrix (M : Matrix (Fin m) (Fin m) ℝ) (G : InnerProduct m) : InnerProduct m :=
  if h : IsUnit M then
    ⟨(M⁻¹)ᵀ * G.1 * M⁻¹, by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        G.2.conjTranspose_mul_mul_same (B := M⁻¹)
          (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_nonsing_inv_iff).2 h))⟩
  else G

open scoped Classical in
/-- **A mark carried by a matrix**: covectors composed with the inverse and the congruent inner
product, the weights kept; a matrix without inverse keeps the mark. -/
def Mark.pushMatrix (M : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) (w : Mark k n) :
    Mark k n :=
  (if IsUnit M then fun i ↦ w.1 i ᵥ* M⁻¹ else w.1, w.2.1.pushMatrix M, w.2.2)

/-- The carried product on two vectors is the product on their preimages. -/
theorem weightedDot_pushMatrix {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsUnit M) (G : InnerProduct m)
    (u v : Fin m → ℝ) :
    weightedDot (G.pushMatrix M) u v = weightedDot G (M⁻¹ *ᵥ u) (M⁻¹ *ᵥ v) := by
  rw [weightedDot, weightedDot, InnerProduct.pushMatrix, dif_pos hM, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

variable (k n) in
/-- **Marks as values which twists carry.** -/
def markTwistAction : TwistAction k (n + 1) (Mark k n) where
  act A w := w.pushMatrix (timesMatrix A)
  act_one w := by
    refine Prod.ext ?_ (Prod.ext (Subtype.ext ?_) rfl) <;>
      simp [Mark.pushMatrix, InnerProduct.pushMatrix, timesMatrix_one]
  act_act A B hA hB w := by
    have hA' := isUnit_timesMatrix hA
    have hB' := isUnit_timesMatrix hB
    refine Prod.ext ?_ (Prod.ext (Subtype.ext ?_) rfl)
    · simp [Mark.pushMatrix, hA', hB', hB'.mul, timesMatrix_mul, Matrix.mul_inv_rev,
        Matrix.vecMul_vecMul]
    · simp [Mark.pushMatrix, InnerProduct.pushMatrix, hA', hB', timesMatrix_mul,
        Matrix.mul_inv_rev, Matrix.transpose_mul, Matrix.mul_assoc, hB'.mul hA']
  continuous_act {Y} _ A v hA hu hv := by
    have hM : Continuous fun y ↦ (timesMatrix (A y))⁻¹ := by
      have hc := continuous_timesMatrix.comp hA
      simp only [Matrix.inv_def, Ring.inverse_eq_inv]
      exact (hc.matrix_det.inv₀ fun y ↦
        ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_timesMatrix (hu y))).ne_zero).smul
          hc.matrix_adjugate
    refine Continuous.prodMk ?_ (Continuous.prodMk (continuous_induced_rng.2 ?_) hv.snd.snd)
    · refine continuous_pi fun i ↦ ?_
      simp only [isUnit_timesMatrix (hu _), if_true]
      exact ((continuous_apply i).comp (continuous_fst.comp hv)).matrix_vecMul hM
    · simp only [Function.comp_def, InnerProduct.pushMatrix, isUnit_timesMatrix (hu _), dif_pos]
      exact (hM.matrix_transpose.matrix_mul
        (continuous_subtype_val.comp hv.snd.fst)).matrix_mul hM

variable {M : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ} {b : Fin (k + (n + 1)) → ℝ}

/-- Points with times changed affinely. -/
def linearPointTime (M : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (e : Canon.Bordism.Ambient m) : Canon.Bordism.Ambient m :=
  (e.1, M *ᵥ e.2 + b)

/-- Undoing a change of the times. -/
theorem linearPointTime_inv {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsUnit M) (b : Fin m → ℝ)
    (e : Canon.Bordism.Ambient m) :
    linearPointTime M⁻¹ (-(M⁻¹ *ᵥ b)) (linearPointTime M b e) = e := by
  simp [linearPointTime, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det _).1 hM)]

/-- The change on points with `k` coordinates of space read there. -/
def linearPointSpace (M : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (b : Fin (k + (n + 1)) → ℝ) (q : Canon.Bordism.Ambient (n + 1)) :
    Canon.Bordism.Ambient (n + 1) :=
  (fun j ↦ if h : j < k then (M *ᵥ coordVector q + b) (Fin.castAdd (n + 1) ⟨j, h⟩) else q.1 j,
    fun i ↦ (M *ᵥ coordVector q + b) (Fin.natAdd k i))

/-- The coordinates of a changed point. -/
theorem coordVector_linearPointSpace (q : Canon.Bordism.Ambient (n + 1)) :
    coordVector (k := k) (linearPointSpace M b q) = M *ᵥ coordVector q + b := by
  funext i
  rw [coordVector_eq_append]
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · rw [Fin.append_left]
    exact dif_pos j.2
  · rw [Fin.append_right]
    rfl

/-- It is the change of the times. -/
theorem linearPointSpace_prependTimesEquiv (p : Canon.Bordism.Ambient (k + (n + 1))) :
    linearPointSpace M b (prependTimesEquiv k (n + 1) p) =
      prependTimesEquiv k (n + 1) (linearPointTime M b p) := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)
  · by_cases h : j < k <;>
      simp [linearPointSpace, linearPointTime, prependTimesEquiv_fst, h, coordVector]
  · simp [linearPointSpace, linearPointTime, coordVector]
    rfl

variable {S : Set (Canon.Bordism.Ambient (n + 1))} {x : Canon.Bordism.Ambient (n + 1)}
  {v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
  {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)}

/-- A chart moves with the coordinates and its frame with the matrix. -/
theorem isFrameChart_linearPointSpace (hc : IsFrameChart S x v c) :
    IsFrameChart (linearPointSpace M b '' S) (linearPointSpace M b x)
      (fun i ↦ linearPointSpace M 0 (v i)) (fun ξ ↦ linearPointSpace M b (c ξ)) := by
  obtain ⟨hpos, hd⟩ := hasFDerivAt_position (k := k) hc
  have hM : ∀ i, ContDiff ℝ ∞ fun z : Fin (k + (n + 1)) → ℝ ↦ (M *ᵥ z + b) i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
    fun_prop
  have hsm : ∀ i, ContDiffAt ℝ ∞ (fun ξ ↦ (M *ᵥ coordVector (k := k) (c ξ) + b) i) 0 :=
    fun i ↦ (hM i).contDiffAt.comp 0 hpos
  have hder : ∀ i w, fderiv ℝ (fun ξ ↦ (M *ᵥ coordVector (k := k) (c ξ) + b) i) 0 w =
      ∑ l, w l * (M *ᵥ coordVector (k := k) (v l)) i := fun i w ↦ by
    let Li : (Fin (k + (n + 1)) → ℝ) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap ((LinearMap.proj i).comp M.mulVecLin)
    have h := ((Li.hasFDerivAt.comp (0 : Fin (n + 1) → ℝ) hd).add_const (b i)).fderiv
    rw [show (fun ξ ↦ (M *ᵥ coordVector (k := k) (c ξ) + b) i) =
      fun ξ ↦ (Li ∘ fun ξ ↦ coordVector (k := k) (c ξ)) ξ + b i from rfl, h]
    simp [Li]
  refine ⟨by rw [hc.apply_zero], hc.eventually_mem.mono fun _ h ↦ mem_image_of_mem _ h,
    fun j ↦ ?_, contDiffAt_pi.2 fun i ↦ hsm _, fun j w ↦ ?_, fun w ↦ funext fun i ↦ ?_⟩
  · by_cases h : j < k
    · simpa only [linearPointSpace, dif_pos h] using hsm _
    · simpa only [linearPointSpace, dif_neg h] using hc.contDiffAt_fst j
  · by_cases h : j < k
    · simp only [linearPointSpace, dif_pos h, add_zero]
      exact hder _ w
    · simpa only [linearPointSpace, dif_neg h] using hc.fderiv_fst j w
  · simp only [linearPointSpace, add_zero]
    rw [fderiv_pi fun i ↦ (hsm (Fin.natAdd k i)).differentiableAt (by simp),
      ContinuousLinearMap.coe_pi']
    simp only [hder, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- **The data of a chart are carried** by a change which keeps the last time, to any data with
the same Hessian and cubic term. -/
theorem hasDataAt_linear {L L' : Type}
    {Q : CriticalData (n + 1) L → Prop} {Q' : CriticalData (n + 1) L' → Prop} (hM : IsUnit M)
    (hlast : ∀ z, (M⁻¹ *ᵥ z) (Fin.natAdd k (Fin.last n)) = z (Fin.natAdd k (Fin.last n)))
    {U : Set (Canon.Bordism.Ambient (k + (n + 1)))} {e : Canon.Bordism.Ambient (k + (n + 1))}
    {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)} {a : L} {a' : L'}
    (hQ : ∀ J J', J.label = a → J'.label = a' → J'.hessian = J.hessian → J'.cubic = J.cubic →
      Q J → Q' J')
    (hd : HasDataAt Q (prependTimesEquiv k (n + 1) '' U) (prependTimesEquiv k (n + 1) e)
      (fun i ↦ linearPointSpace M⁻¹ 0 (f i), a)) :
    HasDataAt Q' (prependTimesEquiv k (n + 1) '' (linearPointTime M b '' U))
      (prependTimesEquiv k (n + 1) (linearPointTime M b e)) (f, a') := by
  intro c hc hcrit
  let b' : Fin (k + (n + 1)) → ℝ := -(M⁻¹ *ᵥ b)
  have himg : linearPointSpace M⁻¹ b' ''
      (prependTimesEquiv k (n + 1) '' (linearPointTime M b '' U)) =
        prependTimesEquiv k (n + 1) '' U := by
    simp only [b', image_image, linearPointSpace_prependTimesEquiv, linearPointTime_inv hM]
  have hc' := isFrameChart_linearPointSpace (M := M⁻¹) (b := b') hc
  rw [himg, linearPointSpace_prependTimesEquiv, linearPointTime_inv hM] at hc'
  have heq : ∀ ξ, (linearPointSpace M⁻¹ b' (c ξ)).2 (Fin.last n) =
      b' (Fin.natAdd k (Fin.last n)) + (c ξ).2 (Fin.last n) := fun ξ ↦ by
    show (M⁻¹ *ᵥ coordVector (c ξ) + b') (Fin.natAdd k (Fin.last n)) = _
    rw [Pi.add_apply, hlast, add_comm, coordVector_eq_append, Fin.append_right]
  have hfd : ∀ ξ, fderiv ℝ (fun η ↦ (linearPointSpace M⁻¹ b' (c η)).2 (Fin.last n)) ξ =
      fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) ξ := fun ξ ↦ by
    simp only [heq, fderiv_const_add]
  refine hQ _ _ rfl rfl ?_ ?_ (hd _ hc' (by rw [hfd, hcrit]))
  · funext u w
    show fderiv ℝ (fun ξ ↦ fderiv ℝ (fun η ↦ (c η).2 (Fin.last n)) ξ w) 0 u = _
    simp only [criticalData, hfd]
  · funext u
    show iteratedDeriv 3 (fun r : ℝ ↦ (c (r • u)).2 (Fin.last n)) 0 = _
    simp only [criticalData, heq, iteratedDeriv_const_add three_pos]

/-- **The data are carried** by a change which keeps the last time. -/
theorem HasFrameData.linear {Q : CriticalData (n + 1) → Prop} (hQ : IsScaleInvariant Q)
    (hM : IsUnit M)
    (hlast : ∀ z, (M⁻¹ *ᵥ z) (Fin.natAdd k (Fin.last n)) = z (Fin.natAdd k (Fin.last n)))
    {U : Set (Canon.Bordism.Ambient (k + (n + 1)))} {e : Canon.Bordism.Ambient (k + (n + 1))}
    {w : Mark k n} (hd : HasFrameData Q U e w) :
    HasFrameData Q (linearPointTime M b '' U) (linearPointTime M b e) (w.pushMatrix M) := by
  intro f hf
  let f₀ : Fin (n + 1) → Canon.Bordism.Ambient (n + 1) := fun i ↦ linearPointSpace M⁻¹ 0 (f i)
  have hf₀ : IsOrthoFrame w.2.1 f₀ := by
    refine ⟨fun i j hj ↦ by simp [f₀, linearPointSpace, not_lt.2 hj, hf.eq_zero i j hj],
      fun i j ↦ ?_⟩
    rw [← hf.weightedDot_eq i j]
    simp only [f₀, coordVector_linearPointSpace, add_zero, Mark.pushMatrix,
      weightedDot_pushMatrix hM]
  have hl : readLabels w f₀ = readLabels (w.pushMatrix M) f := funext fun a ↦ funext fun i ↦ by
    simp only [readLabels, f₀, coordVector_linearPointSpace, add_zero, Mark.pushMatrix, if_pos hM,
      Matrix.dotProduct_mulVec]
  exact hasDataAt_linear hM hlast
    (fun J J' h h' hH hC hJ ↦ hQ J J' 1 one_pos (fun u u' ↦ by rw [hH, one_mul])
      (fun u ↦ by rw [hC, one_mul]) (by rw [h, h', hl]) hJ) (hd f₀ hf₀)

end TangleGeneral.Higher
