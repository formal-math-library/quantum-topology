import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.Transport
import Canon.TangleGeneral.Higher.Proofs.Cover.SlopeSteps

/-!
# Slope classes under shears

A shear of a horizontal coordinate by a covector adds to a vector the value of the covector there
along that coordinate.  So the normalised horizontal coordinates recorded at the sheared point
depend affinely on the covector: the covectors whose shear brings a point into a slope class form
an open convex set, and the covector of one entry moves the class of a matrix times an elementary
one to that of the matrix.  The step before lies in every sheared class.

## Main definitions

* `TangleGeneral.Higher.coordShearMatrix a p`: the differential of a shear.
* `TangleGeneral.Higher.shearLabels w a p f`: the labels read after the shear.
* `TangleGeneral.Higher.IsShearGood g j a p U e w`: the sheared point is in the slope class.

## Main results

* `TangleGeneral.Higher.good_slopeCondition_changeTimes_iff`: the classes at sheared points.
* `TangleGeneral.Higher.convex_isShearGood`, `TangleGeneral.Higher.isOpen_setOf_isShearGood`.
* `TangleGeneral.Higher.isShearGood_of_mul`: elementary matrices.
* `TangleGeneral.Higher.good_joinMeet_changeTimes_iff`: the meets of slope classes.
-/

open Set Filter Matrix Canon.Bordism CobordismGeneral HigherBord
open TangleGeneral.FramedFunctions (HasDataAt)
open TangleGeneral.Continuous (MarkCondition)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.CriticalData

variable {n r : ℕ} {J J₁ J₂ : CriticalData (n + 1)} {a b : ℝ}

/-- The pairing is linear in the slopes. -/
theorem morsePairing_combination (hl₁ : J₁.label = J.label) (hl₂ : J₂.label = J.label)
    (hS : ∀ u i, J.slope u i = a * J₁.slope u i + b * J₂.slope u i) (hr : r ≤ n + 1)
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (u : Fin (n + 1) → ℝ) :
    J.morsePairing hr P u = a * J₁.morsePairing hr P u + b * J₂.morsePairing hr P u := by
  simp only [morsePairing, hS, hl₁, hl₂, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end CobordismGeneral.CriticalData

namespace TangleGeneral.Higher

variable {k n j : ℕ} {g : Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {a b : ℝ}

/-- **The slope conditions are convex in the slopes.** -/
theorem HasSlope.combination {J J₁ J₂ : CriticalData (n + 1)} (hH₁ : J₁.hessian = J.hessian)
    (hH₂ : J₂.hessian = J.hessian) (hC₁ : J₁.cubic = J.cubic) (hC₂ : J₂.cubic = J.cubic)
    (hl₁ : J₁.label = J.label) (hl₂ : J₂.label = J.label)
    (hS : ∀ u i, J.slope u i = a * J₁.slope u i + b * J₂.slope u i) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (h₁ : HasSlope j J₁) (h₂ : HasSlope j J₂) : HasSlope j J := by
  have hpos : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < a * x + b * y := fun hx hy ↦
    convex_Ioi (0 : ℝ) (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hy) ha hb hab
  have hm₁ : J₁.hessianMatrix = J.hessianMatrix := by simp [CriticalData.hessianMatrix, hH₁]
  have hm₂ : J₂.hessianMatrix = J.hessianMatrix := by simp [CriticalData.hessianMatrix, hH₂]
  refine ⟨fun hj P hP u hu hneg ↦ ?_, fun i hi hin hn P hP ↦ ⟨fun u hu hneg ht ↦ ?_,
    fun v hPv hv hker ↦ ?_⟩⟩
  · rw [CriticalData.morsePairing_combination hl₁ hl₂ hS]
    exact hpos (h₁.1 hj P (hm₁ ▸ hP) u hu (hH₁ ▸ hneg)) (h₂.1 hj P (hm₂ ▸ hP) u hu (hH₂ ▸ hneg))
  · rw [CriticalData.morsePairing_combination hl₁ hl₂ hS]
    exact hpos
      ((h₁.2 i hi hin hn P (hm₁ ▸ hP)).1 u hu (hH₁ ▸ hneg)
        (by simpa only [CriticalData.IsTimed, hl₁] using ht))
      ((h₂.2 i hi hin hn P (hm₂ ▸ hP)).1 u hu (hH₂ ▸ hneg)
        (by simpa only [CriticalData.IsTimed, hl₂] using ht))
  · rw [hS, add_mul, mul_assoc, mul_assoc]
    refine hpos ?_ ?_
    · simpa only [hC₁] using (h₁.2 i hi hin hn P (hm₁ ▸ hP)).2 v hPv hv (hH₁.symm ▸ hker)
    · simpa only [hC₂] using (h₂.2 i hi hin hn P (hm₂ ▸ hP)).2 v hPv hv (hH₂.symm ▸ hker)

/-- **The slope classes are convex in the recorded vectors.** -/
theorem IsSlopeStep.combination {J J₁ J₂ : CriticalData (n + 1) (FramedLabel (k + n) n)}
    (hH₁ : J₁.hessian = J.hessian) (hH₂ : J₂.hessian = J.hessian) (hC₁ : J₁.cubic = J.cubic)
    (hC₂ : J₂.cubic = J.cubic) (hl₁ : J₁.label.1 = J.label.1) (hl₂ : J₂.label.1 = J.label.1)
    (hF : J.label.2 = a • J₁.label.2 + b • J₂.label.2) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : IsSlopeStep g j J₁) (h₂ : IsSlopeStep g j J₂) : IsSlopeStep g j J := by
  rcases h₁ with h₁ | ⟨hA, hs₁⟩
  · exact Or.inl (CriticalData.IsInFiltration.congr (J := slopeData g J₁) hH₁.symm hl₁.symm
      (fun _ _ ↦ congrFun hC₁.symm _) h₁)
  rcases h₂ with h₂ | ⟨-, hs₂⟩
  · exact Or.inl (CriticalData.IsInFiltration.congr (J := slopeData g J₂) hH₂.symm hl₂.symm
      (fun _ _ ↦ congrFun hC₂.symm _) h₂)
  refine Or.inr ⟨CriticalData.IsAllowed.congr (J := slopeData g J₁) hH₁.symm hl₁.symm
      (fun _ _ ↦ congrFun hC₁.symm _) hA,
    HasSlope.combination (J₁ := slopeData g J₁) (J₂ := slopeData g J₂) hH₁ hH₂ hC₁ hC₂ hl₁ hl₂
      (fun u i ↦ ?_) ha hb hab hs₁ hs₂⟩
  have hr : ∀ c, rowVectors g J.label.2 c =
      a • rowVectors g J₁.label.2 c + b • rowVectors g J₂.label.2 c := fun c ↦ by
    funext i
    induction i using Fin.lastCases with
    | last => simp [rowVectors]
    | cast i => simp [rowVectors, hF, Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [slopeData, frameMap_apply, hr, Finset.sum_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

variable {c : Fin (k + n)} {p q : Fin (k + (n + 1)) → ℝ} {w : Mark k n}
  {U : Set (Canon.Bordism.Ambient (k + (n + 1)))} {e : Canon.Bordism.Ambient (k + (n + 1))}

/-- The differential of a shear of the horizontal coordinate `c` by the covector `p`. -/
def coordShearMatrix (c : Fin (k + n)) (p : Fin (k + (n + 1)) → ℝ) :
    Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ :=
  1 + vecMulVec (Pi.single c.castSucc 1) p

/-- The shear adds the value of the covector along the coordinate. -/
theorem coordShearMatrix_mulVec (c : Fin (k + n)) (p z : Fin (k + (n + 1)) → ℝ) :
    coordShearMatrix c p *ᵥ z = z + Pi.single c.castSucc (p ⬝ᵥ z) := by
  rw [coordShearMatrix, Matrix.add_mulVec, Matrix.one_mulVec]
  funext i
  simp [Matrix.vecMulVec_mulVec, Pi.single_apply]

/-- An increasing shear is invertible. -/
theorem isUnit_coordShearMatrix (hp : -1 < p c.castSucc) : IsUnit (coordShearMatrix c p) := by
  refine Matrix.mulVec_injective_iff_isUnit.1 fun y z h ↦ ?_
  simp only [coordShearMatrix_mulVec] at h
  have hd : y - z = Pi.single c.castSucc (p ⬝ᵥ (z - y)) := by
    rw [dotProduct_sub, Pi.single_sub]
    exact sub_eq_sub_iff_add_eq_add.2 (by rw [h]; abel)
  have h' := congrArg (p ⬝ᵥ ·) hd
  rw [dotProduct_single, ← neg_sub y z, dotProduct_neg] at h'
  have h0 : p ⬝ᵥ (y - z) = 0 :=
    (mul_eq_zero.1 (show (1 + p c.castSucc) * (p ⬝ᵥ (y - z)) = 0 by linarith)).resolve_left
      (by linarith)
  rw [← neg_sub y z, dotProduct_neg, h0, neg_zero, Pi.single_zero, sub_eq_zero] at hd
  exact hd

/-- The labels of a frame read after the shear. -/
def shearLabels (w : Mark k n) (c : Fin (k + n)) (p : Fin (k + (n + 1)) → ℝ)
    (f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) : FramedLabel (k + n) n :=
  (readLabels w f, fun i ↦ normalFrame w.2.2 f i +
    Pi.single c ((p ⬝ᵥ coordVector (f i)) * Real.exp (w.2.2 c.castSucc / 2)))

/-- They are the labels of the sheared frame for the carried mark. -/
theorem slopeLabels_pushMatrix_coordShearMatrix (hp : -1 < p c.castSucc) (w : Mark k n)
    (f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) :
    slopeLabels (w.pushMatrix (coordShearMatrix c p))
        (fun i ↦ linearPointSpace (coordShearMatrix c p) 0 (f i)) = shearLabels w c p f := by
  have hM := isUnit_coordShearMatrix hp
  refine Prod.ext (funext fun r ↦ funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · simp only [slopeLabels, shearLabels, readLabels, coordVector_linearPointSpace, add_zero,
      Mark.pushMatrix, if_pos hM, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hM), Matrix.one_mulVec]
  · funext r
    simp only [slopeLabels, shearLabels, normalFrame, Mark.pushMatrix,
      coordVector_linearPointSpace, add_zero, coordShearMatrix_mulVec, horizontal,
      ContinuousLinearMap.coe_pi', ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.zero_apply,
      add_zero, mul_add]
    congr 1
    rcases eq_or_ne r c with rfl | hr
    · simp [mul_comm]
    · simp [hr]

/-- **The shear brings the point into the slope class**: the labels read after it meet it in all
orthonormal frames. -/
def IsShearGood (g : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) (j : ℕ) (c : Fin (k + n))
    (p : Fin (k + (n + 1)) → ℝ) (U : Set (Canon.Bordism.Ambient (k + (n + 1))))
    (e : Canon.Bordism.Ambient (k + (n + 1))) (w : Mark k n) : Prop :=
  ∀ f, IsOrthoFrame w.2.1 f →
    HasDataAt (IsSlopeStep g j) (prependTimesEquiv k (n + 1) '' U) (prependTimesEquiv k (n + 1) e)
      (f, shearLabels w c p f)

variable {Θ Φ : (Fin (k + (n + 1)) → ℝ) → Fin (k + (n + 1)) → ℝ}

/-- **The slope classes at sheared points.** -/
theorem good_slopeCondition_changeTimes_iff (hΘ : ContDiff ℝ ∞ Θ) (hΦ : ContDiff ℝ ∞ Φ)
    (hΦΘ : ∀ y, Φ (Θ y) = y) (hΘΦ : ∀ y, Θ (Φ y) = y)
    (hlast : ∀ y, Θ y (Fin.natAdd k (Fin.last n)) = y (Fin.natAdd k (Fin.last n)))
    (hp : -1 < p c.castSucc) (hD : ∀ u, fderiv ℝ Θ e.2 u = coordShearMatrix c p *ᵥ u) :
    (slopeCondition k n g j).Good (changeTimes Θ '' U) (changeTimes Θ e)
        (w.pushMatrix (coordShearMatrix c p)) ↔ IsShearGood g j c p U e w := by
  refine (forall_hasDataAt_changeTimes_iff hΘ hΦ hΦΘ hΘΦ hlast (isUnit_coordShearMatrix hp) hD
    (fun J J' hH hC hl h ↦ h.of_smul one_pos (fun _ _ ↦ by rw [hH, one_mul])
      (fun _ ↦ by rw [hC, one_mul]) hl) w _).trans ?_
  simp only [slopeLabels_pushMatrix_coordShearMatrix hp]
  rfl

/-- The step before lies in every sheared class. -/
theorem isShearGood_of_filtrationCondition (h : (filtrationCondition k n j).Good U e w) :
    IsShearGood g j c p U e w := fun f hf d hd hcrit ↦
  Or.inl (CriticalData.IsInFiltration.congr (J := criticalData d (readLabels w f)) rfl rfl
    (fun _ _ ↦ rfl) (h f hf d hd hcrit))

/-- **The covectors which bring a point into a slope class form a convex set.** -/
theorem convex_isShearGood : Convex ℝ {p | IsShearGood g j c p U e w} := by
  intro p hp q hq x y hx hy hxy f hf d hd hcrit
  have hF : (shearLabels w c (x • p + y • q) f).2 =
      x • (shearLabels w c p f).2 + y • (shearLabels w c q f).2 := by
    funext i r
    simp only [shearLabels, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      add_dotProduct, smul_dotProduct]
    split_ifs <;> linear_combination (-normalFrame w.2.2 f i r) * hxy
  exact IsSlopeStep.combination (J := criticalData d (shearLabels w c (x • p + y • q) f))
    (J₁ := criticalData d (shearLabels w c p f)) (J₂ := criticalData d (shearLabels w c q f))
    rfl rfl rfl rfl rfl rfl hF hx hy hxy (hp f hf d hd hcrit) (hq f hf d hd hcrit)

/-- **They form an open set** jointly with the point and the mark in every continuous family. -/
theorem isOpen_setOf_isShearGood {P : Type*} [TopologicalSpace P] {N : ℕ}
    {S : Set (((Fin N → ℝ) × (Fin (k + (n + 1)) → ℝ)) × P)}
    (hS : IsFibrewiseSubmanifold (n + 1) S) {u : S → Mark k n} (hu : Continuous u)
    {v : S → Fin (k + (n + 1)) → ℝ} (hv : Continuous v) :
    IsOpen {s : S | IsShearGood g j c (v s)
      (inclLinear (k + (n + 1)) N '' {x | (x, s.1.2) ∈ S})
      (inclLinear (k + (n + 1)) N s.1.1) (u s)} := by
  refine isOpen_setOf_forall_hasDataAt (isOpenCondition_isSlopeStep g j) hS hu
    (l := fun s ↦ shearLabels (u s) c (v s)) ?_
  have h := continuous_slopeLabels.comp
    ((hu.comp (continuous_fst (Y := Fin (n + 1) → Canon.Bordism.Ambient (n + 1)))).prodMk
      continuous_snd)
  refine h.fst.prodMk (continuous_pi fun i ↦ ((continuous_apply i).comp h.snd).add
    ((continuous_single c).comp ?_))
  exact ((hv.comp continuous_fst).dotProduct (((prependTimesEquiv k (n + 1)).symm.continuous.comp
    ((continuous_apply i).comp continuous_snd)).snd)).mul
      (Real.continuous_exp.comp (((continuous_apply c.castSucc).comp
        (hu.comp continuous_fst).snd.snd).div_const 2))

/-- **Elementary matrices**: the class of the matrix times one entry off the diagonal is reached by
the shear by that entry in normalised coordinates. -/
theorem isShearGood_of_mul {d : Fin (k + n)} (t : ℝ)
    (h : (slopeCondition k n (g * (1 + Matrix.single c d t)) j).Good U e w) :
    IsShearGood g j c (Pi.single d.castSucc
      (t * Real.exp (w.2.2 d.castSucc / 2) / Real.exp (w.2.2 c.castSucc / 2))) U e w := by
  intro f hf r hr hcrit
  have hF : (shearLabels w c (Pi.single d.castSucc
      (t * Real.exp (w.2.2 d.castSucc / 2) / Real.exp (w.2.2 c.castSucc / 2))) f).2 =
      fun i ↦ (1 + Matrix.single c d t) *ᵥ normalFrame w.2.2 f i := by
    funext i
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
    show _ + Pi.single c _ = _ + Pi.single c _
    rw [single_dotProduct]
    congr 2
    simp only [normalFrame, horizontal, ContinuousLinearMap.coe_pi',
      ContinuousLinearMap.proj_apply]
    field_simp
  have hJ := h f hf r hr hcrit
  have key : slopeData g (criticalData r (shearLabels w c (Pi.single d.castSucc
      (t * Real.exp (w.2.2 d.castSucc / 2) / Real.exp (w.2.2 c.castSucc / 2))) f)) =
      slopeData (g * (1 + Matrix.single c d t)) (criticalData r (slopeLabels w f)) := by
    simp only [slopeData, criticalData, hF, rowVectors_mul]
    rfl
  show _ ∨ _
  rw [key]
  exact hJ

/-- **The meets of slope classes at sheared points.** -/
theorem good_joinMeet_changeTimes_iff {g : ℕ → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    {v : Finset ℕ} (hΘ : ContDiff ℝ ∞ Θ) (hΦ : ContDiff ℝ ∞ Φ)
    (hΦΘ : ∀ y, Φ (Θ y) = y) (hΘΦ : ∀ y, Θ (Φ y) = y)
    (hlast : ∀ y, Θ y (Fin.natAdd k (Fin.last n)) = y (Fin.natAdd k (Fin.last n)))
    (hp : -1 < p c.castSucc) (hD : ∀ u, fderiv ℝ Θ e.2 u = coordShearMatrix c p *ᵥ u) :
    (MarkCondition.joinMeet (filtrationCondition k n j) (fun i ↦ slopeCondition k n (g i) j)
      (fun _ ↦ rfl) {v}).Good (changeTimes Θ '' U) (changeTimes Θ e)
        (w.pushMatrix (coordShearMatrix c p)) ↔ ∀ i ∈ v, IsShearGood (g i) j c p U e w :=
  good_joinMeet_slopeCondition_iff.trans (forall₂_congr fun _ _ ↦
    good_slopeCondition_changeTimes_iff hΘ hΦ hΦΘ hΘΦ hlast hp hD)

end TangleGeneral.Higher
