import Canon.TangleGeneral.Higher.Proofs.Birth.ZoomProducer

/-!
# The end of the normalising zoom with scaled weights

Exponentials of the halves of all weights are factors after which all weights vanish, the last
time included.  At the time one the zoom of straight graphs by the numbers at the end over any
factors has the centre zero over the inflection and is the normalised member with the horizontal
coordinates multiplied by the factors: its height is the standard profile and the form of the
scaled coordinates, so the critical values stay the standard ones.

## Main definitions

* `TangleGeneral.Higher.halfWeightFactor`: the exponentials of the halves of weights.
* `TangleGeneral.Higher.CoordinateFactors.ofHalfWeights`: **their factors.**

## Main results

* `TangleGeneral.Higher.zoomFollow_weights_eq_zero`: the weights after them.
* `TangleGeneral.Higher.NormalNumbers.weights_source_weightedZoom`: those at the zoomed source.
* `TangleGeneral.Higher.FrameChoice.weightedZoom_end`: **the zoomed end.**
-/

open CategoryTheory Opposite Set Matrix HigherBord HigherTangle
open TangleGeneral.Generation (vertexRamp vertexRamp_one)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous
open CobordismLow.Sites (pairProfile)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ}

/-- The exponentials of the halves of weights. -/
def halfWeightFactor (t : Fin (k + (n + 1)) → ℝ) (i : Fin (k + (n + 1))) : ℝ :=
  Real.exp (t i / 2)

/-- **The factors of all the smooth natural weights.** -/
def CoordinateFactors.ofHalfWeights {Z : SSet} {S : SimplexData Z}
    (t : ∀ {L}, S.Data L → ExtSimplex L.unop.len → Fin (k + (n + 1)) → ℝ)
    (ht : ∀ {L} (D : S.Data L), ExtSimplex.IsSmooth (t D))
    (hcongr : ∀ {L} {D D' : S.Data L}, S.toSimplex D = S.toSimplex D' → t D = t D')
    (hnat : ∀ {L L'} (f : L ⟶ L') (D : S.Data L) (s : ExtSimplex L'.unop.len),
      t (S.comap f D) s = t D (ExtSimplex.map f.unop.toOrderHom s)) :
    CoordinateFactors k n S where
  factor D u := halfWeightFactor (t D (toSimplex u))
  smooth D := contDiff_pi.2 fun i ↦
    ((contDiff_pi.1 (contDiff_toSimplex_of_isSmooth (ht D)) i).div_const 2).exp
  pos _ _ _ := Real.exp_pos _
  congr h s := by rw [toSimplex_val, hcongr h]
  natural f D s := by rw [toSimplex_val, toSimplex_val, hnat]

variable {a c : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  (ha : ContDiff ℝ ∞ a) (hpos : ∀ w i, 0 < a w i) (hc : ContDiff ℝ ∞ c)
  (hcpos : ∀ w i, 0 < c w i)

/-- **Following these factors all weights vanish.** -/
theorem zoomFollow_weights_eq_zero
    (q : (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) × ExtSimplex l) × Mark k n)
    (e : c q.1.2.1 = halfWeightFactor q.2.2.2) :
    (zoomFollow ha hpos hc hcpos q).2.2 = 0 := by
  funext i
  show q.2.2.2 i - 2 * Real.log (c q.1.2.1 i) = 0
  rw [e, halfWeightFactor, Real.log_exp]
  ring

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)} {ax : Fin (k + n)} (K : CoordinateFactors k n S)
  (base : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
  (hbase : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (base D))

/-- **At the time one the zoomed source has no weights**, where the factors are those of the
weights of the source. -/
theorem NormalNumbers.weights_source_weightedZoom (N : NormalNumbers S) (C : GraphChoice S ax)
    (hpoint : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
      C.point D s = euclidVectorL (k + (n + 1)) (base D s.1))
    {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len)
    (e : K.factor D s.1 = halfWeightFactor
      ((C.source (fun _ ↦ 1) D).label ⟨(C.point D s, s), C.point_mem _ D s⟩).1.1.2.2.2) :
    (((N.weightedZoom K C base hbase hpoint).source (fun _ ↦ 1) D).label
      ⟨(C.point D s, s),
        (N.weightedZoom K C base hbase hpoint).point_mem (fun _ ↦ 1) D s⟩).1.1.2.2.2 = 0 := by
  rw [GraphZoom.label_source]
  refine zoomFollow_weights_eq_zero (N.contDiff_weightedSize K (fun _ ↦ 1) D)
    (N.weightedSize_pos K (fun _ ↦ 1) D) (K.contDiff_rampFactor (fun _ ↦ 1) D)
    (K.rampFactor_pos (fun _ ↦ 1) D) ((C.point D s, s), _) ?_
  refine Eq.trans (funext fun i ↦ ?_) e
  simp [CoordinateFactors.rampFactor]

variable {ι : Type} [Fintype ι] {j : ℕ}
  {R : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → ι →
    Matrix (Fin (j + 1)) (Fin (k + n)) ℝ} (C : FrameChoice S ax R)
  (hne : ∀ {L} (D : S.Data L) u,
    (C.frame D).lift u (dualRow ((C.frame D).rows u) (Fin.last j)) ax ≠ 0)
  (hneg : ∀ {L} (D : S.Data L) u, (C.frame D).endSlope u < 0)

/-- **The zoomed end**: over the inflection the centre is zero, the plane and the height are those
of the normalised member with the horizontal coordinates multiplied by the factors, the height so
the standard profile and the form of the scaled coordinates. -/
theorem FrameChoice.weightedZoom_end
    (hcubic : ∀ {L} (D : S.Data L) u X, (C.frame D).model (X, u) = inflectionCubic
      ((C.frame D).endInflection u) ((C.frame D).endValue u) ((C.frame D).endSlope u) X)
    (hpoint : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
      C.point D s = euclidVectorL (k + (n + 1)) (base D s.1))
    {L : SimplexCategoryᵒᵖ} (D : S.Data L) (s : ExtSimplex L.unop.len)
    (hcentre : (C.frame D).centre s.1 ax = (C.frame D).endInflection s.1) :
    let G := (C.endNumbers hne hneg).weightedZoom K C.toGraphChoice base hbase hpoint
    let b := G.shift (fun _ ↦ 1) D
    let a := G.size (fun _ ↦ 1) D
    let c := fun w ↦ horizontalFactor (K.factor D w)
    let F := (C.frame D).normalised
    zoomedCentre b a (C.frame D).centre s.1 = 0 ∧
      zoomedPlane a (C.frame D).plane s.1 =
        zoomedPlane (fun w ↦ (c w)⁻¹) F.plane s.1 ∧
      ∀ y, zoomedHeight b a ((C.frame D).timedHeight ax fun _ ↦ 1) (y, s.1) =
          zoomedHeight (fun _ ↦ 0) (fun w ↦ (c w)⁻¹) (F.timedHeight ax fun _ ↦ 1)
            (y, s.1) ∧
        zoomedHeight b a ((C.frame D).timedHeight ax fun _ ↦ 1) (y, s.1) =
          pairProfile 0 (y ax / K.factor D s.1 ax.castSucc) +
            1 / 2 * (F.read s.1 (fun r ↦ y r / K.factor D s.1 r.castSucc) ⬝ᵥ
              F.formAt 1 s.1 *ᵥ F.read s.1 fun r ↦ y r / K.factor D s.1 r.castSucc) := by
  intro G b a c F
  set β := normalShift ((C.frame D).endBase ax) ((C.frame D).endSpeed ax)
    (C.frame D).endInflection (C.frame D).endValue
  set α := normalSize k n fun u ↦ inflectionRadius ((C.frame D).endSlope u)
  have eb : b s.1 = β s.1 := by
    funext r
    cases r using Fin.lastCases <;>
      simp [b, G, β, NormalNumbers.weightedZoom, NormalNumbers.shift, normalShift,
        FrameChoice.endNumbers]
  have ea : ∀ r, a s.1 r = α s.1 r / c s.1 r := fun r ↦ by
    cases r using Fin.lastCases <;>
      simp [a, G, α, c, NormalNumbers.weightedZoom, NormalNumbers.weightedSize,
        CoordinateFactors.rampFactor, NormalNumbers.rampRadius, normalSize, FrameChoice.endNumbers]
  have hplane := IsStraightFrame.zoomedPlane_end (F := C.frame D) (hneg D) s.1
  have hscale : ∀ y, zoomedHeight b a ((C.frame D).timedHeight ax fun _ ↦ 1) (y, s.1) =
      zoomedHeight (fun _ ↦ 0) (fun w ↦ (c w)⁻¹) (F.timedHeight ax fun _ ↦ 1)
        (y, s.1) := fun y ↦ by
    have e := (C.isStraightFrame D).zoomedHeight_end (hcubic D) (hne D) (hneg D) s
      (fun r ↦ y r / c s.1 r.castSucc)
    show _ = (F.timedHeight ax (fun _ ↦ 1) (fun r ↦ 0 + (c s.1 r.castSucc)⁻¹ * y r, s.1) - 0) /
      (c s.1 (Fin.last (k + n)))⁻¹
    rw [show (fun r : Fin (k + n) ↦ 0 + (c s.1 r.castSucc)⁻¹ * y r) =
        fun r ↦ y r / c s.1 r.castSucc from
      funext fun r ↦ by ring, show F.timedHeight ax (fun _ ↦ 1) _ = _ from e.symm]
    simp only [zoomedHeight, eb, ea]
    rw [sub_zero, div_inv_eq_mul, div_div_eq_mul_div, div_mul_eq_mul_div]
    congr 3
    exact congrArg (fun v ↦ (C.frame D).timedHeight ax (fun _ ↦ 1) (v, s.1))
      (funext fun r ↦ by ring)
  refine ⟨?_, ?_, fun y ↦ ⟨hscale y, ?_⟩⟩
  · have e := IsStraightFrame.zoomedCentre_end (F := C.frame D) (ax := ax) s
    funext r
    have er := congrFun e r
    simp only [zoomedCentre, eb, ea, hcentre, sub_self, zero_div, zero_smul, Pi.zero_apply] at er ⊢
    rw [div_div_eq_mul_div, mul_div_right_comm, er, zero_mul]
  · refine ContinuousLinearMap.ext fun v ↦ funext fun r ↦ ?_
    have e := congrFun (DFunLike.congr_fun hplane fun r ↦ v r / c s.1 r.castSucc) r
    simp only [zoomedPlane, ContinuousLinearMap.comp_apply, scaleCoords_apply, Pi.mul_apply,
      Pi.inv_apply, inv_inv, ea] at e ⊢
    rw [show (C.frame D).normalised.plane = (C.frame D).plane from rfl,
      show (fun r : Fin (k + n) ↦ (c s.1 r.castSucc)⁻¹) * v =
        fun r ↦ v r / c s.1 r.castSucc from funext fun r ↦ by simp [c, div_eq_inv_mul],
      ← e, inv_div,
      show (fun r : Fin (k + n) ↦ α s.1 r.castSucc / c s.1 r.castSucc) * v =
        (fun r ↦ α s.1 r.castSucc) * fun r ↦ v r / c s.1 r.castSucc from funext fun r ↦ by
          simp [div_mul_eq_mul_div, mul_div_assoc]]
    ring
  · rw [hscale y]
    simp only [zoomedHeight, Pi.zero_apply, Pi.inv_apply, sub_zero, div_inv_eq_mul]
    rw [show (fun r : Fin (k + n) ↦ (0 : ℝ) + (c s.1 r.castSucc)⁻¹ * y r) =
      fun r ↦ y r / c s.1 r.castSucc from funext fun r ↦ by simp [c, div_eq_inv_mul]]
    simp [F, c, StraightFrame.timedHeight, StraightFrame.normalised, StraightFrame.moveTime,
      acrossScale_one, StraightFrame.profileAt, pieceClock_one, mul_comm]

end TangleGeneral.Higher

end
