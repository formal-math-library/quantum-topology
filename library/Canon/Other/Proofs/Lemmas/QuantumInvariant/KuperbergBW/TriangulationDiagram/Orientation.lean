import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.TetrahedronDisc
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt.Sides
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.FlagSign
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KuperbergBW.TriangulationDiagram.Levels
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The orientation of a quarter with the height of the collar

In an oriented triangulation of a three-manifold the two coordinates of a quarter of a flag of
sign `-1`, followed by the height of the collar, give a positive parametrisation of the manifold.

## Main results

* `isTopologicallyOrientationPreservingAt_flag`: the parametrisation by weights;
* `isTopologicallyOrientationPreservingAt_collar`: the parametrisation by the collar.
-/

noncomputable section

open Set Filter Function Module Topology
open scoped Manifold ContDiff

namespace Canon.Kuperberg.TriangulationDiagram

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

/-- Weights placed along a flag are those of a point of its tetrahedron. -/
theorem place_eq_toRealization (F : Flag T) (w : Fin 4 → ℝ) {s : stdSimplex ℝ (Fin 4)}
    (hs : ⇑s = w ∘ F.2.symm) : place F w = (F.1.toRealization s).1 := by
  funext x
  rcases place_apply_cases F w x with ⟨k, rfl, e⟩ | ⟨hk, e⟩
  · rw [e, vertexAt, OrderedSimplicialComplex.Simplex.toRealization_apply, hs]
    simp
  · rw [e, OrderedSimplicialComplex.Simplex.toRealization_apply_eq_zero]
    intro hx
    obtain ⟨k, rfl⟩ := exists_vertexAt_eq hx
    exact hk k rfl

/-- A renumbering of four weights in the ratios to the first one. -/
def relabelMatrix (π : Equiv.Perm (Fin 4)) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun j k ↦
    (if π.symm j.succ = k.succ then 1 else 0) - (if π.symm 0 = k.succ then 1 else 0)

theorem det_relabelMatrix (π : Equiv.Perm (Fin 4)) :
    (relabelMatrix π).det = Equiv.Perm.sign π := by
  simp only [relabelMatrix, Matrix.det_fin_three, Matrix.of_apply]
  revert π
  decide

theorem sum_ite_succ_mul_sub (g : Fin 4 → ℝ) (a : Fin 4) :
    ∑ k : Fin 3, (if a = k.succ then (1 : ℝ) else 0) * (g k.succ - g 0) = g a - g 0 := by
  cases a using Fin.cases with
  | zero => simp [Ne.symm (Fin.succ_ne_zero _)]
  | succ j => simp [ite_mul]

theorem hasDerivAt_collarLevel_zero : HasDerivAt collarLevel (1 / 12) 0 := by
  have hg : HasDerivAt (fun t : ℝ ↦ t / (1 + |t|)) 1 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hc : Continuous fun t : ℝ ↦ (1 + |t|)⁻¹ :=
      (continuous_const.add continuous_abs).inv₀ fun t ↦ (show (0 : ℝ) < 1 + |t| by positivity).ne'
    refine ((hc.tendsto' 0 1 (by simp)).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    rw [slope_def_field]
    field_simp
    ring
  exact ((hg.div_const 12).const_add (3 / 4)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by simp [collarLevel, orderIsoIooNegOneOne, codRestrict])

/-- The weights at a height with coordinates moved from `q`. -/
def movedWeights (q : ℝ × ℝ) (v : E3) : Fin 4 → ℝ :=
  weights (collarLevel (v 2)) (q.1 + v 0, q.2 + v 1)

theorem continuous_movedWeights (q : ℝ × ℝ) : Continuous (movedWeights q) :=
  continuous_weights.comp ((continuous_collarLevel.comp (PiLp.continuous_apply 2 _ 2)).prodMk
    ((continuous_const.add (PiLp.continuous_apply 2 _ 0)).prodMk
      (continuous_const.add (PiLp.continuous_apply 2 _ 1))))

theorem movedWeights_zero (q : ℝ × ℝ) : movedWeights q 0 = weights (3 / 4) q := by
  simp [movedWeights, collarLevel_zero]

/-- The directions for which the moved coordinates stay in the open square. -/
def moveSet (q : ℝ × ℝ) : Set E3 :=
  {v | q.1 + v 0 ∈ Ioo (0 : ℝ) 1 ∧ q.2 + v 1 ∈ Ioo (0 : ℝ) 1}

theorem isOpen_moveSet (q : ℝ × ℝ) : IsOpen (moveSet q) :=
  (isOpen_Ioo.preimage (continuous_const.add (PiLp.continuous_apply 2 _ 0))).inter
    (isOpen_Ioo.preimage (continuous_const.add (PiLp.continuous_apply 2 _ 1)))

theorem mem_box_of_mem_moveSet {q : ℝ × ℝ} {v : E3} (hv : v ∈ moveSet q) :
    (q.1 + v 0, q.2 + v 1) ∈ box :=
  mk_mem_prod (Ioo_subset_Icc_self hv.1) (Ioo_subset_Icc_self hv.2)

theorem movedWeights_pos {q : ℝ × ℝ} {v : E3} (hv : v ∈ moveSet q) (k : Fin 4) :
    0 < movedWeights q v k := by
  refine lt_of_lt_of_le ?_ (antitone_weights (collarLevel_mem' _) (mem_box_of_mem_moveSet hv)
    (Fin.le_last k))
  show 0 < weights _ _ 3
  rw [weights_three]
  exact div_pos (mul_pos (by linarith [(collarLevel_mem' (v 2)).2]) hv.2.1) two_pos

theorem injOn_movedWeights (q : ℝ × ℝ) : InjOn (movedWeights q) (moveSet q) := by
  intro v hv w hw h
  have hc : collarLevel (v 2) = collarLevel (w 2) := by
    have e := congrArg₂ (· + ·) (congrFun h 0) (congrFun h 1)
    simp only [movedWeights, weights_zero, weights_one] at e
    linarith
  have hcd : coords (movedWeights q v) = coords (movedWeights q w) := congrArg coords h
  rw [movedWeights, movedWeights, coords_weights (collarLevel_mem' _) (mem_box_of_mem_moveSet hv),
    coords_weights (collarLevel_mem' _) (mem_box_of_mem_moveSet hw), Prod.mk.injEq] at hcd
  ext i
  fin_cases i
  · exact add_left_cancel hcd.1
  · exact add_left_cancel hcd.2
  · exact strictMono_collarLevel.injective hc

/-- The coefficients of the derivatives of the moved weights at the origin. -/
def weightsDeriv (q : ℝ × ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![![halfWidth (3 / 4) q.2, q.1 / 8, (1 / 2 + q.1 * (3 / 2 - q.2 / 2)) / 12],
    ![-halfWidth (3 / 4) q.2, -(q.1 / 8), (1 / 2 - q.1 * (3 / 2 - q.2 / 2)) / 12],
    ![0, -(1 / 8), -((1 - q.2 / 2) / 12)],
    ![0, 1 / 8, -(q.2 / 2 / 12)]]

theorem hasFDerivAt_movedWeights (q : ℝ × ℝ) (k : Fin 4) :
    HasFDerivAt (fun v ↦ movedWeights q v k)
      (∑ i, weightsDeriv q k i • EuclideanSpace.proj (𝕜 := ℝ) i) (0 : E3) := by
  have hp : ∀ i : Fin 3, HasFDerivAt (fun v : E3 ↦ v i) (EuclideanSpace.proj (𝕜 := ℝ) i) 0 :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hc : HasFDerivAt (fun v : E3 ↦ collarLevel (v 2))
      ((1 / 12 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) 2) (0 : E3) := by
    have h1 : HasDerivAt collarLevel (1 / 12) ((fun v : E3 ↦ v 2) 0) := hasDerivAt_collarLevel_zero
    have := h1.comp_hasFDerivAt (0 : E3) (hp 2)
    exact this
  have hb := (hp 1).const_add q.2
  have hh := (hc.mul_const (1 / 2)).sub ((hc.const_sub 1).mul ((hb.mul_const (1 / 2)).const_sub 1))
  have hah := ((hp 0).const_add q.1).mul hh
  fin_cases k
  · refine (((hc.mul_const (1 / 2)).add hah).congr_fderiv ?_).congr_of_eventuallyEq ?_
    · ext x
      simp [weightsDeriv, halfWidth, collarLevel_zero, Fin.sum_univ_three]
      ring
    · exact Eventually.of_forall fun v ↦ by
        simp [movedWeights, halfWidth]
        ring
  · refine (((hc.mul_const (1 / 2)).sub hah).congr_fderiv ?_).congr_of_eventuallyEq ?_
    · ext x
      simp [weightsDeriv, halfWidth, collarLevel_zero, Fin.sum_univ_three]
      ring
    · exact Eventually.of_forall fun v ↦ by
        simp [movedWeights, halfWidth]
        ring
  · refine (((hc.const_sub 1).mul ((hb.mul_const (1 / 2)).const_sub 1)).congr_fderiv
      ?_).congr_of_eventuallyEq ?_
    · ext x
      simp [weightsDeriv, collarLevel_zero, Fin.sum_univ_three]
      ring
    · exact Eventually.of_forall fun v ↦ by
        simp [movedWeights, -mul_eq_mul_left_iff]
        ring
  · refine (((hc.const_sub 1).mul (hb.mul_const (1 / 2))).congr_fderiv ?_).congr_of_eventuallyEq ?_
    · ext x
      simp [weightsDeriv, collarLevel_zero, Fin.sum_univ_three]
      ring
    · exact Eventually.of_forall fun v ↦ by
        simp [movedWeights]
        ring

/-- The Jacobian of the logarithmic ratios of the moved weights, in the order of the places. -/
def ratioJacobian (q : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun j i ↦ weightsDeriv q j.succ i / weights (3 / 4) q j.succ -
    weightsDeriv q 0 i / weights (3 / 4) q 0

theorem det_ratios_mul (a : Fin 4 → Fin 3 → ℝ) {w : Fin 4 → ℝ} (hw : ∀ k, w k ≠ 0) :
    (Matrix.of fun j i ↦ a j.succ i / w j.succ - a 0 i / w 0).det *
        (w 0 * w 1 * w 2 * w 3) =
      w 0 * (Matrix.of ![a 1, a 2, a 3]).det - w 1 * (Matrix.of ![a 0, a 2, a 3]).det +
        w 2 * (Matrix.of ![a 0, a 1, a 3]).det - w 3 * (Matrix.of ![a 0, a 1, a 2]).det := by
  simp [Matrix.det_fin_three]
  field_simp [hw 0, hw 1, hw 2, hw 3]
  ring

theorem det_ratioJacobian_neg {q : ℝ × ℝ} (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    (ratioJacobian q).det < 0 := by
  obtain ⟨hx, hy⟩ := mem_prod.1 hq
  have hpos : ∀ k, 0 < weights (3 / 4) q k := fun k ↦ by
    have := movedWeights_pos (q := q) (v := (0 : E3)) (by simpa [moveSet] using ⟨hx, hy⟩) k
    rwa [movedWeights_zero] at this
  have hh := halfWidth_pos three_quarters_mem (Ioo_subset_Icc_self hy)
  have e : (ratioJacobian q).det * (weights (3 / 4) q 0 * weights (3 / 4) q 1 *
      weights (3 / 4) q 2 * weights (3 / 4) q 3) = -(halfWidth (3 / 4) q.2 / 96) := by
    rw [ratioJacobian, det_ratios_mul (weightsDeriv q) (fun k ↦ (hpos k).ne')]
    simp [Matrix.det_fin_three, weightsDeriv, halfWidth]
    ring
  have hp := mul_pos (mul_pos (mul_pos (hpos 0) (hpos 1)) (hpos 2)) (hpos 3)
  by_contra hle
  nlinarith [mul_nonneg (not_lt.1 hle) hp.le]

/-- The moved weights in the logarithmic coordinates of their tetrahedron. -/
def flagReading (π : Equiv.Perm (Fin 4)) (q : ℝ × ℝ) (v : E3) : E3 :=
  ChainMail.logRatio (movedWeights q v ∘ π.symm)

theorem exists_hasFDerivAt_flagReading (π : Equiv.Perm (Fin 4)) {q : ℝ × ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) :
    ∃ D : E3 →L[ℝ] E3, HasFDerivAt (flagReading π q) D 0 ∧
      0 < -((Equiv.Perm.sign π : ℤ) : ℝ) * LinearMap.det D.toLinearMap := by
  set N := (relabelMatrix π).map (Int.cast : ℤ → ℝ) * ratioJacobian q
  let D : E3 →L[ℝ] E3 := LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin N)
  refine ⟨D, ?_, ?_⟩
  · rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
    intro j
    rw [hasFDerivWithinAt_univ]
    have hl : ∀ k, HasFDerivAt (fun v ↦ Real.log (movedWeights q v k))
        ((weights (3 / 4) q k)⁻¹ • ∑ i, weightsDeriv q k i • EuclideanSpace.proj (𝕜 := ℝ) i)
        (0 : E3) := fun k ↦ by
      have hne : movedWeights q 0 k ≠ 0 :=
        (movedWeights_pos (by simpa [moveSet] using mem_prod.1 hq) k).ne'
      have := (hasFDerivAt_movedWeights q k).log hne
      rwa [movedWeights_zero] at this
    refine ((hl (π.symm j.succ)).sub (hl (π.symm 0))).congr_fderiv ?_
    ext x
    have hN : ∀ i, N j i =
        weightsDeriv q (π.symm j.succ) i / weights (3 / 4) q (π.symm j.succ) -
          weightsDeriv q (π.symm 0) i / weights (3 / 4) q (π.symm 0) := fun i ↦ by
      set g := fun a ↦ weightsDeriv q a i / weights (3 / 4) q a
      show N j i = g (π.symm j.succ) - g (π.symm 0)
      simp only [N, Matrix.mul_apply]
      have e1 := sum_ite_succ_mul_sub g (π.symm j.succ)
      have e2 := sum_ite_succ_mul_sub g (π.symm 0)
      rw [show g (π.symm j.succ) - g (π.symm 0) =
        (g (π.symm j.succ) - g 0) - (g (π.symm 0) - g 0) by ring, ← e1, ← e2,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [relabelMatrix, ratioJacobian, g, sub_mul]
    simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hN]
    ring
  · have hdet : LinearMap.det D.toLinearMap = N.det := by
      simp [D, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
    rw [hdet, Matrix.det_mul, show ((relabelMatrix π).map (Int.cast : ℤ → ℝ)).det =
      ((relabelMatrix π).det : ℝ) from (Int.cast_det _).symm, det_relabelMatrix]
    have hs : ((Equiv.Perm.sign π : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e <;> simp [e]
    rw [← mul_assoc, neg_mul, hs]
    linarith [det_ratioJacobian_neg hq]

theorem continuousOn_flagReading (π : Equiv.Perm (Fin 4)) (q : ℝ × ℝ) :
    ContinuousOn (flagReading π q) (moveSet q) := by
  have hl : ∀ k, ContinuousOn (fun v ↦ Real.log (movedWeights q v k)) (moveSet q) := fun k ↦
    ((continuous_apply k).comp (continuous_movedWeights q)).continuousOn.log
      fun v hv ↦ (movedWeights_pos hv k).ne'
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn
    (continuousOn_pi.2 fun j ↦ (hl _).sub (hl _))

theorem expPoint_flagReading (π : Equiv.Perm (Fin 4)) {q : ℝ × ℝ} {v : E3} (hv : v ∈ moveSet q) :
    ⇑(ChainMail.expPoint (flagReading π q v)) = movedWeights q v ∘ π.symm := by
  let w : stdSimplex ℝ (Fin 4) := ⟨movedWeights q v ∘ π.symm,
    fun k ↦ (movedWeights_pos hv _).le, (π.symm.sum_comp _).trans sum_weights⟩
  exact congrArg DFunLike.coe (ChainMail.expPoint_logRatio (w := w)
    fun k ↦ movedWeights_pos hv _)

theorem injOn_flagReading (π : Equiv.Perm (Fin 4)) (q : ℝ × ℝ) :
    InjOn (flagReading π q) (moveSet q) := fun v hv w hw h ↦ by
  refine injOn_movedWeights q hv hw (π.symm.surjective.injective_comp_right ?_)
  show movedWeights q v ∘ π.symm = movedWeights q w ∘ π.symm
  rw [← expPoint_flagReading π hv, ← expPoint_flagReading π hw, h]

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [ConnectedSpace M] {o : ManifoldOrientation (𝓡 3) M}
  {f : geometricRealization T.toAbstractSimplicialComplex ≃ₜ M}

/-- In an oriented triangulation the coordinates of a quarter of a flag of sign `-1` and the
height give a positive parametrisation near an inner point of the quarter. -/
theorem isTopologicallyOrientationPreservingAt_flag
    (hT : T.IsOrientedTriangulation f o) {F : Flag T} (hF : flagSign F = -1) {q : ℝ × ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) {G : E3 → M}
    (hG : ∀ᶠ v in 𝓝 (0 : E3), (f.symm (G v)).1 =
      place F (weights (collarLevel (v 2)) (q.1 + v 0, q.2 + v 1))) :
    IsTopologicallyOrientationPreservingAt (standardOrientation 3) o G 0 := by
  set d := fun z ↦ f (F.1.toRealization (ChainMail.expPoint z))
  have h0 : (0 : E3) ∈ moveSet q := by simpa [moveSet] using mem_prod.1 hq
  have heq : (d ∘ flagReading F.2 q) =ᶠ[𝓝 0] G := by
    filter_upwards [hG, (isOpen_moveSet q).mem_nhds h0] with v hv hvm
    rw [← f.apply_symm_apply (G v)]
    refine congrArg f (Subtype.ext ?_)
    rw [hv]
    exact (place_eq_toRealization F _ (expPoint_flagReading F.2 hvm)).symm
  refine IsTopologicallyOrientationPreservingAt.congr heq ?_
  obtain ⟨D, hD, hdet⟩ := exists_hasFDerivAt_flagReading F.2 hq
  have hne : LinearMap.det D.toLinearMap ≠ 0 := fun e ↦ by simp [e] at hdet
  have hbij : Bijective D.toLinearMap := (LinearMap.equivOfDetNeZero _ hne).bijective
  have hde := ChainMail.isOpenEmbedding_tetrahedron (h := f) F.1
  have hsgn : Equiv.Perm.sign F.2 = -T.sign F.1 := by
    rw [← one_mul (Equiv.Perm.sign F.2), ← Int.units_mul_self (T.sign F.1), mul_assoc]
    rw [flagSign] at hF
    rw [hF, mul_neg_one]
  have key : ∀ o' : ManifoldOrientation (𝓡 3) E3,
      IsTopologicallyOrientationPreserving o' o d →
      PreservesOrientation D.toLinearMap (euclideanOrientation 3)
        (o'.orient (flagReading F.2 q 0)) →
      IsTopologicallyOrientationPreservingAt (standardOrientation 3) o
        (d ∘ flagReading F.2 q) 0 := fun o' hd hP ↦ by
    have hr : IsTopologicallyOrientationPreservingAt (standardOrientation 3) o'
        (flagReading F.2 q) 0 := by
      refine isTopologicallyOrientationPreservingAt_of_preservesOrientation (isOpen_moveSet q) h0
        (continuousOn_flagReading _ q) (injOn_flagReading _ q) hD.hasMFDerivAt.mdifferentiableAt ?_
      rwa [differential, hD.hasMFDerivAt.mfderiv]
    exact (isTopologicallyOrientationPreservingAt_comp_iff (isOpen_moveSet q) h0
      (continuousOn_flagReading _ q) (injOn_flagReading _ q) isOpen_univ (mem_univ _)
      hde.continuous.continuousOn hde.injective.injOn hr).2 (hd.at _)
  obtain ⟨hplus, hminus⟩ :=
    ChainMail.isTopologicallyOrientationPreserving_tetrahedron (h := f) hT F.1
  rcases Int.units_eq_one_or (T.sign F.1) with e | e
  · refine key _ (hplus e) ((preservesOrientation_self_iff_det_pos _ _).2 ?_)
    simpa [hsgn, e] using hdet
  · refine key _ (hminus e) ?_
    rcases preservesOrientation_or_neg hbij (euclideanOrientation 3) (euclideanOrientation 3)
      with h | h
    · have h1 := (preservesOrientation_self_iff_det_pos _ _).1 h
      simp [hsgn, e] at hdet
      linarith
    · exact h

/-- The same with the quarter carried along the collar of the middle level. -/
theorem isTopologicallyOrientationPreservingAt_collar
    (hT : T.IsOrientedTriangulation f o) {F : Flag T} (hF : flagSign F = -1) {q : ℝ × ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) {G : E3 → M}
    (hG : ∀ᶠ v in 𝓝 (0 : E3), ∀ h : (q.1 + v 0, q.2 + v 1) ∈ box,
      G v = f (collar T (surfacePoint F ⟨_, h⟩, v 2))) :
    IsTopologicallyOrientationPreservingAt (standardOrientation 3) o G 0 := by
  refine isTopologicallyOrientationPreservingAt_flag hT hF hq ?_
  filter_upwards [hG, (isOpen_moveSet q).mem_nhds
    (show (0 : E3) ∈ moveSet q by simpa [moveSet] using mem_prod.1 hq)] with v hv hvm
  rw [hv (mem_box_of_mem_moveSet hvm), f.symm_apply_apply, collar_surfacePoint]

end Canon.Kuperberg.TriangulationDiagram

end
