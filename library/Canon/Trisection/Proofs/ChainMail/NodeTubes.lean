/-
The tubes of a node about the circles of given boxes, in the orientation of the level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Exists
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Presentation.HollowLevel

/-!
# Tubes of given boxes

The boxes at the zeros of index two may be given: narrowed enough, they are the boxes of a node.
A map of the solid torus into a copy of the level which runs along the crossings of the sides of a
box is positive near its core if the frame of the box is negative, as the field is minus the
contracting coordinate, and its framed core is the band of the tube.

## Main results

* `HandleCalculus.ChainMail.exists_boxNode`: a node with the tubes of given boxes;
* `HandleCalculus.ChainMail.core_of_boxTube`: the orientation and the band of such a tube.
-/

open Set Filter Function Topology Module
open scoped Manifold ContDiff
open Canon Canon.FlowHandle HandleCalculus.Cerf

noncomputable section

namespace HandleCalculus.ChainMail

/-- The model of three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The model of four-space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

section Node

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}

/-- **The node of given boxes.** Disjoint boxes at the zeros of index two, narrowed enough, give a
node on a cut with the zeros of index at most one below it. -/
theorem exists_boxNode (hX : IsPseudoGradient f X) (hf : IsMorseFunction (𝓡 4) f)
    (hφ : IsFlowOf φ X) (hlin : ∀ p, X p = 0 → ∃ i, IsLinearZero X p i) {h : M → ℝ}
    (hh : IsFlowCut X h) (hneg : ∀ p i, IsLinearZero X p i → (h p < 0 ↔ i ≤ 1))
    (hno : ∀ x p q i, IsLinearZero X p i → 2 ≤ i → IsLinearZero X q 2 →
      Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) → x = q)
    {ι : Type*} [Fintype ι] {box : ι → ℂ × ℂ → M} (hbox : ∀ i, IsFlowBox φ (box i))
    (hdis : Pairwise fun i j => Disjoint (box i '' boxDomain) (box j '' boxDomain))
    (hcen : ∀ p, IsLinearZero X p 2 ↔ ∃ i, box i 0 = p) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀, ∃ (N : Node M) (e : ι ≃ Fin N.count), N.cut = h ∧
      IsFieldNode X φ N ∧ IsNodeOf f N ∧ N.IsRegular ∧
      ∀ i s w, N.tube (e i) (s, w) =
        crossPoint φ h (box i ((Circle.exp s : ℂ), δ • squash w)) := by
  let e := Fintype.equivFin ι
  set c : Fin (Fintype.card ι) → ℂ × ℂ → M := fun k => box (e.symm k)
  have hdc : Pairwise fun i j => Disjoint (c i '' boxDomain) (c j '' boxDomain) := fun i j hij =>
    hdis fun hh' => hij (e.symm.injective hh')
  have hc2 : ∀ k, IsLinearZero X (c k 0) 2 := fun k => (hcen _).2 ⟨e.symm k, rfl⟩
  obtain ⟨δ₀, hδ₀, hδ₁, hcr, honce⟩ := exists_good_scale hh hφ (fun k => hbox (e.symm k)) hdc
    fun k u hu => box_core_crossed hX hf hφ hlin hh hneg hno (hbox (e.symm k)) (hc2 k) hu
  refine ⟨δ₀, hδ₀, fun δ hδ => ?_⟩
  set c' : Fin (Fintype.card ι) → ℂ × ℂ → M := fun k p => c k (p.1, δ • p.2)
  have hlt : ∀ q : ℂ × ℂ, ‖q.2‖ < 1 → ‖δ • q.2‖ < δ₀ := fun q hq => by
    rw [norm_smul, Real.norm_of_nonneg hδ.1.le]
    exact (mul_lt_of_lt_one_right hδ.1 hq).trans_le hδ.2
  have hc' : ∀ k, IsFlowBox φ (c' k) := fun k =>
    isFlowBox_scale (hbox (e.symm k)) hδ.1 (hδ.2.trans hδ₁)
  have hs : ∀ k, IsCrossedSide φ h (c' k) := fun k q h1 h2 =>
    hcr k (q.1, δ • q.2) h1 (hlt q h2)
  have htubes := isTubeSystem_sideTube hh hφ hc' hs fun i j q q' h1 h2 h1' h2' t ht => by
    obtain ⟨hij, ee⟩ := honce i j (q.1, δ • q.2) (q'.1, δ • q'.2) h1 (hlt q h2)
      h1' (hlt q' h2') t ht
    simp only [Prod.mk.injEq] at ee
    exact ⟨hij, Prod.ext ee.1 (smul_right_injective ℂ hδ.1.ne' ee.2)⟩
  have hN : IsFieldNode X φ
      (⟨h, Fintype.card ι, fun k => sideTube φ h (c' k)⟩ : Node M) := by
    refine ⟨hX.contMDiff_field, hφ, hlin, hh, hneg, hno, htubes, c', hc', fun i j hij => ?_,
      fun p => (hcen p).trans ?_, fun i s w => ⟨_, rfl⟩⟩
    · refine (hdc hij).mono ?_ ?_ <;>
      · rintro _ ⟨q, hq, rfl⟩
        refine mem_image_of_mem (c _) ⟨hq.1, ?_⟩
        show ‖δ • q.2‖ < 2
        rw [norm_smul, Real.norm_of_nonneg hδ.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hδ.2.trans hδ₁)).trans_lt hq.2
    · simp only [c', c, Prod.fst_zero, Prod.snd_zero, smul_zero, Prod.mk_zero_zero]
      exact e.symm.surjective.exists
  refine ⟨_, e, rfl, hN, ⟨X, φ, hX, hN⟩, hN.isRegular, fun i s w => ?_⟩
  show sideTube φ h (c' (e i)) (s, w) = _
  simp only [sideTube, boxSide, c', c, e.symm_apply_apply]

end Node

/-! ### The sign of a tube -/

/-- The real coordinates of two planes. -/
private def planeEquiv : (ℂ × ℂ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun p := ![p.1.re, p.1.im, p.2.re, p.2.im]
  invFun v := (⟨v 0, v 1⟩, ⟨v 2, v 3⟩)
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' a p := by ext i; fin_cases i <;> simp
  left_inv p := by simp
  right_inv v := by ext i; fin_cases i <;> rfl

/-- The real basis of two planes. -/
private def planeBasis : Basis (Fin 4) ℝ (ℂ × ℂ) := Basis.ofEquivFun planeEquiv

private theorem det_planeBasis (w : Fin 4 → ℂ × ℂ) :
    planeBasis.det w = (Matrix.of fun i j => planeEquiv (w j) i).det := by
  rw [Basis.det_apply]
  congr 1

/-- The three vectors which give the solid torus its orientation. -/
private def torusFrame : Fin 3 → ℝ × ℂ := ![(1, 0), (0, 1), (0, Complex.I)]

/-- The differential of the squashing at the centre is the identity. -/
private theorem hasFDerivAt_squash_zero : HasFDerivAt squash (ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hc : DifferentiableAt ℝ (fun w : ℂ => (√(1 + ‖w‖ ^ 2))⁻¹) 0 :=
    (((differentiableAt_const (1 : ℝ)).add (differentiableAt_id.norm_sq ℝ)).sqrt
      (by simp)).inv (by simp)
  refine (hc.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))).congr_fderiv ?_
  ext v
  simp

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}

/-- Frames of negative determinant go to positive ones by a box whose frame is negative, all over
its orbits. -/
private theorem isPositiveFrame_boxExtend (o : Manifold.Orientation (𝓡 4) M) (hφ : IsFlowOf φ X)
    {c : ℂ × ℂ → M} (hc : IsFlowBox φ c)
    (hframe : ¬IsPositiveFrame (o.toFun (c 0)) fun k =>
      differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) c 0
        (![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)]
          (Fin.cast finrank_euclideanSpace_fin k)))
    {p : ℂ × ℂ} (hp : p ∈ boxOrbits) {w : Fin 4 → ℂ × ℂ} (hw : planeBasis.det w < 0) :
    IsPositiveFrame (o.toFun (boxExtend φ c p)) fun k =>
      differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (boxExtend φ c) p
        (w (Fin.cast finrank_euclideanSpace_fin k)) := by
  have : IsManifold (𝓡 4) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hk : finrank ℝ (ℂ × ℂ) = 4 := by
    simp [finrank_eq_card_basis planeBasis]
  set b := planeBasis.reindex (finCongr hk.symm)
  have hdet : ∀ v : Fin 4 → ℂ × ℂ, b.det (fun k => v (Fin.cast hk k)) = planeBasis.det v := by
    intro v
    rw [Basis.det_reindex]
    congr 1
  set σ := ManifoldOrientation.ofVectorSpace b.orientation
  set g := boxExtend φ c
  have h0 : (0 : ℂ × ℂ) ∈ boxOrbits := by simp [boxOrbits]
  have h0' : (0 : ℂ × ℂ) ∈ boxDomain := by simp [boxDomain]
  have hgc : c =ᶠ[𝓝 0] g := by
    filter_upwards [(isOpen_boxOrbits.inter isOpen_boxDomain).mem_nhds ⟨h0, h0'⟩] with z hz
    exact (hc.boxExtend_of_mem hφ hz.1 hz.2).symm
  have hbij : ∀ z ∈ (boxOrbits : Set (ℂ × ℂ)), Bijective (differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) g z) :=
    fun z hz => bijective_differential (hc.isLocalDiffeomorphAt_boxExtend hφ hz) (by simp)
  have hneg0 : PreservesOrientationAt (-σ) o.toOther g 0 := by
    refine preservesOrientationAt_neg_left_iff.2
      ((preservesOrientationAt_or_neg (hbij 0 h0)).resolve_left fun hpos => hframe ?_)
    obtain ⟨hd, hiff⟩ := hpos.congr hgc
    have hpf := (hiff fun k =>
        (![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)] : Fin 4 → ℂ × ℂ) (Fin.cast hk k)).1 (by
      show IsPositiveFrame b.orientation _
      rw [Basis.isPositiveFrame_orientation, hdet, det_planeBasis]
      simp [planeEquiv, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove])
    exact hpf
  have hstar : StarConvex ℝ (0 : ℂ × ℂ) boxOrbits := by
    intro z hz a t ha ht hat
    show ‖(a • (0 : ℂ × ℂ) + t • z).1‖ * ‖(a • (0 : ℂ × ℂ) + t • z).2‖ < 1
    have hz' : ‖z.1‖ * ‖z.2‖ < 1 := hz
    simp only [smul_zero, zero_add, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg ht]
    nlinarith [mul_le_of_le_one_left (mul_nonneg (norm_nonneg z.1) (norm_nonneg z.2))
      (mul_le_one₀ (show t ≤ 1 by linarith) ht (by linarith : t ≤ 1))]
  have hsp := (hstar.isPathConnected h0).isConnected.isPreconnected
  obtain ⟨hd, hiff⟩ := hneg0.of_isPreconnected hsp
    (fun z hz => (hc.isLocalDiffeomorphAt_boxExtend hφ hz).contMDiffAt.of_le (by simp)) hbij h0 hp
  refine (hiff fun k => w (Fin.cast hk k)).1 ?_
  show IsPositiveFrame (-b.orientation) _
  rw [Basis.orientation, isPositiveFrame_neg_rayOfNeZero, hdet]
  exact hw

/-- **The tube of a box in a copy of the level.** Along the crossings of the sides of a box with
negative frame a map of the solid torus is positive near the core, and its framed core is the
band of the tube. -/
theorem core_of_boxTube {o : Manifold.Orientation (𝓡 4) M} {N : Node M}
    (hN : IsFieldNode X φ N) {Y : ClosedOrientedManifold 3} {j : Y.carrier → M}
    (hj : IsLevelCopy N o Y j) {i : Fin N.count} {c : ℂ × ℂ → M} (hc : IsFlowBox φ c) {δ : ℝ}
    (hδ : 0 < δ)
    (htube : ∀ s w, N.tube i (s, w) =
      crossPoint φ N.cut (c ((Circle.exp s : ℂ), δ • squash w)))
    (hframe : ¬IsPositiveFrame (o.toFun (c 0)) fun k =>
      differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) c 0
        (![(1, 0), (Complex.I, 0), (0, 1), (0, Complex.I)]
          (Fin.cast finrank_euclideanSpace_fin k)))
    {τ : Circle × ℂ → Y.carrier} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hτ : ∀ (θ : Circle) (w : ℂ), ‖w‖ < r₀ →
      j (τ (θ, w)) = crossPoint φ N.cut (c ((θ : ℂ), δ • w))) :
    (∃ r : ℝ, 0 < r ∧ ∀ q : ℝ × ℂ, ‖q.2‖ < r →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (τ ∘ Link.tubeCover) q ∧
        IsPositiveFrame (Y.orientation.orient (τ (Link.tubeCover q))) fun k =>
          differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ ∘ Link.tubeCover) q
            (![(1, 0), (0, 1), (0, Complex.I)] (Fin.cast finrank_euclideanSpace_fin k))) ∧
      ∀ t, tangentMap (𝓡 3) (𝓡 4) j ⟨τ (Link.tubeCover (t, 0)),
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ ∘ Link.tubeCover) (t, 0) ((0 : ℝ), (1 : ℂ))⟩ =
        nodeBand N i t := by
  have hφ := hN.isFlow
  have hh := hN.isFlowCut
  set G : ℝ × ℂ → Y.carrier := τ ∘ Link.tubeCover
  set r := min r₀ (min 1 δ⁻¹)
  have hr0 : 0 < r := lt_min hr₀ (lt_min one_pos (inv_pos.2 hδ))
  set U : Set (ℝ × ℂ) := {q | ‖q.2‖ < r}
  have hU : IsOpen U := isOpen_lt continuous_snd.norm continuous_const
  set P : ℝ × ℂ → ℂ × ℂ := fun q => ((Circle.exp (2 * Real.pi * q.1) : ℂ), δ • q.2) with hP
  have hjG : ∀ q ∈ U, j (G q) = crossPoint φ N.cut (c (P q)) := fun q hq =>
    hτ _ _ (lt_of_lt_of_le hq (min_le_left _ _))
  have hlt : ∀ q ∈ U, ‖q.2‖ < 1 := fun q hq =>
    lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_left _ _))
  have hPd : ∀ q ∈ U, P q ∈ boxDomain ∧ P q ∈ boxOrbits := fun q hq => by
    have h1 : ‖δ • q.2‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg hδ.le, ← mul_inv_cancel₀ hδ.ne']
      exact mul_lt_mul_of_pos_left
        (lt_of_lt_of_le hq ((min_le_right _ _).trans (min_le_right _ _))) hδ
    refine ⟨⟨by rw [Circle.norm_coe]; norm_num, h1.trans one_lt_two⟩, ?_⟩
    show ‖(P q).1‖ * ‖(P q).2‖ < 1
    rwa [Circle.norm_coe, one_mul]
  have hPc : ∀ q ∈ U, c (P q) ∈ IsFlowCut.crossed φ N.cut := fun q hq => by
    have hm := hN.isTubeSystem.mem i (2 * Real.pi * q.1, unsquash q.2)
    rw [htube, squash_unsquash (hlt q hq)] at hm
    exact (crossPoint_eq_of_flow_eq hh hφ rfl hm).1
  have hPs : ContDiff ℝ ∞ P := by
    refine ContDiff.prodMk ?_ (contDiff_snd.const_smul δ)
    simp only [Circle.coe_exp]
    exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul
      contDiff_const).cexp
  set T : ℝ × ℂ → ℝ := fun q => IsFlowCut.crossTime φ N.cut (c (P q))
  have hTs : ∀ q ∈ U, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ T q := fun q hq =>
    (hh.contMDiffAt_crossTime hφ (hPc q hq)).2.comp (f := fun z => c (P z)) q
      ((hc.isLocalDiffeomorphAt _ (hPd q hq).1).contMDiffAt.comp q hPs.contMDiff.contMDiffAt)
  set L : ℝ × ℂ → ℂ × ℂ := fun q => boxFlow (-T q) (P q) with hL
  set g := boxExtend φ c with hg
  have hLm : ∀ q ∈ U, L q ∈ boxOrbits := fun q hq => boxFlow_mem_boxOrbits (hPd q hq).2 _
  have hjL : ∀ q ∈ U, j (G q) = g (L q) := fun q hq => by
    rw [hjG q hq, hg, hL, ← hc.flow_boxExtend hφ (hPd q hq).2,
      hc.boxExtend_of_mem hφ (hPd q hq).2 (hPd q hq).1]
    rfl
  have : Nonempty Y.carrier := ⟨G 0⟩
  have hGs : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ G U := by
    refine (hj.contMDiffOn_invFun hN.isRegular
      (f := fun q => crossPoint φ N.cut (c (P q))) (s := U) (fun q hq => ?_)
      fun q hq => apply_crossPoint (hPc q hq)).congr fun q hq => ?_
    · exact ((contMDiffAt_crossPoint hh hφ (hPc q hq)).comp q
        ((hc.isLocalDiffeomorphAt _ (hPd q hq).1).contMDiffAt.comp q
          hPs.contMDiff.contMDiffAt)).contMDiffWithinAt
    · rw [comp_apply, ← hjG q hq, leftInverse_invFun hj.2.1.injective]
  have key : ∀ q ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ G q ∧
      IsPositiveFrame (Y.orientation.orient (G q)) fun k =>
        differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) G q
          (torusFrame (Fin.cast finrank_euclideanSpace_fin k)) := by
    intro q hq
    have hgd := (hc.isLocalDiffeomorphAt_boxExtend hφ (hLm q hq)).mdifferentiableAt (by simp)
    -- the derivative of the coordinates
    have hTd : HasFDerivAt T (fderiv ℝ T q) q :=
      ((contMDiffAt_iff_contDiffAt.1 (hTs q hq)).differentiableAt (by simp)).hasFDerivAt
    set dT := fderiv ℝ T q
    set Z : ℂ := (Circle.exp (2 * Real.pi * q.1) : ℂ) with hZ
    have hZd : HasFDerivAt (fun z : ℝ × ℂ => (Circle.exp (2 * Real.pi * z.1) : ℂ))
        ((2 * Real.pi) • (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (Z * Complex.I)) q := by
      simp only [Circle.coe_exp]
      refine (((Complex.ofRealCLM.hasFDerivAt.comp q
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_mul (2 * Real.pi))).mul_const
          Complex.I).cexp).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v => ?_
      simp [hZ, Circle.coe_exp]
      ring
    have hLd : HasFDerivAt L
        ((Real.exp (T q) • ((2 * Real.pi) • (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight
              (Z * Complex.I)) + (Real.exp (T q) • dT).smulRight Z).prod
          (Real.exp (-T q) • (δ • ContinuousLinearMap.snd ℝ ℝ ℂ) +
            (Real.exp (-T q) • -dT).smulRight (δ • q.2))) q := by
      simp only [hL, hP, boxFlow_apply, neg_neg]
      exact ((hTd.exp.smul hZd)).prodMk
        (hTd.neg.exp.smul ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_smul δ))
    set dL := fderiv ℝ L q
    have hdL : ∀ v : ℝ × ℂ, dL v =
        (Real.exp (T q) • ((2 * Real.pi * v.1) • (Z * Complex.I)) +
            (Real.exp (T q) * dT v) • Z,
          Real.exp (-T q) • (δ • v.2) + (Real.exp (-T q) * -dT v) • (δ • q.2)) := fun v => by
      simp [dL, hLd.fderiv, smul_smul, mul_assoc]
    -- the field at the crossing
    set w0 : ℂ × ℂ := (-(Real.exp (T q) • Z), Real.exp (-T q) • (δ • q.2)) with hw0
    have hfield : differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) g (L q) w0 = X (j (G q)) := by
      have hcur : HasFDerivAt (fun t : ℝ => boxFlow t (L q))
          (ContinuousLinearMap.toSpanSingleton ℝ w0) 0 := by
        simp only [boxFlow_apply]
        refine HasDerivAt.hasFDerivAt ?_
        refine (((hasDerivAt_neg (0 : ℝ)).exp.smul_const (L q).1).prodMk
          ((Real.hasDerivAt_exp 0).smul_const (L q).2)).congr_deriv ?_
        simp [hw0, hL, hP, hZ]
      have hgd' : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡 4) g (boxFlow 0 (L q)) := by
        simpa using hgd
      have h1 := (hgd'.hasMFDerivAt.comp (0 : ℝ) hcur.hasMFDerivAt).congr_of_eventuallyEq
        (f₁ := fun t => φ t (j (G q))) (.of_forall fun t => by
          rw [hjL q hq]; exact hc.flow_boxExtend hφ (hLm q hq) t)
      have h2 := hφ.isIntegralCurve (j (G q)) 0
      have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)
      have e0 : boxFlow 0 (L q) = L q := by simp
      have e1 : (fun y => X y) ((fun t => φ t (j (G q))) 0) = X (j (G q)) :=
        congrArg X (hφ.map_zero _)
      rw [e0] at h3
      exact (congrArg (differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) g (L q)) (one_smul ℝ w0).symm).trans
        (h3.trans ((one_smul ℝ _).trans e1))
    -- the circle and the disc
    have hGd := (hGs.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)
    have hside : ∀ v, differential (𝓡 3) (𝓡 4) j (G q)
        (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) G q v) =
          differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) g (L q) (dL v) := fun v => by
      have he : j ∘ G =ᶠ[𝓝 q] g ∘ L :=
        Filter.eventually_of_mem (hU.mem_nhds hq) hjL
      have h1 := he.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℂ)) (I' := 𝓡 4)
      rw [mfderiv_comp q (hj.1.mdifferentiableAt (by simp)) hGd,
        mfderiv_comp q hgd hLd.hasMFDerivAt.mdifferentiableAt, mfderiv_eq_fderiv] at h1
      exact DFunLike.congr_fun h1 v
    -- the frame in the box
    set w : Fin 4 → ℂ × ℂ := Matrix.vecCons w0 fun k => dL (torusFrame k)
    have hwd : planeBasis.det w < 0 := by
      have e : planeBasis.det w = -(2 * Real.pi) *
          (Real.exp (T q) * Real.exp (-T q) * δ) ^ 2 * (Z.re ^ 2 + Z.im ^ 2) := by
        rw [det_planeBasis]
        simp [w, hw0, hdL, torusFrame, planeEquiv, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
          Fin.succAbove, -Complex.real_smul, -Complex.ofReal_exp, Complex.smul_re, Complex.smul_im]
        ring
      have hn : Z.re ^ 2 + Z.im ^ 2 = 1 := by
        have := Circle.normSq_coe (Circle.exp (2 * Real.pi * q.1))
        rw [Complex.normSq_apply] at this
        rw [hZ]; linarith
      rw [e, hn, mul_one]
      exact mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) (by positivity)
    have hpos := isPositiveFrame_boxExtend o hφ hc hframe (hLm q hq) hwd
    rw [show boxExtend φ c (L q) = j (G q) from (hjL q hq).symm] at hpos
    set cv : Fin (finrank ℝ E4) → E4 := fun k =>
      differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) g (L q) (w (Fin.cast finrank_euclideanSpace_fin k))
    have hli : LinearIndependent ℝ cv := by
      obtain ⟨f, -, -, hf⟩ := hpos
      by_contra hd
      exact hf.ne' (f.map_linearDependent cv hd)
    set bc : Basis (Fin (finrank ℝ E4)) ℝ (TangentSpace (𝓡 4) (j (G q))) :=
      Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by simp)).ge
    obtain ⟨hrk, hor⟩ := hj.2.2.2.2
    have hsucc : ∀ k : Fin (finrank ℝ E3), cv (Fin.cast hrk k.succ) =
        differential (𝓡 3) (𝓡 4) j (G q) (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) G q
          (torusFrame (Fin.cast finrank_euclideanSpace_fin k))) := fun k => by
      have e : Fin.cast finrank_euclideanSpace_fin (Fin.cast hrk k.succ) =
          (Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) k).succ := Fin.ext rfl
      rw [hside]
      simp only [cv, e, w, Matrix.cons_val_succ]
    set u : Fin (finrank ℝ E3) → E3 := fun k => differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) G q
      (torusFrame (Fin.cast finrank_euclideanSpace_fin k))
    have hu : LinearIndependent ℝ u := by
      refine LinearIndependent.of_comp (differential (𝓡 3) (𝓡 4) j (G q)).toLinearMap ?_
      have h' := hli.comp _ ((Fin.cast_injective hrk).comp (Fin.succ_injective _))
      have e : (differential (𝓡 3) (𝓡 4) j (G q)).toLinearMap ∘ u =
          cv ∘ (Fin.cast hrk ∘ Fin.succ) := funext fun k => (hsucc k).symm
      rw [e]
      exact h'
    set bu : Basis (Fin (finrank ℝ E3)) ℝ (TangentSpace (𝓡 3) (G q)) :=
      Basis.mk hu (hu.span_eq_top_of_card_eq_finrank' (by simp)).ge
    have hbc : ∀ k, bc k = cv k := fun k => Basis.mk_apply hli _ k
    have hbu : ∀ k, bu k = u k := fun k => Basis.mk_apply hu _ k
    have hpc : IsPositiveFrame (o.toFun (j (G q))) bc := by
      rw [funext hbc]; exact hpos
    have hb := (hor (G q) bu bc (by
      have e : Fin.cast finrank_euclideanSpace_fin (Fin.cast hrk 0) = (0 : Fin 4) := Fin.ext rfl
      have hv : bc (Fin.cast hrk 0) = X (j (G q)) := by
        refine (hbc _).trans ?_
        simp only [cv, e, w, Matrix.cons_val_zero]
        exact hfield
      have hp' := hh.pos (j (G q)) (hj.2.2.1.subset (mem_range_self _))
      exact hp'.trans_eq (congrArg (differential (𝓡 4) 𝓘(ℝ, ℝ) N.cut (j (G q))) hv.symm)) fun k =>
      (hbc _).trans ((hsucc k).trans
        (congrArg (differential (𝓡 3) (𝓡 4) j (G q)) (hbu k).symm))).2
        ((isPositiveFrame_basis_iff _ bc).1 hpc).symm
    refine ⟨?_, ?_⟩
    · refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
        BoundarylessManifold.isInteriorPoint (hU.mem_nhds hq) hGs ?_
      have hrk' : finrank ℝ (ℝ × ℂ) = finrank ℝ E3 := by
        simp [Module.finrank_prod, Complex.finrank_real_complex]
      set D : (ℝ × ℂ) →ₗ[ℝ] E3 := (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) G q).toLinearMap
      have hsur : Surjective D := by
        rw [← LinearMap.range_eq_top, eq_top_iff,
          ← hu.span_eq_top_of_card_eq_finrank' (by simp), Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact LinearMap.mem_range_self D _
      exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrk').2 hsur, hsur⟩
    · have := (isPositiveFrame_basis_iff (Y.orientation.orient (G q)) bu).2 hb.symm
      exact (congrArg (IsPositiveFrame (Y.orientation.orient (G q))) (funext hbu)).mp this
  refine ⟨⟨r, hr0, fun q hq => key q hq⟩, fun t => ?_⟩
  have h0 : ((t, 0) : ℝ × ℂ) ∈ U := by simpa [U] using hr0
  set F : ℝ × ℂ → M := fun p => N.tube i (2 * Real.pi * p.1, p.2)
  have hFe : F =ᶠ[𝓝 (t, 0)] (j ∘ G) ∘ fun p : ℝ × ℂ => (p.1, squash p.2) := by
    have hev : ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), (p.1, squash p.2) ∈ U := by
      have hcont : Continuous fun p : ℝ × ℂ => (p.1, squash p.2) :=
        continuous_fst.prodMk (contDiff_squash.continuous.comp continuous_snd)
      exact hcont.continuousAt.eventually (hU.mem_nhds (by simpa using h0))
    filter_upwards [hev] with p hp
    rw [comp_apply, comp_apply, hjG _ hp]
    exact htube _ _
  have hGd := (hGs.contMDiffAt (hU.mem_nhds h0)).mdifferentiableAt (by simp)
  have hjd := hj.1.mdifferentiableAt (by simp) (x := G (t, 0))
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) F (t, 0) ((0 : ℝ), (1 : ℂ)) =
      mfderiv (𝓡 3) (𝓡 4) j (G (t, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) G (t, 0) ((0 : ℝ), (1 : ℂ))) := by
    have hs : HasFDerivAt (fun p : ℝ × ℂ => (p.1, squash p.2))
        (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (t, 0) := by
      refine ((hasFDerivAt_fst (𝕜 := ℝ)).prodMk
        ((hasFDerivAt_squash_zero.comp ((t, 0) : ℝ × ℂ)
          (hasFDerivAt_snd (𝕜 := ℝ))))).congr_fderiv ?_
      ext v <;> simp
    have hjG' : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 4) (j ∘ G)
        ((fun p : ℝ × ℂ => (p.1, squash p.2)) (t, 0)) := by
      simpa using hjd.comp _ hGd
    have h1 := ((hjG'.hasMFDerivAt.comp (f := fun p : ℝ × ℂ => (p.1, squash p.2)) (t, 0)
      hs.hasMFDerivAt).congr_of_eventuallyEq hFe).mfderiv
    refine (DFunLike.congr_fun h1 ((0 : ℝ), (1 : ℂ))).trans ?_
    show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) (j ∘ G) (t, squash 0) ((0 : ℝ), (1 : ℂ)) = _
    rw [squash_zero]
    exact DFunLike.congr_fun (mfderiv_comp (t, 0) hjd hGd) _
  have hband : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (N.tube i) (2 * Real.pi * t, 0)
      ((0 : ℝ), (1 : ℂ)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) F (t, 0) ((0 : ℝ), (1 : ℂ)) := by
    set m : ℝ × ℂ → ℝ × ℂ := fun p => (2 * Real.pi * p.1, p.2)
    have hm : HasFDerivAt m (((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, 0) :=
      ((hasFDerivAt_fst (𝕜 := ℝ)).const_mul _).prodMk (hasFDerivAt_snd (𝕜 := ℝ))
    have htd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 4) (N.tube i) (m (t, 0)) := by
      have h' := (hN.isTubeSystem.contMDiff i).mdifferentiableAt (by simp) (x := m (t, 0))
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact h'
    have h1 := (htd.hasMFDerivAt.comp (f := m) (t, 0) hm.hasMFDerivAt).mfderiv
    refine Eq.trans ?_ (DFunLike.congr_fun h1 ((0 : ℝ), (1 : ℂ))).symm
    show _ = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) (N.tube i) (2 * Real.pi * t, 0)
      (((2 * Real.pi) • (0 : ℝ)), (1 : ℂ))
    rw [smul_zero, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  have hbase : j (G (t, 0)) = N.tube i (2 * Real.pi * t, 0) := by
    rw [hjG _ h0, htube, squash_zero]
  unfold nodeBand
  rw [hband, hcomp, ← hbase]
  rfl

end HandleCalculus.ChainMail

end
