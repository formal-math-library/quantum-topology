import Canon.TangleGeneral.Higher.Proofs.Birth.AxisData
import Canon.TangleGeneral.Higher.Proofs.Birth.BirthFrame
import Canon.TangleGeneral.Higher.Proofs.Birth.FoldPlane
import Canon.TangleGeneral.Higher.Proofs.Birth.MarkValueSet

/-!
# The data at the inflection of a family

At each parameter of a family with charts of its members the plane and the form of the member at
the inflection of its axis, the slope of the value there and the velocity of the fold along the
axis, with a mark, are data at a point of a birth, natural in the family.

## Main definitions

* `TangleGeneral.Higher.foldBirthPoint p σ μ s`: **the data.**
* `TangleGeneral.Higher.timedSlope`, `IsFoldRestriction`: what the class gives along a frame.

## Main results

* `TangleGeneral.Higher.foldBirthPoint_map`: **naturality.**
* `TangleGeneral.Higher.exists_foldRestriction`: **what the class of the pairs gives there**, at
  every index up to the top.
* `TangleGeneral.Higher.exists_birthRestriction_foldBirthPoint`: **the restrictions below the top
  are those of a birth**; `isAllowed_foldBirthPoint`: so the fields are allowed aligned ones.
* `TangleGeneral.Higher.isSmooth_foldBirthPoint`: **the data are smooth.**
-/

open Set Filter Function Matrix Canon.Bordism HigherBord CobordismGeneral
open CobordismGeneral.Generation (Coord rowDir axisJet axisJet_hessian axisJet_cubic)
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {K : Fin (k + (n + 1)) → ℕ}

/-- **The data at the inflection** of the member at a parameter, with a mark. -/
def foldBirthPoint (p : Fin (n + 1)) (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l)
    (μ : ExtSimplex l → Mark k n) (s : ExtSimplex l) : BirthPoint k n where
  plane := LinearMap.toMatrix'
    (memberAxisPlane p (memberOverPoint σ.M s) (foldInflection σ s)).toLinearMap
  form := memberAxisForm p (memberOverPoint σ.M s) (foldInflection σ s)
  slope := deriv (fun Y ↦ foldValue σ (Y, s)) (foldInflection σ s)
  speed := deriv (fun Y ↦ horizontal k n (foldPoint σ (Y, s))) (foldInflection σ s)
  mark := μ s

/-- **The data pull back.** -/
theorem foldBirthPoint_map {p : Fin (n + 1)} {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}
    {σ' : PBordSimplex 0 (n + 1) (k + (n + 1)) K m} {f : Fin (m + 1) → Fin (l + 1)}
    (hM : σ'.M = Total.map f ⁻¹' σ.M)
    (hI : ∀ s, (σ'.I (Fin.last (k + n))).a 0 s =
      (σ.I (Fin.last (k + n))).a 0 (ExtSimplex.map f s))
    {μ : ExtSimplex l → Mark k n} {ν : ExtSimplex m → Mark k n} {s : ExtSimplex m}
    (hν : ν s = μ (ExtSimplex.map f s)) :
    foldBirthPoint p σ' ν s = foldBirthPoint p σ μ (ExtSimplex.map f s) := by
  have hmem : memberOverPoint σ'.M s = memberOverPoint σ.M (ExtSimplex.map f s) :=
    Set.ext fun y ↦ by simp [memberOverPoint, hM, Total.map, ExtSimplex.map]
  simp only [foldBirthPoint, hmem, foldInflection_map hM hI, foldValue_map hM hI,
    foldPoint_map hM, hν]

/-- The plane of an injective velocity is orthogonal. -/
theorem dotProduct_velocityPlane {E : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)} (hE : Injective E)
    (u w : Fin (k + n) → ℝ) : u ⬝ᵥ velocityPlane E w = velocityPlane E u ⬝ᵥ w := by
  have hadj : ∀ v y, E v ⬝ᵥ y = v ⬝ᵥ pairing E y := fun v y ↦ by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum, map_smul, sum_dotProduct, smul_dotProduct, smul_eq_mul]
    simp [pairing, dotProduct]
  have horth : ∀ v y, E v ⬝ᵥ velocityPlane E y = E v ⬝ᵥ y := fun v y ↦ by
    rw [hadj, hadj]
    refine congrArg _ (DFunLike.congr_fun (?_ : ((pairing E).comp E).comp
      ((Ring.inverse ((pairing E).comp E)).comp (pairing E)) = pairing E) y)
    rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def (pairing E ∘L E),
      Ring.mul_inverse_cancel _ (isUnit_pairing_comp hE)]
    rfl
  calc u ⬝ᵥ velocityPlane E w = velocityPlane E u ⬝ᵥ velocityPlane E w := by
        rw [dotProduct_comm u, dotProduct_comm _ (velocityPlane E w)]
        exact (horth _ u).symm
    _ = velocityPlane E u ⬝ᵥ w := horth _ w

variable {p : Fin (n + 1)} {ι : Type*} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l}

section Chart

variable {M : Set (Total 0 (k + (n + 1)) l)}
  {dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
  {sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ} (h : IsBirthChart p M dom φ F sh)
  {X : ℝ}
include h

/-- **The velocity on the axis is the horizontal one lifted along the slope.** -/
theorem IsBirthChart.sheetVelocity_eq_slopeLift {ax : Fin (k + n)} (hax : (ax : ℕ) + 1 = k + n)
    (hn : 1 ≤ n) {w : Fin (l + 1) → ℝ}
    (hx : (Pi.single p X, w) ∈ dom) (u : Fin (n + 1) → ℝ) :
    axisRead p φ X w u ax = u p ∧ sheetVelocity φ (Pi.single p X, w) u =
      slopeLift ax (deriv (axisRestriction (fun y ↦ F (y, w)) p) X) *ᵥ axisRead p φ X w u := by
  rw [h.sheetVelocity_eq_fderiv hx]
  set D := fderiv ℝ (fun y ↦ φ (y, w)) (Pi.single p X)
  have hp : D u ax.castSucc = u p := by
    rw [show (ax.castSucc : Fin (k + (n + 1))) = axisDir k n from
      Fin.ext (by simp [axisDir]; omega)]
    exact (h.fderiv_coord hx _ (fun y hy ↦ h.part_axisDir hn hy) u).trans
      (DFunLike.congr_fun (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (n + 1) ↦ ℝ) p).hasFDerivAt.fderiv u)
  refine ⟨hp, ?_⟩
  rw [slopeLift_mulVec]
  funext r
  induction r using Fin.lastCases with
  | last =>
    show fderiv ℝ (fun y ↦ φ (y, w)) (Pi.single p X) u (Fin.last (k + n)) = _
    rw [h.fderiv_coord hx _ (fun y hy ↦ h.last_eq _ hy), (h.isAxisFunction w).fderiv_single
      ((h.contDiff_height.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp))]
    rw [show axisRead p φ X w u ax = u p from hp, mul_comm]
    simp [horizontalIncl, lastUnit]
  | cast r =>
    simp only [horizontalIncl, lastUnit, Pi.add_apply, Pi.smul_apply]
    simp [Fin.castSucc_ne_last, axisRead, horizontal, D]

/-- The velocity of the fold along the axis is that of each chart of a part. -/
theorem IsBirthChart.deriv_foldPoint (hn : 1 ≤ n) (hc : HasMemberCharts σ p) (hM : M ⊆ σ.M)
    {s : ExtSimplex l} (hx : (Pi.single p X, s.1) ∈ dom) :
    deriv (fun Y ↦ horizontal k n (foldPoint σ (Y, s))) X =
      axisRead p φ X s.1 (Pi.single p 1) := by
  have hev : (fun Y ↦ horizontal k n (foldPoint σ (Y, s))) =ᶠ[𝓝 X]
      fun Y ↦ horizontal k n (φ (Pi.single p Y, s.1)) :=
    ((((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).prodMk
      (continuous_const (y := s.1))).continuousAt.eventually (h.isOpen.mem_nhds hx))).mono
        fun Y hY ↦ congrArg (horizontal k n) (h.foldPoint_single hn hc hM hY).2.1
  rw [hev.deriv_eq]
  exact (((horizontal k n).hasFDerivAt.comp _
    (((h.contDiffAt_slice hx).differentiableAt (by simp)).hasFDerivAt)).comp_hasDerivAt X
      (hasDerivAt_single p X)).deriv

end Chart

/-- **The slope condition of one matrix at a birth of the data of another**, over its rows and
axis: the two data differ in the slopes alone. -/
theorem isFoldSlope_slopeData_iff {i : ℕ} {g₀ g₁ : Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
    {J : CriticalData (n + 1) (FramedLabel (k + n) n)}
    {R B : Matrix (Fin (i + 1)) (Fin (n + 1)) ℝ} {v : Fin (n + 1) → ℝ}
    (hJ : (slopeData g₀ J).IsRegular)
    (h : IsAlignedBirthForm B v (slopeData g₀ J).hessianMatrix) (hB : IsUnit (B * Bᵀ).det)
    (hi : i ≤ n) (hn : 0 < n) (hv : rowProjection B *ᵥ v = v)
    (hc : 0 < (slopeData g₀ J).cubic v)
    (hlabel : ∀ a : Fin (i + 1),
      rowProjection B *ᵥ (slopeData g₀ J).label (a.castLE (Nat.succ_le_succ hi)) = B a)
    (hR : ∀ u a, (R *ᵥ u) a = (slopeData g₁ J).slope u (rowDir a)) :
    (slopeData g₁ J).IsFoldSlope i ↔
      (∀ u, u ≠ 0 → u ⬝ᵥ (slopeData g₀ J).hessianMatrix *ᵥ u ≤ 0 →
          (∀ a : Fin (i + 1), n + a < i + 1 → (B *ᵥ u) a = 0) → 0 < R *ᵥ u ⬝ᵥ B *ᵥ u) ∧
        0 < (R *ᵥ v) (Fin.last i) := by
  have eH : (slopeData g₁ J).hessian = (slopeData g₀ J).hessian := rfl
  have e : (slopeData g₁ J).hessianMatrix = (slopeData g₀ J).hessianMatrix := by
    rw [CriticalData.hessianMatrix, CriticalData.hessianMatrix, eH]
  have ec : (slopeData g₁ J).cubic = (slopeData g₀ J).cubic := rfl
  rw [← e] at h ⊢
  exact isFoldSlope_iff ⟨by rw [e, eH]; exact hJ.hessian_eq, by rw [e]; exact hJ.transpose_eq,
      by rw [ec]; exact hJ.cubic_smul⟩ h hB hi hn hv (by rw [ec]; exact hc) hlabel hR

/-- The rows with times of a matrix after the weights, the first time for a row without time. -/
def timedSlope (hn : 1 ≤ n) (i : ℕ) (D : BirthPoint k n)
    (G : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ :=
  (G * diagonal fun r : Fin (k + n) ↦ Real.exp (D.mark.2.2 r.castSucc / 2)).submatrix
    (fun a ↦ Fin.natAdd k ⟨n + a - (i + 1), by omega⟩) id

/-- Below the top it is the selection of the times. -/
theorem timedSlope_eq {i : ℕ} (hn : 1 ≤ n) (hi : i + 1 ≤ n) (D : BirthPoint k n)
    (G : Matrix (Fin (k + n)) (Fin (k + n)) ℝ) : timedSlope hn i D G =
      timedSelection hi * G * diagonal fun r : Fin (k + n) ↦
        Real.exp (D.mark.2.2 r.castSucc / 2) := by
  ext a r
  have hr : (Fin.natAdd k (⟨n + a - (i + 1), by omega⟩ : Fin n) : Fin (k + n)) =
      ⟨k + n - (i + 1) + a, by omega⟩ := Fin.ext (by simp; omega)
  rw [timedSlope, submatrix_apply, hr, Matrix.mul_assoc, Matrix.mul_apply (M := timedSelection hi)]
  simp [timedSelection, Matrix.one_apply]

/-- **What the class gives along a frame of the plane**: an aligned form with the covectors
projecting to the rows, the velocity on the side of the axis, and for all matrices positive
pairings where the rows without time vanish and rises along the axis. -/
structure IsFoldRestriction {i : ℕ} (D : BirthPoint k n) (ax : Fin (k + n)) (hn : 1 ≤ n)
    (hi : i ≤ n) (g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ)
    (E : Matrix (Fin (k + n)) (Fin (n + 1)) ℝ) (B : Matrix (Fin (i + 1)) (Fin (n + 1)) ℝ)
    (v : Fin (n + 1) → ℝ) : Prop where
  /-- The columns are in the plane. -/
  plane_mul : D.plane * E = E
  /-- They span it. -/
  exists_eq : ∀ y, ∃ x, D.plane *ᵥ y = E *ᵥ x
  /-- The projection is orthogonal. -/
  transpose_plane : D.planeᵀ = D.plane
  /-- The lifted columns are orthonormal. -/
  orthonormal : (slopeLift ax D.slope * E)ᵀ * D.mark.2.1.1 * (slopeLift ax D.slope * E) = 1
  /-- The rows are independent. -/
  isUnit_rows : IsUnit (B * Bᵀ).det
  /-- The restricted form is aligned. -/
  aligned : IsAlignedBirthForm B v (Eᵀ * D.form * E)
  /-- The axis is in the span. -/
  axis_span : rowProjection B *ᵥ v = v
  /-- It pairs positively with the dual vector of the last row. -/
  axis_dual : 0 < dualRow B (Fin.last i) ⬝ᵥ v
  /-- The covectors project to the rows. -/
  label : ∀ a : Fin (i + 1),
    rowProjection B *ᵥ ((slopeLift ax D.slope * E)ᵀ *ᵥ D.mark.1 (a.castLE (by omega))) = B a
  /-- The velocity is a positive multiple of the axis. -/
  speed : ∃ a : ℝ, 0 < a ∧ E *ᵥ (a • v) = D.speed
  /-- The pairings are positive where the rows without time vanish. -/
  pairing : ∀ c u, u ≠ 0 → u ⬝ᵥ (Eᵀ * D.form * E) *ᵥ u ≤ 0 →
    (∀ a : Fin (i + 1), n + a < i + 1 → (B *ᵥ u) a = 0) →
      0 < (timedSlope hn i D (g c) * E) *ᵥ u ⬝ᵥ B *ᵥ u
  /-- All rise along the axis. -/
  rise : ∀ c, 0 < ((timedSlope hn i D (g c) * E) *ᵥ v) (Fin.last i)

variable (hn : 1 ≤ n) (hc : HasMemberCharts σ p) (hex : ∀ s, ∃ X, IsFoldInflection σ s X)
include hn hc hex

/-- **What the class gives at the inflection**, where the data of the mark are of the class of the
pairs of matrices. -/
theorem exists_foldRestriction (a₀ : ι) {i : ℕ} (hp : (p : ℕ) = i) {ax : Fin (k + n)}
    (hax : (ax : ℕ) + 1 = k + n) {μ : ExtSimplex l → Mark k n} {s : ExtSimplex l}
    (hclass : (((s, foldInflection σ s), 0), μ s) ∈ markValueSet p (IsPairClass g p) σ) :
    ∃ E B v, IsFoldRestriction (i := i) (foldBirthPoint p σ μ s) ax hn
      (hp ▸ Nat.lt_succ_iff.1 p.isLt) g E B v := by
  subst hp
  obtain ⟨M₀, dom, φ, F, sh, hM, h, hs⟩ := hc.exists_inflectionChart hn hex s
  obtain ⟨hζ, heq⟩ := h.foldInflection_eq_axisInflection hn hc hM hs
  obtain ⟨hx, h₂⟩ := h.axisInflection_spec hs
  set D := foldBirthPoint p σ μ s with hD
  rw [heq] at hclass
  have hval := hasAxisValueAt_of_mem_markValueSet hn hc hclass h hM hx
  have hpl := h.memberAxisPlane_eq hn hc hM hx
  have hfm := h.memberAxisForm_eq hn hc hM hx
  set X := axisInflection p F s.1
  set f : (Fin (n + 1) → ℝ) → ℝ := fun u ↦ F (u, s.1) with hfdef
  have hf : ContDiff ℝ ∞ f := h.contDiff_height.comp (contDiff_id.prodMk contDiff_const)
  have hf2 : ContDiff ℝ 2 f := hf.of_le (WithTop.coe_le_coe.2 le_top)
  have hfold : IsAxisFunction f p := h.isAxisFunction s.1
  have hc₀ : deriv (deriv (axisRestriction f p)) X = 0 := by
    rw [← h₂, iteratedDeriv_succ, iteratedDeriv_one]
  set E := axisRead p φ X s.1
  have hE : Injective E := h.injective_axisRead hn hx
  set V := sheetVelocity φ (Pi.single p X, s.1)
  have hslope : D.slope = deriv (axisRestriction f p) X := by
    show deriv (fun Y ↦ foldValue σ (Y, s)) (foldInflection σ s) = _
    rw [heq, ← iteratedDeriv_one, ← iteratedDeriv_one]
    exact h.iteratedDeriv_foldValue hn hc hM hx 1
  have hV : ∀ u, V u = slopeLift ax D.slope *ᵥ E u := fun u ↦
    hslope ▸ (h.sheetVelocity_eq_slopeLift hax hn hx u).2
  have hVinj : Injective V := by
    show Injective (sheetVelocity φ (Pi.single p X, s.1))
    rw [h.sheetVelocity_eq_fderiv hx]
    exact h.injective_fderiv _ hx
  -- an orthonormal frame
  set A := LinearMap.toMatrix' V.toLinearMap with hA
  have hAv : ∀ u, A *ᵥ u = V u := fun u ↦ LinearMap.toMatrix'_mulVec V.toLinearMap u
  have hsymm : (μ s).2.1.1ᵀ = (μ s).2.1.1 := by
    simpa [conjTranspose_eq_transpose_of_trivial] using (μ s).2.1.2.1.eq
  have hG : (Aᵀ * (μ s).2.1.1 * A).PosDef := by
    refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun u hu ↦ ?_⟩
    · simp [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, hsymm,
        Matrix.mul_assoc]
    · rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose,
        hAv]
      simpa using (μ s).2.1.2.dotProduct_mulVec_pos
        fun e ↦ hu (hVinj (e.trans (map_zero V).symm))
  set Q := orthoBasis (Aᵀ * (μ s).2.1.1 * A)
  set N : Fin (n + 1) → Coord (n + 1) := fun b ↦ Qᵀ b
  have hQ := transpose_orthoBasis_mul_mul hG
  have hN : LinearIndependent ℝ N :=
    (Matrix.linearIndependent_rows_iff_isUnit (A := Qᵀ)).2
      (IsUnit.of_mul_eq_one ((Aᵀ * (μ s).2.1.1 * A) * Q) (by rw [← Matrix.mul_assoc]; exact hQ))
  have hNQ : ∀ b, N b = Q *ᵥ Pi.single b 1 := fun b ↦ by simp [N]; rfl
  have hframe : IsOrthoFrame (μ s).2.1 (velocityFrame V N) := by
    refine ⟨fun b j hj ↦ ?_, fun a b ↦ ?_⟩
    · rw [velocityFrame, prependTimesEquiv_fst, dif_neg hj.not_gt]
      rfl
    · rw [coordVector_velocityFrame, coordVector_velocityFrame, ← hAv, ← hAv, weightedDot,
        ← dotProduct_restrict, hNQ, hNQ, ← dotProduct_restrict, hQ]
      simp [one_apply]
  -- the data
  let L := slopeLabels (μ s) (velocityFrame V N)
  set z := axisJet f p X (velocityTimes (k := k) V) N L 0
  have hhess : ∀ u w, z.1 u w =
      fderiv ℝ (fderiv ℝ f) (Pi.single p X) (frameMap N u) (frameMap N w) := fun u w ↦ by
    rw [axisJet_hessian, hc₀, sub_zero, zero_mul, add_zero]
  set J := slopeData (g a₀) (ofJet z)
  have hJ : J.IsRegular := Generation.isRegular_ofJet ⟨slopeJet (g a₀) z, fun u w ↦ by
    show z.1 u w = z.1 w u
    rw [hhess, hhess]
    exact (hf2.contDiffAt (x := Pi.single p X)).isSymmSndFDerivAt (by simp) _ _⟩
  obtain ⟨hall, hsl⟩ := hval N hframe
  have hb : J.IsBirth p := by
    rcases IsPairClass.isAllowed (g := g) (j := p) (J := ofJet z) ⟨hall, hsl⟩ (g a₀) with
      ⟨j, hj, hm⟩ | ⟨j, hj, hb⟩
    · exact absurd (Or.inl ⟨j, hj, hm⟩)
        (not_isBeforeBirths_of_axis hJ hf2 hfold hN hhess hc₀)
    · obtain rfl : j = p := by
        by_contra hne
        exact not_isBeforeBirths_of_axis hJ hf2 hfold hN hhess hc₀
          (Or.inr ⟨j, by omega, hb⟩)
      exact hb
  set Em : Matrix (Fin (k + n)) (Fin (n + 1)) ℝ := Matrix.of fun r b ↦ E (N b) r
  have hEm : ∀ u, Em *ᵥ u = E (frameMap N u) := fun u ↦ by
    rw [frameMap_apply, map_sum]
    funext r
    simp [Em, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  set W : Fin (k + n) → ℝ := fun r ↦ Real.exp ((μ s).2.2 r.castSucc / 2)
  let R : ι → Matrix (Fin ((p : ℕ) + 1)) (Fin (n + 1)) ℝ := fun c ↦
    timedSlope hn p D (g c) * Em
  have hR : ∀ c (u : Fin (n + 1) → ℝ) (a : Fin ((p : ℕ) + 1)),
      (R c *ᵥ u) a = (slopeData (g c) (ofJet z)).slope u (rowDir a) := fun c u a ↦ by
    have hr : (rowDir a : Fin (n + 1)) = (⟨n + a - ((p : ℕ) + 1), by omega⟩ : Fin n).castSucc :=
      Fin.ext rfl
    have hL : ∀ b, L.2 b = diagonal W *ᵥ E (N b) := fun b ↦ funext fun r ↦ by
      simp [L, slopeLabels, normalFrame, horizontal, coordVector_velocityFrame, mulVec_diagonal, W,
        E, axisRead, V, h.sheetVelocity_eq_fderiv hx]
    simp only [R]
    rw [← mulVec_mulVec]
    show ((g c * diagonal W) *ᵥ (Em *ᵥ u)) (Fin.natAdd k ⟨n + a - ((p : ℕ) + 1), _⟩) =
      frameMap (rowVectors (g c) L.2) u (rowDir a)
    rw [← mulVec_mulVec, hEm, frameMap_apply, frameMap_apply, map_sum, mulVec_sum, mulVec_sum,
      Finset.sum_apply, Finset.sum_apply, hr]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [rowVectors, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc, hL, map_smul,
      mulVec_smul, Pi.smul_apply]
  obtain ⟨v, hal, hv, hB, hz, hcub⟩ := exists_isAlignedBirthForm_of_isBirth hJ hb
  set B := Matrix.of (J.framingRows ((p : ℕ) + 1))
  have hv0 : v ≠ 0 := fun e ↦ by simp [e] at hz
  obtain ⟨hP, hoff⟩ := isNegativeProjection_of_isAlignedBirthForm hal hB hv hv0
  have hlabel : ∀ a : Fin ((p : ℕ) + 1),
      rowProjection B *ᵥ J.label (a.castLE (by omega)) = B a := fun a ↦ by
    show _ = J.framingRows ((p : ℕ) + 1) a
    rw [CriticalData.framingRows_eq (by omega),
      CriticalData.framingProjection_eq hP (Or.inr hoff)]
  have hall' : ∀ c, (∀ u, u ≠ 0 → u ⬝ᵥ J.hessianMatrix *ᵥ u ≤ 0 →
      (∀ a : Fin ((p : ℕ) + 1), n + a < (p : ℕ) + 1 → (B *ᵥ u) a = 0) →
        0 < R c *ᵥ u ⬝ᵥ B *ᵥ u) ∧ 0 < (R c *ᵥ v) (Fin.last _) := fun c ↦ by
    exact (isFoldSlope_slopeData_iff (g₀ := g a₀) (g₁ := g c) hJ hal hB
      (Nat.lt_succ_iff.1 p.isLt) (by omega) hv hcub hlabel (hR c)).1 ((hsl c).2 p rfl)
  -- the frame of the plane
  have hplane : ∀ y, D.plane *ᵥ y = velocityPlane E y := fun y ↦ by
    show LinearMap.toMatrix' (memberAxisPlane p (memberOverPoint σ.M s)
      (foldInflection σ s)).toLinearMap *ᵥ y = _
    rw [heq, hpl, LinearMap.toMatrix'_mulVec]
    rfl
  have hforms : Emᵀ * D.form * Em = J.hessianMatrix := by
    have hform' : D.form = velocityForm E (fderiv ℝ (fderiv ℝ f) (Pi.single p X)) := by
      show memberAxisForm p (memberOverPoint σ.M s) (foldInflection σ s) = _
      rw [heq, hfm]
    ext a b
    show _ = z.1 (Pi.single a 1) (Pi.single b 1)
    rw [hhess, ← leftInverse_apply hE (frameMap N (Pi.single a 1)),
      ← leftInverse_apply hE (frameMap N (Pi.single b 1)), ← hEm, ← hEm,
      ← dotProduct_velocityForm_mulVec, ← hform', ← dotProduct_restrict]
    simp
  have horth : (slopeLift ax D.slope * Em)ᵀ * (μ s).2.1.1 * (slopeLift ax D.slope * Em) = 1 := by
    have hone : ∀ b, (slopeLift ax D.slope * Em) *ᵥ Pi.single b 1 = V (N b) := fun b ↦ by
      rw [← mulVec_mulVec, hEm, hV]
      simp [frameMap_apply, Pi.single_apply, ite_smul]
    ext a b
    refine (CriticalData.apply_eq_dotProduct _ a b).trans ?_
    rw [dotProduct_restrict, hone, hone]
    have := hframe.weightedDot_eq a b
    rw [coordVector_velocityFrame, coordVector_velocityFrame] at this
    exact this.trans (one_apply ..).symm
  have hmul : D.plane * Em = Em := Matrix.ext_iff_mulVec.2 fun u ↦ by
    rw [← mulVec_mulVec, hplane, hEm]
    exact (velocityPlane_eq_self_iff hE _).2 ⟨_, rfl⟩
  have hspan : ∀ y, ∃ x, D.plane *ᵥ y = Em *ᵥ x := fun y ↦ by
    obtain ⟨x, hx'⟩ := (bijective_frameMap hN).2 (leftInverse E y)
    exact ⟨x, by rw [hplane, hEm, hx']; rfl⟩
  have hsym : D.planeᵀ = D.plane := Matrix.ext_iff_mulVec.2 fun u ↦ dotProduct_eq _ _ fun w ↦ by
    rw [mulVec_transpose, ← dotProduct_mulVec, hplane, hplane, dotProduct_velocityPlane hE]
  obtain ⟨y, hy⟩ := (bijective_frameMap hN).2 (Pi.single p 1)
  have hy₀ : (Emᵀ * D.form * Em) *ᵥ y = 0 := by
    rw [hforms]
    refine dotProduct_eq_zero_iff.1 fun w ↦ ?_
    rw [dotProduct_comm, ← hJ.hessian_eq, hJ.symm]
    show z.1 y w = 0
    rw [hhess, hy, hfold.hessian_eq hf2, hc₀,
      show Function.update (Pi.single p (1 : ℝ) : Coord (n + 1)) p 0 = 0 from funext fun r ↦ by
        rcases eq_or_ne r p with rfl | hr <;> simp [*]]
    simp
  have hy₁ : 0 < J.cubic y := by
    show 0 < z.2.1 y y y
    rw [axisJet_cubic, hy]
    simpa using hfold.third X
  obtain ⟨c, hc', rfl⟩ := (hforms.symm ▸ hal : IsAlignedBirthForm B v (Emᵀ * D.form * Em))
    |>.exists_pos_smul_of_kernel hB hv hv0 hJ.cubic_smul hcub hy₀ hy₁
  refine ⟨Em, B, v, hmul, hspan, hsym, horth, hB, hforms.symm ▸ hal, hv, hz, fun a ↦ ?_,
    ⟨c, hc', ?_⟩, fun c u hu hle ↦ (hall' c).1 u hu (hforms ▸ hle), fun c ↦ (hall' c).2⟩
  · refine Eq.trans (congrArg _ ?_) (hlabel a)
    funext b
    show _ = (μ s).1 (a.castLE _) ⬝ᵥ coordVector (velocityFrame V N b)
    rw [coordVector_velocityFrame, hV, dotProduct_comm]
    rfl
  · rw [hEm, hy]
    show _ = deriv (fun Y ↦ horizontal k n (foldPoint σ (Y, s))) (foldInflection σ s)
    rw [heq, h.deriv_foldPoint hn hc hM hx]

/-- **The restrictions at the inflection are those of a birth**, allowed by the slopes of all the
matrices after the weights, where the data of the mark are of the class of the pairs of these and
the unit one is among them. -/
theorem exists_birthRestriction_foldBirthPoint {a₀ : ι} (hg : g a₀ = 1) {ax : Fin (k + n)}
    (hax : (ax : ℕ) + 1 = k + n) (hi : (p : ℕ) + 1 ≤ n) {μ : ExtSimplex l → Mark k n}
    {s : ExtSimplex l}
    (hclass : (((s, foldInflection σ s), 0), μ s) ∈ markValueSet p (IsPairClass g p) σ) :
    ∃ (E : Matrix (Fin (k + n)) (Fin (n + 1)) ℝ)
      (B : Matrix (Fin ((p : ℕ) + 1)) (Fin (n + 1)) ℝ) (v : Fin (n + 1) → ℝ),
      (foldBirthPoint p σ μ s).IsBirthRestriction ax hi E B v ∧
        ∀ a, IsSlopeForm (timedSelection hi * g a *
            diagonal (fun r ↦ Real.exp ((μ s).2.2 r.castSucc / 2)) * E) B
            (Eᵀ * (foldBirthPoint p σ μ s).form * E) ∧
          0 < ((timedSelection hi * g a *
            diagonal (fun r ↦ Real.exp ((μ s).2.2 r.castSucc / 2)) * E) *ᵥ v) (Fin.last _) := by
  obtain ⟨E, B, v, h⟩ := exists_foldRestriction hn hc hex a₀ rfl hax hclass
  set D := foldBirthPoint p σ μ s
  have hform : ∀ c, IsSlopeForm (timedSlope hn p D (g c) * E) B (Eᵀ * D.form * E) :=
    fun c u hu hle ↦
    h.pairing c u hu hle fun a ha ↦ absurd ha (by omega)
  have hall : ∀ c, IsSlopeForm (timedSelection hi * g c *
      diagonal (fun r ↦ Real.exp ((μ s).2.2 r.castSucc / 2)) * E) B (Eᵀ * D.form * E) ∧
      0 < ((timedSelection hi * g c *
        diagonal (fun r ↦ Real.exp ((μ s).2.2 r.castSucc / 2)) * E) *ᵥ v) (Fin.last _) := fun c ↦ by
    have e := timedSlope_eq hn hi D (g c)
    exact ⟨e ▸ hform c, e ▸ h.rise c⟩
  have hR₀ : timedSelection hi * g a₀ *
      diagonal (fun r ↦ Real.exp ((μ s).2.2 r.castSucc / 2)) * E =
        diagonal (D.factor hi) * (timedSelection (k := k) hi * E) := by
    rw [hg, Matrix.mul_one]
    ext a b
    simp [timedSelection, Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      BirthPoint.factor, D, foldBirthPoint, Finset.sum_ite_eq]
  obtain ⟨hS, hrise⟩ := hall a₀
  rw [hR₀] at hS hrise
  have hv0 : v ≠ 0 := fun e ↦ by simpa [e] using h.axis_dual
  refine ⟨E, B, v, ⟨⟨h.plane_mul, h.exists_eq, h.transpose_plane, fun c ↦ ?_, h.orthonormal⟩,
    h.isUnit_rows, h.aligned, h.axis_span, h.axis_dual, h.label, hS, hrise, h.speed⟩, hall⟩
  have hu : IsUnit (diagonal (D.factor hi) * (timedSelection (k := k) hi * E) * Bᵀ).det :=
    (h.aligned.pairsPositively h.axis_span hv0 h.isUnit_rows hS).isUnit_det
  obtain ⟨y, hy⟩ := (mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hu))
    (diagonal (D.factor hi) *ᵥ c)
  refine ⟨Bᵀ *ᵥ y, funext fun a ↦ ?_⟩
  have := congrFun hy a
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal,
    mulVec_diagonal] at this
  exact mul_left_cancel₀ (D.factor_pos hi a).ne' this

/-- **The fields at the inflection are allowed aligned ones.** -/
theorem isAllowed_foldBirthPoint {a₀ : ι} (hg : g a₀ = 1) {ax : Fin (k + n)}
    (hax : (ax : ℕ) + 1 = k + n) (hi : (p : ℕ) + 1 ≤ n) {μ : ExtSimplex l → Mark k n}
    {s : ExtSimplex l}
    (hclass : (((s, foldInflection σ s), 0), μ s) ∈ markValueSet p (IsPairClass g p) σ) :
    (foldBirthPoint p σ μ s).IsAllowed ax hi :=
  let ⟨_, _, _, h, _⟩ :=
    exists_birthRestriction_foldBirthPoint hn hc hex hg hax hi hclass
  h.isAllowed

/-- **The data at the inflection are smooth**: the plane, the form, the slope and the velocity. -/
theorem isSmooth_foldBirthPoint (μ : ExtSimplex l → Mark k n) :
    (∀ a b, ExtSimplex.IsSmooth fun s ↦ (foldBirthPoint p σ μ s).plane a b) ∧
      (∀ a b, ExtSimplex.IsSmooth fun s ↦ (foldBirthPoint p σ μ s).form a b) ∧
      ExtSimplex.IsSmooth (fun s ↦ (foldBirthPoint p σ μ s).slope) ∧
      ∀ a, ExtSimplex.IsSmooth fun s ↦ (foldBirthPoint p σ μ s).speed a := by
  refine ⟨fun a b ↦ ?_, hc.isSmooth_inflectionForm hn hex,
    hc.isSmooth_deriv_foldValue_inflection hn hex, fun a ↦ isSmooth_of_contDiffAt fun s ↦ ?_⟩
  · obtain ⟨P, hP, e⟩ := hc.isSmooth_inflectionPlane hn hex
    refine ⟨fun w ↦ P w (Pi.single b 1) a,
      (contDiff_apply ℝ ℝ a).comp (hP.clm_apply contDiff_const), fun s ↦ ?_⟩
    simp [foldBirthPoint, LinearMap.toMatrix'_apply, e]
  · obtain ⟨M₀, dom, φ, F, sh, hM, h, hs⟩ := hc.exists_inflectionChart hn hex s
    have hO := h.isOpen_inflectionParams.mem_nhds hs
    have hmem := (h.axisInflection_spec hs).1
    refine ⟨fun w ↦ horizontal k n
      (sheetVelocity φ (Pi.single p (axisInflection p F w), w) (Pi.single p 1)) a, ?_, ?_⟩
    · refine (contDiff_apply ℝ ℝ a).contDiffAt.comp _ ((horizontal k n).contDiff.contDiffAt.comp _
        (ContDiffAt.clm_apply ?_ contDiffAt_const))
      exact ContDiffAt.comp (g := sheetVelocity φ)
        (f := fun w ↦ ((Pi.single p (axisInflection p F w), w) :
          (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ))) s.1
        (((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hmem)).fderiv_right le_rfl).clm_comp
          contDiffAt_const)
        (((contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin (n + 1) ↦ ℝ) ∞ p).contDiffAt.comp _
          (h.contDiffOn_axisInflection.contDiffAt hO)).prodMk contDiffAt_id)
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hO] with t ht
    have ht' := (h.axisInflection_spec ht).1
    simp only [foldBirthPoint, (h.foldInflection_eq_axisInflection hn hc hM ht).2,
      h.deriv_foldPoint hn hc hM ht', axisRead, h.sheetVelocity_eq_fderiv ht',
      ContinuousLinearMap.comp_apply]

end TangleGeneral.Higher
