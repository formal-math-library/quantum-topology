import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Pants.Morse
import Canon.Other.Proofs.Lemmas.TQFT.Morse.CapStrand
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Straighten
import Canon.Other.Proofs.TQFT.Disc
import Canon.Other.Proofs.TQFT.Pants

/-!
# Standard Morse functions on the elementary bordisms

Each pair of pants and each disc, alone and beside cylinders, carries a standard Morse function
with one critical point, and the signs of its quadratic coordinates there are those of the
Hessian of the height: two pluses, two minuses, or one of each for a saddle.

## Main definitions

* `HasSignSum W f z k`: the signs of quadratic coordinates at `z` add up to `k`.

## Main results

* `exists_standard_pantsMul`, `exists_standard_pantsComul`, `exists_standard_discTo`,
  `exists_standard_discFrom`: the functions beside cylinders over any one-manifold.
-/

open Set Filter Function Metric Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon

section Hessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : M → F} {g : F → ℝ} {x : M}

/-- The Hessian of a composite at a critical point of the outer function. -/
theorem chartHessian_comp_apply (hx : I.IsInteriorPoint x)
    (hφ : ContMDiffAt I 𝓘(ℝ, F) 2 φ x) (hg : ContDiffAt ℝ 2 g (φ x))
    (h₁ : fderiv ℝ g (φ x) = 0) (u v : E) :
    chartHessian I (g ∘ φ) x u v =
      fderiv ℝ (fderiv ℝ g) (φ x) (differential I 𝓘(ℝ, F) φ x u)
        (differential I 𝓘(ℝ, F) φ x v) := by
  set ψ := φ ∘ (extChartAt I x).symm with hψ
  have hψd : ContDiffAt ℝ 2 ψ (extChartAt I x x) := by
    have h := (contMDiffAt_iff.1 hφ).2
    simp only [extChartAt_self_eq] at h
    exact h.contDiffAt (range_mem_nhds_isInteriorPoint hx)
  have hψx : ψ (extChartAt I x x) = φ x := by simp [hψ]
  have hψ' : fderiv ℝ ψ (extChartAt I x x) = differential I 𝓘(ℝ, F) φ x := by
    rw [differential, (hφ.mdifferentiableAt (by simp)).mfderiv]
    simp only [writtenInExtChartAt, extChartAt_self_eq]
    exact (fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hx)).symm
  rw [chartHessian, Function.comp_assoc, ← hψ,
    fderiv_fderiv_comp_apply (hψx ▸ hg) hψd (hψx ▸ h₁), hψx, hψ']

end Hessian

namespace TQFT

variable {X Y : ClosedOrientedManifold 1} {W : Bordism X Y} {f : W.carrier → ℝ} {z : W.carrier}

/-- The signs of every system of quadratic coordinates of `f` at `z` add up to `k`. -/
def HasSignSum (W : Bordism X Y) (f : W.carrier → ℝ) (z : W.carrier) (k : ℝ) : Prop :=
  ∀ (r : ℝ) (φ : ℝ × ℝ → W.carrier) (σ τ : ℝ), 0 < r → (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) →
    φ (0, 0) = z →
    IsLocalDiffeomorphOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (collarModel 1) ∞ φ (ball 0 r) →
    (∀ q ∈ ball (0 : ℝ × ℝ) r, f (φ q) = f z + σ * q.1 ^ 2 + τ * q.2 ^ 2) → σ + τ = k

/-- In quadratic coordinates the Hessian is twice the signed sum of squares. -/
theorem exists_chartHessian_quadratic (hf : ContMDiff (collarModel 1) 𝓘(ℝ, ℝ) ∞ f)
    (hz : (collarModel 1).IsInteriorPoint z) (hcrit : IsCriticalPoint (collarModel 1) f z)
    {r σ τ : ℝ} {φ : ℝ × ℝ → W.carrier} (hr : 0 < r) (h0 : φ (0, 0) = z)
    (hd : IsLocalDiffeomorphOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (collarModel 1) ∞ φ (ball 0 r))
    (heq : ∀ q ∈ ball (0 : ℝ × ℝ) r, f (φ q) = f z + σ * q.1 ^ 2 + τ * q.2 ^ 2) :
    ∃ T : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1), Surjective T ∧
      ∀ v, chartHessian (collarModel 1) f z (T v) (T v) = 2 * (σ * v.1 ^ 2 + τ * v.2 ^ 2) := by
  set c := extChartAt (collarModel 1) z
  set h := f ∘ c.symm
  set ψ := c ∘ φ
  have hφ0 : φ 0 = z := h0
  have hm : (0 : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) r := mem_ball_self hr
  have hcl : IsLocalDiffeomorphAt (collarModel 1)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ∞ c (φ 0) := by
    rw [hφ0]
    exact isLocalDiffeomorphAt_extChartAt hz
  have hψl := (hd ⟨0, hm⟩).comp _ _ hcl
  have hψs : ContDiffAt ℝ 2 ψ 0 := by
    have h := hψl.contMDiffAt
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hψb : Bijective (fderiv ℝ ψ 0) := by
    rw [← mfderiv_eq_fderiv]
    have h := bijective_differential hψl (by simp)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h
  have hψ0 : ψ 0 = c z := congrArg c hφ0
  have hh : ContDiffAt ℝ 2 h (ψ 0) := hψ0 ▸ contDiffAt_comp_extChartAt_symm hz
    (hf.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
  have hh' : fderiv ℝ h (ψ 0) = 0 := hψ0 ▸
    (isCriticalPoint_iff_fderiv_eq_zero hz (hf.mdifferentiableAt (by simp))).1 hcrit
  have hφc : ContinuousAt φ (0 : ℝ × ℝ) := (hd ⟨0, hm⟩).contMDiffAt.continuousAt
  have hsrc : c.source ∈ 𝓝 (φ 0) := by
    rw [hφ0]
    exact extChartAt_source_mem_nhds z
  have hev : h ∘ ψ =ᶠ[𝓝 0] fun q => f z + signedSquares σ τ q := by
    filter_upwards [ball_mem_nhds (0 : ℝ × ℝ) hr, hφc.preimage_mem_nhds hsrc] with q hq hq'
    show f (c.symm (c (φ q))) = _
    rw [c.left_inv hq', heq q hq, signedSquares]
    ring
  have hQ : fderiv ℝ (fun q => f z + signedSquares σ τ q) = signedSquaresForm σ τ :=
    funext fun q => ((hasFDerivAt_signedSquares σ τ q).const_add (f z)).fderiv
  refine ⟨fderiv ℝ ψ 0, hψb.2, fun v => ?_⟩
  rw [chartHessian, ← hψ0, ← fderiv_fderiv_comp_apply hh hψs hh',
    hev.fderiv.fderiv_eq, hQ, (signedSquaresForm σ τ).fderiv, signedSquaresForm_apply]
  ring

/-- The signs at an interior critical point with positive semidefinite Hessian are two pluses. -/
theorem hasSignSum_two (hf : ContMDiff (collarModel 1) 𝓘(ℝ, ℝ) ∞ f)
    (hz : (collarModel 1).IsInteriorPoint z) (hcrit : IsCriticalPoint (collarModel 1) f z)
    (hH : ∀ u, 0 ≤ chartHessian (collarModel 1) f z u u) : HasSignSum W f z 2 := by
  intro r φ σ τ hr hσ hτ h0 hd heq
  obtain ⟨T, -, hT⟩ := exists_chartHessian_quadratic hf hz hcrit hr h0 hd heq
  have h1 := hT (1, 0) ▸ hH (T (1, 0))
  have h2 := hT (0, 1) ▸ hH (T (0, 1))
  norm_num at h1 h2
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> linarith

/-- The signs at an interior critical point with negative semidefinite Hessian are two
minuses. -/
theorem hasSignSum_neg_two (hf : ContMDiff (collarModel 1) 𝓘(ℝ, ℝ) ∞ f)
    (hz : (collarModel 1).IsInteriorPoint z) (hcrit : IsCriticalPoint (collarModel 1) f z)
    (hH : ∀ u, chartHessian (collarModel 1) f z u u ≤ 0) : HasSignSum W f z (-2) := by
  intro r φ σ τ hr hσ hτ h0 hd heq
  obtain ⟨T, -, hT⟩ := exists_chartHessian_quadratic hf hz hcrit hr h0 hd heq
  have h1 := hT (1, 0) ▸ hH (T (1, 0))
  have h2 := hT (0, 1) ▸ hH (T (0, 1))
  norm_num at h1 h2
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> linarith

/-- The signs at an interior critical point with indefinite Hessian are one of each. -/
theorem hasSignSum_zero (hf : ContMDiff (collarModel 1) 𝓘(ℝ, ℝ) ∞ f)
    (hz : (collarModel 1).IsInteriorPoint z) (hcrit : IsCriticalPoint (collarModel 1) f z)
    (hneg : ∃ u, chartHessian (collarModel 1) f z u u < 0)
    (hpos : ∃ u, 0 < chartHessian (collarModel 1) f z u u) : HasSignSum W f z 0 := by
  intro r φ σ τ hr hσ hτ h0 hd heq
  obtain ⟨T, hTs, hT⟩ := exists_chartHessian_quadratic hf hz hcrit hr h0 hd heq
  obtain ⟨u, hu⟩ := hneg
  obtain ⟨u', hu'⟩ := hpos
  obtain ⟨v, rfl⟩ := hTs u
  obtain ⟨v', rfl⟩ := hTs u'
  rw [hT] at hu hu'
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> norm_num
  · nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  · nlinarith [sq_nonneg v'.1, sq_nonneg v'.2]

/-! ### Beside cylinders -/

/-- The height on a cylinder has no critical point. -/
theorem not_isCriticalPoint_cylinderHeight {R : ClosedOrientedManifold 1}
    (p : R.carrier × Icc (0 : ℝ) 1) :
    ¬IsCriticalPoint (collarModel 1) (fun q : R.carrier × Icc (0 : ℝ) 1 => (q.2 : ℝ)) p :=
  fun h => by
    have hc := mfderiv_comp (I' := 𝓡∂ 1) (I'' := 𝓘(ℝ, ℝ)) p
      ((contMDiff_subtypeVal_Icc (n := 1) p.2).mdifferentiableAt one_ne_zero)
      (mdifferentiableAt_snd (I := 𝓡 1) (I' := 𝓡∂ 1) (x := p))
    rw [show (fun t : Icc (0 : ℝ) 1 => (t : ℝ)) ∘ Prod.snd =
      fun q : R.carrier × Icc (0 : ℝ) 1 => (q.2 : ℝ) from rfl, mfderiv_snd, h.2] at hc
    exact zero_ne_one (α := ℝ)
      ((DFunLike.congr_fun hc ((0 : TangentSpace (𝓡 1) p.1), (1 : TangentSpace (𝓡∂ 1) p.2))).trans
        (mfderiv_subtypeVal_Icc_one p.2))

open Examples.CapStrand Canon.Manifold in
/-- A standard Morse function with one critical point extends over cylinders beside its bordism,
with the same signs. -/
theorem exists_standard_beside (R : ClosedOrientedManifold 1) (hf : IsStandardMorse W f)
    (hcrit : {w | IsCriticalPoint (collarModel 1) f w} = {z}) :
    let C := Bordism.cylinder (Diffeomorph.refl (𝓡 1) R.carrier ∞)
      (isOrientationPreserving_id R.orientation)
    ∃ g : (C.sum W).carrier → ℝ, IsStandardMorse (C.sum W) g ∧
      {w | IsCriticalPoint (collarModel 1) g w} = {Sum.inr z} ∧
      chartHessian (collarModel 1) g (Sum.inr z) = chartHessian (collarModel 1) f z := by
  intro C
  set h : C.carrier → ℝ := fun p => (p.2 : ℝ)
  have hh : IsMorseFunction (collarModel 1) h :=
    ⟨contMDiff_subtypeVal_Icc.comp contMDiff_snd,
      fun p hp => absurd hp (not_isCriticalPoint_cylinderHeight p)⟩
  have hfz : ∀ w, IsCriticalPoint (collarModel 1) f w ↔ w = z := fun w => by
    rw [← mem_singleton_iff, ← hcrit, mem_ofPred_eq]
  set g : (C.sum W).carrier → ℝ := Sum.elim h f
  have hg : {w | IsCriticalPoint (collarModel 1) g w} = {Sum.inr z} := by
    ext (p | w)
    · exact iff_of_false (fun hp => not_isCriticalPoint_cylinderHeight p
        ((isCriticalPoint_inl_iff hh.1 hf.adapted.isMorse.1 p).1 hp)) fun h => Sum.inl_ne_inr h
    · exact (isCriticalPoint_inr_iff hh.1 hf.adapted.isMorse.1 w).trans ((hfz w).trans
        ⟨fun h => congrArg Sum.inr h, fun h => Sum.inr_injective h⟩)
  have hzero : (C.sum W).inBoundary = g ⁻¹' {0} := by
    ext (⟨x, t⟩ | w)
    · constructor
      · rintro ⟨y | y, hy⟩
        · cases Sum.inl_injective hy
          exact congrArg (fun p : R.carrier × Icc (0 : ℝ) 1 => (p.2 : ℝ)) (cylinderCollarBot_zero y)
        · exact absurd hy Sum.inr_ne_inl
      · intro ht
        exact ⟨Sum.inl x, congrArg Sum.inl ((cylinderCollarBot_zero x).trans
          (Prod.ext rfl (Subtype.ext (Eq.symm ht))))⟩
    · constructor
      · rintro ⟨y | y, hy⟩
        · exact absurd hy Sum.inl_ne_inr
        · exact hf.adapted.preimage_zero.ge ⟨y, Sum.inr_injective hy⟩
      · intro hw
        obtain ⟨y, rfl⟩ := hf.adapted.preimage_zero.le hw
        exact ⟨Sum.inr y, rfl⟩
  have hone : (C.sum W).outBoundary = g ⁻¹' {1} := by
    ext (⟨x, t⟩ | w)
    · constructor
      · rintro ⟨y | y, hy⟩
        · cases Sum.inl_injective hy
          exact congrArg (fun p : R.carrier × Icc (0 : ℝ) 1 => (p.2 : ℝ)) (cylinderCollarTop_zero y)
        · exact absurd hy Sum.inr_ne_inl
      · intro ht
        exact ⟨Sum.inl x, congrArg Sum.inl ((cylinderCollarTop_zero x).trans
          (Prod.ext rfl (Subtype.ext (Eq.symm ht))))⟩
    · constructor
      · rintro ⟨y | y, hy⟩
        · exact absurd hy Sum.inl_ne_inr
        · exact hf.adapted.preimage_one.ge ⟨y, Sum.inr_injective hy⟩
      · intro hw
        obtain ⟨y, rfl⟩ := hf.adapted.preimage_one.le hw
        exact ⟨Sum.inr y, rfl⟩
  refine ⟨g, ⟨⟨isMorseFunction_sumElim hh hf.adapted.isMorse, ?_, hzero.symm, hone.symm,
    (C.sum W).boundary_eq_union, hg ▸ finite_singleton _, fun p hp q hq _ => ?_,
    fun {p} hp => ?_⟩, ?_, ?_, fun {p} hp => ?_⟩, hg, ?_⟩
  · rintro (p | w)
    exacts [p.2.2, hf.adapted.mem_Icc w]
  · rw [hg] at hp hq
    exact hp.trans hq.symm
  · obtain rfl : p = Sum.inr z := hg.le hp
    exact hf.adapted.criticalValue_mem_Ioo ((hfz z).2 rfl)
  · rintro (x | x)
    · have hmap := ((Topology.IsOpenEmbedding.inl (Y := X.carrier)).prodMap
        (Topology.IsOpenEmbedding.id (X := EuclideanHalfSpace 1))).map_nhds_eq
          ((x, 0) : R.carrier × EuclideanHalfSpace 1)
      simp only [Prod.map_apply, id_eq] at hmap
      rw [EventuallyEq, ← hmap, eventually_map]
      filter_upwards [(continuous_halfLineCoord.comp continuous_snd).continuousAt.eventually
        (eventually_lt_nhds (show (halfLineCoord ∘ Prod.snd) ((x, 0) : R.Collar) < 1 / 16 by
          simp))] with q (hq : halfLineCoord q.2 < 1 / 16)
      exact (coe_intervalCollar q.2).trans (collarProfile_of_le hq.le)
    · have hmap := ((Topology.IsOpenEmbedding.inr (X := R.carrier)).prodMap
        (Topology.IsOpenEmbedding.id (X := EuclideanHalfSpace 1))).map_nhds_eq
          ((x, 0) : X.carrier × EuclideanHalfSpace 1)
      simp only [Prod.map_apply, id_eq] at hmap
      rw [EventuallyEq, ← hmap, eventually_map]
      exact (hf.eq_inCollar x).mono fun q hq => hq
  · rintro (y | y)
    · have hmap := ((Topology.IsOpenEmbedding.inl (Y := Y.carrier)).prodMap
        (Topology.IsOpenEmbedding.id (X := EuclideanHalfSpace 1))).map_nhds_eq
          ((y, 0) : R.carrier × EuclideanHalfSpace 1)
      simp only [Prod.map_apply, id_eq] at hmap
      rw [EventuallyEq, ← hmap, eventually_map]
      filter_upwards [(continuous_halfLineCoord.comp continuous_snd).continuousAt.eventually
        (eventually_lt_nhds (show (halfLineCoord ∘ Prod.snd) ((y, 0) : R.Collar) < 1 / 16 by
          simp))] with q (hq : halfLineCoord q.2 < 1 / 16)
      show ((intervalFlip (intervalCollar q.2) : Icc (0 : ℝ) 1) : ℝ) = 1 - halfLineCoord q.2
      rw [coe_intervalFlip_apply, coe_intervalCollar, collarProfile_of_le hq.le]
    · have hmap := ((Topology.IsOpenEmbedding.inr (X := R.carrier)).prodMap
        (Topology.IsOpenEmbedding.id (X := EuclideanHalfSpace 1))).map_nhds_eq
          ((y, 0) : Y.carrier × EuclideanHalfSpace 1)
      simp only [Prod.map_apply, id_eq] at hmap
      rw [EventuallyEq, ← hmap, eventually_map]
      exact (hf.eq_outCollar y).mono fun q hq => hq
  · obtain rfl : p = Sum.inr z := hg.le hp
    obtain ⟨r, φ, σ, τ, hr, hσ, hτ, h0, hinj, hd, hor, heq⟩ := hf.quadratic ((hfz z).2 rfl)
    refine ⟨r, Sum.inr ∘ φ, σ, τ, hr, hσ, hτ, congrArg Sum.inr h0,
      Sum.inr_injective.comp_injOn hinj, fun q => (hd q).comp _ _ (isLocalDiffeomorph_inr _),
      fun q hq => ?_, heq⟩
    exact PreservesOrientationAt.comp
      (ManifoldOrientation.isOrientationPreserving_inr C.orientation W.orientation (φ q))
      (hor q hq) ((ContMDiff.inr (n := ∞)).mdifferentiable (by simp) _)
      ((hd ⟨q, hq⟩).mdifferentiableAt (by simp))
  · have : Nonempty (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) :=
      nonempty_of_chartedSpace z
    show chartHessian (collarModel 1) (M := C.carrier ⊕ W.carrier) (Sum.elim h f) (Sum.inr z) = _
    simp [chartHessian, extChartAt, ChartedSpace.sum_chartAt_inr,
      Sum.inr_injective.extend_apply, Function.comp_def]

/-- A function with one critical point has a standard modification with the same critical point
and the same Hessian there, also beside cylinders. -/
theorem exists_standard_of_adapted (R : ClosedOrientedManifold 1)
    (hf : IsAdaptedMorseFunction (collarModel 1) f W.inBoundary W.outBoundary)
    (hcrit : {w | IsCriticalPoint (collarModel 1) f w} = {z}) :
    let C := Bordism.cylinder (Diffeomorph.refl (𝓡 1) R.carrier ∞)
      (isOrientationPreserving_id R.orientation)
    ∃ g : (C.sum W).carrier → ℝ, IsStandardMorse (C.sum W) g ∧
      {w | IsCriticalPoint (collarModel 1) g w} = {Sum.inr z} ∧
      ContMDiff (collarModel 1) 𝓘(ℝ, ℝ) ∞ g ∧ (collarModel 1).IsInteriorPoint
          (M := (C.sum W).carrier)
        (Sum.inr z) ∧ IsCriticalPoint (collarModel 1) g (Sum.inr z) ∧
      chartHessian (collarModel 1) g (Sum.inr z) = chartHessian (collarModel 1) f z := by
  intro C
  obtain ⟨f', hf', hm, hH⟩ := Bordism.exists_isStandardMorse_isModification hf isOpen_univ
    (subset_univ _) (subset_univ _) (subset_univ _) finite_empty fun _ _ => notMem_empty _
  have hz : IsCriticalPoint (collarModel 1) f z := hcrit.ge rfl
  obtain ⟨g, hg, hgc, hgH⟩ := exists_standard_beside R hf'
    ((Set.ext fun w => hm.isCriticalPoint_iff w).trans hcrit)
  have hgz : IsCriticalPoint (collarModel 1) g (Sum.inr z) := hgc.ge rfl
  exact ⟨g, hg, hgc, hg.adapted.isMorse.1, (hg.adapted.isMorse.2 _ hgz).1, hgz,
    hgH.trans (hH z hz)⟩

/-! ### The four models -/

open Canon.Manifold

/-- The second derivative of the height of the band at the saddle. -/
theorem fderiv_fderiv_planeHeight_zero (c : ℝ) (v : ℂ) :
    fderiv ℝ (fderiv ℝ fun w => (1 + c * PantsDomain.logModulus w) / 2) 0 v v =
      -c * (v * v).re := by
  have hd : HasDerivAt (fun w : ℂ ↦ 2 * w / (w ^ 2 - 1)) (-2) 0 :=
    (((hasDerivAt_id (0 : ℂ)).const_mul 2).div (((hasDerivAt_id (0 : ℂ)).pow 2).sub_const 1)
      (by simp)).congr_deriv (by simp)
  have h2 : HasFDerivAt (fderiv ℝ fun w => (1 + c * PantsDomain.logModulus w) / 2)
      (((c / 2) • PantsDomain.reMul).comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (-2 : ℂ)).restrictScalars ℝ)) 0 := by
    refine HasFDerivAt.congr_of_eventuallyEq
      (f := fun w ↦ (c / 2) • PantsDomain.reMul (2 * w / (w ^ 2 - 1))) ?_ ?_
    · exact ((c / 2) • PantsDomain.reMul).hasFDerivAt.comp (0 : ℂ)
        (hd.hasFDerivAt.restrictScalars ℝ)
    · have hw : Continuous fun w : ℂ ↦ w ^ 2 - 1 := by fun_prop
      filter_upwards [hw.continuousAt.eventually_ne (by norm_num : (0 : ℂ) ^ 2 - 1 ≠ 0)] with w hw
      exact (PantsDomain.hasFDerivAt_planeHeight c hw).fderiv
  rw [h2.fderiv]
  simp [PantsDomain.reMul_apply]
  ring

/-- Both kinds of band height have indefinite Hessian at the saddle. -/
theorem exists_chartHessian_height_pos {c : ℝ} (hc : c = 1 ∨ c = -1) :
    (∃ u, chartHessian (collarModel 1) (PantsDomain.height c) PantsDomain.saddle u u < 0) ∧
      ∃ u, 0 < chartHessian (collarModel 1) (PantsDomain.height c) PantsDomain.saddle u u := by
  have h0 : (0 : ℂ) ^ 2 - 1 ≠ 0 := by norm_num
  have hc0 : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  have hH : ∀ v : ℂ, ∃ u, chartHessian (collarModel 1) (PantsDomain.height c)
      PantsDomain.saddle u u = -c * (v * v).re := fun v => by
    obtain ⟨u, hu⟩ := (PantsDomain.domain.bijective_differential_val PantsDomain.saddle).2 v
    refine ⟨u, (chartHessian_comp_apply (g := fun w => (1 + c * PantsDomain.logModulus w) / 2)
      (PantsDomain.isNondegenerateCriticalPoint_height hc0).1
      ((PantsDomain.domain.contMDiff_val _).of_le (WithTop.coe_le_coe.2 le_top))
      ((PantsDomain.contDiffAt_planeHeight c h0).of_le (WithTop.coe_le_coe.2 le_top))
      (by rw [PantsDomain.val_saddle, (PantsDomain.hasFDerivAt_planeHeight c h0).fderiv]; simp)
      u u).trans ?_⟩
    rw [PantsDomain.val_saddle, hu, fderiv_fderiv_planeHeight_zero]
  obtain ⟨u, hu⟩ := hH 1
  obtain ⟨u', hu'⟩ := hH Complex.I
  rcases hc with rfl | rfl
  · exact ⟨⟨u, by rw [hu]; simp⟩, ⟨u', by rw [hu']; simp⟩⟩
  · exact ⟨⟨u', by rw [hu']; simp⟩, ⟨u, by rw [hu]; simp⟩⟩

/-- The pair of pants from two circles beside cylinders: one critical point, one sign of each. -/
theorem exists_standard_pantsMul (R : ClosedOrientedManifold 1) :
    let C := Bordism.cylinder (Diffeomorph.refl (𝓡 1) R.carrier ∞)
      (isOrientationPreserving_id R.orientation)
    ∃ g z, IsStandardMorse (C.sum pantsMul) g ∧
      {w | IsCriticalPoint (collarModel 1) g w} = {z} ∧ HasSignSum (C.sum pantsMul) g z 0 := by
  intro C
  obtain ⟨g, hg, hgc, hs, hi, hz, hH⟩ := exists_standard_of_adapted (W := pantsMul)
    (f := PantsDomain.height 1) (z := PantsDomain.saddle) R
    PantsDomain.isAdaptedMorseFunction_height_one
    (eq_singleton_iff_unique_mem.2 ⟨(PantsDomain.isCriticalPoint_height_iff one_ne_zero).2 rfl,
      fun w hw => (PantsDomain.existsUnique_isCriticalPoint_height one_ne_zero).unique hw
        ((PantsDomain.isCriticalPoint_height_iff one_ne_zero).2 rfl)⟩)
  obtain ⟨⟨u, hu⟩, u', hu'⟩ := exists_chartHessian_height_pos (c := 1) (.inl rfl)
  exact ⟨g, _, hg, hgc, hasSignSum_zero hs hi hz ⟨u, by rw [hH]; exact hu⟩
    ⟨u', by rw [hH]; exact hu'⟩⟩

/-- The pair of pants from one circle beside cylinders: one critical point, one sign of each. -/
theorem exists_standard_pantsComul (R : ClosedOrientedManifold 1) :
    let C := Bordism.cylinder (Diffeomorph.refl (𝓡 1) R.carrier ∞)
      (isOrientationPreserving_id R.orientation)
    ∃ g z, IsStandardMorse (C.sum pantsComul) g ∧
      {w | IsCriticalPoint (collarModel 1) g w} = {z} ∧ HasSignSum (C.sum pantsComul) g z 0 := by
  intro C
  have hc : (-1 : ℝ) ≠ 0 := neg_ne_zero.2 one_ne_zero
  obtain ⟨g, hg, hgc, hs, hi, hz, hH⟩ := exists_standard_of_adapted (W := pantsComul)
    (f := PantsDomain.height (-1)) (z := PantsDomain.saddle) R
    PantsDomain.isAdaptedMorseFunction_height_neg_one
    (eq_singleton_iff_unique_mem.2 ⟨(PantsDomain.isCriticalPoint_height_iff hc).2 rfl,
      fun w hw => (PantsDomain.existsUnique_isCriticalPoint_height hc).unique hw
        ((PantsDomain.isCriticalPoint_height_iff hc).2 rfl)⟩)
  obtain ⟨⟨u, hu⟩, u', hu'⟩ := exists_chartHessian_height_pos (c := -1) (.inr rfl)
  exact ⟨g, _, hg, hgc, hasSignSum_zero hs hi hz ⟨u, by rw [hH]; exact hu⟩
    ⟨u', by rw [hH]; exact hu'⟩⟩

/-- The second derivative of a disc height at the centre has the sign of its coefficient. -/
theorem chartHessian_discHeight_apply {c : ℝ} (hc : c ≠ 0) {z : CollaredDisc}
    (hz : CollaredDisc.val z = 0) (u : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    chartHessian (collarModel 1) (CollaredDisc.height c) z u u =
      c * ‖differential (collarModel 1) 𝓘(ℝ, ℂ) CollaredDisc.val z u‖ ^ 2 := by
  let L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := c • innerSL ℝ
  have hL : fderiv ℝ (fun w : ℂ ↦ (1 + c * ‖w‖ ^ 2) / 2) = L :=
    funext fun w ↦ (CollaredDisc.hasFDerivAt_height c w).fderiv
  have hg : ContDiff ℝ 2 fun w : ℂ ↦ (1 + c * ‖w‖ ^ 2) / 2 :=
    (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).div_const 2
  refine (chartHessian_comp_apply (g := fun w : ℂ ↦ (1 + c * ‖w‖ ^ 2) / 2)
    (CollaredDisc.isNondegenerateCriticalPoint_height hc hz).1
    ((CollaredDisc.contMDiff_val z).of_le (WithTop.coe_le_coe.2 le_top)) hg.contDiffAt
    (by rw [hL, hz, map_zero]) u u).trans ?_
  rw [hL, L.fderiv]
  show c * inner ℝ (differential (collarModel 1) 𝓘(ℝ, ℂ) CollaredDisc.val z u : ℂ) _ = _
  rw [real_inner_self_eq_norm_sq]

/-- The disc out of the circle beside cylinders: one critical point, two minuses. -/
theorem exists_standard_discTo (R : ClosedOrientedManifold 1) :
    let C := Bordism.cylinder (Diffeomorph.refl (𝓡 1) R.carrier ∞)
      (isOrientationPreserving_id R.orientation)
    ∃ g z, IsStandardMorse (C.sum discTo) g ∧
      {w | IsCriticalPoint (collarModel 1) g w} = {z} ∧ HasSignSum (C.sum discTo) g z (-2) := by
  intro C
  have hc : (-1 : ℝ) ≠ 0 := neg_ne_zero.2 one_ne_zero
  obtain ⟨z₀, hz₀, huniq⟩ := CollaredDisc.existsUnique_isCriticalPoint_height hc
  obtain ⟨g, hg, hgc, hs, hi, hz, hH⟩ := exists_standard_of_adapted (W := discTo)
    (f := CollaredDisc.height (-1)) (z := z₀) R
    (by
      have h1 : discTo.inBoundary = CollaredDisc.collar '' {p | p.2 = 0} := Set.ext fun q =>
        ⟨fun ⟨x, hx⟩ => ⟨(x, 0), rfl, hx⟩, fun ⟨⟨x, t⟩, ht, h⟩ => ⟨x, by cases ht; exact h⟩⟩
      have h2 : discTo.outBoundary = ∅ := range_eq_empty _
      rw [h1, h2]
      exact CollaredDisc.isAdaptedMorseFunction_height_neg_one)
    (eq_singleton_iff_unique_mem.2 ⟨hz₀, huniq⟩)
  refine ⟨g, _, hg, hgc, hasSignSum_neg_two hs hi hz fun u => ?_⟩
  rw [hH]
  refine (chartHessian_discHeight_apply hc ((CollaredDisc.isCriticalPoint_height_iff hc).1 hz₀)
    u).trans_le ?_
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

/-- The disc into the circle beside cylinders: one critical point, two pluses. -/
theorem exists_standard_discFrom (R : ClosedOrientedManifold 1) :
    let C := Bordism.cylinder (Diffeomorph.refl (𝓡 1) R.carrier ∞)
      (isOrientationPreserving_id R.orientation)
    ∃ g z, IsStandardMorse (C.sum discFrom) g ∧
      {w | IsCriticalPoint (collarModel 1) g w} = {z} ∧ HasSignSum (C.sum discFrom) g z 2 := by
  intro C
  obtain ⟨z₀, hz₀, huniq⟩ := CollaredDisc.existsUnique_isCriticalPoint_height one_ne_zero
  obtain ⟨g, hg, hgc, hs, hi, hz, hH⟩ := exists_standard_of_adapted (W := discFrom)
    (f := CollaredDisc.height 1) (z := z₀) R
    (by
      have h1 : discFrom.outBoundary = CollaredDisc.collar '' {p | p.2 = 0} := Set.ext fun q =>
        ⟨fun ⟨x, hx⟩ => ⟨(x, 0), rfl, hx⟩, fun ⟨⟨x, t⟩, ht, h⟩ => ⟨x, by cases ht; exact h⟩⟩
      have h2 : discFrom.inBoundary = ∅ := range_eq_empty _
      rw [h1, h2]
      exact CollaredDisc.isAdaptedMorseFunction_height_one)
    (eq_singleton_iff_unique_mem.2 ⟨hz₀, huniq⟩)
  refine ⟨g, _, hg, hgc, hasSignSum_two hs hi hz fun u => ?_⟩
  rw [hH]
  exact le_of_le_of_eq (by positivity)
    (chartHessian_discHeight_apply one_ne_zero
      ((CollaredDisc.isCriticalPoint_height_iff one_ne_zero).1 hz₀) u).symm

end TQFT

end Canon
