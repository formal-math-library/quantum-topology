/-
Diffeotopies of space which keep a half-space.
-/
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeotopy

/-!
# Diffeotopies of space which keep a half-space

A supported diffeotopy of space keeps the half-space of negative zeroth coordinate when each of
its members carries that half-space and its complement into themselves. Linear maps of positive
determinant which keep the half-space, and germs of maps which keep it, scaled down enough, agree
on a given ball with the end of one. This is the disc theorem relative to a plane.

## Main definitions

* `HandleCalculus.Bends.IsHalfDiffeotopic`: the end of such a diffeotopy.

## Main results

* `HandleCalculus.Bends.mem_halfExtendable_of_det_pos`: linear maps;
* `HandleCalculus.Bends.exists_isHalfDiffeotopic_germ`: germs.
-/

noncomputable section

open Set Filter Function Metric
open scoped ContDiff Topology NNReal

namespace HandleCalculus.Bends

open Canon

/-- Three-dimensional space. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- `G` is the end of a supported diffeotopy all whose members keep the half-space of negative
zeroth coordinate and its complement. -/
def IsHalfDiffeotopic (G : R3 → R3) : Prop :=
  ∃ (g : ℝ → R3 → R3) (C : Set R3), IsCompact C ∧
    ContDiff ℝ ∞ (fun p : ℝ × R3 => g p.1 p.2) ∧
    (∀ s q, q ∉ C → g s q = q) ∧ (∀ q, g 0 q = q) ∧ g 1 = G ∧ (∀ s, Injective (g s)) ∧
    (∀ s q, Injective (fderiv ℝ (g s) q)) ∧ ∀ s q, (g s q 0 < 0 ↔ q 0 < 0)

/-- The identity keeps the half-space. -/
theorem isHalfDiffeotopic_id : IsHalfDiffeotopic id :=
  ⟨fun _ => id, ∅, isCompact_empty, contDiff_snd, fun _ _ _ => rfl, fun _ => rfl, rfl,
    fun _ => injective_id, fun _ q => by rw [fderiv_id]; exact injective_id, fun _ _ => Iff.rfl⟩

/-- Ends of diffeotopies keeping the half-space compose. -/
theorem IsHalfDiffeotopic.comp {G H : R3 → R3} (hG : IsHalfDiffeotopic G)
    (hH : IsHalfDiffeotopic H) : IsHalfDiffeotopic (G ∘ H) := by
  obtain ⟨g, C, hC, hg, hgC, hg0, rfl, hgi, hgd, hgs⟩ := hG
  obtain ⟨h, D, hD, hh, hhD, hh0, rfl, hhi, hhd, hhs⟩ := hH
  refine ⟨fun s => g s ∘ h s, C ∪ D, hC.union hD, hg.comp (contDiff_fst.prodMk hh),
    fun s q hq => ?_, fun q => ?_, rfl, fun s => (hgi s).comp (hhi s), fun s q => ?_,
    fun s q => (hgs s _).trans (hhs s q)⟩
  · simp only [mem_union, not_or] at hq
    show g s (h s q) = q
    rw [hhD s q hq.2, hgC s q hq.1]
  · show g 0 (h 0 q) = q
    rw [hh0, hg0]
  · show Injective (fderiv ℝ (g s ∘ h s) q)
    have dg : Differentiable ℝ (g s) :=
      (hg.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have dh : Differentiable ℝ (h s) :=
      (hh.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    rw [fderiv_comp q (dg _) (dh _)]
    exact (hgd s _).comp (hhd s q)

/-- The point of the plane below or above a point. -/
def planeFoot (q : R3) : R3 := !₂[0, q 1, q 2]

/-- The foot of a point lies in the plane, at the distance of the zeroth coordinate. -/
theorem planeFoot_spec (q : R3) : planeFoot q 0 = 0 ∧ ‖q - planeFoot q‖ = |q 0| := by
  refine ⟨by simp [planeFoot], ?_⟩
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [planeFoot, Real.sqrt_sq_eq_abs]

/-- A small displacement along the plane at its points keeps the half-space. -/
theorem add_smul_neg_iff {X : R3 → R3} (hX : ContDiff ℝ ∞ X)
    (hsmall : ∀ x, ‖fderiv ℝ X x‖₊ ≤ 1 / 2) (h0 : ∀ q : R3, q 0 = 0 → X q 0 = 0) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) (q : R3) : (q + c • X q) 0 < 0 ↔ q 0 < 0 := by
  have hlip : LipschitzWith (1 / 2) X :=
    lipschitzWith_of_nnnorm_fderiv_le (hX.differentiable (by simp)) hsmall
  obtain ⟨hf0, hfn⟩ := planeFoot_spec q
  have h1 : |X q 0| ≤ 1 / 2 * |q 0| := by
    calc |X q 0| = |(X q - X (planeFoot q)) 0| := by simp [h0 _ hf0]
      _ ≤ ‖X q - X (planeFoot q)‖ := PiLp.norm_apply_le (X q - X (planeFoot q)) 0
      _ ≤ 1 / 2 * |q 0| := by rw [← hfn]; simpa using hlip.norm_sub_le q (planeFoot q)
  have h2 := abs_le.1 h1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases lt_trichotomy (q 0) 0 with hq | hq | hq
  · rw [abs_of_neg hq] at h2
    exact iff_of_true (by nlinarith [hc.1, hc.2]) hq
  · simp [hq, h0 q hq]
  · rw [abs_of_pos hq] at h2
    exact iff_of_false (by nlinarith [hc.1, hc.2]) (not_lt.2 hq.le)

/-- A small compactly supported displacement along the plane at its points is the end of a
diffeotopy keeping the half-space. -/
theorem isHalfDiffeotopic_add {X : R3 → R3} (hX : ContDiff ℝ ∞ X)
    (hsmall : ∀ x, ‖fderiv ℝ X x‖₊ ≤ 1 / 2) (hsupp : HasCompactSupport X)
    (h0 : ∀ q : R3, q 0 = 0 → X q 0 = 0) : IsHalfDiffeotopic fun x => x + X x := by
  obtain ⟨T, U, hT, hU, hUT, -, hTX⟩ := exists_displacement_family hX hsmall
  refine ⟨T, tsupport X, hsupp, hT, fun s q hq => ?_, fun q => ?_, funext fun q => ?_,
    fun s => LeftInverse.injective (hUT s), fun s q => ?_, fun s q => ?_⟩
  · simp [hTX, image_eq_zero_of_notMem_tsupport hq]
  · simp [hTX, Real.smoothTransition.zero]
  · simp [hTX, Real.smoothTransition.one]
  · have hTs : Differentiable ℝ (T s) :=
      (hT.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have hUs : Differentiable ℝ (U s) :=
      (hU.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have e : fderiv ℝ (U s) (T s q) ∘L fderiv ℝ (T s) q = ContinuousLinearMap.id ℝ R3 := by
      rw [← fderiv_comp q (hUs _) (hTs q), show U s ∘ T s = id from funext (hUT s), fderiv_id]
    exact LeftInverse.injective fun v => DFunLike.congr_fun e v
  · rw [hTX]
    exact add_smul_neg_iff hX hsmall h0
      ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩ q

/-- A map close to zero in the first derivative, along the plane at its points and vanishing at the
origin, is added to the identity on a ball by a diffeotopy keeping the half-space. -/
theorem exists_bound_isHalfDiffeotopic_add :
    ∃ η : ℝ, 0 < η ∧ ∀ R : ℝ, 0 < R → ∀ h : R3 → R3, ContDiffOn ℝ ∞ h (ball 0 (3 * R)) →
      h 0 = 0 → (∀ q ∈ closedBall (0 : R3) (2 * R), q 0 = 0 → h q 0 = 0) →
      (∀ x ∈ closedBall (0 : R3) (2 * R), ‖fderiv ℝ h x‖ ≤ η) →
      ∃ G, IsHalfDiffeotopic G ∧ ∀ x ∈ closedBall (0 : R3) R, G x = x + h x := by
  obtain ⟨η, hη, hbound⟩ := LocalDiffeotopy.exists_bound_exists_small_displacement (W := R3)
  refine ⟨η, hη, fun R hR h hh h0 hp hb => ?_⟩
  obtain ⟨X, hX, hsmall, hzero, hmul, hXh⟩ := hbound R hR h hh h0 hb
  refine ⟨_, isHalfDiffeotopic_add hX hsmall
    (HasCompactSupport.intro (isCompact_closedBall _ _) hzero) fun q hq => ?_,
    fun x hx => by rw [hXh x hx]⟩
  by_cases hqb : q ∈ closedBall (0 : R3) (2 * R)
  · obtain ⟨c, -, hc⟩ := hmul q
    simp [hc, hp q hqb hq]
  · simp [hzero q hqb]

/-- The linear maps that agree on every ball with the end of a diffeotopy keeping the
half-space. -/
def halfExtendable : Set (R3 →L[ℝ] R3) :=
  {A | ∀ R : ℝ, ∃ G, IsHalfDiffeotopic G ∧ ∀ x ∈ closedBall (0 : R3) R, G x = A x}

/-- These maps are closed under composition. -/
theorem mul_mem_halfExtendable {A B : R3 →L[ℝ] R3} (hA : A ∈ halfExtendable)
    (hB : B ∈ halfExtendable) : A * B ∈ halfExtendable := fun R => by
  obtain ⟨G, hG, hGe⟩ := hB R
  obtain ⟨H, hH, hHe⟩ := hA (‖B‖ * R)
  refine ⟨H ∘ G, hH.comp hG, fun x hx => ?_⟩
  rw [comp_apply, hGe x hx, hHe]
  · rfl
  · exact mem_closedBall_zero_iff.2 (B.le_opNorm_of_le (mem_closedBall_zero_iff.1 hx))

/-- A linear map close to the identity which keeps the plane is extendable. -/
theorem eventually_mem_halfExtendable :
    ∀ᶠ A : R3 →L[ℝ] R3 in 𝓝 1, (∀ q, q 0 = 0 → A q 0 = 0) → A ∈ halfExtendable := by
  obtain ⟨η, hη, h⟩ := exists_bound_isHalfDiffeotopic_add
  filter_upwards [closedBall_mem_nhds (1 : R3 →L[ℝ] R3) hη] with A hA hp R
  obtain ⟨G, hG, hGe⟩ := h (max R 1) (by positivity) (fun x => A x - x)
    (A.contDiff.sub contDiff_id).contDiffOn (by simp) (fun q _ hq => by simp [hp q hq, hq])
    fun x _ => by
      rw [show fderiv ℝ (fun x => A x - x) x = A - 1 from
        (A.hasFDerivAt.sub (hasFDerivAt_id x)).fderiv]
      exact (dist_eq_norm A 1).symm.trans_le hA
  refine ⟨G, hG, fun x hx => ?_⟩
  rw [hGe x (closedBall_subset_closedBall (le_max_left _ _) hx)]
  exact add_sub_cancel x (A x)

/-- Along a continuous path of invertible maps keeping the plane extendability does not change. -/
theorem mem_halfExtendable_of_path {γ : C(unitInterval, (R3 →L[ℝ] R3)ˣ)}
    (hγ : ∀ t (q : R3), q 0 = 0 → (γ t : R3 →L[ℝ] R3) q 0 = 0)
    (h0 : (γ 0 : R3 →L[ℝ] R3) ∈ halfExtendable) : (γ 1 : R3 →L[ℝ] R3) ∈ halfExtendable := by
  have hinv : ∀ t (q : R3), q 0 = 0 → (((γ t)⁻¹ : (R3 →L[ℝ] R3)ˣ) : R3 →L[ℝ] R3) q 0 = 0 := by
    intro t q hq
    let P : Submodule ℝ R3 :=
      LinearMap.ker (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).toLinearMap
    have hmem : ∀ v : R3, v ∈ P ↔ v 0 = 0 := fun v => by simp [P]
    let f : P →ₗ[ℝ] P := ((γ t : R3 →L[ℝ] R3).toLinearMap.domRestrict P).codRestrict P
      fun v => (hmem _).2 (hγ t v ((hmem v).1 v.2))
    have hfinj : Injective f := fun a b hab => Subtype.ext <| by
      have h := congrArg (fun x : P => (((γ t)⁻¹ : (R3 →L[ℝ] R3)ˣ) : R3 →L[ℝ] R3) x) hab
      simpa [f, ← mul_apply_eq_comp] using h
    obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hfinj ⟨q, (hmem q).2 hq⟩
    have hv' : (γ t : R3 →L[ℝ] R3) v = q := congrArg Subtype.val hv
    rw [← hv', ← mul_apply_eq_comp, Units.inv_mul]
    exact (hmem v).1 v.2
  let S : Set unitInterval := {t | (γ t : R3 →L[ℝ] R3) ∈ halfExtendable}
  have hev : ∀ t, ∀ᶠ s in 𝓝 t, (γ s * (γ t)⁻¹ : (R3 →L[ℝ] R3)ˣ).val ∈ halfExtendable ∧
      (γ t * (γ s)⁻¹ : (R3 →L[ℝ] R3)ˣ).val ∈ halfExtendable := fun t => by
    have c1 : Continuous fun s => (γ s * (γ t)⁻¹ : (R3 →L[ℝ] R3)ˣ).val :=
      Units.continuous_val.comp (γ.continuous.mul continuous_const)
    have c2 : Continuous fun s => (γ t * (γ s)⁻¹ : (R3 →L[ℝ] R3)ˣ).val :=
      Units.continuous_val.comp (continuous_const.mul γ.continuous.inv)
    filter_upwards [(c1.tendsto' t 1 (by simp)).eventually eventually_mem_halfExtendable,
      (c2.tendsto' t 1 (by simp)).eventually eventually_mem_halfExtendable] with s h1 h2
    refine ⟨h1 fun q hq => ?_, h2 fun q hq => ?_⟩
    · exact hγ s _ (hinv t q hq)
    · exact hγ t _ (hinv s q hq)
  have hS : IsClopen S := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun t (ht : t ∈ Sᶜ) =>
        (hev t).mono fun s hs (hmem : s ∈ S) => ht ?_⟩,
      isOpen_iff_mem_nhds.2 fun t (ht : t ∈ S) => (hev t).mono fun s hs => ?_⟩
    · have := mul_mem_halfExtendable hs.2 hmem
      show ((γ t : (R3 →L[ℝ] R3)ˣ) : R3 →L[ℝ] R3) ∈ halfExtendable
      simpa only [← Units.val_mul, inv_mul_cancel_right] using this
    · have := mul_mem_halfExtendable hs.1 ht
      show ((γ s : (R3 →L[ℝ] R3)ˣ) : R3 →L[ℝ] R3) ∈ halfExtendable
      simpa only [← Units.val_mul, inv_mul_cancel_right] using this
  exact (hS.eq_univ ⟨0, h0⟩).ge (mem_univ (1 : unitInterval))

/-- A linear map of positive determinant which keeps the plane and the side of the zeroth
coordinate agrees on every ball with the end of a diffeotopy keeping the half-space. -/
theorem mem_halfExtendable_of_det_pos {A : R3 →L[ℝ] R3} {c : ℝ} (hc : 0 < c)
    (hA0 : ∀ q, A q 0 = c * q 0) (hA : 0 < LinearMap.det A.toLinearMap) :
    A ∈ halfExtendable := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let Φ : Matrix (Fin 3) (Fin 3) ℝ →ₐ[ℝ] (R3 →L[ℝ] R3) :=
    (Module.End.toContinuousLinearMap R3).toAlgHom.comp (Matrix.toLinAlgEquiv b).toAlgHom
  have hΦ : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ.toLinearMap
  set M := LinearMap.toMatrixAlgEquiv b A.toLinearMap
  have hMA : Φ M = A := by
    ext v : 1
    simp [Φ, M]
    rfl
  have hM0 : ∀ j, M 0 j = if j = 0 then c else 0 := fun j => by
    have := hA0 (EuclideanSpace.single j 1)
    simp only [PiLp.single_apply, mul_ite, mul_one, mul_zero] at this
    simp only [M, LinearMap.toMatrixAlgEquiv_apply, b, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rw [show (A.toLinearMap (EuclideanSpace.single j 1)) = A (EuclideanSpace.single j 1) from rfl,
      this]
    exact if_congr eq_comm rfl rfl
  set M' : Matrix (Fin 2) (Fin 2) ℝ := !![M 1 1, M 1 2; M 2 1, M 2 2]
  have hdet : M.det = c * M'.det := by
    simp [Matrix.det_fin_three, Matrix.det_fin_two, M', hM0]
    ring
  have hM' : 0 < M'.det := by
    have : 0 < M.det := by simpa [M, LinearMap.toMatrixAlgEquiv, LinearMap.det_toMatrix] using hA
    rw [hdet] at this
    exact (mul_pos_iff_of_pos_left hc).1 this
  obtain ⟨γ', hγ'⟩ := (joinedIn_det_ne_zero_one hM').symm
  set N : unitInterval → Matrix (Fin 3) (Fin 3) ℝ := fun t =>
    !![(1 - (t : ℝ)) + t * c, 0, 0;
      t * M 1 0, γ' t 0 0, γ' t 0 1;
      t * M 2 0, γ' t 1 0, γ' t 1 1] with hN
  have hNc : Continuous N := by
    have h := γ'.continuous
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [hN] <;> fun_prop
  have hNdet : ∀ t, (N t).det ≠ 0 := fun t => by
    have h : (N t).det = ((1 - (t : ℝ)) + t * c) * (γ' t).det := by
      simp [hN, Matrix.det_fin_three, Matrix.det_fin_two]
      ring
    rw [h]
    refine mul_ne_zero (ne_of_gt ?_) (hγ' t)
    rcases eq_or_lt_of_le t.2.1 with ht | ht
    · rw [← ht]; norm_num
    · nlinarith [t.2.2, mul_pos ht hc]
  have hu : ∀ t, IsUnit (Φ (N t)) := fun t =>
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hNdet t))).map Φ
  let δ : C(unitInterval, (R3 →L[ℝ] R3)ˣ) :=
    ⟨fun t => (hu t).unit, continuous_iff_continuousAt.2 fun t => by
      refine (Units.isOpenEmbedding_val.isInducing.continuousAt_iff).2 ?_
      exact (hΦ.comp hNc).continuousAt⟩
  have hplane : ∀ t (q : R3), q 0 = 0 → (δ t : R3 →L[ℝ] R3) q 0 = 0 := fun t q hq => by
    have : (δ t : R3 →L[ℝ] R3) q = Matrix.toEuclideanLin (N t) q := by
      simp [δ, Φ, b, Matrix.toLpLin_eq_toLin]
      rfl
    simp [this, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, hN, hq]
  have hN1 : N 1 = M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hN, hM0, M']
  have hN0 : N 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hN]
  have h1 : ((δ 1 : (R3 →L[ℝ] R3)ˣ) : R3 →L[ℝ] R3) = A := by
    show Φ (N 1) = A
    rw [hN1, hMA]
  rw [← h1]
  refine mem_halfExtendable_of_path hplane fun R => ⟨id, isHalfDiffeotopic_id, fun x _ => ?_⟩
  show x = Φ (N 0) x
  rw [hN0, map_one]
  rfl

/-- The derivative at the origin of a map which keeps the sides of the plane near the origin keeps
the plane and multiplies the zeroth coordinate by a number which is not negative. -/
theorem exists_fderiv_apply_zero {f : R3 → R3} (hf : DifferentiableAt ℝ f 0) (h0 : f 0 = 0)
    (hside : ∀ᶠ q in 𝓝 (0 : R3), (f q 0 < 0 ↔ q 0 < 0) ∧ (q 0 = 0 → f q 0 = 0)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ q, fderiv ℝ f 0 q 0 = c * q 0 := by
  have hline : ∀ v : R3, HasDerivAt (fun t : ℝ => f (t • v) 0) (fderiv ℝ f 0 v 0) 0 := fun v => by
    have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).smul_const v) (by simp)
    have h' := ((EuclideanSpace.proj 0 : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h)
    simpa [comp_def] using h'
  have hev : ∀ v : R3, ∀ᶠ t : ℝ in 𝓝 0, (f (t • v) 0 < 0 ↔ (t • v) 0 < 0) ∧
      ((t • v) 0 = 0 → f (t • v) 0 = 0) := fun v =>
    ((continuous_id.smul continuous_const).tendsto' (0 : ℝ) 0 (by simp)).eventually hside
  have hplane : ∀ v : R3, v 0 = 0 → fderiv ℝ f 0 v 0 = 0 := fun v hv => by
    refine (hline v).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hev v] with t ht
    exact ht.2 (by simp [hv])
  set e : R3 := EuclideanSpace.single 0 1
  refine ⟨fderiv ℝ f 0 e 0, ?_, fun q => ?_⟩
  · by_contra! hneg
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, f (t • e) 0 < 0 := by
      have h := hasDerivAt_iff_tendsto_slope.1 (hline e)
      have h' := (h.mono_left (nhdsWithin_mono 0 fun t (ht : 0 < t) => ne_of_gt ht)).eventually
        (eventually_lt_nhds hneg)
      filter_upwards [h', self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
      rw [slope_def_field] at ht
      simp only [zero_smul, h0, PiLp.zero_apply, sub_zero] at ht
      exact (div_neg_iff.1 ht).resolve_left (fun h => absurd ht0 (not_lt.2 h.2.le)) |>.1
    obtain ⟨t, ⟨ht, ht0⟩, ht'⟩ :=
      ((hlt.and self_mem_nhdsWithin).and ((hev e).filter_mono nhdsWithin_le_nhds)).exists
    have := ht'.1.1 ht
    simp [e] at this
    linarith [show (0 : ℝ) < t from ht0]
  · have hq : q = q 0 • e + planeFoot q := by
      ext i
      fin_cases i <;> simp [e, planeFoot]
    conv_lhs => rw [hq]
    simp [hplane _ (planeFoot_spec q).1]
    ring

/-- A germ at the origin of positive Jacobian keeping the sides of the plane, scaled down enough,
agrees on a given ball with the end of a diffeotopy keeping the half-space. -/
theorem exists_isHalfDiffeotopic_germ {f : R3 → R3} {O : Set R3} (hO : IsOpen O)
    (h0O : (0 : R3) ∈ O) (hf : ContDiffOn ℝ ∞ f O) (h0 : f 0 = 0)
    (hside : ∀ q ∈ O, (f q 0 < 0 ↔ q 0 < 0) ∧ (q 0 = 0 → f q 0 = 0))
    (hdet : 0 < LinearMap.det (fderiv ℝ f 0).toLinearMap) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ G, IsHalfDiffeotopic G ∧
      ∀ x ∈ closedBall (0 : R3) R, G x = f (δ • x) := by
  obtain ⟨η, hη, hadd⟩ := exists_bound_isHalfDiffeotopic_add
  set A := fderiv ℝ f 0 with hAdef
  obtain ⟨c, hc0, hAc⟩ := exists_fderiv_apply_zero
    ((hf.contDiffAt (hO.mem_nhds h0O)).differentiableAt (by simp)) h0
    (eventually_of_mem (hO.mem_nhds h0O) hside)
  obtain ⟨B, hBA⟩ : ∃ B : R3 →L[ℝ] R3, (∀ v, A (B v) = v) ∧ ∀ v, B (A v) = v := by
    let e := (LinearMap.equivOfDetNeZero A.toLinearMap hdet.ne').toContinuousLinearEquiv
    exact ⟨e.symm.toContinuousLinearMap, e.apply_symm_apply, e.symm_apply_apply⟩
  have hc : 0 < c := hc0.lt_of_ne fun h => by
    have := congrArg (fun v : R3 => v 0) (hBA.1 (EuclideanSpace.single 0 1))
    simp [A] at this
    rw [hAc, ← h, zero_mul] at this
    simp at this
  have hB : ∀ q, B q 0 = c⁻¹ * q 0 := fun q => by
    have := congrArg (fun v : R3 => v 0) (hBA.1 q)
    simp only [A] at this
    rw [hAc] at this
    rw [← this, inv_mul_cancel_left₀ hc.ne']
  have hcont : ContinuousAt (fun y => ‖B.comp (fderiv ℝ f y) - 1‖) 0 := by
    have := (hf.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt (hO.mem_nhds h0O)
    exact (((ContinuousLinearMap.compL ℝ _ _ _ B).continuous.continuousAt.comp this).sub
      continuousAt_const).norm
  have hz : ‖B.comp (fderiv ℝ f 0) - 1‖ < η := by
    rw [show B.comp (fderiv ℝ f 0) = 1 from ContinuousLinearMap.ext hBA.2, sub_self, norm_zero]
    exact hη
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.eventually_nhds_iff_ball.1
    ((hcont.eventually_lt continuousAt_const hz).and (hO.eventually_mem h0O))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < ρ / (3 * R) by positivity))]
    with δ (hδ0 : 0 < δ) (hδ : δ < ρ / (3 * R))
  have hmem : ∀ x ∈ ball (0 : R3) (3 * R), δ • x ∈ ball 0 ρ := fun x hx => by
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg hδ0.le]
    calc δ * ‖x‖ ≤ δ * (3 * R) := mul_le_mul_of_nonneg_left hx.le hδ0.le
      _ < ρ := (lt_div_iff₀ (by positivity)).1 hδ
  set h : R3 → R3 := fun x => δ⁻¹ • B (f (δ • x)) - x with hdef
  have hsm : ContDiffOn ℝ ∞ h (ball 0 (3 * R)) :=
    ((B.contDiff.comp_contDiffOn (hf.comp (contDiff_id.const_smul δ).contDiffOn
      fun x hx => (hρsub _ (hmem x hx)).2)).const_smul δ⁻¹).sub contDiffOn_id
  have hp : ∀ q ∈ closedBall (0 : R3) (2 * R), q 0 = 0 → h q 0 = 0 := fun q hq hq0 => by
    have hy := hρsub _ (hmem q (closedBall_subset_ball (by linarith) hq))
    simp [hdef, hB, (hside _ hy.2).2 (by simp [hq0]), hq0]
  have hd : ∀ x ∈ closedBall (0 : R3) (2 * R), ‖fderiv ℝ h x‖ ≤ η := by
    intro x hx
    have hy := hρsub _ (hmem x (closedBall_subset_ball (by linarith) hx))
    have hfd : HasFDerivAt f (fderiv ℝ f (δ • x)) (δ • x) :=
      ((hf.contDiffAt (hO.mem_nhds hy.2)).differentiableAt (by simp)).hasFDerivAt
    have : HasFDerivAt h (B.comp (fderiv ℝ f (δ • x)) - 1) x := by
      refine (((B.hasFDerivAt.comp x (hfd.comp x ((hasFDerivAt_id x).const_smul δ))).const_smul
        δ⁻¹).sub (hasFDerivAt_id x)).congr_fderiv ?_
      ext v : 1
      simp [smul_smul, inv_mul_cancel₀ hδ0.ne']
    rw [this.fderiv]
    exact hy.1.le
  obtain ⟨G, hG, hGe⟩ := hadd R hR h hsm (by simp [hdef, h0]) hp hd
  have hδA : δ • A ∈ halfExtendable := by
    refine mem_halfExtendable_of_det_pos (c := δ * c) (mul_pos hδ0 hc)
      (fun q => by simp [A, hAc]; ring) ?_
    rw [show (δ • A).toLinearMap = δ • A.toLinearMap from rfl, LinearMap.det_smul]
    exact mul_pos (pow_pos hδ0 _) hdet
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
    (f := fun x => x + h x)
    (continuousOn_id.add (hsm.continuousOn.mono (closedBall_subset_ball (by linarith))))
  obtain ⟨H, hH, hHe⟩ := hδA C
  refine ⟨H ∘ G, hH.comp hG, fun x hx => ?_⟩
  rw [comp_apply, hGe x hx, hHe _ (mem_closedBall_zero_iff.2 (hC x hx))]
  simp [hdef, smul_smul, hBA.1, inv_mul_cancel₀ hδ0.ne']

end HandleCalculus.Bends

end
