/-
A field and a function on a hypersurface continued along the normal line.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Morse
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.GluedFlow
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.PseudoGradient

/-!
# Across a hypersurface

A field tangent to a hypersurface becomes, with a normal rate, one along which a function
vanishing on the hypersurface rises on its positive side.  At a linear zero in a chart the normal
rate one gives a linear zero of the same index, and a function non-degenerate on the hypersurface
plus the square of the normal coordinate is non-degenerate.

## Main definitions

* `HandleCalculus.joinLine`: four coordinates from three and one.

## Main results

* `HandleCalculus.exists_normal_rate`: the function rises.
* `HandleCalculus.isLinearZero_joinLine`: the linear zero.
* `HandleCalculus.isNondegenerateCriticalPoint_joinLine`: the non-degenerate critical point.
-/

open Set Filter Metric Topology Function
open Canon (IsLinearZero IsNondegenerateCriticalPoint morseSign linField differential)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- Four coordinates from three and a last one. -/
def joinLine : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => WithLp.toLp 2 (Fin.snoc (fun l => q.1 l) q.2)
      invFun := fun u => (WithLp.toLp 2 (fun l : Fin 3 => u l.castSucc), u 3)
      map_add' := fun p q => by ext i; fin_cases i <;> simp [Fin.snoc]
      map_smul' := fun a q => by ext i; fin_cases i <;> simp [Fin.snoc]
      left_inv := fun q => by
        refine Prod.ext ?_ ?_
        · ext l; fin_cases l <;> simp [Fin.snoc] <;> rfl
        · simp [Fin.snoc]
      right_inv := fun u => by ext i; fin_cases i <;> simp [Fin.snoc] }

/-- The first three coordinates of a joined vector. -/
theorem joinLine_castSucc (q : EuclideanSpace ℝ (Fin 3) × ℝ) (l : Fin 3) :
    joinLine q l.castSucc = q.1 l := by
  fin_cases l <;> simp [joinLine, Fin.snoc] <;> rfl

/-- The last coordinate of a joined vector. -/
theorem joinLine_last (q : EuclideanSpace ℝ (Fin 3) × ℝ) : joinLine q 3 = q.2 := by
  simp [joinLine, Fin.snoc]

/-- Of index at most three the linear field is the linear field of three coordinates and the
identity of the last. -/
theorem linField_joinLine {i : ℕ} (hi : i ≤ 3) (q : EuclideanSpace ℝ (Fin 3) × ℝ) :
    linField i (joinLine q) = joinLine (linField i q.1, q.2) := by
  ext l
  refine Fin.lastCases ?_ (fun l => ?_) l
  · rw [Canon.linField_apply, show (Fin.last 3 : Fin 4) = 3 from rfl, joinLine_last, joinLine_last]
    simp [morseSign, not_lt.2 hi]
  · rw [Canon.linField_apply, joinLine_castSucc, joinLine_castSucc, Canon.linField_apply]
    simp [morseSign]

section Rate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E × ℝ → ℝ} {a : E} {W : E → E}

/-- A function vanishing on a hyperplane and rising across it rises on the positive side along a
tangent field with a normal rate; where the field vanishes the rate one will do. -/
theorem exists_normal_rate (hg : ContDiffAt ℝ 2 g (a, 0)) (hz : ∀ᶠ v in 𝓝 a, g (v, 0) = 0)
    (hd : 0 < fderiv ℝ g (a, 0) (0, 1)) (hW : ContinuousAt W a) :
    ∃ κ₀ : ℝ, (W a = 0 → κ₀ ≤ 1) ∧ ∀ κ, κ₀ ≤ κ → 0 < κ →
      ∀ᶠ z in 𝓝 (a, (0 : ℝ)), 0 < z.2 → 0 < fderiv ℝ g z (W z.1, κ * z.2) := by
  have hg' : ContDiffAt ℝ 1 (fderiv ℝ g) (a, 0) := hg.fderiv_right (by norm_num)
  obtain ⟨K, t, ht, hlip⟩ := hg'.exists_lipschitzOnWith
  set m : ℝ := fderiv ℝ g (a, 0) (0, 1) / 2 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  classical
  set κ₀ : ℝ := if W a = 0 then 1 else K * (‖W a‖ + 1) / m + 1
  refine ⟨κ₀, fun h0 => by simp [κ₀, h0], fun κ hκ hκ0 => ?_⟩
  have hWb : ∀ᶠ v in 𝓝 a, (K : ℝ) * ‖W v‖ < κ * m := by
    refine (continuousAt_const.mul hW.norm).eventually_lt continuousAt_const ?_
    by_cases h0 : W a = 0
    · simp [h0, mul_pos hκ0 hm0]
    · have h1 : K * (‖W a‖ + 1) / m + 1 ≤ κ := by simpa [κ₀, h0] using hκ
      have h2 : K * (‖W a‖ + 1) / m < κ := by linarith
      rw [div_lt_iff₀ hm0] at h2
      show (K : ℝ) * ‖W a‖ < κ * m
      nlinarith [K.coe_nonneg, norm_nonneg (W a)]
  have hfib : Continuous fun z : E × ℝ => ((z.1, (0 : ℝ)) : E × ℝ) :=
    continuous_fst.prodMk continuous_const
  have hbase : ∀ᶠ z in 𝓝 (a, (0 : ℝ)), (z.1, (0 : ℝ)) ∈ t ∧
      DifferentiableAt ℝ g (z.1, 0) :=
    (hfib.tendsto' (a, (0 : ℝ)) _ rfl).eventually
      ((show ∀ᶠ z in 𝓝 (a, (0 : ℝ)), z ∈ t from ht).and ((hg.eventually (by simp)).mono fun z hz => hz.differentiableAt (by simp)))
  have hside : ∀ᶠ z in 𝓝 (a, (0 : ℝ)), m < fderiv ℝ g z (0, 1) :=
    (((hg'.continuousAt).clm_apply continuousAt_const)).eventually_const_lt (by rw [hm]; linarith)
  filter_upwards [ht, hbase, hside, (continuous_fst.tendsto' (a, (0 : ℝ)) _ rfl).eventually
    (hWb.and hz.eventually_nhds)] with z hzt ⟨hz0t, hz0d⟩ hzs ⟨hzW, hzz⟩ hpos
  have hflat : fderiv ℝ g (z.1, 0) (W z.1, 0) = 0 := by
    have hline : HasFDerivAt (fun v : E => g (v, 0))
        ((fderiv ℝ g (z.1, 0)).comp ((ContinuousLinearMap.id ℝ E).prod 0)) z.1 :=
      hz0d.hasFDerivAt.comp z.1 ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const (0 : ℝ) z.1))
    have := hline.unique ((hasFDerivAt_const (0 : ℝ) z.1).congr_of_eventuallyEq hzz)
    simpa using DFunLike.congr_fun this (W z.1)
  have hbound : |fderiv ℝ g z (W z.1, 0)| ≤ K * z.2 * ‖W z.1‖ := by
    calc |fderiv ℝ g z (W z.1, 0)| = |(fderiv ℝ g z - fderiv ℝ g (z.1, 0)) (W z.1, 0)| := by
          rw [sub_apply, hflat, sub_zero]
      _ ≤ ‖fderiv ℝ g z - fderiv ℝ g (z.1, 0)‖ * ‖((W z.1, 0) : E × ℝ)‖ :=
          (Real.norm_eq_abs _).symm.trans_le (ContinuousLinearMap.le_opNorm _ _)
      _ ≤ K * z.2 * ‖W z.1‖ := by
          refine mul_le_mul (((hlip.norm_sub_le hzt hz0t)).trans (le_of_eq ?_)) (by simp)
            (norm_nonneg _) (by positivity)
          simp [Prod.norm_def, abs_of_pos hpos, hpos.le]
  have hsplit : fderiv ℝ g z (W z.1, κ * z.2) =
      fderiv ℝ g z (W z.1, 0) + κ * z.2 * fderiv ℝ g z (0, 1) := by
    rw [show ((W z.1, κ * z.2) : E × ℝ) = (W z.1, 0) + (κ * z.2) • ((0 : E), (1 : ℝ)) by simp,
      map_add, map_smul, smul_eq_mul]
  rw [hsplit]
  have h1 := neg_le_of_abs_le hbound
  have h2 : κ * z.2 * m < κ * z.2 * fderiv ℝ g z (0, 1) :=
    mul_lt_mul_of_pos_left hzs (mul_pos hκ0 hpos)
  nlinarith [mul_lt_mul_of_pos_right hzW hpos]

end Rate

section Zero

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

omit [IsManifold (𝓡 4) ∞ M] in
/-- The linear field on its own space has a linear zero at the origin. -/
theorem isLinearZero_linField {n i : ℕ} (hi : i ≤ n) :
    IsLinearZero (fun u : EuclideanSpace ℝ (Fin n) => linField i u) 0 i := by
  refine ⟨hi, OpenPartialHomeomorph.refl _, IsManifold.subset_maximalAtlas (by simp), mem_univ _,
    rfl, fun u _ l => ?_⟩
  show differential (𝓡 n) (𝓡 n) id u (linField i u) l = morseSign i l * u l
  rw [Canon.differential, mfderiv_id]
  exact Canon.linField_apply i u l

/-- A field which in coordinates is linear on the hyperplane and the identity across it has a
linear zero of the index of the hyperplane. -/
theorem isLinearZero_joinLine {i : ℕ} (hi : i ≤ 3) {θ : EuclideanSpace ℝ (Fin 3) × ℝ → M}
    (hθ : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡 4) ∞ θ 0)
    {Z : M → EuclideanSpace ℝ (Fin 4)}
    (hZ : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 3) × ℝ),
      Z (θ z) = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡 4) θ z (linField i z.1, z.2)) :
    IsLinearZero Z (θ 0) i := by
  have h0 : joinLine.symm (0 : EuclideanSpace ℝ (Fin 4)) = 0 := map_zero _
  have he : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (θ ∘ joinLine.symm) 0 :=
    IsLocalDiffeomorphAt.comp (𝓡 4) M
      (joinLine.symm.toDiffeomorph.isLocalDiffeomorph (0 : EuclideanSpace ℝ (Fin 4))) (h0 ▸ hθ)
  obtain ⟨Ψ, hΨ, heq⟩ := hθ
  obtain ⟨O, hO, hOo, h0O⟩ := _root_.eventually_nhds_iff.1
    ((joinLine.symm.continuous.tendsto' 0 0 h0).eventually (hZ.and (Ψ.open_source.mem_nhds hΨ)))
  rw [← h0]
  refine (isLinearZero_linField (hi.trans (by norm_num))).map hOo h0O he fun u hu => ?_
  obtain ⟨hu1, hu2⟩ := hO u hu
  refine hu1.trans ?_
  show _ = mfderiv (𝓡 4) (𝓡 4) (θ ∘ joinLine.symm) u (linField i u)
  rw [mfderiv_comp u ((IsLocalDiffeomorphAt.mdifferentiableAt ⟨Ψ, hu2, heq⟩ (by simp)))
    joinLine.symm.toContinuousLinearMap.mdifferentiableAt]
  refine congrArg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡 4) θ (joinLine.symm u)) ?_
  rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
  refine joinLine.injective ?_
  rw [← linField_joinLine hi, joinLine.apply_symm_apply]
  exact (joinLine.apply_symm_apply _).symm

/-- A function non-degenerate at a point, plus the square of a further coordinate, is
non-degenerate there. -/
theorem isNondegenerateCriticalPoint_joinLine {h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hh : IsNondegenerateCriticalPoint (𝓡 3) h 0) {θ : EuclideanSpace ℝ (Fin 3) × ℝ → M}
    (hθ : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (𝓡 4) ∞ θ 0) {f : M → ℝ}
    (hf : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin 3) × ℝ), f (θ z) = h z.1 + z.2 ^ 2) :
    IsNondegenerateCriticalPoint (𝓡 4) f (θ 0) := by
  set g : (EuclideanSpace ℝ (Fin 3) × ℝ) → ℝ := fun z => h z.1 + z.2 ^ 2
  have hh2 : ContDiffAt ℝ 2 h 0 := contMDiffAt_iff_contDiffAt.1 hh.2.1
  have hhd := (Canon.isNondegenerateCriticalPoint_iff_of_mem_maximalAtlas
    (e := OpenPartialHomeomorph.refl _) (IsManifold.subset_maximalAtlas (by simp)) (mem_univ _)
    hh.1 hh.2.1).1 hh
  simp only [OpenPartialHomeomorph.extend, OpenPartialHomeomorph.refl_partialEquiv,
    modelWithCornersSelf_partialEquiv, PartialEquiv.refl_trans, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, comp_id, id_eq] at hhd
  obtain ⟨hh0, hhn⟩ := hhd
  have hg2 : ContDiffAt ℝ 2 g 0 :=
    (hh2.comp (0 : (EuclideanSpace ℝ (Fin 3) × ℝ)) contDiffAt_fst).add (contDiffAt_snd.pow 2)
  -- the derivatives of the sum
  have hder : ∀ᶠ z in 𝓝 (0 : (EuclideanSpace ℝ (Fin 3) × ℝ)), fderiv ℝ g z =
      (fderiv ℝ h z.1).comp (ContinuousLinearMap.fst ℝ _ _) +
        (2 * z.2) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ := by
    filter_upwards [(continuous_fst.tendsto' (0 : (EuclideanSpace ℝ (Fin 3) × ℝ)) 0 rfl).eventually (hh2.eventually (by simp))]
      with z hz
    have hz' : ContDiffAt ℝ 2 h z.1 := hz
    refine ((hz'.differentiableAt (by simp)).hasFDerivAt.comp z hasFDerivAt_fst).add ?_ |>.fderiv
    simpa using (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).pow 2
  have hg1 : DifferentiableAt ℝ (fderiv ℝ g) 0 :=
    (hg2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hh1 : DifferentiableAt ℝ (fderiv ℝ h) 0 :=
    (hh2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hsec : ∀ u v : (EuclideanSpace ℝ (Fin 3) × ℝ), fderiv ℝ (fderiv ℝ g) 0 u v =
      fderiv ℝ (fderiv ℝ h) 0 u.1 v.1 + 2 * u.2 * v.2 := fun u v => by
    have h1 : HasFDerivAt (fun z : (EuclideanSpace ℝ (Fin 3) × ℝ) => fderiv ℝ g z v)
        ((fderiv ℝ (fderiv ℝ g) 0).flip v) 0 := by
      simpa using hg1.hasFDerivAt.clm_apply (hasFDerivAt_const v (0 : (EuclideanSpace ℝ (Fin 3) × ℝ)))
    have h2 : HasFDerivAt (fun z : (EuclideanSpace ℝ (Fin 3) × ℝ) => fderiv ℝ h z.1 v.1 + 2 * z.2 * v.2)
        (((fderiv ℝ (fderiv ℝ h) 0).flip v.1).comp (ContinuousLinearMap.fst ℝ _ _) +
          (2 * v.2) • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ) 0 := by
      have h3 : HasFDerivAt (fun w => fderiv ℝ h w v.1) ((fderiv ℝ (fderiv ℝ h) 0).flip v.1)
          (0 : (EuclideanSpace ℝ (Fin 3) × ℝ)).1 := by
        simpa using hh1.hasFDerivAt.clm_apply
          (hasFDerivAt_const v.1 (0 : EuclideanSpace ℝ (Fin 3)))
      refine (h3.comp (0 : (EuclideanSpace ℝ (Fin 3) × ℝ)) hasFDerivAt_fst).add ?_
      simpa [mul_comm, mul_assoc, mul_left_comm] using
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : (EuclideanSpace ℝ (Fin 3) × ℝ)))).const_mul (2 * v.2)
    have h4 := h1.unique (h2.congr_of_eventuallyEq (hder.mono fun z hz => by
      show fderiv ℝ g z v = fderiv ℝ h z.1 v.1 + 2 * z.2 * v.2
      rw [hz]
      simp [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']))
    have := DFunLike.congr_fun h4 u
    simp [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at this
    rw [this]
    ring
  have hgn : IsNondegenerateCriticalPoint 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3) × ℝ)) g 0 := by
    refine (Canon.isNondegenerateCriticalPoint_iff_of_mem_maximalAtlas
      (e := OpenPartialHomeomorph.refl _) (IsManifold.subset_maximalAtlas (by simp)) (mem_univ _)
      BoundarylessManifold.isInteriorPoint (contMDiffAt_iff_contDiffAt.2 hg2)).2 ?_
    simp only [OpenPartialHomeomorph.extend, OpenPartialHomeomorph.refl_partialEquiv,
      modelWithCornersSelf_partialEquiv, PartialEquiv.refl_trans, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, comp_id, id_eq]
    refine ⟨?_, fun u hu => ?_⟩
    · rw [hder.self_of_nhds]
      simp [hh0]
    · refine Prod.ext (hhn u.1 fun w => ?_) ?_
      · simpa [hsec] using hu (w, 0)
      · simpa [hsec] using hu (0, 1)
  -- pull back along the inverse of the coordinates
  obtain ⟨Ψ, hΨ, heq⟩ := hθ
  have hinv : IsLocalDiffeomorphAt (𝓡 4) 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3) × ℝ)) ∞ Ψ.symm (θ 0) :=
    ⟨Ψ.symm, (heq hΨ).symm ▸ Ψ.map_source hΨ, fun _ _ => rfl⟩
  have hΨ0 : Ψ.symm (θ 0) = 0 := by
    rw [heq hΨ]
    exact Ψ.left_inv hΨ
  refine ((hΨ0.symm ▸ hgn : IsNondegenerateCriticalPoint 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3) × ℝ)) g (Ψ.symm (θ 0)))
    |>.comp_isLocalDiffeomorphAt hinv).congr_of_eventuallyEq ?_
  have ht : Ψ.target ∈ 𝓝 (θ 0) := Ψ.open_target.mem_nhds ((heq hΨ).symm ▸ Ψ.map_source hΨ)
  filter_upwards [ht, (hinv.contMDiffAt.continuousAt.tendsto.eventually
    (hΨ0.symm ▸ (hf.and (Ψ.open_source.mem_nhds hΨ))))] with y hy ⟨hy1, hy2⟩
  show f y = g (Ψ.symm y)
  rw [show g (Ψ.symm y) = f (θ (Ψ.symm y)) from hy1.symm, heq hy2]
  exact congrArg f (Ψ.right_inv hy).symm

end Zero

end HandleCalculus

end
