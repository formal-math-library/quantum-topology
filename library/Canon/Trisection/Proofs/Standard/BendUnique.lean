/-
Any two bends of a flat side are carried to one another by side moves.
-/
import Canon.Trisection.Proofs.Standard.SideMove

/-!
# Bends of a flat side are unique up to isotopy

In the coordinates in which the model without critical points is linear, a bend is the image of
one fixed pair under a copy of space in which the side is a half-space, the model being symmetric
in the reflection of the second coordinate. Such copies agree on a ball after a side move, so
any two bends of one flat side are carried to one another by an isotopy that keeps the side.

## Main definitions

* `HandleCalculus.Bends.bendModel`: the model coordinates on all of space;
* `HandleCalculus.Bends.IsBentIn U e V`: `V` is the bend of `U` in the copy `e`.

## Main results

* `HandleCalculus.Bends.exists_isBentIn_of_isBend`: bends read in copies of space;
* `HandleCalculus.Bends.exists_isSideMove_bend`: uniqueness.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Bends

open Canon Canon.BirthModel

/-- Space with the zeroth coordinate scaled by `1000`. -/
def stretch : R3 ≃L[ℝ] R3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p 0 * 1000, p 1, p 2]
      invFun := fun p => !₂[p 0 / 1000, p 1, p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [add_mul]
      map_smul' := fun r p => by ext i; fin_cases i <;> simp [mul_assoc]
      left_inv := fun p => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext i; fin_cases i <;> simp }

/-- The stretched coordinates. -/
theorem stretch_apply (p : R3) :
    stretch p 0 = p 0 * 1000 ∧ stretch p 1 = p 1 ∧ stretch p 2 = p 2 := by
  simp [stretch]

/-- The ball of radius `60` as a copy of space. -/
def ballMap : OpenPartialHomeomorph R3 R3 := OpenPartialHomeomorph.univBall 0 60

/-- All of space read in the coordinates of the model of a birth, on a set on which the model
without critical points is a positive multiple of the zeroth coordinate. -/
def bendModel (q : R3) : R3 := (flatCoord 1 (-1)).symm (stretch (ballMap q))

/-- The copy of space is the ball of radius `60`, and it is radial. -/
theorem ballMap_spec (q : R3) :
    ballMap.source = univ ∧ ballMap.target = ball 0 60 ∧ ballMap q ∈ ball (0 : R3) 60 ∧
      ∃ c > (0 : ℝ), ballMap q = c • q ∧ ∀ q' : R3, ‖q'‖ = ‖q‖ → ballMap q' = c • q' := by
  have hs : ballMap.source = univ := OpenPartialHomeomorph.univBall_source 0 60
  have ht : ballMap.target = ball 0 60 :=
    OpenPartialHomeomorph.univBall_target 0 (by norm_num)
  refine ⟨hs, ht, ht ▸ ballMap.map_source (hs ▸ mem_univ q), 60 * (√(1 + ‖q‖ ^ 2))⁻¹,
    by positivity, ?_, fun q' hq' => ?_⟩
  · simp [ballMap, OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.trans',
      PartialEquiv.trans', OpenPartialHomeomorph.unitBallBall_apply,
      OpenPartialHomeomorph.univUnitBall_apply, smul_smul]
  · simp [ballMap, OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.trans',
      PartialEquiv.trans', OpenPartialHomeomorph.unitBallBall_apply,
      OpenPartialHomeomorph.univUnitBall_apply, smul_smul, hq']

/-- The model coordinates stay in the ball of radius `128` and are those of the model. -/
theorem bendModel_spec (q : R3) :
    ‖bendModel q‖ ≤ 128 ∧ flat 1 (-1) (bendModel q) = ballMap q 0 * 1000 ∧
      bendModel q 1 = ballMap q 1 ∧ bendModel q 2 = ballMap q 2 := by
  obtain ⟨e0, e1, e2⟩ := stretch_apply (ballMap q)
  have hf : flat 1 (-1) (bendModel q) = ballMap q 0 * 1000 := by
    rw [bendModel, ← flatCoord_apply_zero (s := 1) (s' := -1), Homeomorph.apply_symm_apply, e0]
  have h1 : bendModel q 1 = ballMap q 1 := by rw [bendModel, flatCoord_symm_apply_one, e1]
  have h2 : bendModel q 2 = ballMap q 2 := by rw [bendModel, flatCoord_symm_apply_two, e2]
  refine ⟨norm_le_of_scaled_flat_lt (s := 1) (s' := -1) (by norm_num) (by norm_num) ?_, hf, h1, h2⟩
  rw [hf, h1, h2, mul_div_cancel_right₀ _ (by norm_num : (1000 : ℝ) ≠ 0)]
  have h : ‖ballMap q‖ < 60 := mem_ball_zero_iff.1 (ballMap_spec q).2.2.1
  have hn : ‖ballMap q‖ ^ 2 = ballMap q 0 ^ 2 + ballMap q 1 ^ 2 + ballMap q 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  nlinarith [norm_nonneg (ballMap q)]

/-- The side of the model without critical points is the half-space. -/
theorem flat_bendModel_neg_iff (q : R3) : flat 1 (-1) (bendModel q) < 0 ↔ q 0 < 0 := by
  obtain ⟨c, hc, hcq, -⟩ := (ballMap_spec q).2.2.2
  rw [(bendModel_spec q).2.1, hcq, PiLp.smul_apply, smul_eq_mul]
  constructor <;> intro h <;> nlinarith

/-- The model coordinates are a diffeomorphism onto an open set containing the ball of the cut-off;
so that ball has bounded preimage. -/
theorem exists_bendModel_cover :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ bendModel ∧ Injective bendModel ∧
      ∃ R : ℝ, ∀ p : R3, ‖p‖ ≤ 46 → ∃ q ∈ closedBall (0 : R3) R, bendModel q = p := by
  obtain ⟨hs, ht, -⟩ := ballMap_spec 0
  have hβ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ballMap := fun q => by
    refine ⟨⟨ballMap.toPartialEquiv, ballMap.open_source, ballMap.open_target, ?_, ?_⟩,
      by simp [hs], fun _ _ => rfl⟩
    · exact OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
    · exact (OpenPartialHomeomorph.contDiffOn_univBall_symm.mono ht.le).contMDiffOn
  set F : R3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ R3 :=
    { toEquiv := (flatCoord 1 (-1)).symm.toEquiv
      contMDiff_toFun := (contDiff_flatCoord_symm 1 (-1)).contMDiff
      contMDiff_invFun := (contDiff_flatCoord 1 (-1)).contMDiff }
  have hinj : Injective bendModel := fun a b h =>
    ballMap.injOn (hs ▸ mem_univ a) (hs ▸ mem_univ b)
      (stretch.injective ((flatCoord 1 (-1)).symm.injective h))
  refine ⟨fun q => ((hβ q).comp _ _ (stretch.toDiffeomorph.isLocalDiffeomorph _)).comp _ _
    (F.isLocalDiffeomorph _), hinj, ?_⟩
  set T : R3 → R3 := fun p => stretch.symm (flatCoord 1 (-1) p)
  have hT : ∀ p : R3, ‖p‖ ≤ 46 → T p ∈ ball (0 : R3) 60 := fun p hp => by
    rw [mem_ball_zero_iff]
    have hn : ‖T p‖ ^ 2 = T p 0 ^ 2 + T p 1 ^ 2 + T p 2 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have e : stretch (T p) = flatCoord 1 (-1) p := stretch.apply_symm_apply _
    obtain ⟨e0, e1, e2⟩ := stretch_apply (T p)
    rw [e] at e0 e1 e2
    simp only [flatCoord_apply_zero, flatCoord_apply_one, flatCoord_apply_two] at e0 e1 e2
    have h := scaled_flat_lt_of_norm_le (s := 1) (s' := -1) (by norm_num) (by norm_num) hp
    rw [e0, e1, e2, mul_div_cancel_right₀ _ (by norm_num : (1000 : ℝ) ≠ 0), ← hn] at h
    nlinarith [norm_nonneg (T p)]
  have hTc : ContinuousOn (fun p => ballMap.symm (T p)) (closedBall 0 46) :=
    ballMap.continuousOn_symm.comp
      (stretch.symm.continuous.comp (flatCoord 1 (-1)).continuous).continuousOn
      fun p hp => ht ▸ hT p (mem_closedBall_zero_iff.1 hp)
  obtain ⟨R, hR⟩ := (isCompact_closedBall (0 : R3) 46).exists_bound_of_continuousOn hTc
  refine ⟨R, fun p hp => ⟨ballMap.symm (T p),
    mem_closedBall_zero_iff.2 (hR p (mem_closedBall_zero_iff.2 hp)), ?_⟩⟩
  rw [bendModel, ballMap.right_inv (ht ▸ hT p hp)]
  simp [T]

/-- Space reflected in its first coordinate after the zeroth. -/
def reflect : R3 ≃L[ℝ] R3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p 0, -p 1, p 2]
      invFun := fun p => !₂[p 0, -p 1, p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun r p => by ext i; fin_cases i <;> simp
      left_inv := fun p => by ext i; fin_cases i <;> simp
      right_inv := fun p => by ext i; fin_cases i <;> simp }

/-- The reflection has determinant `-1`. -/
theorem det_reflect : LinearMap.det (reflect : R3 →L[ℝ] R3).toLinearMap = -1 := by
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (reflect : R3 →L[ℝ] R3).toLinearMap =
      Matrix.diagonal ![1, -1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, reflect]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, h,
    Matrix.det_diagonal, Fin.prod_univ_three]
  simp

/-- The model of a bend is symmetric in the reflection. -/
theorem height_bendModel_reflect (q : R3) :
    height 1 (-1) 0 (bendModel (reflect q)) = height 1 (-1) 0 (bendModel q) := by
  have hn : ‖reflect q‖ = ‖q‖ := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, reflect]
  obtain ⟨c, -, hcq, hc'⟩ := (ballMap_spec q).2.2.2
  have hβ : ballMap (reflect q) = reflect (ballMap q) := by rw [hc' _ hn, hcq, map_smul]
  have hb : bendModel (reflect q) = reflect (bendModel q) := by
    simp only [bendModel, hβ]
    ext i
    fin_cases i <;> simp [reflect, stretch]
  have hn' : ‖reflect (bendModel q)‖ = ‖bendModel q‖ := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, reflect]
  rw [hb]
  simp only [height, coeff, cutoff, hn']
  simp [reflect]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M]

/-- The set `V` is the bend of `U` in the copy `e` of space: there it is the model with a birth,
and it agrees with `U` outside the image of a ball. -/
def IsBentIn (U : Set M) (e : R3 → M) (V : Set M) : Prop :=
  IsHalfEmbedding U e ∧ (∀ q, e q ∈ V ↔ height 1 (-1) 0 (bendModel q) < 0) ∧
    ∃ R : ℝ, ∀ x ∉ e '' closedBall 0 R, (x ∈ V ↔ x ∈ U)

/-- A side move carries a bend in a copy of space to the bend in the moved copy. -/
theorem IsBentIn.map {U : Set M} {e : R3 → M} {V : Set M} (h : IsBentIn U e V)
    {f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hf : f '' U = U) : IsBentIn U (f ∘ e) (f '' V) := by
  obtain ⟨he, hin, R, hout⟩ := h
  refine ⟨he.map f hf, fun q => ?_, R, fun x hx => ?_⟩
  · rw [comp_apply, (Injective.mem_set_image (f := ⇑f) f.injective), hin]
  · obtain ⟨y, rfl⟩ : ∃ y, f y = x := f.surjective x
    have hy : y ∉ e '' closedBall 0 R := fun ⟨q, hq, e'⟩ => hx ⟨q, hq, by simp [← e']⟩
    rw [(Injective.mem_set_image (f := ⇑f) f.injective), hout y hy]
    conv_rhs => rw [← hf]
    exact (Injective.mem_set_image (f := ⇑f) f.injective).symm

/-- A bend in a copy of space is the bend in the reflected copy. -/
theorem IsBentIn.reflected {U : Set M} {e : R3 → M} {V : Set M} (h : IsBentIn U e V) :
    IsBentIn U (e ∘ reflect) V := by
  obtain ⟨he, hin, R, hout⟩ := h
  refine ⟨he.comp reflect.toDiffeomorph fun q => by simp [reflect], fun q => ?_, R,
    fun x hx => hout x ?_⟩
  · rw [comp_apply, hin, height_bendModel_reflect]
  · rintro ⟨q, hq, rfl⟩
    refine hx ⟨reflect q, mem_closedBall_zero_iff.2 ?_, ?_⟩
    · have hn : ‖reflect q‖ = ‖q‖ := by
        simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, reflect]
      rw [hn]
      exact mem_closedBall_zero_iff.1 hq
    · show e (reflect (reflect q)) = e q
      congr 1
      ext i
      fin_cases i <;> simp [reflect]

/-- A bend in a smooth chart is a bend in a copy of space inside that chart. -/
theorem exists_isBentIn_of_isBend {U V : Set M} (h : Bridge.Stable.IsBend U V) :
    ∃ e : R3 → M, IsBentIn U e V := by
  obtain ⟨ψ, hψ, hball, hin, hout⟩ := h
  obtain ⟨hld, hinj, R, hR⟩ := exists_bendModel_cover
  have htgt : ∀ q, bendModel q ∈ ψ.target := fun q =>
    hball (mem_closedBall_zero_iff.2 (bendModel_spec q).1)
  refine ⟨fun q => ψ.symm (bendModel q), ⟨fun q => (hld q).comp _ _
    (isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hψ (htgt q)), fun a b hab =>
      hinj (ψ.symm.injOn (htgt a) (htgt b) hab), fun q => ?_⟩, fun q => ?_, R, fun x hx => ?_⟩
  · rw [(hin _ (ψ.map_target (htgt q))).1, ψ.right_inv (htgt q), flat_bendModel_neg_iff]
  · rw [(hin _ (ψ.map_target (htgt q))).2, ψ.right_inv (htgt q)]
  · refine Bridge.Stable.mem_iff_of_notMem_core hin hout fun hxs => ?_
    by_contra! hlt
    obtain ⟨q, hq, hqx⟩ := hR _ hlt.le
    exact hx ⟨q, hq, by simp only [hqx]; exact ψ.left_inv hxs⟩

variable [T2Space M] [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- Any two bends of a flat side are carried to one another by a side move. -/
theorem exists_isSideMove_bend {U V₁ V₂ : Set M} (hU : Bridge.Stable.IsFlatSide U)
    (h₁ : Bridge.Stable.IsBend U V₁) (h₂ : Bridge.Stable.IsBend U V₂) :
    ∃ h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsSideMove U h ∧ h '' V₂ = V₁ := by
  obtain ⟨e₁, he₁⟩ := exists_isBentIn_of_isBend h₁
  obtain ⟨e₂, he₂⟩ := exists_isBentIn_of_isBend h₂
  obtain ⟨k, hk, hk0⟩ := exists_isSideMove_apply_eq hU
    (he₂.1.mem_frontier (q := 0) (by simp)) (he₁.1.mem_frontier (q := 0) (by simp))
  suffices main : ∀ e, IsBentIn U e (k '' V₂) → e 0 = e₁ 0 →
      (∀ (f : R3 → R3) (O : Set R3), IsOpen O → (0 : R3) ∈ O → ContDiffOn ℝ ∞ f O →
        (∀ q ∈ O, e₁ (f q) = e q) → 0 < LinearMap.det (fderiv ℝ f 0).toLinearMap) →
      ∃ h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsSideMove U h ∧ h '' (k '' V₂) = V₁ by
    have he : IsBentIn U (k ∘ e₂) (k '' V₂) := he₂.map hk.2
    obtain ⟨f, O, hO, h0O, hf, hf0, hef, hside, hdet⟩ :=
      exists_transition he₁.1 he.1 hk0.symm
    have hsame : ∀ {e : R3 → M} {g : R3 → R3} {O' : Set R3}, IsOpen O' → (0 : R3) ∈ O' →
        (∀ q ∈ O', e₁ (g q) = e q) → ∀ {T : R3 →L[ℝ] R3}, e = (k ∘ e₂) ∘ T →
        fderiv ℝ g 0 = (fderiv ℝ f 0).comp T := fun {e g O'} hO' h0' hge {T} he' => by
      have hev : g =ᶠ[𝓝 0] f ∘ T := by
        filter_upwards [hO'.mem_nhds h0', (T.continuous.tendsto' 0 0 (map_zero T)).eventually_mem
          (hO.mem_nhds h0O)] with q hq hTq
        refine he₁.1.injective ?_
        simp only [comp_apply, hge q hq, he']
        exact (hef _ hTq).symm
      rw [hev.fderiv_eq, fderiv_comp (0 : R3)
        (by rw [map_zero]; exact (hf.contDiffAt (hO.mem_nhds h0O)).differentiableAt (by simp))
        T.differentiableAt, map_zero, T.fderiv]
    rcases lt_or_gt_of_ne hdet with hneg | hpos
    · obtain ⟨h, hh, hV⟩ := main _ he.reflected (by simp [hk0]) fun g O' hO' h0' hg hge => by
        rw [hsame hO' h0' hge (T := (reflect : R3 →L[ℝ] R3)) rfl]
        rw [show ((fderiv ℝ f 0).comp (reflect : R3 →L[ℝ] R3)).toLinearMap =
          (fderiv ℝ f 0).toLinearMap ∘ₗ (reflect : R3 →L[ℝ] R3).toLinearMap from rfl,
          LinearMap.det_comp, det_reflect]
        linarith
      exact ⟨k.trans h, hk.trans hh, by rw [Diffeomorph.coe_trans, image_comp, hV]⟩
    · obtain ⟨h, hh, hV⟩ := main _ he hk0 fun g O' hO' h0' hg hge => by
        rw [hsame hO' h0' hge (T := ContinuousLinearMap.id ℝ R3) rfl,
          ContinuousLinearMap.comp_id]
        exact hpos
      exact ⟨k.trans h, hk.trans hh, by rw [Diffeomorph.coe_trans, image_comp, hV]⟩
  intro e he he0 hor
  obtain ⟨f, O, hO, h0O, hf, hf0, hef, hside, -⟩ := exists_transition he₁.1 he.1 he0.symm
  obtain ⟨he₁', hin₁, R₁, hout₁⟩ := he₁
  obtain ⟨he', hin, R, hout⟩ := he
  obtain ⟨H, hH, hHe⟩ := exists_isSideMove_ball (U := U) he₁' he' hO h0O hf hf0 hef hside
    (hor f O hO h0O hf hef) (max R R₁)
  refine ⟨H, hH, Set.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, H x = y := H.surjective y
  rw [(Injective.mem_set_image (f := (H : M → M)) H.injective)]
  by_cases hx : x ∈ e '' closedBall 0 (max R R₁)
  · obtain ⟨q, hq, rfl⟩ := hx
    rw [hHe q hq, hin, hin₁]
  · rw [hout x fun h => hx (image_mono (closedBall_subset_closedBall (le_max_left _ _)) h),
      hout₁ (H x) ?_]
    · conv_rhs => rw [← hH.2]
      exact (Injective.mem_set_image (f := (H : M → M)) H.injective).symm
    · rintro ⟨q, hq, hqx⟩
      have hq' := closedBall_subset_closedBall (le_max_right R R₁) hq
      exact hx ⟨q, hq', H.injective (show H (e q) = H x by rw [hHe q hq', hqx])⟩

end HandleCalculus.Bends

end
