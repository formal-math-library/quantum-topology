/-
Tests for the operators of a trigonometric r-matrix.
-/
import Canon.Lemmas.Lie.TrigonometricRMatrix.Series.Existence
import Canon.Lemmas.Links.Lie.TrigonometricPieces
import Canon.Published.Lie.TrigonometricOperator

/-!
# The operators of a trigonometric r-matrix: tests

* The operator of the terms with iterates of the isomorphism `ϑ` in one degree: its values on the
  root spaces and on the Cartan subalgebra.
* The r-matrix as the series of its operators.
* The operator of degree `n` kills the pieces of the other degrees. On its own piece it inverts
  `1 - ϑ` for positive `n`, and the operators of opposite degrees are adjoint up to sign and the
  identity.
* The classical Yang–Baxter equation for the operators.
* The values for the triple `α ↦ -α` on the extended diagram of `sl₂`.
-/

noncomputable section

open TensorProduct Module LieAlgebra LieAlgebra.BelavinDrinfeld LieAlgebra.IsKilling
open SpecialLinear Sl2Chevalley
open Published.Links.TrigonometricOperator (tensorOperator_iterateTensor
  trigonometricOperator_eq_mul_gradingProj trigonometricOperator_natCast_succ)

namespace Published.Lie

open SlTwo

attribute [local instance 100] LieRing.ofAssociativeRing

section General

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {B : LinearMap.BilinForm ℂ g} {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
  {b : (rootSystem H).Base} {θ : H.root} {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
  {T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)} {e : Dual ℂ H → g}
  {E F : Option b.support → g}
  {ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
    rootSubalgebra (extendedSimpleRoot b θ hθ) T.target}
  (he : IsNormalisedRootVectors B H e) (hϑ : IsTripleIsomorphism T E F ϑ)
include he hϑ

open Classical in
/-- On the root space of a root `β` of `Δ₁` of degree `n` the terms with iterates give `∑ ϑ^k`, with
`k ≥ 1`, as long as the iterates are defined. -/
theorem tensorOperator_iterateTensor_rootSpace {n : ℕ} {β : H.root}
    (hβ : ∃ c : T.source → ℕ, ∑ γ, c γ = n ∧
      (rootSystem H).root β = ∑ γ, c γ • extendedSimpleRoot b θ hθ γ) {x : g}
    (hx : x ∈ rootSpace H β.1) :
    tensorOperator B (iterateTensor T e ϑ n) x = ∑ k ∈ Finset.range (finrank ℂ g),
      if ∀ i < k + 1, ∃ y, T.MapsPow i ((rootSystem H).root β) y ∧ IsSourceRoot hθ T.source y then
        iterateOn ϑ (k + 1) x else 0 := by
  obtain ⟨c, rfl, hc⟩ := hβ
  rw [tensorOperator_iterateTensor he hϑ, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ (tripleStep_pow_apply_of_mem_rootSpace he hϑ
    ((mem_sourceRootsOfDegree_iff T).2 ⟨c, hc, Nat.cast_sum _ _⟩) hx (k + 1)).trans
      (if_congr Iff.rfl rfl rfl)

/-- On the Cartan subalgebra the terms with iterates give zero. -/
theorem tensorOperator_iterateTensor_cartan (n : ℕ) {x : g} (hx : x ∈ H) :
    tensorOperator B (iterateTensor T e ϑ n) x = 0 := by
  rw [tensorOperator_iterateTensor he hϑ, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by
    rw [pow_succ, Module.End.mul_apply, tripleStep_apply_of_mem he hϑ _ hx, map_zero]

variable {r₀ : H ⊗[ℂ] H} (hr₀ : IsCompatibleCartanPart T r₀)
include hr₀

/-- The operator of degree `n` is zero on the components of the principal gradation whose degree is
not congruent to `n` modulo the Coxeter number. -/
theorem trigonometricOperator_apply_eq_zero {n i : ℤ} (hi : ¬b.height θ + 1 ∣ i - n) {x : g}
    (hx : x ∈ principalGradation b i) : trigonometricOperator T e ϑ r₀ n x = 0 := by
  rw [trigonometricOperator_eq_mul_gradingProj he hϑ hr₀, Module.End.mul_apply,
    (isPeriodicGrading_heightPart hθ hϑ.2.1).gradingProj_apply hϑ.1
      (mem_heightPart_of_mem_principalGradation hθ (by rw [sub_self]; exact dvd_zero _) hx),
    extendedPeriod_cast hθ, if_neg hi, map_zero]

/-- On the root spaces of the roots of `Δ₁` of degree `n` the operator of degree `n` inverts
`1 - ϑ`. -/
theorem trigonometricOperator_sub_iterateOn {n : ℕ} {β : H.root}
    (hβ : ∃ c : T.source → ℕ, ∑ γ, c γ = n ∧
      (rootSystem H).root β = ∑ γ, c γ • extendedSimpleRoot b θ hθ γ) {x : g}
    (hx : x ∈ rootSpace H β.1) :
    trigonometricOperator T e ϑ r₀ n (x - iterateOn ϑ 1 x) = x := by
  obtain ⟨hs, -⟩ := isSymm_and_isLoopCayley he hϑ hr₀
  obtain ⟨c, rfl, hc⟩ := hβ
  have hn : ((∑ γ, c γ : ℕ) : ℤ) = sourceDegree T c := Nat.cast_sum _ _
  have hpos := sourceDegree_pos T hc
  have hx' := mem_heightPart_of_mem_rootSpace (extendedPeriod b θ) β
    (dvd_height_sub_sourceDegree T hc) hx
  have h1 : tripleStep T e ϑ (sourceDegree T c) x = iterateOn ϑ 1 x := by
    have h := tripleStep_pow_apply_of_mem_rootSpace he hϑ
      ((mem_sourceRootsOfDegree_iff T).2 ⟨c, hc, rfl⟩) hx 1
    rw [pow_one] at h
    exact h.trans (if_pos fun i hi ↦ ⟨_, by rw [Nat.lt_one_iff.1 hi]; rfl, ⟨β, rfl⟩, c, hc⟩)
  rw [hn, ← h1, trigonometricOperator_apply_of_mem he hϑ hr₀ (sub_mem hx'
    (tripleStep_mem_heightPart hθ he hϑ.2.2.1 hϑ _ x))]
  exact IsTriplePair.operator_sub hθ he hϑ.2.2.1 hϑ hϑ.1 hs hϑ.2.1
    ⟨fun _ ↦ rfl, fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩

/-- On the components whose degree is congruent to `n` the operators of degree `n` and `-n` are
adjoint up to sign and the identity. -/
theorem form_trigonometricOperator {n i : ℤ} (hi : b.height θ + 1 ∣ i - n) {x : g}
    (hx : x ∈ principalGradation b i) (y : g) :
    B (trigonometricOperator T e ϑ r₀ n x) y + B x (trigonometricOperator T e ϑ r₀ (-n) y) =
      B x y := by
  obtain ⟨-, h⟩ := isSymm_and_isLoopCayley he hϑ hr₀
  have hx' := mem_heightPart_of_mem_principalGradation hθ hi hx
  have h1 (z : g) (hz : z ∈ heightPart b (extendedPeriod b θ) n) : B z y = B z (gradingProj
      (extendedPeriod b θ) (heightPart b (extendedPeriod b θ)) (-n) y) := by
    rw [← h.grading.form_gradingProj hϑ.1, h.grading.gradingProj_apply_self hϑ.1 hz]
  rw [trigonometricOperator_apply_of_mem he hϑ hr₀ hx',
    trigonometricOperator_eq_mul_gradingProj he hϑ hr₀, Module.End.mul_apply, h1 _ (h.map_mem hx'),
    h1 x hx']
  exact h.form_map hx' (gradingProj_mem _ _ _ _)

/-- **The classical Yang–Baxter equation** for the operators, on components of degrees congruent to
`m` and `n`. -/
theorem lie_trigonometricOperator {m n i j : ℤ} (hi : b.height θ + 1 ∣ i - m)
    (hj : b.height θ + 1 ∣ j - n) {x y : g} (hx : x ∈ principalGradation b i)
    (hy : y ∈ principalGradation b j) :
    ⁅trigonometricOperator T e ϑ r₀ m x, trigonometricOperator T e ϑ r₀ n y⁆ =
      trigonometricOperator T e ϑ r₀ (m + n) (⁅trigonometricOperator T e ϑ r₀ m x, y⁆ +
        ⁅x, trigonometricOperator T e ϑ r₀ n y⁆ - ⁅x, y⁆) := by
  obtain ⟨-, h⟩ := isSymm_and_isLoopCayley he hϑ hr₀
  have hx' := mem_heightPart_of_mem_principalGradation hθ hi hx
  have hy' := mem_heightPart_of_mem_principalGradation hθ hj hy
  rw [trigonometricOperator_apply_of_mem he hϑ hr₀ hx',
    trigonometricOperator_apply_of_mem he hϑ hr₀ hy',
    trigonometricOperator_apply_of_mem he hϑ hr₀ (sub_mem (add_mem
      (h.grading.lie_mem (h.map_mem hx') hy') (h.grading.lie_mem hx' (h.map_mem hy')))
      (h.grading.lie_mem hx' hy'))]
  exact h.lie_map hx' hy'

attribute [local instance] basisNormedAddCommGroup basisNormedSpace in
/-- For positive real part of `u` the operator of the r-matrix is the series of the operators in all
degrees. -/
theorem hasSum_trigonometricOperator {u : ℂ} (hu : 0 < u.re) (x y : g) :
    HasSum (fun n : ℤ ↦ Complex.exp (-(n * u / (b.height θ + 1))) *
        B (trigonometricOperator T e ϑ r₀ n x) y)
      (B (tensorOperator B (trigonometricRMatrix T e ϑ r₀ u) x) y) := by
  obtain ⟨a, ha, hκ⟩ := IsSimple.exists_eq_mul_killingForm hϑ.1 hϑ.2.1
  obtain ⟨hs, h⟩ := isSymm_and_isLoopCayley he hϑ hr₀
  obtain ⟨D, hD⟩ := h.eventually
  let P := gradingProj (extendedPeriod b θ) (heightPart b (extendedPeriod b θ))
  let Λ : (g →L[ℂ] g) →ₗ[ℂ] ℂ := B.flip x ∘ₗ LinearMap.applyₗ y ∘ₗ
    (LinearMap.toContinuousLinearMap (E := g) (F' := g) (𝕜 := ℂ)).symm.toLinearMap
  have hX := (hasSum_loopKernel_of_re_pos hD h.grading hϑ.1 hu).map
    (LinearMap.toContinuousLinearMap Λ) (LinearMap.toContinuousLinearMap Λ).continuous
  rw [← tensorOperator_comm_trigonometricRMatrix T ϑ ha hκ he r₀ h
    (fun n β hβ k ↦ tripleStep_pow_apply_root hθ he hϑ.2.2.1 hϑ hs hϑ.2.1 hβ k)
    (le_finrank_of_isSourceChain hθ he hϑ.2.2.1 hϑ hs hϑ.2.1) u,
    show LinearMap.toContinuousLinearMap Λ (LinearMap.toContinuousLinearMap
      (LinearMap.BilinForm.tensorOperator B (TensorProduct.comm ℂ g g
        (trigonometricRMatrix T e ϑ r₀ u)))) =
      B (tensorOperator B (trigonometricRMatrix T e ϑ r₀ u) x) y from
    (LinearMap.BilinForm.apply_tensorOperator_comm hs _ y x).trans (hs.eq _ _)] at hX
  refine ((Equiv.neg ℤ).hasSum_iff.2 hX).congr_fun fun n ↦ ?_
  have hx := gradingProj_mem (extendedPeriod b θ) (heightPart b (extendedPeriod b θ)) n x
  have hy := gradingProj_mem (extendedPeriod b θ) (heightPart b (extendedPeriod b θ)) (-n) y
  have hn : B (((1 - tripleOperator T e ϑ r₀ (-n)) * P (-n)) y) x =
      B (trigonometricOperator T e ϑ r₀ n x) y := by
    have h1 : B (tripleOperator T e ϑ r₀ n (P n x)) y =
        B (tripleOperator T e ϑ r₀ n (P n x)) (P (-n) y) := by
      rw [← h.grading.form_gradingProj hϑ.1, h.grading.gradingProj_apply_self hϑ.1 (h.map_mem hx)]
    have h2 (z : g) (hz : z ∈ heightPart b (extendedPeriod b θ) (-n)) : B z x = B z (P n x) := by
      conv_rhs => rw [← neg_neg n]
      rw [← h.grading.form_gradingProj hϑ.1, h.grading.gradingProj_apply_self hϑ.1 hz]
    rw [trigonometricOperator_eq_mul_gradingProj he hϑ hr₀, Module.End.mul_apply,
      Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, h1,
      h2 _ (sub_mem hy (h.map_mem hy)), map_sub, LinearMap.sub_apply, hs.eq _ (P n x),
      hs.eq _ (P n x)]
    exact sub_eq_iff_eq_add.2 (h.form_map hx hy).symm
  rw [Function.comp_apply, Function.comp_apply, map_smul]
  change _ = loopExp _ (-n) u • B (((1 - tripleOperator T e ϑ r₀ (-n)) * P (-n)) y) x
  rw [hn, loopExp, smul_eq_mul, ← Int.cast_natCast (extendedPeriod b θ), extendedPeriod_cast hθ]
  push_cast
  ring_nf

end General

/-- For the triple `α ↦ -α` of `sl₂` there is one term with an iterate, in degree one: the root `-α`
is no longer in `Δ₁`. -/
theorem iterateTensor_triple_rootVector (n : ℕ) :
    iterateTensor triple rootVector isom n = if n = 1 then f ℂ ⊗ₜ[ℂ] f ℂ else 0 := by
  rw [iterateTensor_triple, rootVector_root, rootVector_neg_root, iterateOn_isom]

/-- The operator of degree `1` of the triple `α ↦ -α` of `sl₂`. -/
theorem trigonometricOperator_triple_one :
    trigonometricOperator triple rootVector isom cartanPart 1 (e ℂ) = e ℂ + f ℂ ∧
      trigonometricOperator triple rootVector isom cartanPart 1 (f ℂ) = f ℂ ∧
      trigonometricOperator triple rootVector isom cartanPart 1 (h ℂ) = 0 := by
  have h1 (x) : trigonometricOperator triple rootVector isom cartanPart 1 x =
      tensorOperator (traceForm ℂ) (coxeterCasimir (traceForm ℂ) base rootVector
        ((base.height label.1).toNat + 1) (-(0 + 1 : ℕ) : ℤ)) x + traceForm ℂ (f ℂ) x • f ℂ :=
    (LinearMap.congr_fun (trigonometricOperator_natCast_succ _ 0) x).trans
      (congrArg (_ + tensorOperator (traceForm ℂ) · x)
        ((iterateTensor_triple_rootVector 1).trans (if_pos rfl)))
  obtain ⟨he, hf, hh⟩ := tensorOperator_coxeterCasimir (0 + 1 : ℕ)
  obtain ⟨-, hfe, hff, hfh, -⟩ := traceForm_values
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, he, if_neg (by norm_num), hfe, one_smul]
  · rw [h1, hf, if_neg (by norm_num), hff, zero_smul, add_zero]
  · rw [h1, hh, if_neg (by norm_num), hfh, zero_smul, add_zero]

/-- The operator of degree `-1`. -/
theorem trigonometricOperator_triple_neg_one :
    trigonometricOperator triple rootVector isom cartanPart (-1) (e ℂ) = -f ℂ ∧
      trigonometricOperator triple rootVector isom cartanPart (-1) (f ℂ) = 0 ∧
      trigonometricOperator triple rootVector isom cartanPart (-1) (h ℂ) = 0 := by
  have h1 (x) : trigonometricOperator triple rootVector isom cartanPart (-1) x =
      -(traceForm ℂ (f ℂ) x • f ℂ) := by
    refine LinearMap.congr_fun (g := -tensorOperator (traceForm ℂ) (f ℂ ⊗ₜ[ℂ] f ℂ)) ?_ x
    change tensorOperator (traceForm ℂ) (-TensorProduct.comm ℂ _ _
      (iterateTensor triple rootVector isom 1)) = _
    rw [iterateTensor_triple_rootVector, if_pos rfl, TensorProduct.comm_tmul, map_neg]
  obtain ⟨-, hfe, hff, hfh, -⟩ := traceForm_values
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, hfe, one_smul]
  · rw [h1, hff, zero_smul, neg_zero]
  · rw [h1, hfh, zero_smul, neg_zero]

/-- The operator of degree `0` for the Cartan part `h ⊗ h / 4`. -/
theorem trigonometricOperator_triple_zero :
    trigonometricOperator triple rootVector isom cartanPart 0 (e ℂ) = 0 ∧
      trigonometricOperator triple rootVector isom cartanPart 0 (f ℂ) = 0 ∧
      trigonometricOperator triple rootVector isom cartanPart 0 (h ℂ) = (2⁻¹ : ℂ) • h ℂ := by
  have h0 (x) : trigonometricOperator triple rootVector isom cartanPart 0 x =
      (4⁻¹ : ℂ) • traceForm ℂ (h ℂ) x • h ℂ := by
    have hr : TensorProduct.map ((cartan ℂ).incl : cartan ℂ →ₗ[ℂ] sl (Fin 2) ℂ)
        ((cartan ℂ).incl : cartan ℂ →ₗ[ℂ] sl (Fin 2) ℂ) cartanPart =
        (4⁻¹ : ℂ) • (h ℂ ⊗ₜ[ℂ] h ℂ) := by
      rw [cartanPart, map_smul]
      rfl
    change tensorOperator (traceForm ℂ) (TensorProduct.map
      ((cartan ℂ).incl : cartan ℂ →ₗ[ℂ] sl (Fin 2) ℂ)
      ((cartan ℂ).incl : cartan ℂ →ₗ[ℂ] sl (Fin 2) ℂ) cartanPart) x = _
    rw [hr, map_smul]
    rfl
  obtain ⟨-, -, -, hfh, hhe⟩ := traceForm_values
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, hhe, zero_smul, smul_zero]
  · rw [h0, (isSymm_traceForm ℂ).eq _ _, hfh, zero_smul, smul_zero]
  · rw [h0, traceForm_h_h]
    module

/-- In the degrees `2` and `-2` the isomorphism does not act. -/
theorem trigonometricOperator_triple_two :
    trigonometricOperator triple rootVector isom cartanPart 2 (e ℂ) = 0 ∧
      trigonometricOperator triple rootVector isom cartanPart 2 (f ℂ) = 0 ∧
      trigonometricOperator triple rootVector isom cartanPart 2 (h ℂ) = h ℂ ∧
      trigonometricOperator triple rootVector isom cartanPart (-2) = 0 := by
  have h2 (x) : trigonometricOperator triple rootVector isom cartanPart 2 x =
      tensorOperator (traceForm ℂ) (coxeterCasimir (traceForm ℂ) base rootVector
        ((base.height label.1).toNat + 1) (-(1 + 1 : ℕ) : ℤ)) x + 0 :=
    (LinearMap.congr_fun (trigonometricOperator_natCast_succ _ 1) x).trans
      (congrArg (_ + ·) ((congrArg (tensorOperator (traceForm ℂ) · x)
        ((iterateTensor_triple_rootVector 2).trans (if_neg (by norm_num)))).trans
          (by rw [map_zero, LinearMap.zero_apply])))
  obtain ⟨he, hf, hh⟩ := tensorOperator_coxeterCasimir (1 + 1 : ℕ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h2, he, if_pos (by norm_num), add_zero]
  · rw [h2, hf, if_pos (by norm_num), add_zero]
  · rw [h2, hh, if_pos (by norm_num), add_zero]
  · change tensorOperator (traceForm ℂ) (-TensorProduct.comm ℂ _ _
      (iterateTensor triple rootVector isom 2)) = _
    rw [iterateTensor_triple_rootVector, if_neg (by norm_num), map_zero, neg_zero, map_zero]

end Published.Lie

end
