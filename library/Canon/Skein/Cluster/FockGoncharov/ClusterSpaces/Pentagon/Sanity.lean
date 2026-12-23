import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.Pentagon

noncomputable section

namespace ClusterEnsemble.A2PentagonSanity

open CategoryTheory AlgebraicGeometry LatticeSeed A2Pentagon

/-- The `ℚ`-point `(X₀, X₁) = (p, q)` of the X-torus of the `A₂` seed. -/
abbrev pt (p q : ℚˣ) : (Fin 2 → ℤ) →+ Additive ℚˣ :=
  (lattice.basis.constr ℤ ![Additive.ofMul p, Additive.ofMul q]).toAddMonoidHom

/-- The coordinate `X₀` of `pt p q` is `p`. -/
theorem pt_zero (p q : ℚˣ) : (pt p q (lattice.basis 0)).toMul = p := by
  simp [pt]

/-- The coordinate `X₁` of `pt p q` is `q`. -/
theorem pt_one (p q : ℚˣ) : (pt p q (lattice.basis 1)).toMul = q := by
  simp [pt]

/-- The seed is `A₂` in the orientation of Proposition 1.8 at `p = 1`, `i = 1`, `j = 0`:
`ε_ij = -p ε_ji = -p`. The mirror orientation (`ε₁₀ = 1`) fails the second clause.
See more: fock-goncharov-cluster-ensembles, Proposition 1.8, pdf p. 9. -/
theorem seed_orientation : seed.ε 1 0 = -1 * seed.ε 0 1 ∧ seed.ε 1 0 = -1 := by
  simp [seed]

/-- On the lattice seed, `(e₁, e₀) = -1` and `(e₀, e₁) = 1`: the form is the `A₂` form, not zero.
See more: fock-goncharov-cluster-ensembles, §1.2, pdf p. 9. -/
theorem lattice_form :
    lattice.form (lattice.basis 1) (lattice.basis 0) = -1 ∧
      lattice.form (lattice.basis 0) (lattice.basis 1) = 1 := by
  rw [form_basis, form_basis]
  simp

/-- The exchange exponents at the mutated index: `ε₁₀ = -1`, `ε₁₁ = 0`.
See more: fock-goncharov-cluster-ensembles, §1.2, formula (14), pdf p. 8. -/
theorem lattice_exchangeExponent :
    lattice.toSeed.exchangeExponent 1 (Seed.integral_row one_not_frozen) 0 = -1 ∧
      lattice.toSeed.exchangeExponent 1 (Seed.integral_row one_not_frozen) 1 = 0 := by
  rw [exchangeExponent_one, exchangeExponent_one]
  simp

/-- A permutation of `Fin 2` is `1` or `(0 1)`. -/
theorem perm_fin_two (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  revert σ; decide

/-- The seed isomorphism `swap` is the transposition `σ₁₀`, and every seed isomorphism
`μ₁(A₂) → A₂` is: the identity permutation does not carry the mutated form `(e'₀, e'₁) = -1` to
`(e₀, e₁) = 1`. A reading of `σ_ij` as the identity fails here.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 9,
where seed isomorphisms are defined as permutations of the basis preserving the form. -/
theorem swap_sigma_unique (e : (lattice.mutate 1 one_not_frozen).Iso lattice) :
    e.σ = swap.σ ∧ swap.σ ≠ 1 := by
  refine ⟨?_, fun h => ?_⟩
  · rcases perm_fin_two e.σ with h | h
    · have := e.form_eq 0 1
      rw [h] at this
      simp [mutate, form_basis, ε_zero_one] at this
      norm_num at this
    · exact h
  · have := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
    simp [swap] at this

/-- The generator is defined at every `K`-point with `1 + X₁` a unit. -/
theorem step_fst_isSome {K : Type} [CommRing K] (x : (Fin 2 → ℤ) →+ Additive Kˣ)
    (hu : IsUnit (1 + ((x (lattice.basis 1)).toMul : K))) :
    ∃ y, (step.toriMap K).1 x = some y := by
  simp only [step, ClusterTransformation.toriMap, Option.bind, ClusterStep.xMap]
  rw [dif_pos hu]
  exact ⟨_, rfl⟩

/-- The generator at the `ℚ`-point `(X₀, X₁) = (2, 3)`: defined, with value
`(X₁⁻¹, X₀ X₁ (1 + X₁)⁻¹) = (1/3, 3/2)`. A reading of `μ₁` without the factor `(1 + X₁)` (a bare
monomial map) gives `X₁ = 2 · 3 = 6` instead.
See more: fock-goncharov-cluster-ensembles, §1.2, formula (13), pdf p. 8. -/
theorem step_at_two_three : ∃ y, (step.toriMap ℚ).1 (pt (Units.mk0 2 two_ne_zero)
    (Units.mk0 3 three_ne_zero)) = some y ∧ ((y (lattice.basis 0)).toMul : ℚ) = 1 / 3 ∧
      ((y (lattice.basis 1)).toMul : ℚ) = 3 / 2 := by
  have hu : IsUnit (1 + ((pt (Units.mk0 2 two_ne_zero) (Units.mk0 3 three_ne_zero)
      (lattice.basis 1)).toMul : ℚ)) := isUnit_iff_ne_zero.2 (by rw [pt_one]; norm_num)
  obtain ⟨y, hy⟩ := step_fst_isSome _ hu
  obtain ⟨v, hv, h0, h1⟩ := step_xMap_spec _ _ hy
  refine ⟨y, hy, ?_, ?_⟩
  · rw [h0, pt_one, Units.val_inv_eq_inv_val, Units.val_mk0]
    norm_num
  · have h1' := congrArg (fun w : ℚˣ => (w : ℚ)) h1
    simp only [Units.val_inv_eq_inv_val, Units.val_mul, pt_zero, pt_one, Units.val_mk0] at h1' hv
    rw [hv] at h1'
    have h2 : ((y (lattice.basis 1)).toMul : ℚ)⁻¹ = 2 / 3 := by rw [h1']; norm_num
    rw [← inv_inv ((y (lattice.basis 1)).toMul : ℚ), h2]
    norm_num

/-- Non-example: the generator `σ₁₀ ∘ μ₁` alone is not a trivial cluster transformation (it moves
`(2, 3)` to `(1/3, 3/2)`), so the period in Proposition 1.8 is not one.
See more: fock-goncharov-cluster-ensembles, §2.5, Corollary 2.18, pdf p. 24. -/
theorem step_not_isTrivial : ¬ step.IsTrivial := by
  intro h
  obtain ⟨y, hy, h0, -⟩ := step_at_two_three
  rw [(h ℚ).1 _ _ hy, pt_zero, Units.val_mk0] at h0
  norm_num at h0

/-- One pass of the generator keeps a positive `ℚ`-point defined and positive. -/
theorem step_fst_pos (x : (Fin 2 → ℤ) →+ Additive ℚˣ)
    (h0 : 0 < ((x (lattice.basis 0)).toMul : ℚ)) (h1 : 0 < ((x (lattice.basis 1)).toMul : ℚ)) :
    ∃ y, (step.toriMap ℚ).1 x = some y ∧ 0 < ((y (lattice.basis 0)).toMul : ℚ) ∧
      0 < ((y (lattice.basis 1)).toMul : ℚ) := by
  obtain ⟨y, hy⟩ := step_fst_isSome x (isUnit_iff_ne_zero.2 (by positivity))
  obtain ⟨v, hv, e0, e1⟩ := step_xMap_spec _ _ hy
  refine ⟨y, hy, ?_, ?_⟩
  · rw [e0, Units.val_inv_eq_inv_val]
    positivity
  · have e1' := congrArg (fun w : ℚˣ => (w : ℚ)) e1
    simp only [Units.val_inv_eq_inv_val, Units.val_mul] at e1' hv
    rw [hv] at e1'
    have hp : 0 < ((y (lattice.basis 1)).toMul : ℚ)⁻¹ := by rw [e1']; positivity
    exact inv_pos.1 hp

/-- Corollary 2.18 on the positive `ℚ`-points: the pentagon `(σ₁₀ ∘ μ₁)⁵` is defined at every
`ℚ`-point with positive coordinates and returns it. So `pentagon_isTrivial` is not vacuous.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.5,
Corollary 2.18, pdf p. 24, which states that the composite `(σ₁₀ ∘ μ₁)⁵` is trivial. -/
theorem pentagon_fst_pos (x : (Fin 2 → ℤ) →+ Additive ℚˣ)
    (h0 : 0 < ((x (lattice.basis 0)).toMul : ℚ)) (h1 : 0 < ((x (lattice.basis 1)).toMul : ℚ)) :
    (pentagon.toriMap ℚ).1 x = some x := by
  obtain ⟨y1, e1, p1, q1⟩ := step_fst_pos x h0 h1
  obtain ⟨y2, e2, p2, q2⟩ := step_fst_pos y1 p1 q1
  obtain ⟨y3, e3, p3, q3⟩ := step_fst_pos y2 p2 q2
  obtain ⟨y4, e4, p4, q4⟩ := step_fst_pos y3 p3 q3
  obtain ⟨y5, e5, -, -⟩ := step_fst_pos y4 p4 q4
  have h : (pentagon.toriMap ℚ).1 x = some y5 := by
    rw [pentagon, toriMap_fst_comp_step, toriMap_fst_comp_step, toriMap_fst_comp_step,
      toriMap_fst_comp_step]
    simp only [e1, e2, e3, e4, e5, Option.bind_some]
  rw [h, (pentagon_isTrivial ℚ).1 x y5 h]

/-- The pentagon at the `ℚ`-point `(2, 3)`: defined, and the point comes back.
See more: fock-goncharov-cluster-ensembles, §2.5, Corollary 2.18, pdf p. 24. -/
theorem pentagon_at_two_three :
    (pentagon.toriMap ℚ).1 (pt (Units.mk0 2 two_ne_zero) (Units.mk0 3 three_ne_zero)) =
      some (pt (Units.mk0 2 two_ne_zero) (Units.mk0 3 three_ne_zero)) :=
  pentagon_fst_pos _ (by rw [pt_zero, Units.val_mk0]; norm_num)
    (by rw [pt_one, Units.val_mk0]; norm_num)

/-- At the base object both charts have rank two: `A_{|i|}` and `X_{|i|}` are of the same
dimension `|I| = 2`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 9,
where the two spaces are said to have the same dimension. -/
theorem base_finrank :
    Module.finrank ℤ (((xPositiveSpace lattice).ψ.obj base : PositiveTorus.Birational) :
      PositiveTorus).Λ = 2 ∧
    Module.finrank ℤ (((aPositiveSpace lattice).ψ.obj base : PositiveTorus.Birational) :
      PositiveTorus).Λ = 2 :=
  ⟨(Module.finrank_eq_card_basis base.obj.as.as.basis).trans (Fintype.card_fin 2),
    (Module.finrank_eq_card_basis base.obj.as.as.quasidualBasis).trans (Fintype.card_fin 2)⟩

/-- In `G_{|i|}` the class of `σ₁₀ ∘ μ₁` is not `𝟙` and its fifth power is. A reading of `G`
without the quotient by trivial transformations fails the second clause; a reading that kills
every loop fails the first.
See more: fock-goncharov-cluster-ensembles, §1.2, pdf p. 9, and Corollary 2.18, pdf p. 24. -/
theorem stepHom_one_and_five :
    stepHom ≠ 𝟙 base ∧ stepHom ≫ stepHom ≫ stepHom ≫ stepHom ≫ stepHom = 𝟙 base :=
  ⟨stepHom_ne_id, stepHom_pow_five⟩

/-- Corollary 2.18 in `G_{|i|}`: the class of `σ₁₀ ∘ μ₁` has order exactly five; a reading with
period `h = 3` (the Coxeter number) or `h + 2 = 5` replaced by a smaller period fails one of the
clauses.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.5,
Corollary 2.18, pdf p. 24. -/
theorem stepHom_exact_order :
    stepHom ≫ stepHom ≫ stepHom ≠ 𝟙 base ∧
      stepHom ≫ stepHom ≫ stepHom ≫ stepHom ≫ stepHom = 𝟙 base :=
  ⟨stepHom_order_five.2.2.1, stepHom_order_five.2.2.2.2⟩

/-- On `X_{|i|}`: `ψ_X` sends none of the powers one to four of the class of `σ₁₀ ∘ μ₁` to `𝟙`,
and the fifth to `𝟙`: the transition `ψ_X(σ₁₀ ∘ μ₁)` of the positive space has order five.
See more: fock-goncharov-cluster-ensembles, §2.5, Corollary 2.18, pdf p. 24. -/
theorem xPositiveSpace_powers :
    (xPositiveSpace lattice).ψ.map stepHom ≠ 𝟙 _ ∧
    (xPositiveSpace lattice).ψ.map (stepHom ≫ stepHom) ≠ 𝟙 _ ∧
    (xPositiveSpace lattice).ψ.map (stepHom ≫ stepHom ≫ stepHom) ≠ 𝟙 _ ∧
    (xPositiveSpace lattice).ψ.map (stepHom ≫ stepHom ≫ stepHom ≫ stepHom) ≠ 𝟙 _ ∧
    (xPositiveSpace lattice).ψ.map (stepHom ≫ stepHom ≫ stepHom ≫ stepHom ≫ stepHom) = 𝟙 _ :=
  ⟨xPositiveSpace_map_stepHom_ne_id, xPositiveSpace_map_stepHom_pow_two_ne_id,
    xPositiveSpace_map_stepHom_pow_three_ne_id, xPositiveSpace_map_stepHom_pow_four_ne_id,
    xPositiveSpace_pentagon⟩

/-- The class of the pentagon transformation is `𝟙`, the class of the generator is not, and
classes compose (`classOf_comp`): the class of the pentagon is the fifth power of `stepHom`.
See more: fock-goncharov-cluster-ensembles, §1.2, pdf p. 9. -/
theorem classOf_pentagon :
    classOf pentagon = 𝟙 base ∧ classOf step ≠ 𝟙 base ∧
      classOf pentagon = stepHom ≫ stepHom ≫ stepHom ≫ stepHom ≫ stepHom := by
  have h5 : classOf pentagon = stepHom ≫ stepHom ≫ stepHom ≫ stepHom ≫ stepHom := by
    rw [pentagon, classOf_comp, classOf_comp, classOf_comp, classOf_comp]
    simp only [Category.assoc]
    rfl
  exact ⟨h5.trans stepHom_pow_five, stepHom_ne_id, h5⟩

/-- The coordinates of `e₀ + 2 e₁ - 3 e₀` are `(-2, 2)`.
See more: fock-goncharov-cluster-ensembles, §1.2, pdf p. 8 (the lattice of the seed torus). -/
theorem latticeCoord_value :
    latticeCoord 0 (lattice.basis 0 + 2 • lattice.basis 1 - 3 • lattice.basis 0) = -2 ∧
      latticeCoord 1 (lattice.basis 0 + 2 • lattice.basis 1 - 3 • lattice.basis 0) = 2 := by
  simp only [map_sub, map_add, map_nsmul, latticeCoord_basis]
  norm_num

/-- Evaluation at `(2, 3)` of the Laurent polynomial `X₀ X₁⁻¹ + 1` is `5/3`, and of `X₀² X₁` is
`12`.
See more: fock-goncharov-cluster-ensembles, §2.5, Corollary 2.18, pdf p. 24. -/
theorem evalTwoThree_value :
    evalTwoThree ((fun v : Fin 2 → ℤ => @AddMonoidAlgebra.single ℚ lattice.xPositive.Λ _ v 1)
        (lattice.basis 0 - lattice.basis 1) + 1) = 5 / 3 ∧
      evalTwoThree ((fun v : Fin 2 → ℤ => @AddMonoidAlgebra.single ℚ lattice.xPositive.Λ _ v 1)
        (lattice.basis 0 + lattice.basis 0 + lattice.basis 1)) = 12 := by
  simp only [map_add, map_one, evalTwoThree_single, map_sub, latticeCoord_basis]
  norm_num

/-- The `A₂` pentagon on both positive spaces: on the `A₂` seed `(σ_ij ∘ μ_i)⁵` is trivial on
both tori, so it goes to `𝟙` under both `ψ_A` and `ψ_X`; the generator itself does not.
See more: fock-goncharov-cluster-ensembles, §1.2, Proposition 1.8, pdf p. 9. -/
theorem pentagon_row :
    pentagon.IsTrivial ∧
    (aPositiveSpace lattice).ψ.map (stepHom ≫ stepHom ≫ stepHom ≫ stepHom ≫ stepHom) = 𝟙 _ ∧
    (xPositiveSpace lattice).ψ.map (stepHom ≫ stepHom ≫ stepHom ≫ stepHom ≫ stepHom) = 𝟙 _ ∧
    (aPositiveSpace lattice).ψ.map stepHom ≠ 𝟙 _ ∧ (xPositiveSpace lattice).ψ.map stepHom ≠ 𝟙 _ :=
  ⟨pentagon_isTrivial, aPositiveSpace_pentagon, xPositiveSpace_pentagon,
    aPositiveSpace_map_stepHom_ne_id, xPositiveSpace_map_stepHom_ne_id⟩

/-- The pentagon read on the transition maps of `X_{|i|}`: the fifth power of `ψ_X(σ₁₀ ∘ μ₁)` is
`𝟙`, while `ψ_X(σ₁₀ ∘ μ₁)` is not.
See more: fock-goncharov-cluster-ensembles, §1.2, Proposition 1.8, pdf p. 9. -/
theorem xPositiveSpace_transition_order_five :
    (xPositiveSpace lattice).ψ.map stepHom ≠ 𝟙 _ ∧
    (xPositiveSpace lattice).ψ.map stepHom ≫ (xPositiveSpace lattice).ψ.map stepHom ≫
      (xPositiveSpace lattice).ψ.map stepHom ≫ (xPositiveSpace lattice).ψ.map stepHom ≫
      (xPositiveSpace lattice).ψ.map stepHom = 𝟙 _ :=
  ⟨xPositiveSpace_map_stepHom_ne_id, xPositiveSpace_map_stepHom_pow_five⟩

/-- The pentagon read on the transition maps of `A_{|i|}`: the fifth power of `ψ_A(σ₁₀ ∘ μ₁)` is
`𝟙`, while `ψ_A(σ₁₀ ∘ μ₁)` is not.
See more: fock-goncharov-cluster-ensembles, §1.2, Proposition 1.8, pdf p. 9. -/
theorem aPositiveSpace_transition_order_five :
    (aPositiveSpace lattice).ψ.map stepHom ≠ 𝟙 _ ∧
    (aPositiveSpace lattice).ψ.map stepHom ≫ (aPositiveSpace lattice).ψ.map stepHom ≫
      (aPositiveSpace lattice).ψ.map stepHom ≫ (aPositiveSpace lattice).ψ.map stepHom ≫
      (aPositiveSpace lattice).ψ.map stepHom = 𝟙 _ :=
  ⟨aPositiveSpace_map_stepHom_ne_id, aPositiveSpace_map_stepHom_pow_five⟩

/-- Every seed isomorphism `μ₀(A₂) → A₂` is the transposition `σ₀₁` of `mirrorSwap`, which is not
the identity.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.5, Case A₂,
pdf p. 23, where the mutated seed is identified with the original one by this transposition. -/
theorem mirrorSwap_sigma_unique (e : (lattice.mutate 0 zero_not_frozen).Iso lattice) :
    e.σ = mirrorSwap.σ ∧ mirrorSwap.σ ≠ 1 := by
  refine ⟨?_, fun h => ?_⟩
  · rcases perm_fin_two e.σ with h | h
    · have := e.form_eq 0 1
      have hf : max ⌊(-1 : ℚ)⌋ 0 = 0 := by norm_num
      rw [h] at this
      simp [mutate, form_basis, ε_one_zero, hf] at this
      norm_num at this
    · exact h
  · have := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
    simp [mirrorSwap] at this

/-- The mirror generator is defined at every `K`-point with `1 + X₀` a unit. -/
theorem mirrorStep_fst_isSome {K : Type} [CommRing K] (x : (Fin 2 → ℤ) →+ Additive Kˣ)
    (hu : IsUnit (1 + ((x (lattice.basis 0)).toMul : K))) :
    ∃ y, (mirrorStep.toriMap K).1 x = some y := by
  simp only [mirrorStep, ClusterTransformation.toriMap, Option.bind, ClusterStep.xMap]
  rw [dif_pos hu]
  exact ⟨_, rfl⟩

/-- The mirror generator at the `ℚ`-point `(X₀, X₁) = (2, 3)`: defined, with value
`(X₁ (1 + X₀), X₀⁻¹) = (9, 1/2)`; its tropical form is the print's `x ↦ y + max(0, x)`,
`y ↦ -x`. The orientation of Proposition 1.8 gives `(1/3, 3/2)` at the same point
(`step_at_two_three`): the two generators differ.
See more: fock-goncharov-cluster-ensembles, §2.5, Case A₂, pdf p. 23. -/
theorem mirrorStep_at_two_three : ∃ y, (mirrorStep.toriMap ℚ).1 (pt (Units.mk0 2 two_ne_zero)
    (Units.mk0 3 three_ne_zero)) = some y ∧ ((y (lattice.basis 0)).toMul : ℚ) = 9 ∧
      ((y (lattice.basis 1)).toMul : ℚ) = 1 / 2 := by
  have hu : IsUnit (1 + ((pt (Units.mk0 2 two_ne_zero) (Units.mk0 3 three_ne_zero)
      (lattice.basis 0)).toMul : ℚ)) := isUnit_iff_ne_zero.2 (by rw [pt_zero]; norm_num)
  obtain ⟨y, hy⟩ := mirrorStep_fst_isSome _ hu
  obtain ⟨u, hu1, h0, h1⟩ := mirrorStep_xMap_spec _ _ hy
  refine ⟨y, hy, ?_, ?_⟩
  · rw [h0, Units.val_mul, hu1, pt_zero, pt_one, Units.val_mk0, Units.val_mk0]
    norm_num
  · rw [h1, Units.val_inv_eq_inv_val, pt_zero, Units.val_mk0]
    norm_num

/-- One pass of the mirror generator keeps a positive `ℚ`-point defined and positive. -/
theorem mirrorStep_fst_pos (x : (Fin 2 → ℤ) →+ Additive ℚˣ)
    (h0 : 0 < ((x (lattice.basis 0)).toMul : ℚ)) (h1 : 0 < ((x (lattice.basis 1)).toMul : ℚ)) :
    ∃ y, (mirrorStep.toriMap ℚ).1 x = some y ∧ 0 < ((y (lattice.basis 0)).toMul : ℚ) ∧
      0 < ((y (lattice.basis 1)).toMul : ℚ) := by
  obtain ⟨y, hy⟩ := mirrorStep_fst_isSome x (isUnit_iff_ne_zero.2 (by positivity))
  obtain ⟨u, hu, e0, e1⟩ := mirrorStep_xMap_spec _ _ hy
  refine ⟨y, hy, ?_, ?_⟩
  · rw [e0, Units.val_mul, hu]
    positivity
  · rw [e1, Units.val_inv_eq_inv_val]
    positivity

/-- Corollary 2.18 (`µ⁵ = Id`) on the positive `ℚ`-points: `(σ₀₁ ∘ μ₀)⁵` is defined at `(2, 3)`
and returns it.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.5,
Corollary 2.18, pdf p. 24, which states that the fifth power of this map is the identity. -/
theorem mirrorPentagon_at_two_three :
    (mirrorPentagon.toriMap ℚ).1 (pt (Units.mk0 2 two_ne_zero) (Units.mk0 3 three_ne_zero)) =
      some (pt (Units.mk0 2 two_ne_zero) (Units.mk0 3 three_ne_zero)) := by
  set x := pt (Units.mk0 2 two_ne_zero) (Units.mk0 3 three_ne_zero)
  have h0 : 0 < ((x (lattice.basis 0)).toMul : ℚ) := by rw [pt_zero, Units.val_mk0]; norm_num
  have h1 : 0 < ((x (lattice.basis 1)).toMul : ℚ) := by rw [pt_one, Units.val_mk0]; norm_num
  obtain ⟨y1, e1, p1, q1⟩ := mirrorStep_fst_pos x h0 h1
  obtain ⟨y2, e2, p2, q2⟩ := mirrorStep_fst_pos y1 p1 q1
  obtain ⟨y3, e3, p3, q3⟩ := mirrorStep_fst_pos y2 p2 q2
  obtain ⟨y4, e4, p4, q4⟩ := mirrorStep_fst_pos y3 p3 q3
  obtain ⟨y5, e5, -, -⟩ := mirrorStep_fst_pos y4 p4 q4
  have h : (mirrorPentagon.toriMap ℚ).1 x = some y5 := by
    rw [mirrorPentagon, toriMap_fst_comp_mirrorStep, toriMap_fst_comp_mirrorStep,
      toriMap_fst_comp_mirrorStep, toriMap_fst_comp_mirrorStep]
    simp only [e1, e2, e3, e4, e5, Option.bind_some]
  rw [h, (mirrorPentagon_isTrivial ℚ).1 x y5 h]

/-- In `G_{|i|}` the class `µ` of the mirror generator is not `𝟙` and `µ⁵ = 𝟙`; under `ψ_A`
and `ψ_X` the same (Corollary 2.18 read in the coordinate groupoid and on both positive spaces).
See more: fock-goncharov-cluster-ensembles, §2.5, Corollary 2.18, pdf p. 24. -/
theorem mirrorStepHom_rows :
    mirrorStepHom ≠ 𝟙 base ∧
    mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom = 𝟙 base ∧
    (aPositiveSpace lattice).ψ.map mirrorStepHom ≠ 𝟙 _ ∧
    (xPositiveSpace lattice).ψ.map mirrorStepHom ≠ 𝟙 _ ∧
    (aPositiveSpace lattice).ψ.map mirrorStepHom ≫ (aPositiveSpace lattice).ψ.map mirrorStepHom ≫
      (aPositiveSpace lattice).ψ.map mirrorStepHom ≫
      (aPositiveSpace lattice).ψ.map mirrorStepHom ≫
      (aPositiveSpace lattice).ψ.map mirrorStepHom = 𝟙 _ ∧
    (xPositiveSpace lattice).ψ.map mirrorStepHom ≫ (xPositiveSpace lattice).ψ.map mirrorStepHom ≫
      (xPositiveSpace lattice).ψ.map mirrorStepHom ≫
      (xPositiveSpace lattice).ψ.map mirrorStepHom ≫
      (xPositiveSpace lattice).ψ.map mirrorStepHom = 𝟙 _ :=
  ⟨fun h => xPositiveSpace_map_mirrorStepHom_ne_id
      ((congrArg (xPositiveSpace lattice).ψ.map h).trans ((xPositiveSpace lattice).ψ.map_id _)),
    mirrorStepHom_pow_five, aPositiveSpace_map_mirrorStepHom_ne_id,
    xPositiveSpace_map_mirrorStepHom_ne_id, aPositiveSpace_map_mirrorStepHom_pow_five,
    xPositiveSpace_map_mirrorStepHom_pow_five⟩

/-- Corollary 2.18 for the printed `µ = σ1,2 ◦ µ1` (the mirror): in `G_{|i|}` its square, cube and
fourth power are not `𝟙`, its fifth power is; a reading with period `h = 3` fails the cube.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §2.5,
Corollary 2.18, pdf p. 24, which states that the fifth power of `µ` is the identity. -/
theorem mirrorStepHom_exact_order :
    mirrorStepHom ≫ mirrorStepHom ≠ 𝟙 base ∧
      mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom ≠ 𝟙 base ∧
      mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom ≠ 𝟙 base ∧
      mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom = 𝟙 base :=
  mirrorStepHom_order_five.2

/-- On `X_{|i|}`: the transition `ψ_X(σ₀₁ ∘ μ₀)` has its second to fourth powers `≠ 𝟙`.
See more: fock-goncharov-cluster-ensembles, §2.5, Corollary 2.18, pdf p. 24. -/
theorem xPositiveSpace_mirror_powers :
    (xPositiveSpace lattice).ψ.map (mirrorStepHom ≫ mirrorStepHom) ≠ 𝟙 _ ∧
    (xPositiveSpace lattice).ψ.map (mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom) ≠ 𝟙 _ ∧
    (xPositiveSpace lattice).ψ.map
      (mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom ≫ mirrorStepHom) ≠ 𝟙 _ :=
  ⟨xPositiveSpace_map_mirrorStepHom_pow_two_ne_id, xPositiveSpace_map_mirrorStepHom_pow_three_ne_id,
    xPositiveSpace_map_mirrorStepHom_pow_four_ne_id⟩

end ClusterEnsemble.A2PentagonSanity
