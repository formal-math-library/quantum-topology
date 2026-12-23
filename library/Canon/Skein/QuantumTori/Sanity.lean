import Canon.Skein.QuantumTori

namespace QuantumToriSanity

open Canon.Skein Canon.Skein.LaurentTorus MeasureTheory

/-- The character `e_{0,0}(x, y) = 1` on `T²`, as a continuous map. -/
theorem fourier_zero_comp_mul_fourier_zero_comp :
    (fourier (0 : ℤ) : C(UnitAddCircle, ℂ)).comp ContinuousMap.fst *
      (fourier (0 : ℤ) : C(UnitAddCircle, ℂ)).comp ContinuousMap.snd = 1 := by
  ext z
  simp

/-- The character `e_1` of `ℝ/ℤ` is additive: `e_1(x + y) = e_1(x) e_1(y)`. -/
theorem fourier_one_add (x y : UnitAddCircle) :
    fourier 1 (x + y) = fourier (1 : ℤ) x * fourier (1 : ℤ) y := by
  simp [fourier_apply, AddCircle.toCircle_add]

/-- [Frohman–Gelca §3] `det((1, 0); (0, 1)) = 1`. Catches the determinant with the opposite
sign (`qr − ps`), which turns `lm = t² ml` into `ml = t² lm`.
Catalogue: qt-def-noncommutative-torus-algebraic-laurent-polynomial-model--skein-flat. -/
theorem det_one_zero_zero_one : det (1, 0) (0, 1) = 1 := by
  simp [det]

/-- [Frohman–Gelca §3] `l^{(1,0)} = l`. Catches `l` and `m` exchanged in the monomials
`(p, q) ↦ l^p m^q`.
Catalogue: qt-def-noncommutative-torus-algebraic-laurent-polynomial-model--skein-flat. -/
theorem monomial_one_zero (t : ℂˣ) : monomial t (1, 0) = l t := by
  simp [monomial]

/-- [Frohman–Gelca §3] `e_{1,1} = t^{-1} l m`. Catches the normalisation `t^{pq}` in place of
`t^{-pq}`.
Catalogue: qt-def-noncommutative-torus-algebraic-laurent-polynomial-model--skein-flat. -/
theorem basisElem_one_one (t : ℂˣ) :
    basisElem t (1, 1) =
      (t : ℂ) ^ (-1 : ℤ) • ((l t * m t : (LaurentTorus t)ˣ) : LaurentTorus t) := by
  simp [basisElem, monomial]

/-- [Frohman–Gelca §3] The defining relation `lm = t² ml`. Catches `l` replaced by `l⁻¹` or
`m` by `m⁻¹`, `t` in place of `t²`, and the relation reversed or with `λ⁻¹`.
Catalogue: qt-def-noncommutative-torus-algebraic-laurent-polynomial-model--skein-flat. -/
theorem l_mul_m_eq (t : ℂˣ) :
    (l t * m t : LaurentTorus t) = (t : ℂ) ^ 2 • (m t * l t : LaurentTorus t) := by
  change HeisenbergTorus.gen (t ^ 2) .u * HeisenbergTorus.gen (t ^ 2) .v =
    (t : ℂ) ^ 2 • (HeisenbergTorus.gen (t ^ 2) .v * HeisenbergTorus.gen (t ^ 2) .u)
  rw [← Units.val_pow_eq_pow_val]
  exact (map_mul _ _ _).symm.trans ((RingQuot.mkAlgHom_rel ℂ ⟨4, rfl, rfl⟩).trans
    ((map_smul _ _ _).trans (congrArg _ (map_mul _ _ _))))

/-- [Frohman–Gelca §3] At `t = 1` the units `l` and `m` commute.
Catalogue: qt-def-noncommutative-torus-algebraic-laurent-polynomial-model--skein-flat. -/
theorem commute_l_m_one : Commute (l 1) (m 1) := by
  apply Units.ext
  simpa using l_mul_m_eq 1

/-- [Frohman–Gelca §3] At `t = 1` the product is the commutative product of Laurent
monomials, `l^a l^b = l^{a+b}`: the classical torus. Catches any twist surviving at `t = 1`.
Catalogue: qt-def-noncommutative-torus-algebraic-laurent-polynomial-model--skein-flat. -/
theorem monomial_mul_monomial_one (a b : ℤ × ℤ) :
    monomial 1 a * monomial 1 b = monomial 1 (a + b) := by
  simp only [monomial, ← Units.val_mul, Prod.fst_add, Prod.snd_add, zpow_add]
  congr 1
  rw [mul_assoc, ← mul_assoc (m 1 ^ a.2), (commute_l_m_one.zpow_zpow b.1 a.2).symm.eq]
  group

/-- [Frohman–Gelca §3] `C_1` is not the zero ring (it maps onto `ℂ` by `l, m ↦ 1`). Catches
relations that collapse the algebra.
Catalogue: qt-def-noncommutative-torus-algebraic-laurent-polynomial-model--skein-flat. -/
theorem laurentTorus_one_ne_zero : (1 : LaurentTorus 1) ≠ 0 := by
  have φ : LaurentTorus 1 →ₐ[ℂ] ℂ := RingQuot.liftAlgHom ℂ
    ⟨FreeAlgebra.lift ℂ fun _ => (1 : ℂ), by
      rintro _ _ ⟨i, rfl, rfl⟩
      fin_cases i <;> simp [heisenbergLhs, heisenbergRhs]⟩
  intro h
  simpa using congrArg φ h

/-- [Frohman–Gelca §3] The fifth relation has left-hand side `uv`. Catches the relation written
in the opposite order, `vu = λuv`.
Catalogue: qt-def-noncommutative-torus-algebraic-laurent-polynomial-model--skein-flat. -/
theorem heisenbergLhs_four :
    heisenbergLhs 4 = FreeAlgebra.ι ℂ HeisenbergGen.u * FreeAlgebra.ι ℂ HeisenbergGen.v := rfl

/-- [Frohman–Gelca §3] The fifth relation has right-hand side `λvu`. Catches `λ⁻¹` in place of
`λ`.
Catalogue: qt-def-noncommutative-torus-algebraic-laurent-polynomial-model--skein-flat. -/
theorem heisenbergRhs_four (q : ℂˣ) :
    heisenbergRhs q 4 =
      (q : ℂ) • (FreeAlgebra.ι ℂ HeisenbergGen.v * FreeAlgebra.ι ℂ HeisenbergGen.u) := rfl

/-- [Frohman–Gelca §3] `uv = λvu` holds for the generators, the second factor written through
Mathlib's `RingQuot.mkAlgHom`. Catches the relation reversed or with `λ⁻¹`.
Catalogue: qt-def-noncommutative-torus-algebraic-laurent-polynomial-model--skein-flat. -/
theorem heisenbergTorus_gen_u_mul_gen_v (q : ℂˣ) :
    HeisenbergTorus.gen q HeisenbergGen.u *
        @id (HeisenbergTorus q) (RingQuot.mkAlgHom ℂ _ (FreeAlgebra.ι ℂ HeisenbergGen.v)) =
      (q : ℂ) •
        (HeisenbergTorus.gen q HeisenbergGen.v * HeisenbergTorus.gen q HeisenbergGen.u) := by
  have := RingQuot.mkAlgHom_rel ℂ
    (s := fun a b => ∃ i : Fin 5, a = heisenbergLhs i ∧ b = heisenbergRhs q i)
    (x := FreeAlgebra.ι ℂ HeisenbergGen.u * FreeAlgebra.ι ℂ HeisenbergGen.v)
    (y := (q : ℂ) • (FreeAlgebra.ι ℂ HeisenbergGen.v * FreeAlgebra.ι ℂ HeisenbergGen.u))
    ⟨4, rfl, rfl⟩
  simp only [map_mul, map_smul] at this
  exact this

/-- [Frohman–Gelca §3] `u u⁻¹ = 1`. Catches generators that are not invertible.
Catalogue: qt-def-noncommutative-torus-algebraic-laurent-polynomial-model--skein-flat. -/
theorem heisenbergTorus_gen_u_mul_gen_uInv (q : ℂˣ) :
    HeisenbergTorus.gen q HeisenbergGen.u * HeisenbergTorus.gen q HeisenbergGen.uInv = 1 := by
  have := RingQuot.mkAlgHom_rel ℂ
    (s := fun a b => ∃ i : Fin 5, a = heisenbergLhs i ∧ b = heisenbergRhs q i)
    (x := FreeAlgebra.ι ℂ HeisenbergGen.u * FreeAlgebra.ι ℂ HeisenbergGen.uInv) (y := 1)
    ⟨0, rfl, rfl⟩
  simp only [map_mul, map_one] at this
  exact this

/-- [Frohman–Gelca §3] At `λ = 1` the Heisenberg torus is not the zero ring (it maps onto `ℂ`
by `u, u⁻¹, v, v⁻¹ ↦ 1`). Catches relations that collapse the algebra.
Catalogue: qt-def-noncommutative-torus-algebraic-laurent-polynomial-model--skein-flat. -/
theorem heisenbergTorus_one_ne_zero : (1 : HeisenbergTorus 1) ≠ 0 := by
  have φ : HeisenbergTorus 1 →ₐ[ℂ] ℂ := RingQuot.liftAlgHom ℂ
    ⟨FreeAlgebra.lift ℂ fun _ => (1 : ℂ), by
      rintro _ _ ⟨i, rfl, rfl⟩
      fin_cases i <;> simp [heisenbergLhs, heisenbergRhs]⟩
  intro h
  simpa using congrArg φ h

/-- [Frohman–Gelca §3] `Θ(l) = l⁻¹`. Catches `Θ` the identity.
Catalogue: qt-def-order-two-automorphism-of-the-noncommutative-torus-laurent-p--skein-flat. -/
theorem theta_l (t : ℂˣ) : theta t (l t) = ((l t)⁻¹ : (LaurentTorus t)ˣ) := by
  change theta t (RingQuot.mkAlgHom ℂ _ (FreeAlgebra.ι ℂ .u)) = _
  erw [theta, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  rfl

/-- [Frohman–Gelca §3] `Θ(l⁻¹) = l`.
Catalogue: qt-def-order-two-automorphism-of-the-noncommutative-torus-laurent-p--skein-flat. -/
theorem theta_l_inv (t : ℂˣ) : theta t ((l t)⁻¹ : (LaurentTorus t)ˣ) = l t := by
  change theta t (RingQuot.mkAlgHom ℂ _ (FreeAlgebra.ι ℂ .uInv)) = _
  erw [theta, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  rfl

/-- [Frohman–Gelca §3] `Θ(m) = m⁻¹`. Catches `Θ` the identity.
Catalogue: qt-def-order-two-automorphism-of-the-noncommutative-torus-laurent-p--skein-flat. -/
theorem theta_m (t : ℂˣ) : theta t (m t) = ((m t)⁻¹ : (LaurentTorus t)ˣ) := by
  change theta t (RingQuot.mkAlgHom ℂ _ (FreeAlgebra.ι ℂ .v)) = _
  erw [theta, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  rfl

/-- [Frohman–Gelca §3] `Θ(m⁻¹) = m`.
Catalogue: qt-def-order-two-automorphism-of-the-noncommutative-torus-laurent-p--skein-flat. -/
theorem theta_m_inv (t : ℂˣ) : theta t ((m t)⁻¹ : (LaurentTorus t)ˣ) = m t := by
  change theta t (RingQuot.mkAlgHom ℂ _ (FreeAlgebra.ι ℂ .vInv)) = _
  erw [theta, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  rfl

/-- [Frohman–Gelca §3] `Θ` is multiplicative on `l` and `m`: `Θ(lm) = l⁻¹m⁻¹`. Catches `Θ` the
identity.
Catalogue: qt-def-order-two-automorphism-of-the-noncommutative-torus-laurent-p--skein-flat. -/
theorem theta_l_mul_m (t : ℂˣ) :
    theta t (l t * m t) = (((l t)⁻¹ * (m t)⁻¹ : (LaurentTorus t)ˣ) : LaurentTorus t) := by
  rw [map_mul, theta_l, theta_m, Units.val_mul]

/-- [Frohman–Gelca §3] `Θ` is Mathlib's `RingQuot.liftAlgHom` of the generator map sending `u`
to `l⁻¹`. Catches `Θ` the identity.
Catalogue: qt-def-order-two-automorphism-of-the-noncommutative-torus-laurent-p--skein-flat. -/
theorem liftAlgHom_symm_theta_u (t : ℂˣ) :
    ((RingQuot.liftAlgHom ℂ).symm (theta t)).1 (FreeAlgebra.ι ℂ .u) =
      ((l t)⁻¹ : (LaurentTorus t)ˣ) := by
  rw [(RingQuot.liftAlgHom ℂ).symm_apply_eq.mpr
    (RingQuot.eq_liftAlgHom_comp_mkAlgHom ℂ (theta t))]
  exact theta_l t

/-- [Frohman–Gelca §3] `Θ` sends the unit `l` to `l⁻¹`, as a map of unit groups.
Catalogue: qt-def-order-two-automorphism-of-the-noncommutative-torus-laurent-p--skein-flat. -/
theorem units_map_theta_l (t : ℂˣ) :
    Units.map (theta t : LaurentTorus t →* LaurentTorus t) (l t) = (l t)⁻¹ :=
  Units.ext (theta_l t)

/-- [Frohman–Gelca §3] `Θ` sends the unit `m` to `m⁻¹`, as a map of unit groups.
Catalogue: qt-def-order-two-automorphism-of-the-noncommutative-torus-laurent-p--skein-flat. -/
theorem units_map_theta_m (t : ℂˣ) :
    Units.map (theta t : LaurentTorus t →* LaurentTorus t) (m t) = (m t)⁻¹ :=
  Units.ext (theta_m t)

/-- [Frohman–Gelca §3, characterisation 1] `Θ(e_{p,q}) = e_{-p,-q}`. Catches `Θ` the identity, and a `Θ` that fixes the normalisation `t^{-pq}` wrongly.
Catalogue: qt-def-order-two-automorphism-of-the-noncommutative-torus-laurent-p--skein-flat. -/
theorem theta_basisElem (t : ℂˣ) (a : ℤ × ℤ) : theta t (basisElem t a) = basisElem t (-a) := by
  rw [basisElem, basisElem, map_smul, monomial, monomial]
  congr 1
  · simp
  · have hc : ∀ w : (LaurentTorus t)ˣ,
        theta t w = (Units.map (theta t : LaurentTorus t →* LaurentTorus t) w : LaurentTorus t) :=
      fun _ => rfl
    rw [hc, map_mul, map_zpow, map_zpow, units_map_theta_l, units_map_theta_m, Prod.fst_neg,
      Prod.snd_neg, inv_zpow', inv_zpow']

/-- [Frohman–Gelca §3] `Θ(e_{1,2}) = e_{-1,-2}`.
Catalogue: qt-def-order-two-automorphism-of-the-noncommutative-torus-laurent-p--skein-flat. -/
theorem theta_basisElem_one_two (t : ℂˣ) : theta t (basisElem t (1, 2)) = basisElem t (-1, -2) :=
  theta_basisElem t (1, 2)

/-- [Frohman–Gelca §3, characterisation 2] `Θ ∘ Θ = id`: `Θ` has order two, so it is an
automorphism.
Catalogue: qt-def-order-two-automorphism-of-the-noncommutative-torus-laurent-p--skein-flat. -/
theorem theta_comp_theta (t : ℂˣ) : (theta t).comp (theta t) = AlgHom.id ℂ (LaurentTorus t) := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext g
  cases g
  · exact (congrArg (theta t) (theta_l t)).trans (theta_l_inv t)
  · exact (congrArg (theta t) (theta_l_inv t)).trans (theta_l t)
  · exact (congrArg (theta t) (theta_m t)).trans (theta_m_inv t)
  · exact (congrArg (theta t) (theta_m_inv t)).trans (theta_m t)

/-- [Frohman–Gelca §3] The symmetric part is Mathlib's `AlgHom.equalizer` of `Θ` and the
identity. Catches the whole algebra in its place.
Catalogue: qt-def-invariant-subalgebra-of-the-noncommutative-torus-laurent-pol--skein-flat. -/
theorem symmetricPart_eq_equalizer (t : ℂˣ) :
    symmetricPart t = AlgHom.equalizer (theta t) (AlgHom.id ℂ _) := rfl

/-- [Frohman–Gelca §3] The noncommutative cosine `e_{p,q} + e_{-p,-q}` is symmetric. Catches the
zero subalgebra, or `Θ` fixing only the scalars.
Catalogue: qt-def-invariant-subalgebra-of-the-noncommutative-torus-laurent-pol--skein-flat. -/
theorem cosine_mem_symmetricPart (t : ℂˣ) (a : ℤ × ℤ) :
    basisElem t a + basisElem t (-a) ∈ symmetricPart t := by
  change theta t (basisElem t a + basisElem t (-a)) = basisElem t a + basisElem t (-a)
  rw [map_add, theta_basisElem, theta_basisElem, neg_neg, add_comm]

/-- [Frohman–Gelca §3] `e_{1,2} + e_{-1,-2}` is symmetric.
Catalogue: qt-def-invariant-subalgebra-of-the-noncommutative-torus-laurent-pol--skein-flat. -/
theorem cosine_one_two_mem_symmetricPart (t : ℂˣ) :
    basisElem t (1, 2) + basisElem t (-1, -2) ∈ symmetricPart t :=
  cosine_mem_symmetricPart t (1, 2)

/-- [Frohman–Gelca §3] Closure under the product: `(l + l⁻¹)(m + m⁻¹)` is symmetric. Catches a
symmetric part that is only a subspace.
Catalogue: qt-def-invariant-subalgebra-of-the-noncommutative-torus-laurent-pol--skein-flat. -/
theorem cosine_l_mul_cosine_m_mem_symmetricPart (t : ℂˣ) :
    ((l t : LaurentTorus t) + ((l t)⁻¹ : (LaurentTorus t)ˣ)) *
      ((m t : LaurentTorus t) + ((m t)⁻¹ : (LaurentTorus t)ˣ)) ∈ symmetricPart t := by
  refine Subalgebra.mul_mem _ ?_ ?_
  · change theta t _ = _
    rw [map_add, theta_l, theta_l_inv, add_comm, AlgHom.id_apply]
  · change theta t _ = _
    rw [map_add, theta_m, theta_m_inv, add_comm, AlgHom.id_apply]

/-- [Frohman–Gelca §3, non-instance] At `t = 1`, `l` is not symmetric (the character
`l ↦ 2`, `m ↦ 1` separates `l` from `Θ(l) = l⁻¹`). Catches the whole algebra in place of the
symmetric part.
Catalogue: qt-def-invariant-subalgebra-of-the-noncommutative-torus-laurent-pol--skein-flat. -/
theorem l_not_mem_symmetricPart_one : (l 1 : LaurentTorus 1) ∉ symmetricPart 1 := by
  let φ : LaurentTorus 1 →ₐ[ℂ] ℂ := RingQuot.liftAlgHom ℂ
    ⟨FreeAlgebra.lift ℂ fun g => match g with
      | .u => (2 : ℂ) | .uInv => 2⁻¹ | .v => 1 | .vInv => 1, by
      rintro _ _ ⟨i, rfl, rfl⟩
      fin_cases i <;> norm_num [heisenbergLhs, heisenbergRhs]⟩
  intro h
  change theta 1 (l 1) = l 1 at h
  rw [theta_l] at h
  have h1 : φ ((l 1)⁻¹ : (LaurentTorus 1)ˣ) = 2⁻¹ := by
    erw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  have h2 : φ (l 1) = 2 := by
    erw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  have := congrArg φ h
  rw [h1, h2] at this
  norm_num at this

/-- [Frohman–Gelca §3] Haar measure on `T²` has total mass `1`. Catches an unnormalised measure.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model--skein-flat. -/
theorem torusMeasure_univ : torusMeasure Set.univ = 1 := by
  rw [torusMeasure, ← Set.univ_prod_univ, Measure.prod_prod, UnitAddCircle.measure_univ, one_mul]

/-- [Frohman–Gelca §3] The constant function `1` has norm `1` in `L²(T²)`. Catches `L²` of a
degenerate or unnormalised measure.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model--skein-flat. -/
theorem norm_const_one_torusL2 : ‖(Lp.const 2 torusMeasure (1 : ℂ) : TorusL2)‖ = 1 := by
  rw [Lp.norm_const'] <;> simp [measureReal_def, torusMeasure_univ]

/-- [Frohman–Gelca §3] `torusMulOp f` is pointwise multiplication by `f`, via Mathlib's
`ContinuousLinearMap.mul`. Catches a multiplication operator with the factors' roles changed.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model--skein-flat. -/
theorem torusMulOp_apply_ae (f : C(UnitAddCircle × UnitAddCircle, ℂ)) (g : TorusL2) :
    torusMulOp f g =ᵐ[torusMeasure] fun z => ContinuousLinearMap.mul ℂ ℂ (f z) (g z) := by
  filter_upwards [ContinuousLinearMap.coeFn_holder (ContinuousLinearMap.mul ℂ ℂ) (r := 2)
      (ContinuousMap.toLp ⊤ torusMeasure ℂ f) g,
    ContinuousMap.coeFn_toLp (p := ⊤) (μ := torusMeasure) (𝕜 := ℂ) f] with z hz1 hz2
  rw [← hz2]
  exact hz1

/-- [Frohman–Gelca §3] Multiplication by `1` is the identity of `L²(T²)`.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model--skein-flat. -/
theorem torusMulOp_one (g : TorusL2) : torusMulOp 1 g = g :=
  Lp.ext ((torusMulOp_apply_ae 1 g).trans (Filter.Eventually.of_forall fun z => by simp))

/-- [Frohman–Gelca §3] Multiplication operators compose by multiplying symbols.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model--skein-flat. -/
theorem torusMulOp_mul (f g : C(UnitAddCircle × UnitAddCircle, ℂ)) :
    torusMulOp f * torusMulOp g = torusMulOp (f * g) := by
  ext1 u
  apply Lp.ext
  rw [mul_apply_eq_comp]
  filter_upwards [torusMulOp_apply_ae f (torusMulOp g u), torusMulOp_apply_ae g u,
    torusMulOp_apply_ae (f * g) u] with z h1 h2 h3
  rw [h1, h2, h3]
  simp [mul_assoc]

/-- [Frohman–Gelca §3] The adjoint of multiplication by `f` is multiplication by `f̄`.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model--skein-flat. -/
theorem star_torusMulOp (f : C(UnitAddCircle × UnitAddCircle, ℂ)) :
    star (torusMulOp f) = torusMulOp (star f) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro g k
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [torusMulOp_apply_ae (star f) g, torusMulOp_apply_ae f k] with z h1 h2
  rw [h1, h2]
  simp only [ContinuousLinearMap.mul_apply', ContinuousMap.star_apply, RCLike.inner_apply,
    map_mul, Complex.star_def, Complex.conj_conj]
  ring

/-- [Frohman–Gelca §3] Translation by `0` is the identity of `L²(T²)`. Catches a reflection or
a translation by a fixed nonzero vector.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model--skein-flat. -/
theorem torusTranslate_zero (g : TorusL2) : torusTranslate 0 g = g :=
  Lp.ext ((Lp.coeFn_compMeasurePreserving g (measurePreserving_add_left torusMeasure 0)).trans
    (Filter.Eventually.of_forall fun z => by simp))

/-- [Frohman–Gelca §3] Translation by `0` agrees with Mathlib's `compMeasurePreservingₗᵢ` of the
identity.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model--skein-flat. -/
theorem torusTranslate_zero_eq_comp_id (g : TorusL2) :
    torusTranslate 0 g = Lp.compMeasurePreservingₗᵢ ℂ id (MeasurePreserving.id torusMeasure) g := by
  rw [torusTranslate_zero]
  exact (Lp.compMeasurePreserving_id_apply g).symm

/-- [Frohman–Gelca §3] The unit `e_{0,0}` acts as the identity in the regular representation.
Catches a translation that does not vanish at `a = 0`.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model--skein-flat. -/
theorem regularOp_zero (θ : ℝ) : regularOp θ 0 = ContinuousLinearMap.id ℂ TorusL2 := by
  ext1 g
  have h0 : ((0 : UnitAddCircle), (0 : UnitAddCircle)) = 0 := rfl
  simp [regularOp, h0, torusTranslate_zero, fourier_zero_comp_mul_fourier_zero_comp, torusMulOp_one]

/-- [Frohman–Gelca §3] `e_a` in the regular representation:
`(e_a f)(x, y) = e^{2πi(a₁x + a₂y)} f(x − θa₂, y)` almost everywhere.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model--skein-flat. -/
theorem regularOp_apply_ae (θ : ℝ) (a : ℤ × ℤ) (g : TorusL2) :
    regularOp θ a g =ᵐ[torusMeasure] fun z =>
      ((fourier a.1).comp ContinuousMap.fst * (fourier a.2).comp ContinuousMap.snd :
        C(UnitAddCircle × UnitAddCircle, ℂ)) z *
        g ((((-θ * a.2 : ℝ) : UnitAddCircle), 0) + z) := by
  filter_upwards [torusMulOp_apply_ae
      ((fourier a.1).comp ContinuousMap.fst * (fourier a.2).comp ContinuousMap.snd)
      (torusTranslate (((-θ * a.2 : ℝ) : UnitAddCircle), 0) g),
    Lp.coeFn_compMeasurePreserving g (measurePreserving_add_left torusMeasure
      (((-θ * a.2 : ℝ) : UnitAddCircle), 0))] with z h1 h2
  change torusMulOp _ (torusTranslate _ g) z = _
  rw [h1]
  exact congrArg _ h2

/-- [Frohman–Gelca §3, characterisation 1] `UV = e^{2πiθ} VU` for `U = e_{1,0}`, `V = e_{0,1}`:
the normalisation `t = e^{πiθ}`, `UV = t² VU`. Catches the translation by `−2θa₂` (`A_{2θ}`), and
a translation without the factor `a₂`.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model--skein-flat. -/
theorem regularOp_one_zero_mul_regularOp_zero_one (θ : ℝ) :
    regularOp θ (1, 0) * regularOp θ (0, 1) =
      Complex.exp (2 * Real.pi * Complex.I * θ) • (regularOp θ (0, 1) * regularOp θ (1, 0)) := by
  ext1 g
  apply Lp.ext
  rw [mul_apply_eq_comp, FunLike.coe_smul, Pi.smul_apply, mul_apply_eq_comp]
  have hV := regularOp_apply_ae θ (0, 1) g
  have hU := regularOp_apply_ae θ (1, 0) g
  have hUV := regularOp_apply_ae θ (1, 0) (regularOp θ (0, 1) g)
  have hVU := regularOp_apply_ae θ (0, 1) (regularOp θ (1, 0) g)
  have hUc := (measurePreserving_add_left torusMeasure
      (((-θ * ((0, 1) : ℤ × ℤ).2 : ℝ) : UnitAddCircle),
        (0 : UnitAddCircle))).quasiMeasurePreserving.ae_eq_comp hU
  filter_upwards [hUV, hVU, hV, hUc, Lp.coeFn_smul (Complex.exp (2 * Real.pi * Complex.I * θ))
    (regularOp θ (0, 1) (regularOp θ (1, 0) g))] with z h1 h2 h3 h4 h5
  rw [h5, Pi.smul_apply, h2, h1]
  simp only [Function.comp_apply] at h4
  rw [h4]
  simp only [Int.cast_zero, Int.cast_one, mul_zero, mul_one, QuotientAddGroup.mk_zero,
    Prod.mk_zero_zero, zero_add] at h3 h4 ⊢
  rw [h3]
  simp only [ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.fst_apply,
    ContinuousMap.snd_apply, fourier_zero, Prod.fst_add, Prod.snd_add, zero_add, fourier_one_add,
    fourier_coe_apply, smul_eq_mul, one_mul, mul_one, Int.cast_one]
  have he : Complex.exp (2 * Real.pi * Complex.I * θ) *
      Complex.exp (2 * Real.pi * Complex.I * ((-θ : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add, Complex.ofReal_neg]
    ring_nf
    exact Complex.exp_zero
  simp only [Complex.ofReal_one, div_one]
  linear_combination (-((fourier (1 : ℤ)) z.1 * (fourier (1 : ℤ)) z.2 *
    g ((((-θ : ℝ) : UnitAddCircle), 0) + z))) * he

/-- [Frohman–Gelca §3] At `θ = 0` the operator `e_a` is multiplication by the character `e_a`.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model--skein-flat. -/
theorem regularOp_zero_eq_torusMulOp (a : ℤ × ℤ) :
    regularOp 0 a = torusMulOp ((fourier a.1).comp ContinuousMap.fst *
      (fourier a.2).comp ContinuousMap.snd) := by
  ext1 g
  apply Lp.ext
  filter_upwards [regularOp_apply_ae 0 a g, torusMulOp_apply_ae
    ((fourier a.1).comp ContinuousMap.fst * (fourier a.2).comp ContinuousMap.snd) g] with z h1 h2
  rw [h1, h2]
  simp [Prod.mk_zero_zero]

/-- [Frohman–Gelca §3] The image of the Laurent model, Mathlib's `StarAlgebra.adjoin` of the
`e_{p,q}`, lies in `A_θ`. Catches `A_θ` generated by `l` alone.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model--skein-flat. -/
theorem adjoin_le_rotationAlgebra (θ : ℝ) :
    StarAlgebra.adjoin ℂ (Set.range (regularOp θ)) ≤ rotationAlgebra θ :=
  StarSubalgebra.le_topologicalClosure _

/-- [Frohman–Gelca §3] `m = e_{0,1}` lies in `A_θ`. Catches `A_θ` generated by `l` alone,
or the scalars.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model--skein-flat. -/
theorem regularOp_zero_one_mem_rotationAlgebra (θ : ℝ) :
    regularOp θ (0, 1) ∈ rotationAlgebra θ :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin (R := ℂ) _ ⟨(0, 1), rfl⟩)

/-- [Frohman–Gelca §3] `A_0` is commutative: it is the algebra of continuous functions
on the classical torus. Excludes `rotationAlgebra θ := ⊤`, which is not commutative.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model--skein-flat. -/
theorem mul_comm_rotationAlgebra_zero (x y : rotationAlgebra 0) : x * y = y * x := by
  have hc : ∀ f g : C(UnitAddCircle × UnitAddCircle, ℂ),
      torusMulOp f * torusMulOp g = torusMulOp g * torusMulOp f := fun f g => by
    rw [torusMulOp_mul, torusMulOp_mul, mul_comm]
  have := StarAlgebra.isMulCommutative_adjoin ℂ (s := Set.range (regularOp 0))
    (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      rw [regularOp_zero_eq_torusMulOp, regularOp_zero_eq_torusMulOp]
      exact hc _ _)
    (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      rw [regularOp_zero_eq_torusMulOp, regularOp_zero_eq_torusMulOp, star_torusMulOp]
      exact hc _ _)
  exact (StarSubalgebra.commRingTopologicalClosure _ mul_comm').mul_comm x y

section Twisted

variable (F : FiniteTypeSurface) (h : ∃! ω, IsIntersectionForm F ω)

/-- [FKL unicity (3.6)] The relations' left-hand sides are `[γ]²` and `[γ][γ']`, as a
`Sum.elim`. Catches the square dropped from the first relation.
Catalogue: qt-def-twisted-group-algebra-2--skein-flat. -/
theorem twistedLhs_eq_sumElim :
    twistedLhs F = Sum.elim (fun γ => FreeAlgebra.ι ℂ γ * FreeAlgebra.ι ℂ γ) fun c =>
      FreeAlgebra.ι ℂ (QuotientAddGroup.mk c.1 : ReducedH1 F) *
        FreeAlgebra.ι ℂ (QuotientAddGroup.mk c.2 : ReducedH1 F) := rfl

/-- [FKL unicity (3.6)] The first relation at `γ = 0` has left-hand side `[0]²`.
Catalogue: qt-def-twisted-group-algebra-2--skein-flat. -/
theorem twistedLhs_inl_zero :
    twistedLhs F (Sum.inl 0) = FreeAlgebra.ι ℂ (0 : ReducedH1 F) * FreeAlgebra.ι ℂ 0 := rfl

/-- [FKL unicity (3.6)] The relations' right-hand sides are `1` and `i^{ω(γ', γ)}[γ + γ']`, as a
`Sum.elim`. Catches the arguments of `ω` in the other order.
Catalogue: qt-def-twisted-group-algebra-2--skein-flat. -/
theorem twistedRhs_eq_sumElim :
    twistedRhs F h = Sum.elim (fun _ => 1) fun c =>
      Complex.I ^ intersectionForm F h c.2 c.1 •
        FreeAlgebra.ι ℂ (QuotientAddGroup.mk (c.1 + c.2) : ReducedH1 F) := rfl

/-- [FKL unicity (3.6)] On lifts `(c, c')` the right-hand side is `i^{ω(c', c)}[c + c']`.
Catches `ω(c, c')` in place of `ω(c', c)`.
Catalogue: qt-def-twisted-group-algebra-2--skein-flat. -/
theorem twistedRhs_inr (c c' : H1 F) :
    twistedRhs F h (Sum.inr (c, c')) = Complex.I ^ intersectionForm F h c' c •
      FreeAlgebra.ι ℂ (QuotientAddGroup.mk (c + c') : ReducedH1 F) := rfl

/-- [FKL unicity (3.6)] `[γ]² = 1`, the second factor written through Mathlib's
`RingQuot.mkAlgHom`. Catches the square dropped from the relation.
Catalogue: qt-def-twisted-group-algebra-2--skein-flat. -/
theorem twisted_gen_mul_self (γ : ReducedH1 F) :
    TwistedGroupAlgebra.gen F h γ *
      @id (TwistedGroupAlgebra F h) (RingQuot.mkAlgHom ℂ _ (FreeAlgebra.ι ℂ γ)) = 1 := by
  have := RingQuot.mkAlgHom_rel ℂ
    (s := fun a b => ∃ i, a = twistedLhs F i ∧ b = twistedRhs F h i)
    (x := FreeAlgebra.ι ℂ γ * FreeAlgebra.ι ℂ γ) (y := 1) ⟨Sum.inl γ, rfl, rfl⟩
  simp only [map_mul, map_one] at this
  exact this

/-- [FKL unicity (3.6)] `[c][c'] = i^{ω(c', c)}[c + c']` on lifts. Catches `ω(c, c')` in place
of `ω(c', c)`, which differs by the sign `i^{2ω} = -1` for odd `ω`.
Catalogue: qt-def-twisted-group-algebra-2--skein-flat. -/
theorem twisted_gen_mk_mul_gen_mk (c c' : H1 F) :
    TwistedGroupAlgebra.gen F h (QuotientAddGroup.mk c) *
        TwistedGroupAlgebra.gen F h (QuotientAddGroup.mk c') =
      Complex.I ^ intersectionForm F h c' c •
        TwistedGroupAlgebra.gen F h (QuotientAddGroup.mk (c + c')) := by
  have := RingQuot.mkAlgHom_rel ℂ
    (s := fun a b => ∃ i, a = twistedLhs F i ∧ b = twistedRhs F h i)
    (x := FreeAlgebra.ι ℂ (QuotientAddGroup.mk c : ReducedH1 F) *
      FreeAlgebra.ι ℂ (QuotientAddGroup.mk c' : ReducedH1 F))
    (y := Complex.I ^ intersectionForm F h c' c •
      FreeAlgebra.ι ℂ (QuotientAddGroup.mk (c + c') : ReducedH1 F)) ⟨Sum.inr (c, c'), rfl, rfl⟩
  simp only [map_mul, map_smul] at this
  exact this

/-- [FKL unicity (3.6)] `[0] = 1`: from `[0]² = 1` and `[0][0] = i^{ω(0,0)}[0] = [0]`. Catches
relations under which `[0]` is not the unit.
Catalogue: qt-def-twisted-group-algebra-2--skein-flat. -/
theorem twisted_gen_zero : TwistedGroupAlgebra.gen F h 0 = 1 := by
  have h2 := twisted_gen_mk_mul_gen_mk F h 0 0
  simp only [QuotientAddGroup.mk_zero, add_zero, map_zero, zpow_zero,
    one_smul] at h2
  exact h2.symm.trans (twisted_gen_mul_self F h 0)

end Twisted

end QuantumToriSanity
