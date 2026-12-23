import Canon.RingTheory.FormalGroup.FormalLieTheory

noncomputable section

open MvPowerSeries Matrix

namespace FormalLieTheory.Sanity

/-- `X_i(a) = a_i`. -/
theorem subst_X' {R τ σ : Type*} [CommRing R] (i : σ) (a : σ → MvPowerSeries τ R) :
    (X i : MvPowerSeries σ R).subst a = a i := by
  rw [← MvPolynomial.coe_X, subst_coe, MvPolynomial.aeval_X]

/-- `0(a) = 0`. -/
theorem subst_zero' {R τ σ : Type*} [CommRing R] (a : σ → MvPowerSeries τ R) :
    (0 : MvPowerSeries σ R).subst a = 0 := by
  rw [← MvPolynomial.coe_zero, subst_coe, map_zero]

/-- `G_a^m(a, b) = a + b`. -/
theorem subst₂_additive {B τ : Type*} [CommRing B] {m : ℕ} (a b : Fin m → MvPowerSeries τ B) :
    MvFormalGroup.subst₂ (MvFormalGroup.additive B m).toFun a b = a + b := by
  funext i
  have e : (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × Fin m) B) =
      ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × Fin m) B) :
        MvPowerSeries (Fin 2 × Fin m) B) := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_X]
  change (X (0, i) + X (1, i) : MvPowerSeries (Fin 2 × Fin m) B).subst _ = _
  rw [e, subst_coe]
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, map_add, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply]

/-- A single variable has no `X_j Y_k`-coefficient (degrees `1 ≠ 2`). -/
theorem coeff_quad_X {A : Type*} [CommRing A] {n : ℕ} (j k : Fin n) (c : Fin 2 × Fin n) :
    coeff (Finsupp.single (0, j) 1 + Finsupp.single (1, k) 1) (X c : MvPowerSeries _ A) = 0 := by
  classical
  rw [coeff_X, if_neg]
  intro h
  have := congrArg Finsupp.degree h
  simp only [map_add, Finsupp.degree_single] at this
  omega

/-- The `X_j Y_k`-coefficient of `X_c X_d`. -/
theorem coeff_quad_X_mul_X {A : Type*} [CommRing A] {n : ℕ} (j k : Fin n) (c d : Fin 2 × Fin n) :
    coeff (Finsupp.single (0, j) 1 + Finsupp.single (1, k) 1) (X c * X d : MvPowerSeries _ A) =
      if (Finsupp.single (0, j) 1 + Finsupp.single (1, k) 1 : Fin 2 × Fin n →₀ ℕ) =
        Finsupp.single c 1 + Finsupp.single d 1 then 1 else 0 := by
  rw [X_def, X_def, monomial_mul_monomial, coeff_monomial, one_mul]

/-- The polynomials `(X₀ + Y₀ + X₀Y₀, X₁ + Y₁ + X₀Y₁)` (`X_j = X (0, j)`,
`Y_j = X (1, j)`): the group law `(a, b)(a', b') = (aa', b + ab')` of the affine group at
`a = 1 + x₀`, `b = x₁`. -/
def affinePoly (A : Type*) [CommRing A] : Fin 2 → MvPolynomial (Fin 2 × Fin 2) A :=
  ![.X (0, 0) + .X (1, 0) + .X (0, 0) * .X (1, 0), .X (0, 1) + .X (1, 1) + .X (0, 0) * .X (1, 1)]

/-- The affine law as power series. -/
def affineFun (A : Type*) [CommRing A] : Fin 2 → MvPowerSeries (Fin 2 × Fin 2) A :=
  fun i ↦ (affinePoly A i : MvPowerSeries (Fin 2 × Fin 2) A)

/-- `F(a, b) = (a₀ + b₀ + a₀b₀, a₁ + b₁ + a₀b₁)`. -/
theorem subst₂_affineFun {A τ : Type*} [CommRing A] (a b : Fin 2 → MvPowerSeries τ A) :
    MvFormalGroup.subst₂ (affineFun A) a b = ![a 0 + b 0 + a 0 * b 0, a 1 + b 1 + a 0 * b 1] := by
  funext i
  simp only [MvFormalGroup.subst₂, affineFun, subst_coe]
  fin_cases i <;> simp [affinePoly]

/-- The components of the affine law. -/
theorem affineFun_eq (A : Type*) [CommRing A] : affineFun A =
    ![X (0, 0) + X (1, 0) + X (0, 0) * X (1, 0), X (0, 1) + X (1, 1) + X (0, 0) * X (1, 1)] := by
  funext i
  fin_cases i <;> simp [affineFun, affinePoly]

/-- `X_s X_t` has no part of total degree `< 2`. -/
theorem truncTotal_two_X_mul_X {A : Type*} [CommRing A] (s t : Fin 2 × Fin 2) :
    truncTotal 2 (X s * X t : MvPowerSeries (Fin 2 × Fin 2) A) = 0 := by
  classical
  refine MvPolynomial.ext _ _ fun x ↦ ?_
  rw [coeff_truncTotal_eq_ite, MvPolynomial.coeff_zero, X_def, X_def, monomial_mul_monomial,
    coeff_monomial]
  split_ifs with h1 h2
  · subst h2
    simp [map_add, Finsupp.degree_single] at h1
  · rfl
  · rfl

/-- The two-dimensional formal group law of the affine group `ax + b`,
`F(X, Y) = (X₀ + Y₀ + X₀Y₀, X₁ + Y₁ + X₀Y₁)`; it is not commutative. -/
def affineLaw (A : Type*) [CommRing A] : MvFormalGroup A 2 where
  toFun := affineFun A
  truncTotal_two i := by
    rw [affineFun_eq]
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_add, truncTotal_two_X_mul_X, add_zero]
  assoc := by
    simp only [subst₂_affineFun]
    funext i
    fin_cases i <;> simp <;> ring

/-- For the `n`-dimensional additive law `X + Y`, `L(F)` is abelian: `[v, w] = 0`. -/
theorem lieBracket_additive {A : Type*} [CommRing A] {n : ℕ} (v w : Fin n → A) :
    (MvFormalGroup.additive A n).lieBracket v w = 0 := by
  have h : ∀ i j k, (MvFormalGroup.additive A n).structureConstant i j k = 0 := fun i j k ↦ by
    simp only [MvFormalGroup.structureConstant, MvFormalGroup.additive, map_add, coeff_quad_X,
      add_zero]
  funext i
  simp [MvFormalGroup.lieBracket, dotProduct, Matrix.mulVec, h]

/-- Characterisation: the bracket of `L(F)` is alternating, `[v, v] = 0`, for every law `F`. -/
theorem lieBracket_self {A : Type*} [CommRing A] {n : ℕ} (F : MvFormalGroup A n) (v : Fin n → A) :
    F.lieBracket v v = 0 := by
  funext i
  let M : Matrix (Fin n) (Fin n) A := Matrix.of fun j k ↦ F.structureConstant i j k
  have hM : Matrix.of (fun j k ↦ F.structureConstant i j k - F.structureConstant i k j) =
      M - M.transpose := by
    ext j k
    simp [M]
  change v ⬝ᵥ (Matrix.of (fun j k ↦ F.structureConstant i j k - F.structureConstant i k j)
    *ᵥ v) = 0
  rw [hM, Matrix.sub_mulVec, dotProduct_sub, sub_eq_zero, Matrix.dotProduct_mulVec v M.transpose v,
    Matrix.vecMul_transpose, dotProduct_comm]

/-- In `L(F)` of the affine law, `[e₀, e₁] = e₁` (so `L(F)` is not abelian, and the sign
is `γ_{jk} - γ_{kj}` with `γ_{jk}` the coefficient of `X_j Y_k`). -/
theorem lieBracket_affineLaw (A : Type*) [CommRing A] :
    (affineLaw A).lieBracket (Pi.single 0 1) (Pi.single 1 1) = (Pi.single 1 1 : Fin 2 → A) := by
  have n1 : (Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1 : Fin 2 × Fin 2 →₀ ℕ) ≠
      Finsupp.single (0, 0) 1 + Finsupp.single (1, 0) 1 := by
    intro h
    simpa [Finsupp.single_apply] using DFunLike.congr_fun h (1, 1)
  have n2 : (Finsupp.single (0, 1) 1 + Finsupp.single (1, 0) 1 : Fin 2 × Fin 2 →₀ ℕ) ≠
      Finsupp.single (0, 0) 1 + Finsupp.single (1, 0) 1 := by
    intro h
    simpa [Finsupp.single_apply] using DFunLike.congr_fun h (0, 0)
  have n3 : (Finsupp.single (0, 1) 1 + Finsupp.single (1, 0) 1 : Fin 2 × Fin 2 →₀ ℕ) ≠
      Finsupp.single (0, 0) 1 + Finsupp.single (1, 1) 1 := by
    intro h
    simpa [Finsupp.single_apply] using DFunLike.congr_fun h (0, 0)
  funext i
  change (Pi.single 0 1 : Fin 2 → A) ⬝ᵥ (Matrix.of (fun j k ↦ (affineLaw A).structureConstant i j k
    - (affineLaw A).structureConstant i k j) *ᵥ (Pi.single 1 1 : Fin 2 → A)) =
      (Pi.single (1 : Fin 2) (1 : A) : Fin 2 → A) i
  fin_cases i <;>
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, MvFormalGroup.structureConstant, affineLaw,
      affineFun_eq, coeff_quad_X, coeff_quad_X_mul_X, n1, n2, n3]

open PowerSeries.WithPiTopology

variable {R : Type*} [CommRing R] [UniformSpace R] [IsLocalRing R]

/-- For the additive law, `φ_y(X) = X + y`. -/
theorem translate_additive_X (y : (FormalGroup.𝔾ₐ : FormalGroup R).IdealPoint
    (IsLocalRing.maximalIdeal R)) :
    FormalGroup.𝔾ₐ.translate y PowerSeries.X = PowerSeries.X + PowerSeries.C y.val := by
  have e : (FormalGroup.𝔾ₐ : FormalGroup R).toPowerSeries =
      ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) R) :
        MvPowerSeries (Fin 2) R) := by
    simp only [FormalGroup.𝔾ₐ_toPowerSeries, MvPolynomial.coe_add, MvPolynomial.coe_X]
  rw [FormalGroup.translate, PowerSeries.eval₂_X, e, MvPowerSeries.eval₂_coe]
  simp

/-- For the multiplicative law, `φ_y(X) = X + y + Xy`. -/
theorem translate_multiplicative_X (y : (FormalGroup.𝔾ₘ : FormalGroup R).IdealPoint
    (IsLocalRing.maximalIdeal R)) :
    FormalGroup.𝔾ₘ.translate y PowerSeries.X =
      PowerSeries.X + PowerSeries.C y.val + PowerSeries.X * PowerSeries.C y.val := by
  have e : (FormalGroup.𝔾ₘ : FormalGroup R).toPowerSeries =
      ((MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 1 :
        MvPolynomial (Fin 2) R) : MvPowerSeries (Fin 2) R) := by
    simp only [FormalGroup.𝔾ₘ_toPowerSeries, MvPolynomial.coe_add, MvPolynomial.coe_mul,
      MvPolynomial.coe_X]
  rw [FormalGroup.translate, PowerSeries.eval₂_X, e, MvPowerSeries.eval₂_coe]
  simp

/-- Characterisation: constants `r ∈ R ⊆ R⟦X⟧` are invariant under every set of translations. -/
theorem C_mem_translationInvariants (F : FormalGroup R)
    (N : Set (F.IdealPoint (IsLocalRing.maximalIdeal R))) (r : R) :
    PowerSeries.C r ∈ F.translationInvariants N := fun y _ ↦ by
  rw [FormalGroup.translate, PowerSeries.eval₂_C]

/-- Non-instance: for the additive law, `X` is not invariant under `N` when `N` contains a point
`y ≠ 0`. -/
theorem X_not_mem_translationInvariants_additive
    (N : Set ((FormalGroup.𝔾ₐ : FormalGroup R).IdealPoint (IsLocalRing.maximalIdeal R)))
    (y : (FormalGroup.𝔾ₐ : FormalGroup R).IdealPoint (IsLocalRing.maximalIdeal R)) (hy : y ∈ N)
    (hy0 : y.val ≠ 0) : PowerSeries.X ∉ FormalGroup.𝔾ₐ.translationInvariants N := fun h ↦ by
  have h1 := h y hy
  rw [translate_additive_X] at h1
  apply hy0
  simpa using congrArg PowerSeries.constantCoeff h1

variable {A : Type*} (K : Type*) [CommRing A] [Field K] [Algebra A K] (π : A) {q : ℕ}
  (hq : 2 ≤ q) {B : Type*} [CommRing B] [Algebra A B]

/-- Degenerate: for `α = 0 : F₀ → F₁` with `F₁` additive, `𝒟_Γ = 𝒞_q(F₁)`: the quotient map from
the typical curves of `F₁` is injective. -/
theorem covariantDieudonne_mk_injective_of_zero {m₀ m₁ : ℕ} (M₀ : MvFormalAModule A B m₀)
    (M₁ : MvFormalAModule A B m₁) (h₁ : M₁.law = MvFormalGroup.additive B m₁)
    (α : MvFormalGroup.Hom M₀.law M₁.law) (hα : α.toFun = 0) (γ γ' : M₁.qTypicalCurves K π hq)
    (h : (Quot.mk (MvFormalAModule.covariantDieudonneRel K π hq M₀ M₁ α) γ :
      MvFormalAModule.CovariantDieudonne K π hq M₀ M₁ α) = Quot.mk _ γ') : γ = γ' := by
  have hF : M₁.law.toFun = (MvFormalGroup.additive B m₁).toFun := by rw [h₁]
  have key : ∀ a b, MvFormalAModule.covariantDieudonneRel K π hq M₀ M₁ α a b → a = b := by
    rintro a b ⟨δ, -, hab⟩
    simp only [hα, Pi.zero_apply, subst_zero', hF, subst₂_additive] at hab
    refine Subtype.ext (MvFormalGroup.Curve.ext ?_)
    rw [hab]
    funext i
    simp
  have hE := Quot.eqvGen_exact h
  clear h
  induction hE with
  | rel a b hab => exact key a b hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Degenerate: for `α = id` of an additive law (`N = 0`), two typical curves whose difference is
a typical curve are identified in `𝒟_Γ`. -/
theorem covariantDieudonne_mk_eq_of_id {m : ℕ} (M₀ M₁ : MvFormalAModule A B m)
    (h₁ : M₁.law = MvFormalGroup.additive B m) (α : MvFormalGroup.Hom M₀.law M₁.law)
    (hα : α.toFun = fun i ↦ X i) (γ γ' : M₁.qTypicalCurves K π hq) (δ : M₀.law.Curve)
    (hδ : δ ∈ M₀.qTypicalCurves K π hq)
    (hd : δ.toFun = (γ' : M₁.law.Curve).toFun - (γ : M₁.law.Curve).toFun) :
    (Quot.mk (MvFormalAModule.covariantDieudonneRel K π hq M₀ M₁ α) γ :
      MvFormalAModule.CovariantDieudonne K π hq M₀ M₁ α) = Quot.mk _ γ' := by
  have hF : M₁.law.toFun = (MvFormalGroup.additive B m).toFun := by rw [h₁]
  refine Quot.sound ⟨δ, hδ, ?_⟩
  simp only [hα, subst_X', hF, subst₂_additive]
  funext i
  simp [hd]

end FormalLieTheory.Sanity
