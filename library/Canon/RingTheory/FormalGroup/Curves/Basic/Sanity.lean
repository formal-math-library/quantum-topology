import Canon.RingTheory.FormalGroup.Curves.Basic

noncomputable section

open MvPowerSeries TensorProduct InfiniteDimFormalGroup

namespace CurvesBasicSanity

variable {A : Type*} [CommRing A]

variable (A) in
/-- The functional `f ↦ coeff_X f` on `𝔪 ⊆ A⟦X⟧`, which vanishes on `𝔪²`. -/
def coeffXDual : DualTangent Unit A :=
  Ideal.Cotangent.lift
    ((coeff (Finsupp.single () 1)) ∘ₗ
      (RingHom.ker (constantCoeff : MvPowerSeries Unit A →+* A)).subtype.restrictScalars A)
    fun x y ↦ by
      have hx : 1 ≤ (x : MvPowerSeries Unit A).order :=
        one_le_order_iff_constCoeff_eq_zero.mpr (RingHom.mem_ker.mp x.2)
      have hy : 1 ≤ (y : MvPowerSeries Unit A).order :=
        one_le_order_iff_constCoeff_eq_zero.mpr (RingHom.mem_ker.mp y.2)
      refine coeff_of_lt_order (lt_of_lt_of_le ?_ ((add_le_add hx hy).trans le_order_mul))
      rw [Finsupp.degree_single, Nat.cast_one]
      exact (ENat.lt_add_one_iff ENat.one_ne_top).mpr le_rfl

/-- `L(F) ≠ 0` for a one-dimensional formal group law: `Hom(𝔪/𝔪², A)` contains the functional with
`g(X) = 1` (the basis vector `g₁` of (37.5.13)). -/
theorem coord_coeffXDual : DualTangent.coord (coeffXDual A) () = 1 := by
  change coeff (Finsupp.single () 1) (X () : MvPowerSeries Unit A) = 1
  rw [coeff_X, if_pos rfl]

/-- The embedding `L(F) ⊂ U(F)` sends `g` to the functional on `R(F)` whose value on `Xᵢ` is
`g(Xᵢ)`. -/
theorem pairing_dualTangentToCovariant {n : ℕ} (F : MvFormalGroup A n)
    (g : DualTangent (Fin n) A) (i : Fin n) :
    MvFormalGroup.CovariantBialgebra.pairing (F.dualTangentToCovariant g) (X i) =
      DualTangent.coord g i := by
  classical
  have hZ (d : Fin n →₀ ℕ) : MvFormalGroup.CovariantBialgebra.pairing
      (MvFormalGroup.CovariantBialgebra.dualMonomial (F := F) d) = coeff d :=
    (Finsupp.linearCombination_single A 1 d).trans (one_smul A _)
  rw [MvFormalGroup.dualTangentToCovariant, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  simp [hZ, coeff_X, Finsupp.single_left_inj]

/-- The bracket of `L(F)` is antisymmetric: `[g₂, g₁] = -[g₁, g₂]`. -/
theorem dualTangentBracket_swap {n : ℕ} (F : MvFormalGroup A n) (g₁ g₂ : DualTangent (Fin n) A) :
    F.dualTangentBracket g₂ g₁ = -F.dualTangentBracket g₁ g₂ := by
  simp only [MvFormalGroup.dualTangentBracket, neg_sub]

/-- For `X + Y` the swap `Xᵢ ↔ Yᵢ` fixes `∏ᵢ (Xᵢ + Yᵢ)^{kᵢ}`, so the structure constants
of `U(F)` satisfy `Z_d Z_e = Z_e Z_d`. -/
theorem coeffSubstDual_additive_swap {n : ℕ} (d e : Fin n →₀ ℕ) :
    MvFormalGroup.coeffSubstDual (MvFormalGroup.additive A n).toFun
        (by simp [MvFormalGroup.additive])
        (Finsupp.equivFunOnFinite.symm fun p ↦ ![d, e] p.1 p.2) =
      MvFormalGroup.coeffSubstDual (MvFormalGroup.additive A n).toFun
        (by simp [MvFormalGroup.additive])
        (Finsupp.equivFunOnFinite.symm fun p ↦ ![e, d] p.1 p.2) := by
  classical
  let σ : Fin 2 × Fin n ≃ Fin 2 × Fin n := Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl _)
  ext k
  let Q : MvPolynomial (Fin 2 × Fin n) A :=
    k.prod fun i j ↦ (MvPolynomial.X (0, i) + MvPolynomial.X (1, i)) ^ j
  have hQ : ((Q : MvPowerSeries (Fin 2 × Fin n) A)) =
      k.prod fun i j ↦ (MvFormalGroup.additive A n).toFun i ^ j := by
    simp only [Q, Finsupp.prod, MvFormalGroup.additive]
    change MvPolynomial.coeToMvPowerSeries.ringHom (∏ a ∈ k.support, _) = _
    simp only [map_prod, map_pow, map_add, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coe_X]
  have hσ : MvPolynomial.rename σ Q = Q := by
    simp only [Q, Finsupp.prod, map_prod, map_pow, map_add, MvPolynomial.rename_X]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [σ, add_comm]
  have hm : (Finsupp.equivFunOnFinite.symm fun p ↦ ![d, e] p.1 p.2).mapDomain σ =
      Finsupp.equivFunOnFinite.symm fun p ↦ ![e, d] p.1 p.2 := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain]
    ext ⟨a, i⟩
    fin_cases a <;> simp [σ, Finsupp.equivMapDomain_apply]
  simp only [MvFormalGroup.coeffSubstDual, Finsupp.ofSupportFinite_coe]
  rw [← hQ, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, ← hm,
    ← MvPolynomial.coeff_rename_mapDomain σ σ.injective, hσ]

/-- The product of `U(F)` is commutative for the additive law `X + Y`. -/
theorem mul_comm_additive {n : ℕ} (u v : (MvFormalGroup.additive A n).CovariantBialgebra) :
    u * v = v * u := by
  change (Finsupp.sum (u : (Fin n →₀ ℕ) →₀ A) fun d a ↦ Finsupp.sum (v : (Fin n →₀ ℕ) →₀ A)
    fun e b ↦ (a * b) • _) = Finsupp.sum (v : (Fin n →₀ ℕ) →₀ A) fun d a ↦
      Finsupp.sum (u : (Fin n →₀ ℕ) →₀ A) fun e b ↦ (a * b) • _
  simp only [Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  rw [mul_comm, coeffSubstDual_additive_swap]

/-- Instance of (37.5.13): for the additive law `F(X, Y) = X + Y` of any dimension `n`, `L(F)` is
abelian, `[g₁, g₂] = 0` (the product of `U(F)` is commutative). -/
theorem dualTangentBracket_additive {n : ℕ} (g₁ g₂ : DualTangent (Fin n) A) :
    (MvFormalGroup.additive A n).dualTangentBracket g₁ g₂ = 0 := by
  rw [MvFormalGroup.dualTangentBracket, mul_comm_additive, sub_self]

/-- `ℤ[X]` with the discrete topology. -/
local instance : TopologicalSpace (Polynomial ℤ) := ⊥

/-- The topology on `ℤ[X]` is discrete. -/
local instance : DiscreteTopology (Polynomial ℤ) := ⟨rfl⟩

/-- There is at most one curve of order `0`: `A[t]/(t) = A` and `ε₀ ∘ φ = ε` force `φ`. -/
theorem curveOfOrder_zero_subsingleton {R : Type*} [CommRing R] [Algebra A R]
    [TopologicalSpace R] (ε : R →ₐ[A] A) : Subsingleton (CurveOfOrder R ε 0) := by
  have hinj : Function.Injective (TruncatedPolynomial.counit A 0) := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    simp only [TruncatedPolynomial.counit, Ideal.Quotient.liftₐ_apply] at hq
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, zero_add, pow_one]
    exact Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hq)
  refine ⟨fun φ ψ ↦ CurveOfOrder.ext (AlgHom.ext fun r ↦ hinj ?_)⟩
  have h₁ := DFunLike.congr_fun φ.counit_comp r
  have h₂ := DFunLike.congr_fun ψ.counit_comp r
  simp only [AlgHom.comp_apply] at h₁ h₂
  rw [h₁, h₂]

/-- On `R = ℤ[X]` (discrete, `ε = ev₀`), `X ↦ t` is a curve of order `1` with `φ(X) ≠ 0` in
`ℤ[t]/(t²)`. -/
theorem exists_curveOfOrder_one_ne_zero :
    ∃ φ : CurveOfOrder (Polynomial ℤ) (Polynomial.aeval (0 : ℤ)) 1,
      φ.toAlgHom Polynomial.X ≠ 0 := by
  refine ⟨⟨Polynomial.aeval (Ideal.Quotient.mk _ Polynomial.X), continuous_of_discreteTopology,
    Polynomial.algHom_ext ?_⟩, ?_⟩
  · simp only [AlgHom.comp_apply, Polynomial.aeval_X]
    change Polynomial.aeval (0 : ℤ) Polynomial.X = 0
    rw [Polynomial.aeval_X]
  · simp only [Polynomial.aeval_X]
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
    intro h
    simpa using h 1 (by norm_num)

/-- The curve of order `n` with coordinates `c ∈ (t)` sends `Xᵢ` to `cᵢ`. -/
theorem toAlgHom_ofCoord_X {m n : ℕ} {F : MvFormalGroup A m} (c : Fin m → TruncatedPolynomial A n)
    (hc : ∀ i, TruncatedPolynomial.counit A n (c i) = 0) (i : Fin m) :
    (MvFormalGroup.CurveOfOrder.ofCoord (F := F) c).toAlgHom (X i) = c i := by
  let _ : UniformSpace A := ⊥
  let _ : UniformSpace (TruncatedPolynomial A n) := ⊥
  have : DiscreteTopology (TruncatedPolynomial A n) := ⟨rfl⟩
  have : ContinuousSMul A (TruncatedPolynomial A n) := ⟨continuous_of_discreteTopology⟩
  simp only [MvFormalGroup.CurveOfOrder.toAlgHom, MvFormalGroup.CurveOfOrder.ofCoord]
  rw [coe_aeval, eval₂_X, hc i, map_zero, sub_zero]

/-- `ε₀ ∘ φ = ε_F` for a curve of order `n` of `F`. -/
theorem counit_toAlgHom {m n : ℕ} {F : MvFormalGroup A m} (φ : F.CurveOfOrder n)
    (f : MvPowerSeries (Fin m) A) :
    TruncatedPolynomial.counit A n (φ.toAlgHom f) = constantCoeff f := by
  let _ : TopologicalSpace A := ⊥
  open MvPowerSeries.WithPiTopology in
  exact DFunLike.congr_fun (_root_.CurveOfOrder.counit_comp (R := MvPowerSeries (Fin m) A) φ) f

/-- `Xᵢ + Yᵢ = ↑(Xᵢ + Yᵢ)` is a polynomial of total degree `1`, so it is its own
truncation of total degree `≤ n + 1`. -/
theorem truncTotal_additive {m : ℕ} (n : ℕ) (i : Fin m) :
    truncTotal (n + 2) ((MvFormalGroup.additive A m).toFun i) =
      MvPolynomial.X (0, i) + MvPolynomial.X (1, i) := by
  classical
  have h : (MvFormalGroup.additive A m).toFun i =
      ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × Fin m) A) :
        MvPowerSeries (Fin 2 × Fin m) A) := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_X]
    rfl
  rw [h, truncTotal_coe_eq_self_iff _ (by omega)]
  refine (MvPolynomial.totalDegree_add _ _).trans_lt ?_
  by_cases hA : (1 : A) = 0
  · have : Subsingleton A := subsingleton_of_zero_eq_one hA.symm
    simp [Subsingleton.elim (MvPolynomial.X _ : MvPolynomial (Fin 2 × Fin m) A) 0]
  · have : Nontrivial A := ⟨⟨1, 0, hA⟩⟩
    simp [MvPolynomial.totalDegree_X]

/-- For the additive law `X + Y`, the product of `Lie^{n+1}(F; A)` adds coordinates:
`(φψ)(Xᵢ) = φ(Xᵢ) + ψ(Xᵢ)`. -/
theorem toAlgHom_mul_X_additive {m n : ℕ}
    (φ ψ : (MvFormalGroup.additive A m).CurveOfOrder (n + 1)) (i : Fin m) :
    (φ * ψ).toAlgHom (X i) = φ.toAlgHom (X i) + ψ.toAlgHom (X i) := by
  change (MvFormalGroup.CurveOfOrder.ofCoord _).toAlgHom (X i) = _
  rw [toAlgHom_ofCoord_X]
  · rw [truncTotal_additive]
    simp
  · intro j
    rw [truncTotal_additive, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp [counit_toAlgHom]

/-- The unit of `Lie^n(F; A)` is the trivial curve, `1(Xᵢ) = 0`. -/
theorem toAlgHom_one_X {m n : ℕ} (F : MvFormalGroup A m) (i : Fin m) :
    (1 : F.CurveOfOrder n).toAlgHom (X i) = 0 :=
  toAlgHom_ofCoord_X _ (fun _ ↦ map_zero _) i

/-- `F(a, b) = a + b` for the additive law. -/
theorem subst₂_additive {m : ℕ} (a b : Fin m → MvPowerSeries (Fin m) A) :
    MvFormalGroup.subst₂ (MvFormalGroup.additive A m).toFun a b = a + b := by
  funext i
  have e : (MvFormalGroup.additive A m).toFun i =
      ((MvPolynomial.X (0, i) + MvPolynomial.X (1, i) : MvPolynomial (Fin 2 × Fin m) A) :
        MvPowerSeries (Fin 2 × Fin m) A) := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_X, MvPolynomial.coe_X]
    rfl
  simp only [MvFormalGroup.subst₂]
  rw [e, subst_coe]
  simp only [Fin.isValue, map_add, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.add_apply]

/-- The formal inverse of `X + Y` is `ι(X) = -X`. -/
theorem inverse_additive {m : ℕ} : (MvFormalGroup.additive A m).inverse = -X := by
  have hinv : (MvFormalGroup.additive A m).IsInverse (-X) :=
    ⟨fun i ↦ by simp, by rw [subst₂_additive, add_neg_cancel]⟩
  have hspec := (Classical.epsilon_spec ⟨_, hinv⟩ :
    (MvFormalGroup.additive A m).IsInverse (MvFormalGroup.additive A m).inverse)
  have h := hspec.2
  rw [subst₂_additive] at h
  exact eq_neg_of_add_eq_zero_right h

/-- For the additive law `X + Y`, the inverse of `Lie^n(F; A)` negates coordinates:
`φ⁻¹(Xᵢ) = -φ(Xᵢ)`. -/
theorem toAlgHom_inv_X_additive {m n : ℕ} (φ : (MvFormalGroup.additive A m).CurveOfOrder n)
    (i : Fin m) : φ⁻¹.toAlgHom (X i) = -φ.toAlgHom (X i) := by
  refine (toAlgHom_ofCoord_X _ (fun j ↦ ?_) i).trans ?_
  · rw [counit_toAlgHom, inverse_additive]
    simp
  · rw [inverse_additive, Pi.neg_apply, map_neg]

/-- The curve `γ(t) = t` of a one-dimensional formal group law. -/
def curveT (F : MvFormalGroup A 1) : F.Curve :=
  ⟨fun _ ↦ PowerSeries.X, fun _ ↦ PowerSeries.constantCoeff_X⟩

/-- The truncation `C(F; ℤ) → Lie^{n+1}(F; ℤ)` keeps the linear term: `γ(t) = t` gives the curve
of order `n + 1` with `φ(X) = t ≠ 0` in `ℤ[t]/(t^{n+2})`. -/
theorem toCurveOfOrder_curveT_ne_zero (F : MvFormalGroup ℤ 1) (n : ℕ) :
    ((curveT F).toCurveOfOrder (n + 1)).toAlgHom (X 0) ≠ 0 := by
  rw [MvFormalGroup.Curve.toCurveOfOrder, toAlgHom_ofCoord_X]
  · simp only [curveT, PowerSeries.trunc_X]
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
    intro h
    simpa using h 1 (by omega)
  · intro j
    change Polynomial.aeval (0 : ℤ) (PowerSeries.trunc (n + 2) PowerSeries.X) = 0
    simp

/-- `V₂ δ(t) = t²` for the standard curve `δ(t) = t` of a one-dimensional formal group law. -/
theorem verschiebung_two_standard (F : InfiniteDimFormalGroup A Unit) :
    Mor.toFun ((Curve.standard F ()).verschiebung 2) () = X () ^ 2 := by
  have ha : HasSubst (fun _ : Unit ↦ (X () ^ 2 : MvPowerSeries Unit A)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ by simp
  simp [Curve.verschiebung, Curve.reparam, Mor.comp, Curve.standard, subst_X ha]

/-- `⟨a⟩ V_n = V_n ⟨aⁿ⟩` on the standard curve: both give `δ(aⁿtⁿ)`. -/
theorem homothety_verschiebung_standard (F : InfiniteDimFormalGroup A Unit) (a : A) (n : ℕ+) :
    Mor.toFun (((Curve.standard F ()).verschiebung n).homothety a) () =
      Mor.toFun (((Curve.standard F ()).homothety (a ^ (n : ℕ))).verschiebung n) () := by
  have h₁ : HasSubst (fun _ : Unit ↦ (X () ^ (n : ℕ) : MvPowerSeries Unit A)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ by simp [n.ne_zero]
  have h₂ (c : A) : HasSubst (fun _ : Unit ↦ (C c * X () : MvPowerSeries Unit A)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ by simp
  have h₃ : HasSubst (fun _ : Unit ↦ (C a ^ (n : ℕ) * X () : MvPowerSeries Unit A)) :=
    hasSubst_of_constantCoeff_zero fun _ ↦ by simp
  simp [Curve.verschiebung, Curve.homothety, Curve.reparam, Mor.comp, Curve.standard,
    subst_X h₁, subst_X (h₂ _), subst_X h₃, subst_pow (h₂ _), subst_pow h₁, subst_mul h₁, mul_pow]

/-- The universal sequence `Zₙ` of `⊕ A Zₙ` is a divided power sequence (over `Z₀`). -/
theorem exists_dividedPowerSequence_curveCoalgebra :
    ∃ D : Coalgebra.DividedPowerSequence A (CurveCoalgebra A),
      ∀ n, D.toFun n = Finsupp.single n 1 :=
  ⟨⟨fun n ↦ Finsupp.single n 1, fun n ↦ by
    show Finsupp.linearCombination A _ (Finsupp.single n 1) = _
    rw [Finsupp.linearCombination_single, one_smul]⟩, fun _ ↦ rfl⟩

/-- In the coalgebra `ℤ` (`Δ 1 = 1 ⊗ 1`), `1, 1, …` is not a divided power sequence:
`Δ φ₁ = φ₀ ⊗ φ₁ + φ₁ ⊗ φ₀` would give `1 = 2`. -/
theorem not_exists_dividedPowerSequence_one_one :
    ¬ ∃ D : Coalgebra.DividedPowerSequence ℤ ℤ, D.toFun 0 = 1 ∧ D.toFun 1 = 1 := by
  rintro ⟨D, h₀, h₁⟩
  have h := congrArg (TensorProduct.lid ℤ ℤ) (D.comul_eq 1)
  simp [Finset.Nat.sum_antidiagonal_succ, h₀, h₁] at h

/-- `Z₁` is primitive in `U(1)`: `Δ Z₁ = Z₁ ⊗ 1 + 1 ⊗ Z₁`. -/
theorem comul_Z_one :
    NSymmTrunc.comul (NSymmTrunc.Z 1 : NSymmTrunc A 1) =
      NSymmTrunc.Z 1 ⊗ₜ 1 + 1 ⊗ₜ NSymmTrunc.Z 1 := by
  have hZ : (NSymmTrunc.Z 1 : NSymmTrunc A 1) = FreeAlgebra.ι A 0 := by simp [NSymmTrunc.Z]
  rw [hZ, NSymmTrunc.comul, FreeAlgebra.lift_ι_apply]
  simp [Finset.Nat.sum_antidiagonal_succ, NSymmTrunc.Z]
  abel

/-- The inclusion `U(n) ⊂ U` sends `Zₖ` to `Zₖ` for `k ≤ n`. -/
theorem toNSymm_Z {n k : ℕ} (hk : k ≤ n) :
    NSymmTrunc.toNSymm (NSymmTrunc.Z k : NSymmTrunc A n) = NSymm.Z k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [NSymmTrunc.Z, NSymm.Z]
  · rw [NSymmTrunc.Z, dif_neg hk0.ne', dif_pos hk, NSymmTrunc.toNSymm, FreeAlgebra.lift_ι_apply]
    show NSymm.Z (k - 1 + 1) = NSymm.Z k
    rw [Nat.sub_add_cancel hk0]

/-- `Δ Zₖ = Σ_{i+j=k} Zᵢ ⊗ Zⱼ` in `U`, including `k = 0`. -/
theorem comul_nsymmZ (k : ℕ) :
    NSymm.comul (NSymm.Z k : NSymm A) =
      ∑ p ∈ Finset.antidiagonal k, NSymm.Z p.1 ⊗ₜ[A] NSymm.Z p.2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [NSymm.Z, Algebra.TensorProduct.one_def]
  · have hk' : (NSymm.Z k : NSymm A) = FreeAlgebra.ι (X := ℕ+) A ⟨k, hk⟩ := dif_pos hk
    rw [hk']
    exact FreeAlgebra.lift_ι_apply _ _

/-- `U(n)` is a sub-bialgebra of `U`: the inclusion commutes with `Δ` on the generators. -/
theorem map_comul_ι {n : ℕ} (k : Fin n) :
    Algebra.TensorProduct.map NSymmTrunc.toNSymm NSymmTrunc.toNSymm
        (NSymmTrunc.comul (FreeAlgebra.ι A k : NSymmTrunc A n)) =
      NSymm.comul (NSymmTrunc.toNSymm (FreeAlgebra.ι A k : NSymmTrunc A n)) := by
  have hk : NSymmTrunc.toNSymm (FreeAlgebra.ι A k : NSymmTrunc A n) = NSymm.Z ((k : ℕ) + 1) :=
    FreeAlgebra.lift_ι_apply _ _
  rw [hk, comul_nsymmZ, NSymmTrunc.comul, FreeAlgebra.lift_ι_apply, map_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_antidiagonal] at hp
  have := k.isLt
  rw [Algebra.TensorProduct.map_tmul, toNSymm_Z (by omega), toNSymm_Z (by omega)]

variable (A) in
/-- The basis vector `Zᵢ` of `⊕ A Zₙ`. -/
abbrev basisZ (i : ℕ) : CurveCoalgebra A := Finsupp.single i 1

/-- `Δ Zₖ = Σ_{i+j=k} Zᵢ ⊗ Zⱼ` in `⊕ A Zₙ`. -/
theorem comul_basisZ (k : ℕ) :
    CoalgebraStruct.comul (R := A) (basisZ A k) =
      ∑ p ∈ Finset.antidiagonal k, basisZ A p.1 ⊗ₜ[A] basisZ A p.2 := by
  show Finsupp.linearCombination A _ (Finsupp.single k 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- The universal divided power sequence `Z₀, Z₁, Z₂, …` (over the grouplike `Z₀`) of the
coalgebra `⊕ ℚ Zₙ`: a sequence `φ` in any coalgebra `C` is the image of it under `Zₙ ↦ φₙ`.
See more: Hazewinkel, Formal Groups and Applications, (38.2.1) and Note (E.6.3). -/
def universalDPS : Coalgebra.DividedPowerSequence ℚ (CurveCoalgebra ℚ) where
  toFun := basisZ ℚ
  comul_eq := comul_basisZ

/-- `Zₙ ↦ Zₙ` is comultiplicative from `⊕ A Zₙ` to `U`, on every basis vector. -/
theorem map_toNSymm_comul (k : ℕ) :
    TensorProduct.map CurveCoalgebra.toNSymm CurveCoalgebra.toNSymm
        (CoalgebraStruct.comul (R := A) (basisZ A k)) =
      NSymm.comul (CurveCoalgebra.toNSymm (basisZ A k)) := by
  have hZ (i : ℕ) : CurveCoalgebra.toNSymm (basisZ A i) = NSymm.Z i :=
    (Finsupp.linearCombination_single A 1 i).trans (one_smul A _)
  rw [comul_basisZ, map_sum, hZ, comul_nsymmZ]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [TensorProduct.map_tmul, hZ, hZ]

/-- The counit of `⊕ A Zₙ` is `ε Z₀ = 1`, `ε Z₁ = 0`. -/
theorem counit_single_zero_one :
    CoalgebraStruct.counit (R := A) (A := CurveCoalgebra A) (Finsupp.single 0 1) = 1 ∧
      CoalgebraStruct.counit (R := A) (A := CurveCoalgebra A) (Finsupp.single 1 1) = 0 := by
  refine ⟨?_, ?_⟩
  · show (Finsupp.lapply (R := A) 0) (Finsupp.single 0 (1 : A)) = 1
    simp
  · show (Finsupp.lapply (R := A) 0) (Finsupp.single 1 (1 : A)) = 0
    simp

/-- `Zₖ ↦ Zₖ` into `U^c`, with `Z₀ ↦ 1`. -/
theorem toSymm_basisZ (k : ℕ) :
    CurveCoalgebra.toSymm (basisZ A k) =
      if h : 0 < k then MvPolynomial.X (k.toPNat h) else 1 :=
  (Finsupp.linearCombination_single A 1 k).trans (one_smul A _)

/-- `Zₙ ↦ Zₙ` is comultiplicative from `⊕ A Zₙ` to `U^c = A[Z₁, Z₂, …]`, on every basis vector. -/
theorem map_toSymm_comul (k : ℕ) :
    TensorProduct.map CurveCoalgebra.toSymm CurveCoalgebra.toSymm
        (CoalgebraStruct.comul (R := A) (basisZ A k)) =
      CurveCoalgebra.symmComul A (CurveCoalgebra.toSymm (basisZ A k)) := by
  rw [comul_basisZ, map_sum, toSymm_basisZ]
  simp only [TensorProduct.map_tmul, toSymm_basisZ]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [dif_neg (lt_irrefl 0), map_one, Algebra.TensorProduct.one_def]
    simp
  · rw [dif_pos hk, CurveCoalgebra.symmComul]
    rw [MvPolynomial.aeval_X]
    rfl

/-- `Zₙ ↦ Zₙ` is counital from `⊕ A Zₙ` to `U^c`: `ε(Z₀) = 1`, `ε(Zₙ) = 0` for `n ≥ 1`. -/
theorem symmCounit_toSymm (k : ℕ) :
    CurveCoalgebra.symmCounit A (CurveCoalgebra.toSymm (basisZ A k)) =
      CoalgebraStruct.counit (R := A) (basisZ A k) := by
  rw [toSymm_basisZ]
  change _ = (Finsupp.lapply (R := A) 0) (Finsupp.single k (1 : A))
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [dif_neg (lt_irrefl 0), map_one]
    simp
  · rw [dif_pos hk, CurveCoalgebra.symmCounit, MvPolynomial.aeval_X, Finsupp.lapply_apply,
      Finsupp.single_apply, if_neg hk.ne']

end CurvesBasicSanity

namespace CurvesBasicSanity

open MvPowerSeries.WithPiTopology

section StandardCurveOfOrder

variable (n : ℕ)

/-- The discrete uniform structure on `ℤ[t]/(t^{n+1})`. -/
local instance : UniformSpace (TruncatedPolynomial ℤ n) := ⊥

/-- The topology on `ℤ[t]/(t^{n+1})` is discrete. -/
local instance : DiscreteTopology (TruncatedPolynomial ℤ n) := ⟨rfl⟩

/-- The class of `t` in `ℤ[t]/(t^{n+1})`. -/
abbrev truncTPrep : TruncatedPolynomial ℤ n := Ideal.Quotient.mk _ Polynomial.X

/-- `t` is nilpotent in `ℤ[t]/(t^{n+1})`, so `X ↦ t` can be evaluated on `ℤ⟦X⟧`. -/
theorem hasEval_truncTPrep : HasEval (fun _ : Fin 1 ↦ truncTPrep n) where
  hpow _ := IsNilpotent.isTopologicallyNilpotent
    ⟨n + 1, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl⟩
  tendsto_zero := by rw [Filter.cofinite_eq_bot]; exact Filter.tendsto_bot

/-- The standard curve of order `n` of a one-dimensional formal group law `F` over `ℤ`:
`φ : R(F) = ℤ⟦X⟧ → ℤ[t]/(t^{n+1})`, `X ↦ t`, i.e. `f(X) ↦ f(t) mod t^{n+1}`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.5).
Catalogue: ht-def-curve-of-order-n. -/
def standardCurveOfOrderPrep :
    CurveOfOrder (MvPowerSeries (Fin 1) ℤ) MvFormalGroup.contraCounit n where
  toAlgHom := aeval (hasEval_truncTPrep n)
  continuous_toAlgHom := continuous_aeval _
  counit_comp := by
    have h₁ : Continuous ((TruncatedPolynomial.counit ℤ n).comp
        (aeval (hasEval_truncTPrep n))) := by
      rw [AlgHom.coe_comp]
      exact continuous_of_discreteTopology.comp (continuous_aeval _)
    have h₂ : Continuous (MvFormalGroup.contraCounit : MvPowerSeries (Fin 1) ℤ →ₐ[ℤ] ℤ) :=
      continuous_constantCoeff ℤ
    rw [← aeval_unique h₁, ← aeval_unique h₂]
    congr 1
    funext s
    simp [coe_aeval, eval₂_X, TruncatedPolynomial.counit, MvFormalGroup.contraCounit]

/-- The standard curve of order `n` sends `X` to `t`. -/
theorem standardCurveOfOrderPrep_X :
    (standardCurveOfOrderPrep n).toAlgHom (X 0) = truncTPrep n := by
  simp [standardCurveOfOrderPrep, coe_aeval, eval₂_X]

/-- `t ≠ 0` in `ℤ[t]/(t^{n+1})` for `n ≥ 1`: the standard curve of order `n` is not the trivial
curve. -/
theorem truncTPrep_ne_zero (hn : 1 ≤ n) : truncTPrep n ≠ 0 := by
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff]
  intro h
  simpa using h 1 (by omega)

end StandardCurveOfOrder

/-- The standard curve of order `2` of a one-dimensional formal group law over `ℤ`,
`ℤ⟦X⟧ → ℤ[t]/(t³)`, `X ↦ t`.
See more: Hazewinkel, Formal Groups and Applications, (38.1.5).
Catalogue: ht-def-curve-of-order-n. -/
def curveOrd2_prepWitness :
    CurveOfOrder (MvPowerSeries (Fin 1) ℤ) MvFormalGroup.contraCounit 2 :=
  standardCurveOfOrderPrep 2

/-- The witness `curveOrd2_prepWitness` is not the trivial curve: `φ(X) = t ≠ 0` in `ℤ[t]/(t³)`.
Catalogue: ht-def-curve-of-order-n. -/
theorem curveOrd2_prepWitness_X_ne_zero : curveOrd2_prepWitness.toAlgHom (X 0) ≠ 0 := by
  rw [curveOrd2_prepWitness, standardCurveOfOrderPrep_X]
  exact truncTPrep_ne_zero 2 (by norm_num)

end CurvesBasicSanity
