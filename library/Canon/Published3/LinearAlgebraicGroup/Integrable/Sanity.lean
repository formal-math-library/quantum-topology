import Canon.Lemmas.AlgebraicSet.MatrixGroup
import Canon.LinearAlgebraicGroup.Representation.Sanity
import Canon.Published3.LinearAlgebraicGroup.Integrable

/-!
# Tests for integrable representations

The zero representation and the action of the matrices on column vectors are integrable, and every
rational representation of finite dimension of a closed group has an integrable differential.  On
the group `GL 1 ℂ` of nonzero complex numbers the representation `A ↦ c A` of dimension one is
integrable only for an integer `c`, when it is the differential of `z ↦ z ^ c`.  On the additive
group of the matrices `!![1, a; 0, 1]` the only integrable representation of dimension one is zero:
the others are differentials of the characters `a ↦ exp (c a)`, which are not rational.
-/

namespace Published3.LinearAlgebraicGroup.IntegrableSanity

open scoped Matrix.Norms.L2Operator Topology

attribute [local instance] LieRing.ofAssociativeRing

open _root_.LinearAlgebraicGroup _root_.LinearAlgebraicGroup.RepresentationSanity

variable {n : Type*} [Fintype n] [DecidableEq n] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The zero representation is integrable: it is the differential of the trivial one. -/
theorem isIntegrable_zero (G : Subgroup (GL n ℂ)) :
    IsIntegrable G (0 : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V) :=
  ⟨Representation.trivial ℂ G V, isRational_trivialRep G V, isDifferential_trivialRep G V⟩

/-- The action of the Lie algebra on column vectors is integrable. -/
theorem isIntegrable_of_forall_mulVec (G : Subgroup (GL n ℂ))
    (r : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ (n → ℂ))
    (hr : ∀ (A : lieAlgebra G) (v : n → ℂ), r A v = (A : Matrix n n ℂ).mulVec v) :
    IsIntegrable G r := by
  refine ⟨stdRep G, isRational_stdRep G, ?_⟩
  have e : (r : lieAlgebra G → Module.End ℂ (n → ℂ)) =
      fun A : lieAlgebra G => Matrix.toLin' (A : Matrix n n ℂ) :=
    funext fun A => LinearMap.ext fun v => by rw [hr, Matrix.toLin'_apply]
  rw [e]
  exact isDifferential_stdRep G

/-- Every rational representation of finite dimension of a closed group has a differential, and
that is an integrable representation of the Lie algebra. -/
theorem exists_isIntegrable_of_isRational [Module.Finite ℂ V] {G : Subgroup (GL n ℂ)}
    (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ))) {R : Representation ℂ G V}
    (hR : IsRational G R) :
    ∃ r : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V, IsDifferential G R r ∧ IsIntegrable G r := by
  obtain ⟨r, hr⟩ := hR.exists_lieHom_isDifferential hG
  exact ⟨r, hr, R, hR, hr⟩

/-! ### The multiplicative group -/

/-- The character `z ↦ z ^ k` of the group `GL 1 ℂ` of nonzero complex numbers. -/
noncomputable def powRep (k : ℤ) : Representation ℂ (⊤ : Subgroup (GL (Fin 1) ℂ)) ℂ where
  toFun g := ((g : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ).det ^ k • LinearMap.id
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g h := by
    refine LinearMap.ext fun z => ?_
    change ((g : GL (Fin 1) ℂ) * (h : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ).det ^ k * z =
      ((g : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ).det ^ k *
        (((h : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ).det ^ k * z)
    rw [Matrix.det_mul, mul_zpow, mul_assoc]

/-- The character `z ↦ z ^ k` is rational. -/
theorem isRational_powRep (k : ℤ) : IsRational ⊤ (powRep k) := by
  intro v φ
  have hφ : ∀ z : ℂ, φ (z * v) = φ v * z := fun z => by
    rw [← smul_eq_mul, map_smul, smul_eq_mul, mul_comm]
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · refine ⟨φ v • (fun g : GL (Fin 1) ℂ => (g : Matrix (Fin 1) (Fin 1) ℂ).det) ^ m,
      Subalgebra.smul_mem _ (pow_mem det_mem_regularFunctions m) _, fun g => ?_⟩
    simp [powRep, hφ]
  · refine ⟨φ v • (fun g : GL (Fin 1) ℂ => ((g : Matrix (Fin 1) (Fin 1) ℂ).det)⁻¹) ^ m,
      Subalgebra.smul_mem _ (pow_mem det_inv_mem_regularFunctions m) _, fun g => ?_⟩
    simp [powRep, hφ]

/-- If the one-parameter group of a matrix `A` of the Lie algebra returns to `1` at `1`, then in an
integrable representation the eigenvalues of `A` are integer multiples of `2πi`. -/
theorem exists_int_of_oneParameter_eq_one {G : Subgroup (GL n ℂ)}
    {r : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V} (hr : IsIntegrable G r) {A : lieAlgebra G} {γ : ℝ → G}
    (hγ : ∀ t : ℝ, ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • (A : Matrix n n ℂ)))
    (h1 : γ 1 = 1) {v : V} (hv : v ≠ 0) {c : ℂ} (h : r A v = c • v) :
    ∃ k : ℤ, c = k * (2 * Real.pi * Complex.I) := by
  obtain ⟨R, -, hR⟩ := hr
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ V, φ v ≠ 0 := by
    by_contra! h0
    exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 h0)
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => φ (R (γ t) v)) (c * φ (R (γ t) v)) t := by
    intro t
    have h2 := hR A γ hγ v (φ ∘ₗ R (γ t))
    rw [h, map_smul, smul_eq_mul, LinearMap.comp_apply, ← sub_self t] at h2
    refine (h2.comp_sub_const t t).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    change φ (R (γ s) v) = φ (R (γ t) (R (γ (s - t)) v))
    rw [← Module.End.mul_apply, ← map_mul, ← oneParameter_add (A : Matrix n n ℂ) γ hγ,
      add_sub_cancel]
  have he : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (-c * t) * φ (R (γ t) v)) 0 t := by
    intro t
    have h2 : HasDerivAt (fun t : ℝ => -c * (t : ℂ)) (-c * 1) t :=
      (HasDerivAt.ofReal_comp (hasDerivAt_id t)).const_mul _
    exact (h2.cexp.mul (hd t)).congr_deriv (by ring)
  have h2 := is_const_of_deriv_eq_zero (fun t => (he t).differentiableAt)
    (fun t => (he t).deriv) 1 0
  rw [h1, oneParameter_zero (A : Matrix n n ℂ) γ hγ, map_one R, Module.End.one_apply] at h2
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1
    (mul_right_cancel₀ hφ (by simpa using h2) : Complex.exp (-c) = 1)
  exact ⟨-k, by rw [← neg_neg c, hk, Int.cast_neg, neg_mul]⟩

/-- The representation `A ↦ c A` of dimension one of the Lie algebra of `GL 1 ℂ` is integrable
exactly when `c` is an integer. -/
theorem isIntegrable_glOne_iff (c : ℂ)
    (r : lieAlgebra (⊤ : Subgroup (GL (Fin 1) ℂ)) →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
    (hr : ∀ (A : lieAlgebra (⊤ : Subgroup (GL (Fin 1) ℂ))) (z : ℂ),
      r A z = c * (A : Matrix (Fin 1) (Fin 1) ℂ) 0 0 * z) :
    IsIntegrable ⊤ r ↔ ∃ k : ℤ, c = k := by
  constructor
  · intro h
    let A : Matrix (Fin 1) (Fin 1) ℂ := (2 * Real.pi * Complex.I : ℂ) • 1
    obtain ⟨γ, hγ⟩ := exists_oneParameter_top A
    have hγ1 : γ 1 = 1 := Subtype.ext <| Units.ext <| by
      rw [hγ, one_smul]
      exact exp_two_pi_I_smul_one
    obtain ⟨k, hk⟩ := exists_int_of_oneParameter_eq_one h (A := ⟨A, mem_lieAlgebra_top A⟩) hγ hγ1
      one_ne_zero (hr _ 1)
    exact ⟨k, mul_right_cancel₀ Complex.two_pi_I_ne_zero (by simpa [A] using hk)⟩
  · rintro ⟨k, rfl⟩
    refine ⟨powRep k, isRational_powRep k, fun A γ hγ v φ => ?_⟩
    have hv : ∀ z : ℂ, φ (z * v) = z * φ v := fun z => by rw [← smul_eq_mul, map_smul, smul_eq_mul]
    have e : (fun t : ℝ => φ (powRep k (γ t) v)) = fun t : ℝ =>
        Complex.exp (k * (A : Matrix (Fin 1) (Fin 1) ℂ) 0 0 * t) * φ v := funext fun t => by
      change φ (((γ t : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ).det ^ k * v) = _
      rw [hv, hγ, Matrix.det_fin_one, exp_apply_fin_one, ← Complex.exp_int_mul]
      congr 2
      simp
      ring
    rw [e, hr, hv]
    have h1 : HasDerivAt (fun t : ℝ => (k : ℂ) * (A : Matrix (Fin 1) (Fin 1) ℂ) 0 0 * (t : ℂ))
        (k * (A : Matrix (Fin 1) (Fin 1) ℂ) 0 0 * 1) 0 :=
      (HasDerivAt.ofReal_comp (hasDerivAt_id (0 : ℝ))).const_mul _
    simpa using h1.cexp.mul_const (φ v)

/-! ### The additive group -/

/-- The only integrable representation of dimension one of the Lie algebra of the additive group,
the group of the matrices `!![1, a; 0, 1]`, is zero. -/
theorem eq_zero_of_isIntegrable_upperUnipotentSubgroup
    (r : lieAlgebra AlgebraicSet.upperUnipotentSubgroup →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
    (hr : IsIntegrable AlgebraicSet.upperUnipotentSubgroup r) : r = 0 := by
  obtain ⟨R, hR, hd⟩ := hr
  obtain ⟨f, hf, hfR⟩ := hR 1 LinearMap.id
  obtain ⟨p, hp⟩ := RepresentationSanity.exists_polynomial_of_mem_regularFunctions hf
  have hfp : ∀ a : ℂ, f (AlgebraicSet.upperUnipotent a) = p.eval a := fun a => by
    rw [← hp]
    exact congrArg f (Units.ext rfl)
  have hlin : ∀ (g : AlgebraicSet.upperUnipotentSubgroup) (z : ℂ), R g z = z * f g := fun g z => by
    rw [← hfR, LinearMap.id_apply, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hmem : ∀ a : ℂ, AlgebraicSet.upperUnipotent a ∈ AlgebraicSet.upperUnipotentSubgroup :=
    fun a => (AlgebraicSet.mem_setOf_upperUnipotent_iff _).2 ⟨a, rfl⟩
  have hpR : ∀ (a z : ℂ), R ⟨AlgebraicSet.upperUnipotent a, hmem a⟩ z = z * p.eval a :=
    fun a z => by rw [hlin, ← hfp]
  have hunit : p * p.comp (-Polynomial.X) = 1 := Polynomial.funext fun a => by
    have h1 : (⟨AlgebraicSet.upperUnipotent (-a), hmem _⟩ : AlgebraicSet.upperUnipotentSubgroup) *
        ⟨AlgebraicSet.upperUnipotent a, hmem a⟩ = 1 := Subtype.ext <| by
      change AlgebraicSet.upperUnipotent (-a) * AlgebraicSet.upperUnipotent a = 1
      rw [AlgebraicSet.upperUnipotent_mul, neg_add_cancel, AlgebraicSet.upperUnipotent_zero]
    have h2 : R ⟨AlgebraicSet.upperUnipotent (-a), hmem _⟩
        (R ⟨AlgebraicSet.upperUnipotent a, hmem a⟩ 1) = 1 := by
      rw [← Module.End.mul_apply, ← map_mul, h1, map_one R, Module.End.one_apply]
    rw [hpR, hpR] at h2
    simpa using h2
  obtain ⟨c, hc⟩ : ∃ c : ℂ, p = Polynomial.C c := ⟨_, Polynomial.eq_C_of_degree_eq_zero
    (Polynomial.degree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one _ hunit))⟩
  have hR1 : R = Representation.trivial ℂ AlgebraicSet.upperUnipotentSubgroup ℂ := by
    refine MonoidHom.ext fun g => LinearMap.ext fun z => ?_
    obtain ⟨a, ha⟩ := (AlgebraicSet.mem_setOf_upperUnipotent_iff _).1 g.2
    have h0 : R 1 1 = 1 * c := by
      have h1 := hpR 0 1
      rw [hc, Polynomial.eval_C] at h1
      rw [← h1]
      exact congrArg (fun g => R g 1) (Subtype.ext AlgebraicSet.upperUnipotent_zero.symm)
    rw [map_one R, Module.End.one_apply, one_mul] at h0
    rw [hlin, ha, hfp, hc, Polynomial.eval_C, ← h0, mul_one, Representation.trivial_apply]
  rw [hR1] at hd
  have hcl : IsClosed[zariskiTopology (Fin 2) ℂ]
      (AlgebraicSet.upperUnipotentSubgroup : Set (GL (Fin 2) ℂ)) :=
    AlgebraicSet.isClosed_zariskiTopology_setOf_upperUnipotent _ fun i j =>
      entry_mem_regularFunctions i j
  exact LieHom.ext fun A => congrFun
    (hd.eq_of_isClosed_zariski hcl (isDifferential_trivialRep _ _)) A

end Published3.LinearAlgebraicGroup.IntegrableSanity
