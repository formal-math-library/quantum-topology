import Canon.Skein.Cluster.FockGoncharov.QuantumTorus

noncomputable section

open LaurentPolynomial LinearMap.BilinForm LinearMap.BilinForm.QuantumTorus

namespace FockGoncharovQuantumTorusSanity

variable {R : Type*} [CommRing R] {Λ : Type*} [AddCommGroup Λ]

/-- The defining relation `Z_a Z_b = ω^{B(a,b)} Z_{a+b}`. -/
theorem monomial_mul' (ω : Rˣ) (B : LinearMap.BilinForm ℤ Λ) (a b : Λ) :
    monomial R ω B a * monomial R ω B b =
      algebraMap R _ ↑(ω ^ B a b) * monomial R ω B (a + b) := by
  simp only [monomial]
  rw [← map_mul, ← AlgHom.commutes (RingQuot.mkAlgHom R _), ← map_mul]
  exact RingQuot.mkAlgHom_rel R (Or.inl ⟨a, b, rfl, rfl⟩)

/-- The preferred base is `{Z_a}`. -/
theorem basis_apply' (ω : Rˣ) (B : LinearMap.BilinForm ℤ Λ) (a : Λ) :
    QuantumTorus.basis ω B a = monomial R ω B a := by
  unfold QuantumTorus.basis; simp only [Module.Basis.mk_apply]

/-- The reflection fixes every `Z_a`. -/
theorem bar_monomial (ω : Rˣ) (B : LinearMap.BilinForm ℤ Λ) (σ : R →+* R) (hσ : σ ω = ↑ω⁻¹)
    (hB : ∀ a b, B b a = -B a b) (a : Λ) :
    (bar σ hσ hB (monomial R ω B a)).unop = monomial R ω B a := by
  let _ : Algebra R (B.QuantumTorus R ω)ᵐᵒᵖ := Algebra.compHom _ σ
  have h : monomial R ω B a = RingQuot.mkRingHom _ (FreeAlgebra.ι R a) := by
    rw [monomial, ← RingQuot.mkAlgHom_coe R]; rfl
  conv_lhs => rw [h, bar, RingQuot.lift_mkRingHom_apply]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, FreeAlgebra.lift_ι_apply,
    MulOpposite.unop_op]

/-- The reflection acts on scalars by `σ`. -/
theorem bar_algebraMap (ω : Rˣ) (B : LinearMap.BilinForm ℤ Λ) (σ : R →+* R) (hσ : σ ω = ↑ω⁻¹)
    (hB : ∀ a b, B b a = -B a b) (r : R) :
    (bar σ hσ hB (algebraMap R _ r)).unop = algebraMap R (QuantumTorus R ω B) (σ r) := by
  let _ : Algebra R (B.QuantumTorus R ω)ᵐᵒᵖ := Algebra.compHom _ σ
  have h : algebraMap R (B.QuantumTorus R ω) r =
      RingQuot.mkRingHom _ (algebraMap R (FreeAlgebra R Λ) r) := by
    rw [← RingQuot.mkAlgHom_coe R]; exact (AlgHom.commutes _ r).symm
  conv_lhs => rw [h, bar, RingQuot.lift_mkRingHom_apply]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
  rfl

/-- The triangle form in coordinates: `⟨k, n⟩ = −(k_α n_β + k_β n_γ + k_γ n_α)`.
Catalogue: qt-def-quantum-torus. -/
theorem triangleForm_apply (k n : Fin 3 → ℤ) :
    triangleForm k n = -(k 0 * n 1 + k 1 * n 2 + k 2 * n 0) := by
  simp [triangleForm, Fin.sum_univ_three]

/-- The standard symplectic form `ω(k, n) = k₀ n₁ − k₁ n₀` on `ℤ²`. -/
def symp : LinearMap.BilinForm ℤ (Fin 2 → ℤ) :=
  (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 1) -
    (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 0)

theorem symp_apply (k n : Fin 2 → ℤ) : symp k n = k 0 * n 1 - k 1 * n 0 := rfl

/-- A quantum torus with `ω = 1` is commutative. -/
theorem comm_of_one (B : LinearMap.BilinForm ℤ Λ) (x y : QuantumTorus R 1 B) : x * y = y * x := by
  have key : LinearMap.mul R (QuantumTorus R 1 B) = (LinearMap.mul R _).flip :=
    (QuantumTorus.basis 1 B).ext fun a => (QuantumTorus.basis 1 B).ext fun b => by
      simp only [LinearMap.mul_apply', LinearMap.flip_apply, basis_apply']
      rw [monomial_mul', monomial_mul', add_comm]; simp
  exact DFunLike.congr_fun (DFunLike.congr_fun key x) y

/-- A quantum torus with `ω` equal to `1` is commutative. -/
theorem comm_of_eq_one (ω : Rˣ) (hω : ω = 1) (B : LinearMap.BilinForm ℤ Λ)
    (x y : QuantumTorus R ω B) : x * y = y * x := by
  subst hω; exact comm_of_one B x y

/-- `q^n = T n` in `ℤ[q^{±1}] = ℤ[T;T⁻¹]`. -/
theorem formalQ_zpow (n : ℤ) : (↑(formalQ ^ n) : ℤ[T;T⁻¹]) = T n := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero, Units.val_one, T_zero]
  | succ k ih => rw [zpow_add_one, Units.val_mul, ih, T_add]; rfl
  | pred k ih => rw [zpow_sub_one, Units.val_mul, ih, T_sub]; rfl

/-- `T` is injective (evaluate at `T = 2` in `ℚ`). -/
theorem T_injective' {a b : ℤ} (h : (T a : ℤ[T;T⁻¹]) = T b) : a = b := by
  have h3 := congrArg (eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)) h
  rw [eval₂_T, eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
    Units.val_mk0] at h3
  exact zpow_right_injective₀ (by norm_num) (by norm_num) h3

/-- In the triangle torus, `q αβ = βα`, `q βγ = γβ`, `q γα = αγ`.
Catalogue: qt-def-quantum-torus. -/
theorem triangle_relations (q : Rˣ) :
    let Z : Fin 3 → Triangle R q := fun i => monomial R q triangleForm (Pi.single i 1)
    algebraMap R _ ↑q * (Z 0 * Z 1) = Z 1 * Z 0 ∧ algebraMap R _ ↑q * (Z 1 * Z 2) = Z 2 * Z 1 ∧
      algebraMap R _ ↑q * (Z 2 * Z 0) = Z 0 * Z 2 := by
  intro Z
  simp only [Z, monomial_mul', ← mul_assoc, ← map_mul, triangleForm_apply]
  refine ⟨?_, ?_, ?_⟩ <;> rw [add_comm (Pi.single _ _)] <;> simp

/-- At `q = 1` the triangle torus is commutative (the Laurent polynomial ring).
Catalogue: qt-def-quantum-torus. -/
theorem triangle_comm_at_one (x y : Triangle R 1) : x * y = y * x := comm_of_one _ x y

/-- Non-instance: over `ℤ[q^{±1}]` with `q` the variable, `αβ ≠ βα`.
Catalogue: qt-def-quantum-torus. -/
theorem triangle_noncomm :
    monomial ℤ[T;T⁻¹] formalQ triangleForm (Pi.single 0 1) *
        monomial ℤ[T;T⁻¹] formalQ triangleForm (Pi.single 1 1) ≠
      monomial ℤ[T;T⁻¹] formalQ triangleForm (Pi.single 1 1) *
        monomial ℤ[T;T⁻¹] formalQ triangleForm (Pi.single 0 1) := by
  intro h
  rw [monomial_mul', monomial_mul', add_comm (Pi.single 1 1)] at h
  have h2 := congrArg (fun z => (QuantumTorus.basis formalQ triangleForm).repr z
    (Pi.single 0 1 + Pi.single 1 1)) h
  simp only [← Algebra.smul_def, ← basis_apply', Module.Basis.repr_self, map_smul,
    Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, triangleForm_apply] at h2
  have h3 := congrArg (eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)) h2
  simp [formalQ] at h3

/-- `q^n` is the scalar `q^n ∈ ℤ[q^{±1}]`: `q` is the central element `(0, 1)`, not its inverse.
Catalogue: qt-not-generators-q-and-x-v-of-the-quantum-torus-algebra. -/
theorem q_zpow (B : LinearMap.BilinForm ℤ Λ) (n : ℤ) :
    (↑(Formal.q B ^ n) : Formal B) = algebraMap ℤ[T;T⁻¹] (Formal B) ↑(formalQ ^ n) := by
  rw [Formal.q, ← map_zpow]; rfl

/-- `q^{-(v₁,v₂)} X_{v₁} X_{v₂} = X_{v₁+v₂}`.
Catalogue: qt-not-generators-q-and-x-v-of-the-quantum-torus-algebra. -/
theorem q_X_mul (B : LinearMap.BilinForm ℤ Λ) (v₁ v₂ : Λ) :
    ↑(Formal.q B ^ (-B v₁ v₂)) * (Formal.X B v₁ * Formal.X B v₂) = Formal.X B (v₁ + v₂) := by
  rw [Formal.X, Formal.X, Formal.X, monomial_mul', q_zpow, ← mul_assoc, ← map_mul, ← Units.val_mul,
    ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, map_one, one_mul]

/-- For skew `(∗,∗)`, `q^{-(v₁,v₂)} X_{v₁} X_{v₂}` is symmetric in `v₁, v₂`.
Catalogue: qt-not-generators-q-and-x-v-of-the-quantum-torus-algebra. -/
theorem q_X_mul_symm (B : LinearMap.BilinForm ℤ Λ) (v₁ v₂ : Λ) :
    ↑(Formal.q B ^ (-B v₁ v₂)) * (Formal.X B v₁ * Formal.X B v₂) =
      ↑(Formal.q B ^ (-B v₂ v₁)) * (Formal.X B v₂ * Formal.X B v₁) := by
  rw [q_X_mul, q_X_mul, add_comm]

/-- Rank two, `(e₁, e₂) = 1`: `q⁻¹ X₁ X₂ = q X₂ X₁` (so `X₁ X₂ = q² X₂ X₁`).
Catalogue: qt-not-generators-q-and-x-v-of-the-quantum-torus-algebra. -/
theorem rank_two_relation :
    ↑(Formal.q symp ^ (-1 : ℤ)) * (Formal.X symp (Pi.single 0 1) * Formal.X symp (Pi.single 1 1)) =
      ↑(Formal.q symp ^ (1 : ℤ)) *
        (Formal.X symp (Pi.single 1 1) * Formal.X symp (Pi.single 0 1)) := by
  rw [Formal.X, Formal.X, monomial_mul', monomial_mul', q_zpow, q_zpow, ← mul_assoc, ← mul_assoc,
    ← map_mul, ← map_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add,
    add_comm (Pi.single 1 1), symp_apply, symp_apply]
  simp

/-- Degenerate case: `X_0 = 1`, the element of the unit `(0, 0)` of `H_Λ`.
Catalogue: qt-not-generators-q-and-x-v-of-the-quantum-torus-algebra. -/
theorem X_zero (B : LinearMap.BilinForm ℤ Λ) : Formal.X B 0 = 1 :=
  Eq.trans (RingQuot.mkAlgHom_rel ℤ[T;T⁻¹] (Or.inr ⟨rfl, rfl⟩)) (map_one _)

/-- Degenerate case `(∗,∗) = 0`: `X_v X_w = X_{v+w}` (the Laurent polynomial ring `ℤ[q^{±1}][Λ]`).
Catalogue: qt-not-generators-q-and-x-v-of-the-quantum-torus-algebra. -/
theorem X_mul_of_form_zero (v w : Λ) :
    Formal.X (0 : LinearMap.BilinForm ℤ Λ) v * Formal.X 0 w = Formal.X 0 (v + w) := by
  rw [Formal.X, Formal.X, Formal.X, monomial_mul', LinearMap.zero_apply, LinearMap.zero_apply,
    zpow_zero, Units.val_one, map_one, one_mul]

/-- `∗X_v = X_v`.
Catalogue: qt-def-quantum-torus-algebra. -/
theorem star_X (B : LinearMap.BilinForm ℤ Λ) (hB : ∀ a b, B b a = -B a b) (v : Λ) :
    (Formal.star B hB (Formal.X B v)).unop = Formal.X B v :=
  bar_monomial _ _ _ _ _ v

/-- `∗q = q⁻¹`.
Catalogue: qt-def-quantum-torus-algebra. -/
theorem star_q (B : LinearMap.BilinForm ℤ Λ) (hB : ∀ a b, B b a = -B a b) :
    (Formal.star B hB ↑(Formal.q B)).unop = ↑(Formal.q B)⁻¹ := by
  have h := q_zpow B (-1)
  have h' := q_zpow B 1
  rw [zpow_neg_one, zpow_neg_one] at h
  rw [zpow_one, zpow_one] at h'
  rw [h', h]
  exact (bar_algebraMap formalQ B _ (invert_T 1) hB ↑formalQ).trans (congrArg _ (invert_T 1))

variable {I : Type*} [Fintype I]

/-- The integral form of a seed is `D·(∗,∗)`, in the order `(v, w)`.
Catalogue: qt-def-quantum-torus-algebra. -/
theorem scaledForm_cast (s : ClusterEnsemble.LatticeSeed I Λ) (D : ℕ) [NeZero D]
    (hD : ∀ v w, ∃ n : ℤ, (D : ℚ) * s.form v w = n) (v w : Λ) :
    ((s.scaledForm D hD v w : ℤ) : ℚ) = D * s.form v w :=
  (hD v w).choose_spec.symm

/-- In `T_i` (over `ℤ[q^{±1/D}]`), `X_i X_j = q^{2(e_i, e_j)} X_j X_i`: with `D (e_i, e_j) = n`,
`X_i X_j = (q^{1/D})^{2n} X_j X_i`.
Catalogue: qt-def-quantum-torus-algebra. -/
theorem seed_commutation (s : ClusterEnsemble.LatticeSeed I Λ) (D : ℕ) [NeZero D]
    (hD : ∀ v w, ∃ n : ℤ, (D : ℚ) * s.form v w = n) (i j : I) (n : ℤ)
    (hn : (D : ℚ) * s.form (s.basis i) (s.basis j) = n) :
    (Formal.X _ (s.basis i) * Formal.X _ (s.basis j) : s.QuantumTorus D hD) =
      algebraMap ℤ[T;T⁻¹] (s.QuantumTorus D hD) ↑(formalQ ^ (2 * n)) *
        (Formal.X _ (s.basis j) * Formal.X _ (s.basis i)) := by
  have h1 : s.scaledForm D hD (s.basis i) (s.basis j) = n :=
    Int.cast_injective (α := ℚ) (by rw [scaledForm_cast, hn])
  have h2 : s.scaledForm D hD (s.basis j) (s.basis i) = -n :=
    Int.cast_injective (α := ℚ) (by
      rw [scaledForm_cast, s.form_skew, Int.cast_neg, ← hn]; ring)
  rw [Formal.X, Formal.X, monomial_mul', monomial_mul', h1, h2, ← mul_assoc, ← map_mul,
    ← Units.val_mul, ← zpow_add, add_comm (s.basis j)]
  congr 4; ring

/-- The seed form survives in `T_i` (`D ≥ 1`): if `(e_i, e_j) ≠ 0` then `X_i X_j ≠ X_j X_i`. At
`D = 0` the integral form would be `0` and `T_i` commutative for every seed.
Catalogue: qt-def-quantum-torus-algebra. -/
theorem seed_noncomm (s : ClusterEnsemble.LatticeSeed I Λ) (D : ℕ) [NeZero D]
    (hD : ∀ v w, ∃ n : ℤ, (D : ℚ) * s.form v w = n) (i j : I)
    (hij : s.form (s.basis i) (s.basis j) ≠ 0) :
    (Formal.X _ (s.basis i) * Formal.X _ (s.basis j) : s.QuantumTorus D hD) ≠
      Formal.X _ (s.basis j) * Formal.X _ (s.basis i) := by
  intro h
  have hn : s.scaledForm D hD (s.basis i) (s.basis j) ≠ 0 := fun h0 => by
    have h1 := scaledForm_cast s D hD (s.basis i) (s.basis j)
    rw [h0, Int.cast_zero, eq_comm, mul_eq_zero, Nat.cast_eq_zero] at h1
    exact h1.elim (NeZero.ne D) hij
  have hm : s.scaledForm D hD (s.basis j) (s.basis i) =
      -s.scaledForm D hD (s.basis i) (s.basis j) :=
    Int.cast_injective (α := ℚ) (by
      rw [scaledForm_cast, Int.cast_neg, scaledForm_cast, s.form_skew]; ring)
  rw [Formal.X, Formal.X, monomial_mul', monomial_mul', add_comm (s.basis j), hm] at h
  have h2 := congrArg (fun z => (QuantumTorus.basis formalQ (s.scaledForm D hD)).repr z
    (s.basis i + s.basis j)) h
  simp only [← Algebra.smul_def, ← basis_apply', Module.Basis.repr_self, map_smul,
    Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, formalQ_zpow] at h2
  exact hn (by linarith [T_injective' h2])

/-- `T_i` embeds in `T̃_i`.
Catalogue: qt-con-quantum-torus-and-its-skew-field-attached-to-a-seed. -/
theorem fractionField_injective (s : ClusterEnsemble.LatticeSeed I Λ) (D : ℕ) [NeZero D]
    (hD : ∀ v w, ∃ n : ℤ, (D : ℚ) * s.form v w = n)
    [OreLocalization.OreSet (nonZeroDivisors (s.QuantumTorus D hD))] :
    Function.Injective
      (OreLocalization.numeratorHom : s.QuantumTorus D hD →* s.FractionField D hD) :=
  OreLocalization.numeratorHom_inj inf_le_left

/-- Every non-zero-divisor of `T_i` is invertible in `T̃_i`.
Catalogue: qt-con-quantum-torus-and-its-skew-fraction-field-attached-to-a-seed. -/
theorem fractionField_isUnit (s : ClusterEnsemble.LatticeSeed I Λ) (D : ℕ) [NeZero D]
    (hD : ∀ v w, ∃ n : ℤ, (D : ℚ) * s.form v w = n)
    [OreLocalization.OreSet (nonZeroDivisors (s.QuantumTorus D hD))]
    (t : s.QuantumTorus D hD) (ht : t ∈ nonZeroDivisors (s.QuantumTorus D hD)) :
    IsUnit (OreLocalization.numeratorHom t : s.FractionField D hD) :=
  OreLocalization.numerator_isUnit ⟨t, ht⟩

/-- If `T_i` is a domain, `T̃_i` is a skew field: every nonzero element is invertible.
Catalogue: qt-con-quantum-torus-and-its-skew-field-attached-to-a-seed. -/
theorem fractionField_mul_inv (s : ClusterEnsemble.LatticeSeed I Λ) (D : ℕ) [NeZero D]
    (hD : ∀ v w, ∃ n : ℤ, (D : ℚ) * s.form v w = n)
    [OreLocalization.OreSet (nonZeroDivisors (s.QuantumTorus D hD))]
    [Nontrivial (s.QuantumTorus D hD)] [NoZeroDivisors (s.QuantumTorus D hD)]
    (x : s.FractionField D hD) (hx : x ≠ 0) : x * x⁻¹ = 1 :=
  mul_inv_cancel₀ hx

/-- The element `{e₁, 0}` of the Heisenberg group `H_{ℤ²}` of the rank-two lattice `ℤ²` with the
standard symplectic form `(k, n) = k₀ n₁ − k₁ n₀` (non-degenerate, `(e₁, e₂) = 1`): FG's `H_Λ` at
the lattice of the quantum plane, §3.1 just before Definition 3.1 (pdf p. 32).
Catalogue: qt-con-heisenberg-group. -/
def heisenbergSympE1 : HeisenbergGroup symp := ⟨Pi.single 0 1, 0⟩

/-- In `H_{ℤ²}` with `(e₁, e₂) = 1`: `{e₁, 0} ∘ {e₂, 0} = {e₁ + e₂, 1}`.
Catalogue: qt-con-heisenberg-group. -/
theorem heisenberg_mul_basis :
    (⟨Pi.single 0 1, 0⟩ * ⟨Pi.single 1 1, 0⟩ : HeisenbergGroup symp) =
      ⟨Pi.single 0 1 + Pi.single 1 1, 1⟩ :=
  HeisenbergGroup.ext rfl (show 0 + 0 + symp _ _ = (1 : ℤ) by rw [symp_apply]; simp)

/-- The commutator: `x y = {0, (x, y) − (y, x)} · y x`.
Catalogue: qt-con-heisenberg-group. -/
theorem heisenberg_commutator (B : LinearMap.BilinForm ℤ Λ) (x y : HeisenbergGroup B) :
    x * y = HeisenbergGroup.incl (.ofAdd (B x.vec y.vec - B y.vec x.vec)) * (y * x) :=
  HeisenbergGroup.ext (show x.vec + y.vec = 0 + (y.vec + x.vec) by abel)
    (show x.center + y.center + B x.vec y.vec = (B x.vec y.vec - B y.vec x.vec) +
      (y.center + x.center + B y.vec x.vec) + B 0 (y.vec + x.vec) by simp; ring)

/-- `0 → ℤ → H_Λ → Λ → 0` is exact in the middle, and `ℤ` is central.
Catalogue: qt-con-heisenberg-group. -/
theorem heisenberg_central_extension (B : LinearMap.BilinForm ℤ Λ) :
    (HeisenbergGroup.proj (B := B)).ker = (HeisenbergGroup.incl (B := B)).range ∧
      ∀ n x, HeisenbergGroup.incl n * x = x * HeisenbergGroup.incl (B := B) n := by
  refine ⟨?_, fun n x => HeisenbergGroup.ext (show 0 + x.vec = x.vec + 0 by simp)
    (show n.toAdd + x.center + B 0 x.vec = x.center + n.toAdd + B x.vec 0 by simp; ring)⟩
  ext x
  simp only [MonoidHom.mem_ker, MonoidHom.mem_range]
  constructor
  · intro h
    exact ⟨.ofAdd x.center, HeisenbergGroup.ext (Multiplicative.ofAdd.injective h).symm rfl⟩
  · rintro ⟨n, rfl⟩; rfl

/-- Degenerate case `(∗,∗) = 0`: `H_Λ` is the direct product, `{v, n} ↦ (v, n)` is an isomorphism
`H_Λ ≅ Λ × ℤ`.
Catalogue: qt-con-heisenberg-group. -/
theorem heisenberg_zero_directProduct :
    ∃ e : HeisenbergGroup (0 : LinearMap.BilinForm ℤ Λ) ≃* Multiplicative (Λ × ℤ),
      ∀ x, e x = .ofAdd (x.vec, x.center) :=
  ⟨{ toFun := fun x => .ofAdd (x.vec, x.center)
     invFun := fun p => ⟨p.toAdd.1, p.toAdd.2⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     map_mul' := fun x y => by
       show Multiplicative.ofAdd (x.vec + y.vec,
         x.center + y.center + (0 : LinearMap.BilinForm ℤ Λ) x.vec y.vec) = _
       rw [LinearMap.zero_apply, LinearMap.zero_apply, add_zero]; rfl }, fun _ => rfl⟩

/-- The specialisation sends `X_v ↦ X_v` and `q ↦ c`.
Catalogue: qt-con-complex-specialisation-of-the-quantum-torus-algebra. -/
theorem specialise_generators (c : Circle) (B : LinearMap.BilinForm ℤ Λ) (v : Λ) :
    specialise c B (Formal.X B v) = monomial ℂ (Circle.toUnits c) B v ∧
      specialise c B ↑(Formal.q B) = algebraMap ℂ (ComplexAt c B) c := by
  refine ⟨?_, ?_⟩
  · simp only [specialise, baseChange, Formal.X, monomial, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  · have h : specialise c B ↑(Formal.q B) = algebraMap ℂ (ComplexAt c B)
        (eval₂ (Int.castRingHom ℂ) (Circle.toUnits c) (T 1)) := by
      simp only [specialise, baseChange, Formal.q, Units.coe_map, MonoidHom.coe_coe,
        RingHom.toMonoidHom_eq_coe, formalQ]
      let _ : Algebra ℤ[T;T⁻¹] (ComplexAt c B) :=
        Algebra.compHom _ (eval₂ (Int.castRingHom ℂ) (Circle.toUnits c))
      exact AlgHom.commutes _ _
    rw [h, eval₂_T]; simp

/-- The complex `∗` is semilinear: `∗c = c̄ = c⁻¹` for `|c| = 1`.
Catalogue: qt-con-complex-specialisation-of-the-quantum-torus-algebra. -/
theorem complex_star_scalar (c : Circle) (B : LinearMap.BilinForm ℤ Λ)
    (hB : ∀ a b, B b a = -B a b) (z : ℂ) :
    (ComplexAt.star c B hB (algebraMap ℂ _ z)).unop =
      algebraMap ℂ (ComplexAt c B) (starRingEnd ℂ z) :=
  bar_algebraMap _ _ _ _ _ z

/-- Degenerate case `c = 1`: the complex quantum torus at `q = 1` is commutative.
Catalogue: qt-con-complex-specialisation-of-the-quantum-torus-algebra. -/
theorem complexAt_one_comm (B : LinearMap.BilinForm ℤ Λ) (x y : ComplexAt 1 B) :
    x * y = y * x :=
  comm_of_eq_one _ (map_one Circle.toUnits) B x y

/-- Agreement: `θ_q^*` is the inclusion `Z_a ↦ Z_a` of `T_{Λ₀}` into `T_Λ`.
Catalogue: qt-con-casimir-map-of-a-quantum-torus. -/
theorem casimirMap_monomial (ω : Rˣ) (B : LinearMap.BilinForm ℤ Λ) (a : LinearMap.ker B) :
    casimirMap ω B (monomial R ω _ a) = monomial R ω B a := by
  show RingQuot.liftAlgHom R _ (RingQuot.mkAlgHom R _ (FreeAlgebra.ι R a)) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]; rfl

/-- For skew `(∗,∗)`, `T_{Λ₀}` lands in the centre of `T_Λ`.
Catalogue: qt-con-casimir-map-of-a-quantum-torus. -/
theorem casimirMap_central (ω : Rˣ) (B : LinearMap.BilinForm ℤ Λ) (hB : ∀ a b, B b a = -B a b)
    (x : QuantumTorus R ω (B.restrict (LinearMap.ker B))) (y : QuantumTorus R ω B) :
    casimirMap ω B x * y = y * casimirMap ω B x := by
  have key : (LinearMap.mul R (QuantumTorus R ω B)).compl₁₂ (casimirMap ω B).toLinearMap
      LinearMap.id = (LinearMap.mul R _).flip.compl₁₂ (casimirMap ω B).toLinearMap LinearMap.id :=
    (QuantumTorus.basis ω _).ext fun a => (QuantumTorus.basis ω B).ext fun b => by
      simp only [LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply,
        LinearMap.mul_apply', LinearMap.flip_apply, basis_apply']
      have h1 : B a b = 0 := by rw [LinearMap.mem_ker.1 a.2]; rfl
      have h2 : B b a = 0 := by rw [hB, h1, neg_zero]
      rw [casimirMap_monomial, monomial_mul', monomial_mul', h1, h2, add_comm]
  exact DFunLike.congr_fun (DFunLike.congr_fun key x) y

/-- Degenerate case `(∗,∗) = 0`: `Λ₀ = Λ`, and every monomial `Z_a` lies in the image of `θ_q^*`.
Catalogue: qt-con-casimir-map-of-a-quantum-torus. -/
theorem casimirMap_zero_monomial_mem_range (ω : Rˣ) (a : Λ) :
    monomial R ω (0 : LinearMap.BilinForm ℤ Λ) a ∈
      (casimirMap ω (0 : LinearMap.BilinForm ℤ Λ)).range :=
  ⟨monomial R ω _ ⟨a, LinearMap.mem_ker.2 rfl⟩, casimirMap_monomial ω 0 _⟩

/-- `Z_0 = 1` in any quantum torus. -/
theorem monomial_zero' (ω : Rˣ) (B : LinearMap.BilinForm ℤ Λ) : monomial R ω B 0 = 1 :=
  Eq.trans (RingQuot.mkAlgHom_rel R (Or.inr ⟨rfl, rfl⟩)) (map_one _)

/-- The coefficient of `Z_0` in the scalar `r` is `r`. -/
theorem repr_algebraMap_zero (ω : Rˣ) (B : LinearMap.BilinForm ℤ Λ) (r : R) :
    (QuantumTorus.basis ω B).repr (algebraMap R (QuantumTorus R ω B) r) 0 = r := by
  rw [Algebra.algebraMap_eq_smul_one, ← monomial_zero' ω B, ← basis_apply', map_smul,
    Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- The scalars embed in a quantum torus. -/
theorem algebraMap_injective' (ω : Rˣ) (B : LinearMap.BilinForm ℤ Λ) :
    Function.Injective (algebraMap R (QuantumTorus R ω B)) := fun r s h => by
  rw [← repr_algebraMap_zero ω B r, h, repr_algebraMap_zero]

/-- The symplectic form on `ℤ²` is skew. -/
theorem symp_skew : ∀ a b, symp b a = -symp a b := fun a b => by
  rw [symp_apply, symp_apply]; ring

/-- Test for `Formal.q` on `T_{ℤ²}` (symplectic form): `q` is the scalar `T 1`, and it is not
the unit `1`, the fallback value of a unit.
Catalogue: qt-not-generators-q-and-x-v-of-the-quantum-torus-algebra. -/
theorem q_test_symp :
    (↑(Formal.q symp) : Formal symp) = algebraMap ℤ[T;T⁻¹] (Formal symp) (T 1) ∧
      (↑(Formal.q symp) : Formal symp) ≠ 1 := by
  have h : (↑(Formal.q symp) : Formal symp) = algebraMap ℤ[T;T⁻¹] (Formal symp) (T 1) := by
    have := q_zpow symp 1
    rw [formalQ_zpow, zpow_one] at this
    exact this
  refine ⟨h, fun h1 => ?_⟩
  rw [h, ← map_one (algebraMap ℤ[T;T⁻¹] (Formal symp)), ← T_zero] at h1
  exact one_ne_zero (T_injective' (algebraMap_injective' _ _ h1))

/-- Test for `Formal.star` on `T_{ℤ²}`: `∗q` is the scalar `T (-1)`, and differs from `q`, so
`∗` is not the identity (its fallback value).
Catalogue: qt-def-quantum-torus-algebra. -/
theorem star_test_symp :
    (Formal.star symp symp_skew ↑(Formal.q symp)).unop =
        algebraMap ℤ[T;T⁻¹] (Formal symp) (T (-1)) ∧
      (Formal.star symp symp_skew ↑(Formal.q symp)).unop ≠ ↑(Formal.q symp) := by
  have h1 : (Formal.star symp symp_skew ↑(Formal.q symp)).unop =
      algebraMap ℤ[T;T⁻¹] (Formal symp) (T (-1)) := by
    rw [star_q]
    have := q_zpow symp (-1)
    rw [formalQ_zpow, zpow_neg_one] at this
    exact this
  refine ⟨h1, fun h2 => ?_⟩
  rw [h1, q_test_symp.1] at h2
  exact absurd (T_injective' (algebraMap_injective' _ _ h2)) (by norm_num)

/-- The unit `2 ∈ ℚˣ`. -/
def twoUnit : ℚˣ := Units.mk0 (2 : ℚ) two_ne_zero

/-- Evaluation `ℤ[T;T⁻¹] → ℚ` at `T = 2`. -/
def evalTwo : ℤ[T;T⁻¹] →+* ℚ := eval₂ (Int.castRingHom ℚ) twoUnit

theorem evalTwo_formalQ : evalTwo ↑formalQ = ↑twoUnit := by
  simp only [evalTwo, formalQ, eval₂_T, zpow_one]

/-- Specialising the formal quantum torus at `q = 2` (via `evalTwo`): `baseChange` sends the
scalar `T 1` to `2` and the generator `X_{e₁}` to the monomial at `e₁` of the quantum torus
over `ℚ`.
Catalogue: qt-con-complex-specialisation-of-the-quantum-torus-algebra. -/
theorem baseChange_test_two :
    baseChange evalTwo twoUnit evalTwo_formalQ symp (algebraMap ℤ[T;T⁻¹] (Formal symp) (T 1)) =
        algebraMap ℚ (QuantumTorus ℚ twoUnit symp) 2 ∧
      baseChange evalTwo twoUnit evalTwo_formalQ symp (Formal.X symp (Pi.single 0 1)) =
        monomial ℚ twoUnit symp (Pi.single 0 1) := by
  refine ⟨?_, ?_⟩
  · have h : baseChange evalTwo twoUnit evalTwo_formalQ symp
        (algebraMap ℤ[T;T⁻¹] (Formal symp) (T 1)) =
        algebraMap ℚ (QuantumTorus ℚ twoUnit symp) (evalTwo (T 1)) := by
      simp only [baseChange, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
      let _ : Algebra ℤ[T;T⁻¹] (QuantumTorus ℚ twoUnit symp) := Algebra.compHom _ evalTwo
      exact AlgHom.commutes _ _
    rw [h]
    congr 1
    simp only [evalTwo, twoUnit, eval₂_T, zpow_one, Units.val_mk0]
  · simp only [baseChange, Formal.X, monomial, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- Test for `ComplexAt`: the complex quantum torus of `ℤ²` at `c = -1` has two distinct
explicit elements `1 ≠ 0`, so it is not the one-point type.
Catalogue: qt-con-complex-specialisation-of-the-quantum-torus-algebra. -/
theorem complexAt_test : (1 : ComplexAt (-1) symp) ≠ 0 := fun h =>
  one_ne_zero (algebraMap_injective' (R := ℂ) _ _ (by rw [map_one, map_zero]; exact h))

/-- Test for `ComplexAt.star` at `c = -1` on `ℤ²`: `∗i = -i`, which differs from `i`, so the
complex `∗` is not the identity (its fallback value).
Catalogue: qt-con-complex-specialisation-of-the-quantum-torus-algebra. -/
theorem complexAt_star_test :
    (ComplexAt.star (-1) symp symp_skew (algebraMap ℂ _ Complex.I)).unop =
        algebraMap ℂ (ComplexAt (-1) symp) (-Complex.I) ∧
      (ComplexAt.star (-1) symp symp_skew (algebraMap ℂ _ Complex.I)).unop ≠
        algebraMap ℂ (ComplexAt (-1) symp) Complex.I := by
  have h : (ComplexAt.star (-1) symp symp_skew (algebraMap ℂ _ Complex.I)).unop =
      algebraMap ℂ (ComplexAt (-1) symp) (-Complex.I) := by
    rw [complex_star_scalar, Complex.conj_I]
  refine ⟨h, fun h2 => ?_⟩
  rw [h] at h2
  have h3 := algebraMap_injective' _ _ h2
  have h4 : (2 : ℂ) * Complex.I = 0 := by linear_combination -h3
  simp [Complex.I_ne_zero] at h4

/-- Test for `specialise` at `c = -1` on `ℤ²`: `q ↦ -1`, which is not `1`, so the map does not
ignore `c` (a map sending `q ↦ 1` is the fallback).
Catalogue: qt-con-complex-specialisation-of-the-quantum-torus-algebra. -/
theorem specialise_test_neg_one :
    specialise (-1) symp ↑(Formal.q symp) = algebraMap ℂ (ComplexAt (-1) symp) (-1) ∧
      specialise (-1) symp ↑(Formal.q symp) ≠ 1 := by
  have h : specialise (-1) symp ↑(Formal.q symp) = algebraMap ℂ (ComplexAt (-1) symp) (-1) := by
    rw [(specialise_generators (-1) symp 0).2]
    rfl
  refine ⟨h, fun h2 => ?_⟩
  rw [h, ← map_one (algebraMap ℂ (ComplexAt (-1) symp))] at h2
  have h3 := algebraMap_injective' _ _ h2
  norm_num at h3

/-- The skew form `(k, n) = k₀ n₁ − k₁ n₀` on `ℤ³`, whose kernel is `ℤ e₃`. -/
def symp3 : LinearMap.BilinForm ℤ (Fin 3 → ℤ) :=
  (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 1) -
    (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 0)

theorem symp3_apply (k n : Fin 3 → ℤ) : symp3 k n = k 0 * n 1 - k 1 * n 0 := rfl

/-- `e₃` lies in the kernel `Λ₀` of `symp3`. -/
theorem e2_mem_ker_symp3 : (Pi.single 2 1 : Fin 3 → ℤ) ∈ LinearMap.ker symp3 :=
  LinearMap.mem_ker.2 (LinearMap.ext fun n => by rw [symp3_apply]; simp)

/-- The element `e₃` of `Λ₀ = ker symp3`. -/
def kerE2 : LinearMap.ker symp3 := ⟨Pi.single 2 1, e2_mem_ker_symp3⟩

/-- Test for `casimirMap` on `ℤ³` with `Λ₀ = ℤ e₃`: `θ_q^* Z_{e₃} = X_{e₃}`, which is not `1`,
so `θ_q^*` is not the augmentation `Z_a ↦ 1` (the fallback algebra map).
Catalogue: qt-con-casimir-map-of-a-quantum-torus. -/
theorem casimirMap_test :
    casimirMap formalQ symp3 (monomial ℤ[T;T⁻¹] formalQ _ kerE2) =
        Formal.X symp3 (Pi.single 2 1) ∧
      casimirMap formalQ symp3 (monomial ℤ[T;T⁻¹] formalQ _ kerE2) ≠ 1 := by
  have h : casimirMap formalQ symp3 (monomial ℤ[T;T⁻¹] formalQ _ kerE2) =
      Formal.X symp3 (Pi.single 2 1) := casimirMap_monomial formalQ symp3 kerE2
  refine ⟨h, fun h2 => ?_⟩
  rw [h, ← monomial_zero' formalQ symp3, Formal.X, ← basis_apply', ← basis_apply'] at h2
  have hne : (0 : Fin 3 → ℤ) ≠ Pi.single 2 1 := fun h0 => by simpa using congrFun h0 2
  have h3 := congrArg (fun z => (QuantumTorus.basis formalQ symp3).repr z (Pi.single 2 1)) h2
  simp [Module.Basis.repr_self, Finsupp.single_apply, hne] at h3

/-- Test for `HeisenbergGroup.incl` on `H_{ℤ²}`: `3 ↦ {0, 3}`, which is not the unit, so `incl`
is not the trivial homomorphism (its fallback value).
Catalogue: qt-con-heisenberg-group. -/
theorem incl_test_symp :
    HeisenbergGroup.incl (B := symp) (Multiplicative.ofAdd 3) = ⟨0, 3⟩ ∧
      HeisenbergGroup.incl (B := symp) (Multiplicative.ofAdd 3) ≠ 1 := by
  refine ⟨rfl, fun h => ?_⟩
  have h3 := congrArg HeisenbergGroup.center h
  change (3 : ℤ) = 0 at h3
  omega

/-- Test for `HeisenbergGroup.proj` on `H_{ℤ²}`: `{e₁, 5} ↦ e₁`, which is not the unit, so
`proj` is not the trivial homomorphism (its fallback value).
Catalogue: qt-con-heisenberg-group. -/
theorem proj_test_symp :
    HeisenbergGroup.proj (⟨Pi.single 0 1, 5⟩ : HeisenbergGroup symp) = .ofAdd (Pi.single 0 1) ∧
      HeisenbergGroup.proj (⟨Pi.single 0 1, 5⟩ : HeisenbergGroup symp) ≠ 1 := by
  refine ⟨rfl, fun h => ?_⟩
  have h3 := congrFun (congrArg Multiplicative.toAdd h) 0
  change (Pi.single 0 1 : Fin 2 → ℤ) 0 = 0 at h3
  simp at h3

/-- Agreement of the seed torus `T_i` with `Formal` of the integral form `D·(∗,∗)`: in `T_i` the
generators multiply by `Formal`'s law `X_v X_w = q^{D(v,w)} X_{v+w}`.
Catalogue: qt-def-quantum-torus-algebra. -/
theorem seedQuantumTorus_formal_agreement (s : ClusterEnsemble.LatticeSeed I Λ) (D : ℕ)
    [NeZero D] (hD : ∀ v w, ∃ n : ℤ, (D : ℚ) * s.form v w = n) (v w : Λ) :
    (Formal.X (s.scaledForm D hD) v * Formal.X (s.scaledForm D hD) w : s.QuantumTorus D hD) =
      (↑(Formal.q (s.scaledForm D hD) ^ s.scaledForm D hD v w) *
        Formal.X (s.scaledForm D hD) (v + w) : Formal (s.scaledForm D hD)) := by
  simp only [Formal.X]
  rw [monomial_mul', q_zpow]

/-- In the skew field `T̃_i` of a seed (over `ℤ[q^{±1/D}]`, `D ≥ 1`), the images of the generators
keep the seed's commutation law: with `D (e_i, e_j) = n`, `X_i X_j = (q^{1/D})^{2n} X_j X_i`.
Catalogue: qt-con-quantum-torus-and-its-skew-field-attached-to-a-seed. -/
theorem fractionField_seed_commutation (s : ClusterEnsemble.LatticeSeed I Λ) (D : ℕ) [NeZero D]
    (hD : ∀ v w, ∃ n : ℤ, (D : ℚ) * s.form v w = n)
    [OreLocalization.OreSet (nonZeroDivisors (s.QuantumTorus D hD))] (i j : I) (n : ℤ)
    (hn : (D : ℚ) * s.form (s.basis i) (s.basis j) = n) :
    (OreLocalization.numeratorHom : s.QuantumTorus D hD →* s.FractionField D hD)
        (Formal.X _ (s.basis i)) *
      (OreLocalization.numeratorHom : s.QuantumTorus D hD →* s.FractionField D hD)
        (Formal.X _ (s.basis j)) =
    (OreLocalization.numeratorHom : s.QuantumTorus D hD →* s.FractionField D hD)
        (algebraMap ℤ[T;T⁻¹] (s.QuantumTorus D hD) ↑(formalQ ^ (2 * n))) *
      ((OreLocalization.numeratorHom : s.QuantumTorus D hD →* s.FractionField D hD)
          (Formal.X _ (s.basis j)) *
        (OreLocalization.numeratorHom : s.QuantumTorus D hD →* s.FractionField D hD)
          (Formal.X _ (s.basis i))) := by
  rw [← map_mul, ← map_mul, ← map_mul, seed_commutation s D hD i j n hn]

/-- The skew field `T̃_i` of a seed is not commutative on the generators: if `(e_i, e_j) ≠ 0`, the
images of `X_i` and `X_j` in `T̃_i` do not commute.
Catalogue: qt-con-quantum-torus-and-its-skew-field-attached-to-a-seed. -/
theorem fractionField_seed_noncomm (s : ClusterEnsemble.LatticeSeed I Λ) (D : ℕ) [NeZero D]
    (hD : ∀ v w, ∃ n : ℤ, (D : ℚ) * s.form v w = n)
    [OreLocalization.OreSet (nonZeroDivisors (s.QuantumTorus D hD))] (i j : I)
    (hij : s.form (s.basis i) (s.basis j) ≠ 0) :
    (OreLocalization.numeratorHom : s.QuantumTorus D hD →* s.FractionField D hD)
        (Formal.X _ (s.basis i)) *
      (OreLocalization.numeratorHom : s.QuantumTorus D hD →* s.FractionField D hD)
        (Formal.X _ (s.basis j)) ≠
    (OreLocalization.numeratorHom : s.QuantumTorus D hD →* s.FractionField D hD)
        (Formal.X _ (s.basis j)) *
      (OreLocalization.numeratorHom : s.QuantumTorus D hD →* s.FractionField D hD)
        (Formal.X _ (s.basis i)) := by
  rw [← map_mul, ← map_mul]
  exact fun h => seed_noncomm s D hD i j hij (fractionField_injective s D hD h)

section TriangleBasis

/-- The monomials `Z^v`, `v ∈ ℤ³`, are a basis of the triangle torus over `R`. -/
theorem triangle_monomial_basis (q : Rˣ) :
    ∃ b : Module.Basis (Fin 3 → ℤ) R (Triangle R q), ∀ v, b v = monomial R q triangleForm v :=
  ⟨QuantumTorus.basis q triangleForm, basis_apply' q triangleForm⟩

/-- Over a ring that is not zero the triangle torus is not zero, its monomials are pairwise
distinct, and the scalars embed. -/
theorem triangle_nontrivial [Nontrivial R] (q : Rˣ) :
    (1 : Triangle R q) ≠ 0 ∧
      Function.Injective (fun v : Fin 3 → ℤ => (monomial R q triangleForm v : Triangle R q)) ∧
        Function.Injective (algebraMap R (Triangle R q)) := by
  have hinj : Function.Injective
      (fun v : Fin 3 → ℤ => (monomial R q triangleForm v : Triangle R q)) := fun v w h => by
    have h' : QuantumTorus.basis q triangleForm v = QuantumTorus.basis q triangleForm w := by
      rw [basis_apply', basis_apply']
      exact h
    exact (QuantumTorus.basis q triangleForm).injective h'
  refine ⟨fun h => ?_, hinj, algebraMap_injective' q triangleForm⟩
  have h0 : (0 : R) = 1 := by
    have := algebraMap_injective' q triangleForm ((map_one _).trans (h.trans (map_zero _).symm))
    exact this.symm
  exact zero_ne_one h0

/-- The product of two monomials of the triangle torus:
`Z^k Z^n = q^{-(k_α n_β + k_β n_γ + k_γ n_α)} Z^{k+n}`. -/
theorem triangle_monomial_mul (q : Rˣ) (k n : Fin 3 → ℤ) :
    (monomial R q triangleForm k * monomial R q triangleForm n : Triangle R q) =
      algebraMap R _ ↑(q ^ (-(k 0 * n 1 + k 1 * n 2 + k 2 * n 0))) *
        monomial R q triangleForm (k + n) := by
  rw [monomial_mul', triangleForm_apply]

/-- The generators `α`, `β` of the triangle torus commute exactly when `q = 1`. -/
theorem triangle_generators_comm_iff (q : Rˣ) :
    (monomial R q triangleForm (Pi.single 0 1) * monomial R q triangleForm (Pi.single 1 1) :
        Triangle R q) =
      monomial R q triangleForm (Pi.single 1 1) * monomial R q triangleForm (Pi.single 0 1) ↔
        q = 1 := by
  constructor
  · intro h
    rw [monomial_mul', monomial_mul', add_comm (Pi.single 1 1)] at h
    have h2 := congrArg (fun z => (QuantumTorus.basis q triangleForm).repr z
      (Pi.single 0 1 + Pi.single 1 1)) h
    simp only [← Algebra.smul_def, ← basis_apply', Module.Basis.repr_self, map_smul,
      Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, triangleForm_apply] at h2
    have h3 : (q⁻¹ : Rˣ) = 1 := Units.ext (by simpa using h2)
    exact inv_eq_one.1 h3
  · intro h
    exact comm_of_eq_one q h _ _ _

/-- The triangle torus is commutative exactly when `q = 1`. -/
theorem triangle_comm_iff (q : Rˣ) : (∀ x y : Triangle R q, x * y = y * x) ↔ q = 1 :=
  ⟨fun h => (triangle_generators_comm_iff q).1 (h _ _), fun h x y => comm_of_eq_one q h _ x y⟩

end TriangleBasis


end FockGoncharovQuantumTorusSanity

