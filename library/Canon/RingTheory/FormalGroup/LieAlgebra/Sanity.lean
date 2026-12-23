import Canon.RingTheory.FormalGroup.LieAlgebra
import Canon.RingTheory.HopfAlgebra.Drinfeld.Basic
import Mathlib.Algebra.Polynomial.Basis

noncomputable section

open MvPowerSeries

attribute [local instance 100] LieRing.ofAssociativeRing

namespace UniversalEnvelopingAlgebra

variable (R : Type*) [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]

/-- Degenerate case: the PBW monomial of the zero multi-index is `x^0 = 1`.
Catalogue: ht-con-universal-enveloping-algebra-pbw-basis-and-hopf-algebra-stru. -/
theorem pbwMonomial_zero {n : ℕ} (x : Fin n → L) : pbwMonomial R x 0 = 1 := by
  simp [pbwMonomial]

/-- Characterisation: the factors of `x^k` are taken in the order of the indices,
`x^{(1,1)} = x₁ x₂` (not `x₂ x₁`).
Catalogue: ht-con-universal-enveloping-algebra-pbw-basis-and-hopf-algebra-stru. -/
theorem pbwMonomial_fin_two (x : Fin 2 → L) :
    pbwMonomial R x (Finsupp.single 0 1 + Finsupp.single 1 1) = ι R (x 0) * ι R (x 1) := by
  simp [pbwMonomial, List.ofFn_succ, Finsupp.single_apply]

/-- The Lie homomorphism `a ↦ a X` from the abelian Lie algebra `R = L(G_a)` into `R[X]`. -/
def polyLieHom : R →ₗ⁅R⁆ Polynomial R :=
  { (LinearMap.id : R →ₗ[R] R).smulRight (Polynomial.X : Polynomial R) with
    map_lie' := fun {a b} ↦ by simp [LieRing.of_associative_ring_bracket, mul_comm] }

/-- `polyLieHom a = a X`. -/
theorem polyLieHom_apply (a : R) : polyLieHom R a = a • Polynomial.X := rfl

/-- For the one-dimensional abelian Lie algebra `g = R` (the Lie algebra of `G_a`), the
algebra map `Ug → R[X]`, `x ↦ X`, sends the PBW monomial `x^k` to `X^k`.
Catalogue: ht-con-universal-enveloping-algebra-pbw-basis-and-hopf-algebra-stru. -/
theorem lift_pbwMonomial_abelian (k : Fin 1 →₀ ℕ) :
    lift R (polyLieHom R) (pbwMonomial R (fun _ ↦ (1 : R)) k) = Polynomial.X ^ k 0 := by
  simp [pbwMonomial, polyLieHom_apply, List.ofFn_succ]

/-- For the one-dimensional abelian Lie algebra `g = R`, the PBW monomials `x^k` of `Ug`
are linearly independent over `R` (half of `Ug = R[x]` free on the `x^k`).
Catalogue: ht-con-universal-enveloping-algebra-pbw-basis-and-hopf-algebra-stru. -/
theorem linearIndependent_pbwMonomial_abelian :
    LinearIndependent R (pbwMonomial R (fun _ : Fin 1 ↦ (1 : R))) := by
  apply LinearIndependent.of_comp (lift R (polyLieHom R)).toLinearMap
  have h : (lift R (polyLieHom R)).toLinearMap ∘ pbwMonomial R (fun _ : Fin 1 ↦ (1 : R)) =
      (fun d : ℕ ↦ Polynomial.monomial d (1 : R)) ∘ fun k : Fin 1 →₀ ℕ ↦ k 0 := by
    funext k
    simp [lift_pbwMonomial_abelian, Polynomial.X_pow_eq_monomial]
  rw [h]
  refine LinearIndependent.comp ?_ _ fun k l hkl ↦ ?_
  · simpa [Polynomial.coe_basisMonomials] using (Polynomial.basisMonomials R).linearIndependent
  · exact Finsupp.ext fun i ↦ by rw [Subsingleton.elim i 0]; exact hkl

/-- For `g = R`, the PBW monomial `x^k` is the power `ι(1)^{k₀}`. -/
theorem pbwMonomial_abelian_eq_pow (k : Fin 1 →₀ ℕ) :
    pbwMonomial R (fun _ : Fin 1 ↦ (1 : R)) k = ι R (1 : R) ^ k 0 := by
  simp [pbwMonomial]

open TensorProduct in
/-- Test (37.4.2): for the one-dimensional abelian Lie algebra `g = R`, the diagonal of `Ug` is
binomial on the PBW monomials, `Δ(x^k) = Σ_{i+j=k} C(k,i) x^i ⊗ x^j`.
Catalogue: ht-con-universal-enveloping-algebra-pbw-basis-and-hopf-algebra-stru. -/
theorem comulAlgHom_pbwMonomial_abelian (k : ℕ) :
    comulAlgHom R R (pbwMonomial R (fun _ : Fin 1 ↦ (1 : R)) (Finsupp.single 0 k)) =
      ∑ p ∈ Finset.antidiagonal k, (k.choose p.1 : R) •
        (pbwMonomial R (fun _ : Fin 1 ↦ (1 : R)) (Finsupp.single 0 p.1) ⊗ₜ
          pbwMonomial R (fun _ : Fin 1 ↦ (1 : R)) (Finsupp.single 0 p.2)) := by
  simp only [pbwMonomial_abelian_eq_pow, Finsupp.single_eq_same, map_pow]
  have hc : comulAlgHom R R (ι R 1) = ι R (1 : R) ⊗ₜ 1 + 1 ⊗ₜ ι R 1 := by
    simp [comulAlgHom, primitiveLieHom]
  have hcomm :
      Commute (ι R (1 : R) ⊗ₜ[R] (1 : UniversalEnvelopingAlgebra R R)) (1 ⊗ₜ ι R 1) := by
    simp only [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hc, hcomm.add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← Nat.cast_comm, ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul R]

/-- For the one-dimensional abelian Lie algebra `g = R`, the PBW monomials `x^k` span
`Ug` over `R` (with `linearIndependent_pbwMonomial_abelian`, `Ug = R[x]` is free on the `x^k`).
Catalogue: ht-con-universal-enveloping-algebra-pbw-basis-and-hopf-algebra-stru. -/
theorem span_pbwMonomial_abelian :
    Submodule.span R (Set.range (pbwMonomial R (fun _ : Fin 1 ↦ (1 : R)))) = ⊤ := by
  set S := Submodule.span R (Set.range (pbwMonomial R (fun _ : Fin 1 ↦ (1 : R))))
  have hpow (m : ℕ) : ι R (1 : R) ^ m ∈ S :=
    Submodule.subset_span ⟨Finsupp.single 0 m, by simp [pbwMonomial_abelian_eq_pow]⟩
  have hmul (u v : UniversalEnvelopingAlgebra R R) (hu : u ∈ S) (hv : v ∈ S) : u * v ∈ S := by
    induction hu using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨k, rfl⟩ := ha
      induction hv using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨l, rfl⟩ := hb
        rw [pbwMonomial_abelian_eq_pow, pbwMonomial_abelian_eq_pow, ← pow_add]
        exact hpow _
      | zero => simp
      | add b c _ _ hb hc => rw [mul_add]; exact S.add_mem hb hc
      | smul r b _ hb => rw [mul_smul_comm]; exact S.smul_mem r hb
    | zero => simp
    | add a c _ _ ha hc => rw [add_mul]; exact S.add_mem ha hc
    | smul r a _ ha => rw [smul_mul_assoc]; exact S.smul_mem r ha
  rw [eq_top_iff]
  rintro u -
  obtain ⟨t, rfl⟩ : ∃ t, mkAlgHom R R t = u := Quot.exists_rep u
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact S.smul_mem r (by simpa using hpow 0)
  | ι x =>
    rw [← ι_apply, show x = x • (1 : R) from (mul_one x).symm, map_smul]
    exact S.smul_mem x (by simpa using hpow 1)
  | mul a c ha hc => rw [map_mul]; exact hmul _ _ ha hc
  | add a c ha hc => rw [map_add]; exact S.add_mem ha hc

/-- Degenerate case: `1 = x^0` lies in every `U^m g`.
Catalogue: ht-con-order-pbw-filtration-of-a-universal-enveloping-algebra. -/
theorem one_mem_pbwFiltration {n : ℕ} (x : Fin n → L) (m : ℕ) : 1 ∈ pbwFiltration R x m :=
  Submodule.subset_span ⟨0, by simp, pbwMonomial_zero R x⟩

/-- Characterisation: the `U^m g` increase with `m`.
Catalogue: ht-con-order-pbw-filtration-of-a-universal-enveloping-algebra. -/
theorem pbwFiltration_mono {n : ℕ} (x : Fin n → L) : Monotone (pbwFiltration R x) :=
  fun _ _ h ↦ Submodule.span_mono (Set.image_mono fun _ hk ↦ le_trans hk h)

/-- Characterisation: the ordered product `x₁ x₂` of two generators lies in `U^2 g`.
Catalogue: ht-con-order-pbw-filtration-of-a-universal-enveloping-algebra. -/
theorem mul_mem_pbwFiltration_two (x : Fin 2 → L) :
    ι R (x 0) * ι R (x 1) ∈ pbwFiltration R x 2 :=
  Submodule.subset_span ⟨Finsupp.single 0 1 + Finsupp.single 1 1, by simp,
    pbwMonomial_fin_two R x⟩

/-- Degenerate case: `U^0 g = R · 1`.
Catalogue: ht-con-order-pbw-filtration-of-a-universal-enveloping-algebra. -/
theorem pbwFiltration_zero {n : ℕ} (x : Fin n → L) :
    pbwFiltration R x 0 = Submodule.span R {1} := by
  rw [pbwFiltration]
  congr 1
  ext u
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [(Finsupp.degree_eq_zero_iff k).1 (Nat.le_zero.1 hk), pbwMonomial_zero]; rfl
  · rintro rfl
    exact ⟨0, by simp, pbwMonomial_zero R x⟩

/-- Characterisation (exclusion): for the one-dimensional abelian Lie algebra `g = R` over a
nonzero ring, `x^2 ∉ U^1 g`, so `U^1 g ≠ Ug`.
Catalogue: ht-con-order-pbw-filtration-of-a-universal-enveloping-algebra. -/
theorem pbwFiltration_one_ne_top [Nontrivial R] :
    ι R (1 : R) ^ 2 ∉ pbwFiltration R (fun _ : Fin 1 ↦ (1 : R)) 1 := by
  intro hmem
  have hle : (pbwFiltration R (fun _ : Fin 1 ↦ (1 : R)) 1).map
      (lift R (polyLieHom R)).toLinearMap ≤ Polynomial.degreeLE R 1 := by
    rw [pbwFiltration, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    have hk' : k 0 ≤ 1 := (Finsupp.le_degree 0 k).trans hk
    simp only [SetLike.mem_coe, Polynomial.mem_degreeLE, AlgHom.toLinearMap_apply,
      lift_pbwMonomial_abelian]
    exact (Polynomial.degree_X_pow_le _).trans (by exact_mod_cast hk')
  have := hle (Submodule.mem_map_of_mem hmem)
  revert this
  simp [polyLieHom_apply, Polynomial.mem_degreeLE, Polynomial.degree_X_pow]

/-- `x^{m e(i)} = xᵢ^m`. -/
theorem pbwMonomial_single {n : ℕ} (x : Fin n → L) (i : Fin n) (m : ℕ) :
    pbwMonomial R x (Finsupp.single i m) = ι R (x i) ^ m := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have h := pbwMonomial_zero R fun j : Fin n ↦ x j.succ
      have e (j : Fin n) : (Finsupp.single (0 : Fin (n + 1)) m) j.succ = (0 : Fin n →₀ ℕ) j := by
        simp
      simp only [pbwMonomial, List.ofFn_succ, List.prod_cons, Finsupp.single_eq_same, e] at h ⊢
      rw [h, mul_one]
    | succ j =>
      have h := ih (fun j : Fin n ↦ x j.succ) j
      have e (k : Fin n) : (Finsupp.single j.succ m) k.succ = (Finsupp.single j m) k := by
        simp [Finsupp.single_apply]
      have e0 : (Finsupp.single j.succ m) 0 = 0 := by simp [Fin.succ_ne_zero]
      simp only [pbwMonomial, List.ofFn_succ, List.prod_cons, e, e0, pow_zero, one_mul] at h ⊢
      exact h

end UniversalEnvelopingAlgebra

namespace MvFormalGroup.CovariantBialgebra

variable {A : Type*} [CommRing A] {n : ℕ}

/-- `U^0(F) = A · Z_0 = A · 1` is the counit line.
Catalogue: ht-con-order-pbw-filtration-of-a-universal-enveloping-algebra. -/
theorem orderFiltration_zero (F : MvFormalGroup A n) :
    orderFiltration F 0 = Submodule.span A {(1 : F.CovariantBialgebra)} := by
  have h : {k : Fin n →₀ ℕ | k.degree ≤ 0} = {0} := by
    ext k
    simp [Finsupp.degree_eq_zero_iff]
  rw [orderFiltration, h, Set.image_singleton]
  rfl

/-- Characterisation: over a nonzero ring, `Z_k ∈ U^m(F)` exactly when `|k| ≤ m`.
Catalogue: ht-con-order-pbw-filtration-of-a-universal-enveloping-algebra. -/
theorem dualMonomial_mem_orderFiltration_iff [Nontrivial A] (F : MvFormalGroup A n)
    (k : Fin n →₀ ℕ) (m : ℕ) : dualMonomial (F := F) k ∈ orderFiltration F m ↔ k.degree ≤ m := by
  change Finsupp.single k (1 : A) ∈ (Submodule.span A ((fun d ↦ Finsupp.single d (1 : A)) ''
    {k : Fin n →₀ ℕ | k.degree ≤ m}) : Submodule A ((Fin n →₀ ℕ) →₀ A)) ↔ _
  rw [← Finsupp.supported_eq_span_single, Finsupp.mem_supported]
  simp

/-- `⟨Z_d, f⟩ = coeff_d f`. -/
theorem pairing_dualMonomial {F : MvFormalGroup A n} (d : Fin n →₀ ℕ)
    (f : MvPowerSeries (Fin n) A) : pairing (dualMonomial (F := F) d) f = coeff d f := by
  show (Finsupp.linearCombination A (fun d ↦ coeff d) :
    ((Fin n →₀ ℕ) →₀ A) →ₗ[A] MvPowerSeries (Fin n) A →ₗ[A] A) (Finsupp.single d 1) f = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- `ψ(eᵢ) = Z_{e(i)}`; for `G_a` (`n = 1`), `ψ(x₁) = Z₁`.
Catalogue: ht-con-canonical-lie-homomorphism-from-the-lie-algebra-of-a-formal. -/
theorem ofLieAlgebra_single (F : MvFormalGroup A n) (i : Fin n) :
    ofLieAlgebra F (Pi.single i 1) = dualMonomial (Finsupp.single i 1) := by
  rw [ofLieAlgebra, Fintype.linearCombination_apply_single, one_smul]

/-- Characterisation: `ψ(v)` is the tangent vector `v` at `0`: `⟨ψ(v), Xⱼ⟩ = vⱼ`.
Catalogue: ht-con-canonical-lie-homomorphism-from-the-lie-algebra-of-a-formal. -/
theorem pairing_ofLieAlgebra_X (F : MvFormalGroup A n) (v : Fin n → A) (j : Fin n) :
    pairing (ofLieAlgebra F v) (X j) = v j := by
  rw [ofLieAlgebra, Fintype.linearCombination_apply, map_sum, LinearMap.sum_apply]
  simp [pairing_dualMonomial, coeff_X, Finsupp.single_left_inj]

/-- Characterisation: `ψ` lands in the augmentation ideal, `ε(ψ(v)) = 0`.
Catalogue: ht-con-canonical-lie-homomorphism-from-the-lie-algebra-of-a-formal. -/
theorem counit_ofLieAlgebra (F : MvFormalGroup A n) (v : Fin n → A) :
    counit (ofLieAlgebra F v) = 0 := by
  rw [ofLieAlgebra, Fintype.linearCombination_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul]
  show v i • (Finsupp.single (Finsupp.single i 1) (1 : A) : (Fin n →₀ ℕ) →₀ A) 0 = 0
  simp

/-- Test (37.4.7): `ψ(g) ⊆ U^1(F)`.
Catalogue: ht-con-order-pbw-filtration-of-a-universal-enveloping-algebra. -/
theorem ofLieAlgebra_mem_orderFiltration_one (F : MvFormalGroup A n) (v : Fin n → A) :
    ofLieAlgebra F v ∈ orderFiltration F 1 := by
  rw [ofLieAlgebra, Fintype.linearCombination_apply]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ <|
    Submodule.subset_span ⟨Finsupp.single i 1, by simp, rfl⟩

/-- Degenerate case `n = 0`: `L(F) = A⁰ = 0`, so `ψ = 0`.
Catalogue: ht-con-canonical-lie-homomorphism-from-the-lie-algebra-of-a-formal. -/
theorem ofLieAlgebra_eq_zero_of_dim_zero (F : MvFormalGroup A 0) : ofLieAlgebra F = 0 :=
  LinearMap.ext fun v ↦ by rw [Subsingleton.elim v 0, map_zero, LinearMap.zero_apply]

variable {L : Type*} [LieRing L] [LieAlgebra A L]

/-- Characterisation (36.2.4): the induced homomorphism `φ : UL → U(F)` is unique.
Catalogue: ht-con-induced-homomorphism-from-the-universal-enveloping-algebra-o. -/
theorem subsingleton_envelopingHom (F : MvFormalGroup A n) (b : Module.Basis (Fin n) A L) :
    Subsingleton (EnvelopingHom F L b) := by
  refine ⟨fun φ₁ φ₂ ↦ ?_⟩
  ext u
  obtain ⟨t, rfl⟩ : ∃ t, UniversalEnvelopingAlgebra.mkAlgHom A L t = u := Quot.exists_rep u
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul, φ₁.map_one',
      φ₂.map_one']
  | ι x => rw [← UniversalEnvelopingAlgebra.ι_apply, φ₁.map_ι', φ₂.map_ι']
  | mul a c ha hc => rw [map_mul, φ₁.map_mul', φ₂.map_mul', ha, hc]
  | add a c ha hc => rw [map_add, map_add, map_add, ha, hc]

/-- Test (37.4.5): `φ(bᵢ) = ψ(xᵢ) = Z_{e(i)}`.
Catalogue: ht-con-induced-homomorphism-from-the-universal-enveloping-algebra-o. -/
theorem EnvelopingHom.map_ι_basis {F : MvFormalGroup A n} {b : Module.Basis (Fin n) A L}
    (φ : EnvelopingHom F L b) (i : Fin n) :
    φ.toLinearMap (UniversalEnvelopingAlgebra.ι A (b i)) = dualMonomial (Finsupp.single i 1) := by
  rw [φ.map_ι', Module.Basis.equivFun_apply, b.repr_self, Finsupp.single_eq_pi_single,
    ofLieAlgebra_single]

/-- Characterisation: `φ` is multiplicative in the given order, `φ(bᵢ bⱼ) = Z_{e(i)} Z_{e(j)}`.
Catalogue: ht-con-induced-homomorphism-from-the-universal-enveloping-algebra-o. -/
theorem EnvelopingHom.map_ι_mul_ι {F : MvFormalGroup A n} {b : Module.Basis (Fin n) A L}
    (φ : EnvelopingHom F L b) (i j : Fin n) :
    φ.toLinearMap (UniversalEnvelopingAlgebra.ι A (b i) * UniversalEnvelopingAlgebra.ι A (b j)) =
      dualMonomial (Finsupp.single i 1) * dualMonomial (Finsupp.single j 1) := by
  rw [φ.map_mul', φ.map_ι_basis, φ.map_ι_basis]

/-- Degenerate case `n = 0`: `U(F) = A · Z_0` and `φ` exists, the counit of `UL` followed by
`a ↦ a Z_0`.
Catalogue: ht-con-induced-homomorphism-from-the-universal-enveloping-algebra-o. -/
theorem nonempty_envelopingHom_zero (F : MvFormalGroup A 0) (b : Module.Basis (Fin 0) A L) :
    Nonempty (EnvelopingHom F L b) := by
  have h1 (h : ∀ i, (F.toFun i).constantCoeff = 0) (m : Fin 2 × Fin 0 →₀ ℕ) :
      coeffSubstDual F.toFun h m = Finsupp.single 0 1 := by
    refine Finsupp.ext fun k ↦ ?_
    rw [Subsingleton.elim k 0, Subsingleton.elim m 0]
    simp [coeffSubstDual, coeff_one, Finsupp.ofSupportFinite_coe]
  have hs (a : A) : a • (1 : F.CovariantBialgebra) =
      show F.CovariantBialgebra from Finsupp.single 0 a := by
    show a • Finsupp.single (0 : Fin 0 →₀ ℕ) (1 : A) = Finsupp.single 0 a
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hmul (a c : A) : (show F.CovariantBialgebra from Finsupp.single 0 a) *
      (show F.CovariantBialgebra from Finsupp.single 0 c) =
      show F.CovariantBialgebra from Finsupp.single 0 (a * c) := by
    show Finsupp.sum (Finsupp.single 0 a : (Fin 0 →₀ ℕ) →₀ A) (fun d a' ↦
      Finsupp.sum (Finsupp.single 0 c : (Fin 0 →₀ ℕ) →₀ A) fun e c' ↦ (a' * c') •
        coeffSubstDual F.toFun _ (Finsupp.equivFunOnFinite.symm fun p ↦ ![d, e] p.1 p.2)) = _
    simp [Finsupp.sum_single_index, h1]
  refine ⟨{
    toLinearMap := (LinearMap.id : A →ₗ[A] A).smulRight (1 : F.CovariantBialgebra) ∘ₗ
      (UniversalEnvelopingAlgebra.lift A (0 : L →ₗ⁅A⁆ A)).toLinearMap
    map_one' := ?_
    map_mul' := fun u v ↦ ?_
    map_ι' := fun x ↦ ?_ }⟩
  · simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, map_one,
      LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
  · simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      LinearMap.smulRight_apply, LinearMap.id_apply]
    rw [hs, hs, hs, hmul]
  · rw [Subsingleton.elim (b.equivFun x) 0, map_zero (ofLieAlgebra F)]
    simp

/-- Test (37.4.7): `φ` maps `U^1 g = A · 1 ⊕ g` onto `U^1(F) = A · Z_0 ⊕ (⊕ᵢ A · Z_{e(i)})`.
Catalogue: ht-con-order-pbw-filtration-of-a-universal-enveloping-algebra. -/
theorem EnvelopingHom.map_pbwFiltration_one {F : MvFormalGroup A n}
    {b : Module.Basis (Fin n) A L} (φ : EnvelopingHom F L b) :
    Submodule.map φ.toLinearMap (UniversalEnvelopingAlgebra.pbwFiltration A (⇑b) 1) =
      orderFiltration F 1 := by
  have key (k : Fin n →₀ ℕ) (hk : k.degree ≤ 1) :
      φ.toLinearMap (UniversalEnvelopingAlgebra.pbwMonomial A (⇑b) k) = dualMonomial k := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with h | h
    · rw [(Finsupp.degree_eq_zero_iff k).1 h, UniversalEnvelopingAlgebra.pbwMonomial_zero,
        φ.map_one']
      rfl
    · obtain ⟨i, rfl⟩ : k ∈ Set.range fun i ↦ Finsupp.single i 1 := by
        rw [Finsupp.range_single_one]; exact h
      rw [UniversalEnvelopingAlgebra.pbwMonomial_single, pow_one, φ.map_ι_basis]
  rw [UniversalEnvelopingAlgebra.pbwFiltration, Submodule.map_span, orderFiltration,
    ← Set.image_comp]
  exact congrArg (Submodule.span A) (Set.image_congr fun k hk ↦ key k hk)

namespace PhiGaPrep

/-- `coeff_{XⁱYʲ} (X + Y)ᴺ = C(N, i)` if `i + j = N`, and `0` otherwise. -/
theorem coeff_X_add_X_pow (i j N : ℕ) :
    coeff (Finsupp.single ((0 : Fin 2), (0 : Fin 1)) i + Finsupp.single (1, 0) j)
      ((X (0, 0) + X (1, 0) : MvPowerSeries (Fin 2 × Fin 1) ℤ) ^ N) =
      if i + j = N then (N.choose i : ℤ) else 0 := by
  have key (x y : ℕ) : Finsupp.single ((0 : Fin 2), (0 : Fin 1)) i + Finsupp.single (1, 0) j =
      Finsupp.single (0, 0) x + Finsupp.single (1, 0) y ↔ i = x ∧ j = y := by
    refine ⟨fun h ↦ ⟨by simpa using congrArg (· (0, 0)) h, by simpa using congrArg (· (1, 0)) h⟩,
      fun h ↦ by rw [h.1, h.2]⟩
  rw [add_pow, map_sum]
  simp_rw [X_pow_eq, monomial_mul_monomial, mul_one, mul_comm _ (Nat.cast _), ← nsmul_eq_mul,
    map_nsmul, coeff_monomial, key]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single i (fun x _ hx ↦ by simp [Ne.symm hx]) (fun hi ↦ by simp at hi)]
    simp
  · refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [if_neg, smul_zero]
    rintro ⟨rfl, rfl⟩
    exact h (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)))

/-- A double `Finsupp.sum` bilinear in its coefficients is additive in the second. -/
theorem sum_sum_add_right {ι κ : Type*} (c : ι → ι → κ →₀ ℤ)
    (u v w : ι →₀ ℤ) : (u.sum fun d a ↦ (v + w).sum fun e b ↦ (a * b) • c d e) =
      (u.sum fun d a ↦ v.sum fun e b ↦ (a * b) • c d e) +
        u.sum fun d a ↦ w.sum fun e b ↦ (a * b) • c d e := by
  rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun d _ ↦ Finsupp.sum_add_index' (fun _ ↦ by simp)
    fun _ _ _ ↦ by rw [mul_add, add_smul]

/-- A double `Finsupp.sum` bilinear in its coefficients is additive in the first. -/
theorem sum_sum_add_left {ι κ : Type*} (c : ι → ι → κ →₀ ℤ)
    (u v w : ι →₀ ℤ) : ((u + v).sum fun d a ↦ w.sum fun e b ↦ (a * b) • c d e) =
      (u.sum fun d a ↦ w.sum fun e b ↦ (a * b) • c d e) +
        v.sum fun d a ↦ w.sum fun e b ↦ (a * b) • c d e := by
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ ?_
  rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun _ _ ↦ by rw [add_mul, add_smul]

/-- The element `a Z_k` of `U(Ĝ_a)`. -/
def dpSingle (k : ℕ) (a : ℤ) : (additive ℤ 1).CovariantBialgebra :=
  Finsupp.single (Finsupp.single 0 k) a

/-- The divided power product of `U(Ĝ_a)`, `(a Z_i) (b Z_j) = a b C(i + j, i) Z_{i+j}`. -/
theorem dpSingle_mul_dpSingle (i j : ℕ) (a b : ℤ) :
    dpSingle i a * dpSingle j b = dpSingle (i + j) (a * b * ((i + j).choose i : ℤ)) := by
  have hm : (Finsupp.equivFunOnFinite.symm fun p : Fin 2 × Fin 1 ↦
      ![Finsupp.single (0 : Fin 1) i, Finsupp.single 0 j] p.1 p.2) =
      Finsupp.single (0, 0) i + Finsupp.single (1, 0) j := by
    ext ⟨x, y⟩
    fin_cases x <;> fin_cases y <;> simp
  show (Finsupp.sum (Finsupp.single (Finsupp.single (0 : Fin 1) i) a) fun d a' ↦
      Finsupp.sum (Finsupp.single (Finsupp.single (0 : Fin 1) j) b) fun e b' ↦
        ((a' * b') • coeffSubstDual (additive ℤ 1).toFun _
          (Finsupp.equivFunOnFinite.symm fun p ↦ ![d, e] p.1 p.2) : (Fin 1 →₀ ℕ) →₀ ℤ)) =
    Finsupp.single (Finsupp.single 0 (i + j)) (a * b * ((i + j).choose i : ℤ))
  rw [Finsupp.sum_single_index (by simp [Finsupp.sum]), Finsupp.sum_single_index (by simp), hm]
  ext k
  obtain ⟨N, rfl⟩ : ∃ N, Finsupp.single 0 N = k :=
    ⟨k 0, Finsupp.ext fun x ↦ by rw [Subsingleton.elim x 0, Finsupp.single_eq_same]⟩
  rw [Finsupp.smul_apply, coeffSubstDual, Finsupp.ofSupportFinite_coe,
    Finsupp.prod_single_index (h := fun i e ↦ (additive ℤ 1).toFun i ^ e) (pow_zero _)]
  erw [coeff_X_add_X_pow]
  simp only [Finsupp.single_apply]
  by_cases h : i + j = N
  · subst h
    simp
  · rw [if_neg h, if_neg fun h' ↦ h (by simpa using congrArg (· 0) h'), smul_zero]

/-- `u (v + w) = u v + u w` in `U(Ĝ_a)`. -/
theorem dp_mul_add (u v w : (additive ℤ 1).CovariantBialgebra) : u * (v + w) = u * v + u * w :=
  sum_sum_add_right _ u v w

/-- `(u + v) w = u w + v w` in `U(Ĝ_a)`. -/
theorem dp_add_mul (u v w : (additive ℤ 1).CovariantBialgebra) : (u + v) * w = u * w + v * w :=
  sum_sum_add_left _ u v w

/-- The linear map `ℤ[x] → U(Ĝ_a)`, `xᵏ ↦ k! Z_k`. -/
def dpMap : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) (Polynomial ℤ) (additive ℤ 1).CovariantBialgebra _ _
    Polynomial.module CovariantBialgebra.instModule :=
  Polynomial.lsum fun k ↦ LinearMap.toSpanSingleton ℤ _ (dpSingle k k.factorial)

/-- `dpMap (a xᵏ) = a k! Z_k`. -/
theorem dpMap_monomial (k : ℕ) (a : ℤ) :
    dpMap (Polynomial.monomial k a) = dpSingle k (a * k.factorial) := by
  rw [dpMap, Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (zero_smul ℤ _)]
  exact Finsupp.smul_single _ _ _

/-- `dpMap` is multiplicative. -/
theorem dpMap_mul (p q : Polynomial ℤ) : dpMap (p * q) = dpMap p * dpMap q := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => rw [add_mul, map_add, map_add, hp, hp', dp_add_mul]
  | monomial n a =>
    induction q using Polynomial.induction_on' with
    | add q q' hq hq' => rw [mul_add, map_add, map_add, hq, hq', dp_mul_add]
    | monomial m b =>
      rw [Polynomial.monomial_mul_monomial, dpMap_monomial, dpMap_monomial, dpMap_monomial,
        dpSingle_mul_dpSingle, ← Nat.add_choose_mul_factorial_mul_factorial n m,
        Nat.choose_symm_add]
      push_cast
      ring_nf

end PhiGaPrep

open PhiGaPrep in
/-- The induced homomorphism `φ : UL(Ĝ_a) → U(Ĝ_a)` of (36.2.4) for the one-dimensional additive
formal group law `Ĝ_a(X, Y) = X + Y` over `ℤ`, its Lie algebra the abelian Lie algebra `ℤ` with
basis `1`: `UL = ℤ[x]` and `φ(xᵏ) = Z₁ᵏ = k! Z_k` into the divided power algebra `U(Ĝ_a)`.
Non-degenerate: `n = 1`, the ring `ℤ` is nonzero, and `φ(x²) = 2 Z₂ ≠ 0` (`phiGa_prepWitness_pow`).
See more: Hazewinkel, Formal Groups and Applications, (36.2.4)-(36.2.5), p. 483.
Catalogue: ht-con-induced-homomorphism-from-the-universal-enveloping-algebra-o. -/
def phiGa_prepWitness :
    EnvelopingHom (additive ℤ 1) ℤ (Module.Basis.singleton (Fin 1) ℤ) where
  toLinearMap := dpMap ∘ₗ
    (UniversalEnvelopingAlgebra.lift ℤ (UniversalEnvelopingAlgebra.polyLieHom ℤ)).toLinearMap
  map_one' := by
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, ← Polynomial.monomial_zero_one,
      dpMap_monomial, Nat.factorial_zero, Nat.cast_one, mul_one]
    show Finsupp.single (Finsupp.single 0 0) 1 = Finsupp.single 0 1
    rw [Finsupp.single_zero]
  map_mul' u v := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
    exact dpMap_mul _ _
  map_ι' x := by
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.polyLieHom_apply, ← pow_one (Polynomial.X : Polynomial ℤ),
      Polynomial.smul_X_eq_monomial, dpMap_monomial,
      ofLieAlgebra, Fintype.linearCombination_apply, Fin.sum_univ_one]
    simp only [Module.Basis.equivFun_apply, Module.Basis.singleton_repr, Nat.factorial_one,
      Nat.cast_one, mul_one]
    exact (Finsupp.smul_single_one _ x).symm

open PhiGaPrep in
/-- Non-degeneracy of the witness: `φ(xᵏ) = k! Z_k` (so `φ(x²) = 2 Z₂ ≠ 0`).
Catalogue: ht-con-induced-homomorphism-from-the-universal-enveloping-algebra-o. -/
theorem phiGa_prepWitness_pow (k : ℕ) :
    phiGa_prepWitness.toLinearMap (UniversalEnvelopingAlgebra.ι ℤ (1 : ℤ) ^ k) =
      (k.factorial : ℤ) • dualMonomial (F := additive ℤ 1) (Finsupp.single 0 k) := by
  simp only [phiGa_prepWitness, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_pow,
    UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.polyLieHom_apply, one_smul,
    Polynomial.X_pow_eq_monomial, dpMap_monomial, one_mul]
  exact (Finsupp.smul_single_one _ _).symm

end MvFormalGroup.CovariantBialgebra
