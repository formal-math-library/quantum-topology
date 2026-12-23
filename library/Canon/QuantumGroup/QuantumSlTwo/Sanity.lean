/-
Tests of the quantum group of `sl₂` given by generators and relations.
-/
import Canon.QuantumGroup.QuantumSlTwo
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.Presentation
import Canon.Models.QuantumSl2.Bridge
import Canon.Models.QuantumSl2.SmallCentral
import Canon.Models.QuantumSl2.SmallRep
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests of `QuantumGroup.QuantumSlTwo`

The relations and the universal property; the basis of ordered monomials `F^a K^n E^c`; the
two-dimensional representation; the Hopf algebra structure with its antipode; the central
elements at a root of unity and their absence at a generic parameter; the degenerate parameters
`1` and `-1`; and the comparison with `QuantumGroup.Uqsl2`.
-/

namespace QuantumGroup.QuantumSlTwoSanity

noncomputable section

open QuantumSlTwo TensorProduct

universe u

variable {k : Type u} [Field k] (q : kˣ)

/-! ### The relations -/

/-- `K⁻¹` is a two-sided inverse of `K`. -/
theorem K_mul_Kinv_and_Kinv_mul_K : K q * Kinv q = 1 ∧ Kinv q * K q = 1 :=
  ⟨K_mul_Kinv q, Kinv_mul_K q⟩

/-- `K` is invertible. -/
theorem isUnit_K : IsUnit (K q) :=
  ⟨⟨K q, Kinv q, K_mul_Kinv q, Kinv_mul_K q⟩, rfl⟩

/-- `K E K⁻¹ = q² E` and `K F K⁻¹ = q⁻² F`. -/
theorem conj_E_and_conj_F :
    K q * E q * Kinv q = (q : k) ^ 2 • E q ∧ K q * F q * Kinv q = ((q : k) ^ 2)⁻¹ • F q := by
  refine ⟨K_mul_E_mul_Kinv q, ?_⟩
  rw [K_mul_F_mul_Kinv, zpow_neg, zpow_ofNat]

/-- For `q` other than `1` and `-1`: `(q - q⁻¹) (E F - F E) = K - K⁻¹`. -/
theorem sub_inv_smul_commutator_eq (h₁ : q ≠ 1) (h₂ : q ≠ -1) :
    ((q : k) - (q : k)⁻¹) • (E q * F q - F q * E q) = K q - Kinv q :=
  sub_inv_smul_commutator h₁ h₂

/-! ### The universal property -/

/-- The algebra is presented by the four generators and the five relations: a quadruple of
elements of a `k`-algebra that satisfies the relations is the image of the generators under
exactly one algebra map. -/
theorem existsUnique_algHom {A : Type u} [Ring A] [Algebra k A] (e f κ κ' : A)
    (h₁ : κ * κ' = 1) (h₂ : κ' * κ = 1) (h₃ : κ * e * κ' = (q : k) ^ 2 • e)
    (h₄ : κ * f * κ' = ((q : k) ^ 2)⁻¹ • f)
    (h₅ : e * f - f * e = ((q : k) - (q : k)⁻¹)⁻¹ • (κ - κ')) :
    ∃! φ : QuantumSlTwo q →ₐ[k] A, φ (E q) = e ∧ φ (F q) = f ∧ φ (K q) = κ ∧ φ (Kinv q) = κ' := by
  have h₄' : κ * f * κ' = (q : k) ^ (-2 : ℤ) • f := by
    rw [h₄, zpow_neg, zpow_ofNat]
  refine ⟨lift q e f κ κ' h₁ h₂ h₃ h₄' h₅, ⟨lift_E .., lift_F .., lift_K .., lift_Kinv ..⟩, ?_⟩
  rintro φ ⟨hE, hF, hK, -⟩
  exact algHom_ext (by rw [hE, lift_E]) (by rw [hF, lift_F]) (by rw [hK, lift_K])

/-- The four generators generate the algebra. -/
theorem adjoin_generators_eq_top :
    Algebra.adjoin k {E q, F q, K q, Kinv q} = (⊤ : Subalgebra k (QuantumSlTwo q)) :=
  adjoin_eq_top q

/-! ### The model

The algebra is compared with the model `UqSl2.U q`, whose relations carry no inverses. -/

variable {q}

theorem sq_ne_one (h₁ : q ≠ 1) (h₂ : q ≠ -1) : (q : k) ^ 2 ≠ 1 := by
  intro h
  have h' : ((q : k) - 1) * ((q : k) + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h' with h | h
  · exact h₁ (Units.ext (by simpa using sub_eq_zero.mp h))
  · exact h₂ (Units.ext (by simpa using eq_neg_of_add_eq_zero_left h))

/-- The map to the model. -/
def toModel (h₁ : q ≠ 1) (h₂ : q ≠ -1) : QuantumSlTwo q →ₐ[k] UqSl2.U q :=
  lift q (UqSl2.gen .E) (UqSl2.gen .F) (UqSl2.gen .K) (UqSl2.gen .Kinv) UqSl2.K_mul_Kinv
    UqSl2.Kinv_mul_K
    (by
      rw [UqSl2.K_mul_E, smul_mul_assoc, mul_assoc, UqSl2.K_mul_Kinv, mul_one,
        Units.val_pow_eq_pow_val])
    (by
      rw [UqSl2.K_mul_F, smul_mul_assoc, mul_assoc, UqSl2.K_mul_Kinv, mul_one,
        Units.val_zpow_eq_zpow_val])
    (by
      have h := UqSl2.E_F_comm (q := q)
      rw [Units.val_inv_eq_inv_val] at h
      rw [← h, smul_smul, inv_mul_cancel₀ (sub_inv_ne_zero h₁ h₂), one_smul])

/-- The images of the letters under the map from the model. -/
def ofModelFun (q : kˣ) : UqSl2.Gen → QuantumSlTwo q
  | .E => E q
  | .F => F q
  | .K => K q
  | .Kinv => Kinv q

/-- The map from the model. -/
def ofModel (h₁ : q ≠ 1) (h₂ : q ≠ -1) : UqSl2.U q →ₐ[k] QuantumSlTwo q :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (ofModelFun q), fun x y h => by
    cases h with
    | K_Kinv => simpa [ofModelFun] using K_mul_Kinv q
    | Kinv_K => simpa [ofModelFun] using Kinv_mul_K q
    | K_E => simpa [ofModelFun] using K_mul_E q
    | K_F =>
      have h := K_mul_F q
      simpa [ofModelFun] using h
    | E_F =>
      have h := sub_inv_smul_commutator h₁ h₂
      simpa [ofModelFun] using h⟩

theorem ofModel_gen (h₁ : q ≠ 1) (h₂ : q ≠ -1) (g : UqSl2.Gen) :
    ofModel h₁ h₂ (UqSl2.gen g) = ofModelFun q g := by
  simp [ofModel]

/-- The isomorphism with the model. -/
def equivModel (h₁ : q ≠ 1) (h₂ : q ≠ -1) : QuantumSlTwo q ≃ₐ[k] UqSl2.U q :=
  AlgEquiv.ofAlgHom (toModel h₁ h₂) (ofModel h₁ h₂)
    (UqSl2.algHom_ext fun g => by cases g <;> simp [ofModel_gen, ofModelFun, toModel])
    (algHom_ext (by simp [ofModel_gen, ofModelFun, toModel])
      (by simp [ofModel_gen, ofModelFun, toModel]) (by simp [ofModel_gen, ofModelFun, toModel]))

@[simp]
theorem equivModel_E (h₁ : q ≠ 1) (h₂ : q ≠ -1) : equivModel h₁ h₂ (E q) = UqSl2.gen .E :=
  lift_E ..

@[simp]
theorem equivModel_F (h₁ : q ≠ 1) (h₂ : q ≠ -1) : equivModel h₁ h₂ (F q) = UqSl2.gen .F :=
  lift_F ..

@[simp]
theorem equivModel_K (h₁ : q ≠ 1) (h₂ : q ≠ -1) : equivModel h₁ h₂ (K q) = UqSl2.gen .K :=
  lift_K ..

@[simp]
theorem equivModel_Kinv (h₁ : q ≠ 1) (h₂ : q ≠ -1) :
    equivModel h₁ h₂ (Kinv q) = UqSl2.gen .Kinv :=
  lift_Kinv ..

@[simp]
theorem equivModel_symm_gen (h₁ : q ≠ 1) (h₂ : q ≠ -1) (g : UqSl2.Gen) :
    (equivModel h₁ h₂).symm (UqSl2.gen g) = ofModelFun q g :=
  ofModel_gen h₁ h₂ g

/-! ### The basis of ordered monomials -/

variable (q) in
/-- `K` as a unit of the algebra, with inverse `K⁻¹`. -/
def Kunit : (QuantumSlTwo q)ˣ :=
  ⟨K q, Kinv q, K_mul_Kinv q, Kinv_mul_K q⟩

/-- Poincaré–Birkhoff–Witt: for `q` other than `1` and `-1` the ordered monomials `F^a K^n E^c`,
with `a`, `c` natural numbers and `n` an integer, form a basis of the algebra over `k`. -/
theorem exists_basis_monomials (h₁ : q ≠ 1) (h₂ : q ≠ -1) :
    ∃ b : Module.Basis (ℕ × ℤ × ℕ) k (QuantumSlTwo q), ∀ (a : ℕ) (n : ℤ) (c : ℕ),
      b (a, n, c) = F q ^ a * ((Kunit q ^ n : (QuantumSlTwo q)ˣ) : QuantumSlTwo q) * E q ^ c := by
  refine ⟨(UqSl2.pbwBasis (sq_ne_one h₁ h₂)).map (equivModel h₁ h₂).symm.toLinearEquiv,
    fun a n c => ?_⟩
  have hK : Units.map ((equivModel h₁ h₂).symm : UqSl2.U q →* QuantumSlTwo q) UqSl2.Kunit =
      Kunit q :=
    Units.ext (equivModel_symm_gen h₁ h₂ .K)
  have hKn : (equivModel h₁ h₂).symm ((UqSl2.Kunit ^ n : (UqSl2.U q)ˣ) : UqSl2.U q) =
      ((Kunit q ^ n : (QuantumSlTwo q)ˣ) : QuantumSlTwo q) := by
    rw [← hK, ← map_zpow]
    rfl
  rw [Module.Basis.map_apply, UqSl2.pbwBasis_apply]
  change (equivModel h₁ h₂).symm (UqSl2.gen .F ^ a * _ * UqSl2.gen .E ^ c) = _
  rw [map_mul, map_mul, map_pow, map_pow, hKn, equivModel_symm_gen, equivModel_symm_gen]
  rfl

/-- The powers of `E` and of `F` are not zero. -/
theorem E_pow_ne_zero_and_F_pow_ne_zero (h₁ : q ≠ 1) (h₂ : q ≠ -1) (n : ℕ) :
    E q ^ n ≠ 0 ∧ F q ^ n ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_basis_monomials h₁ h₂
  have hE := b.ne_zero (0, 0, n)
  have hF := b.ne_zero (n, 0, 0)
  rw [hb] at hE hF
  exact ⟨by simpa using hE, by simpa using hF⟩

/-- The algebra is not finite-dimensional. -/
theorem not_moduleFinite (h₁ : q ≠ 1) (h₂ : q ≠ -1) : ¬ Module.Finite k (QuantumSlTwo q) := by
  intro h
  obtain ⟨b, -⟩ := exists_basis_monomials h₁ h₂
  have : Finite (ℕ × ℤ × ℕ) := Module.Finite.finite_basis b
  exact _root_.not_finite (ℕ × ℤ × ℕ)

/-! ### The two-dimensional representation -/

/-- The algebra acts on `k²` with `E` and `F` the elementary nilpotent matrices and `K` diagonal
with entries `q`, `q⁻¹`. -/
theorem exists_standardRep (h₁ : q ≠ 1) (h₂ : q ≠ -1) :
    ∃ ρ : QuantumSlTwo q →ₐ[k] Matrix (Fin 2) (Fin 2) k,
      ρ (E q) = !![0, 1; 0, 0] ∧ ρ (F q) = !![0, 0; 1, 0] ∧
        ρ (K q) = !![(q : k), 0; 0, (q : k)⁻¹] ∧ ρ (Kinv q) = !![(q : k)⁻¹, 0; 0, (q : k)] := by
  refine ⟨(UqSl2.natRep q).comp (equivModel h₁ h₂ : QuantumSlTwo q →ₐ[k] UqSl2.U q), ?_, ?_, ?_, ?_⟩
  all_goals
    simp [UqSl2.natRep_gen, UqSl2.natGen]

/-- `E` and `F` do not commute: the algebra is not commutative. -/
theorem E_mul_F_ne_F_mul_E (h₁ : q ≠ 1) (h₂ : q ≠ -1) : E q * F q ≠ F q * E q := by
  obtain ⟨ρ, hE, hF, -, -⟩ := exists_standardRep h₁ h₂
  intro h
  have h' := congrArg (fun x => ρ x 0 0) h
  simp [hE, hF] at h'

/-! ### The degenerate parameters -/

/-- At `q = 1` and `q = -1`, which the source excludes, the generators `E` and `F` commute. -/
theorem E_mul_F_eq_F_mul_E_of_eq_one_or_eq_neg_one (h : q = 1 ∨ q = -1) :
    E q * F q = F q * E q := by
  have h0 : (q : k) - (q : k)⁻¹ = 0 := by
    rcases h with rfl | rfl <;> simp
  have h' := E_mul_F_sub_F_mul_E q
  rw [h0, inv_zero, zero_smul] at h'
  exact sub_eq_zero.mp h'

/-- At `q = 1` and `q = -1` the algebra of the definition is commutative, unlike the quantum
group at any other parameter. -/
theorem mul_comm_of_eq_one_or_eq_neg_one (h : q = 1 ∨ q = -1) (x y : QuantumSlTwo q) :
    x * y = y * x := by
  have hq : (q : k) ^ 2 = 1 := by
    rcases h with rfl | rfl <;> simp
  have hq' : (q : k) ^ (-2 : ℤ) = 1 := by
    rw [zpow_neg, zpow_ofNat, hq, inv_one]
  have hKE : Commute (K q) (E q) := by
    have h' := K_mul_E q
    rwa [hq, one_smul] at h'
  have hKF : Commute (K q) (F q) := by
    have h' := K_mul_F q
    rwa [hq', one_smul] at h'
  have hEF : Commute (E q) (F q) := E_mul_F_eq_F_mul_E_of_eq_one_or_eq_neg_one h
  have hE : ∀ z, Commute (E q) z :=
    commute_of_generators q (Commute.refl _) hEF hKE.symm
  have hF : ∀ z, Commute (F q) z :=
    commute_of_generators q hEF.symm (Commute.refl _) hKF.symm
  have hK : ∀ z, Commute (K q) z :=
    commute_of_generators q hKE hKF (Commute.refl _)
  exact commute_of_generators q (hE x).symm (hF x).symm (hK x).symm y

/-! ### The Hopf algebra structure -/

/-- The Hopf algebra structure of the quantum group, carried over from the model. -/
abbrev hopfAlgebra (h₁ : q ≠ 1) (h₂ : q ≠ -1) : HopfAlgebra k (QuantumSlTwo q) :=
  UqSl2.HopfTransport.transportHopfAlgebra (equivModel h₁ h₂).symm

/-- The Hopf algebra structure is one on the algebra itself: its multiplication, unit and scalars
are those of the quantum group. -/
theorem hopfAlgebra_toAlgebra (h₁ : q ≠ 1) (h₂ : q ≠ -1) :
    (hopfAlgebra h₁ h₂).toBialgebra.toAlgebra = instAlgebraQuantumSlTwo q :=
  rfl

/-- The comultiplication: `Δ K = K ⊗ K`, `Δ E = E ⊗ K + 1 ⊗ E`, `Δ F = F ⊗ 1 + K⁻¹ ⊗ F`. -/
theorem comul_generators (h₁ : q ≠ 1) (h₂ : q ≠ -1) :
    letI := hopfAlgebra h₁ h₂
    Coalgebra.comul (R := k) (K q) = K q ⊗ₜ[k] K q ∧
      Coalgebra.comul (R := k) (E q) = E q ⊗ₜ[k] K q + 1 ⊗ₜ[k] E q ∧
      Coalgebra.comul (R := k) (F q) = F q ⊗ₜ[k] 1 + Kinv q ⊗ₜ[k] F q := by
  let _ := hopfAlgebra h₁ h₂
  have h := fun g => UqSl2.HopfTransport.transport_comul_apply (equivModel h₁ h₂).symm
    (UqSl2.gen g)
  refine ⟨?_, ?_, ?_⟩
  · simpa [UqSl2.comul_gen, UqSl2.comulGen, ofModelFun] using h .K
  · simpa [UqSl2.comul_gen, UqSl2.comulGen, ofModelFun] using h .E
  · simpa [UqSl2.comul_gen, UqSl2.comulGen, ofModelFun] using h .F

/-- The counit: `ε K = 1`, `ε E = 0`, `ε F = 0`. -/
theorem counit_generators (h₁ : q ≠ 1) (h₂ : q ≠ -1) :
    letI := hopfAlgebra h₁ h₂
    Coalgebra.counit (R := k) (K q) = 1 ∧ Coalgebra.counit (R := k) (E q) = 0 ∧
      Coalgebra.counit (R := k) (F q) = 0 := by
  let _ := hopfAlgebra h₁ h₂
  have h := fun g => UqSl2.HopfTransport.transport_counit_apply (equivModel h₁ h₂).symm
    (UqSl2.gen g)
  refine ⟨?_, ?_, ?_⟩
  · simpa [UqSl2.counit_gen, UqSl2.counitGen, ofModelFun] using h .K
  · simpa [UqSl2.counit_gen, UqSl2.counitGen, ofModelFun] using h .E
  · simpa [UqSl2.counit_gen, UqSl2.counitGen, ofModelFun] using h .F

/-- The antipode: `S K = K⁻¹`, `S E = -E K⁻¹`, `S F = -K F`. -/
theorem antipode_generators (h₁ : q ≠ 1) (h₂ : q ≠ -1) :
    letI := hopfAlgebra h₁ h₂
    HopfAlgebra.antipode k (K q) = Kinv q ∧ HopfAlgebra.antipode k (E q) = -(E q * Kinv q) ∧
      HopfAlgebra.antipode k (F q) = -(K q * F q) := by
  let _ := hopfAlgebra h₁ h₂
  have h := fun g => UqSl2.HopfTransport.transport_antipode_apply (equivModel h₁ h₂).symm
    (UqSl2.gen g)
  refine ⟨?_, ?_, ?_⟩
  · simpa [UqSl2.antipode_gen, UqSl2.antipodeGen, ofModelFun] using h .K
  · simpa [UqSl2.antipode_gen, UqSl2.antipodeGen, ofModelFun] using h .E
  · simpa [UqSl2.antipode_gen, UqSl2.antipodeGen, ofModelFun] using h .F

/-- Theorem 5.6.2 of the source, existence: there are algebra maps `Δ` and `ε` and a linear map
`S` with the stated values on the generators that satisfy the axioms of a Hopf algebra, that is
coassociativity, the two counit laws and the two antipode laws. -/
theorem exists_hopf_structure (h₁ : q ≠ 1) (h₂ : q ≠ -1) :
    ∃ (Δ : QuantumSlTwo q →ₐ[k] QuantumSlTwo q ⊗[k] QuantumSlTwo q) (ε : QuantumSlTwo q →ₐ[k] k)
      (S : QuantumSlTwo q →ₗ[k] QuantumSlTwo q),
      (Δ (K q) = K q ⊗ₜ[k] K q ∧ Δ (E q) = E q ⊗ₜ[k] K q + 1 ⊗ₜ[k] E q ∧
        Δ (F q) = F q ⊗ₜ[k] 1 + Kinv q ⊗ₜ[k] F q) ∧
      (ε (K q) = 1 ∧ ε (E q) = 0 ∧ ε (F q) = 0) ∧
      (S (K q) = Kinv q ∧ S (E q) = -(E q * Kinv q) ∧ S (F q) = -(K q * F q)) ∧
      ((TensorProduct.assoc k (QuantumSlTwo q) (QuantumSlTwo q) (QuantumSlTwo q)).toLinearMap ∘ₗ
          Δ.toLinearMap.rTensor _ ∘ₗ Δ.toLinearMap =
        Δ.toLinearMap.lTensor _ ∘ₗ Δ.toLinearMap) ∧
      ε.toLinearMap.rTensor _ ∘ₗ Δ.toLinearMap = TensorProduct.mk k _ _ 1 ∧
      ε.toLinearMap.lTensor _ ∘ₗ Δ.toLinearMap = (TensorProduct.mk k _ _).flip 1 ∧
      LinearMap.mul' k _ ∘ₗ S.rTensor _ ∘ₗ Δ.toLinearMap =
        Algebra.linearMap k _ ∘ₗ ε.toLinearMap ∧
      LinearMap.mul' k _ ∘ₗ S.lTensor _ ∘ₗ Δ.toLinearMap =
        Algebra.linearMap k _ ∘ₗ ε.toLinearMap := by
  let _ := hopfAlgebra h₁ h₂
  exact ⟨Bialgebra.comulAlgHom k _, Bialgebra.counitAlgHom k _, HopfAlgebra.antipode k,
    comul_generators h₁ h₂, counit_generators h₁ h₂, antipode_generators h₁ h₂,
    Coalgebra.coassoc, Coalgebra.rTensor_counit_comp_comul, Coalgebra.lTensor_counit_comp_comul,
    HopfAlgebra.mul_antipode_rTensor_comul, HopfAlgebra.mul_antipode_lTensor_comul⟩

variable (q) in
/-- Theorem 5.6.2 of the source, the antipode: whenever algebra maps `Δ`, `ε` and a linear map
`S` satisfy a counit law and an antipode law and `Δ` has the stated values on the generators,
`S K = K⁻¹`, `S E = -E K⁻¹` and `S F = -K F`. -/
theorem antipode_generators_of_comul
    (Δ : QuantumSlTwo q →ₐ[k] QuantumSlTwo q ⊗[k] QuantumSlTwo q) (ε : QuantumSlTwo q →ₐ[k] k)
    (S : QuantumSlTwo q →ₗ[k] QuantumSlTwo q) (hK : Δ (K q) = K q ⊗ₜ[k] K q)
    (hE : Δ (E q) = E q ⊗ₜ[k] K q + 1 ⊗ₜ[k] E q)
    (hF : Δ (F q) = F q ⊗ₜ[k] 1 + Kinv q ⊗ₜ[k] F q)
    (hε : ε.toLinearMap.rTensor _ ∘ₗ Δ.toLinearMap = TensorProduct.mk k _ _ 1)
    (hS : LinearMap.mul' k _ ∘ₗ S.rTensor _ ∘ₗ Δ.toLinearMap =
      Algebra.linearMap k _ ∘ₗ ε.toLinearMap) :
    S (K q) = Kinv q ∧ S (E q) = -(E q * Kinv q) ∧ S (F q) = -(K q * F q) := by
  have key₁ : ∀ x, TensorProduct.lid k _ (ε.toLinearMap.rTensor _ (Δ x)) = x := fun x => by
    have h := congrArg (TensorProduct.lid k (QuantumSlTwo q)) (LinearMap.congr_fun hε x)
    simpa using h
  have key₂ : ∀ x, LinearMap.mul' k _ (S.rTensor _ (Δ x)) = ε x • (1 : QuantumSlTwo q) :=
    fun x => by
      have h := LinearMap.congr_fun hS x
      simpa [Algebra.algebraMap_eq_smul_one] using h
  -- the values of `Δ` on `1` and on `K⁻¹`
  have hΔ1 : Δ 1 = (1 : QuantumSlTwo q) ⊗ₜ[k] (1 : QuantumSlTwo q) := by
    rw [map_one, Algebra.TensorProduct.one_def]
  have hΔKinv : Δ (Kinv q) = Kinv q ⊗ₜ[k] Kinv q := by
    have h1 : Δ (K q) * Δ (Kinv q) = 1 := by rw [← map_mul, K_mul_Kinv, map_one]
    have h2 : (Kinv q ⊗ₜ[k] Kinv q) * Δ (K q) = 1 := by
      rw [hK, Algebra.TensorProduct.tmul_mul_tmul, Kinv_mul_K, Algebra.TensorProduct.one_def]
    exact (left_inv_eq_right_inv h2 h1).symm
  -- the counit on `K`, `K⁻¹`, `E`, `F`
  have cK : ε (K q) • (1 : QuantumSlTwo q) = 1 := by
    have h := key₁ (K q)
    rw [hK] at h
    have h' : ε (K q) • K q = K q := by simpa using h
    calc ε (K q) • (1 : QuantumSlTwo q) = (ε (K q) • K q) * Kinv q := by
          rw [smul_mul_assoc, K_mul_Kinv]
      _ = 1 := by rw [h', K_mul_Kinv]
  have cKinv : ε (Kinv q) • (1 : QuantumSlTwo q) = 1 := by
    have h := key₁ (Kinv q)
    rw [hΔKinv] at h
    have h' : ε (Kinv q) • Kinv q = Kinv q := by simpa using h
    calc ε (Kinv q) • (1 : QuantumSlTwo q) = (ε (Kinv q) • Kinv q) * K q := by
          rw [smul_mul_assoc, Kinv_mul_K]
      _ = 1 := by rw [h', Kinv_mul_K]
  have cE : ε (E q) • (1 : QuantumSlTwo q) = 0 := by
    have h := key₁ (E q)
    rw [hE] at h
    have h' : ε (E q) • K q = 0 := by simpa using h
    calc ε (E q) • (1 : QuantumSlTwo q) = (ε (E q) • K q) * Kinv q := by
          rw [smul_mul_assoc, K_mul_Kinv]
      _ = 0 := by rw [h', zero_mul]
  have cF : ε (F q) • (1 : QuantumSlTwo q) = 0 := by
    have h := key₁ (F q)
    rw [hF] at h
    have h' : ε (F q) • (1 : QuantumSlTwo q) + ε (Kinv q) • F q = F q := by simpa using h
    have h'' : ε (Kinv q) • F q = F q := by
      calc ε (Kinv q) • F q = (ε (Kinv q) • (1 : QuantumSlTwo q)) * F q := by
            rw [smul_mul_assoc, one_mul]
        _ = F q := by rw [cKinv, one_mul]
    rw [h''] at h'
    exact add_eq_right.mp h'
  -- the antipode
  have sOne : S 1 = 1 := by
    have h := key₂ 1
    rw [hΔ1] at h
    simpa using h
  have sK : S (K q) = Kinv q := by
    have h := key₂ (K q)
    rw [hK, cK] at h
    have h' : S (K q) * K q = 1 := by simpa using h
    calc S (K q) = S (K q) * K q * Kinv q := by rw [mul_assoc, K_mul_Kinv, mul_one]
      _ = Kinv q := by rw [h', one_mul]
  have sKinv : S (Kinv q) = K q := by
    have h := key₂ (Kinv q)
    rw [hΔKinv, cKinv] at h
    have h' : S (Kinv q) * Kinv q = 1 := by simpa using h
    calc S (Kinv q) = S (Kinv q) * Kinv q * K q := by rw [mul_assoc, Kinv_mul_K, mul_one]
      _ = K q := by rw [h', one_mul]
  refine ⟨sK, ?_, ?_⟩
  · have h := key₂ (E q)
    rw [hE, cE] at h
    have h' : S (E q) * K q + E q = 0 := by simpa [sOne] using h
    calc S (E q) = S (E q) * K q * Kinv q := by rw [mul_assoc, K_mul_Kinv, mul_one]
      _ = -(E q * Kinv q) := by rw [eq_neg_of_add_eq_zero_left h', neg_mul]
  · have h := key₂ (F q)
    rw [hF, cF] at h
    have h' : S (F q) + K q * F q = 0 := by simpa [sKinv] using h
    exact eq_neg_of_add_eq_zero_left h'

/-! ### Roots of unity and generic parameters -/

theorem ne_one_and_ne_neg_one_of_orderOf {ℓ : ℕ} (hℓ : orderOf q = ℓ) (h3 : 3 ≤ ℓ) :
    q ≠ 1 ∧ q ≠ -1 := by
  constructor
  · rintro rfl
    rw [orderOf_one] at hℓ
    omega
  · rintro rfl
    have h := Nat.le_of_dvd (by norm_num)
      (orderOf_dvd_of_pow_eq_one (neg_one_sq : (-1 : kˣ) ^ 2 = 1))
    omega

/-- At a root of unity of odd order `ℓ ≥ 3` the elements `E^ℓ`, `F^ℓ` and `K^ℓ` are central, and
`E^ℓ`, `F^ℓ` are not zero. -/
theorem commute_pow_of_orderOf {ℓ : ℕ} (hℓ : orderOf q = ℓ) (hodd : Odd ℓ) (h3 : 3 ≤ ℓ) :
    (∀ x, Commute (E q ^ ℓ) x) ∧ (∀ x, Commute (F q ^ ℓ) x) ∧ (∀ x, Commute (K q ^ ℓ) x) ∧
      E q ^ ℓ ≠ 0 ∧ F q ^ ℓ ≠ 0 := by
  obtain ⟨h₁, h₂⟩ := ne_one_and_ne_neg_one_of_orderOf hℓ h3
  have := UqSl2.IsSmallRoot.of_orderOf hℓ hodd
  have h2 : 2 ≤ ℓ := by omega
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, E_pow_ne_zero_and_F_pow_ne_zero h₁ h₂ ℓ⟩
  · have h := (UqSl2.commute_E_pow (q := q) h2 (equivModel h₁ h₂ x)).map (equivModel h₁ h₂).symm
    simpa [ofModelFun] using h
  · have h := (UqSl2.commute_F_pow (q := q) h2 (equivModel h₁ h₂ x)).map (equivModel h₁ h₂).symm
    simpa [ofModelFun] using h
  · have h := (UqSl2.commute_K_pow (q := q) (ℓ := ℓ) (equivModel h₁ h₂ x)).map
      (equivModel h₁ h₂).symm
    simpa [ofModelFun] using h

/-- If `q` is not a root of unity, no positive power of `E` commutes with `K`: no power of `E`
is central. -/
theorem not_commute_E_pow_K (h : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) {n : ℕ} (hn : 0 < n) :
    ¬ Commute (E q ^ n) (K q) := by
  have h₁ : q ≠ 1 := by simpa using h 1 one_pos
  have h₂ : q ≠ -1 := by
    rintro rfl
    exact h 2 two_pos neg_one_sq
  intro hc
  have hKE : K q * E q ^ n = ((q ^ (2 * n) : kˣ) : k) • (E q ^ n * K q) := by
    have h' := congrArg (equivModel h₁ h₂).symm (UqSl2.K_mul_E_pow (q := q) n)
    simp only [map_mul, map_pow, map_smul, equivModel_symm_gen, ofModelFun] at h'
    rw [h', UqSl2.qp, ← Units.val_pow_eq_pow_val, ← pow_mul]
  rw [← hc.eq] at hKE
  have h0 : (1 - ((q ^ (2 * n) : kˣ) : k)) • (E q ^ n * K q) = 0 := by
    rw [sub_smul, one_smul, ← hKE, sub_self]
  rcases smul_eq_zero.mp h0 with h0 | h0
  · exact h (2 * n) (by omega) (Units.ext (sub_eq_zero.mp h0).symm)
  · have hE : E q ^ n = 0 := by
      calc E q ^ n = E q ^ n * K q * Kinv q := by rw [mul_assoc, K_mul_Kinv, mul_one]
        _ = 0 := by rw [h0, zero_mul]
    exact (E_pow_ne_zero_and_F_pow_ne_zero h₁ h₂ n).1 hE

/-- The unit `2` of `ℚ` is not a root of unity. -/
theorem two_pow_ne_one (n : ℕ) (hn : 0 < n) : (Units.mk0 (2 : ℚ) two_ne_zero) ^ n ≠ 1 := by
  intro h
  have h' : (2 : ℚ) ^ n = 1 := by simpa using congrArg Units.val h
  exact (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hn.ne').ne' h'

/-- An example at a generic parameter: in `U_q(sl₂)` over `ℚ` at `q = 2`, no positive power of
`E` commutes with `K`. -/
theorem not_commute_E_pow_K_two {n : ℕ} (hn : 0 < n) :
    ¬ Commute (E (Units.mk0 (2 : ℚ) two_ne_zero) ^ n) (K (Units.mk0 (2 : ℚ) two_ne_zero)) :=
  not_commute_E_pow_K two_pow_ne_one hn

/-- A primitive cube root of unity of `ℂ`, as a unit. -/
def cubeRoot : ℂˣ :=
  ((Complex.isPrimitiveRoot_exp 3 (by norm_num)).isUnit (by norm_num)).unit

/-- The unit `cubeRoot` of `ℂ` has order `3`. -/
theorem orderOf_cubeRoot : orderOf cubeRoot = 3 := by
  rw [← orderOf_units]
  exact ((Complex.isPrimitiveRoot_exp 3 (by norm_num)).eq_orderOf).symm

/-- An example at a root of unity: in `U_q(sl₂)` over `ℂ` at a primitive cube root of unity, the
cube of `E` is central and is not zero. -/
theorem commute_E_pow_three_cubeRoot :
    (∀ x, Commute (E cubeRoot ^ 3) x) ∧ E cubeRoot ^ 3 ≠ 0 := by
  obtain ⟨hE, -, -, hE0, -⟩ := commute_pow_of_orderOf orderOf_cubeRoot (by decide) le_rfl
  exact ⟨hE, hE0⟩

/-! ### Comparison with `QuantumGroup.Uqsl2` -/

/-- For `q` other than `1` and `-1` the algebra is isomorphic to `QuantumGroup.Uqsl2 q`, the rank
one case of the quantum group of a Cartan matrix, by an isomorphism that matches the
generators. -/
theorem exists_algEquiv_uqsl2 (h₁ : q ≠ 1) (h₂ : q ≠ -1) :
    ∃ e : QuantumSlTwo q ≃ₐ[k] Uqsl2 q,
      e (E q) = UqAt.gen _ 1 q (Gen.E ()) ∧ e (F q) = UqAt.gen _ 1 q (Gen.F ()) ∧
        e (K q) = UqAt.gen _ 1 q (Gen.K ()) ∧ e (Kinv q) = UqAt.gen _ 1 q (Gen.Kinv ()) := by
  refine ⟨(equivModel h₁ h₂).trans (UqSl2.equivUqsl2 q), ?_, ?_, ?_, ?_⟩
  all_goals
    simp [UqSl2.LibraryPresentation.toGen]

end

end QuantumGroup.QuantumSlTwoSanity
