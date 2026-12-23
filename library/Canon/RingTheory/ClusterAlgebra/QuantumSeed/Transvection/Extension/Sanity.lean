import Canon.RingTheory.ClusterAlgebra.QuantumSeed.Transvection.Extension
import Canon.RingTheory.ClusterAlgebra.QuantumSeed.Transvection.ExistsUnique
import Canon.RingTheory.QuantumTorus.Domain
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Notation

noncomputable section

namespace LinearMap.BilinForm.QuantumTorus

open OreLocalization
open scoped nonZeroDivisors

universe u v w

section Frac

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] (ω : Rˣ)
  (β : LinearMap.BilinForm ℤ L) [Nontrivial (QuantumTorus R ω β)]
  [NoZeroDivisors (QuantumTorus R ω β)] [OreSet (QuantumTorus R ω β)⁰]

/-- `τ_{b,ε}` on `F` extends `τ_{b,ε}` on `T`. -/
theorem transvectionFrac_num (hβ : ∀ a c, β c a = -β a c) (b : L) (ε : ℤˣ)
    (x : QuantumTorus R ω β) :
    transvectionFrac ω β hβ b ε (numeratorHom x) =
      numeratorHom (transvectionAlgEquiv ω β hβ b ε x) :=
  OreExtension.oreMap_num _ x

/-- `τ_{b,ε}(X^e) = X^{e − ε d_b(e) b}` in `F`. -/
theorem transvectionFrac_monomial (hβ : ∀ a c, β c a = -β a c) (b e : L) (ε : ℤˣ) :
    transvectionFrac ω β hβ b ε (numeratorHom (monomial R ω β e)) =
      numeratorHom (monomial R ω β (e - ((ε : ℤ) * β.pairingDegree b e) • b)) := by
  rw [transvectionFrac_num, transvectionAlgEquiv_monomial]

/-- `τ_{b,ε}` on a left fraction: `s⁻¹ r ↦ τ_{b,ε}(s)⁻¹ τ_{b,ε}(r)`. -/
theorem transvectionFrac_frac (hβ : ∀ a c, β c a = -β a c) (b : L) (ε : ℤˣ)
    (r : QuantumTorus R ω β) (s : (QuantumTorus R ω β)⁰) :
    transvectionFrac ω β hβ b ε (r /ₒ s) =
      (numeratorHom (transvectionAlgEquiv ω β hβ b ε s))⁻¹ *
        numeratorHom (transvectionAlgEquiv ω β hβ b ε r) :=
  OreExtension.oreMap_frac _ r s

/-- `τ_{b,ε} ∘ τ_{b,−ε}` is the identity of `F`. -/
theorem transvectionFrac_neg_apply (hβ : ∀ a c, β c a = -β a c) (b : L) (ε : ℤˣ)
    (x : OreLocalization (QuantumTorus R ω β)⁰ (QuantumTorus R ω β)) :
    transvectionFrac ω β hβ b ε (transvectionFrac ω β hβ b (-ε) x) = x := by
  have h := OreExtension.ringHom_eq_id
    ((transvectionFrac ω β hβ b ε).toRingEquiv.toRingHom.comp
      (transvectionFrac ω β hβ b (-ε)).toRingEquiv.toRingHom)
    fun r => by
      change transvectionFrac ω β hβ b ε (transvectionFrac ω β hβ b (-ε) (numeratorHom r)) =
        numeratorHom r
      rw [transvectionFrac_num, transvectionFrac_num, ← transvectionAlgEquiv_symm,
        AlgEquiv.apply_symm_apply]
  exact DFunLike.congr_fun h x

/-- The inverse of `τ_{b,ε}` on `F` is `τ_{b,−ε}`. -/
theorem transvectionFrac_symm (hβ : ∀ a c, β c a = -β a c) (b : L) (ε : ℤˣ) :
    (transvectionFrac ω β hβ b ε).symm = transvectionFrac ω β hβ b (-ε) :=
  AlgEquiv.ext fun x => by
    rw [AlgEquiv.symm_apply_eq]
    exact (transvectionFrac_neg_apply ω β hβ b ε x).symm

/-- `transvectionOf E` extends `τ_{b,ε}` along `x ↦ E (x / 1)`. -/
theorem transvectionOf_apply {K : Type w} [DivisionRing K] [Algebra R K]
    (E : OreLocalization (QuantumTorus R ω β)⁰ (QuantumTorus R ω β) ≃ₐ[R] K)
    (hβ : ∀ a c, β c a = -β a c) (b : L) (ε : ℤˣ) (x : QuantumTorus R ω β) :
    transvectionOf ω β E hβ b ε (E (numeratorHom x)) =
      E (numeratorHom (transvectionAlgEquiv ω β hβ b ε x)) := by
  simp only [transvectionOf, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    transvectionFrac_num]

end Frac

end LinearMap.BilinForm.QuantumTorus

namespace ClusterAlgebra.QuantumSeedTransvectionExtensionSanity

open LinearMap.BilinForm LinearMap.BilinForm.QuantumTorus OreLocalization
open scoped nonZeroDivisors

/-- Growth against doubling, smallest case: `(N+1)^0 < 2^N` at some `N`. -/
theorem exists_pow_lt_two_pow_zero : ∃ N : ℕ, (N + 1) ^ 0 < 2 ^ N :=
  exists_pow_lt_two_pow 0

/-- The Ore statement at the zero ring of scalars: the torus is the zero ring and the statement
holds. -/
theorem oreOfNoZeroDivisors_punit (β : LinearMap.BilinForm ℤ ℤ) :
    OreOfNoZeroDivisors PUnit ℤ 1 β :=
  oreOfNoZeroDivisors PUnit ℤ 1 β

/-- `ExtensionUnique` at `A = K`, `ι = id`. -/
theorem extensionUnique_id (K : Type) [Field K] :
    OreExtension.ExtensionUnique K K K (AlgHom.id K K) :=
  OreExtension.extensionUnique K K K (AlgHom.id K K)

/-- `ExtensionExists` at `A = K`, `ι = id`: the hypotheses are met (a field is a left Ore
domain) and `σ` itself is an extension. -/
theorem extensionExists_id (K : Type) [Field K] (σ : K ≃ₐ[K] K) :
    ∃ τ : K ≃ₐ[K] K, ∀ x, τ (AlgHom.id K K x) = AlgHom.id K K (σ x) :=
  OreExtension.extensionExists K K K (AlgHom.id K K) ⟨inferInstance⟩ Function.injective_id
    (by simp) σ

/-- The target at `b = 0`: `τ_{0,ε}` is the identity of `T`, so the unique extension is the
identity of `K`. -/
theorem transvection_existsUnique_zero {R : Type} [CommRing R] {L : Type} [AddCommGroup L]
    {ω : Rˣ} {β : LinearMap.BilinForm ℤ L} {K : Type} [DivisionRing K] [Algebra R K]
    (ι : QuantumTorus R ω β →ₐ[R] K) (hι : Function.Injective ι)
    (hgen : Subfield.closure (Set.range ι) = ⊤) (hβ : ∀ a c, β c a = -β a c) (ε : ℤˣ)
    (τ : K ≃ₐ[R] K) (hτ : ∀ x, τ (ι x) = ι (transvectionAlgEquiv ω β hβ 0 ε x)) :
    τ = AlgEquiv.refl := by
  have h0 : ∀ x, transvectionAlgEquiv ω β hβ 0 ε x = x := fun x => by
    have h : (transvectionAlgEquiv ω β hβ 0 ε).toLinearMap = LinearMap.id :=
      (basis ω β).ext fun e => by
        rw [AlgEquiv.toLinearMap_apply, basis, Module.Basis.coe_mk,
          transvectionAlgEquiv_monomial, LinearMap.BilinForm.pairingDegree, map_zero,
          LinearMap.zero_apply, Int.zero_ediv, mul_zero, zero_smul, sub_zero, LinearMap.id_apply]
    exact LinearMap.congr_fun h x
  obtain ⟨τ₀, -, huniq⟩ := transvection_existsUnique ι hι hgen hβ 0 ε
  rw [huniq τ hτ, huniq AlgEquiv.refl fun x => by rw [h0]; rfl]

/-- `oreMap` at a commutative domain: the inversion `T ↦ T⁻¹` of `ℤ[T^{±1}]` acts on its
fractions by `T ↦ T⁻¹`. -/
theorem oreMap_invert_T :
    OreExtension.oreMap (R := ℤ) (LaurentPolynomial.invert (R := ℤ))
        (numeratorHom (LaurentPolynomial.T 1)) =
      numeratorHom (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) := by
  rw [OreExtension.oreMap_num, LaurentPolynomial.invert_T]

/-- `oreMap` of the inversion is not the identity: `oreMap σ` follows `σ`. -/
theorem oreMap_invert_ne_refl :
    OreExtension.oreMap (R := ℤ) (LaurentPolynomial.invert (R := ℤ)) ≠ AlgEquiv.refl := by
  intro h
  have h1 := oreMap_invert_T
  rw [h] at h1
  change numeratorHom _ = numeratorHom _ at h1
  have h2 := congrArg (fun p : LaurentPolynomial ℤ => p.coeff 1)
    (OreExtension.numeratorHom_injective h1)
  simp only [LaurentPolynomial.T_apply] at h2
  norm_num at h2

/-- The freeness in `NoZeroDivisorsOfFree` cannot be dropped: on `L = ℤ/2` (where every form is
`0`) the torus `ℤ[X]/(X² − 1)` has the zero divisors `X − 1`, `X + 1`. -/
theorem not_noZeroDivisors_zmod_two :
    ¬ NoZeroDivisors (QuantumTorus ℤ (1 : ℤˣ) (0 : LinearMap.BilinForm ℤ (ZMod 2))) := by
  intro h
  have h0 : monomial ℤ (1 : ℤˣ) (0 : LinearMap.BilinForm ℤ (ZMod 2)) 0 = 1 :=
    Eq.trans (RingQuot.mkAlgHom_rel ℤ (Or.inr ⟨rfl, rfl⟩)) (map_one _)
  have hXX : monomial ℤ (1 : ℤˣ) (0 : LinearMap.BilinForm ℤ (ZMod 2)) 1 *
      monomial ℤ (1 : ℤˣ) (0 : LinearMap.BilinForm ℤ (ZMod 2)) 1 = 1 := by
    rw [monomial_mul_monomial_eq, show (1 : ZMod 2) + 1 = 0 from rfl, h0]
    simp
  have hprod : (monomial ℤ (1 : ℤˣ) (0 : LinearMap.BilinForm ℤ (ZMod 2)) 1 - 1) *
      (monomial ℤ (1 : ℤˣ) (0 : LinearMap.BilinForm ℤ (ZMod 2)) 1 + 1) = 0 := by
    rw [sub_mul, mul_add, mul_add, hXX, mul_one, one_mul, mul_one]
    abel
  have hX : monomial ℤ (1 : ℤˣ) (0 : LinearMap.BilinForm ℤ (ZMod 2)) 1 =
      basis (1 : ℤˣ) (0 : LinearMap.BilinForm ℤ (ZMod 2)) 1 := by
    rw [basis, Module.Basis.coe_mk]
  have h1 : (1 : QuantumTorus ℤ (1 : ℤˣ) (0 : LinearMap.BilinForm ℤ (ZMod 2))) =
      basis (1 : ℤˣ) (0 : LinearMap.BilinForm ℤ (ZMod 2)) 0 := by
    rw [basis, Module.Basis.coe_mk, h0]
  rcases h.eq_zero_or_eq_zero_of_mul_eq_zero hprod with h2 | h2 <;>
  · have h3 := congrArg (fun z => (basis (1 : ℤˣ) (0 : LinearMap.BilinForm ℤ (ZMod 2))).repr z 1) h2
    rw [hX, h1] at h3
    simp at h3

/-- The form `⟨·,·⟩_A`, `A = [[0, 1], [−1, 0]]`, on `ℤ²`. -/
abbrev form : LinearMap.BilinForm ℤ (Fin 2 → ℤ) := Matrix.toBilin' !![(0 : ℤ), 1; -1, 0]

/-- `q^{1/2} = T 1` as a unit of `ℤ[q^{±1/2}]`. -/
def qHalf : (LaurentPolynomial ℤ)ˣ :=
  ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
    by rw [← LaurentPolynomial.T_add]; simp, by rw [← LaurentPolynomial.T_add]; simp⟩

/-- The test torus `T_{q^{1/2}}(A)`. -/
abbrev Torus : Type := QuantumTorus (LaurentPolynomial ℤ) qHalf form

/-- The value `⟨e, e'⟩_A = e₀ e'₁ − e₁ e'₀`. -/
theorem form_apply (e e' : Fin 2 → ℤ) : form e e' = e 0 * e' 1 - e 1 * e' 0 := by
  rw [Matrix.toBilin'_apply']
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

/-- The test form is skew-symmetric. -/
theorem form_skew : ∀ a c, form c a = -form a c := fun a c => by
  rw [form_apply, form_apply]; ring

/-- `e₀ = (1, 0)`. -/
abbrev e₀ : Fin 2 → ℤ := Pi.single 0 1

/-- `e₁ = (0, 1)`. -/
abbrev e₁ : Fin 2 → ℤ := Pi.single 1 1

/-- `d_{e₀}(e₁) = 1` for the test form. -/
theorem pairingDegree_e₀_e₁ : form.pairingDegree e₀ e₁ = 1 := by
  have hv : form e₀ e₁ = 1 := by rw [form_apply]; simp
  have hmem : (1 : ℕ) ∈ {n : ℕ | 0 < n ∧ ∃ e, form e₀ e = n} := ⟨one_pos, e₁, by rw [hv]; rfl⟩
  have hd : form.minPosPairing e₀ = 1 :=
    le_antisymm (Nat.sInf_le hmem) (Nat.sInf_mem ⟨1, hmem⟩).1
  rw [LinearMap.BilinForm.pairingDegree, hd, hv]
  rfl

/-- Distinct monomials of the test torus are distinct. -/
theorem monomial_injective : Function.Injective (monomial (LaurentPolynomial ℤ) qHalf form) := by
  have h := (basis qHalf form).injective
  rwa [basis, Module.Basis.coe_mk] at h

/-- Convention row: `X^{e₀} X^{e₁} = q^{1/2} X^{e₀+e₁}` (the factor is `ω^{β(e₀,e₁)}`). -/
theorem monomial_e₀_mul_e₁ :
    monomial (LaurentPolynomial ℤ) qHalf form e₀ * monomial (LaurentPolynomial ℤ) qHalf form e₁ =
      (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) •
        monomial (LaurentPolynomial ℤ) qHalf form (e₀ + e₁) := by
  rw [monomial_mul_monomial_eq, ← Algebra.smul_def, show form e₀ e₁ = 1 by rw [form_apply]; simp,
    zpow_one]
  rfl

/-- Convention row: `X^{e₁} X^{e₀} = q^{−1/2} X^{e₀+e₁}`. -/
theorem monomial_e₁_mul_e₀ :
    monomial (LaurentPolynomial ℤ) qHalf form e₁ * monomial (LaurentPolynomial ℤ) qHalf form e₀ =
      (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
        monomial (LaurentPolynomial ℤ) qHalf form (e₀ + e₁) := by
  rw [monomial_mul_monomial_eq, ← Algebra.smul_def, show form e₁ e₀ = -1 by rw [form_apply]; simp,
    zpow_neg, zpow_one, add_comm]
  rfl

/-- The test torus is not commutative: `X^{e₀} X^{e₁} ≠ X^{e₁} X^{e₀}`. -/
theorem monomial_e₀_mul_e₁_ne :
    monomial (LaurentPolynomial ℤ) qHalf form e₀ * monomial (LaurentPolynomial ℤ) qHalf form e₁ ≠
      monomial (LaurentPolynomial ℤ) qHalf form e₁ *
        monomial (LaurentPolynomial ℤ) qHalf form e₀ := by
  rw [monomial_e₀_mul_e₁, monomial_e₁_mul_e₀]
  intro h
  have h2 := congrArg (fun z => (basis qHalf form).repr z (e₀ + e₁)) h
  have hb : monomial (LaurentPolynomial ℤ) qHalf form (e₀ + e₁) = basis qHalf form (e₀ + e₁) := by
    rw [basis, Module.Basis.coe_mk]
  simp only [hb, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at h2
  have h3 := congrArg (fun p : LaurentPolynomial ℤ => p.coeff 1) h2
  simp only [LaurentPolynomial.T_apply] at h3
  norm_num at h3

/-- The test torus is nontrivial. -/
theorem torus_nontrivial : Nontrivial Torus := nontrivial_of_nontrivial

/-- The test torus has no zero divisors (`NoZeroDivisorsOfFree`). -/
theorem torus_noZeroDivisors : NoZeroDivisors Torus :=
  noZeroDivisorsOfFree _ _ _ _ inferInstance inferInstance inferInstance

attribute [local instance] torus_nontrivial torus_noZeroDivisors

/-- THE INHABITANT: a division ring `K` generated by an injective image of the non-commutative
test torus (its skew field of left fractions), in which `X^{e₀}` and `X^{e₁}` do not commute. -/
theorem exists_generated_divisionRing :
    ∃ (K : Type) (_ : DivisionRing K) (_ : Algebra (LaurentPolynomial ℤ) K)
      (ι : Torus →ₐ[LaurentPolynomial ℤ] K), Function.Injective ι ∧
        Subfield.closure (Set.range ι) = ⊤ ∧
        ι (monomial _ qHalf form e₀) * ι (monomial _ qHalf form e₁) ≠
          ι (monomial _ qHalf form e₁) * ι (monomial _ qHalf form e₀) := by
  obtain ⟨inst⟩ := oreOfNoZeroDivisors (LaurentPolynomial ℤ) (Fin 2 → ℤ) qHalf form
    torus_noZeroDivisors
  refine ⟨OreLocalization Torus⁰ Torus, inferInstance, inferInstance,
    OreExtension.numeratorAlgHom _, OreExtension.numeratorHom_injective,
    OreExtension.closure_range_numerator, fun h => monomial_e₀_mul_e₁_ne ?_⟩
  rw [← map_mul, ← map_mul] at h
  exact OreExtension.numeratorHom_injective h

/-- The target at the inhabitant: `τ_{e₀,+}` extends to `K` and the extension is not the
identity. -/
theorem transvection_existsUnique_inhabitant :
    ∃ (K : Type) (_ : DivisionRing K) (_ : Algebra (LaurentPolynomial ℤ) K)
      (ι : Torus →ₐ[LaurentPolynomial ℤ] K) (τ : K ≃ₐ[LaurentPolynomial ℤ] K),
        (∀ x, τ (ι x) = ι (transvectionAlgEquiv qHalf form form_skew e₀ 1 x)) ∧
          τ ≠ AlgEquiv.refl := by
  obtain ⟨K, _, _, ι, hι, hgen, -⟩ := exists_generated_divisionRing
  obtain ⟨τ, hτ, -⟩ := transvection_existsUnique ι hι hgen form_skew e₀ 1
  refine ⟨K, inferInstance, inferInstance, ι, τ, hτ, fun h => ?_⟩
  have h1 := hτ (monomial _ qHalf form e₁)
  rw [h, transvectionAlgEquiv_monomial, pairingDegree_e₀_e₁] at h1
  have h2 := congrFun (monomial_injective (hι h1)) 0
  simp at h2

section Frac

variable [OreSet Torus⁰]

/-- `τ_{e₀,+}(X^{e₁}) = X^{e₁ − e₀}` in `F`. -/
theorem transvectionFrac_e₁ :
    transvectionFrac qHalf form form_skew e₀ 1 (numeratorHom (monomial _ qHalf form e₁)) =
      numeratorHom (monomial (LaurentPolynomial ℤ) qHalf form (e₁ - e₀)) := by
  rw [transvectionFrac_monomial, pairingDegree_e₀_e₁, Units.val_one, one_mul, one_smul]

/-- The sign is pinned: `τ_{e₀,+}(X^{e₁}) ≠ X^{e₁ + e₀}` (the value of `τ_{e₀,−}`). -/
theorem transvectionFrac_e₁_ne_add :
    transvectionFrac qHalf form form_skew e₀ 1 (numeratorHom (monomial _ qHalf form e₁)) ≠
      numeratorHom (monomial (LaurentPolynomial ℤ) qHalf form (e₁ + e₀)) := by
  rw [transvectionFrac_e₁]
  intro h
  have h2 := congrFun (monomial_injective (OreExtension.numeratorHom_injective h)) 0
  simp at h2

/-- `τ_{e₀,+}` is not the identity of `F`. -/
theorem transvectionFrac_ne_refl :
    transvectionFrac qHalf form form_skew e₀ 1 ≠ AlgEquiv.refl := by
  intro h
  have h1 := transvectionFrac_e₁
  rw [h] at h1
  change numeratorHom _ = numeratorHom _ at h1
  have h2 := congrFun (monomial_injective (OreExtension.numeratorHom_injective h1)) 0
  simp at h2

/-- A fractional value: `τ_{e₀,+}((1 + X^{e₁})⁻¹) = (1 + X^{e₁ − e₀})⁻¹`. -/
theorem transvectionFrac_inv_one_add :
    transvectionFrac qHalf form form_skew e₀ 1
        (numeratorHom (1 + monomial (LaurentPolynomial ℤ) qHalf form e₁))⁻¹ =
      (numeratorHom (1 + monomial (LaurentPolynomial ℤ) qHalf form (e₁ - e₀)))⁻¹ := by
  rw [map_inv₀, transvectionFrac_num, map_add, map_one, transvectionAlgEquiv_monomial,
    pairingDegree_e₀_e₁, Units.val_one, one_mul, one_smul]

/-- The inverse of `τ_{e₀,+}` is `τ_{e₀,−}`, which differs from it. -/
theorem transvectionFrac_symm_ne :
    (transvectionFrac qHalf form form_skew e₀ 1).symm ≠
      transvectionFrac qHalf form form_skew e₀ 1 := by
  rw [transvectionFrac_symm]
  intro h
  have h1 := transvectionFrac_e₁_ne_add
  apply h1
  rw [← h, transvectionFrac_monomial, pairingDegree_e₀_e₁]
  simp

end Frac

end ClusterAlgebra.QuantumSeedTransvectionExtensionSanity
