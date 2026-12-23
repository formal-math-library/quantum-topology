import Canon.Other.Proofs.Lemmas.QuantumGroup.KashiwaraStrings
import Canon.Other.Proofs.QuantumGroup.Crystal.Lattice
import Canon.Other.Proofs.QuantumGroup.DividedPower
import Canon.Other.Proofs.QuantumGroup.HighestWeightModule

/-!
# Kashiwara operators and the crystals of `U⁻` and `V(λ)`

The Kashiwara operators on `f`, read as `U⁻`, and on an integrable module, the lattices and sets
that their words span from `1` and from a highest weight vector, and the weight components in the
lattice of a root datum.

## Main definitions

* `Canon.NegativeHalf.kashiwaraE`, `Canon.NegativeHalf.kashiwaraF`
* `Canon.QuantumGroup.IsIntegrable.kashiwaraE`, `Canon.QuantumGroup.IsIntegrable.kashiwaraF`
* `Canon.NegativeHalf.crystalLattice`, `Canon.NegativeHalf.crystalSet`: `L(∞)` and `B(∞)`
* `Canon.QuantumGroup.highestWeightCrystalLattice`, `Canon.QuantumGroup.highestWeightCrystalSet`:
  `L(λ)` and `B(λ)`
* `Canon.RootDatum.negativeHalfWeightPart`, `Canon.RootDatum.highestWeightPart`
-/

noncomputable section

namespace Canon

variable {I : Type*} {D : CartanDatum I}

namespace CrystalLattice

variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M] {ι : Type*}
  (f : ι → M →ₗ[RatFunc ℚ] M) (x : M)

/-- The `A_0`-span of the vectors `f i₁ (⋯ (f iₖ x))`, over all words `i₁, …, iₖ`. -/
def wordLattice : Submodule regularAtZero M :=
  Submodule.span regularAtZero (Set.range fun w : List ι => w.foldr (fun i => f i) x)

lemma foldr_mem_wordLattice (w : List ι) :
    w.foldr (fun i => f i) x ∈ wordLattice f x :=
  Submodule.subset_span ⟨w, rfl⟩

lemma self_mem_wordLattice : x ∈ wordLattice f x :=
  foldr_mem_wordLattice f x []

/-- The non-zero classes modulo `q` of the vectors `f i₁ (⋯ (f iₖ x))`. -/
def wordClasses : Set (Reduction (wordLattice f x)) :=
  {b | b ≠ 0 ∧ ∃ w : List ι, reduce ⟨_, foldr_mem_wordLattice f x w⟩ = b}

/-- A map `o` of `B` to `B` with zero adjoined is induced by a linear map `φ` when, for every
element `x` of `L` with class `b` in `B`, the element `φ x` lies in `L` and has class `o b`, where
`none` stands for zero.

-/
def IsInducedMap (φ : M →ₗ[RatFunc ℚ] M) (L : Submodule regularAtZero M)
    (B : Set (Reduction L)) (o : B → Option B) : Prop :=
  ∀ (b : B) (y : L), reduce y = b →
    ∃ h : φ y ∈ L, reduce (⟨φ y, h⟩ : L) = (o b).elim 0 Subtype.val

end CrystalLattice

namespace NegativeHalf

open StringDecomposition

variable (i : I)

lemma dividedPower_mul_bijective : Function.Bijective
    (Finsupp.lsum (RatFunc ℚ) fun n =>
      LinearMap.mulLeft (RatFunc ℚ) (dividedPower (D := D) i n) ∘ₗ
        (LinearMap.ker (skewDerivation (D := D) i)).subtype) := by
  have h := boson_bijective (e := (skewDerivation i : Module.End (RatFunc ℚ) (NegativeHalf D)))
    (f := LinearMap.mulLeft (RatFunc ℚ) (theta i)) (fun x => skewDerivation_theta_mul_self i x)
    (exists_skewDerivation_pow_eq_zero i)
    (QuantumGroup.qFactorial_ne_zero (QuantumGroup.parameterIsGeneric_qVar (D := D) i)) (sum_qi_pow_ne_zero i)
  have heq : (fun n => StringDecomposition.dividedPow (LinearMap.mulLeft (RatFunc ℚ) (theta i))
      (qFactorial (qVar ^ D.d i)) n) =
      fun n => LinearMap.mulLeft (RatFunc ℚ) (dividedPower (D := D) i n) := by
    funext n
    refine LinearMap.ext fun y => ?_
    simp [dividedPower, StringDecomposition.dividedPow, LinearMap.pow_mulLeft]
  simpa only [congrFun heq] using h

variable (D) in
/-- The decomposition of `f` as the sum of the `θ_i^(n) ker e'_i`, `n ≥ 0`. -/
def dividedPowerEquiv :
    (ℕ →₀ LinearMap.ker (skewDerivation (D := D) i)) ≃ₗ[RatFunc ℚ] NegativeHalf D :=
  LinearEquiv.ofBijective _ (dividedPower_mul_bijective i)

variable (D) in
/-- The Kashiwara operator `f̃_i` on `f`, read as `U⁻`: it sends `θ_i^(n) u` to `θ_i^(n+1) u` for
`u` killed by `e'_i`.


-/
def kashiwaraF : NegativeHalf D →ₗ[RatFunc ℚ] NegativeHalf D :=
  (Finsupp.lsum (RatFunc ℚ) fun n =>
      LinearMap.mulLeft (RatFunc ℚ) (dividedPower (D := D) i (n + 1)) ∘ₗ
        (LinearMap.ker (skewDerivation (D := D) i)).subtype) ∘ₗ
    (dividedPowerEquiv D i).symm.toLinearMap

variable (D) in
/-- The Kashiwara operator `ẽ_i` on `f`, read as `U⁻`: it sends `θ_i^(n) u` to `θ_i^(n-1) u` for
`n ≥ 1` and `u` to zero, for `u` killed by `e'_i`.


-/
def kashiwaraE : NegativeHalf D →ₗ[RatFunc ℚ] NegativeHalf D :=
  (Finsupp.lsum (RatFunc ℚ) fun n =>
      LinearMap.mulLeft (RatFunc ℚ) (if n = 0 then 0 else dividedPower (D := D) i (n - 1)) ∘ₗ
        (LinearMap.ker (skewDerivation (D := D) i)).subtype) ∘ₗ
    (dividedPowerEquiv D i).symm.toLinearMap

variable {i}

lemma dividedPowerEquiv_symm_apply {u : NegativeHalf D} (hu : skewDerivation i u = 0) (n : ℕ) :
    (dividedPowerEquiv D i).symm (dividedPower i n * u) =
      Finsupp.single n ⟨u, LinearMap.mem_ker.2 hu⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  simp [dividedPowerEquiv]

lemma kashiwaraF_dividedPower_mul {u : NegativeHalf D} (hu : skewDerivation i u = 0) (n : ℕ) :
    kashiwaraF D i (dividedPower i n * u) = dividedPower i (n + 1) * u := by
  simp [kashiwaraF, dividedPowerEquiv_symm_apply hu]

lemma kashiwaraE_dividedPower_mul {u : NegativeHalf D} (hu : skewDerivation i u = 0) (n : ℕ) :
    kashiwaraE D i (dividedPower i (n + 1) * u) = dividedPower i n * u := by
  simp [kashiwaraE, dividedPowerEquiv_symm_apply hu]

lemma kashiwaraE_eq_zero {u : NegativeHalf D} (hu : skewDerivation i u = 0) :
    kashiwaraE D i u = 0 := by
  have h := dividedPowerEquiv_symm_apply hu 0
  simp only [dividedPower, qFactorial_zero, inv_one, one_smul, pow_zero,
    one_mul] at h
  simp [kashiwaraE, h]

variable (D)

/-- The lattice `L(∞)`: the `A_0`-span in `f`, read as `U⁻`, of all `f̃_{i₁} ⋯ f̃_{iₖ} 1`.

-/
def crystalLattice : Submodule regularAtZero (NegativeHalf D) :=
  CrystalLattice.wordLattice (kashiwaraF D) 1

lemma one_mem_crystalLattice : (1 : NegativeHalf D) ∈ crystalLattice D :=
  CrystalLattice.self_mem_wordLattice _ _

/-- The set `B(∞)`: the non-zero classes of the `f̃_{i₁} ⋯ f̃_{iₖ} 1` in `L(∞)/qL(∞)`.

-/
def crystalSet : Set (CrystalLattice.Reduction (crystalLattice D)) :=
  CrystalLattice.wordClasses (kashiwaraF D) 1

end NegativeHalf

namespace QuantumGroup

open StringDecomposition

namespace IsIntegrable

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
  [Module (QuantumGroup D.rootLattice qVar) V]
  [IsScalarTower (RatFunc ℚ) (QuantumGroup D.rootLattice qVar) V]

lemma dividedPow_actionMap_F (i : I) (n : ℕ) :
    StringDecomposition.dividedPow (actionMap (D := D) V (F i)) (qFactorial (qVar ^ D.d i)) n =
      actionMap V (dividedF (R := D.rootLattice) i n) := by
  refine LinearMap.ext fun v => ?_
  simp [StringDecomposition.dividedPow, dividedF, actionMap_pow]

variable (hV : IsIntegrable D qVar V) (i : I)
include hV

lemma dividedF_smul_bijective : Function.Bijective
    (DirectSum.toModule (RatFunc ℚ) ℕ V fun n =>
      (actionMap V (dividedF (R := D.rootLattice) i n)).comp
        (stringTop (actionMap (D := D) V (E i)) (weightLine D V i) n).subtype) := by
  simpa only [stringMap, dividedPow_actionMap_F] using stringMap_integrable_bijective i hV

/-- The decomposition of an integrable module as the sum of the `F_i^(n) u`, for `u` killed by
`E_i` of weights at least `n`. -/
def stringEquiv : (DirectSum ℕ fun n =>
    stringTop (actionMap (D := D) V (E i)) (weightLine D V i) n) ≃ₗ[RatFunc ℚ] V :=
  LinearEquiv.ofBijective _ (dividedF_smul_bijective hV i)

/-- The Kashiwara operator `f̃_i` on an integrable module: it sends `F_i^(n) u` to `F_i^(n+1) u`
for `u` killed by `E_i` of weight `μ` with `0 ≤ n ≤ ⟨h_i, μ⟩`.


-/
def kashiwaraF : V →ₗ[RatFunc ℚ] V :=
  (DirectSum.toModule (RatFunc ℚ) ℕ V fun n =>
      (actionMap V (dividedF (R := D.rootLattice) i (n + 1))).comp
        (stringTop (actionMap (D := D) V (E i)) (weightLine D V i) n).subtype) ∘ₗ
    (hV.stringEquiv i).symm.toLinearMap

/-- The Kashiwara operator `ẽ_i` on an integrable module: it sends `F_i^(n) u` to `F_i^(n-1) u`
for `n ≥ 1` and `u` to zero, for `u` killed by `E_i` of weight `μ` with `0 ≤ n ≤ ⟨h_i, μ⟩`.


-/
def kashiwaraE : V →ₗ[RatFunc ℚ] V :=
  (DirectSum.toModule (RatFunc ℚ) ℕ V fun n =>
      (if n = 0 then 0 else actionMap V (dividedF (R := D.rootLattice) i (n - 1))).comp
        (stringTop (actionMap (D := D) V (E i)) (weightLine D V i) n).subtype) ∘ₗ
    (hV.stringEquiv i).symm.toLinearMap

omit hV

variable {i} {μ : I → ℤ} {u : V}

lemma mem_stringTop (hu : u ∈ weightSpace D qVar V μ)
    (he : (E i : QuantumGroup D.rootLattice qVar) • u = 0) {n : ℕ} (hn : (n : ℤ) ≤ μ i) :
    u ∈ stringTop (actionMap (D := D) V (E i)) (weightLine D V i) n :=
  Submodule.mem_iSup_of_mem (μ i)
    (Submodule.mem_iSup_of_mem hn ⟨he, weightSpace_le_weightLine i μ hu⟩)

include hV

lemma stringEquiv_symm_apply (hu : u ∈ weightSpace D qVar V μ)
    (he : (E i : QuantumGroup D.rootLattice qVar) • u = 0) {n : ℕ} (hn : (n : ℤ) ≤ μ i) :
    (hV.stringEquiv i).symm ((dividedF i n : QuantumGroup D.rootLattice qVar) • u) =
      DirectSum.lof (RatFunc ℚ) ℕ
        (fun n => stringTop (actionMap (D := D) V (E i)) (weightLine D V i) n) n
        ⟨u, mem_stringTop hu he hn⟩ := by
  rw [LinearEquiv.symm_apply_eq, stringEquiv, LinearEquiv.ofBijective_apply,
    DirectSum.toModule_lof]
  rfl

lemma kashiwaraF_dividedF_smul (hu : u ∈ weightSpace D qVar V μ)
    (he : (E i : QuantumGroup D.rootLattice qVar) • u = 0) {n : ℕ} (hn : (n : ℤ) ≤ μ i) :
    hV.kashiwaraF i ((dividedF i n : QuantumGroup D.rootLattice qVar) • u) =
      (dividedF i (n + 1) : QuantumGroup D.rootLattice qVar) • u := by
  rw [kashiwaraF, LinearMap.comp_apply, LinearEquiv.coe_coe,
    hV.stringEquiv_symm_apply hu he hn, DirectSum.toModule_lof]
  rfl

lemma kashiwaraE_dividedF_smul (hu : u ∈ weightSpace D qVar V μ)
    (he : (E i : QuantumGroup D.rootLattice qVar) • u = 0) {n : ℕ} (hn : (n + 1 : ℤ) ≤ μ i) :
    hV.kashiwaraE i ((dividedF i (n + 1) : QuantumGroup D.rootLattice qVar) • u) =
      (dividedF i n : QuantumGroup D.rootLattice qVar) • u := by
  rw [kashiwaraE, LinearMap.comp_apply, LinearEquiv.coe_coe,
    hV.stringEquiv_symm_apply hu he (by push_cast; exact hn), DirectSum.toModule_lof]
  rfl

lemma kashiwaraE_eq_zero (hu : u ∈ weightSpace D qVar V μ)
    (he : (E i : QuantumGroup D.rootLattice qVar) • u = 0) (hn : 0 ≤ μ i) :
    hV.kashiwaraE i u = 0 := by
  have h := hV.stringEquiv_symm_apply hu he (n := 0) (by simpa using hn)
  simp only [dividedF, qFactorial_zero, inv_one, one_smul, pow_zero] at h
  rw [kashiwaraE, LinearMap.comp_apply, LinearEquiv.coe_coe, h, DirectSum.toModule_lof]
  simp

end IsIntegrable

variable (D) (n : I → ℕ)

/-- The lattice `L(λ)`: the `A_0`-span in `V(λ)` of all `f̃_{i₁} ⋯ f̃_{iₖ} v_λ`.


-/
def highestWeightCrystalLattice : Submodule regularAtZero (HighestWeightModule D n) :=
  CrystalLattice.wordLattice (highestWeightModule_isIntegrable D n).kashiwaraF
    (highestWeightVector D n)

lemma highestWeightVector_mem_crystalLattice :
    highestWeightVector D n ∈ highestWeightCrystalLattice D n :=
  CrystalLattice.self_mem_wordLattice _ _

/-- The set `B(λ)`: the non-zero classes of the `f̃_{i₁} ⋯ f̃_{iₖ} v_λ` in `L(λ)/qL(λ)`.

-/
def highestWeightCrystalSet : Set (CrystalLattice.Reduction (highestWeightCrystalLattice D n)) :=
  CrystalLattice.wordClasses (highestWeightModule_isIntegrable D n).kashiwaraF
    (highestWeightVector D n)

end QuantumGroup

namespace RootDatum

variable {X : Type*} [AddCommGroup X] (R : RootDatum D X)

/-- The element `∑ ν_i α_i` of the lattice, for `ν ∈ ℕ[I]`. -/
def natRootHom (ν : I →₀ ℕ) : X := R.rootHom (ν.mapRange Nat.cast Nat.cast_zero)

/-- The component of weight `μ` of `f`, read as `U⁻`: the sum of the `f_ν` with `-∑ ν_i α_i = μ`.


-/
def negativeHalfWeightPart (μ : X) : Submodule (RatFunc ℚ) (NegativeHalf D) :=
  ⨆ (ν : I →₀ ℕ) (_ : -R.natRootHom ν = μ), NegativeHalf.weightSpace ν

/-- The component of weight `μ` of `V(λ)`: the sum of the `f_ν v_λ` with `λ - ∑ ν_i α_i = μ`.



-/
def highestWeightPart (lam : {x : X // R.IsDominant x}) (μ : X) :
    Submodule (RatFunc ℚ) (QuantumGroup.HighestWeightModule D (R.dominantValues lam)) :=
  ⨆ (ν : I →₀ ℕ) (_ : (lam : X) - R.natRootHom ν = μ),
    (NegativeHalf.weightSpace ν).map
      (QuantumGroup.projHighestWeight D (R.dominantValues lam))

variable {R} in
/-- The sum of two dominant weights is dominant. -/
lemma IsDominant.add {x y : X} (hx : R.IsDominant x) (hy : R.IsDominant y) :
    R.IsDominant (x + y) := fun i => by
  rw [map_add]
  exact add_nonneg (hx i) (hy i)

end RootDatum

end Canon

end
