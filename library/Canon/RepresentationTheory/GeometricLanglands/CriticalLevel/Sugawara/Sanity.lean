import Canon.Lemmas.ComplementaryLemmas.Sugawara.KillingForm
import Canon.Lemmas.ComplementaryLemmas.Sugawara.Square
import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.Sugawara

noncomputable section

universe u v w

open CategoryTheory LieAlgebra LieAlgebra.FormalAffineKacMoody PowerSeries
open scoped IsMulCommutative ModuleCat TensorProduct

namespace ComplementaryLemmas.SugawaraSanity

open Sugawara

variable {k : Type u} [Field k] [CharZero k] {g : Type v} [LieRing g] [LieAlgebra k g]
  [FiniteDimensional k g] [IsKilling k g]

section Level

variable {κ : LinearMap.BilinForm k g} {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {c : k}
  {M : Type w} [AddCommGroup M] [Module k M] [Module (Enveloping k g κ hκ hκs) M]
  [IsScalarTower k (Enveloping k g κ hκ hκs) M]

/-- Formula (87): `[L̃_n, x tᵐ] = -m (c - 1) x t^{m+n}` on a smooth module of level `c` times the
critical form; at the critical level `c = 1` the `L̃_n` are central.
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
theorem sugawara_commutator (hc : κ = c • kacMoodyForm k g) (hM : IsSmooth k g κ hκ hκs M)
    (n m : ℤ) (x : g) :
    sugawara hc hM n * loopAction k g κ hκ hκs M (FormalLoopAlgebra.mode k x m) -
        loopAction k g κ hκ hκs M (FormalLoopAlgebra.mode k x m) * sugawara hc hM n =
      (-(m : k) * (c - 1)) • loopAction k g κ hκ hκs M (FormalLoopAlgebra.mode k x (n + m)) := by
  have h := (levelCurrents hc hM).sugawaraSum_commutator kacMoodyForm_nondegenerate
    (Module.finBasis k g) (kacMoodyForm_isSymm k g) (kacMoodyForm_lieInvariant k g)
    (sum_lie_lie_kacMoodyForm _) n m x
  rw [sugawara_eq, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  refine (congrArg _ h).trans ?_
  rw [smul_smul]
  refine congrArg (· • loopAction k g κ hκ hκs M (FormalLoopAlgebra.mode k x (n + m))) ?_
  field_simp
  ring

/-- `L̃_0` is `-2` times the operator `LieAlgebra.sugawaraOperator`, which is written with the Killing
form, that is `-2` times the critical form.
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
theorem sugawara_zero (hc : κ = c • kacMoodyForm k g) (hM : IsSmooth k g κ hκ hκs M)
    (h : ∀ v : M, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x : g,
      loopAction k g κ hκ hκs M (HahnSeries.single (n : ℤ) (1 : k) ⊗ₜ[k] x) v = 0) :
    sugawara hc hM 0 = (-2 : k) • sugawaraOperator (loopAction k g κ hκ hκs M) h := by
  rw [sugawara_eq, sugawaraSum_zero hc hM h, smul_smul]
  norm_num

/-- Formula (89), the Virasoro relations of the `L̃_n` with `ħ = c - 1`.
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
theorem sugawara_virasoro (hc : κ = c • kacMoodyForm k g) (hM : IsSmooth k g κ hκ hκs M)
    (m n : ℤ) :
    sugawara hc hM m * sugawara hc hM n - sugawara hc hM n * sugawara hc hM m =
      (c - 1) • (((m - n : ℤ) : k) • sugawara hc hM (m + n) +
        (if m + n = 0 then ((m ^ 3 - m : ℤ) : k) / 12 * Module.finrank k g * c else 0) • 1) := by
  have h := (levelCurrents hc hM).sugawaraSum_commutator_sugawaraSum
    kacMoodyForm_nondegenerate (Module.finBasis k g) (kacMoodyForm_isSymm k g)
    (kacMoodyForm_lieInvariant k g) (sum_lie_lie_kacMoodyForm _) m n
  simp only [sugawara_eq, smul_mul_smul_comm, ← smul_sub, h]
  rw [Fintype.card_fin]
  split_ifs
  · module
  · module

/-- `[L̃_ξ, L̃_η] = (c - 1) L̃_{[ξ, η]}` for the vector fields `ξ = f ∂_t` and `η = h ∂_t` on the disc:
no Virasoro term appears.
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
theorem sugawaraField_lie (hc : κ = c • kacMoodyForm k g) (hM : IsSmooth k g κ hκ hκs M)
    (f h : k⟦X⟧) :
    sugawaraField hc hM (f • derivative k) * sugawaraField hc hM (h • derivative k) -
        sugawaraField hc hM (h • derivative k) * sugawaraField hc hM (f • derivative k) =
      (c - 1) • sugawaraField hc hM ⁅f • derivative k, h • derivative k⁆ := by
  have hX (p : k⟦X⟧) : (p • derivative k) X = p := by
    rw [Derivation.smul_apply, derivative_X, smul_eq_mul, mul_one]
  have hl : ⁅f • derivative k, h • derivative k⁆ X = f * derivative k h - h * derivative k f := by
    rw [Derivation.commutator_apply, hX, hX, Derivation.smul_apply, Derivation.smul_apply,
      smul_eq_mul, smul_eq_mul]
  rw [sugawaraField_eq, sugawaraField_eq, sugawaraField_eq, hX, hX, hl,
    vectorFieldOperator_commutator _ _ _ _ (kacMoodyForm_lieInvariant k g)
      (sum_lie_lie_kacMoodyForm _), sub_eq_add_neg c 1]

/-- The operator of the vector field `-tⁿ∂_t` is `L̃_{n-1}`.
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
theorem sugawaraField_virasoro (hc : κ = c • kacMoodyForm k g) (hM : IsSmooth k g κ hκ hκs M)
    (n : ℕ) : sugawaraField hc hM (-((X : k⟦X⟧) ^ n • derivative k)) =
      sugawara hc hM ((n : ℤ) - 1) := by
  have hX : (-((X : k⟦X⟧) ^ n • derivative k)) X = -X ^ n := by
    rw [Derivation.neg_apply, Derivation.smul_apply, derivative_X, smul_eq_mul, mul_one]
  refine LinearMap.ext fun v ↦ neg_eq_iff_eq_neg.2 ((finsum_eq_single _ n fun i hi ↦ ?_).trans ?_)
  · rw [hX, map_neg, coeff_X_pow, if_neg hi, neg_zero, zero_smul]
  · rw [hX, map_neg, coeff_X_pow, if_pos rfl, neg_smul, one_smul]

end Level

section Critical

variable (k g)

/-- `Der O → Z` takes `-tⁿ∂_t` to `L_{n-1}`, for `n ≥ 0`.
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
theorem sugawaraOfDerivation_virasoro (n : ℕ) :
    sugawaraOfDerivation k g (-((X : k⟦X⟧) ^ n • derivative k)) =
      sugawaraElement k g ((n : ℤ) - 1) :=
  CatCenter.ext _ _ fun M ↦ InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun v ↦
    LinearMap.congr_fun (sugawaraField_virasoro (one_smul k _).symm M.property n) v))

/-- The Sugawara elements `L_n` with `n ≥ -1` lie in the kernel `I` of `Z → z_𝔤(O)`.
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
theorem sugawaraElement_mem (n : ℕ) : sugawaraElement k g ((n : ℤ) - 1) ∈ vacuumKernel k g := by
  rw [← sugawaraOfDerivation_virasoro]
  exact sugawaraOfDerivation_mem k g _

/-- The Sugawara morphism takes `-tⁿ∂_t` to the class of `L_{n-1}`, for `n ≥ 0`.
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
theorem sugawaraMorphism_virasoro (n : ℕ) :
    sugawaraMorphism k g (-((X : k⟦X⟧) ^ n • derivative k)) =
      (vacuumKernel k g).toCotangent ⟨sugawaraElement k g ((n : ℤ) - 1),
        sugawaraElement_mem k g n⟩ :=
  congrArg (vacuumKernel k g).toCotangent (Subtype.ext (sugawaraOfDerivation_virasoro k g n))

/-- The Sugawara morphism is not zero, if `𝔤` is not: the class of `L₂` is not zero.
Catalogue: rt-con-sugawara-morphism-der-o-i-i. -/
theorem sugawaraMorphism_ne_zero [Nontrivial g] :
    sugawaraMorphism k g (-((X : k⟦X⟧) ^ 3 • derivative k)) ≠ 0 := by
  rw [sugawaraMorphism_virasoro, Ne, Ideal.toCotangent_eq_zero]
  exact notMem_sq_ker (one_smul k _).symm fun M v ↦
    LinearMap.congr_fun (sugawara_eq (one_smul k _).symm M.property 2) v

end Critical

end ComplementaryLemmas.SugawaraSanity

end
