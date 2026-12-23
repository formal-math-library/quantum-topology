import Canon.TensorCat.Chiral
import Canon.TensorCat.VirasoroCentralCharge.Sanity
import Canon.CategoryTheory.Monoidal.Fusion.ModularData.Widening.ExampleThreeFermion
import Canon.Lemmas.ModularExtension.Sixteen.PositiveTwist
import Canon.Lemmas.ModularExtension.Sixteen.Std
import Canon.Lemmas.ModularExtension.VecG
import Canon.Lemmas.TensorCat.CentralChargeZero
import Canon.Lemmas.TensorCat.VecG.CentralCharge

/-!
# Chiral modular categories: examples and first properties

* The notion through positive ribbon structures, and the modularity of the ribbon structure.
* The two forms of the definition: the central charge is not `0` modulo `8` exactly when the
  Gauss sum is not the positive square root of the dimension; the non-chiral case; the same
  with the Virasoro central charge in `ℂ/8ℤ`.
* The ribbon structure of a chiral category is unique, and the choice of duals does not matter.
* The three fermion category is chiral, the toric code is not, and the toric code with its
  other ribbon structures is not either, whatever their central charge.
* Of the modular extensions of super vector spaces, those of braiding invariant `1` are the
  non-chiral ones; the Ising categories are chiral.
-/

namespace TensorCat.ChiralSanity

universe v u

open CategoryTheory MonoidalCategory groupCohomology

/-! ### First properties -/

section General

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RightRigidCategory B] [IsFusion ℂ B] [DaggerCategory B]
  [IsUnitaryModular B] {θ θ' : 𝟭 B ≅ 𝟭 B}

/-- The notion through positive ribbon structures: a unitary modular category with the
automorphism `θ` of its identity functor is chiral exactly when `θ` is a positive ribbon
structure, in the sense of `TensorCat.IsPositiveTwist` for the identity of `ℂ`, and the
additive central charge is not `0`. -/
theorem isChiral_iff_isPositiveTwist :
    IsChiral B θ ↔ IsPositiveTwist (RingHom.id ℂ) θ ∧ additiveCentralCharge θ ≠ 0 := by
  rw [isPositiveTwist_iff_forall_simple]
  exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

/-- The ribbon structure of a chiral category makes it a modular category: the S-matrix is
non-degenerate, because the Müger centre of a unitary modular category is trivial. -/
theorem isModular_of_isChiral (h : IsChiral B θ) : IsModular ℂ θ :=
  (isChiral_iff_isPositiveTwist.1 h).1.isModular IsUnitaryModular.hasTrivialMugerCenter

/-- The second form of the definition.  For the ribbon structure of positive dimensions of a
unitary modular category, the dimension `∑ d_i²` is a positive real number, and the category
is chiral exactly when the Gauss sum `∑ d_i² θ_i` is not its positive square root. -/
theorem isChiral_iff_gaussSum_ne_sqrt (hp : IsPositiveTwist (RingHom.id ℂ) θ) :
    (∃ r : ℝ, 0 < r ∧ premodularDim ℂ θ = (r : ℂ)) ∧
      (IsChiral B θ ↔ gaussSum ℂ θ 1 ≠ (Real.sqrt (premodularDim ℂ θ).re : ℝ)) := by
  have hfin : Finite (SimpleClass B) := SimpleClass.finite_of_isFiniteAbelian ℂ B
  have : Nonempty (SimpleClass B) := ⟨SimpleClass.unit ℂ B⟩
  have hmod := hp.isModular (IsUnitaryModular.hasTrivialMugerCenter (C := B))
  refine ⟨hp.exists_premodularDim_eq, ?_⟩
  rw [isChiral_iff_isPositiveTwist, Ne, Ne, ← hp.centralCharge_eq_one_iff,
    ← hmod.additiveCentralCharge_eq_zero_iff hp]
  exact ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩

/-- The non-chiral case.  A unitary modular category with its ribbon structure of positive
dimensions is not chiral exactly when its additive central charge is `0`, and exactly when
its multiplicative central charge is `1`. -/
theorem not_isChiral_iff (hp : IsPositiveTwist (RingHom.id ℂ) θ) :
    (¬ IsChiral B θ ↔ additiveCentralCharge θ = 0) ∧
      (¬ IsChiral B θ ↔ centralCharge (RingHom.id ℂ) θ = 1) := by
  have hmod := hp.isModular (IsUnitaryModular.hasTrivialMugerCenter (C := B))
  have h1 : ¬ IsChiral B θ ↔ additiveCentralCharge θ = 0 := by
    rw [isChiral_iff_isPositiveTwist]
    exact ⟨fun h => by_contra fun h0 => h ⟨hp, h0⟩, fun h h' => h'.2 h⟩
  exact ⟨h1, h1.trans (hmod.additiveCentralCharge_eq_zero_iff hp)⟩

/-- The congruence of the definition.  The central charge of a chiral category is the class of
a rational number `q` that is not a multiple of `8`, and `exp(2πi q/8)` is the multiplicative
central charge, the quotient of the Gauss sum by the square root of the dimension. -/
theorem exists_rat_of_isChiral (h : IsChiral B θ) :
    ∃ q : ℚ, additiveCentralCharge θ = (q : AddCircle (8 : ℚ)) ∧ (∀ m : ℤ, q ≠ 8 * m) ∧
      centralCharge (RingHom.id ℂ) θ = Complex.exp (2 * Real.pi * Complex.I * q / 8) ∧
      centralCharge (RingHom.id ℂ) θ =
        gaussSum ℂ θ 1 / (Real.sqrt (premodularDim ℂ θ).re : ℝ) := by
  obtain ⟨hp, h0⟩ := isChiral_iff_isPositiveTwist.1 h
  obtain ⟨q, hq, hξ⟩ := (isModular_of_isChiral h).exists_rat_additiveCentralCharge hp
  refine ⟨q, hq, fun m hm => h0 ?_, hξ, centralCharge_id θ⟩
  rw [hq, AddCircle.coe_eq_zero_iff]
  exact ⟨m, by rw [hm]; simp [mul_comm]⟩

/-- The central charge as a class of complex numbers.  For the ribbon structure of positive
dimensions of a unitary modular category, the category is chiral exactly when its Virasoro
central charge `TensorCat.virasoroCentralCharge θ`, the class `c` in `ℂ/8ℤ` with
`(S T)³ = e^{2πi c/8} S²`, is not `0`. -/
theorem isChiral_iff_virasoroCentralCharge_ne_zero (hp : IsPositiveTwist (RingHom.id ℂ) θ) :
    IsChiral B θ ↔ virasoroCentralCharge θ ≠ 0 := by
  have hmod := hp.isModular (IsUnitaryModular.hasTrivialMugerCenter (C := B))
  have h0 := VirasoroCentralChargeSanity.coe_eq_virasoroCentralCharge_iff hmod 0
  rw [mul_zero, zero_div, Complex.exp_zero] at h0
  have key : additiveCentralCharge θ = 0 ↔ virasoroCentralCharge θ = 0 := by
    rw [hmod.additiveCentralCharge_eq_zero_iff hp]
    exact ⟨fun h => (h0.2 h.symm).symm, fun h => (h0.1 h.symm).symm⟩
  rw [isChiral_iff_isPositiveTwist]
  exact ⟨fun h hv => h.2 (key.2 hv), fun h => ⟨hp, fun hc => h (key.1 hc)⟩⟩

/-- The ribbon structure is determined: a unitary modular category is chiral for at most one
automorphism of its identity functor, and that one is its only ribbon structure of positive
dimensions. -/
theorem eq_of_isChiral (h : IsChiral B θ) (hp' : IsPositiveTwist (RingHom.id ℂ) θ') :
    θ' = θ :=
  hp'.eq_of_isPremodular hp'.1 h.1 (isChiral_iff_isPositiveTwist.1 h).1

/-- The trivial automorphism of the identity functor is not the ribbon structure of a chiral
category: all twists would be `1` and the Gauss sum would be the dimension `∑ d_i²`, which
is its own positive square root only if it is `1`; then the central charge is `0`. -/
theorem not_isChiral_refl : ¬ IsChiral B (Iso.refl (𝟭 B)) := by
  intro h
  obtain ⟨hp, h0⟩ := isChiral_iff_isPositiveTwist.1 h
  have hfin : Finite (SimpleClass B) := SimpleClass.finite_of_isFiniteAbelian ℂ B
  have : Nonempty (SimpleClass B) := ⟨SimpleClass.unit ℂ B⟩
  obtain ⟨r, hr, hD⟩ := hp.exists_premodularDim_eq
  have hτ : gaussSum ℂ (Iso.refl (𝟭 B)) 1 = premodularDim ℂ (Iso.refl (𝟭 B)) := by
    rw [hp.1.gaussSum_eq, hp.1.premodularDim_eq, gaussSumAux, premodularDimAux]
    refine finsum_congr fun a => ?_
    have hX := IsLocallyFinite.bijective_algebraMap_end ℂ a.out
    have h1 : twistScalar ℂ (Iso.refl (𝟭 B)) a.out = 1 := by
      have h2 := twistScalar_smul_id ℂ (Iso.refl (𝟭 B)) hX
      have h3 : (1 : ℂ) • 𝟙 a.out = (Iso.refl (𝟭 B)).hom.app a.out := by simp
      exact hX.1 (by simpa [Algebra.algebraMap_eq_smul_one] using h2.trans h3.symm)
    rw [h1]
    simp
  have hmod := isModular_of_isChiral h
  have hs : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.2 hr).ne'
  have hξ : centralCharge (RingHom.id ℂ) (Iso.refl (𝟭 B)) = (Real.sqrt r : ℝ) := by
    rw [centralCharge_id, hτ, hD, Complex.ofReal_re, div_eq_iff hs, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hr.le]
  have hnorm : ‖centralCharge (RingHom.id ℂ) (Iso.refl (𝟭 B))‖ = 1 :=
    (hmod.isOfFinOrder_centralCharge hp).norm_eq_one
  rw [hξ, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r)] at hnorm
  apply h0
  rw [hmod.additiveCentralCharge_eq_zero_iff hp, hξ, hnorm, Complex.ofReal_one]

end General

/-! ### The choice of duals -/

section Duals

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [IsFusion ℂ B] [DaggerCategory B] [IsUnitaryModular B]

/-- Chirality with a choice `r` of right duals of the category. -/
def IsChiralWith (r : RightRigidCategory B) (θ : 𝟭 B ≅ 𝟭 B) : Prop :=
  IsChiral B θ

/-- The choice of duals does not matter: a unitary modular category that is chiral for one
choice of its right duals is chiral for every other choice, with the same ribbon structure. -/
theorem isChiralWith_iff (r₁ r₂ : RightRigidCategory B) (θ : 𝟭 B ≅ 𝟭 B) :
    IsChiralWith r₁ θ ↔ IsChiralWith r₂ θ := by
  have key : ∀ r r' : RightRigidCategory B, IsChiralWith r θ → IsChiralWith r' θ := by
    intro r r' h
    obtain ⟨hp, h0⟩ := (@isChiral_iff_isPositiveTwist B _ _ _ _ _ r _ _ _ θ).1 h
    refine (@isChiral_iff_isPositiveTwist B _ _ _ _ _ r' _ _ _ θ).2
      ⟨(isPositiveTwist_iff_of_rightRigid r r' θ).1 hp, ?_⟩
    rwa [← additiveCentralCharge_eq_of_rightRigid r r' θ]
  exact ⟨key r₁ r₂, key r₂ r₁⟩

end Duals

/-! ### Pointed examples: the three fermion category and the toric code -/

section Pointed

open VecG

/-- The three fermion category, the graded vector spaces of `ℤ/2 × ℤ/2` with the twists
`1, -1, -1, -1`, is chiral: its Gauss sum is `-2`, not the square root `2` of its dimension
`4`, and its central charge is `4` modulo `8`. -/
theorem isChiral_threeFermion :
    IsChiral (VecG ℂ (mulAbelianCocycles₃.toCocycle (threeFermionCocycle ℂ)))
        (twist (threeFermionCocycle ℂ)) ∧
      additiveCentralCharge (twist (threeFermionCocycle ℂ)) = ((4 : ℚ) : AddCircle (8 : ℚ)) :=
  ⟨isChiral_iff_isPositiveTwist.2 ⟨isPositiveTwist_twist _, by
    rw [additiveCentralCharge_twist_threeFermionCocycle]
    exact four_ne_zero_addCircle⟩, additiveCentralCharge_twist_threeFermionCocycle⟩

/-- The toric code, the graded vector spaces of `ℤ/2 × ℤ/2` with the twists `1, 1, 1, -1`, is
a unitary modular category with a ribbon structure of positive dimensions that is not chiral:
its Gauss sum is `2`, the square root of its dimension `4`, and its central charge is `0`. -/
theorem not_isChiral_toric :
    IsPositiveTwist (RingHom.id ℂ) (twist (toricCocycle ℂ)) ∧
      ¬ IsChiral (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)))
        (twist (toricCocycle ℂ)) :=
  ⟨isPositiveTwist_twist _, fun h => h.2.2 additiveCentralCharge_twist_toricCocycle⟩

/-- The ribbon structure must be the one of positive dimensions.  The toric code has a second
ribbon structure, with the twists `1, -1, -1, -1` and the dimensions `1, -1, -1, 1`, for which
the additive central charge is `4` modulo `8`; the toric code is not chiral with it, nor with
any automorphism of its identity functor. -/
theorem not_isChiral_toric_of_twist :
    IsPremodular ℂ toricParityTwist ∧
      additiveCentralCharge toricParityTwist = ((4 : ℚ) : AddCircle (8 : ℚ)) ∧
      ∀ θ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) ≅
          𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))),
        ¬ IsChiral (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) θ := by
  refine ⟨isPremodular_toricParityTwist, additiveCentralCharge_toricParityTwist, fun θ h => ?_⟩
  have e := eq_of_isChiral h (isPositiveTwist_twist (toricCocycle ℂ))
  rw [← e] at h
  exact h.2.2 additiveCentralCharge_twist_toricCocycle

end Pointed

/-! ### The matrix models -/

section Models

open VecG

open scoped PointedFusion.HMat PointedFusion.GMat

/-- On the matrix models of these two categories, with the Gauss sum and dimension of
`CategoryTheory.RibbonCategory`, the same verdicts: the three fermion category is chiral and its
Gauss sum is not the root of the dimension; for the toric code it is, and it is not chiral. -/
theorem isChiral_iff_models :
    (IsChiral (VecG ℂ (mulAbelianCocycles₃.toCocycle (threeFermionCocycle ℂ)))
        (twist (threeFermionCocycle ℂ)) ↔
      CategoryTheory.RibbonCategory.gaussSum ModularThreeFermion.ThreeFermion ≠
        (Real.sqrt (CategoryTheory.RibbonCategory.globalDim
          ModularThreeFermion.ThreeFermion).re : ℂ)) ∧
    (IsChiral (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)))
        (twist (toricCocycle ℂ)) ↔
      CategoryTheory.RibbonCategory.gaussSum ToricCodeDatum.ToricCode ≠
        (Real.sqrt (CategoryTheory.RibbonCategory.globalDim ToricCodeDatum.ToricCode).re : ℂ)) :=
  ⟨iff_of_true isChiral_threeFermion.1 ModularThreeFermion.gaussSum_ne_sqrt_globalDim.1,
    iff_of_false not_isChiral_toric.2 (not_not.2 ModularThreeFermion.gaussSum_ne_sqrt_globalDim.2)⟩

end Models

/-! ### The modular extensions of super vector spaces -/

section Sixteen

/-- Among the modular extensions of the category of super vector spaces, with any choice of
duals, the chiral ones are those whose braiding invariant is not `1`: the multiplicative
central charge of an extension is its braiding invariant, and the extension has a ribbon
structure of positive dimensions. -/
theorem exists_isChiral_iff_of_isInvariant (E : ModularExtension SVec.1)
    [RightRigidCategory E.carrier] {ξ : ℂ} (h : Sixteen.IsInvariant E.ι ξ) :
    (∃ θ : 𝟭 E.carrier ≅ 𝟭 E.carrier, IsChiral E.carrier θ) ↔ ξ ≠ 1 := by
  constructor
  · rintro ⟨θ, hθ⟩ h1
    obtain ⟨hp, h0⟩ := isChiral_iff_isPositiveTwist.1 hθ
    exact h0 ((E.isMinimalExtension.additiveCentralCharge_eq_zero_iff hp h).2 h1)
  · intro h1
    obtain ⟨θ, hp⟩ := E.isMinimalExtension.exists_isPositiveTwist
    exact ⟨θ, isChiral_iff_isPositiveTwist.2
      ⟨hp, fun h0 => h1 ((E.isMinimalExtension.additiveCentralCharge_eq_zero_iff hp h).1 h0)⟩⟩

/-- The sixteen standard modular extensions of the category of super vector spaces, one for
each sixteenth root of unity `ξ`: fifteen are chiral, and the one of `ξ = 1`, the class of the
toric code, is not. -/
theorem exists_isChiral_std_iff (ξ : {ξ : ℂ // ξ ^ 16 = 1})
    [RightRigidCategory (Sixteen.std ξ).carrier] :
    (∃ θ : 𝟭 (Sixteen.std ξ).carrier ≅ 𝟭 (Sixteen.std ξ).carrier,
      IsChiral (Sixteen.std ξ).carrier θ) ↔ ξ.1 ≠ 1 :=
  exists_isChiral_iff_of_isInvariant _ (Sixteen.hasType_std ξ).isInvariant

/-- The Ising categories are chiral: the standard modular extension of a primitive sixteenth
root of unity `ξ`, with the simple objects `1`, `ψ`, `σ` of dimensions `1`, `1`, `√2`, has a
ribbon structure for which it is chiral, and its multiplicative central charge is `ξ`. -/
theorem exists_isChiral_std_of_pow_eight (ξ : {ξ : ℂ // ξ ^ 16 = 1}) (h8 : ξ.1 ^ 8 = -1)
    [RightRigidCategory (Sixteen.std ξ).carrier] :
    ∃ θ : 𝟭 (Sixteen.std ξ).carrier ≅ 𝟭 (Sixteen.std ξ).carrier,
      IsChiral (Sixteen.std ξ).carrier θ ∧ centralCharge (RingHom.id ℂ) θ = ξ.1 := by
  have h1 : ξ.1 ≠ 1 := by
    intro h
    rw [h, one_pow] at h8
    norm_num at h8
  obtain ⟨θ, hθ⟩ := (exists_isChiral_std_iff ξ).2 h1
  exact ⟨θ, hθ, (Sixteen.std ξ).isMinimalExtension.centralCharge_eq_of_isPositiveTwist
    (isChiral_iff_isPositiveTwist.1 hθ).1 (Sixteen.hasType_std ξ).isInvariant⟩

end Sixteen

end TensorCat.ChiralSanity
