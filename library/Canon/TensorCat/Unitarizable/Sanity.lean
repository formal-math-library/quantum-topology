import Canon.TensorCat.Unitarizable
import Canon.TensorCat.Pseudounitary.Sanity
import Canon.TensorCat.Unitary.Sanity
import Canon.TensorCat.UnitaryEquivalence.Sanity
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.CStar.StandardPairing
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.GlobalDimSpherical

/-!
# Tests for unitarizable fusion categories

* Examples: Hilbert spaces of finite dimension and graded vector spaces twisted by a cocycle of
  absolute value one; the toric code as a unitary modular category.
* Non-examples: the conjugate Fibonacci category is a fusion category and is not unitarizable;
  super vector spaces are unitarizable and are not unitary modular, even up to equivalence.
* Properties: a C*-fusion category is unitarizable, both notions are invariant under the
  corresponding equivalences, and a unitarizable category is a pseudounitary fusion category.
-/

namespace TensorCat.UnitarizableSanity

universe v u

open CategoryTheory MonoidalCategory

open DaggerCategory

variable {X : Type u} [Category.{v} X] [Preadditive X] [Linear ℂ X] [MonoidalCategory X]
  {Y : Type u} [Category.{v} Y] [Preadditive Y] [Linear ℂ Y] [MonoidalCategory Y]

/-- A C*-fusion category is unitarizable. -/
theorem isUnitarizable_of_isCStarFusion [IsFusion ℂ X] [DaggerCategory X] [IsCStarFusion X] :
    IsUnitarizable X :=
  ⟨X, _, _, _, _, inferInstance, inferInstance, inferInstance,
    IsTensorEquivalent.refl ℂ X⟩

/-- A unitary modular category with positive dagger is one up to equivalence. -/
theorem isUnitarizableModular_of_isUnitaryModular [BraidedCategory X] [IsFusion ℂ X]
    [DaggerCategory X] [IsUnitaryModular X] [IsCStarFusion X] : IsUnitarizableModular X :=
  ⟨X, _, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsBraidedEquivalent.refl ℂ X⟩

/-- Unitarizability passes along tensor equivalences. -/
theorem isUnitarizable_of_isTensorEquivalent (h : IsTensorEquivalent ℂ X Y)
    (hX : IsUnitarizable X) : IsUnitarizable Y := by
  obtain ⟨U, iC, iP, iL, iM, iF, iD, hU, he⟩ := hX
  exact ⟨U, iC, iP, iL, iM, iF, iD, hU, he.trans h⟩

/-- Being unitary modular up to equivalence passes along braided equivalences. -/
theorem isUnitarizableModular_of_isBraidedEquivalent [BraidedCategory X] [BraidedCategory Y]
    (h : IsBraidedEquivalent ℂ X Y) (hX : IsUnitarizableModular X) :
    IsUnitarizableModular Y := by
  obtain ⟨U, iC, iP, iL, iM, iB, iF, iD, hU, hC, he⟩ := hX
  exact ⟨U, iC, iP, iL, iM, iB, iF, iD, hU, hC, he.trans h⟩

/-- A unitarizable category is a fusion category. -/
theorem isFusion_of_isUnitarizable (hX : IsUnitarizable X) : IsFusion ℂ X := by
  obtain ⟨U, _, _, _, _, _, _, _, he⟩ := hX
  exact he.isFusion

/-- A category that is unitary modular up to equivalence is unitarizable. -/
theorem isUnitarizable_of_isUnitarizableModular [BraidedCategory X]
    (hX : IsUnitarizableModular X) : IsUnitarizable X := by
  obtain ⟨U, iC, iP, iL, iM, iB, iF, iD, -, hC, he⟩ := hX
  exact ⟨U, iC, iP, iL, iM, iF, iD, hC, he.isTensorEquivalent⟩

/-- A category that is unitary modular up to equivalence has trivial Müger centre. -/
theorem hasTrivialMugerCenter_of_isUnitarizableModular [BraidedCategory X]
    (hX : IsUnitarizableModular X) : HasTrivialMugerCenter X := by
  obtain ⟨U, iC, iP, iL, iM, iB, iF, iD, hU, -, he⟩ := hX
  exact he.hasTrivialMugerCenter_iff.1 hU.hasTrivialMugerCenter

/-- In a C*-fusion category the squared norm of a simple object is the square of its
Frobenius–Perron dimension, so the two dimensions of the category agree. -/
theorem isPseudounitary_of_isCStarFusion [RightRigidCategory X] [IsFusion ℂ X] [DaggerCategory X]
    [IsCStarFusion X] : IsPseudounitary X := by
  refine ⟨inferInstance, ?_⟩
  have : Finite (SimpleClass X) := SimpleClass.finite_of_isFiniteAbelian ℂ X
  have := Fintype.ofFinite (SimpleClass X)
  rw [globalDim_eq_finsum ℂ, FPdimCat, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨b, p, hr, hl⟩ := exists_exactPairing_fpTrace a.out
  let := p
  let q : ExactPairing b a.out := daggerExactPairing a.out b
  have h₁ : Pivotal.rightTrace a.out b (𝟙 a.out) = (FPdim a.out : ℂ) • 𝟙 (𝟙_ X) := by
    rw [← fpTrace_id, ← hr]
    rfl
  have h₂ : Pivotal.leftTrace a.out b (𝟙 a.out) = (FPdim a.out : ℂ) • 𝟙 (𝟙_ X) := by
    rw [← fpTrace_id, ← hl]
    rfl
  rw [squaredNorm_eq_mul_of_exactPairing ℂ a.out b h₂ h₁, sq, Complex.ofReal_mul]

/-- A unitarizable category is pseudounitary, whatever right duals are chosen. -/
theorem isPseudounitary_of_isUnitarizable [RightRigidCategory X] (hX : IsUnitarizable X) :
    IsPseudounitary X := by
  obtain ⟨U, iC, iP, iL, iM, iF, iD, hU, he⟩ := hX
  let : RigidCategory U := IsMultitensor.rigidCategory ℂ U
  have : IsFusion ℂ X := he.isFusion
  obtain ⟨F, hF, hFt, hFe⟩ := id he
  have := hFt.1
  have := hFt.2.1
  exact PseudounitarySanity.isPseudounitary_of_equivalence F he
    isPseudounitary_of_isCStarFusion

/-- Example: finite-dimensional Hilbert spaces are unitarizable and, with the swap, unitary
modular up to equivalence. -/
theorem isUnitarizableModular_fdHilb :
    IsUnitarizable FdHilb ∧ IsUnitarizableModular FdHilb := by
  obtain ⟨D, hin, hD⟩ := UnitaryEquivalenceSanity.exists_isCStarFusion_fdHilb
  have hd : ∀ {A B : FdHilb} (f : A ⟶ B), D.dagger f = FdHilb.adjoint f := fun f =>
    LinearMap.ext fun y => ext_inner_left ℂ fun x =>
      (hin f x y).symm.trans (FdHilb.adjoint_inner_right f x y).symm
  let := D
  have := hD
  have hB : IsUnitaryModular FdHilb :=
    { hD.toIsUnitaryFusion with
      dagger_braiding := fun A B => (hd _).trans (FdHilb.adjoint_braiding_hom A B)
      hasTrivialMugerCenter := FdHilb.hasTrivialMugerCenter }
  exact ⟨isUnitarizable_of_isCStarFusion, isUnitarizableModular_of_isUnitaryModular⟩

section VecG

open VecG groupCohomology

/-- Example: graded vector spaces twisted by a cocycle of absolute value one are unitarizable. -/
theorem isUnitarizable_vecG {G : Type} [Group G] [Finite G] (ω : mulCocycles₃ G ℂˣ)
    [IsUnitaryCocycle ω] : IsUnitarizable (VecG ℂ ω) :=
  have := UnitaryEquivalenceSanity.isCStarFusion_vecG ω
  isUnitarizable_of_isCStarFusion

/-- Example: the toric code is unitary modular up to equivalence. -/
theorem isUnitarizableModular_toric :
    IsUnitarizableModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) :=
  have := UnitaryEquivalenceSanity.isCStarFusion_vecG
    (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))
  have := UnitarySanity.isUnitaryModular_toric
  isUnitarizableModular_of_isUnitaryModular

/-- Non-example: super vector spaces are unitarizable, and their Müger centre keeps them from
being unitary modular up to equivalence. -/
theorem not_isUnitarizableModular_sVec :
    IsUnitarizable (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) ∧
      ¬ IsUnitarizableModular (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))) :=
  ⟨isUnitarizable_vecG _, fun h =>
    not_hasTrivialMugerCenter_sVec ℂ (hasTrivialMugerCenter_of_isUnitarizableModular h)⟩

/-- Non-example: with the trivial braiding the fusion category of the toric code is tensor
equivalent to it and is not unitary modular up to equivalence, so the braiding matters. -/
theorem not_isUnitarizableModular_trivialBraiding :
    ¬ IsUnitarizableModular (VecG ℂ (mulAbelianCocycles₃.toCocycle
      (signCocycle ℂ (fun (_ _ : ZMod 2 × ZMod 2) => 0) (fun _ _ _ => (add_zero 0).symm)
        fun _ _ _ => (add_zero 0).symm))) := fun h => by
  have h1 := VecG.hasTrivialMugerCenter_iff.1 (hasTrivialMugerCenter_of_isUnitarizableModular h)
    (Multiplicative.ofAdd (1, 0)) (fun g => by simp [signCocycle_braid, zsign_zero])
  exact absurd (congrArg Multiplicative.toAdd h1) (by decide)

end VecG

open FSymbol.Fibonacci in
/-- Non-example: the conjugate Fibonacci category is a fusion category that is not unitarizable,
its global dimension `3 - φ` being less than its Frobenius–Perron dimension `2 + φ`. -/
theorem not_isUnitarizable_fib_conjugate :
    IsFusion ℂ (Fib conjugateDatum) ∧ ¬ IsUnitarizable (Fib conjugateDatum) := by
  obtain ⟨R, hF, hP⟩ := PseudounitarySanity.not_isPseudounitary_fib_conjugate
  exact ⟨hF, fun h => hP (isPseudounitary_of_isUnitarizable h)⟩

end TensorCat.UnitarizableSanity
