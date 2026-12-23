/-
Tests for the elliptic double.
-/
import Canon.QuantumGroup.QuantumDModule.EllipticDouble
import Canon.QuantumGroup.QuantumDModule.EllipticDouble.Coefficients.Sanity
import Canon.Lemmas.FurtherTheory.EllipticDouble.Action
import Canon.Lemmas.FurtherTheory.QuantumDModule.EllipticBasis
import Canon.Lemmas.FurtherTheory.QuantumDModule.QuantumDeterminant
import Canon.Lemmas.QuantumGroup.QuantumDModule.CyclicThreeFunctions
import Canon.Lemmas.QuantumGroup.QuantumDModule.FunctionRep
import Canon.Lemmas.QuantumGroup.QuantumDModule.ScalarEntry
import Canon.Lemmas.QuantumGroup.QuantumDModule.TrivialDoubleCommutative
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for `D_q(U)`

The three families of relations in matrix form and the absence of characters when the monodromy
is not trivial; the reflection equation and invertibility of both copies; multiplication is a
bijection of `O^A ⊗ O^B` onto `D_q(U)`; the quantum determinants of both copies are `1` for the
defining module of `U_t(sl_2)`; for `ℤ/3` with a non-degenerate bicharacter a module in which `B_W`
is not `1` and does not commute with `A_W`; the quantum torus that the entries at one-dimensional
modules generate, and its parameter for `ℤ/3`; the action of `U` on the canonical elements, by
conjugation for a group-like element.
-/

noncomputable section

namespace Hopf.RibbonCompletion.EllipticDouble.Sanity

universe u v

open TensorProduct
open Hopf.RibbonCompletion.FunctionRep (entry_lTensor)
open scoped Coalgebra

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)

variable {X Y : Type*} [Ring X] [Algebra k X] [Ring Y] [Algebra k Y]

/-- The matrix map of an algebra homomorphism. -/
def pushMatrix (φ : X →ₐ[k] Y) (W : Type*) [AddCommGroup W] [Module k W] :
    Module.End k W ⊗[k] X →ₐ[k] Module.End k W ⊗[k] Y :=
  Algebra.TensorProduct.map (AlgHom.id k _) φ

theorem pushMatrix_eq (φ : X →ₐ[k] Y) {W : Type*} [AddCommGroup W] [Module k W]
    (t : Module.End k W ⊗[k] X) : pushMatrix φ W t = φ.toLinearMap.lTensor _ t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a c ha hc => simp only [map_add, ha, hc]
  | tmul f x => rfl

theorem pushMatrix_tmul_one (φ : X →ₐ[k] Y) {W : Type*} [AddCommGroup W] [Module k W]
    (f : Module.End k W) : pushMatrix φ W (f ⊗ₜ[k] 1) = f ⊗ₜ[k] 1 := by
  simp [pushMatrix]

theorem pushMatrix_firstLeg (φ : X →ₐ[k] Y) {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (t : Module.End k V ⊗[k] X) :
    pushMatrix φ (V ⊗[k] W) (firstLeg k V W X t) = firstLeg k V W Y (pushMatrix φ V t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a c ha hc => simp only [map_add, ha, hc]
  | tmul f x => simp [pushMatrix, firstLeg]

theorem pushMatrix_secondLeg (φ : X →ₐ[k] Y) {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (t : Module.End k W ⊗[k] X) :
    pushMatrix φ (V ⊗[k] W) (secondLeg k V W X t) = secondLeg k V W Y (pushMatrix φ W t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a c ha hc => simp only [map_add, ha, hc]
  | tmul f x => simp [pushMatrix, secondLeg]

theorem matA_eq (W : FDRep k U) (hW : 𝓡.category W) :
    matA 𝓡 W hW = pushMatrix (proj 𝓡) W.V (generatorMatrix 𝓡 false W hW) :=
  (pushMatrix_eq _ _).symm

theorem matB_eq (W : FDRep k U) (hW : 𝓡.category W) :
    matB 𝓡 W hW = pushMatrix (proj 𝓡) W.V (generatorMatrix 𝓡 true W hW) :=
  (pushMatrix_eq _ _).symm

/-- An equality of generators entry by entry becomes one of matrices over `D_q(U)`. -/
theorem pushMatrix_eq_of_rel {W : Type u} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {s t : Module.End k W ⊗[k] TensorAlgebra k (𝓡.coefficientSpace × 𝓡.coefficientSpace)}
    (h : ∀ ω, Rel 𝓡 (entry _ ω s) (entry _ ω t)) :
    pushMatrix (proj 𝓡) W s = pushMatrix (proj 𝓡) W t := by
  refine lid_rTensor_ext fun ω => ?_
  rw [pushMatrix_eq, pushMatrix_eq]
  refine (entry_lTensor _ _ _).trans (Eq.trans ?_ (entry_lTensor _ _ _).symm)
  exact RingQuot.mkAlgHom_rel k (h ω)

/-- The unit of each copy: `A_k = 1` and `B_k = 1`. -/
theorem mat_trivial :
    matA 𝓡 (FDRep.trivial k U) 𝓡.trivial_mem = 1 ∧
      matB 𝓡 (FDRep.trivial k U) 𝓡.trivial_mem = 1 := by
  rw [matA_eq, matB_eq, ← map_one (pushMatrix (proj 𝓡) k)]
  exact ⟨pushMatrix_eq_of_rel 𝓡 fun ω => Or.inl ⟨false, ω, rfl, rfl⟩,
    pushMatrix_eq_of_rel 𝓡 fun ω => Or.inl ⟨true, ω, rfl, rfl⟩⟩

/-- The product of each copy: `A₁ R₁₂ A₂ = R₁₂ A_{V ⊗ W}`, and the same for `B`. -/
theorem mat_fusion (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) :
    firstLeg k V.V W.V _ (matA 𝓡 V hV) *
          ((𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] 1) *
          secondLeg k V.V W.V _ (matA 𝓡 W hW) =
        ((𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] 1) *
          matA 𝓡 (V.tensor W) (𝓡.tensor_mem V W hV hW) ∧
      firstLeg k V.V W.V _ (matB 𝓡 V hV) *
          ((𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] 1) *
          secondLeg k V.V W.V _ (matB 𝓡 W hW) =
        ((𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] 1) *
          matB 𝓡 (V.tensor W) (𝓡.tensor_mem V W hV hW) := by
  simp only [matA_eq, matB_eq, ← pushMatrix_firstLeg, ← pushMatrix_secondLeg,
    ← pushMatrix_tmul_one (proj 𝓡), ← map_mul]
  exact ⟨pushMatrix_eq_of_rel 𝓡 fun ω => Or.inr (Or.inl ⟨false, V, W, hV, hW, ω, rfl, rfl⟩),
    pushMatrix_eq_of_rel 𝓡 fun ω => Or.inr (Or.inl ⟨true, V, W, hV, hW, ω, rfl, rfl⟩)⟩

/-- The cross relation `R₂₁ B₁ R₁₂ A₂ = A₂ R₂₁ B₁ R₂₁⁻¹`. -/
theorem mat_cross (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) :
    ((𝓡.rMatrixSwap V W hV hW : Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] 1) *
        firstLeg k V.V W.V _ (matB 𝓡 V hV) *
        ((𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] 1) *
        secondLeg k V.V W.V _ (matA 𝓡 W hW) =
      secondLeg k V.V W.V _ (matA 𝓡 W hW) *
        ((𝓡.rMatrixSwap V W hV hW : Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] 1) *
        firstLeg k V.V W.V _ (matB 𝓡 V hV) *
        ((↑(𝓡.rMatrixSwap V W hV hW)⁻¹ : Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] 1) := by
  simp only [matA_eq, matB_eq, ← pushMatrix_firstLeg, ← pushMatrix_secondLeg,
    ← pushMatrix_tmul_one (proj 𝓡), ← map_mul]
  exact pushMatrix_eq_of_rel 𝓡 fun ω => Or.inr (Or.inr ⟨V, W, hV, hW, ω, rfl, rfl⟩)

/-- The entries of a matrix of generators are the generators at the matrix coefficients. -/
theorem entry_generatorMatrix (b : Bool) (W : FDRep k U) (hW : 𝓡.category W)
    (ω : Module.Dual k (Module.End k W.V)) :
    entry _ ω (generatorMatrix 𝓡 b W hW) = generator 𝓡 b (𝓡.coefficient W hW ω) := by
  rw [← entry_canonicalElement]
  unfold generatorMatrix
  generalize 𝓡.canonicalElement W hW = t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a c ha hc => simp only [map_add, ha, hc]
  | tmul f x => simp [entry]

/-- The matrix of generators at a character of the tensor algebra given by two elements of `U`. -/
theorem pushMatrix_lift_generatorMatrix (g h : U) (b : Bool) (W : FDRep k U)
    (hW : 𝓡.category W) :
    pushMatrix (TensorAlgebra.lift k (LinearMap.coprod
        (LinearMap.applyₗ g ∘ₗ 𝓡.coefficientSpace.subtype)
        (LinearMap.applyₗ h ∘ₗ 𝓡.coefficientSpace.subtype))) W.V (generatorMatrix 𝓡 b W hW) =
      W.ρ (cond b h g) ⊗ₜ[k] 1 := by
  refine lid_rTensor_ext fun ω => ?_
  have e : TensorProduct.lid k k (ω.rTensor k (W.ρ (cond b h g) ⊗ₜ[k] 1)) =
      ω (W.ρ (cond b h g)) := by simp
  rw [e, pushMatrix_eq, lid_rTensor_lTensor]
  refine (congrArg _ (entry_generatorMatrix 𝓡 b W hW ω)).trans ?_
  cases b
  · simp [generator, coefficient]
    rfl
  · simp [generator, coefficient]
    rfl

/-- When every R-matrix of the class is `1`, two group-like elements `g`, `h` give a character of
`D_q(U)`, `A_W ↦ ρ g` and `B_W ↦ ρ h`. -/
theorem exists_character_of_rMatrix_eq_one
    (h₁ : ∀ (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W),
      (𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) = 1)
    {g h : U} (hg : IsGroupLikeElem k g) (hh : IsGroupLikeElem k h) :
    ∃ χ : 𝓡.EllipticDouble →ₐ[k] k, ∀ (W : FDRep k U) (hW : 𝓡.category W),
      pushMatrix χ W.V (matA 𝓡 W hW) = W.ρ g ⊗ₜ[k] 1 ∧
        pushMatrix χ W.V (matB 𝓡 W hW) = W.ρ h ⊗ₜ[k] 1 := by
  have h₂ : ∀ (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W),
      𝓡.rMatrixSwap V W hV hW = 1 := by
    intro V W hV hW
    refine Units.ext ?_
    show ((TensorProduct.comm k W.V V.V).conjAlgEquiv k) (𝓡.rMatrix W V hW hV : _) = _
    rw [h₁, map_one]
    rfl
  let ev : U → (𝓡.coefficientSpace →ₗ[k] k) := fun u =>
    LinearMap.applyₗ u ∘ₗ 𝓡.coefficientSpace.subtype
  let φ : TensorAlgebra k (𝓡.coefficientSpace × 𝓡.coefficientSpace) →ₐ[k] k :=
    TensorAlgebra.lift k (LinearMap.coprod (ev g) (ev h))
  have hgen : ∀ (b : Bool) (W : FDRep k U) (hW : 𝓡.category W),
      pushMatrix φ W.V (generatorMatrix 𝓡 b W hW) = W.ρ (cond b h g) ⊗ₜ[k] 1 := fun b W hW =>
    pushMatrix_lift_generatorMatrix 𝓡 g h b W hW
  have hrel : ∀ ⦃x y⦄, Rel 𝓡 x y → φ x = φ y := by
    intro x y hxy
    have push : ∀ {W : Type u} [AddCommGroup W] [Module k W] (ω : Module.Dual k (Module.End k W))
        (t : Module.End k W ⊗[k] TensorAlgebra k (𝓡.coefficientSpace × 𝓡.coefficientSpace)),
        φ (entry _ ω t) = entry k ω (pushMatrix φ W t) := by
      intro W _ _ ω t
      rw [pushMatrix_eq, entry_lTensor]
      rfl
    rcases hxy with ⟨b, ω, rfl, rfl⟩ | ⟨b, V, W, hV, hW, ω, rfl, rfl⟩ |
      ⟨V, W, hV, hW, ω, rfl, rfl⟩
    · rw [push, push]
      refine congrArg _ ((hgen b _ 𝓡.trivial_mem).trans ?_)
      refine Eq.trans ?_ (map_one (pushMatrix φ k)).symm
      show _ = (1 : Module.End k k) ⊗ₜ[k] (1 : k)
      congr 1
      cases b
      · exact LinearMap.ext fun c => by simp [trivialRep, hg.counit_eq_one]
      · exact LinearMap.ext fun c => by simp [trivialRep, hh.counit_eq_one]
    · rw [push, push]
      simp only [map_mul, pushMatrix_firstLeg, pushMatrix_secondLeg, hgen,
        h₁, ← Algebra.TensorProduct.one_def, mul_one, one_mul]
      congr 1
      refine Eq.trans ?_ (hgen b (V.tensor W) (𝓡.tensor_mem V W hV hW)).symm
      have e : ∀ a : U, IsGroupLikeElem k a → tensorRep V.ρ W.ρ a =
          (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)) (V.ρ a ⊗ₜ[k] W.ρ a) := by
        intro a ha
        simp [tensorRep, ha.comul_eq_tmul_self]
      show _ = tensorRep V.ρ W.ρ (cond b h g) ⊗ₜ[k] 1
      cases b <;>
        simp [firstLeg, secondLeg, e g hg, e h hh, Algebra.TensorProduct.tmul_mul_tmul, ← map_mul]
    · rw [push, push]
      simp only [map_mul, pushMatrix_firstLeg, pushMatrix_secondLeg, hgen,
        h₁, h₂, inv_one, Units.val_one, ← Algebra.TensorProduct.one_def, mul_one, one_mul]
      congr 1
      simp [firstLeg, secondLeg, Algebra.TensorProduct.tmul_mul_tmul, ← map_mul]
  let χ : 𝓡.EllipticDouble →ₐ[k] k := RingQuot.liftAlgHom k ⟨φ, hrel⟩
  refine ⟨χ, fun W hW => ?_⟩
  have hcomp : ∀ t, pushMatrix χ W.V (pushMatrix (proj 𝓡) W.V t) = pushMatrix φ W.V t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a c ha hc => simp only [map_add, ha, hc]
    | tmul f x => exact congrArg (f ⊗ₜ[k] ·) (RingQuot.liftAlgHom_mkAlgHom_apply k φ hrel x)
  rw [matA_eq, matB_eq, hcomp, hcomp, hgen, hgen]
  exact ⟨rfl, rfl⟩

open Hopf.RibbonCompletion.Sanity in
/-- For a cocommutative `U` with `R = 1` every pair of group-like elements is a character. -/
theorem exists_character {U : Type v} [Ring U] [HopfAlgebra k U] [Coalgebra.IsCocomm k U]
    {g h : U} (hg : IsGroupLikeElem k g) (hh : IsGroupLikeElem k h) :
    ∃ χ : (trivialCompletion k U).EllipticDouble →ₐ[k] k, ∀ (W : FDRep k U),
      pushMatrix χ W.V (matA _ W trivial) = W.ρ g ⊗ₜ[k] 1 ∧
        pushMatrix χ W.V (matB _ W trivial) = W.ρ h ⊗ₜ[k] 1 := by
  obtain ⟨χ, hχ⟩ := exists_character_of_rMatrix_eq_one (trivialCompletion k U)
    (fun V W _ _ => (trivialCompletion_values V W).1) hg hh
  exact ⟨χ, fun W => hχ W trivial⟩

/-- The scalar of an endomorphism of the ground field. -/
def evalOne : Module.End k k →ₐ[k] k :=
  AlgHom.ofLinearMap (LinearMap.applyₗ (1 : k)) rfl fun f g => by
    show f (g 1) = f 1 * g 1
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

theorem evalOne_injective : Function.Injective (evalOne : Module.End k k →ₐ[k] k) :=
  fun _ _ h => LinearMap.ext_ring h

/-- The scalar of an endomorphism of `k ⊗ k`. -/
def evalTwo : Module.End k (k ⊗[k] k) →ₐ[k] k :=
  evalOne.comp ((TensorProduct.lid k k).conjAlgEquiv k).toAlgHom

theorem evalTwo_injective : Function.Injective (evalTwo : Module.End k (k ⊗[k] k) →ₐ[k] k) :=
  evalOne_injective.comp ((TensorProduct.lid k k).conjAlgEquiv k).injective

theorem evalTwo_map (f g : Module.End k k) :
    evalTwo (TensorProduct.map f g) = evalOne f * evalOne g := by
  show TensorProduct.lid k k (TensorProduct.map f g ((TensorProduct.lid k k).symm 1)) = f 1 * g 1
  simp

/-- The scalar of a matrix over `D_q(U)` at a one-dimensional module and a character. -/
def scalarMatrix (χ : X →ₐ[k] k) : Module.End k k ⊗[k] X →ₐ[k] k :=
  Algebra.TensorProduct.lift evalOne χ fun _ _ => Commute.all _ _

/-- The scalar of a matrix at a product of two one-dimensional modules and a character. -/
def scalarMatrixTwo (χ : X →ₐ[k] k) : Module.End k (k ⊗[k] k) ⊗[k] X →ₐ[k] k :=
  Algebra.TensorProduct.lift evalTwo χ fun _ _ => Commute.all _ _

theorem scalarMatrixTwo_legs (χ : X →ₐ[k] k) (t : Module.End k k ⊗[k] X) :
    scalarMatrixTwo χ (firstLeg k k k X t) = scalarMatrix χ t ∧
      scalarMatrixTwo χ (secondLeg k k k X t) = scalarMatrix χ t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a c ha hc => simp only [map_add, ha.1, ha.2, hc.1, hc.2, and_self]
  | tmul f x =>
    refine ⟨?_, ?_⟩
    · show evalTwo (TensorProduct.map f (1 : Module.End k k)) * χ x = evalOne f * χ x
      rw [evalTwo_map]
      simp [evalOne]
    · show evalTwo (TensorProduct.map (1 : Module.End k k) f) * χ x = evalOne f * χ x
      rw [evalTwo_map]
      simp [evalOne]

theorem scalarMatrix_eq (χ : X →ₐ[k] k) (t : Module.End k k ⊗[k] X) :
    scalarMatrix χ t = evalOne (TensorProduct.rid k _ (pushMatrix χ k t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a c ha hc => simp only [map_add, ha, hc]
  | tmul f x => simp [scalarMatrix, pushMatrix, mul_comm]

/-- A character of `D_q(U)` that is not zero on `A_Q` and on `B_P`, for one-dimensional modules
`P`, `Q`, forces the monodromy of `P` and `Q` to be `1`. -/
theorem monodromy_eq_one_of_character (f g : U →ₐ[k] k)
    (hP : 𝓡.category ⟨k, (Algebra.lmul k k).comp f⟩)
    (hQ : 𝓡.category ⟨k, (Algebra.lmul k k).comp g⟩) (χ : 𝓡.EllipticDouble →ₐ[k] k)
    (hx : pushMatrix χ k (matA 𝓡 ⟨k, (Algebra.lmul k k).comp g⟩ hQ) ≠ 0)
    (hy : pushMatrix χ k (matB 𝓡 ⟨k, (Algebra.lmul k k).comp f⟩ hP) ≠ 0) :
    (𝓡.rMatrixSwap ⟨k, (Algebra.lmul k k).comp f⟩ ⟨k, (Algebra.lmul k k).comp g⟩ hP hQ :
        Module.End k (k ⊗[k] k)) *
      (𝓡.rMatrix ⟨k, (Algebra.lmul k k).comp f⟩ ⟨k, (Algebra.lmul k k).comp g⟩ hP hQ :
        Module.End k (k ⊗[k] k)) = 1 := by
  have h := congrArg (scalarMatrixTwo χ) (mat_cross 𝓡 _ _ hP hQ)
  have hr : ∀ T : Module.End k (k ⊗[k] k),
      scalarMatrixTwo χ (T ⊗ₜ[k] (1 : 𝓡.EllipticDouble)) = evalTwo T := fun T => by
    simp [scalarMatrixTwo]
  have hx' : scalarMatrix χ (matA 𝓡 ⟨k, (Algebra.lmul k k).comp g⟩ hQ) ≠ 0 := by
    rw [scalarMatrix_eq]
    exact (map_ne_zero_iff _ evalOne_injective).2 ((LinearEquiv.map_ne_zero_iff _).2 hx)
  have hy' : scalarMatrix χ (matB 𝓡 ⟨k, (Algebra.lmul k k).comp f⟩ hP) ≠ 0 := by
    rw [scalarMatrix_eq]
    exact (map_ne_zero_iff _ evalOne_injective).2 ((LinearEquiv.map_ne_zero_iff _).2 hy)
  simp only [map_mul, hr, (scalarMatrixTwo_legs χ _).1, (scalarMatrixTwo_legs χ _).2] at h
  refine evalTwo_injective ?_
  have hu : evalTwo (𝓡.rMatrixSwap ⟨k, (Algebra.lmul k k).comp f⟩
      ⟨k, (Algebra.lmul k k).comp g⟩ hP hQ : Module.End k (k ⊗[k] k)) *
      evalTwo (↑(𝓡.rMatrixSwap ⟨k, (Algebra.lmul k k).comp f⟩
        ⟨k, (Algebra.lmul k k).comp g⟩ hP hQ)⁻¹ : Module.End k (k ⊗[k] k)) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  rw [map_mul, map_one]
  refine mul_right_cancel₀ (mul_ne_zero hx' hy') ?_
  rw [one_mul]
  linear_combination h + scalarMatrix χ (matA 𝓡 ⟨k, (Algebra.lmul k k).comp g⟩ hQ) *
    scalarMatrix χ (matB 𝓡 ⟨k, (Algebra.lmul k k).comp f⟩ hP) * hu

/-- Quantum tori: at one-dimensional modules `P`, `Q` on which the double braiding is `m` the entry
`a` of `A_Q` and the entry `b` of `B_P` satisfy `a b = m b a`. -/
theorem entry_matA_mul_entry_matB {f g : U →ₐ[k] k} {m : k}
    (hP : 𝓡.category ⟨k, (Algebra.lmul k k).comp f⟩)
    (hQ : 𝓡.category ⟨k, (Algebra.lmul k k).comp g⟩)
    (hm : (𝓡.rMatrixSwap _ _ hP hQ).val * (𝓡.rMatrix _ _ hP hQ).val = m • 1) :
    let a := entry _ (LinearMap.applyₗ 1) (matA 𝓡 _ hQ)
    let b := entry _ (LinearMap.applyₗ 1) (matB 𝓡 _ hP)
    a * b = m • (b * a) := by
  intro a b
  have h := congrArg (scalarEntryTwo _) (mat_cross 𝓡 _ _ hP hQ)
  rw [(scalarEntryTwo_cross hm _ _).1,
    (scalarEntryTwo_cross ((Units.mul_inv _).trans (one_smul k _).symm) _ _).2, one_smul,
    ← entry_endScalar, ← entry_endScalar] at h
  exact h.symm

open Hopf.RibbonCompletion.Sanity in
/-- The regular module of the group algebra of `ℤ/2`. -/
def cyclicTwoModule : FDRep ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) :=
  ⟨MonoidAlgebra ℚ (Multiplicative (ZMod 2)), Algebra.lmul ℚ _⟩

open Hopf.RibbonCompletion.Sanity in
/-- The two copies are different: a character takes `A_W` to the action of the generator and `B_W`
to `1`. -/
theorem matA_ne_matB_cyclicTwo :
    matA (trivialCompletion ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2)))) cyclicTwoModule trivial ≠
      matB (trivialCompletion ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))))
        cyclicTwoModule trivial := by
  intro e
  obtain ⟨χ, hχ⟩ := exists_character (k := ℚ) (U := MonoidAlgebra ℚ (Multiplicative (ZMod 2)))
    (g := MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 1) (h := 1)
    (MonoidAlgebra.isGroupLikeElem_of _) IsGroupLikeElem.one
  obtain ⟨hA, hB⟩ := hχ cyclicTwoModule
  rw [e, hB, map_one] at hA
  have hA' := congrArg (fun t => TensorProduct.rid ℚ _ t) hA
  simp only [TensorProduct.rid_tmul, one_smul] at hA'
  have h1 : (1 : MonoidAlgebra ℚ (Multiplicative (ZMod 2))) =
      MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 2)) 1 * 1 :=
    LinearMap.congr_fun hA' (1 : MonoidAlgebra ℚ (Multiplicative (ZMod 2)))
  rw [mul_one] at h1
  have h2 := congrArg (fun z => (MonoidAlgebra.basis (Multiplicative (ZMod 2)) ℚ).repr z 1) h1
  simp [MonoidAlgebra.one_def, ← MonoidAlgebra.basis_apply] at h2

/-- Each copy satisfies the reflection equation `R₂₁ A₁ R₁₂ A₂ = A₂ R₂₁ A₁ R₁₂`. -/
theorem mat_reflection {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]
    (𝓡 : RibbonCompletion k U) (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) :
    (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] (1 : 𝓡.EllipticDouble) *
          firstLeg k V.V W.V _ (matA 𝓡 V hV) * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
          secondLeg k V.V W.V _ (matA 𝓡 W hW) =
        secondLeg k V.V W.V _ (matA 𝓡 W hW) * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 *
          firstLeg k V.V W.V _ (matA 𝓡 V hV) * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 ∧
      (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] (1 : 𝓡.EllipticDouble) *
          firstLeg k V.V W.V _ (matB 𝓡 V hV) * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
          secondLeg k V.V W.V _ (matB 𝓡 W hW) =
        secondLeg k V.V W.V _ (matB 𝓡 W hW) * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 *
          firstLeg k V.V W.V _ (matB 𝓡 V hV) * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 :=
  ⟨(isFusionFamily_matA 𝓡).reflection V W hV hW, (isFusionFamily_matB 𝓡).reflection V W hV hW⟩

/-- The reflection equation `R₂₁ a₁ R₁₂ b₂ = b₂ R₂₁ a₁ R₁₂` for `a` at `V` and `b` at `W`. -/
def Reflects (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)
    (a : Module.End k V.V ⊗[k] 𝓡.EllipticDouble) (b : Module.End k W.V ⊗[k] 𝓡.EllipticDouble) :
    Prop :=
  (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 * firstLeg k V.V W.V _ a *
        (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 * secondLeg k V.V W.V _ b =
    secondLeg k V.V W.V _ b * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 *
      firstLeg k V.V W.V _ a * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1

/-- Each copy satisfies the reflection equation. -/
theorem reflects_mat (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) :
    Reflects 𝓡 V W hV hW (matA 𝓡 V hV) (matA 𝓡 W hW) ∧
      Reflects 𝓡 V W hV hW (matB 𝓡 V hV) (matB 𝓡 W hW) :=
  mat_reflection 𝓡 V W hV hW

/-- Both canonical elements are invertible. -/
theorem mat_isUnit {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]
    (𝓡 : RibbonCompletion k U) (V : FDRep k U) (hV : 𝓡.category V) :
    IsUnit (matA 𝓡 V hV) ∧ IsUnit (matB 𝓡 V hV) :=
  ⟨(isFusionFamily_matA 𝓡).isUnit V hV, (isFusionFamily_matB 𝓡).isUnit V hV⟩

/-- `D_q(U)` is `O^A ⊗ O^B`: every element is a sum of products `a b` of elements of the two copies
of `O`, in one way, for every ribbon Hopf algebra. -/
theorem bijective_mul {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]
    (𝓡 : RibbonCompletion k U) [𝓡.LOperators] :
    Function.Bijective (LinearMap.mul' k 𝓡.EllipticDouble ∘ₗ
      TensorProduct.map ((proj 𝓡).toLinearMap ∘ₗ generator 𝓡 false)
        ((proj 𝓡).toLinearMap ∘ₗ generator 𝓡 true)) :=
  FurtherTheory.bijective_mulGenerators 𝓡

open QuantumGroup FurtherTheory in
/-- For the standard structure of `U_t(sl_2)`, `t = q²`, and the defining module `V` with its basis
`e_2, e_1`, that starts with the lowest weight, the entries `a_ij` of `A_V` and `b_ij` of `B_V`
satisfy `a_11 a_22 - t² a_12 a_21 = 1` and `b_11 b_22 - t² b_12 b_21 = 1`. -/
theorem quantum_det_slTwo {k : Type u} [Field k] {q : kˣ} (hq : (q ^ (1 + 1)) ^ 2 ≠ 1)
    {𝓡 : RibbonCompletion k (SlN.Algebra 1 (q ^ (1 + 1)))} (h : SlN.IsStandard 1 q 𝓡) :
    let a := fun i j : Fin 2 => entry 𝓡.EllipticDouble (matrixEntry i.rev j.rev)
      (matA 𝓡 (SlN.definingRep 1 q hq) (SlN.category_definingRep h hq))
    let b := fun i j : Fin 2 => entry 𝓡.EllipticDouble (matrixEntry i.rev j.rev)
      (matB 𝓡 (SlN.definingRep 1 q hq) (SlN.category_definingRep h hq))
    a 0 0 * a 1 1 - ((q ^ (1 + 1) : kˣ) : k) ^ 2 • (a 0 1 * a 1 0) = 1 ∧
      b 0 0 * b 1 1 - ((q ^ (1 + 1) : kˣ) : k) ^ 2 • (b 0 1 * b 1 0) = 1 :=
  ⟨quantum_det hq h (isFusionFamily_matA 𝓡), quantum_det hq h (isFusionFamily_matB 𝓡)⟩

open Hopf.RibbonCompletion.Sanity in
/-- For `ℤ/3` with the R-matrix of a non-degenerate bicharacter, where `R₂₁ R ≠ 1`, the functions
on the group are a module over `D_q(U)` and the entries of `A` and `B` do not all commute. -/
theorem exists_cyclicThree_module {k : Type} [Field k] [Invertible (3 : k)] {ζ : k}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∃ (𝓡 : RibbonCompletion k (MonoidAlgebra k (Multiplicative (ZMod 3))))
      (W : FDRep k (MonoidAlgebra k (Multiplicative (ZMod 3)))) (hW : 𝓡.category W)
      (β : 𝓡.EllipticDouble →ₐ[k] Module.End k (Multiplicative (ZMod 3) → k))
      (ω₁ ω₂ : Module.Dual k (Module.End k W.V)),
      𝓡.IsFactorizable ∧
        ¬ Commute (β (entry _ ω₁ (matA 𝓡 W hW))) (β (entry _ ω₂ (matB 𝓡 W hW))) := by
  classical
  set A := MonoidAlgebra k (Multiplicative (ZMod 3))
  let 𝓡 := CyclicThree.completion hζ
  have hf : 𝓡.IsFactorizable :=
    (isFactorizable_ofRibbonElement_iff_isFactorizable (CyclicThree.isRibbonElement hζ)).2
      (Hopf.CyclicThree.isFactorizable_rMatrix_gen hζ)
  let W : FDRep k A := ⟨A, Algebra.lmul k A⟩
  obtain ⟨α, h₁, h₂, h₃⟩ := FunctionRep.exists_functionRep_commGroup 𝓡 (fun _ => trivial)
  obtain ⟨φ, hφ⟩ := exists_algHom (DiffOp.isFusionFamily_matA 𝓡) (DiffOp.isFusionFamily_matB 𝓡)
    (DiffOp.isCrossed_matA_matB 𝓡)
  have hentry : ∀ (X Y : Type) [Ring X] [Algebra k X] [Ring Y] [Algebra k Y] (f : X →ₐ[k] Y)
      (ω : Module.Dual k (Module.End k W.V)) (t : Module.End k W.V ⊗[k] X),
      f (entry X ω t) = entry Y ω (Algebra.TensorProduct.map (AlgHom.id k _) f t) := by
    intro X Y _ _ _ _ f ω t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul g x => simp [entry]
  -- the monodromy is a bijection from linear forms onto `U`, so the translation of `g` is an entry
  obtain ⟨e, he, hval⟩ := (isFactorizable_iff 𝓡).1 hf
  have hsurj : Function.Surjective e := by
    have : FiniteDimensional k A := Module.Finite.of_basis (MonoidAlgebra.basis _ k)
    have htop : 𝓡.coefficientSpace = ⊤ := coefficientSpace_eq_top _ fun _ => trivial
    have hd : Module.finrank k 𝓡.coefficientSpace = Module.finrank k A :=
      (LinearEquiv.ofTop _ htop).finrank_eq.trans Subspace.dual_finrank_eq
    have : FiniteDimensional k 𝓡.coefficientSpace :=
      Module.Finite.equiv (LinearEquiv.ofTop _ htop).symm
    have hiff := LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (K := k) (V := 𝓡.coefficientSpace) (V₂ := A) hd (f := e)
    exact hiff.1 he
  let g : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  obtain ⟨c, hc⟩ := hsurj (MonoidAlgebra.of k _ g)
  obtain ⟨W', hW', ω', hω'⟩ := (mem_coefficientSpace_iff 𝓡 _).1 c.2
  let ω₂ : Module.Dual k (Module.End k W.V) :=
    (ω' ∘ₗ W'.ρ.toLinearMap) ∘ₗ LinearMap.applyₗ (1 : A)
  have hω₂ : 𝓡.coefficient W trivial ω₂ = c := by
    refine Subtype.ext ?_
    rw [hω']
    refine LinearMap.ext fun x => ?_
    show ω' (W'.ρ (x * 1)) = ω' (W'.ρ x)
    rw [mul_one]
  let ω₁ : Module.Dual k (Module.End k W.V) :=
    (MonoidAlgebra.basis (Multiplicative (ZMod 3)) k).coord 1 ∘ₗ LinearMap.applyₗ (1 : A)
  refine ⟨𝓡, W, trivial, α.comp φ, ω₁, ω₂, hf, fun hcomm => ?_⟩
  have hA : (α.comp φ) (entry _ ω₁ (matA 𝓡 W trivial)) =
      α (entry _ ω₁ (DiffOp.matA 𝓡 W trivial)) := by
    rw [AlgHom.comp_apply, hentry _ _ φ, (hφ W trivial).1]
  have hB : (α.comp φ) (entry _ ω₂ (matB 𝓡 W trivial)) =
      FunctionRep.translation k _ (MonoidAlgebra.of k _ g) := by
    rw [AlgHom.comp_apply, hentry _ _ φ, (hφ W trivial).2, hentry _ _ α, h₃, ← hentry _ _]
    exact congrArg _ ((hval W trivial ω₂).symm.trans ((congrArg e hω₂).trans hc))
  rw [hA, hB] at hcomm
  have ht : ∀ (ψ : Multiplicative (ZMod 3) → k) (p : Multiplicative (ZMod 3)),
      FunctionRep.translation k _ (MonoidAlgebra.of k _ g) ψ p = ψ (g⁻¹ * p) := fun ψ p => by
    simp [FunctionRep.translation]
  have hω₁ : ∀ p, ω₁ (W.ρ (MonoidAlgebra.of k _ p)) = if p = 1 then 1 else 0 := fun p => by
    show (MonoidAlgebra.basis (Multiplicative (ZMod 3)) k).coord 1
      (MonoidAlgebra.single p 1 * 1) = _
    rw [mul_one, ← MonoidAlgebra.basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
  have key := congrArg (fun T : Module.End k (Multiplicative (ZMod 3) → k) =>
    T (fun _ => (1 : k)) (1 : Multiplicative (ZMod 3))) hcomm.eq
  simp only [Module.End.mul_apply, h₂, ht, hω₁, if_pos, mul_one] at key
  rw [if_neg (by decide)] at key
  exact one_ne_zero key

/-- For `ℤ/3` with the bicharacter `(a, b) ↦ ζ^(a b)` the entry `a` of `A_P` and the entry `b` of
`B_P` at the character `P : g ↦ ζ` satisfy `a b = ζ² b a ≠ 0`. -/
theorem quantum_torus_cyclicThree {k : Type} [Field k] [Invertible (3 : k)] {ζ : k}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    let a := entry _ (CyclicThree.scalar hζ)
      (matA (CyclicThree.completion hζ) (CyclicThree.characterModule hζ) trivial)
    let b := entry _ (CyclicThree.scalar hζ)
      (matB (CyclicThree.completion hζ) (CyclicThree.characterModule hζ) trivial)
    a * b = ζ ^ 2 • (b * a) ∧ a * b ≠ 0 := by
  intro a b
  refine ⟨entry_matA_mul_entry_matB (CyclicThree.completion hζ) _ _
    (CyclicThree.rMatrixSwap_mul_rMatrix_characterModule hζ trivial), ?_⟩
  obtain ⟨α, -⟩ := FunctionRep.exists_functionRep_commGroup (CyclicThree.completion hζ)
    fun _ => trivial
  obtain ⟨φ, -⟩ := exists_algHom (DiffOp.isFusionFamily_matA (CyclicThree.completion hζ))
    (DiffOp.isFusionFamily_matB _) (DiffOp.isCrossed_matA_matB _)
  have := (α.comp φ).toRingHom.domain_nontrivial
  have hu := mat_isUnit (CyclicThree.completion hζ) (CyclicThree.characterModule hζ) trivial
  have ha : IsUnit a := (congrArg IsUnit (entry_endScalar _)).mpr (hu.1.map (scalarEntry _))
  have hb : IsUnit b := (congrArg IsUnit (entry_endScalar _)).mpr (hu.2.map (scalarEntry _))
  exact (ha.mul hb).ne_zero

/-- The group algebra of a non-commutative finite group with `R = 1` has no injective
multiplicative map of its locally finite part into `D_q(U)`: a copy of that part there needs more
than a ribbon structure. -/
theorem not_exists_copy_group {k : Type u} [Field k] {G : Type v} [Group G] [Finite G] {g h : G}
    (hgh : g * h ≠ h * g) :
    ¬ ∃ f : HopfAlgebra.adLocallyFinitePart k (MonoidAlgebra k G) →ₗ[k]
        (RibbonCompletion.Sanity.trivialCompletion k (MonoidAlgebra k G)).EllipticDouble,
      Function.Injective f ∧ ∀ x y z : HopfAlgebra.adLocallyFinitePart k (MonoidAlgebra k G),
        (z : MonoidAlgebra k G) = x * y → f z = f x * f y :=
  EllipticDouble.trivialCompletion_not_exists_copy (a := MonoidAlgebra.of k G g)
    (b := MonoidAlgebra.of k G h) fun e => hgh (MonoidAlgebra.of_injective (by simpa using e))

/-- `U` acts on the canonical elements by `x ▷ A_W = S(x₁) A_W x₂`, and in the same way on `B_W`. -/
theorem act_mat {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]
    (𝓡 : RibbonCompletion k U) (W : FDRep k U) (hW : 𝓡.category W) (x : U) :
    (𝓡.EllipticDouble.2.1.act x).lTensor _ (matA 𝓡 W hW) = ∑ i ∈ (ℛ k x).index,
        W.ρ (HopfAlgebra.antipode k ((ℛ k x).left i)) ⊗ₜ[k] (1 : 𝓡.EllipticDouble) *
          matA 𝓡 W hW * W.ρ ((ℛ k x).right i) ⊗ₜ[k] 1 ∧
      (𝓡.EllipticDouble.2.1.act x).lTensor _ (matB 𝓡 W hW) = ∑ i ∈ (ℛ k x).index,
        W.ρ (HopfAlgebra.antipode k ((ℛ k x).left i)) ⊗ₜ[k] (1 : 𝓡.EllipticDouble) *
          matB 𝓡 W hW * W.ρ ((ℛ k x).right i) ⊗ₜ[k] 1 := by
  rw [FurtherTheory.EllipticAction.act_matA, FurtherTheory.EllipticAction.act_matB,
    ← (ℛ k x).eq, map_sum, map_sum]
  exact ⟨rfl, rfl⟩

/-- A group-like element `x` moves a homomorphism `χ` to the one with the matrices
`ρ(x)⁻¹ χ(A_W) ρ(x)` and `ρ(x)⁻¹ χ(B_W) ρ(x)`. -/
theorem map_act_groupLike {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]
    (𝓡 : RibbonCompletion k U) {Y : Type*} [Ring Y] [Algebra k Y] {x : U}
    (hx : IsGroupLikeElem k x) {χ χ' : 𝓡.EllipticDouble →ₐ[k] Y}
    (h : ∀ (W : FDRep k U) (hW : 𝓡.category W),
      pushMatrix χ' W.V (matA 𝓡 W hW) = W.ρ (HopfAlgebra.antipode k x) ⊗ₜ[k] 1 *
          pushMatrix χ W.V (matA 𝓡 W hW) * W.ρ x ⊗ₜ[k] 1 ∧
        pushMatrix χ' W.V (matB 𝓡 W hW) = W.ρ (HopfAlgebra.antipode k x) ⊗ₜ[k] 1 *
          pushMatrix χ W.V (matB 𝓡 W hW) * W.ρ x ⊗ₜ[k] 1) (d : 𝓡.EllipticDouble) :
    χ (𝓡.EllipticDouble.2.1.act x d) = χ' d := by
  have key : ∀ (W : FDRep k U) (c : Module.End k W.V ⊗[k] 𝓡.EllipticDouble)
      (ω : Module.Dual k (Module.End k W.V)),
      (𝓡.EllipticDouble.2.1.act x).lTensor _ c =
        FurtherTheory.EllipticAction.sandwich W c (Coalgebra.comul x) →
      pushMatrix χ' W.V c = W.ρ (HopfAlgebra.antipode k x) ⊗ₜ[k] 1 * pushMatrix χ W.V c *
        W.ρ x ⊗ₜ[k] 1 →
      χ (𝓡.EllipticDouble.2.1.act x (entry _ ω c)) = χ' (entry _ ω c) := by
    intro W c ω h₁ h₂
    rw [← entry_lTensor, h₁, hx.comul_eq_tmul_self, FurtherTheory.EllipticAction.sandwich_tmul]
    refine (entry_lTensor χ.toLinearMap ω _).symm.trans ?_
    refine Eq.trans ?_ (entry_lTensor χ'.toLinearMap ω _)
    rw [← pushMatrix_eq, ← pushMatrix_eq, h₂, map_mul (pushMatrix χ W.V),
      map_mul (pushMatrix χ W.V), pushMatrix_tmul_one, pushMatrix_tmul_one]
  induction d using FurtherTheory.EllipticAction.double_induction with
  | hA W hW ω => exact key W _ ω (FurtherTheory.EllipticAction.act_matA _ W hW _) (h W hW).1
  | hB W hW ω => exact key W _ ω (FurtherTheory.EllipticAction.act_matB _ W hW _) (h W hW).2
  | hs c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul,
      𝓡.EllipticDouble.2.1.act_one, hx.counit_eq_one, one_smul, map_one, map_one]
  | hadd c d hc hd => rw [map_add, map_add, map_add, hc, hd]
  | hmul c d hc hd =>
    rw [𝓡.EllipticDouble.2.1.act_mul, hx.comul_eq_tmul_self]
    simp [hc, hd]

open Hopf.RibbonCompletion.Sanity in
/-- The action of a non-commutative group is not trivial: a transposition moves an element. -/
theorem exists_act_ne_perm :
    ∃ d : (trivialCompletion ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).EllipticDouble,
      (trivialCompletion ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).EllipticDouble.2.1.act
        (MonoidAlgebra.single (Equiv.swap 0 1) 1) d ≠ d := by
  by_contra! h
  let x : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let g : Equiv.Perm (Fin 3) := finRotate 3
  obtain ⟨χ, hχ⟩ := exists_character (k := ℚ) (U := MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
    (g := MonoidAlgebra.single g 1) (h := 1) (MonoidAlgebra.isGroupLikeElem_of _)
    IsGroupLikeElem.one
  obtain ⟨χ', hχ'⟩ := exists_character (k := ℚ) (U := MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))
    (g := MonoidAlgebra.single (x⁻¹ * g * x) 1) (h := 1) (MonoidAlgebra.isGroupLikeElem_of _)
    IsGroupLikeElem.one
  have hS : HopfAlgebra.antipode ℚ (MonoidAlgebra.single x 1 :
      MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) = MonoidAlgebra.single x⁻¹ 1 := by simp
  have e : χ = χ' := AlgHom.ext fun d => by
    conv_lhs => rw [← h d]
    refine map_act_groupLike _ (MonoidAlgebra.isGroupLikeElem_of x) (fun W _ => ?_) d
    rw [(hχ W).1, (hχ W).2, (hχ' W).1, (hχ' W).2]
    change _ = W.ρ (HopfAlgebra.antipode ℚ (MonoidAlgebra.single x 1)) ⊗ₜ[ℚ] (1 : ℚ) * _ *
        W.ρ (MonoidAlgebra.single x 1) ⊗ₜ[ℚ] 1 ∧
      _ = W.ρ (HopfAlgebra.antipode ℚ (MonoidAlgebra.single x 1)) ⊗ₜ[ℚ] (1 : ℚ) * _ *
        W.ρ (MonoidAlgebra.single x 1) ⊗ₜ[ℚ] 1
    rw [hS]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, MonoidAlgebra.single_mul_single,
      mul_one, inv_mul_cancel, MonoidAlgebra.one_def, and_self]
  let W : FDRep ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) := ⟨_, Algebra.lmul ℚ _⟩
  have h₁ := (hχ W).1.symm.trans
    ((congrArg (pushMatrix · W.V (matA _ W trivial)) e).trans (hχ' W).1)
  have h₂ := LinearMap.congr_fun (congrArg (TensorProduct.rid ℚ _) h₁) 1
  simp only [TensorProduct.rid_tmul, one_smul] at h₂
  have h₃ : (MonoidAlgebra.single g 1 : MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) * 1 =
    MonoidAlgebra.single (x⁻¹ * g * x) 1 * 1 := h₂
  rw [mul_one, mul_one] at h₃
  have h₄ := congrArg (fun z => (MonoidAlgebra.basis (Equiv.Perm (Fin 3)) ℚ).repr z g) h₃
  have hne : x⁻¹ * g * x ≠ g := by decide
  simp [← MonoidAlgebra.basis_apply, hne] at h₄

end Hopf.RibbonCompletion.EllipticDouble.Sanity

end
