/-
Tests for Jordan's algebra of differential operators.
-/
import Canon.QuantumGroup.QuantumDModule.DiffOp
import Canon.Lemmas.Hopf.RepBraiding
import Canon.Lemmas.QuantumGroup.QuantumDModule.DiffOpCommutation
import Canon.Lemmas.QuantumGroup.QuantumDModule.DiffOpFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.DiffOpTranslation
import Canon.QuantumGroup.QuantumDModule.RibbonCompletion.Sanity
import Canon.QuantumGroup.QuantumDModule.EllipticDouble.Sanity
import Canon.Lemmas.QuantumGroup.QuantumDModule.EllipticDoubleLift
import Canon.Lemmas.QuantumGroup.QuantumDModule.FunctionRep
import Canon.Lemmas.QuantumGroup.QuantumDModule.DiffOpBasis

/-!
# Differential operators on a finite group

For a group algebra with `R = 1` Jordan's algebra acts on the functions on the group: a matrix
coefficient by multiplication and a group element by translation. In general the monodromy
matrices satisfy the reflection equation and the cross relation with the canonical ones.

For an abelian group the same module exists for every R-matrix. For `ℤ/3` with the R-matrix of a
non-degenerate bicharacter the generators fill all endomorphisms of the functions and `B_W` acts
by a matrix that is not `1`.

The last section has the generators in the form of the source: `A_W` as the canonical element of
the coaction of `A` on `W`, and, for an R-matrix in `U ⊗ U`, the rule that moves an element of `U`
past one of `A`.
-/

noncomputable section

namespace Hopf.RibbonCompletion.DiffOpSanity

universe u v w

open TensorProduct Hopf.RibbonCompletion.Sanity Hopf.RibbonCompletion.EllipticDouble.Sanity
open Hopf.RibbonCompletion.OfRibbonElement
open Hopf.RibbonCompletion.FunctionRep (entry_lTensor)

section General

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  [𝓡.LOperators]

/-- The unit and the product of `A`. -/
theorem matA_relations :
    DiffOp.matA 𝓡 (FDRep.trivial k U) 𝓡.trivial_mem = 1 ∧
      ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W),
        firstLeg k V.V W.V _ (DiffOp.matA 𝓡 V hV) *
            ((𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] 1) *
            secondLeg k V.V W.V _ (DiffOp.matA 𝓡 W hW) =
          ((𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] 1) *
            DiffOp.matA 𝓡 (V.tensor W) (𝓡.tensor_mem V W hV hW) :=
  ⟨(DiffOp.isFusionFamily_matA 𝓡).trivial, (DiffOp.isFusionFamily_matA 𝓡).fusion⟩

/-- `A` satisfies the reflection equation `R₂₁ A₁ R₁₂ A₂ = A₂ R₂₁ A₁ R₁₂`. -/
theorem matA_reflection (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) :
    (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] (1 : 𝓡.DiffOp) *
        firstLeg k V.V W.V _ (DiffOp.matA 𝓡 V hV) * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
        secondLeg k V.V W.V _ (DiffOp.matA 𝓡 W hW) =
      secondLeg k V.V W.V _ (DiffOp.matA 𝓡 W hW) * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 *
        firstLeg k V.V W.V _ (DiffOp.matA 𝓡 V hV) * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 :=
  (DiffOp.isFusionFamily_matA 𝓡).reflection V W hV hW

/-- `B` satisfies the reflection equation `R₂₁ B₁ R₁₂ B₂ = B₂ R₂₁ B₁ R₁₂`. -/
theorem matB_reflection (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) :
    (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] (1 : 𝓡.DiffOp) *
        firstLeg k V.V W.V _ (DiffOp.matB 𝓡 V hV) * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
        secondLeg k V.V W.V _ (DiffOp.matB 𝓡 W hW) =
      secondLeg k V.V W.V _ (DiffOp.matB 𝓡 W hW) * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 *
        firstLeg k V.V W.V _ (DiffOp.matB 𝓡 V hV) * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 :=
  (DiffOp.isFusionFamily_matB 𝓡).reflection V W hV hW

/-- The unit and the product of the family `B_W`: `B_V R B_W = R B_{V ⊗ W}`, as for `A`. -/
theorem matB_relations :
    DiffOp.matB 𝓡 (FDRep.trivial k U) 𝓡.trivial_mem = 1 ∧
      ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W),
        firstLeg k V.V W.V _ (DiffOp.matB 𝓡 V hV) *
            ((𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] 1) *
            secondLeg k V.V W.V _ (DiffOp.matB 𝓡 W hW) =
          ((𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] 1) *
            DiffOp.matB 𝓡 (V.tensor W) (𝓡.tensor_mem V W hV hW) :=
  ⟨(DiffOp.isFusionFamily_matB 𝓡).trivial, (DiffOp.isFusionFamily_matB 𝓡).fusion⟩

/-- The cross relation `R₂₁ B₁ R₁₂ A₂ = A₂ R₂₁ B₁ R₂₁⁻¹`, the form on `V ⊗ W` of Jordan's
`X₁ Y₂ = Y₂ X₁ T₁²`. -/
theorem matA_matB_cross (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) :
    (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] (1 : 𝓡.DiffOp) *
        firstLeg k V.V W.V _ (DiffOp.matB 𝓡 V hV) * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
        secondLeg k V.V W.V _ (DiffOp.matA 𝓡 W hW) =
      secondLeg k V.V W.V _ (DiffOp.matA 𝓡 W hW) * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 *
        firstLeg k V.V W.V _ (DiffOp.matB 𝓡 V hV) *
        ((𝓡.rMatrixSwap V W hV hW)⁻¹).val ⊗ₜ[k] 1 :=
  DiffOp.isCrossed_matA_matB 𝓡 V W hV hW

/-- `U` is mapped by an algebra homomorphism, which carries the monodromy matrix to `B_W`. -/
theorem exists_ofU :
    ∃ ι : U →ₐ[k] 𝓡.DiffOp, (∀ x, ι x = DiffOp.proj 𝓡 (DiffOp.generatorU 𝓡 x)) ∧
      ∀ W hW, DiffOp.matB 𝓡 W hW =
        Algebra.TensorProduct.map (AlgHom.id k _) ι (𝓡.monodromy W hW) :=
  ⟨DiffOp.ofU 𝓡, fun _ => rfl, fun _ _ => rfl⟩

/-- The relation `X₁ Y₂ = Y₂ X₁ T₁²` for every R-matrix. With the factor next to `D_U` second,
`X₁` is `A₂`, `Y₂ = T₁ Y₁ T₁` is `R₂₁ B₁ R₁₂` and `T₁²` is `R₂₁ R₁₂`. -/
theorem matA_mul_matB_relation (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) :
    let y₂ := (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] (1 : 𝓡.DiffOp) *
      firstLeg k V.V W.V _ (DiffOp.matB 𝓡 V hV) * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1
    let x₁ := secondLeg k V.V W.V _ (DiffOp.matA 𝓡 W hW)
    x₁ * y₂ = y₂ * x₁ * ((𝓡.rMatrixSwap V W hV hW).val * (𝓡.rMatrix V W hV hW).val) ⊗ₜ[k] 1 := by
  intro y₂ x₁
  have h := DiffOp.isCrossed_matA_matB 𝓡 V W hV hW
  have hs : ((𝓡.rMatrixSwap V W hV hW)⁻¹).val ⊗ₜ[k] (1 : 𝓡.DiffOp) *
      ((𝓡.rMatrixSwap V W hV hW).val * (𝓡.rMatrix V W hV hW).val) ⊗ₜ[k] 1 =
      (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← mul_assoc, Units.inv_mul, one_mul, one_mul]
  simp only [x₁, y₂]
  rw [h, mul_assoc _ _ (((𝓡.rMatrixSwap V W hV hW).val *
    (𝓡.rMatrix V W hV hW).val) ⊗ₜ[k] (1 : 𝓡.DiffOp)), hs]
  simp only [mul_assoc]

/-- The ribbon element gives the monodromy: `U` sits in `D_U` and `Δ(v) B_W = v ⊗ v`. This fixes
the order `R₂₁ R` of the two factors of `B_W`. -/
theorem comul_ribbon_mul_matB {R : U ⊗[k] U} {v : U} (hv : IsRibbonElement k R v)
    [(ofRibbonElement hv).LOperators] :
    ∃ ι : U →ₐ[k] (ofRibbonElement hv).DiffOp, Function.Injective ι ∧
      (∀ x, ι x = DiffOp.proj _ (DiffOp.generatorU _ x)) ∧
      ∀ W : FDRep k U, Algebra.TensorProduct.map W.ρ ι (Coalgebra.comul v) *
          DiffOp.matB (ofRibbonElement hv) W trivial = W.ρ v ⊗ₜ[k] ι v := by
  obtain ⟨ψ, hψ⟩ := DiffOp.exists_algHom_regular (ofRibbonElement hv)
  refine ⟨DiffOp.ofU _, fun x y h => by simpa [hψ] using congrArg (fun z => ψ z 1) h,
    fun _ => rfl, fun W => ?_⟩
  have hm : (ofRibbonElement hv).monodromy W trivial = leg W (TensorProduct.comm k U U R * R) :=
    LOperators.hasEnoughModules.ext_of_actOn (𝓡 := ofRibbonElement hv) fun Z hZ => by
      refine (actOn_monodromy _ W Z trivial hZ).trans ?_
      rw [actOn_leg, map_mul, ← (rMatrix_ofRibbonElement_eq hv W Z).1,
        ← (rMatrix_ofRibbonElement_eq hv W Z).2]
      rfl
  have e : ∀ t : U ⊗[k] U, Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V))
      (DiffOp.ofU (ofRibbonElement hv)) (Algebra.TensorProduct.map W.ρ (AlgHom.id k U) t) =
      Algebra.TensorProduct.map W.ρ (DiffOp.ofU (ofRibbonElement hv)) t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add p q hp hq => simp only [map_add, hp, hq]
  have hB : DiffOp.matB (ofRibbonElement hv) W trivial =
      Algebra.TensorProduct.map W.ρ (DiffOp.ofU (ofRibbonElement hv))
        (TensorProduct.comm k U U R * R) :=
    (congrArg _ hm).trans (e _)
  rw [hB, ← map_mul, hv.comul_mul]
  rfl

/-- Moving `y` past `A_W` conjugates it by the L-operator of `W`: where they do not commute,
`moveRight` of `1 ⊗ y` is not `A_W (1 ⊗ y)`. -/
theorem moveRight_ne (W : FDRep k U) (hW : 𝓡.category W) (y : U)
    (hy : ¬ Commute (𝓡.lPlus W hW : Module.End k W.V ⊗[k] U) (1 ⊗ₜ[k] y)) :
    DiffOp.moveRight 𝓡 W hW (1 ⊗ₜ[k] y) ≠
      DiffOp.generatorMatrix 𝓡 W hW *
        (DiffOp.generatorU 𝓡).lTensor _ ((1 : Module.End k W.V) ⊗ₜ[k] y) := by
  intro h
  let φ : TensorAlgebra k (𝓡.coefficientSpace × U) →ₐ[k] U :=
    TensorAlgebra.lift k (LinearMap.coprod
      ((LinearMap.toSpanSingleton k U 1) ∘ₗ LinearMap.applyₗ (1 : U) ∘ₗ Submodule.subtype _)
      LinearMap.id)
  have hgen : pushMatrix φ W.V (DiffOp.generatorMatrix 𝓡 W hW) = 1 := by
    refine lid_rTensor_ext fun ω => ?_
    rw [pushMatrix_eq]
    refine (entry_lTensor _ _ _).trans ?_
    have e : entry (TensorAlgebra k (𝓡.coefficientSpace × U)) ω
        (DiffOp.generatorMatrix 𝓡 W hW) =
        TensorAlgebra.ι k ((entry _ ω (𝓡.canonicalElement W hW), (0 : U))) := by
      unfold DiffOp.generatorMatrix
      generalize 𝓡.canonicalElement W hW = t
      induction t using TensorProduct.induction_on with
      | zero =>
        simp only [map_zero, Prod.mk_zero_zero]
      | add a b ha hb =>
        simp only [map_add, ha, hb]
        rw [← map_add, Prod.mk_add_mk, add_zero]
      | tmul f x => simp [entry]; rw [← map_smul, Prod.smul_mk, smul_zero]
    rw [e]
    simp only [φ, AlgHom.toLinearMap_apply, TensorAlgebra.lift_ι_apply,
      LinearMap.coprod_apply, LinearMap.comp_apply, map_zero, add_zero, Submodule.coe_subtype,
      LinearMap.applyₗ_apply_apply, entry_canonicalElement_apply, map_one,
      LinearMap.toSpanSingleton_apply, Algebra.TensorProduct.one_def]
    simp
  have hU : ∀ z : Module.End k W.V ⊗[k] U,
      pushMatrix φ W.V ((DiffOp.generatorU 𝓡).lTensor _ z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul f x => simp [pushMatrix, φ, DiffOp.generatorU]
  have h' := congrArg (pushMatrix φ W.V) h
  simp only [DiffOp.moveRight, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    LinearMap.comp_apply, LinearMap.mul_apply', LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
    AlgHom.toLinearMap_apply, HopfAlgebra.antipode_one, map_one, map_mul, hgen, hU,
    ← Algebra.TensorProduct.one_def, one_mul] at h'
  refine hy ?_
  set L := 𝓡.lPlus W hW
  have h'' := congrArg ((L : Module.End k W.V ⊗[k] U) * ·) h'
  simp only [← mul_assoc, Units.mul_inv, one_mul] at h''
  exact h''.symm

/-- `D_U` receives `D_q(U)`: its matrices `A_W` and `(ρ_W ⊗ id)(R₂₁ R)` are the images of the
canonical matrices of the two copies of `O`. -/
theorem exists_ellipticDouble_hom :
    ∃ φ : 𝓡.EllipticDouble →ₐ[k] 𝓡.DiffOp, ∀ (W : FDRep k U) (hW : 𝓡.category W),
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) φ
          (EllipticDouble.matA 𝓡 W hW) = DiffOp.matA 𝓡 W hW ∧
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V)) φ
          (EllipticDouble.matB 𝓡 W hW) = DiffOp.matB 𝓡 W hW :=
  EllipticDouble.exists_algHom (DiffOp.isFusionFamily_matA 𝓡) (DiffOp.isFusionFamily_matB 𝓡)
    (DiffOp.isCrossed_matA_matB 𝓡)

/-- `A_W L⁻¹` carries the action of `U` on the last factor to the diagonal action on
`W ⊗ D_U`. -/
theorem diagonal_intertwines (W : FDRep k U) (hW : 𝓡.category W) (x : U) :
    let P := DiffOp.matA 𝓡 W hW * Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V))
      (DiffOp.ofU 𝓡) ↑(𝓡.lPlus W hW)⁻¹
    QuantumDModule.diagHom k W.ρ (DiffOp.ofU 𝓡) x * P =
      P * ((1 : Module.End k W.V) ⊗ₜ[k] DiffOp.ofU 𝓡 x) :=
  DiffOp.diagHom_mul_matA_inv 𝓡 W hW x

/-- `D_U` is `A ⊗ U`: multiplication of the generators in `A` with those in `U` is a linear
bijection. -/
theorem bijective_mul : Function.Bijective
    (LinearMap.mul' k 𝓡.DiffOp ∘ₗ TensorProduct.map
      ((DiffOp.proj 𝓡).toLinearMap ∘ₗ TensorAlgebra.ι k ∘ₗ LinearMap.inl k 𝓡.coefficientSpace U)
      ((DiffOp.proj 𝓡).toLinearMap ∘ₗ TensorAlgebra.ι k ∘ₗ LinearMap.inr k 𝓡.coefficientSpace U)) :=
  DiffOp.bijective_mul_ofA_ofU 𝓡

end General

section Group

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]

/-- The functions on a finite group form a module over `D_U` of the group algebra with `R = 1`. -/
theorem exists_functionRep :
    ∃ α : (trivialCompletion k (MonoidAlgebra k G)).DiffOp →ₐ[k] Module.End k (G → k),
      (∀ (g : G) (ψ : G → k) (p : G),
        α (DiffOp.proj _ (DiffOp.generatorU _ (MonoidAlgebra.of k G g))) ψ p = ψ (g⁻¹ * p)) ∧
      ∀ (W : FDRep k (MonoidAlgebra k G)) (ω : Module.Dual k (Module.End k W.V)) (ψ : G → k)
        (p : G), α (entry _ ω (DiffOp.matA _ W trivial)) ψ p =
          ω (W.ρ (MonoidAlgebra.of k G p)) * ψ p :=
  FunctionRep.exists_functionRep_of_commute _ (fun _ => trivial)
    (fun V W _ _ _ => by rw [(trivialCompletion_values V W).1]; exact Commute.one_right _)
    fun W _ y => Commute.one_left ((1 : Module.End k W.V) ⊗ₜ[k] y)

/-- In that module, where `R = 1`, `A_W` multiplies by the coefficients and `B_W` is `1`. -/
theorem exists_functionRep_matB :
    ∃ α : (trivialCompletion k (MonoidAlgebra k G)).DiffOp →ₐ[k] Module.End k (G → k),
      ∀ (W : FDRep k (MonoidAlgebra k G)),
        Algebra.TensorProduct.map (AlgHom.id k _) α (DiffOp.matB _ W trivial) = 1 ∧
        ∀ (ω : Module.Dual k (Module.End k W.V)) (ψ : G → k) (p : G),
          α (entry _ ω (DiffOp.matA _ W trivial)) ψ p =
            ω (W.ρ (MonoidAlgebra.of k G p)) * ψ p := by
  obtain ⟨α, -, h₂⟩ := exists_functionRep (k := k) (G := G)
  refine ⟨α, fun W => ⟨?_, h₂ W⟩⟩
  rw [show DiffOp.matB (trivialCompletion k (MonoidAlgebra k G)) W trivial =
    Algebra.TensorProduct.map (AlgHom.id k _) (DiffOp.ofU _) (1 * 1) from rfl,
    mul_one, map_one, map_one]

/-- In `D_U` of a group algebra the group elements do not commute with the coefficients. -/
theorem not_commute_generators {g : G} (W : FDRep k (MonoidAlgebra k G))
    (ω : Module.Dual k (Module.End k W.V))
    (hω : ω (W.ρ (MonoidAlgebra.of k G g)) ≠ ω 1) :
    ¬ Commute (DiffOp.proj (trivialCompletion k (MonoidAlgebra k G))
        (DiffOp.generatorU _ (MonoidAlgebra.of k G g⁻¹)))
      (entry _ ω (DiffOp.matA (trivialCompletion k (MonoidAlgebra k G)) W trivial)) := by
  intro h
  classical
  obtain ⟨α, h₁, h₂⟩ := exists_functionRep (k := k) (G := G)
  have e := congrArg (fun T : Module.End k (G → k) => T (Pi.single g 1) (1 : G))
    (h.map α).eq
  simp only [Module.End.mul_apply, h₁, h₂] at e
  simp at e
  refine hω ?_
  rw [MonoidAlgebra.of_apply, e, ← MonoidAlgebra.one_def, map_one]

end Group

section Abelian

variable {k : Type u} [Field k] {G : Type u} [CommGroup G]

/-- For a finite abelian group and any ribbon completion on all modules the functions are a module
over `D_U` in which every endomorphism comes from `D_U`. -/
theorem exists_surjective_functionRep [Fintype G] (𝓡 : RibbonCompletion k (MonoidAlgebra k G))
    [𝓡.LOperators] (hall : ∀ W, 𝓡.category W) :
    ∃ α : 𝓡.DiffOp →ₐ[k] Module.End k (G → k), Function.Surjective α ∧
      ∀ (g : G) (ψ : G → k) (p : G),
        α (DiffOp.proj 𝓡 (DiffOp.generatorU 𝓡 (MonoidAlgebra.of k G g))) ψ p = ψ (g⁻¹ * p) :=
  let ⟨α, h₁, h₂, _⟩ := FunctionRep.exists_functionRep_commGroup 𝓡 hall
  ⟨α, FunctionRep.functionRep_surjective 𝓡 hall α h₁ h₂, h₁⟩

end Abelian

section CyclicThree

variable {k : Type} [Field k] [Invertible (3 : k)] {ζ : k}

/-- For `ℤ/3` with a non-degenerate bicharacter `D_U` and `D_q(U)` act on the three functions
with a non-trivial `B_W`: all endomorphisms come from `D_U`, and `B_W` of the regular module is
not `1`. -/
theorem exists_cyclicThree (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∃ (𝓡 : RibbonCompletion k (MonoidAlgebra k (Multiplicative (ZMod 3)))) (_ : 𝓡.LOperators)
      (W : FDRep k (MonoidAlgebra k (Multiplicative (ZMod 3)))) (hW : 𝓡.category W)
      (α : 𝓡.DiffOp →ₐ[k] Module.End k (Multiplicative (ZMod 3) → k))
      (β : 𝓡.EllipticDouble →ₐ[k] Module.End k (Multiplicative (ZMod 3) → k)),
      𝓡.IsFactorizable ∧ Function.Surjective α ∧
        pushMatrix α W.V (DiffOp.matB 𝓡 W hW) ≠ 1 ∧
        pushMatrix α W.V (DiffOp.matA 𝓡 W hW) = pushMatrix β W.V (EllipticDouble.matA 𝓡 W hW) ∧
        pushMatrix α W.V (DiffOp.matB 𝓡 W hW) = pushMatrix β W.V (EllipticDouble.matB 𝓡 W hW) ∧
        DiffOp.matB 𝓡 W hW ≠ 1 ∧ EllipticDouble.matB 𝓡 W hW ≠ 1 := by
  set A := MonoidAlgebra k (Multiplicative (ZMod 3))
  let 𝓡 := CyclicThree.completion hζ
  let W : FDRep k A := ⟨A, Algebra.lmul k A⟩
  obtain ⟨α, h₁, h₂, h₃⟩ := FunctionRep.exists_functionRep_commGroup 𝓡 (fun _ => trivial)
  obtain ⟨φ, hφ⟩ := exists_ellipticDouble_hom 𝓡
  have hm : 𝓡.monodromy W trivial ≠ 1 := by
    intro h
    have key : ∀ r : A ⊗[k] A,
        (LinearMap.applyₗ (R := k) (1 : A)).rTensor A (leg W r) = r := fun r => by
      induction r using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul a b => simp [leg, W]
    rw [show 𝓡.monodromy W trivial = leg W (TensorProduct.comm k A A (Hopf.CyclicThree.rMatrix k ζ
      (Hopf.CyclicThree.gen k)) * Hopf.CyclicThree.rMatrix k ζ (Hopf.CyclicThree.gen k)) from
      (map_mul (leg W) _ _).symm] at h
    have e := (key _).symm.trans
      ((congrArg _ (h.trans (map_one (leg W)).symm)).trans (key 1))
    exact Hopf.CyclicThree.comm_rMatrix_mul_rMatrix_mul_self_ne_one k hζ (by rw [e, one_mul])
  have hT : ∀ x : A, FunctionRep.translation k _ x (Pi.single 1 1) = ⇑x.coeff := fun x => by
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      funext p
      simp [FunctionRep.translation, MonoidAlgebra.coeff_single, Finsupp.single_apply,
        Pi.single_apply, inv_mul_eq_one]
    | add a b ha hb => simp [map_add, ha, hb]
    | smul r a ha => simp [map_smul, ha]
  have hB : pushMatrix α W.V (DiffOp.matB 𝓡 W trivial) ≠ 1 := by
    intro h
    refine hm (lid_rTensor_ext fun ω => MonoidAlgebra.ext (DFunLike.coe_injective ?_))
    rw [← hT, ← hT]
    refine congrArg (fun T : Module.End k (_ → k) => T (Pi.single 1 1)) ?_
    have e := congrArg (entry _ ω) ((h₃ W).symm.trans h)
    rw [← map_one (Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V))
      (FunctionRep.translation k (Multiplicative (ZMod 3))))] at e
    have hl : ∀ t : Module.End k W.V ⊗[k] A,
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k W.V))
          (FunctionRep.translation k (Multiplicative (ZMod 3))) t =
        (FunctionRep.translation k (Multiplicative (ZMod 3))).toLinearMap.lTensor _ t := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul f x => rfl
    rw [hl, hl, entry_lTensor, entry_lTensor] at e
    exact e
  have hA : ∀ (t : Module.End k W.V ⊗[k] 𝓡.EllipticDouble),
      pushMatrix (α.comp φ) W.V t =
        pushMatrix α W.V (Algebra.TensorProduct.map (AlgHom.id k _) φ t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul f x => rfl
  refine ⟨𝓡, inferInstance, W, trivial, α, α.comp φ,
    (isFactorizable_ofRibbonElement_iff_isFactorizable _).2
      (Hopf.CyclicThree.isFactorizable_rMatrix_gen hζ),
    FunctionRep.functionRep_surjective 𝓡 _ α h₁ h₂, hB, ?_, ?_, fun h => hB (by rw [h, map_one]),
    fun h => ?_⟩
  · rw [hA, (hφ W trivial).1]
  · rw [hA, (hφ W trivial).2]
  · refine hB ?_
    rw [← (hφ W trivial).2, h, map_one, map_one]

end CyclicThree

section Injective

universe uk uU

variable {k : Type uk} {U : Type uU} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  [𝓡.LOperators]

/-- For every ribbon completion `D_U` acts on `U` with `U` acting by left multiplication, so it
contains a copy of `U`; in particular it is not zero. -/
theorem ofU_injective : Function.Injective (DiffOp.ofU 𝓡) ∧ (1 : 𝓡.DiffOp) ≠ 0 := by
  obtain ⟨ψ, hψ⟩ := DiffOp.exists_algHom_regular 𝓡
  have hinj : Function.Injective (DiffOp.ofU 𝓡) := fun x y h => by
    simpa [hψ] using congrArg (fun z => ψ z 1) h
  refine ⟨hinj, fun h => ?_⟩
  have h1 : (1 : U) = 0 := hinj (by rw [map_one, map_zero, h])
  simpa using congrArg (Coalgebra.counit (R := k)) h1

end Injective

end Hopf.RibbonCompletion.DiffOpSanity

namespace Supplements.DiffOpSanity

/-! ### The generators in the form of the source -/

universe u v

open TensorProduct Hopf Hopf.RibbonCompletion Hopf.RibbonCompletion.OfRibbonElement
open Hopf.RibbonCompletion.FunctionRep (entry_lTensor)

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

/-- `A_W` is the canonical element of the coaction of `A` on `W`: for a basis `e` of `W` it takes
`w` to `∑ eᵢ ⊗ eᵢ* w`, where `f w` in `A` is the matrix coefficient `u ↦ f (u w)`. -/
theorem matA_coaction (𝓡 : RibbonCompletion k U) [𝓡.LOperators] (W : Hopf.FDRep k U)
    (hW : 𝓡.category W) {ι : Type*} [Fintype ι] (e : Module.Basis ι k W.V) (w : W.V) :
    (LinearMap.applyₗ w).rTensor 𝓡.DiffOp (DiffOp.matA 𝓡 W hW) = ∑ i, e i ⊗ₜ[k] DiffOp.proj 𝓡
      (TensorAlgebra.ι k (𝓡.coefficient W hW (e.coord i ∘ₗ LinearMap.applyₗ w), 0)) := by
  classical
  have h : ∀ t : Module.End k W.V ⊗[k] 𝓡.DiffOp, (LinearMap.applyₗ w).rTensor 𝓡.DiffOp t =
      ∑ i, e i ⊗ₜ[k] entry 𝓡.DiffOp (e.coord i ∘ₗ LinearMap.applyₗ w) t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, tmul_add, Finset.sum_add_distrib]
    | tmul f x =>
      simp only [LinearMap.rTensor_tmul, LinearMap.applyₗ_apply_apply, entry, LinearMap.comp_apply,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul, tmul_smul, smul_tmul', ← sum_tmul,
        Module.Basis.coord_apply, e.sum_repr]
  refine (h _).trans (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
  refine (entry_lTensor _ _ _).trans (congrArg (DiffOp.proj 𝓡) ?_)
  exact lid_rTensor_canonicalElement 𝓡 (TensorAlgebra.ι k ∘ₗ LinearMap.inl k _ _) W hW _

/-- The rule for moving `x` in `U` past `a` in `A` in the form of the source, for
`R = ∑ r⁺ᵢ ⊗ r⁻ᵢ` in `U ⊗ U`: `x a = ∑ ((x₍₁₎ ⊗ S(r⁺ⱼ) r⁺ᵢ) ▷ a) r⁻ⱼ x₍₂₎ r⁻ᵢ`. Here `a f w` is the
matrix coefficient of `f` and `w`, which `y ⊗ z` takes to that of `f ∘ S(y)` and `z w`. -/
theorem ofU_mul_coefficient {R : U ⊗[k] U} {v : U} (hv : IsRibbonElement k R v)
    [(ofRibbonElement hv).LOperators] {ι κ : Type*} (s : Finset ι) (p q : ι → U)
    (hR : R = ∑ i ∈ s, p i ⊗ₜ[k] q i) (W : Hopf.FDRep k U) (f : Module.Dual k W.V) (w : W.V) (x : U)
    (t : Finset κ) (x₁ x₂ : κ → U) (hx : Coalgebra.comul x = ∑ c ∈ t, x₁ c ⊗ₜ[k] x₂ c) :
    let a (g : Module.Dual k W.V) (z : W.V) : (ofRibbonElement hv).DiffOp :=
      entry _ (g ∘ₗ LinearMap.applyₗ z) (DiffOp.matA _ W trivial)
    DiffOp.ofU _ x * a f w = ∑ c ∈ t, ∑ j ∈ s, ∑ i ∈ s,
      a (f ∘ₗ W.ρ (HopfAlgebra.antipode k (x₁ c)))
          (W.ρ (HopfAlgebra.antipode k (p j) * p i) w) *
        DiffOp.ofU _ (q j * x₂ c * q i) :=
  DiffOp.ofU_mul_coefficient hv s p q hR W f w x t x₁ x₂ hx

end Supplements.DiffOpSanity

end
