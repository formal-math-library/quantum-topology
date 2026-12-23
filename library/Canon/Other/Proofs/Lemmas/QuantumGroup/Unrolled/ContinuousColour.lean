import Canon.Other.Proofs.Lemmas.Analysis.ContinuousLinearFamily
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Braiding
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Twist
import Canon.Other.Proofs.QuantumGroup.Unrolled.Ribbon
import Canon.Other.Proofs.QuantumInvariant.SignedObject
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Continuous families of weight modules

A family of weight modules with bases is continuous at a parameter when the basis vectors have
continuous weights and `E` and `F` have continuous coordinates. Duals of such families are
continuous, and so are their braidings, twists and the two pairs of duality morphisms. The modules
of highest weight form such a family in their parameter.

## Main definitions

* `Canon.UnrolledWeightModule.IsContinuousColour`
* `Canon.UnrolledWeightModule.IsContinuousMorphism`

## Main results

* `Canon.UnrolledWeightModule.IsContinuousColour.dual`,
  `Canon.UnrolledWeightModule.IsContinuousColour.braiding`,
  `Canon.UnrolledWeightModule.IsContinuousColour.twist`
* `Canon.UnrolledWeightModule.isContinuousColour_highestWeightModule`,
  `Canon.UnrolledWeightModule.exists_isContinuousColour_const`
-/

noncomputable section

open CategoryTheory MonoidalCategory ExactPairing
open scoped TensorProduct Topology

namespace Canon

namespace UnrolledQuantumGroup

/-- The power `q ^ x` is continuous. -/
theorem continuousAt_qPow (r : ℕ) {A : Type*} [TopologicalSpace A] {a₀ : A} {f : A → ℂ}
    (hf : ContinuousAt f a₀) : ContinuousAt (fun a => qPow r (f a)) a₀ := by
  simp only [qPow]
  exact ((continuousAt_const.mul hf).div_const _).cexp

end UnrolledQuantumGroup

namespace UnrolledWeightModule

open UnrolledQuantumGroup

variable {r : ℕ} [r.AtLeastTwo] {A : Type*} [TopologicalSpace A] {a₀ : A} {ι κ ρ σ : Type*}
  {X Y Z W : A → UnrolledWeightModule r}
  {bX : ∀ a, Module.Basis ι ℂ (X a).obj} {bY : ∀ a, Module.Basis κ ℂ (Y a).obj}
  {bZ : ∀ a, Module.Basis ρ ℂ (Z a).obj} {bW : ∀ a, Module.Basis σ ℂ (W a).obj}

/-- A family of morphisms of weight modules with bases is continuous at `a₀`. -/
def IsContinuousMorphism (a₀ : A) (bX : ∀ a, Module.Basis ι ℂ (X a).obj)
    (bY : ∀ a, Module.Basis κ ℂ (Y a).obj) (f : ∀ a, X a ⟶ Y a) : Prop :=
  IsContinuousFamily a₀ bX bY fun a => linearMap (f a)

theorem IsContinuousMorphism.comp [Fintype κ] {f : ∀ a, X a ⟶ Y a} {g : ∀ a, Y a ⟶ Z a}
    (hf : IsContinuousMorphism a₀ bX bY f) (hg : IsContinuousMorphism a₀ bY bZ g) :
    IsContinuousMorphism a₀ bX bZ fun a => f a ≫ g a :=
  IsContinuousFamily.comp hg hf

theorem isContinuousMorphism_id : IsContinuousMorphism a₀ bX bX fun a => 𝟙 (X a) :=
  isContinuousFamily_id

theorem IsContinuousMorphism.inverse [Fintype ι] [Fintype κ] {f : ∀ a, X a ≅ Y a}
    (h : IsContinuousMorphism a₀ bX bY fun a => (f a).hom) :
    IsContinuousMorphism a₀ bY bX fun a => (f a).inv :=
  IsContinuousFamily.inverse h
    (fun a => congrArg (fun g : Y a ⟶ Y a => linearMap g) (f a).inv_hom_id)
    fun a => congrArg (fun g : X a ⟶ X a => linearMap g) (f a).hom_inv_id

/-- The basis of a tensor product of modules. -/
def tensorBasis {U V : UnrolledWeightModule r} (b : Module.Basis ι ℂ U.obj)
    (b' : Module.Basis κ ℂ V.obj) : Module.Basis (ι × κ) ℂ (U ⊗ V).obj :=
  b.tensorProduct b'

theorem tensorBasis_apply {U V : UnrolledWeightModule r} (b : Module.Basis ι ℂ U.obj)
    (b' : Module.Basis κ ℂ V.obj) (i : ι) (j : κ) :
    tensorBasis b b' (i, j) = (b i ⊗ₜ[ℂ] b' j : U.obj ⊗[ℂ] V.obj) :=
  Module.Basis.tensorProduct_apply b b' i j

theorem tensorBasis_repr_tmul {U V : UnrolledWeightModule r} (b : Module.Basis ι ℂ U.obj)
    (b' : Module.Basis κ ℂ V.obj) (x : U.obj) (y : V.obj) (i : ι) (j : κ) :
    (tensorBasis b b').repr (x ⊗ₜ[ℂ] y : U.obj ⊗[ℂ] V.obj) (i, j) = b'.repr y j * b.repr x i :=
  Module.Basis.tensorProduct_repr_tmul_apply b b' x y i j

variable (r) in
/-- The basis of the unit module. -/
def unitBasis : Module.Basis Unit ℂ (𝟙_ (UnrolledWeightModule r)).obj :=
  Module.Basis.singleton Unit ℂ

theorem unitBasis_apply (u : Unit) : unitBasis r u = (1 : ℂ) :=
  Module.Basis.singleton_apply Unit ℂ u

theorem IsContinuousMorphism.tensorHom {f : ∀ a, X a ⟶ Z a} {g : ∀ a, Y a ⟶ W a}
    (hf : IsContinuousMorphism a₀ bX bZ f) (hg : IsContinuousMorphism a₀ bY bW g) :
    IsContinuousMorphism a₀ (fun a => tensorBasis (bX a) (bY a))
      (fun a => tensorBasis (bZ a) (bW a)) fun a => f a ⊗ₘ g a :=
  IsContinuousFamily.map hf hg

theorem IsContinuousMorphism.whiskerLeft {g : ∀ a, Y a ⟶ W a}
    (hg : IsContinuousMorphism a₀ bY bW g) :
    IsContinuousMorphism a₀ (fun a => tensorBasis (bX a) (bY a))
      (fun a => tensorBasis (bX a) (bW a)) fun a => X a ◁ g a := by
  simpa only [id_tensorHom] using (isContinuousMorphism_id (bX := bX)).tensorHom hg

theorem IsContinuousMorphism.whiskerRight {f : ∀ a, X a ⟶ Z a}
    (hf : IsContinuousMorphism a₀ bX bZ f) :
    IsContinuousMorphism a₀ (fun a => tensorBasis (bX a) (bY a))
      (fun a => tensorBasis (bZ a) (bY a)) fun a => f a ▷ Y a := by
  simpa only [tensorHom_id] using hf.tensorHom (isContinuousMorphism_id (bX := bY))

theorem isContinuousMorphism_associator_inv :
    IsContinuousMorphism a₀ (fun a => tensorBasis (bX a) (tensorBasis (bY a) (bZ a)))
      (fun a => tensorBasis (tensorBasis (bX a) (bY a)) (bZ a))
      fun a => (α_ (X a) (Y a) (Z a)).inv :=
  isContinuousFamily_of_map_basis (fun i => ((i.1, i.2.1), i.2.2)) fun a i => by
    obtain ⟨i, j, k⟩ := i
    rw [tensorBasis_apply, tensorBasis_apply, tensorBasis_apply, tensorBasis_apply]
    rfl

theorem isContinuousMorphism_rightUnitor :
    IsContinuousMorphism a₀ (fun a => tensorBasis (bX a) (unitBasis r)) bX
      fun a => (ρ_ (X a)).hom :=
  isContinuousFamily_of_map_basis Prod.fst fun a i => by
    obtain ⟨i, u⟩ := i
    rw [tensorBasis_apply, unitBasis_apply]
    exact (TensorProduct.rid_tmul (bX a i) (1 : ℂ)).trans (one_smul ℂ _)

theorem isContinuousMorphism_rightUnitor_inv :
    IsContinuousMorphism a₀ bX (fun a => tensorBasis (bX a) (unitBasis r))
      fun a => (ρ_ (X a)).inv :=
  isContinuousFamily_of_map_basis (fun i => (i, ())) fun a i => by
    rw [tensorBasis_apply, unitBasis_apply]
    rfl

theorem isContinuousMorphism_leftUnitor_inv :
    IsContinuousMorphism a₀ bX (fun a => tensorBasis (unitBasis r) (bX a))
      fun a => (λ_ (X a)).inv :=
  isContinuousFamily_of_map_basis (fun i => ((), i)) fun a i => by
    rw [tensorBasis_apply, unitBasis_apply]
    rfl

/-! ### Continuous colours -/

/-- A family of weight modules with bases is continuous at `a₀`: the basis consists of weight
vectors with continuous weights and `E` and `F` have continuous coordinates. -/
def IsContinuousColour (a₀ : A) (X : A → UnrolledWeightModule r)
    (bX : ∀ a, Module.Basis ι ℂ (X a).obj) : Prop :=
  ∃ μ : A → ι → ℂ, (∀ i, ContinuousAt (fun a => μ a i) a₀) ∧
    (∀ a i, bX a i ∈ weightSpace (X a).obj (μ a i)) ∧
    IsContinuousFamily a₀ bX bX (fun a => (X a).obj.action E) ∧
    IsContinuousFamily a₀ bX bX (fun a => (X a).obj.action F)

/-- The action of the elements whose action on a basis of weight vectors is diagonal and
continuous. -/
theorem isContinuousFamily_diagonal {T : ∀ a, (X a).obj →ₗ[ℂ] (X a).obj} {c : A → ι → ℂ}
    (hc : ∀ i, ContinuousAt (fun a => c a i) a₀) (h : ∀ a i, T a (bX a i) = c a i • bX a i) :
    IsContinuousFamily a₀ bX bX T := fun i j => by
  classical
  simp only [h, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
    smul_eq_mul]
  exact (hc i).mul continuousAt_const

theorem isContinuousFamily_action_pow [Fintype ι] {u : UnrolledQuantumGroup.Carrier r}
    (hu : IsContinuousFamily a₀ bX bX fun a => (X a).obj.action u) :
    ∀ n : ℕ, IsContinuousFamily a₀ bX bX fun a => (X a).obj.action (u ^ n)
  | 0 => isContinuousFamily_id.congr fun a i => by simp
  | n + 1 => (hu.comp (isContinuousFamily_action_pow hu n)).congr fun a i => by
    simp [pow_succ', map_mul]

namespace IsContinuousColour

theorem action_K_pow (h : IsContinuousColour a₀ X bX) (n : ℕ) :
    IsContinuousFamily a₀ bX bX fun a => (X a).obj.action (K ^ n) :=
  let ⟨_, hμ, hb, _⟩ := h
  isContinuousFamily_diagonal (fun i => continuousAt_qPow r (continuousAt_const.mul (hμ i)))
    fun a i => UnrolledQuantumGroup.action_K_pow (X a).property (hb a i) n

theorem action_Kinv (h : IsContinuousColour a₀ X bX) :
    IsContinuousFamily a₀ bX bX fun a => (X a).obj.action Kinv :=
  let ⟨_, hμ, hb, _⟩ := h
  isContinuousFamily_diagonal (fun i => continuousAt_qPow r (hμ i).neg)
    fun a i => (X a).property.action_Kinv (hb a i)

theorem action_antipode_E [Fintype ι] (h : IsContinuousColour a₀ X bX) :
    IsContinuousFamily a₀ bX bX fun a => (X a).obj.action (HopfAlgebra.antipode ℂ
      (E : UnrolledQuantumGroup.Carrier r)) := by
  have hK := h.action_Kinv
  obtain ⟨_, -, -, hE, -⟩ := h
  refine ((hE.comp hK).smul (continuousAt_const (y := (-1 : ℂ)))).congr fun a i => ?_
  simp [antipode_E, map_mul]

theorem action_antipode_F [Fintype ι] (h : IsContinuousColour a₀ X bX) :
    IsContinuousFamily a₀ bX bX fun a => (X a).obj.action (HopfAlgebra.antipode ℂ
      (F : UnrolledQuantumGroup.Carrier r)) := by
  have hK := h.action_K_pow 1
  obtain ⟨_, -, -, -, hF⟩ := h
  refine ((hK.comp hF).smul (continuousAt_const (y := (-1 : ℂ)))).congr fun a i => ?_
  simp [antipode_F, map_mul]

theorem action_antipode_F_pow [Fintype ι] (h : IsContinuousColour a₀ X bX) :
    ∀ n : ℕ, IsContinuousFamily a₀ bX bX fun a => (X a).obj.action (HopfAlgebra.antipode ℂ
      (F ^ n : UnrolledQuantumGroup.Carrier r))
  | 0 => isContinuousFamily_id.congr fun a i => by simp [HopfAlgebra.antipode_one]
  | n + 1 => ((h.action_antipode_F_pow n).comp h.action_antipode_F).congr fun a i => by
    simp [pow_succ', HopfAlgebra.antipode_mul_antidistrib, map_mul]

end IsContinuousColour

/-- The dual basis of the dual module. -/
def dualModuleBasis [Fintype ι] {U : UnrolledWeightModule r} (b : Module.Basis ι ℂ U.obj) :
    Module.Basis ι ℂ (Uᘁ).obj :=
  open scoped Classical in b.dualBasis

theorem dualModuleBasis_apply [Fintype ι] {U : UnrolledWeightModule r}
    (b : Module.Basis ι ℂ U.obj) (i : ι) :
    (dualModuleBasis b i : Module.Dual ℂ U.obj) = b.coord i := by
  classical
  exact congrFun b.coe_dualBasis i

theorem dualModuleBasis_repr [Fintype ι] {U : UnrolledWeightModule r}
    (b : Module.Basis ι ℂ U.obj) (φ : Module.Dual ℂ U.obj) (i : ι) :
    (dualModuleBasis b).repr φ i = φ (b i) := by
  classical
  exact b.dualBasis_repr φ i

/-- Transposes of continuous families are continuous on the duals. -/
theorem isContinuousFamily_transpose [Fintype ι] {u : UnrolledQuantumGroup.Carrier r}
    (hu : IsContinuousFamily a₀ bX bX fun a => (X a).obj.action (HopfAlgebra.antipode ℂ u)) :
    IsContinuousFamily a₀ (fun a => dualModuleBasis (bX a)) (fun a => dualModuleBasis (bX a))
      fun a => ((X a)ᘁ).obj.action u := fun i j =>
  (hu j i).congr (Filter.Eventually.of_forall fun a => by
    refine Eq.trans ?_ (dualModuleBasis_repr (bX a) _ j).symm
    show _ = DFunLike.coe (F := Module.Dual ℂ (X a).obj) (dualModuleBasis (bX a) i)
      ((X a).obj.action (HopfAlgebra.antipode ℂ u) (bX a j))
    rw [dualModuleBasis_apply, Module.Basis.coord_apply])

/-- The dual of a continuous family is continuous. -/
theorem IsContinuousColour.dual [Fintype ι] (h : IsContinuousColour a₀ X bX) :
    IsContinuousColour a₀ (fun a => (X a)ᘁ) fun a => dualModuleBasis (bX a) := by
  have hE := h.action_antipode_E
  have hF := h.action_antipode_F
  obtain ⟨μ, hμ, hb, -, -⟩ := h
  refine ⟨fun a i => -μ a i, fun i => (hμ i).neg, fun a i => ?_,
    isContinuousFamily_transpose hE, isContinuousFamily_transpose hF⟩
  classical
  have key : ((bX a).coord i).comp
      ((X a).obj.action (HopfAlgebra.antipode ℂ (H : UnrolledQuantumGroup.Carrier r))) =
      (-μ a i) • (bX a).coord i := (bX a).ext fun j => by
    simp only [LinearMap.comp_apply, antipode_H, map_neg, LinearMap.neg_apply,
      mem_weightSpace.1 (hb a j), map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    split_ifs with e <;> simp [*]
  have hd : ∀ φ : Module.Dual ℂ (X a).obj, φ = (bX a).coord i →
      (φ : ((X a)ᘁ).obj) ∈ weightSpace ((X a)ᘁ).obj (-μ a i) := fun φ e =>
    mem_weightSpace.2 (by subst e; exact key)
  exact hd _ (dualModuleBasis_apply (bX a) i)

/-- The braiding of two continuous families is continuous. -/
theorem IsContinuousColour.braiding [Fintype ι] [Fintype κ] (hX : IsContinuousColour a₀ X bX)
    (hY : IsContinuousColour a₀ Y bY) :
    IsContinuousMorphism a₀ (fun a => tensorBasis (bX a) (bY a))
      (fun a => tensorBasis (bY a) (bX a)) fun a => (β_ (X a) (Y a)).hom := by
  obtain ⟨μ, hμ, hb, hE, -⟩ := hX
  obtain ⟨ν, hν, hb', -, hF⟩ := hY
  rintro ⟨i, j⟩ ⟨l, k⟩
  have e : (fun a => ((tensorBasis (bY a) (bX a)).repr (linearMap (β_ (X a) (Y a)).hom
      (tensorBasis (bX a) (bY a) (i, j)))) (l, k)) = fun a => ∑ n ∈ Finset.range r,
      rMatrixCoeff r n * qPow r ((μ a i + 2 * n) * (ν a j - 2 * n) / 2) *
        ((bX a).repr ((X a).obj.action (E ^ n) (bX a i)) k *
          (bY a).repr ((Y a).obj.action (F ^ n) (bY a j)) l) := funext fun a => by
    rw [tensorBasis_apply]
    refine (congrArg (fun v => (tensorBasis (bY a) (bX a)).repr v (l, k))
      (rMatrixBraiding_tmul (hb a i) (hb' a j))).trans ?_
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      tensorBasis_repr_tmul, smul_eq_mul]
  rw [e]
  exact tendsto_finsetSum _ fun n _ => ((continuousAt_const.mul (continuousAt_qPow r
    ((((hμ i).add continuousAt_const).mul ((hν j).sub continuousAt_const)).div_const _))).mul
      ((isContinuousFamily_action_pow hE n i k).mul (isContinuousFamily_action_pow hF n j l)))

/-- The inverse braiding of two continuous families is continuous. -/
theorem IsContinuousColour.braiding_inv [Fintype ι] [Fintype κ] (hX : IsContinuousColour a₀ X bX)
    (hY : IsContinuousColour a₀ Y bY) :
    IsContinuousMorphism a₀ (fun a => tensorBasis (bY a) (bX a))
      (fun a => tensorBasis (bX a) (bY a)) fun a => (β_ (X a) (Y a)).inv :=
  (hX.braiding hY).inverse

/-- The coevaluation of a family of modules is continuous. -/
theorem isContinuousMorphism_coevaluation [Fintype ι] :
    IsContinuousMorphism a₀ (fun _ => unitBasis r)
      (fun a => tensorBasis (bX a) (dualModuleBasis (bX a))) fun a => η_ (X a) (X a)ᘁ := by
  classical
  rintro ⟨⟩ ⟨i, j⟩
  refine (continuousAt_const (y := if i = j then (1 : ℂ) else 0)).congr
    (Filter.Eventually.of_forall fun a => ?_)
  have e : coevaluation ℂ (X a).obj 1 =
      ∑ k, bX a k ⊗ₜ[ℂ] ((bX a).coord k : Module.Dual ℂ (X a).obj) := by
    apply ((dualTensorHomEquiv ℂ (X a).obj (X a).obj).injective.comp
      (TensorProduct.comm ℂ (X a).obj _).injective)
    show dualTensorHom ℂ _ _ (TensorProduct.comm ℂ _ _ _) =
      dualTensorHom ℂ _ _ (TensorProduct.comm ℂ _ _ _)
    refine LinearMap.ext fun v => ?_
    refine Eq.trans ?_ ((bX a).sum_repr v |>.symm.trans ?_)
    · simpa [coevaluation_apply_one, dualTensorHom_apply] using
        (Module.Basis.ofVectorSpace ℂ (X a).obj).sum_repr v
    · simp [map_sum, dualTensorHom_apply]
  have e' : linearMap (η_ (X a) (X a)ᘁ) (unitBasis r ()) =
      ∑ k, tensorBasis (bX a) (dualModuleBasis (bX a)) (k, k) := by
    rw [unitBasis_apply]
    refine e.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [tensorBasis_apply]
    exact congrArg (bX a k ⊗ₜ[ℂ] ·) (dualModuleBasis_apply (bX a) k).symm
  simp only [e', map_sum, Finsupp.finsetSum_apply, Module.Basis.repr_self, Finsupp.single_apply,
    Prod.mk.injEq]
  split_ifs with h
  · subst h; simp
  · exact (Finset.sum_eq_zero fun k _ => if_neg fun hk => h (hk.1.symm.trans hk.2)).symm

/-- The evaluation of a family of modules is continuous. -/
theorem isContinuousMorphism_evaluation [Fintype ι] :
    IsContinuousMorphism a₀ (fun a => tensorBasis (dualModuleBasis (bX a)) (bX a))
      (fun _ => unitBasis r) fun a => ε_ (X a) (X a)ᘁ := by
  classical
  rintro ⟨i, j⟩ ⟨⟩
  refine (continuousAt_const (y := if j = i then (1 : ℂ) else 0)).congr
    (Filter.Eventually.of_forall fun a => ?_)
  dsimp only
  rw [tensorBasis_apply]
  refine (?_ : _ = DFunLike.coe (F := Module.Dual ℂ (X a).obj) (dualModuleBasis (bX a) i)
    (bX a j)).trans (Module.Basis.singleton_repr Unit ℂ _ _).symm
  rw [dualModuleBasis_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]

open RibbonCategory in
/-- The twist of a continuous family is continuous. -/
theorem IsContinuousColour.twist [Fintype ι] (h : IsContinuousColour a₀ X bX) :
    IsContinuousMorphism a₀ bX bX fun a => (twist (X a)).hom := by
  have hK := h.action_K_pow (r - 1)
  have hS := h.action_antipode_F_pow
  obtain ⟨μ, hμ, hb, hE, -⟩ := h
  have hθ : IsContinuousFamily a₀ bX bX fun a => twistOperator (X a).obj := fun i j => by
    have e : (fun a => (bX a).repr (twistOperator (X a).obj (bX a i)) j) =
        fun a => ∑ n ∈ Finset.range r, rMatrixCoeff r n * qPow r (-((μ a i + 2 * n) ^ 2 / 2)) *
          (bX a).repr (((X a).obj.action (K ^ (r - 1)) ∘ₗ ((X a).obj.action
            (HopfAlgebra.antipode ℂ (F ^ n : UnrolledQuantumGroup.Carrier r)) ∘ₗ
            (X a).obj.action (E ^ n))) (bX a i)) j := funext fun a => by
      simp only [twistOperator_apply (hb a i), map_sum, map_smul, Finsupp.finsetSum_apply,
        Finsupp.smul_apply, smul_eq_mul, LinearMap.comp_apply]
    rw [e]
    exact tendsto_finsetSum _ fun n _ => (continuousAt_const.mul (continuousAt_qPow r
      ((((hμ i).add continuousAt_const).pow 2).div_const _).neg)).mul
        (hK.comp ((hS n).comp (isContinuousFamily_action_pow hE n)) i j)
  refine IsContinuousFamily.inverse hθ (fun a => LinearMap.ext fun x => ?_)
    fun a => LinearMap.ext fun x => ?_
  · exact (congrArg (twistOperator (X a).obj) (symm_twistOperator_apply (X a) x)).trans
      (twistOperator_balancing (X a) x)
  · exact (symm_twistOperator_apply (X a) _).trans (balancing_twistOperator (X a) x)

/-- The evaluation of the opposite orientation of a continuous family is continuous. -/
theorem IsContinuousColour.leftEvaluation [Fintype ι] (h : IsContinuousColour a₀ X bX) :
    IsContinuousMorphism a₀ (fun a => tensorBasis (bX a) (dualModuleBasis (bX a)))
      (fun _ => unitBasis r) fun a => RibbonCategory.leftEvaluation (X a) :=
  h.twist.whiskerRight.comp ((h.braiding h.dual).comp isContinuousMorphism_evaluation)

/-- The coevaluation of the opposite orientation of a continuous family is continuous. -/
theorem IsContinuousColour.leftCoevaluation [Fintype ι] (h : IsContinuousColour a₀ X bX) :
    IsContinuousMorphism a₀ (fun _ => unitBasis r)
      (fun a => tensorBasis (dualModuleBasis (bX a)) (bX a))
      fun a => RibbonCategory.leftCoevaluation (X a) :=
  isContinuousMorphism_coevaluation.comp ((h.braiding h.dual).comp h.twist.whiskerLeft)

/-- The modules of highest weight form a continuous family in their parameter. -/
theorem isContinuousColour_highestWeightModule {α : A → ℂ} (hα : ContinuousAt α a₀) :
    IsContinuousColour a₀ (fun a => highestWeightModule r (α a))
      fun _ => (Pi.basisFun ℂ (Fin r) : Module.Basis (Fin r) ℂ (Fin r → ℂ)) := by
  refine ⟨fun a i => hwWeight r (α a) i, fun i => ?_, fun a i => ?_, fun i j => ?_, fun i j => ?_⟩
  · simp only [hwWeight]
    exact ((hα.add continuousAt_const).sub continuousAt_const).sub continuousAt_const
  · rw [mem_weightSpace]
    show lift (hwE r _) (hwF r) _ _ _ (hw_rel r _) H (Pi.basisFun ℂ (Fin r) i) =
      hwWeight r (α a) i • Pi.basisFun ℂ (Fin r) i
    rw [lift_H, Pi.basisFun_apply]
    exact hwDiag_single _ i
  · show ContinuousAt (fun a => lift (hwE r (α a)) (hwF r) _ _ _ (hw_rel r (α a)) E
      (Pi.basisFun ℂ (Fin r) i) j) a₀
    simp only [lift_E]
    by_cases hj : (j : ℕ) + 1 < r
    · simp only [hwE, LinearMap.pi_apply, dif_pos hj, LinearMap.smul_apply, LinearMap.proj_apply,
        smul_eq_mul, hwCoeff, qBracket]
      exact ((continuousAt_const.mul (((continuousAt_qPow r
        ((hα.add continuousAt_const).sub continuousAt_const)).sub (continuousAt_qPow r
          ((hα.add continuousAt_const).sub continuousAt_const).neg)).div_const _)).mul
            continuousAt_const)
    · simp only [hwE, LinearMap.pi_apply, dif_neg hj, LinearMap.zero_apply]
      exact continuousAt_const
  · show ContinuousAt (fun a => lift (hwE r (α a)) (hwF r) _ _ _ (hw_rel r (α a)) F
      (Pi.basisFun ℂ (Fin r) i) j) a₀
    simp only [lift_F]
    exact continuousAt_const

/-- A weight module has a finite basis of weight vectors, so as a constant family it is a
continuous colour. -/
theorem exists_isContinuousColour_const (a₀ : A) (V : UnrolledWeightModule r) :
    ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℂ V.obj),
      IsContinuousColour a₀ (fun _ => V) fun _ => b := by
  have hspan : ⊤ ≤ Submodule.span ℂ (⋃ μ : ℂ, (weightSpace V.obj μ : Set V.obj)) := by
    rw [← Submodule.iSup_eq_span, V.property.1]
  let b := Module.Basis.ofSpan hspan
  have hw : ∀ i, ∃ μ, b i ∈ weightSpace V.obj μ := fun i =>
    Set.mem_iUnion.1 (Module.Basis.ofSpan_subset hspan ⟨i, rfl⟩)
  choose μ hμ using hw
  have := Module.Finite.finite_basis b
  exact ⟨_, Fintype.ofFinite _, b, fun _ => μ, fun _ => continuousAt_const, fun _ => hμ,
    fun _ _ => continuousAt_const, fun _ _ => continuousAt_const⟩

end UnrolledWeightModule

end Canon
