/-
Tests for the graded ribbon category of weight modules of the unrolled quantum group of `sl(2)`.
-/
import Canon.QuantumGroup.UnrolledGradedRibbon
import Canon.QuantumGroup.UnrolledWeightCat
import Canon.QuantumGroup.UnrolledWeight.Sanity
import Canon.QuantumGroup.UnrolledTensor.Sanity
import Canon.QuantumGroup.UnrolledBraiding.Sanity
import Canon.QuantumGroup.UnrolledTwist.Sanity
import Canon.Lemmas.QuantumGroup.UnrolledSigma
import Canon.Lemmas.QuantumGroup.UnrolledDecomposition
import Canon.Lemmas.QuantumGroup.UnrolledRepresentatives
import Canon.Lemmas.QuantumGroup.UnrolledPairing
import Canon.Lemmas.QuantumGroup.UnrolledSignRep
import Canon.Lemmas.QuantumGroup.UnrolledValues

/-!
# Tests for `QuantumGroup.UnrolledSl2.GradedWeightModuleCat`

The tests read the category through its forgetful functor `GradedWeightModuleCat.forget` to the
finite-dimensional representations of the unrolled quantum group.

* Links: the objects and the structures of the category are those of `WeightModuleB` (tensor
  structure, right duals, braiding, twist, degrees), and the tensor category underneath is
  `WeightModuleCat`.
* Objects and morphisms: the objects are exactly the weight modules, on which `H` is
  diagonalisable, `K` acts as `q ^ H` and `E ^ r`, `F ^ r` act as zero; the sign module is not
  an object; the morphisms are exactly the linear maps commuting with the action.
* The example of the source: at `r = 3` the identity of the two-dimensional module `S_1` is a
  nonzero endomorphism; `S_1` is homogeneous of degree `1`, and its twist is `-i`.
* The grading: a module is homogeneous of degree `α` exactly when the weights of its weight
  vectors lie in `α`; the unit has degree `0`, degrees add under tensor products and change sign
  under duals, morphisms between different degrees vanish, every object is a finite direct sum
  of homogeneous ones, a nonzero object has at most one degree; the degrees of `V_α`, `S_i` and
  `σ ^ k`; for odd `r` a module with no degree.
* The ribbon structure: the braiding is the R-matrix followed by the flip, with the value
  `q ^ (μ ν / 2)` on highest weight vectors, and it is not a symmetry; the twist is a ribbon
  structure, with the values `q ^ (μ² / 2 - (r - 1) μ)` on highest weight vectors,
  `q ^ ((α² - (r - 1)²) / 2)` on `V_α`, and it is not the identity.
* The laws exclude other data: the identity is not a ribbon structure for the braiding, and
  the family that puts every object in every degree is not a grading.
* The level `r = 1`, outside the range `r ≥ 2` of the source.
-/

namespace QuantumGroup

namespace UnrolledSl2

namespace GradedWeightModuleCat

open CategoryTheory MonoidalCategory
open scoped TensorProduct

variable {r : ℕ} [NeZero r]

/-! ### The category is `WeightModuleB` with its duals, braiding, twist and degrees -/

/-- An object of `WeightModuleB r`, read as an object of `GradedWeightModuleCat r`. -/
abbrev ofWeightModuleB (X : WeightModuleB r) : Obj r :=
  X

/-- The type of objects is that of the category `WeightModuleB r`. -/
theorem obj_eq_weightModuleB : Obj r = WeightModuleB r :=
  rfl

/-- The structures of the category are those of `WeightModuleB r`: its category structure, the
sums and scalar multiples of its morphisms, its tensor structure, its right duals and its
braiding. -/
theorem instances_eq_weightModuleB :
    (instCategory : Category (Obj r)) = (inferInstance : Category (WeightModuleB r)) ∧
      (instPreadditive : Preadditive (Obj r)) =
        (inferInstance : Preadditive (WeightModuleB r)) ∧
      (instLinear : Linear ℂ (Obj r)) = (inferInstance : Linear ℂ (WeightModuleB r)) ∧
      (instMonoidalCategory : MonoidalCategory (Obj r)) =
        (inferInstance : MonoidalCategory (WeightModuleB r)) ∧
      (instRightRigidCategory : RightRigidCategory (Obj r)) =
        (WeightModuleB.instRightRigidCategory : RightRigidCategory (WeightModuleB r)) ∧
      (instBraidedCategory : BraidedCategory (Obj r)) =
        (WeightModuleB.instBraidedCategory : BraidedCategory (WeightModuleB r)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The twist is the twist of `WeightModuleB r`. -/
theorem twist_eq_weightModuleB : twist r = WeightModuleB.twist r :=
  rfl

/-- The part of degree `α` consists of the modules with `WeightModuleB.hasDegree r α`. -/
theorem component_eq_hasDegree (α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    component r α = WeightModuleB.hasDegree r α :=
  rfl

/-- The tensor category with duals underneath is the category `WeightModuleCat r` of weight
modules: the same objects, morphisms, sums and scalar multiples, tensor structure, right duals
and forgetful functor. -/
theorem eq_weightModuleCat :
    Obj r = WeightModuleCat.Obj r ∧
      (instCategory : Category (Obj r)) =
        (WeightModuleCat.instCategory : Category (WeightModuleCat.Obj r)) ∧
      (instPreadditive : Preadditive (Obj r)) =
        (WeightModuleCat.instPreadditive : Preadditive (WeightModuleCat.Obj r)) ∧
      (instLinear : Linear ℂ (Obj r)) =
        (WeightModuleCat.instLinear : Linear ℂ (WeightModuleCat.Obj r)) ∧
      (instMonoidalCategory : MonoidalCategory (Obj r)) =
        (WeightModuleCat.instMonoidalCategory : MonoidalCategory (WeightModuleCat.Obj r)) ∧
      (instRightRigidCategory : RightRigidCategory (Obj r)) =
        (WeightModuleCat.instRightRigidCategory : RightRigidCategory (WeightModuleCat.Obj r)) ∧
      forget r = WeightModuleCat.forget r :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Objects and morphisms -/

/-- The objects are exactly the finite-dimensional representations that are weight modules. -/
theorem exists_forget_obj_eq_iff (M : Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r))) :
    (∃ X : Obj r, (forget r).obj X = M) ↔ isWeightModule r M :=
  exists_obj_eq_iff r M

/-- On an object `H` is diagonalisable, `K` acts as `q ^ H`, that is by `exp (π i μ / r)` on a
vector of weight `μ`, and `E ^ r` and `F ^ r` act as zero. -/
theorem forget_obj_rho (X : Obj r) :
    (⨆ μ : ℂ, Module.End.eigenspace (((forget r).obj X).ρ H) μ = ⊤) ∧
      (∀ (μ : ℂ) (v : ((forget r).obj X).V), ((forget r).obj X).ρ H v = μ • v →
        ((forget r).obj X).ρ K v = Complex.exp (Real.pi * Complex.I * μ / r) • v) ∧
      ((forget r).obj X).ρ E ^ r = 0 ∧ ((forget r).obj X).ρ F ^ r = 0 :=
  ⟨X.property.1, fun μ v hv => K_apply_of_H_apply r _ X.property μ v hv, X.property.2.2.1,
    X.property.2.2.2⟩

/-- The sign module, of dimension one with `E`, `F`, `H` acting by zero and `K` by `-1`, is not
an object: `K` does not act as `q ^ H` on it. -/
theorem not_exists_forget_obj_eq_signRep :
    ¬∃ X : Obj r, (forget r).obj X = signRep r :=
  fun ⟨X, h⟩ => not_isWeightModule_signRep r (h ▸ X.property)

/-- The morphisms are exactly the linear maps commuting with the action: each of them is the
map under exactly one morphism. -/
theorem existsUnique_forget_map_eq (X Y : Obj r)
    (g : ((forget r).obj X).V →ₗ[ℂ] ((forget r).obj Y).V)
    (hg : ∀ a : UnrolledSl2 ℂ (rootQ r),
      g ∘ₗ ((forget r).obj X).ρ a = ((forget r).obj Y).ρ a ∘ₗ g) :
    ∃! f : X ⟶ Y, ((forget r).map f).1 = g :=
  existsUnique_hom r X Y g hg

/-- Composition and identities are those of linear maps, and morphisms are added and multiplied
by complex numbers as linear maps. -/
theorem forget_map_comp_id_smul_add (X Y Z : Obj r) (c : ℂ)
    (f f' : X ⟶ Y) (g : Y ⟶ Z) :
    ((forget r).map (f ≫ g)).1 = ((forget r).map g).1 ∘ₗ ((forget r).map f).1 ∧
      ((forget r).map (𝟙 X)).1 = LinearMap.id ∧
      ((forget r).map (c • f + f')).1 = c • ((forget r).map f).1 + ((forget r).map f').1 :=
  ⟨rfl, rfl, rfl⟩

/-- On a tensor product `H` acts as `H ⊗ 1 + 1 ⊗ H`, so that weights add, and `E` acts as
`1 ⊗ E + E ⊗ K`; on the unit object, the module `ℂ`, the algebra acts through the counit. -/
theorem forget_obj_tensorObj_rho_apply_tmul (X Y : Obj r)
    (v : ((forget r).obj X).V) (w : ((forget r).obj Y).V) (x : UnrolledSl2 ℂ (rootQ r))
    (c : ℂ) :
    ((forget r).obj (X ⊗ Y)).ρ H (v ⊗ₜ[ℂ] w) =
        ((forget r).obj X).ρ H v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] ((forget r).obj Y).ρ H w ∧
      ((forget r).obj (X ⊗ Y)).ρ E (v ⊗ₜ[ℂ] w) =
        v ⊗ₜ[ℂ] ((forget r).obj Y).ρ E w +
          ((forget r).obj X).ρ E v ⊗ₜ[ℂ] ((forget r).obj Y).ρ K w ∧
      ((forget r).obj (𝟙_ (Obj r))).ρ x c =
        Coalgebra.counit (R := ℂ) x * c :=
  ⟨WeightModuleB.tensorObj_rho_H_apply_tmul X Y v w,
    WeightModuleB.tensorObj_rho_E_apply_tmul X Y v w, rfl⟩

/-- On the dual of `V` the generator `H` acts by minus the transpose of `H`, so that the
weights change sign, and the duality morphism `d_V : V* ⊗ V → ℂ` is `f ⊗ w ↦ f w`. -/
theorem forget_obj_rightDual_rho_H (X : Obj r)
    (φ : Module.Dual ℂ ((forget r).obj X).V) (v : ((forget r).obj X).V) :
    ((forget r).obj Xᘁ).ρ H φ = -(φ ∘ₗ ((forget r).obj X).ρ H) ∧
      ((forget r).map (ε_ X Xᘁ)).1 (φ ⊗ₜ[ℂ] v) = φ v :=
  ⟨WeightModuleB.rightDual_rho_H X φ, rfl⟩

/-! ### The example of the source: the module `S_1` at `r = 3` -/

/-- The example of the source: at `r = 3` the identity of the two-dimensional module `S_1` is a
nonzero endomorphism. -/
theorem id_standardModule_three_one_ne_zero :
    𝟙 (ofWeightModuleB (standardModule 3 1)) ≠ 0 := by
  intro h
  have h1 : (Pi.single (0 : Fin 2) (1 : ℂ) : Fin 2 → ℂ) 0 = 0 :=
    congrFun (LinearMap.congr_fun (congrArg (fun f => ((forget 3).map f).1) h)
      (Pi.single 0 1 : Fin 2 → ℂ)) 0
  rw [Pi.single_eq_same] at h1
  exact one_ne_zero h1

/-- At `r = 3` the module `S_1` has a basis of two vectors, of weights `1` and `-1`. -/
theorem forget_obj_standardModule_three_one_rho_H :
    ((forget 3).obj (ofWeightModuleB (standardModule 3 1))).ρ H (Pi.single 0 1) =
        (Pi.single 0 1 : Fin 2 → ℂ) ∧
      ((forget 3).obj (ofWeightModuleB (standardModule 3 1))).ρ H (Pi.single 1 1) =
        -(Pi.single 1 1 : Fin 2 → ℂ) := by
  have h0 := standardModule_rho_H_single 3 1 0
  have h1 := standardModule_rho_H_single 3 1 1
  refine ⟨h0.trans ?_, h1.trans ?_⟩
  · norm_num
  · rw [show ((((1 : Fin 3) : ℕ) : ℂ) - 2 * (((1 : Fin (((1 : Fin 3) : ℕ) + 1)) : ℕ) : ℂ)) =
      -1 by norm_num, neg_one_smul]

/-! ### The grading by `ℂ / 2ℤ` -/

/-- A module is homogeneous of degree `α` exactly when the weight of each of its nonzero weight
vectors lies in the class `α`: every weight is congruent to `α` modulo `2ℤ`. -/
theorem component_iff (α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (X : Obj r) :
    component r α X ↔ ∀ (μ : ℂ) (v : ((forget r).obj X).V), v ≠ 0 →
      ((forget r).obj X).ρ H v = μ • v → ((μ : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = α := by
  refine ⟨fun h μ v hv0 hv => mk_eq_of_hasDegree r X α h μ v hv hv0, fun h μ hμ => ?_⟩
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  exact h μ v hv.2 (Module.End.mem_eigenspace_iff.1 hv.1)

/-- A nonzero object has at most one degree. -/
theorem component_unique (X : Obj r)
    (hX : Nontrivial ((forget r).obj X).V) (α β : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (hα : component r α X)
    (hβ : component r β X) : α = β :=
  hasDegree_unique r X hX α β hα hβ

/-- The zero module is homogeneous of every degree. -/
theorem component_of_subsingleton (X : Obj r)
    (hX : Subsingleton ((forget r).obj X).V) (α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    component r α X :=
  hasDegree_of_subsingleton r X hX α

/-- The unit object is homogeneous of degree `0`. -/
theorem component_tensorUnit :
    component r 0 (𝟙_ (Obj r)) :=
  WeightModuleB.hasDegree_tensorUnit

/-- Degrees add under tensor products. -/
theorem component_tensorObj {α β : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {X Y : Obj r} (hX : component r α X)
    (hY : component r β Y) :
    component r (α + β) (X ⊗ Y) :=
  WeightModuleB.hasDegree_tensor hX hY

/-- The dual of a module of degree `α` has degree `-α`. -/
theorem component_rightDual {α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {X : Obj r} (hX : component r α X) :
    component r (-α) Xᘁ :=
  WeightModuleB.hasDegree_dual hX

/-- A morphism between modules of different degrees is zero. -/
theorem hom_eq_zero_of_component_ne {α β : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {X Y : Obj r} (hX : component r α X)
    (hY : component r β Y) (hαβ : α ≠ β) (f : X ⟶ Y) : f = 0 :=
  WeightModuleB.eq_zero_of_hasDegree_of_ne hX hY hαβ f

/-- The parts `𝒞_α` form a grading of the category by the group `ℂ / 2ℤ`. -/
theorem isGrading_component : RelativeModular.IsGrading (component r) :=
  (GradedWeightModuleCat r).2.2.2.2.2.2.2.2.2.2.2.2.1

/-- The category is the direct sum of its parts: every object is a direct sum of finitely many
homogeneous objects. -/
theorem exists_bicone_component (X : Obj r) :
    ∃ (n : ℕ) (α : Fin n → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (W : Fin n → Obj r) (b : Limits.Bicone W),
      b.pt = X ∧ Nonempty b.IsBilimit ∧ ∀ i, component r (α i) (W i) :=
  (GradedWeightModuleCat r).2.2.2.2.2.2.2.2.2.2.2.2.2 X

/-- The laws of a grading exclude the family that puts every object in every degree: the
identity of the unit object is a nonzero morphism, and it would join the degrees `0` and `1`. -/
theorem not_isGrading_top :
    ¬RelativeModular.IsGrading
      (fun _ : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ) =>
        (⊤ : ObjectProperty (Obj r))) := by
  intro h
  have h0 : 𝟙 (𝟙_ (Obj r)) = 0 :=
    h.eq_zero_of_ne (g := 0) (h := ((1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) trivial
      trivial (fun h01 => WeightModuleB.mk_one_ne_zero h01.symm) _
  have h1 : (1 : ℂ) = 0 :=
    LinearMap.congr_fun (congrArg (fun f => ((forget r).map f).1) h0) (1 : ℂ)
  exact one_ne_zero h1

/-- The module `V_γ`, of highest weight `γ + r - 1`, is homogeneous of degree `α` exactly when
`γ + r - 1` lies in the class `α`. -/
theorem component_typicalModule_iff (γ : ℂ) (α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    component r α (ofWeightModuleB (typicalModule r γ)) ↔
      ((γ + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = α :=
  WeightModuleB.hasDegree_typicalModule_iff γ α

/-- The module `V_γ` is homogeneous of degree the class of `γ + r - 1`. -/
theorem component_typicalModule (γ : ℂ) :
    component r
      ((γ + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (ofWeightModuleB (typicalModule r γ)) :=
  hasDegree_typicalModule r γ

/-- Degrees are classes modulo `2ℤ`: the modules `V_γ` and `V_(γ + 2)` have the same degree,
and the modules `V_γ` and `V_(γ + 1)` do not. -/
theorem component_typicalModule_add (γ : ℂ) (α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (h : component r α (ofWeightModuleB (typicalModule r γ))) :
    component r α (ofWeightModuleB (typicalModule r (γ + 2))) ∧
      ¬component r α (ofWeightModuleB (typicalModule r (γ + 1))) := by
  rw [component_typicalModule_iff] at h ⊢
  rw [component_typicalModule_iff]
  subst h
  refine ⟨?_, fun h => WeightModuleB.mk_one_ne_zero ?_⟩
  · rw [QuotientAddGroup.eq]
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨-1, by ring⟩
  · rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub] at h
    rw [← h]
    congr 1
    ring

/-- The simple module `S_i` is homogeneous of degree the class of `i`. -/
theorem component_standardModule (i : Fin r) :
    component r
      ((((i : ℕ) : ℂ) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (ofWeightModuleB (standardModule r i)) :=
  hasDegree_standardModule r i

/-- The modules `σ ^ k` are homogeneous of degree `0`. -/
theorem component_sigmaModule (k : ℤ) :
    component r 0 (ofWeightModuleB (sigmaModule r k)) :=
  WeightModuleB.hasDegree_sigmaModule k

/-- At `r = 3` the module `S_1` is homogeneous of degree the class of `1`, and not of degree
`0`: the grading is by `ℂ / 2ℤ`, not by `ℂ / ℤ`. -/
theorem component_standardModule_three_one :
    component 3 (((1 : ℂ) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (ofWeightModuleB (standardModule 3 1)) ∧
      ¬component 3 0 (ofWeightModuleB (standardModule 3 1)) := by
  have h1 : component 3
      (((1 : ℂ) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (ofWeightModuleB (standardModule 3 1)) := by
    have h := component_standardModule (r := 3) 1
    rwa [show ((((1 : Fin 3) : ℕ) : ℂ)) = 1 by norm_num] at h
  refine ⟨h1, fun h0 => WeightModuleB.mk_one_ne_zero ?_⟩
  exact (component_iff _ _).1 h0 1 (Pi.single 0 1) (fun h => by
    have h2 := congrFun h 0
    rw [Pi.single_eq_same] at h2
    exact one_ne_zero h2)
    (forget_obj_standardModule_three_one_rho_H.1.trans
      (one_smul ℂ (Pi.single 0 1 : Fin 2 → ℂ)).symm)

/-- At `r = 3` every morphism between the module `S_1`, of degree `1`, and the unit object, of
degree `0`, is zero. -/
theorem hom_standardModule_three_one_tensorUnit
    (f : ofWeightModuleB (standardModule 3 1) ⟶ 𝟙_ (Obj 3)) : f = 0 :=
  hom_eq_zero_of_component_ne component_standardModule_three_one.1 component_tensorUnit
    WeightModuleB.mk_one_ne_zero f

/-- Not every object is homogeneous: for odd `r` the two-dimensional module with basis `b_0`,
`b_1` on which `E` and `F` act by zero, `H b_0 = 0` and `H b_1 = r b_1` has no degree. -/
theorem exists_not_component (hr : Odd r) :
    ∃ (X : Obj r)
      (b : Module.Basis (Fin 2) ℂ ((forget r).obj X).V),
      ((forget r).obj X).ρ E = 0 ∧ ((forget r).obj X).ρ F = 0 ∧
        ((forget r).obj X).ρ H (b 0) = 0 ∧ ((forget r).obj X).ρ H (b 1) = (r : ℂ) • b 1 ∧
        ∀ α : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ), ¬component r α X :=
  exists_not_hasDegree r hr

/-! ### The ribbon structure: the braiding -/

/-- The braiding is the R-matrix followed by the flip: on weight vectors `v` of weight `μ` and
`w` of weight `ν` it is the sum over `n < r` of the vectors
`({1} ^ (2 n) / {n}!) q ^ (n (n - 1) / 2) q ^ ((μ + 2 n) (ν - 2 n) / 2) F ^ n w ⊗ E ^ n v`. -/
theorem forget_map_braiding_hom_apply_tmul (X Y : Obj r) {μ ν : ℂ}
    {v : ((forget r).obj X).V} {w : ((forget r).obj Y).V}
    (hv : ((forget r).obj X).ρ H v = μ • v) (hw : ((forget r).obj Y).ρ H w = ν • w) :
    ((forget r).map (β_ X Y).hom).1 (v ⊗ₜ[ℂ] w) =
      ∑ n ∈ Finset.range r,
        (CGP.qBrace r 1 ^ (2 * n) / CGP.qBraceFactorial r n * CGP.qPow r (n * (n - 1) / 2) *
          CGP.qPow r ((μ + 2 * n) * (ν - 2 * n) / 2)) •
          ((((forget r).obj Y).ρ F ^ n) w ⊗ₜ[ℂ] (((forget r).obj X).ρ E ^ n) v) :=
  WeightModuleB.braiding_hom_tmul_eq_sum hv hw

/-- On a highest weight vector `v` of weight `μ` and a vector `w` of weight `ν` the braiding is
`c (v ⊗ w) = q ^ (μ ν / 2) w ⊗ v`, with `q ^ x = exp (π i x / r)`. -/
theorem forget_map_braiding_hom_apply_tmul_of_E_apply_eq_zero
    (X Y : Obj r) {μ ν : ℂ} {v : ((forget r).obj X).V}
    {w : ((forget r).obj Y).V} (hv : ((forget r).obj X).ρ H v = μ • v)
    (hw : ((forget r).obj Y).ρ H w = ν • w) (hE : ((forget r).obj X).ρ E v = 0) :
    ((forget r).map (β_ X Y).hom).1 (v ⊗ₜ[ℂ] w) =
      Complex.exp (Real.pi * Complex.I * (μ * ν / 2) / r) • (w ⊗ₜ[ℂ] v) :=
  WeightModuleB.braiding_hom_tmul_of_E_apply_eq_zero hv hw hE

/-- The braiding of the one-dimensional modules of weights `k r` and `l r` is the scalar
`q ^ (k l r² / 2)` times the flip. -/
theorem forget_map_braiding_hom_oneDimModule (k l : ℤ) :
    ((forget r).map (β_ (ofWeightModuleB (oneDimModule r k))
        (ofWeightModuleB (oneDimModule r l))).hom).1
      ((Pi.single 0 1 : Fin 1 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 1 → ℂ)) =
      Complex.exp (Real.pi * Complex.I * ((k : ℂ) * r * ((l : ℂ) * r) / 2) / r) •
        ((Pi.single 0 1 : Fin 1 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 1 → ℂ)) :=
  WeightModuleB.braiding_oneDimModule k l

/-- The braiding on `S_1 ⊗ S_1`, for the basis `v_0`, `v_1` of the two-dimensional module `S_1`
with weights `1`, `-1`: `c (v_1 ⊗ v_0) = q ^ (-1/2) (v_0 ⊗ v_1 + {1} v_1 ⊗ v_0)`, with
`{1} = q - q⁻¹`. -/
theorem forget_map_braiding_hom_standardModule_one (hr : 1 < r) :
    ((forget r).map (β_ (ofWeightModuleB (standardModule r ⟨1, hr⟩))
        (ofWeightModuleB (standardModule r ⟨1, hr⟩))).hom).1
      ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ)) =
      CGP.qPow r (-1 / 2) • ((Pi.single 0 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 1 1 : Fin 2 → ℂ) +
        (CGP.qPow r 1 - CGP.qPow r (-1)) •
          ((Pi.single 1 1 : Fin 2 → ℂ) ⊗ₜ[ℂ] (Pi.single 0 1 : Fin 2 → ℂ))) :=
  WeightModuleB.braiding_standardModule_one hr

/-- The braiding is not a symmetry: for `r ≥ 2` the square of the braiding of the module `S_1`
with itself is not the identity. -/
theorem braiding_hom_comp_braiding_hom_ne_id (hr : 1 < r) :
    (β_ (ofWeightModuleB (standardModule r ⟨1, hr⟩))
        (ofWeightModuleB (standardModule r ⟨1, hr⟩))).hom ≫
      (β_ (ofWeightModuleB (standardModule r ⟨1, hr⟩))
        (ofWeightModuleB (standardModule r ⟨1, hr⟩))).hom ≠
      𝟙 (ofWeightModuleB (standardModule r ⟨1, hr⟩) ⊗
        ofWeightModuleB (standardModule r ⟨1, hr⟩)) :=
  WeightModuleB.braiding_comp_braiding_ne_id hr

/-! ### The ribbon structure: the twist -/

/-- The twist is a ribbon structure for the braiding and the duals of the category: it
satisfies the balancing axiom `θ_(V ⊗ W) = (θ_V ⊗ θ_W) ∘ c_(W,V) ∘ c_(V,W)` and commutes with
duals. -/
theorem isRibbon_twist : TensorCat.IsRibbon (twist r) :=
  (GradedWeightModuleCat r).2.2.2.2.2.2.2.2.2.2.2.1

/-- The laws of a ribbon structure exclude the identity: for `r ≥ 2` the identity
transformation is not a ribbon structure for the braiding of the category, which is not a
symmetry. -/
theorem not_isRibbon_refl (hr : 1 < r) :
    ¬TensorCat.IsRibbon (Iso.refl (𝟭 (Obj r))) := by
  intro h
  refine braiding_hom_comp_braiding_hom_ne_id hr ?_
  have h1 := h.1 (ofWeightModuleB (standardModule r ⟨1, hr⟩))
    (ofWeightModuleB (standardModule r ⟨1, hr⟩))
  simpa using h1.symm

/-- The twist multiplies a highest weight vector of weight `μ` by `q ^ (μ² / 2 - (r - 1) μ)`,
with `q ^ x = exp (π i x / r)`. -/
theorem forget_map_twist_hom_app_apply_of_E_apply_eq_zero (X : Obj r)
    {μ : ℂ} {v : ((forget r).obj X).V} (hv : ((forget r).obj X).ρ H v = μ • v)
    (hE : ((forget r).obj X).ρ E v = 0) :
    ((forget r).map ((twist r).hom.app X)).1 v =
      Complex.exp (Real.pi * Complex.I * (μ ^ 2 / 2 - (r - 1 : ℕ) * μ) / r) • v :=
  WeightModuleB.twist_hom_app_apply_of_E_apply_eq_zero hv hE

/-- The twist of the module `V_α` is the scalar `q ^ ((α² - (r - 1)²) / 2)`. -/
theorem forget_map_twist_hom_app_typicalModule (α : ℂ) (v : Fin r → ℂ) :
    ((forget r).map
        ((twist r).hom.app (ofWeightModuleB (typicalModule r α)))).1 v =
      Complex.exp (Real.pi * Complex.I * ((α ^ 2 - ((r : ℂ) - 1) ^ 2) / 2) / r) • v :=
  LinearMap.congr_fun (WeightModuleB.twist_hom_app_typicalModule α) v

/-- The twist of the simple module `S_i` is the scalar `q ^ (i² / 2 - (r - 1) i)`. -/
theorem forget_map_twist_hom_app_standardModule (i : Fin r) (v : Fin (i + 1) → ℂ) :
    ((forget r).map
        ((twist r).hom.app (ofWeightModuleB (standardModule r i)))).1 v =
      Complex.exp (Real.pi * Complex.I *
        (((i : ℕ) : ℂ) ^ 2 / 2 - (r - 1 : ℕ) * (i : ℕ)) / r) • v :=
  LinearMap.congr_fun (WeightModuleB.twist_hom_app_standardModule i) v

/-- At `r = 3` the twist of the two-dimensional module `S_1` of the source's example is `-i`. -/
theorem forget_map_twist_hom_app_standardModule_three_one (v : Fin 2 → ℂ) :
    ((forget 3).map
        ((twist 3).hom.app (ofWeightModuleB (standardModule 3 1)))).1 v =
      (-Complex.I) • v :=
  LinearMap.congr_fun WeightModuleB.twist_hom_app_standardModule_three_one v

/-- At `r = 3` the twist is not the identity. -/
theorem twist_three_ne_refl :
    twist 3 ≠ Iso.refl (𝟭 (Obj 3)) :=
  WeightModuleB.twist_three_ne_refl

/-- For `r` not divisible by `4`, as in the source, the twist of the modules `σ ^ k` is the
identity. -/
theorem twist_hom_app_sigmaModule (h4 : ¬ 4 ∣ r) (k : ℤ) :
    (twist r).hom.app (ofWeightModuleB (sigmaModule r k)) =
      𝟙 (ofWeightModuleB (sigmaModule r k)) :=
  WeightModuleB.twist_hom_app_sigmaModule h4 k

/-! ### The level `r = 1`, outside the range of the source -/

/-- At `r = 1`, where `q = -1`, the generators `E` and `F` act by zero on every object, the
braiding on weight vectors `v` of weight `μ` and `w` of weight `ν` is
`c (v ⊗ w) = exp (π i μ ν / 2) w ⊗ v`, and the twist multiplies `v` by `exp (π i μ² / 2)`. -/
theorem forget_one (X Y : Obj 1) {μ ν : ℂ}
    {v : ((forget 1).obj X).V} {w : ((forget 1).obj Y).V}
    (hv : ((forget 1).obj X).ρ H v = μ • v) (hw : ((forget 1).obj Y).ρ H w = ν • w) :
    ((forget 1).obj X).ρ E = 0 ∧ ((forget 1).obj X).ρ F = 0 ∧
      ((forget 1).map (β_ X Y).hom).1 (v ⊗ₜ[ℂ] w) =
        Complex.exp (Real.pi * Complex.I * (μ * ν / 2)) • (w ⊗ₜ[ℂ] v) ∧
      ((forget 1).map ((twist 1).hom.app X)).1 v =
        Complex.exp (Real.pi * Complex.I * (μ ^ 2 / 2)) • v := by
  have h := WeightModuleB.twist_one_hom_app_apply hv
  have hq : CGP.qPow 1 (μ * ν / 2) = Complex.exp (Real.pi * Complex.I * (μ * ν / 2)) := by
    rw [CGP.qPow, Nat.cast_one, div_one]
  exact ⟨h.1, h.2.1, hq ▸ WeightModuleB.braiding_hom_one_tmul hv hw, h.2.2⟩

end GradedWeightModuleCat

end UnrolledSl2

end QuantumGroup
