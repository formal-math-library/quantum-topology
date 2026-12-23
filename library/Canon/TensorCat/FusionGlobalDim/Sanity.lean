import Canon.TensorCat.FusionGlobalDim
import Canon.TensorCat.QuantumTraceOfDuals
import Canon.Lemmas.FusionMat.FibonacciGlobalDim
import Canon.Lemmas.TensorCat.DeligneGlobalDim
import Canon.Lemmas.TensorCat.Equivalence.GlobalDim
import Canon.Lemmas.TensorCat.FDRepDim
import Canon.Lemmas.TensorCat.GlobalDimCenter
import Canon.Lemmas.TensorCat.GlobalDimSpherical
import Canon.Lemmas.TensorCat.QuantumTraceScale
import Canon.Lemmas.TensorCat.RepDihedralClasses
import Canon.Lemmas.TensorCat.SimpleEndScalar
import Canon.Lemmas.TensorCat.SquaredNormIso
import Canon.Lemmas.TensorCat.SquaredNormLoop
import Canon.Lemmas.TensorCat.SquaredNormValues
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.TensorCat.VecRibbon

/-!
# Tests for the global dimension of a fusion category

* The two quantum traces of the definition are the loops of the other notions: the trace of
  `(a*)⁻¹` is the loop `𝟙 ⟶ x ⊗ x* ⟶ x** ⊗ x* ⟶ 𝟙` with `a` on the left factor, the trace of
  `a` is that loop for `(a*)⁻¹`, both are quantum traces `TensorCat.quantumTraceOfDuals` for the
  objects of the chain `x, x*, x**, x***`, and their product is the scalar
  `TensorCat.squaredNormOf` of `a`. Multiplying `a` by a scalar `c ≠ 0` divides the trace of
  `a` by `c` and multiplies the trace of `(a*)⁻¹` by `c`: each trace alone depends on `a`,
  for a simple object over an algebraically closed field with `2 ≠ 0`, and their product
  does not.
* The defaults of the definition are not used: a fusion category has finitely many classes of
  simple objects, the endomorphisms of its unit object are scalars, every simple object has an
  isomorphism with its double dual, and for a simple object whose endomorphisms are scalars,
  over any field, the squared norm is the product of the two quantum traces of every such
  isomorphism. The default `0` of the squared
  norm is taken by an object with two such isomorphisms that give different products.
* No isomorphism is chosen, and the representatives do not matter: isomorphic simple objects
  have the same squared norm, with no hypothesis on their endomorphisms, so that over any field
  the global dimension is the sum of the squared norms of any finite system of representatives.
  When the endomorphisms of the simple objects are scalars the sum may be taken over any finite
  system of representatives with any isomorphisms, and the global dimension is the value of
  `TensorCat.globalDim`. This holds in every fusion category over an
  algebraically closed field, where the right duals chosen for the category do not matter
  either.
* Rules: invariance under linear monoidal equivalences, the square for the Drinfeld centre,
  the product for a Deligne product, the sum of the squares of the dimensions in a spherical
  fusion category.
* Values: `1` for vector spaces over any field, `2` for the representations of the group with
  two elements over any field in which `2 ≠ 0`, the order of the group for the representations
  of a finite group, `6 = 1 + 1 + 4` for the dihedral group of order six, and `1 + a⁻²` for the
  Fibonacci category with parameter `a`. For the dihedral group it is neither the number of
  classes of simple objects nor the sum of their dimensions.
-/

namespace TensorCat

namespace FusionGlobalDimSanity

universe w v u v' u' u''

open CategoryTheory MonoidalCategory Module

/-! ### The two quantum traces -/

section Traces

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]

/-- The quantum trace of `(a*)⁻¹ : x* ≅ x***`, taken for the object `x*`, is the scalar of the
loop `𝟙 ⟶ x ⊗ x* ⟶ x** ⊗ x* ⟶ 𝟙` with `a` on the left factor, the quantum trace
`CategoryTheory.quantumTraceB` of `a`. -/
theorem quantumTraceOfIso_rightMateIso {x : C} (a : x ≅ ((xᘁ : C)ᘁ : C)) :
    quantumTraceOfIso k
        (ExactPairing.rightMateIso a : (xᘁ : C) ≅ (((xᘁ : C)ᘁ : C)ᘁ : C)) =
      endScalar k (quantumTraceB a.hom) :=
  congrArg (endScalar k) (coevaluation_whiskerLeft_rightMateIso_inv_evaluation a)

/-- The quantum trace of `a : x ≅ x**` is the scalar of the loop
`𝟙 ⟶ x* ⊗ x** ⟶ x*** ⊗ x** ⟶ 𝟙` with `(a*)⁻¹` on the left factor, the quantum trace
`CategoryTheory.quantumTraceB` of `(a*)⁻¹`. -/
theorem quantumTraceOfIso_eq_quantumTraceB {x : C} (a : x ≅ ((xᘁ : C)ᘁ : C)) :
    quantumTraceOfIso k a =
      endScalar k (quantumTraceB
        (ExactPairing.rightMateIso a : (xᘁ : C) ≅ (((xᘁ : C)ᘁ : C)ᘁ : C)).hom) := by
  unfold quantumTraceOfIso quantumTraceB
  rw [ExactPairing.rightMateIso_hom, ExactPairing.rightMate_whiskerRight_comp_evaluation]

/-- The squared norm of the definition, computed with any isomorphism `a : x ≅ x**`, is the
scalar `d₊ d₋` of `TensorCat.squaredNormOf` for `a`. -/
theorem quantumTraceOfIso_mul_eq_squaredNormOf {x : C} [Simple x] (a : x ≅ ((xᘁ : C)ᘁ : C)) :
    quantumTraceOfIso k a * quantumTraceOfIso k
        (ExactPairing.rightMateIso a : (xᘁ : C) ≅ (((xᘁ : C)ᘁ : C)ᘁ : C)) =
      squaredNormOf k a :=
  (squaredNormOf_eq_loop_mul_loop k a).symm

/-- The quantum trace of `(a*)⁻¹` is the quantum trace `TensorCat.quantumTraceOfDuals` of the
morphism `a : x ⟶ x**`, for the left dual `x*` of `x**` and the left dual `x` of `x*`. -/
theorem quantumTraceOfIso_rightMateIso_eq_quantumTraceOfDuals {x : C}
    (a : x ≅ ((xᘁ : C)ᘁ : C)) :
    quantumTraceOfIso k
        (ExactPairing.rightMateIso a : (xᘁ : C) ≅ (((xᘁ : C)ᘁ : C)ᘁ : C)) =
      quantumTraceOfDuals k (inferInstance : ExactPairing (xᘁ : C) ((xᘁ : C)ᘁ : C))
        (inferInstance : ExactPairing x (xᘁ : C)) a.hom :=
  quantumTraceOfIso_rightMateIso k a

/-- The quantum trace of `a : x ≅ x**` is the quantum trace `TensorCat.quantumTraceOfDuals` of
the morphism `(a*)⁻¹ : x* ⟶ x***`, for the left dual `x**` of `x***` and the left dual `x*` of
`x**`. -/
theorem quantumTraceOfIso_eq_quantumTraceOfDuals {x : C} (a : x ≅ ((xᘁ : C)ᘁ : C)) :
    quantumTraceOfIso k a =
      quantumTraceOfDuals k
        (inferInstance : ExactPairing ((xᘁ : C)ᘁ : C) (((xᘁ : C)ᘁ : C)ᘁ : C))
        (inferInstance : ExactPairing (xᘁ : C) ((xᘁ : C)ᘁ : C))
        (ExactPairing.rightMateIso a : (xᘁ : C) ≅ (((xᘁ : C)ᘁ : C)ᘁ : C)).hom :=
  quantumTraceOfIso_eq_quantumTraceB k a

/-- A single quantum trace depends on the isomorphism: the quantum trace of the multiple
`c • a` of `a : x ≅ x**` by a nonzero scalar `c` is the quantum trace of `a` divided by `c`. -/
theorem quantumTraceOfIso_smulIso (c : k) (hc : c ≠ 0) {x : C} (a : x ≅ ((xᘁ : C)ᘁ : C)) :
    quantumTraceOfIso k (smulIso c hc a) = c⁻¹ * quantumTraceOfIso k a :=
  endScalar_loop_smulIso_inv c hc a

/-- The second quantum trace makes up for it: the quantum trace of `((c • a)*)⁻¹` is `c` times
the quantum trace of `(a*)⁻¹`. -/
theorem quantumTraceOfIso_rightMateIso_smulIso (c : k) (hc : c ≠ 0) {x : C}
    (a : x ≅ ((xᘁ : C)ᘁ : C)) :
    quantumTraceOfIso k
        (ExactPairing.rightMateIso (smulIso c hc a) : (xᘁ : C) ≅ (((xᘁ : C)ᘁ : C)ᘁ : C)) =
      c * quantumTraceOfIso k
        (ExactPairing.rightMateIso a : (xᘁ : C) ≅ (((xᘁ : C)ᘁ : C)ᘁ : C)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  rw [quantumTraceOfIso_rightMateIso, quantumTraceOfIso_rightMateIso,
    ← endScalar_smul (IsTensor.unit_end (k := k) (C := C))]
  congr 1
  unfold quantumTraceB
  change η_ x (xᘁ : C) ≫ (c • a.hom) ▷ (xᘁ : C) ≫ ε_ (xᘁ : C) ((xᘁ : C)ᘁ : C) = _
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- The product of the two quantum traces is the same for `a` and for its multiples. -/
theorem quantumTraceOfIso_mul_smulIso (c : k) (hc : c ≠ 0) {x : C} (a : x ≅ ((xᘁ : C)ᘁ : C)) :
    quantumTraceOfIso k (smulIso c hc a) * quantumTraceOfIso k
        (ExactPairing.rightMateIso (smulIso c hc a) : (xᘁ : C) ≅ (((xᘁ : C)ᘁ : C)ᘁ : C)) =
      quantumTraceOfIso k a * quantumTraceOfIso k
        (ExactPairing.rightMateIso a : (xᘁ : C) ≅ (((xᘁ : C)ᘁ : C)ᘁ : C)) := by
  rw [quantumTraceOfIso_smulIso, quantumTraceOfIso_rightMateIso_smulIso]
  field_simp

/-- The isomorphism does not matter for a simple object whose endomorphisms are scalars, over
any field: any two isomorphisms of it with its double dual give the same squared norm. -/
theorem quantumTraceOfIso_mul_eq_of_forall_smul {x : C} [Simple x]
    (hx : ∀ f : x ⟶ x, ∃ c : k, f = c • 𝟙 x) (a b : x ≅ ((xᘁ : C)ᘁ : C)) :
    quantumTraceOfIso k a * quantumTraceOfIso k
        (ExactPairing.rightMateIso a : (xᘁ : C) ≅ (((xᘁ : C)ᘁ : C)ᘁ : C)) =
      quantumTraceOfIso k b * quantumTraceOfIso k
        (ExactPairing.rightMateIso b : (xᘁ : C) ≅ (((xᘁ : C)ᘁ : C)ᘁ : C)) := by
  rw [quantumTraceOfIso_mul_eq_squaredNormOf, quantumTraceOfIso_mul_eq_squaredNormOf,
    squaredNormOf_eq, squaredNormOf_eq]
  exact endScalar_quantumTrace_mul_eq_of_iso_of_isSplit k ⟨id_nonzero x, hx⟩ (Iso.refl x) b a

/-- The squared norm of the definition, for a simple object whose endomorphisms are scalars, is
the product `Tr(a) · Tr((a*)⁻¹)` of the two quantum traces of every isomorphism `a : x ≅ x**`:
the default of the definition is not used. -/
theorem squaredNorm_eq {x : C} [Simple x] (hx : ∀ f : x ⟶ x, ∃ c : k, f = c • 𝟙 x)
    (a : x ≅ ((xᘁ : C)ᘁ : C)) :
    fusionGlobalDim.squaredNorm k x =
      quantumTraceOfIso k a * quantumTraceOfIso k
        (ExactPairing.rightMateIso a : (xᘁ : C) ≅ (((xᘁ : C)ᘁ : C)ᘁ : C)) :=
  dite_range_eq_singleton_of_forall _ a fun b => quantumTraceOfIso_mul_eq_of_forall_smul k hx b a

/-- Every simple object of a fusion category, over any field, has an isomorphism `a` with its
double dual, and if its endomorphisms are scalars its squared norm is the product
`Tr(a) · Tr((a*)⁻¹)`: the family of isomorphisms of the definition is not empty. -/
theorem exists_iso_squaredNorm_eq (x : C) [Simple x] :
    ∃ a : x ≅ ((xᘁ : C)ᘁ : C), (∀ f : x ⟶ x, ∃ c : k, f = c • 𝟙 x) →
      fusionGlobalDim.squaredNorm k x =
        quantumTraceOfIso k a * quantumTraceOfIso k
          (ExactPairing.rightMateIso a : (xᘁ : C) ≅ (((xᘁ : C)ᘁ : C)ᘁ : C)) := by
  obtain ⟨a⟩ := nonempty_iso_rightDual_rightDual k x
  exact ⟨a, fun hx => squaredNorm_eq k hx a⟩

/-- The default of the squared norm: it is `0` for an object that has two isomorphisms with its
double dual whose products of quantum traces differ. -/
theorem squaredNorm_eq_zero_of_ne {x : C} (a b : x ≅ ((xᘁ : C)ᘁ : C))
    (h : quantumTraceOfIso k a * quantumTraceOfIso k
        (ExactPairing.rightMateIso a : (xᘁ : C) ≅ (((xᘁ : C)ᘁ : C)ᘁ : C)) ≠
      quantumTraceOfIso k b * quantumTraceOfIso k
        (ExactPairing.rightMateIso b : (xᘁ : C) ≅ (((xᘁ : C)ᘁ : C)ᘁ : C))) :
    fusionGlobalDim.squaredNorm k x = 0 :=
  dite_range_eq_singleton_of_ne _ h

/-- The squared norm of the definition is the scalar `d₊ d₋` of `TensorCat.squaredNormOf` for
every isomorphism `a : x ≅ x**`. -/
theorem squaredNorm_eq_squaredNormOf {x : C} [Simple x]
    (hx : ∀ f : x ⟶ x, ∃ c : k, f = c • 𝟙 x) (a : x ≅ ((xᘁ : C)ᘁ : C)) :
    fusionGlobalDim.squaredNorm k x = squaredNormOf k a :=
  (squaredNorm_eq k hx a).trans (quantumTraceOfIso_mul_eq_squaredNormOf k a)

/-- The squared norm of the definition is the squared norm `TensorCat.squaredNorm`, the scalar
common to all the isomorphisms of the object with its double dual. -/
theorem squaredNorm_eq_squaredNorm {x : C} [Simple x]
    (hx : ∀ f : x ⟶ x, ∃ c : k, f = c • 𝟙 x) :
    fusionGlobalDim.squaredNorm k x = squaredNorm k x := by
  obtain ⟨a⟩ := nonempty_iso_rightDual_rightDual k x
  rw [squaredNorm_eq_squaredNormOf k hx a]
  exact (squaredNorm_eq_of_forall k a fun b =>
    (squaredNorm_eq_squaredNormOf k hx b).symm.trans (squaredNorm_eq_squaredNormOf k hx a)).symm

variable (C) in
/-- The global dimension is the sum of the scalars `TensorCat.squaredNormOf` of any
isomorphisms of the representatives with their double duals. -/
theorem fusionGlobalDim_eq_finsum_squaredNormOf
    (hC : ∀ x : C, Simple x → ∀ f : x ⟶ x, ∃ c : k, f = c • 𝟙 x)
    (ψ : ∀ c : SimpleClass C, c.out ≅ ((c.outᘁ : C)ᘁ : C)) :
    fusionGlobalDim k C = ∑ᶠ c : SimpleClass C, squaredNormOf k (ψ c) :=
  finsum_congr fun c => squaredNorm_eq_squaredNormOf k (hC c.out inferInstance) (ψ c)

end Traces

/-! ### The defaults are not used -/

section Defaults

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

include k in
/-- A fusion category has finitely many classes of simple objects, so that the sum of the
definition is a finite sum. -/
theorem finite_simpleClass : Finite (SimpleClass C) :=
  SimpleClass.finite_of_isFiniteAbelian k C

/-- In a fusion category an endomorphism of the unit object is the multiple of the identity by
the scalar that the definition reads from it. -/
theorem endScalar_smul_id_tensorUnit (f : 𝟙_ C ⟶ 𝟙_ C) : endScalar k f • 𝟙 (𝟙_ C) = f :=
  endScalar_smul_id_eq (IsTensor.unit_end (k := k) (C := C)) f

/-- The global dimension as a sum over the finite type of the classes of simple objects. -/
theorem fusionGlobalDim_eq_sum [RightRigidCategory C] [Fintype (SimpleClass C)]
    (hC : ∀ x : C, Simple x → ∀ f : x ⟶ x, ∃ c : k, f = c • 𝟙 x)
    (ψ : ∀ c : SimpleClass C, c.out ≅ ((c.outᘁ : C)ᘁ : C)) :
    fusionGlobalDim k C = ∑ c : SimpleClass C, squaredNormOf k (ψ c) := by
  rw [fusionGlobalDim_eq_finsum_squaredNormOf k C hC ψ, finsum_eq_sum_of_fintype]

end Defaults

/-! ### The isomorphisms and the representatives -/

section Choices

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [IsFusion k C]

/-- Isomorphic simple objects have the same squared norm, over any field and with no hypothesis
on their endomorphisms: an isomorphism `e : x ≅ y` carries the isomorphisms of `x` with its
double dual onto those of `y` and keeps the product of the two quantum traces. -/
theorem squaredNorm_eq_of_iso {x y : C} [Simple x] [Simple y] (e : x ≅ y) :
    fusionGlobalDim.squaredNorm k x = fusionGlobalDim.squaredNorm k y := by
  classical
  have key : ∀ s t : Set k, s = t →
      (if h : ∃ v : k, s = {v} then h.choose else 0) =
        if h : ∃ v : k, t = {v} then h.choose else 0 := by
    rintro s _ rfl
    rfl
  have h : Set.range (fun a : x ≅ ((xᘁ : C)ᘁ : C) =>
      quantumTraceOfIso k a * quantumTraceOfIso k
        (ExactPairing.rightMateIso a : (xᘁ : C) ≅ (((xᘁ : C)ᘁ : C)ᘁ : C))) =
      Set.range (fun a : y ≅ ((yᘁ : C)ᘁ : C) =>
      quantumTraceOfIso k a * quantumTraceOfIso k
        (ExactPairing.rightMateIso a : (yᘁ : C) ≅ (((yᘁ : C)ᘁ : C)ᘁ : C))) := by
    simp only [quantumTraceOfIso_mul_eq_squaredNormOf]
    exact range_squaredNormOf_eq_of_iso k e
  unfold fusionGlobalDim.squaredNorm
  exact key _ _ h

/-- The representatives do not matter, over any field and with no hypothesis on the
endomorphisms of the simple objects: the global dimension is the sum of the squared norms of
any finite family of simple objects, no two of them isomorphic, in which every simple object
has an isomorphic copy. -/
theorem fusionGlobalDim_eq_sum_squaredNorm {ι : Type*} [Fintype ι] (S : ι → C)
    [∀ i, Simple (S i)] (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) :
    fusionGlobalDim k C = ∑ i, fusionGlobalDim.squaredNorm k (S i) :=
  SimpleClass.finsum_out_eq_sum_of_complete S hinj hsurj (fusionGlobalDim.squaredNorm k)
    fun _ _ _ _ ⟨e⟩ => squaredNorm_eq_of_iso k e

/-- Neither the representatives nor the isomorphisms matter, over any field: let `S i` be a
finite family of simple objects, no two of them isomorphic, in which every simple object has an
isomorphic copy, and let `d i` be the scalar `TensorCat.squaredNormOf` of every isomorphism of
`S i` with its double dual. Then the global dimension is the sum of the `d i`. -/
theorem fusionGlobalDim_eq_sum_of_forall {ι : Type*} [Fintype ι] (S : ι → C)
    [∀ i, Simple (S i)] (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) (d : ι → k)
    (hd : ∀ i (ψ : S i ≅ (((S i)ᘁ : C)ᘁ : C)), squaredNormOf k ψ = d i)
    (hC : ∀ x : C, Simple x → ∀ f : x ⟶ x, ∃ c : k, f = c • 𝟙 x) :
    fusionGlobalDim k C = ∑ i, d i := by
  have a : ∀ c : SimpleClass C, c.out ≅ ((c.outᘁ : C)ᘁ : C) := fun c =>
    (nonempty_iso_rightDual_rightDual k c.out).some
  rw [fusionGlobalDim_eq_finsum_squaredNormOf k C hC a,
    SimpleClass.finsum_eq_sum_of_complete S hinj hsurj fun c => squaredNormOf k (a c)]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨ψ, hψ⟩ : squaredNormOf k (a (SimpleClass.mk (S i))) ∈
      Set.range fun ψ : S i ≅ (((S i)ᘁ : C)ᘁ : C) => squaredNormOf k ψ := by
    rw [← range_squaredNormOf_eq_of_iso k (SimpleClass.nonempty_out_mk_iso (S i)).some]
    exact ⟨_, rfl⟩
  rw [← hd i ψ]
  exact hψ.symm

/-- The definition for any representatives and isomorphisms, over any field: take any finite
system of representatives `S i` of the simple objects and any isomorphism `ψ i` of each of them
with its double dual. The global dimension is the sum of the products `Tr(ψ i) · Tr(((ψ i)*)⁻¹)` of the
two quantum traces. -/
theorem fusionGlobalDim_eq_sum_quantumTraceOfIso {ι : Type*} [Fintype ι] (S : ι → C)
    [∀ i, Simple (S i)] (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i))
    (hC : ∀ x : C, Simple x → ∀ f : x ⟶ x, ∃ c : k, f = c • 𝟙 x)
    (ψ : ∀ i, S i ≅ (((S i)ᘁ : C)ᘁ : C)) :
    fusionGlobalDim k C = ∑ i, quantumTraceOfIso k (ψ i) * quantumTraceOfIso k
      (ExactPairing.rightMateIso (ψ i) : ((S i)ᘁ : C) ≅ ((((S i)ᘁ : C)ᘁ : C)ᘁ : C)) :=
  fusionGlobalDim_eq_sum_of_forall k S hinj hsurj _ (fun i φ => by
    rw [← quantumTraceOfIso_mul_eq_squaredNormOf]
    exact quantumTraceOfIso_mul_eq_of_forall_smul k (hC (S i) inferInstance) φ (ψ i)) hC

/-- The same with the chosen representatives of the classes: for any isomorphisms `ψ c` of the
representatives with their double duals, the global dimension is the sum of the products of the
two quantum traces of the `ψ c`. -/
theorem fusionGlobalDim_eq_finsum_quantumTraceOfIso
    (hC : ∀ x : C, Simple x → ∀ f : x ⟶ x, ∃ c : k, f = c • 𝟙 x)
    (ψ : ∀ c : SimpleClass C, c.out ≅ ((c.outᘁ : C)ᘁ : C)) :
    fusionGlobalDim k C = ∑ᶠ c : SimpleClass C, quantumTraceOfIso k (ψ c) * quantumTraceOfIso k
      (ExactPairing.rightMateIso (ψ c) : (c.outᘁ : C) ≅ (((c.outᘁ : C)ᘁ : C)ᘁ : C)) :=
  finsum_congr fun c => squaredNorm_eq k (hC c.out inferInstance) (ψ c)

variable (C) in
/-- Over any field, the global dimension is the value of `TensorCat.globalDim`, the notion that
takes the value `0` on the linear monoidal categories that are not fusion and sums, over the
classes of simple objects, the scalar common to all the isomorphisms of the representative with
its double dual, or `0` if they have none in common. -/
theorem fusionGlobalDim_eq_globalDim
    (hC : ∀ x : C, Simple x → ∀ f : x ⟶ x, ∃ c : k, f = c • 𝟙 x) :
    fusionGlobalDim k C = globalDim k C := by
  rw [globalDim_eq_finsum]
  exact finsum_congr fun c => squaredNorm_eq_squaredNorm k (hC c.out inferInstance)

end Choices

section AlgClosed

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

variable (C) in
/-- Over an algebraically closed field the endomorphisms of the simple objects of a fusion
category are scalars, and the global dimension is the value of `TensorCat.globalDim`. -/
theorem fusionGlobalDim_eq_globalDim_of_isAlgClosed [RightRigidCategory C] [IsFusion k C] :
    fusionGlobalDim k C = globalDim k C :=
  fusionGlobalDim_eq_globalDim k C (simple_end_scalar_of_isAlgClosed k)

/-- Over an algebraically closed field no default is used in a fusion category:
for any isomorphisms `ψ c` of the representatives with their double duals, the global
dimension is the sum of the products of the two quantum traces of the `ψ c`. -/
theorem fusionGlobalDim_eq_finsum_quantumTraceOfIso_of_isAlgClosed [RightRigidCategory C]
    [IsFusion k C] (ψ : ∀ c : SimpleClass C, c.out ≅ ((c.outᘁ : C)ᘁ : C)) :
    fusionGlobalDim k C =
      ∑ᶠ c : SimpleClass C, quantumTraceOfIso k (ψ c) * quantumTraceOfIso k
        (ExactPairing.rightMateIso (ψ c) : (c.outᘁ : C) ≅ (((c.outᘁ : C)ᘁ : C)ᘁ : C)) :=
  fusionGlobalDim_eq_finsum_quantumTraceOfIso k (simple_end_scalar_of_isAlgClosed k) ψ

/-- Over an algebraically closed field the sum may be taken over any finite system of
representatives `S i` of the simple objects, with any isomorphisms `ψ i` with their double
duals. -/
theorem fusionGlobalDim_eq_sum_quantumTraceOfIso_of_isAlgClosed [RightRigidCategory C]
    [IsFusion k C] {ι : Type*} [Fintype ι] (S : ι → C) [∀ i, Simple (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i))
    (ψ : ∀ i, S i ≅ (((S i)ᘁ : C)ᘁ : C)) :
    fusionGlobalDim k C =
      ∑ i, quantumTraceOfIso k (ψ i) * quantumTraceOfIso k
        (ExactPairing.rightMateIso (ψ i) : ((S i)ᘁ : C) ≅ ((((S i)ᘁ : C)ᘁ : C)ᘁ : C)) :=
  fusionGlobalDim_eq_sum_quantumTraceOfIso k S hinj hsurj (simple_end_scalar_of_isAlgClosed k) ψ

/-- The quantum trace alone is no invariant of a simple object: over an algebraically closed
field in which `2 ≠ 0`, the isomorphisms `a` and `2 • a` of a simple object with its double
dual have different quantum traces. -/
theorem quantumTraceOfIso_smulIso_two_ne [RightRigidCategory C] [IsFusion k C] (h2 : (2 : k) ≠ 0)
    {x : C} [Simple x] (a : x ≅ ((xᘁ : C)ᘁ : C)) :
    quantumTraceOfIso k (smulIso 2 h2 a) ≠ quantumTraceOfIso k a := by
  have h0 : quantumTraceOfIso k a ≠ 0 := fun h => by
    have h1 := endScalar_quantumTrace_mul_ne_zero k a
    rw [← squaredNormOf_eq, ← quantumTraceOfIso_mul_eq_squaredNormOf, h, zero_mul] at h1
    exact h1 rfl
  rw [quantumTraceOfIso_smulIso]
  intro h
  have h3 : quantumTraceOfIso k a * (2 - 1) = 0 := by
    have h4 := congrArg (fun t => 2 * t) h
    simp only [← mul_assoc, mul_inv_cancel₀ h2, one_mul] at h4
    rw [mul_sub, mul_one, mul_comm, ← h4, sub_self]
  rcases mul_eq_zero.mp h3 with h5 | h5
  · exact h0 h5
  · norm_num at h5

/-- Any two-sided duals may be used, over an algebraically closed field: for a finite system of
representatives `S i` of the simple objects and objects `S' i` that are right and left duals of
them, the global dimension is the sum of the products of the left and the right trace of the
identity of `S i`. -/
theorem fusionGlobalDim_eq_sum_leftTrace_mul_rightTrace [RightRigidCategory C] [IsFusion k C]
    {ι : Type*} [Fintype ι] (S S' : ι → C) [∀ i, Simple (S i)]
    [∀ i, ExactPairing (S i) (S' i)] [∀ i, ExactPairing (S' i) (S i)]
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) {dL dR : ι → k}
    (hL : ∀ i, Pivotal.leftTrace (S i) (S' i) (𝟙 (S i)) = dL i • 𝟙 (𝟙_ C))
    (hR : ∀ i, Pivotal.rightTrace (S i) (S' i) (𝟙 (S i)) = dR i • 𝟙 (𝟙_ C)) :
    fusionGlobalDim k C = ∑ i, dL i * dR i :=
  (fusionGlobalDim_eq_globalDim k C (simple_end_scalar_of_isAlgClosed k)).trans
    (globalDim_eq_sum_of_complete k S S' hinj hsurj hL hR)

/-- The right duals fixed for the category are harmless: two structures of right duals on a
fusion category over an algebraically closed field give the same global dimension. -/
theorem fusionGlobalDim_eq_of_rightRigidCategory [IsFusion k C]
    (R₁ R₂ : RightRigidCategory C) :
    @fusionGlobalDim k _ C _ _ _ _ R₁ _ = @fusionGlobalDim k _ C _ _ _ _ R₂ _ := by
  rw [@fusionGlobalDim_eq_globalDim k _ C _ _ _ _ R₁ _ (simple_end_scalar_of_isAlgClosed k),
    @fusionGlobalDim_eq_globalDim k _ C _ _ _ _ R₂ _ (simple_end_scalar_of_isAlgClosed k)]
  exact globalDim_eq_of_rightRigidCategory k R₁ R₂

end AlgClosed

/-! ### Rules -/

section Rules

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [IsFusion k C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [RightRigidCategory D] [IsFusion k D]

/-- Fusion categories over an algebraically closed field that are equivalent by a linear
monoidal functor have the same global dimension; the functor need not respect the duals fixed
for the two categories. -/
theorem fusionGlobalDim_eq_of_equivalence (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]
    [F.IsEquivalence] :
    fusionGlobalDim k D = fusionGlobalDim k C := by
  rw [fusionGlobalDim_eq_globalDim_of_isAlgClosed, fusionGlobalDim_eq_globalDim_of_isAlgClosed]
  exact globalDim_eq_of_equivalence k F

omit [RightRigidCategory D] [IsFusion k D] in
/-- In a spherical fusion category over an algebraically closed field the global dimension is
the sum of the squares of the dimensions of the simple objects, one from each class. -/
theorem fusionGlobalDim_eq_categoryDim [PivotalCategoryB C] [IsSpherical C] :
    fusionGlobalDim k C =
      PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) :=
  (fusionGlobalDim_eq_globalDim_of_isAlgClosed k C).trans (globalDim_eq_categoryDim k)

omit [RightRigidCategory D] [IsFusion k D] in
/-- In characteristic zero the Drinfeld centre of a fusion category over an algebraically
closed field, with any right duals, has the square of its global dimension. -/
theorem fusionGlobalDim_drinfeldCenter [CharZero k] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RightRigidCategory (DrinfeldCenter C)]
    [IsFusion k (DrinfeldCenter C)] :
    fusionGlobalDim k (DrinfeldCenter C) = fusionGlobalDim k C ^ 2 := by
  rw [fusionGlobalDim_eq_globalDim_of_isAlgClosed, fusionGlobalDim_eq_globalDim_of_isAlgClosed]
  exact globalDim_drinfeldCenter_eq_sq k C

/-- The global dimension of a Deligne product of two fusion categories over an algebraically
closed field is the product of their global dimensions. -/
theorem fusionGlobalDim_eq_mul_of_isDeligneProduct {E : Type u''} [Category.{v} E]
    [Preadditive E] [Linear k E] [MonoidalCategory E] [RightRigidCategory E] [IsFusion k E]
    {D' : Type u'} [Category.{v} D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D']
    [RightRigidCategory D'] [IsFusion k D'] {T : C × D' ⥤ E} [T.Monoidal]
    (hT : IsDeligneProduct k T) :
    fusionGlobalDim k E = fusionGlobalDim k C * fusionGlobalDim k D' := by
  rw [fusionGlobalDim_eq_globalDim_of_isAlgClosed, fusionGlobalDim_eq_globalDim_of_isAlgClosed,
    fusionGlobalDim_eq_globalDim_of_isAlgClosed]
  exact globalDim_eq_mul_of_isDeligneProduct hT

end Rules

/-! ### Vector spaces -/

section Vec

variable (K : Type u) [Field K]

attribute [local instance] fgModuleCat_isFusion fgModuleCat_simple_field

/-- The category of finite-dimensional vector spaces over any field has global dimension `1`:
its only class of simple objects is that of the lines, and every isomorphism of a line with its
double dual gives the squared norm `1`. -/
theorem fusionGlobalDim_vec : fusionGlobalDim K (FGModuleCat.{u} K) = 1 := by
  let _ := fgModuleCatSimpleClassUnique K
  rw [fusionGlobalDim_eq_finsum_squaredNormOf K _ (fgModuleCat_simple_end_scalar K) fun c =>
    (nonempty_iso_rightDual_rightDual K c.out).some, finsum_unique]
  exact (squaredNormOf_eq K _).trans
    (fgModuleCat_endScalar_quantumTrace_mul_of_finrank_eq_one K _
      (fgModuleCat_finrank_eq_one_of_simple _) _)

/-- The rational vector spaces have global dimension `1`. -/
theorem fusionGlobalDim_vec_rat : fusionGlobalDim ℚ (FGModuleCat.{0} ℚ) = 1 :=
  fusionGlobalDim_vec ℚ

end Vec

/-! ### Representations of finite groups -/

section Rep

variable (K : Type) [Field K]

/-- The representations of the group `ℤˣ` with two elements, over a field in which `2 ≠ 0`,
have global dimension `2`: the trivial line and the sign line are the two classes of simple
objects, each of squared norm `1` for every isomorphism with the double dual. -/
theorem fusionGlobalDim_fdRep_intUnits [IsFusion K (FDRep K ℤˣ)] (h2 : (2 : K) ≠ 0) :
    fusionGlobalDim K (FDRep K ℤˣ) = 2 := by
  let S : Fin 2 → FDRep K ℤˣ := ![characterLine (1 : ℤˣ →* K), characterLine (intUnitsSign K)]
  have hS : ∀ i, Simple (S i) := fun i => by
    fin_cases i
    · exact characterLine_simple (1 : ℤˣ →* K)
    · exact characterLine_simple (intUnitsSign K)
  have hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact fun _ => rfl
    · rintro ⟨e⟩
      exact ((characterLine_intUnitsSign_not_iso K h2).false e.symm).elim
    · rintro ⟨e⟩
      exact ((characterLine_intUnitsSign_not_iso K h2).false e).elim
    · exact fun _ => rfl
  have hsurj : ∀ X : FDRep K ℤˣ, Simple X → ∃ i, Nonempty (X ≅ S i) := by
    intro X hX
    rcases fdRep_intUnits_simple_iso K X with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  rw [fusionGlobalDim_eq_sum_of_forall K S hinj hsurj (fun _ => 1) (fun i ψ =>
    (squaredNormOf_eq K ψ).trans (fdRep_intUnits_endScalar_quantumTrace_mul K (S i) ψ))
    (fdRep_intUnits_simple_end_scalar K), Fin.sum_univ_two]
  exact one_add_one_eq_two

end Rep

section FiniteGroup

variable (k : Type u) [Field k] [IsAlgClosed k] (G : Type u) [Group G] [Finite G]
  [NeZero (Nat.card G : k)]

attribute [local instance] fdRep_isFusion

/-- The representations of a finite group over an algebraically closed field in which the
order of the group is not zero have global dimension the order of the group: the squared norm
of a simple representation is the square of its dimension. -/
theorem fusionGlobalDim_fdRep : fusionGlobalDim k (FDRep k G) = (Nat.card G : k) := by
  rw [← fdRep_finsum_sq_finrank k G, fusionGlobalDim_eq_finsum_squaredNormOf k _
    (simple_end_scalar_of_isAlgClosed k) fun c => (nonempty_iso_rightDual_rightDual k c.out).some]
  refine finsum_congr fun c => ?_
  rw [squaredNormOf_eq]
  exact fdRep_endScalar_quantumTrace_mul k G c.out _

end FiniteGroup

section Values

attribute [local instance] fdRep_isFusion

/-- The complex representations of the group with two elements have global dimension `2`. -/
theorem fusionGlobalDim_fdRep_intUnits_complex :
    fusionGlobalDim ℂ (FDRep ℂ ℤˣ) = 2 :=
  fusionGlobalDim_fdRep_intUnits ℂ two_ne_zero

/-- The complex representations of the dihedral group of order six have global dimension
`6 = 1 + 1 + 4`: two lines and a plane. -/
theorem fusionGlobalDim_fdRep_dihedralThree :
    fusionGlobalDim ℂ (FDRep ℂ (DihedralGroup 3)) = 6 := by
  rw [fusionGlobalDim_fdRep ℂ (DihedralGroup 3), Nat.card_eq_fintype_card, DihedralGroup.card]
  norm_num

/-- The global dimension is not the number of classes of simple objects: the dihedral group
of order six has three classes of simple complex representations. -/
theorem fusionGlobalDim_fdRep_dihedralThree_ne_card :
    fusionGlobalDim ℂ (FDRep ℂ (DihedralGroup 3)) ≠
      (Nat.card (SimpleClass (FDRep ℂ (DihedralGroup 3))) : ℂ) := by
  rw [fusionGlobalDim_fdRep_dihedralThree, fdRep_dihedralThree_card_simpleClass]
  norm_num

/-- The global dimension is not the sum of the dimensions of the simple objects either, which
is `1 + 1 + 2 = 4` for the dihedral group of order six. -/
theorem fusionGlobalDim_fdRep_dihedralThree_ne_sum_finrank :
    fusionGlobalDim ℂ (FDRep ℂ (DihedralGroup 3)) ≠
      ∑ᶠ a : SimpleClass (FDRep ℂ (DihedralGroup 3)), (finrank ℂ a.out : ℂ) := by
  rw [fusionGlobalDim_fdRep_dihedralThree,
    fdRep_dihedralThree_finsum_finrank fun n : ℕ => (n : ℂ)]
  norm_num

end Values

/-! ### The Fibonacci categories -/

section Fibonacci

open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion

/-- The Fibonacci category with parameter `a` over an algebraically closed field has global
dimension `1 + a⁻²`, the unit object and the object `τ` of squared norm `a⁻²`: a value that
is not an integer. -/
theorem fusionGlobalDim_fib {k : Type v} [Field k] [IsAlgClosed k] (d : Datum k)
    [RightRigidCategory (Fib d)] :
    fusionGlobalDim k (Fib d) = 1 + (d.a⁻¹) ^ 2 :=
  (fusionGlobalDim_eq_globalDim_of_isAlgClosed k (Fib d)).trans (Fib.globalDim_eq d)

end Fibonacci

end FusionGlobalDimSanity

end TensorCat
