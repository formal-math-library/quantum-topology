import Canon.VerlindeSL.Category
import Canon.Lemmas.QuantumMatrix.SquareComodule
import Canon.Lemmas.Tilting.General.Existence
import Canon.Lemmas.VerlindeSL.Semisimple
import Canon.Lemmas.VerlindeSL.Rigid
import Canon.Lemmas.VerlindeSL.Sphericity
import Canon.Lemmas.VerlindeSL.ModularVer
import Canon.Lemmas.VerlindeSL.LevelTwo
import Canon.Lemmas.VerlindeSL.Fusion
import Canon.Lemmas.VerlindeSL.SimpleCount
import Canon.Lemmas.VerlindeSL.GenericParameter
import Canon.Lemmas.VerlindeSL.LowestLevels
import Canon.Lemmas.VerlindeSL.TiltingModules.Equivalence
import Canon.Lemmas.VerlindeSL.VectorSelfDual
import Canon.Lemmas.TensorCat.GradingEpi
import Canon.TensorCat.CocycleTwist
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Canon.Lemmas.FurtherTheorems.VerlindeTilting.QuantumGroupCategory
import Canon.Lemmas.VerlindeSL.VectorFusion

/-!
# Tests for the Verlinde category of `SL_n`

* The pivot: its diagonal entries `q ^ (n - 1 - 2 i)`, for `n = 2` and `n = 3` and in general;
  for `q = 1` it is the counit and the quantum trace is the trace.
* The quantum trace: the unit comodule has quantum dimension `1`, the vector comodule
  `∑ i, q ^ (n - 1 - 2 i)`, that is `q + q⁻¹` for `n = 2`; the quantum trace is cyclic and
  multiplicative for tensor products.
* Tilting comodules: the category consists of the comodules that have a Weyl filtration and whose
  dual has one, for every `q` and `n`; the unit and the vector comodule, tensor products, direct
  sums, retracts and duals. When `q ^ 2` is not a root of unity or has order at least `n`, every
  tilting comodule is obtained from the vector comodule by tensor products, direct sums and
  retracts.
* Negligible morphisms: a morphism `f` is negligible exactly when the quantum trace of `f ≫ g`
  vanishes for every `g`; the identity of the unit is not negligible, and the identity of the
  vector comodule is negligible exactly when `∑ i, q ^ (n - 1 - 2 i) = 0`, for `n = 2` when
  `q ^ 2 = -1`.
* The Verlinde category: a morphism `f` vanishes in it exactly when it is negligible, that is
  when the quantum trace of `f ≫ g` vanishes for every `g`, or of `(W ⊗ f ⊗ Z) ≫ g` for all
  tilting `W`, `Z` and every `g`; the unit object is not zero and its endomorphisms are the
  scalars; the quantum dimension is an invariant of isomorphism classes, so that the vector
  object is not isomorphic to the unit object unless `∑ i, q ^ (n - 1 - 2 i) = 1`. The vector
  object is zero exactly when `q ^ 2 ≠ 1` and the order of `q ^ 2` divides `n`: it is zero at
  level `0`, where the order is `n ≥ 2`, and it is not zero at positive level, where the order
  exceeds `n`, nor when `q ^ 2` is not a root of unity. For `n = 2` the tensor square of the
  vector object is isomorphic to the unit object exactly when `q ^ 4 + q ^ 2 + 1 = 0`, so at
  level `1`, where the order of `q ^ 2` is `3`: the summand of `V ⊗ V` complementary to the
  invariant vector has quantum dimension `q ^ 2 + 1 + q ^ (-2)` and becomes zero.
* The categories of lowest level: for `q ^ 2 ≠ 1` the endomorphisms of the vector object are
  the scalars, and for `n ≥ 2` there are no non-zero morphisms between the unit object and the
  vector object. At level `0`, where `q ^ 2` has order `n ≥ 2` and the vector object is zero, every
  object is a direct sum of copies of the unit object, and the category is tensor equivalent to the
  category of finite-dimensional vector spaces; in particular it is a fusion category. At level `1`
  for `n = 2`, where the order of `q ^ 2` is `3`, every object is a direct sum of copies of the unit
  object and of the vector object, whose tensor square is the unit object. The two ways of
  contracting two of the three factors of `(V ⊗ V) ⊗ V` along a morphism `V ⊗ V ⟶ 𝟙` differ by
  the sign `-(q + q⁻¹)`, and the category is tensor equivalent to the category of
  finite-dimensional `ℤ/2`-graded vector spaces with associativity constraint the normalized
  `3`-cocycle whose value on the triple of generators is this sign and whose other values are
  `1`; in particular it is a fusion category. When `q` is a primitive sixth root of unity the
  sign is `-1` and the cocycle is the non-trivial one; when `q` is a primitive cube root of
  unity the sign is `1` and the cocycle is the trivial one.
* For `n ≥ 2` and `q ^ 2` of order at least `n` the category carries duals, a braiding and a twist
  that make it a ribbon fusion category; for `l > n ≥ 2` and `q = x ^ (-n)`, `x` a primitive
  `2 n l`-th root of unity, it is modular.
* Positive level for `n = 2`: when `q ^ 2` has order at least `4`, so at every level `k ≥ 2`,
  the tensor square of the vector object `V` is the direct sum of the unit object and of a simple
  object `S` isomorphic to neither of the unit object and `V`. At level `2`, so for `q` a
  primitive eighth root of unity, these three are all the simple objects and `S ⊗ V` is `V`:
  the fusion rules of Ising type.
* The fusion rules at every positive level: the simple objects are labelled by the dominant weights
  of the alcove, and the tensor product of the simple object of `a` with the vector object is the
  direct sum of the simple objects of the weights of the alcove that exceed `a` by a weight of the
  vector representation, each once. For `n = 2` these are the fusion rules of `SU(2)` at level `k`,
  with simple objects `V_0, …, V_k`.
* Semisimplicity, for every `q` and `n`: every object is a direct sum of finitely many simple
  objects; the class of an indecomposable tilting comodule is simple when its quantum dimension
  is not zero and is a zero object when it is zero, its endomorphisms are the scalars, and there
  are no non-zero morphisms between the classes of two indecomposable tilting comodules that
  are not isomorphic; every simple object is the class of an indecomposable tilting comodule of
  non-zero quantum dimension. The unit object is simple, and so is the vector object at
  positive level. At level `0` every simple object is isomorphic to the unit object, and at
  level `1` for `n = 2` to the unit object or to the vector object. The category is abelian,
  with finite-dimensional spaces of morphisms and objects of finite length, and its direct sums
  are the classes of the direct sums of comodules.
* The pivotal structure: the square of the antipode multiplies the generator `x i j` by the
  quotient of the `i`-th and `j`-th entry of the pivot; on every comodule the pivot acts
  invertibly, intertwining the coaction twisted by the square of the antipode with the coaction,
  compatibly with morphisms and tensor products; the traces weighted by the pivot and by its inverse
  agree (sphericity), and either gives the same negligible morphisms.
  The tensor product of the category is bilinear.
* For every `n ≥ 2` and `q ^ 2` of order at least `n` the category is a fusion category: a
  semisimple tensor category with finitely many simple objects up to isomorphism.
* Tilting modules: the quantum group of type `A_(n-1)` acts on the comodules through the coaction,
  and they form a full monoidal subcategory of its representations. For every `q`, a comodule is
  tilting exactly when its representation is a tilting module, that is, has a Weyl filtration and a
  dual Weyl filtration, and the vector comodule gives the indecomposable tilting module of the first
  fundamental weight. When `q ^ 2` is not a root of unity or has order at least `n`, every tilting
  module is the representation of a tilting comodule, so also the indecomposable one of each
  dominant highest weight, and the Verlinde category is tensor equivalent to the category of the
  quantum group, the tilting modules modulo negligible homomorphisms; for `n = 2` also to the
  Verlinde category of quantum `sl₂`. When `q ^ 2 = -1` the comodule
  of `O_q(SL_2)` whose coefficients are the squares of the generators is not tilting: its quantum
  dimension is `-2`, and at level `0` the quantum dimension of a tilting comodule is a natural
  number.
* Duals, for every `q` and `n`: a comodule is tilting exactly when its dual is, every object of the
  Verlinde category has a right and a left dual, and the category is a tensor category: locally
  finite abelian and rigid, with bilinear tensor product, and the endomorphisms of the unit object
  are the scalars. For `n = 2` the vector object is its own dual.
* The grading: the unit object has degree `a` only for `a = 1`, the vector object has the degree of
  the generator, and the grading is faithful when the vector object is not zero, so at positive
  level; when `q ^ 2` is not a root of unity or has order at least `n ≥ 2` it is faithful exactly
  then, and not at level `0`, where only the trivial degree occurs. For `n ≥ 2` a vector object that
  is not zero is not isomorphic to the unit object. The degree of the class of a tilting comodule is
  read off from any decomposition of the comodule into homogeneous parts, so that it does not depend
  on a choice. The class of a tilting comodule without non-zero negligible endomorphisms is
  homogeneous of degree `a` exactly when the comodule is: where the quotient identifies nothing, the
  grading of the comodules by the characters of the centre is given back. For `q` not a root of
  unity this is so for every finite-dimensional comodule: each is tilting, no non-zero morphism is
  negligible, so the quotient functor is faithful, and the degrees are those of the comodules.
* The twist by a 3-cocycle: in the twist of the Verlinde category along its grading by a
  normalized 3-cocycle `ω` of `ℤ/n`, the associativity isomorphism of three copies of the vector
  object is that of the Verlinde category multiplied by the value of `ω` at the generator. At
  level `1` for `n = 2` the sign comparing the two contractions of `(V ⊗ V) ⊗ V` is divided by
  this value, and the twist is tensor equivalent to the `ℤ/2`-graded vector spaces with the
  normalized cocycle whose value on the triple of generators is the new sign. So the twist by
  the non-trivial cocycle of the category at a primitive sixth root of unity is tensor
  equivalent to the category at a primitive cube root of unity, and the twist of the category
  at a primitive cube root of unity to the category at a primitive sixth root of unity.
-/

namespace VerlindeSL.Sanity

open CategoryTheory MonoidalCategory QuantumGroup

variable {q : ℂˣ} {n : ℕ}

/-- The vector comodule `ℂ ^ n` of `O_q(SL_n)`, as a tilting comodule. -/
noncomputable def tiltingVector (q : ℂˣ) (n : ℕ) : (tilting q n).FullSubcategory :=
  ⟨OqSL.vectorComodule q n, tilting_vectorComodule q n⟩

/-- The quotient functor from the category of tilting comodules to the Verlinde category: the
identity on objects, and the passage to classes modulo negligible morphisms. -/
noncomputable def quotientFunctor (q : ℂˣ) (n : ℕ) : (tilting q n).FullSubcategory ⥤ (Ver q n).1 :=
  (negligibleIdeal q n).quotientFunctor

/-- The vector object of the Verlinde category: the class of the vector comodule. -/
noncomputable def vector (q : ℂˣ) (n : ℕ) : (Ver q n).1 :=
  (quotientFunctor q n).obj (tiltingVector q n)

/-- When `q ^ 2` has order `3`, the parameter satisfies `q ^ 4 + q ^ 2 + 1 = 0`. -/
theorem pow_four_add_of_orderOf (h : orderOf ((q : ℂ) ^ 2) = 3) :
    (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0 := by
  have h3 : ((q : ℂ) ^ 2) ^ 3 = 1 := h ▸ pow_orderOf_eq_one _
  have h1 : (q : ℂ) ^ 2 - 1 ≠ 0 := fun h0 => by
    rw [sub_eq_zero, ← orderOf_eq_one_iff, h] at h0
    norm_num at h0
  refine mul_left_cancel₀ h1 ?_
  linear_combination h3

/-- A primitive sixth root of unity `q` satisfies `q ^ 4 + q ^ 2 + 1 = 0` and `q + q⁻¹ = 1`. -/
theorem pow_four_add_of_isPrimitiveRoot_six (hq : IsPrimitiveRoot (q : ℂ) 6) :
    (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0 ∧ (q : ℂ) + (q : ℂ)⁻¹ = 1 := by
  have h6 : (q : ℂ) ^ 2 - (q : ℂ) + 1 = 0 := by
    have h := hq.isRoot_cyclotomic (by norm_num)
    rw [Polynomial.cyclotomic_six] at h
    simpa using h
  refine ⟨by linear_combination ((q : ℂ) ^ 2 + (q : ℂ) + 1) * h6, ?_⟩
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  field_simp
  linear_combination h6

/-- A primitive cube root of unity `q` satisfies `q ^ 4 + q ^ 2 + 1 = 0` and `q + q⁻¹ = -1`. -/
theorem pow_four_add_of_isPrimitiveRoot_three (hq : IsPrimitiveRoot (q : ℂ) 3) :
    (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0 ∧ (q : ℂ) + (q : ℂ)⁻¹ = -1 := by
  have h3 : (q : ℂ) ^ 2 + (q : ℂ) + 1 = 0 := by
    have h := hq.isRoot_cyclotomic (by norm_num)
    rw [Polynomial.cyclotomic_three] at h
    simpa using h
  refine ⟨by linear_combination ((q : ℂ) ^ 2 - (q : ℂ) + 1) * h3, ?_⟩
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  field_simp
  linear_combination h3

/-! ### The pivot -/

theorem pivotWeight_two (q : ℂˣ) :
    pivotWeight q 2 0 = q ∧ pivotWeight q 2 1 = (q : ℂ)⁻¹ := by
  simp [pivotWeight]

theorem pivotWeight_three (q : ℂˣ) :
    pivotWeight q 3 0 = (q : ℂ) ^ 2 ∧ pivotWeight q 3 1 = 1 ∧
      pivotWeight q 3 2 = ((q : ℂ)⁻¹) ^ 2 := by
  simp [pivotWeight]

theorem pivotWeight_zpow (i : Fin n) :
    pivotWeight q n i = (q : ℂ) ^ ((n : ℤ) - 1 - 2 * (i : ℤ)) :=
  pivotWeight_eq_zpow i

theorem pivotWeight_mul_rev (i : Fin n) : pivotWeight q n i * pivotWeight q n i.rev = 1 := by
  have hq : (q : ℂ) ≠ 0 := q.ne_zero
  have hi : (i : ℕ) + 1 ≤ n := i.isLt
  rw [pivotWeight_eq_zpow, pivotWeight_eq_zpow, ← zpow_add₀ hq, Fin.val_rev]
  have : ((n : ℤ) - 1 - 2 * (i : ℤ)) + ((n : ℤ) - 1 - 2 * ((n - (i + 1) : ℕ) : ℤ)) = 0 := by
    omega
  rw [this, zpow_zero]

theorem pivot_x_diag (i : Fin n) :
    pivot q n (OqSL.x i i) = (q : ℂ) ^ ((n : ℤ) - 1 - 2 * (i : ℤ)) := by
  rw [pivot_x, if_pos rfl, pivotWeight_eq_zpow]

theorem pivot_x_off {i j : Fin n} (h : i ≠ j) : pivot q n (OqSL.x i j) = 0 := by
  rw [pivot_x, if_neg h]

theorem pivot_x_two (q : ℂˣ) :
    pivot q 2 (OqSL.x 0 0) = q ∧ pivot q 2 (OqSL.x 0 1) = 0 ∧ pivot q 2 (OqSL.x 1 0) = 0 ∧
      pivot q 2 (OqSL.x 1 1) = (q : ℂ)⁻¹ := by
  simp [pivotWeight]

theorem pivot_one_eq_counit (n : ℕ) (a : (OqSL ℂ (1 : ℂˣ) n).1) :
    pivot (1 : ℂˣ) n a = Coalgebra.counit a := by
  rw [pivot_one]
  rfl

/-! ### The quantum trace -/

theorem quantumTrace_unit : quantumTraceB (𝟙_ (FDComod ℂ (OqSL ℂ q n).1)) (𝟙 _) = 1 :=
  quantumTrace_id_unit

theorem quantumTrace_vector :
    quantumTraceB (OqSL.vectorComodule q n) (𝟙 _) =
      ∑ i : Fin n, (q : ℂ) ^ ((n : ℤ) - 1 - 2 * (i : ℤ)) := by
  rw [quantumTrace_id_vectorComodule]
  exact Finset.sum_congr rfl fun i _ => pivotWeight_eq_zpow i

theorem quantumTrace_vector_two (q : ℂˣ) :
    quantumTraceB (OqSL.vectorComodule q 2) (𝟙 _) = (q : ℂ) + (q : ℂ)⁻¹ := by
  rw [quantumTrace_id_vectorComodule, Fin.sum_univ_two]
  simp [pivotWeight]

theorem quantumTrace_vector_three (q : ℂˣ) :
    quantumTraceB (OqSL.vectorComodule q 3) (𝟙 _) = (q : ℂ) ^ 2 + 1 + ((q : ℂ)⁻¹) ^ 2 := by
  rw [quantumTrace_id_vectorComodule, Fin.sum_univ_three]
  simp [pivotWeight]

theorem quantumTrace_vector_tensor_vector (q : ℂˣ) :
    quantumTraceB (OqSL.vectorComodule q 2 ⊗ OqSL.vectorComodule q 2) (𝟙 _) =
      ((q : ℂ) + (q : ℂ)⁻¹) ^ 2 := by
  rw [← id_tensorHom_id, quantumTrace_tensorHom, quantumTrace_vector_two, sq]

theorem quantumTrace_tensor {X Y : FDComod ℂ (OqSL ℂ q n).1} (f : X ⟶ X) (g : Y ⟶ Y) :
    quantumTraceB (X ⊗ Y) (f ⊗ₘ g) = quantumTraceB X f * quantumTraceB Y g :=
  quantumTrace_tensorHom f g

theorem quantumTrace_comm {X Y : FDComod ℂ (OqSL ℂ q n).1} (f : X ⟶ Y) (g : Y ⟶ X) :
    quantumTraceB X (f ≫ g) = quantumTraceB Y (g ≫ f) :=
  quantumTrace_comp_comm f g

theorem quantumTrace_smul_id (c : ℂ) :
    quantumTraceB (OqSL.vectorComodule q 2) (c • 𝟙 _) = c * ((q : ℂ) + (q : ℂ)⁻¹) := by
  rw [map_smul, quantumTrace_vector_two, smul_eq_mul]

theorem quantumTrace_classical {X : FDComod ℂ (OqSL ℂ (1 : ℂˣ) n).1} (f : X ⟶ X) :
    quantumTraceB X f = LinearMap.trace ℂ X (FDComod.Hom.toLinearMap f) :=
  quantumTrace_one f

theorem quantumTrace_vector_classical :
    quantumTraceB (OqSL.vectorComodule (1 : ℂˣ) n) (𝟙 _) = n := by
  rw [quantumTrace_id_vectorComodule]
  simp [pivotWeight]

/-! ### Tilting comodules -/

/-- The objects of the category are the tilting comodules: those that have a Weyl filtration and
whose dual has one. -/
theorem tilting_iff_isTiltingComodule (q : ℂˣ) (n : ℕ) (X : FDComod ℂ (OqSL ℂ q n).1) :
    tilting q n X ↔ IsTiltingComodule X :=
  VerlindeSL.tilting_iff_isTiltingComodule q n X

theorem tilting_unit : tilting q n (𝟙_ (FDComod ℂ (OqSL ℂ q n).1)) :=
  VerlindeSL.tilting_unit q n

theorem tilting_vector : tilting q n (OqSL.vectorComodule q n) :=
  tilting_vectorComodule q n

theorem tilting_vector_tensor_vector :
    tilting q n (OqSL.vectorComodule q n ⊗ OqSL.vectorComodule q n) :=
  tilting_tensor (tilting_vectorComodule q n) (tilting_vectorComodule q n)

theorem tilting_retract {X Y : FDComod ℂ (OqSL ℂ q n).1} (i : X ⟶ Y) (r : Y ⟶ X)
    (h : i ≫ r = 𝟙 X) (hY : tilting q n Y) : tilting q n X :=
  tilting_of_retract ⟨i, r, h⟩ hY

theorem tilting_biprod {X Y : FDComod ℂ (OqSL ℂ q n).1} (b : Limits.BinaryBicone X Y)
    (hb : b.IsBilimit) (hX : tilting q n X) (hY : tilting q n Y) : tilting q n b.pt :=
  VerlindeSL.tilting_biprod b hb hX hY

theorem tilting_of_iso {X Y : FDComod ℂ (OqSL ℂ q n).1} (e : X ≅ Y) (hX : tilting q n X) :
    tilting q n Y :=
  tilting_of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩ hX

/-- When `q ^ 2` is not a root of unity or has order at least `n`, the tilting comodules are the
smallest class that contains the vector comodule and is closed under tensor products, direct sums
and retracts. -/
theorem tilting_induction (hn : n ≠ 0) (hq : orderOf (q ^ 2) = 0 ∨ n ≤ orderOf (q ^ 2))
    (P : ObjectProperty (FDComod ℂ (OqSL ℂ q n).1)) [P.IsMonoidal] [P.IsStableUnderRetracts]
    (hP : ∀ (Y Z : FDComod ℂ (OqSL ℂ q n).1) (b : Limits.BinaryBicone Y Z),
      b.IsBilimit → P Y → P Z → P b.pt)
    (hV : P (OqSL.vectorComodule q n)) (X : FDComod ℂ (OqSL ℂ q n).1) (hX : tilting q n X) :
    P X :=
  tilting_le hn hq hP hV X hX

/-! ### Negligible morphisms -/

theorem mem_negligibleIdeal_iff {X Y : (tilting q n).FullSubcategory} (f : X ⟶ Y) :
    f ∈ (negligibleIdeal q n).hom X Y ↔
      ∀ (W Z : (tilting q n).FullSubcategory) (g : (W ⊗ Y) ⊗ Z ⟶ (W ⊗ X) ⊗ Z),
        quantumTraceB ((W ⊗ X) ⊗ Z).obj ((W ◁ f) ▷ Z ≫ g).hom = 0 :=
  Iff.rfl

theorem mem_negligibleIdeal_iff_trace {X Y : (tilting q n).FullSubcategory} (f : X ⟶ Y) :
    f ∈ (negligibleIdeal q n).hom X Y ↔
      ∀ g : Y ⟶ X, quantumTraceB X.obj (f ≫ g).hom = 0 :=
  mem_negligibleIdeal_iff_forall_comp f

theorem zero_mem_negligibleIdeal (X Y : (tilting q n).FullSubcategory) :
    (0 : X ⟶ Y) ∈ (negligibleIdeal q n).hom X Y :=
  ((negligibleIdeal q n).hom X Y).zero_mem

theorem tiltingTrace_comp_eq_zero {X Y : (tilting q n).FullSubcategory} {f : X ⟶ Y}
    (hf : f ∈ (negligibleIdeal q n).hom X Y) (g : Y ⟶ X) :
    quantumTraceB X.obj (f ≫ g).hom = 0 :=
  tiltingTrace_comp_eq_zero_of_mem hf g

theorem quantumTrace_eq_zero_of_mem {X : (tilting q n).FullSubcategory} {f : X ⟶ X}
    (hf : f ∈ (negligibleIdeal q n).hom X X) : quantumTraceB X.obj f.hom = 0 :=
  tiltingTrace_eq_zero_of_mem hf

theorem id_unit_not_mem_negligibleIdeal :
    𝟙 (𝟙_ (tilting q n).FullSubcategory) ∉ (negligibleIdeal q n).hom _ _ :=
  id_unit_notMem_negligibleIdeal

theorem id_vector_mem_negligibleIdeal_iff :
    𝟙 (tiltingVector q n) ∈ (negligibleIdeal q n).hom _ _ ↔
      ∑ i : Fin n, (q : ℂ) ^ ((n : ℤ) - 1 - 2 * (i : ℤ)) = 0 := by
  rw [← Ver.quotientFunctor_map_eq_zero_iff, CategoryTheory.Functor.map_id,
    ← Limits.IsZero.iff_id_eq_zero]
  exact Ver.isZero_vector_iff.trans
    (Eq.congr_left (Finset.sum_congr rfl fun i _ => pivotWeight_eq_zpow i))

theorem id_vector_two_mem_negligibleIdeal_iff (q : ℂˣ) :
    𝟙 (tiltingVector q 2) ∈ (negligibleIdeal q 2).hom _ _ ↔ (q : ℂ) ^ 2 = -1 := by
  have hq : (q : ℂ) ≠ 0 := q.ne_zero
  rw [id_vector_mem_negligibleIdeal_iff, Fin.sum_univ_two]
  have h : (q : ℂ) ^ ((2 : ℕ) - 1 - 2 * ((0 : Fin 2) : ℕ) : ℤ) +
      (q : ℂ) ^ ((2 : ℕ) - 1 - 2 * ((1 : Fin 2) : ℕ) : ℤ) = (q : ℂ) + (q : ℂ)⁻¹ := by
    norm_num
  rw [h]
  constructor
  · intro h0
    field_simp at h0
    linear_combination h0
  · intro h0
    field_simp
    linear_combination h0

theorem smul_id_unit_mem_negligibleIdeal_iff (c : ℂ) :
    c • 𝟙 (𝟙_ (tilting q n).FullSubcategory) ∈ (negligibleIdeal q n).hom _ _ ↔ c = 0 := by
  refine ⟨fun hf => ?_, fun hc => ?_⟩
  · have h0 := tiltingTrace_eq_zero_of_mem hf
    rw [map_smul, tiltingTrace_id_unit, smul_eq_mul, mul_one] at h0
    exact h0
  · rw [hc, zero_smul]
    exact ((negligibleIdeal q n).hom _ _).zero_mem

/-! ### The Verlinde category -/

theorem map_eq_zero_iff {X Y : (tilting q n).FullSubcategory} (f : X ⟶ Y) :
    (quotientFunctor q n).map f = 0 ↔ f ∈ (negligibleIdeal q n).hom X Y :=
  Ver.quotientFunctor_map_eq_zero_iff f

theorem map_eq_zero_iff_trace {X Y : (tilting q n).FullSubcategory} (f : X ⟶ Y) :
    (quotientFunctor q n).map f = 0 ↔ ∀ g : Y ⟶ X, quantumTraceB X.obj (f ≫ g).hom = 0 :=
  (map_eq_zero_iff f).trans (mem_negligibleIdeal_iff_trace f)

theorem map_eq_zero_iff_trace_tensor {X Y : (tilting q n).FullSubcategory} (f : X ⟶ Y) :
    (quotientFunctor q n).map f = 0 ↔
      ∀ (W Z : (tilting q n).FullSubcategory) (g : (W ⊗ Y) ⊗ Z ⟶ (W ⊗ X) ⊗ Z),
        quantumTraceB ((W ⊗ X) ⊗ Z).obj ((W ◁ f) ▷ Z ≫ g).hom = 0 :=
  (map_eq_zero_iff f).trans (mem_negligibleIdeal_iff f)

theorem map_surjective (X Y : (tilting q n).FullSubcategory) :
    Function.Surjective ((quotientFunctor q n).map : (X ⟶ Y) → _) :=
  Ver.quotientFunctor_map_surjective X Y

theorem id_unit_ne_zero : 𝟙 (𝟙_ (Ver q n).1) ≠ 0 :=
  Ver.id_unit_ne_zero

theorem unit_not_isZero : ¬ Limits.IsZero (𝟙_ (Ver q n).1) := fun h =>
  Ver.id_unit_ne_zero (h.eq_of_src _ _)

theorem end_unit (f : 𝟙_ (Ver q n).1 ⟶ 𝟙_ (Ver q n).1) : ∃ c : ℂ, f = c • 𝟙 (𝟙_ (Ver q n).1) :=
  Ver.exists_eq_smul_id_unit f

theorem quantumDimension_eq_of_iso {X Y : (tilting q n).FullSubcategory}
    (e : (quotientFunctor q n).obj X ≅ (quotientFunctor q n).obj Y) :
    quantumTraceB X.obj (𝟙 _) = quantumTraceB Y.obj (𝟙 _) :=
  Ver.tiltingTrace_id_eq_of_iso e

theorem isZero_vector_iff :
    Limits.IsZero (vector q n) ↔ ∑ i : Fin n, (q : ℂ) ^ ((n : ℤ) - 1 - 2 * (i : ℤ)) = 0 :=
  Ver.isZero_vector_iff.trans
    (Eq.congr_left (Finset.sum_congr rfl fun i _ => pivotWeight_eq_zpow i))

theorem isZero_vector_iff_pow (hn : 0 < n) :
    Limits.IsZero (vector q n) ↔ (q : ℂ) ^ 2 ≠ 1 ∧ (q : ℂ) ^ (2 * n) = 1 := by
  rw [pow_mul]
  exact Ver.isZero_vector_iff.trans (sum_pivotWeight_eq_zero_iff q hn)

theorem isZero_vector_iff_orderOf (hn : 0 < n) :
    Limits.IsZero (vector q n) ↔ orderOf ((q : ℂ) ^ 2) ≠ 1 ∧ orderOf ((q : ℂ) ^ 2) ∣ n := by
  rw [isZero_vector_iff_pow hn, pow_mul, orderOf_dvd_iff_pow_eq_one, Ne, Ne, orderOf_eq_one_iff]

theorem isZero_vector_two_iff (q : ℂˣ) : Limits.IsZero (vector q 2) ↔ (q : ℂ) ^ 2 = -1 := by
  rw [isZero_vector_iff_pow two_pos]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ((q : ℂ) ^ 2 - 1) * ((q : ℂ) ^ 2 + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd (sub_eq_zero.1 h) h1
    · linear_combination h
  · intro h
    refine ⟨fun h1 => ?_, by rw [pow_mul, h]; norm_num⟩
    rw [h1] at h
    norm_num at h

theorem isZero_vector_of_orderOf_eq (hn : 2 ≤ n) (h : orderOf ((q : ℂ) ^ 2) = n) :
    Limits.IsZero (vector q n) :=
  (isZero_vector_iff_orderOf (by omega)).2 ⟨by omega, h ▸ dvd_rfl⟩

theorem not_isZero_vector_of_lt_orderOf (hn : 0 < n) (h : n < orderOf ((q : ℂ) ^ 2)) :
    ¬ Limits.IsZero (vector q n) := fun h0 =>
  absurd (Nat.le_of_dvd hn ((isZero_vector_iff_orderOf hn).1 h0).2) (by omega)

theorem not_isZero_vector_of_orderOf_eq_zero (hn : 0 < n) (h : orderOf ((q : ℂ) ^ 2) = 0) :
    ¬ Limits.IsZero (vector q n) := fun h0 => by
  have h1 := ((isZero_vector_iff_orderOf hn).1 h0).2
  rw [h, zero_dvd_iff] at h1
  omega

theorem vector_not_iso_unit (h : ∑ i : Fin n, (q : ℂ) ^ ((n : ℤ) - 1 - 2 * (i : ℤ)) ≠ 1) :
    IsEmpty (vector q n ≅ 𝟙_ (Ver q n).1) := by
  refine ⟨fun e => h ?_⟩
  have h1 := Ver.tiltingTrace_id_eq_of_iso (X := tiltingVector q n)
    (Y := 𝟙_ (tilting q n).FullSubcategory) e
  rw [tiltingTrace_id_unit] at h1
  exact (Finset.sum_congr rfl fun i _ => (pivotWeight_eq_zpow i).symm).trans
    ((tiltingTrace_id_vector (q := q) (n := n)).symm.trans h1)

theorem vector_two_not_iso_unit (q : ℂˣ) (h : (q : ℂ) ^ 2 - q + 1 ≠ 0) :
    IsEmpty (vector q 2 ≅ 𝟙_ (Ver q 2).1) := by
  refine ⟨fun e => h ?_⟩
  have h1 := Ver.tiltingTrace_id_eq_of_iso (X := tiltingVector q 2)
    (Y := 𝟙_ (tilting q 2).FullSubcategory) e
  have h2 : tiltingTrace (tiltingVector q 2) (𝟙 _) = (q : ℂ) + (q : ℂ)⁻¹ :=
    quantumTrace_vector_two q
  rw [h2, tiltingTrace_id_unit] at h1
  have hq : (q : ℂ) ≠ 0 := q.ne_zero
  field_simp at h1
  linear_combination h1

theorem vector_tensor_vector_iso_unit_iff (q : ℂˣ) :
    Nonempty (vector q 2 ⊗ vector q 2 ≅ 𝟙_ (Ver q 2).1) ↔
      (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0 := by
  refine ⟨fun ⟨e⟩ => ?_, fun hq => Ver.nonempty_vector_tensor_vector_iso_unit hq⟩
  have h1 := Ver.tiltingTrace_id_eq_of_iso (X := tiltingVector q 2 ⊗ tiltingVector q 2)
    (Y := 𝟙_ (tilting q 2).FullSubcategory) e
  have h2 : tiltingTrace (tiltingVector q 2) (𝟙 _) = (q : ℂ) + (q : ℂ)⁻¹ :=
    quantumTrace_vector_two q
  rw [tiltingTrace_id_tensor, h2, tiltingTrace_id_unit] at h1
  have hq : (q : ℂ) ≠ 0 := q.ne_zero
  field_simp at h1
  linear_combination h1

theorem vector_tensor_vector_iso_unit_of_orderOf (q : ℂˣ) (h : orderOf ((q : ℂ) ^ 2) = 3) :
    Nonempty (vector q 2 ⊗ vector q 2 ≅ 𝟙_ (Ver q 2).1) :=
  (vector_tensor_vector_iso_unit_iff q).2 (pow_four_add_of_orderOf h)

/-! ### The categories of lowest level -/

theorem end_vector (hq : (q : ℂ) ^ 2 ≠ 1) (f : vector q n ⟶ vector q n) :
    ∃ c : ℂ, f = c • 𝟙 (vector q n) :=
  Ver.exists_eq_smul_id_vector hq f

theorem hom_unit_vector_eq_zero (hn : 2 ≤ n) (f : 𝟙_ (Ver q n).1 ⟶ vector q n) : f = 0 :=
  (Ver.eq_zero_of_unit_vector hn).1 f

theorem hom_vector_unit_eq_zero (hn : 2 ≤ n) (f : vector q n ⟶ 𝟙_ (Ver q n).1) : f = 0 :=
  (Ver.eq_zero_of_unit_vector hn).2 f

theorem exists_biproduct_unit_of_orderOf_eq (hn : 2 ≤ n) (h : orderOf ((q : ℂ) ^ 2) = n)
    (X : (Ver q n).1) :
    ∃ (m : ℕ) (b : Limits.Bicone fun _ : Fin m => 𝟙_ (Ver q n).1),
      b.pt = X ∧ Nonempty b.IsBilimit :=
  Ver.exists_bicone_unit hn (by rwa [← orderOf_units, Units.val_pow_eq_pow_val]) X

theorem tensorEquivalent_fgModuleCat_of_orderOf_eq (hn : 2 ≤ n)
    (h : orderOf ((q : ℂ) ^ 2) = n) :
    TensorCat.IsTensorEquivalent ℂ (Ver q n).1 (FGModuleCat.{0} ℂ) :=
  Ver.isTensorEquivalent_fgModuleCat hn (by rwa [← orderOf_units, Units.val_pow_eq_pow_val])

theorem isFusion_of_orderOf_eq (hn : 2 ≤ n) (h : orderOf ((q : ℂ) ^ 2) = n) :
    TensorCat.IsFusion ℂ (Ver q n).1 :=
  Ver.isFusion_of_orderOf_eq hn (by rwa [← orderOf_units, Units.val_pow_eq_pow_val])

theorem exists_biproduct_unit_vector (hq : (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0) (X : (Ver q 2).1) :
    ∃ (m₀ m₁ : ℕ) (b : Limits.Bicone (Sum.elim (fun _ : Fin m₀ => 𝟙_ (Ver q 2).1)
        (fun _ : Fin m₁ => vector q 2))),
      b.pt = X ∧ Nonempty b.IsBilimit :=
  Ver.exists_bicone_unit_vector hq X

theorem exists_biproduct_unit_vector_of_orderOf (h : orderOf ((q : ℂ) ^ 2) = 3)
    (X : (Ver q 2).1) :
    ∃ (m₀ m₁ : ℕ) (b : Limits.Bicone (Sum.elim (fun _ : Fin m₀ => 𝟙_ (Ver q 2).1)
        (fun _ : Fin m₁ => vector q 2))),
      b.pt = X ∧ Nonempty b.IsBilimit :=
  exists_biproduct_unit_vector (pow_four_add_of_orderOf h) X

theorem associator_vector (hq : (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0)
    (f : vector q 2 ⊗ vector q 2 ⟶ 𝟙_ (Ver q 2).1) :
    (f ▷ vector q 2) ≫ (λ_ (vector q 2)).hom =
      (-((q : ℂ) + (q : ℂ)⁻¹)) •
        ((α_ (vector q 2) (vector q 2) (vector q 2)).hom ≫ (vector q 2 ◁ f) ≫
          (ρ_ (vector q 2)).hom) :=
  Ver.whiskerRight_comp_leftUnitor hq f

theorem associator_vector_of_isPrimitiveRoot_six (hq : IsPrimitiveRoot (q : ℂ) 6)
    (f : vector q 2 ⊗ vector q 2 ⟶ 𝟙_ (Ver q 2).1) :
    (f ▷ vector q 2) ≫ (λ_ (vector q 2)).hom =
      -((α_ (vector q 2) (vector q 2) (vector q 2)).hom ≫ (vector q 2 ◁ f) ≫
        (ρ_ (vector q 2)).hom) := by
  obtain ⟨h4, h1⟩ := pow_four_add_of_isPrimitiveRoot_six hq
  rw [associator_vector h4 f, h1, neg_one_smul]

theorem associator_vector_of_isPrimitiveRoot_three (hq : IsPrimitiveRoot (q : ℂ) 3)
    (f : vector q 2 ⊗ vector q 2 ⟶ 𝟙_ (Ver q 2).1) :
    (f ▷ vector q 2) ≫ (λ_ (vector q 2)).hom =
      (α_ (vector q 2) (vector q 2) (vector q 2)).hom ≫ (vector q 2 ◁ f) ≫
        (ρ_ (vector q 2)).hom := by
  obtain ⟨h4, h1⟩ := pow_four_add_of_isPrimitiveRoot_three hq
  rw [associator_vector h4 f, h1, neg_neg, one_smul]

/-- The normalized 3-cocycle of the group with two elements that is `-1` on the triple of
generators and `1` on the other triples. -/
def signCocycle (a b c : Multiplicative (ZMod 2)) : ℂˣ :=
  if a = Multiplicative.ofAdd 1 ∧ b = Multiplicative.ofAdd 1 ∧ c = Multiplicative.ofAdd 1
  then -1 else 1

theorem isNormalizedMulCocycle₃_signCocycle :
    groupCohomology.IsNormalizedMulCocycle₃ signCocycle := by
  have hc : ∀ a : Multiplicative (ZMod 2), a = 1 ∨ a = Multiplicative.ofAdd 1 := by decide
  have hne : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1 := by decide
  have hgg : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by
    decide
  refine ⟨fun g₁ g₂ g₃ g₄ => ?_, fun g h => ?_⟩
  · rcases hc g₁ with rfl | rfl <;> rcases hc g₂ with rfl | rfl <;>
      rcases hc g₃ with rfl | rfl <;> rcases hc g₄ with rfl | rfl <;>
      simp [signCocycle, hne, hgg]
  · simp [signCocycle, hne]

theorem exists_tensorEquivalent_vecG (hq : (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0) :
    ∃ ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ,
      (∀ a b c : Multiplicative (ZMod 2), ((ω.1 a b c : ℂˣ) : ℂ) =
        if a = Multiplicative.ofAdd 1 ∧ b = Multiplicative.ofAdd 1 ∧ c = Multiplicative.ofAdd 1
        then -((q : ℂ) + (q : ℂ)⁻¹) else 1) ∧
      TensorCat.IsTensorEquivalent ℂ (Ver q 2).1 (TensorCat.VecG ℂ ω) :=
  Ver.exists_isTensorEquivalent_vecG hq

theorem tensorEquivalent_vecG_signCocycle (hq : IsPrimitiveRoot (q : ℂ) 6) :
    TensorCat.IsTensorEquivalent ℂ (Ver q 2).1
      (TensorCat.VecG ℂ ⟨signCocycle, isNormalizedMulCocycle₃_signCocycle.1⟩) := by
  obtain ⟨h4, h1⟩ := pow_four_add_of_isPrimitiveRoot_six hq
  obtain ⟨ω, hω, h⟩ := exists_tensorEquivalent_vecG h4
  have e : ω = ⟨signCocycle, isNormalizedMulCocycle₃_signCocycle.1⟩ := by
    refine Subtype.ext (funext fun a => funext fun b => funext fun c => Units.ext ?_)
    rw [hω a b c, h1]
    simp only [signCocycle]
    split_ifs <;> simp
  rw [← e]
  exact h

theorem tensorEquivalent_vecG_one (hq : IsPrimitiveRoot (q : ℂ) 3) :
    TensorCat.IsTensorEquivalent ℂ (Ver q 2).1
      (TensorCat.VecG ℂ (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)) := by
  obtain ⟨h4, h1⟩ := pow_four_add_of_isPrimitiveRoot_three hq
  obtain ⟨ω, hω, h⟩ := exists_tensorEquivalent_vecG h4
  have e : ω = 1 := by
    refine Subtype.ext (funext fun a => funext fun b => funext fun c => Units.ext ?_)
    rw [hω a b c, h1]
    simp
  rw [← e]
  exact h

theorem isFusion_of_orderOf_eq_three (h : orderOf ((q : ℂ) ^ 2) = 3) :
    TensorCat.IsFusion ℂ (Ver q 2).1 :=
  Ver.isFusion_of_pow_four_add (pow_four_add_of_orderOf h)

/-! ### Semisimplicity -/

/-- A tilting comodule is indecomposable when it is not a zero object and, whenever it is a
direct sum of two tilting comodules, one of the two is a zero object. -/
def IsIndecomposable (X : (tilting q n).FullSubcategory) : Prop :=
  ¬ Limits.IsZero X ∧ ∀ (Y Z : (tilting q n).FullSubcategory) (b : Limits.BinaryBicone Y Z),
    b.IsBilimit → (b.pt ≅ X) → Limits.IsZero Y ∨ Limits.IsZero Z

theorem isIndecomposable_iff (X : (tilting q n).FullSubcategory) :
    IsIndecomposable X ↔ 𝟙 X ≠ 0 ∧ ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X := by
  rw [IsIndecomposable, Limits.IsZero.iff_id_eq_zero, forall_idempotent_iff_forall_binaryBicone]

theorem isSemisimple : TensorCat.IsSemisimple (Ver q n).1 :=
  Ver.isSemisimple

theorem isLocallyFinite : TensorCat.IsLocallyFinite ℂ (Ver q n).1 :=
  Ver.isLocallyFinite

theorem hasFiniteBiproducts : Limits.HasFiniteBiproducts (Ver q n).1 :=
  Ver.hasFiniteBiproducts

theorem exists_isBilimit_obj_prod (X Y : (tilting q n).FullSubcategory) :
    ∃ (Z : (tilting q n).FullSubcategory)
      (b : Limits.BinaryBicone ((quotientFunctor q n).obj X) ((quotientFunctor q n).obj Y)),
      Z.obj = FDComod.prod X.obj Y.obj ∧ b.pt = (quotientFunctor q n).obj Z ∧
        Nonempty b.IsBilimit :=
  Ver.exists_isBilimit_obj_prod X Y

theorem simple_of_isIndecomposable {X : (tilting q n).FullSubcategory} (hX : IsIndecomposable X)
    (hdim : quantumTraceB X.obj (𝟙 X.obj) ≠ 0) : Simple ((quotientFunctor q n).obj X) :=
  Ver.simple_obj ((isIndecomposable_iff X).1 hX).2 hdim

theorem isZero_iff_of_isIndecomposable {X : (tilting q n).FullSubcategory}
    (hX : IsIndecomposable X) :
    Limits.IsZero ((quotientFunctor q n).obj X) ↔ quantumTraceB X.obj (𝟙 X.obj) = 0 :=
  Ver.isZero_obj_iff ((isIndecomposable_iff X).1 hX).1 ((isIndecomposable_iff X).1 hX).2

theorem exists_isIndecomposable_of_simple (S : (Ver q n).1) [Simple S] :
    ∃ X : (tilting q n).FullSubcategory, IsIndecomposable X ∧
      quantumTraceB X.obj (𝟙 X.obj) ≠ 0 ∧ Nonempty ((quotientFunctor q n).obj X ≅ S) := by
  obtain ⟨X, hX, htr, hS⟩ := @Ver.exists_iso_obj_of_simple q n S ‹_›
  exact ⟨X, (isIndecomposable_iff X).2 ⟨fun h => htr (by rw [h, map_zero]), hX⟩, htr, hS⟩

theorem end_of_isIndecomposable {X : (tilting q n).FullSubcategory} (hX : IsIndecomposable X)
    (φ : (quotientFunctor q n).obj X ⟶ (quotientFunctor q n).obj X) :
    ∃ c : ℂ, φ = c • 𝟙 ((quotientFunctor q n).obj X) :=
  Ver.exists_eq_smul_id_obj ((isIndecomposable_iff X).1 hX).1 ((isIndecomposable_iff X).1 hX).2 φ

theorem hom_eq_zero_of_isEmpty_iso {X Y : (tilting q n).FullSubcategory}
    (hX : IsIndecomposable X) (hY : IsIndecomposable Y) (h : IsEmpty (X ≅ Y))
    (φ : (quotientFunctor q n).obj X ⟶ (quotientFunctor q n).obj Y) : φ = 0 := by
  obtain ⟨f, rfl⟩ := map_surjective X Y φ
  exact Ver.quotientFunctor_map_eq_zero_of_not_isIso ((isIndecomposable_iff X).1 hX).1
    ((isIndecomposable_iff X).1 hX).2 ((isIndecomposable_iff Y).1 hY).2 f
    fun hf => h.false (asIso f)

theorem simple_unit : Simple (𝟙_ (Ver q n).1) :=
  Ver.simple_unit

theorem simple_vector (hq : (q : ℂ) ^ 2 ≠ 1)
    (h : ∑ i : Fin n, (q : ℂ) ^ ((n : ℤ) - 1 - 2 * (i : ℤ)) ≠ 0) : Simple (vector q n) :=
  Ver.simple_vector hq fun h0 =>
    h ((Finset.sum_congr rfl fun i _ => (pivotWeight_eq_zpow i).symm).trans h0)

theorem simple_vector_of_lt_orderOf (hn : 0 < n) (h : n < orderOf ((q : ℂ) ^ 2)) :
    Simple (vector q n) := by
  refine simple_vector (fun h1 => ?_) fun h0 =>
    not_isZero_vector_of_lt_orderOf hn h (isZero_vector_iff.2 h0)
  rw [← orderOf_eq_one_iff] at h1
  omega

theorem simple_iso_unit_of_orderOf_eq (hn : 2 ≤ n) (h : orderOf ((q : ℂ) ^ 2) = n)
    (S : (Ver q n).1) [Simple S] : Nonempty (S ≅ 𝟙_ (Ver q n).1) := by
  obtain ⟨m, b, rfl, ⟨hb⟩⟩ := exists_biproduct_unit_of_orderOf_eq hn h S
  obtain ⟨j, ⟨e⟩⟩ := exists_iso_of_simple_of_isBilimit b hb
  exact ⟨e.symm⟩

theorem simple_iso_unit_or_vector (hq : (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0) (S : (Ver q 2).1)
    [Simple S] : Nonempty (S ≅ 𝟙_ (Ver q 2).1) ∨ Nonempty (S ≅ vector q 2) := by
  obtain ⟨m₀, m₁, b, rfl, ⟨hb⟩⟩ := exists_biproduct_unit_vector hq S
  obtain ⟨j, ⟨e⟩⟩ := exists_iso_of_simple_of_isBilimit b hb
  rcases j with i | i
  · exact Or.inl ⟨e.symm⟩
  · exact Or.inr ⟨e.symm⟩

/-! ### Higher levels -/

theorem vector_tensor_vector_eq_unit_add_simple (h : 4 ≤ orderOf ((q : ℂ) ^ 2)) :
    ∃ (S : (Ver q 2).1) (b : Limits.BinaryBicone (𝟙_ (Ver q 2).1) S),
      Simple S ∧ Nonempty b.IsBilimit ∧ b.pt = vector q 2 ⊗ vector q 2 ∧
      IsEmpty (S ≅ 𝟙_ (Ver q 2).1) ∧ IsEmpty (S ≅ vector q 2) := by
  obtain ⟨S, b, h1, h2, h3, h4, h5, -⟩ :=
    Ver.exists_simples_of_le_orderOf (q := q) rfl
      (by rwa [← orderOf_units, Units.val_pow_eq_pow_val])
  exact ⟨S, b, h1, h2, h3, h4, h5⟩

theorem three_simples_of_orderOf_eq_four (h : orderOf ((q : ℂ) ^ 2) = 4) :
    ∃ (S : (Ver q 2).1) (b : Limits.BinaryBicone (𝟙_ (Ver q 2).1) S),
      Simple S ∧ Nonempty b.IsBilimit ∧ b.pt = vector q 2 ⊗ vector q 2 ∧
      IsEmpty (S ≅ 𝟙_ (Ver q 2).1) ∧ IsEmpty (S ≅ vector q 2) ∧
      Nonempty (S ⊗ vector q 2 ≅ vector q 2) ∧
      ∀ Z : (Ver q 2).1, Simple Z → Nonempty (Z ≅ 𝟙_ (Ver q 2).1) ∨
        Nonempty (Z ≅ vector q 2) ∨ Nonempty (Z ≅ S) := by
  have h' : orderOf (q ^ 2) = 4 := by rwa [← orderOf_units, Units.val_pow_eq_pow_val]
  obtain ⟨S, b, h1, h2, h3, h4, h5, h6⟩ := Ver.exists_simples_of_le_orderOf h' le_rfl
  exact ⟨S, b, h1, h2, h3, h4, h5, h6 rfl⟩

theorem three_simples_of_isPrimitiveRoot_eight (hq : IsPrimitiveRoot (q : ℂ) 8) :
    ∃ S : (Ver q 2).1, Simple S ∧ IsEmpty (S ≅ 𝟙_ (Ver q 2).1) ∧ IsEmpty (S ≅ vector q 2) ∧
      Nonempty (S ⊗ vector q 2 ≅ vector q 2) ∧
      ∀ Z : (Ver q 2).1, Simple Z → Nonempty (Z ≅ 𝟙_ (Ver q 2).1) ∨
        Nonempty (Z ≅ vector q 2) ∨ Nonempty (Z ≅ S) := by
  have h : orderOf ((q : ℂ) ^ 2) = 4 :=
    (IsPrimitiveRoot.iff_orderOf.1 (hq.pow (by norm_num) (by norm_num : 8 = 2 * 4)))
  obtain ⟨S, -, h1, -, -, h4, h5, h6⟩ := three_simples_of_orderOf_eq_four h
  exact ⟨S, h1, h4, h5, h6⟩

/-- The simple objects at `q ^ 2` of order `l > n ≥ 2` are one for each dominant weight
`(a_1, …, a_{n-1})` with `(λ + ρ, α_max) < l`, that is `a_1 + ⋯ + a_{n-1} ≤ l - n`. -/
theorem simples_equiv_weights (hn : 2 ≤ n) {l : ℕ} (hl : orderOf ((q : ℂ) ^ 2) = l)
    (hnl : n < l) :
    ∃ S : {a : Fin (n - 1) → ℕ // ∑ i, a i ≤ l - n} → (Ver q n).1,
      (∀ a, Simple (S a)) ∧ (∀ a b, Nonempty (S a ≅ S b) → a = b) ∧
      ∀ X : (Ver q n).1, Simple X → ∃ a, Nonempty (X ≅ S a) :=
  Ver.exists_simples_weights hn (by rwa [← orderOf_units, Units.val_pow_eq_pow_val]) hnl

/-- **The fusion rules of the vector object.** At `q ^ 2` of order `l > n ≥ 2` the multiplicity of
the simple object of the weight `b` in the tensor product of that of the weight `a` with the vector
object is `1` if `b - a` is one of the `n` weights of the vector representation, and `0` if not; the
unit object has the weight `0`. -/
theorem finrank_hom_tensor_vector (hn : 2 ≤ n) {l : ℕ} (hl : orderOf ((q : ℂ) ^ 2) = l)
    (hnl : n < l) :
    ∃ S : {a : Fin (n - 1) → ℕ // ∑ i, a i ≤ l - n} → (Ver q n).1,
      (∀ a, Simple (S a)) ∧ (∀ a b, Nonempty (S a ≅ S b) → a = b) ∧
      (∀ X : (Ver q n).1, Simple X → ∃ a, Nonempty (X ≅ S a)) ∧
      (∀ a, a.1 = 0 → Nonempty (S a ≅ 𝟙_ (Ver q n).1)) ∧
      ∀ a b, Module.finrank ℂ (S b ⟶ S a ⊗ vector q n) =
        if ∃ i : Fin n, ∀ j : Fin (n - 1), (b.1 j : ℤ) =
          a.1 j + (if (j : ℕ) = i then 1 else 0) - if (j : ℕ) + 1 = i then 1 else 0
        then 1 else 0 :=
  Ver.exists_simples_finrank_tensor hn (by rwa [← orderOf_units, Units.val_pow_eq_pow_val]) hnl

/-- **The fusion rules of `SU(2)` at level `k = l - 2`.** At `q ^ 2` of order `l > 2` the simple
objects of `Ver q 2` are `V_0, …, V_k`, where `V_0` is the unit object, and the tensor product of
`V_i` with the vector object is the direct sum of `V_(i-1)` and `V_(i+1)`, without the first for
`i = 0` and without the second for `i = k`. -/
theorem finrank_hom_tensor_vector_two {l : ℕ} (hl : orderOf ((q : ℂ) ^ 2) = l) (h2 : 2 < l) :
    ∃ S : Fin (l - 1) → (Ver q 2).1,
      (∀ i, Simple (S i)) ∧ (∀ i j, Nonempty (S i ≅ S j) → i = j) ∧
      (∀ X : (Ver q 2).1, Simple X → ∃ i, Nonempty (X ≅ S i)) ∧
      (∀ i : Fin (l - 1), (i : ℕ) = 0 → Nonempty (S i ≅ 𝟙_ (Ver q 2).1)) ∧
      ∀ i j, Module.finrank ℂ (S j ⟶ S i ⊗ vector q 2) =
        if (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 then 1 else 0 := by
  obtain ⟨S, h1, h3, h4, h5, h6⟩ := finrank_hom_tensor_vector (n := 2) le_rfl hl h2
  refine ⟨fun i => S ⟨fun _ => i, by simp; omega⟩, fun i => h1 _, fun i j h => ?_, fun X hX => ?_,
    fun i hi => h5 _ (funext fun _ => hi), fun i j => ?_⟩
  · exact Fin.ext (congrFun (congrArg Subtype.val (h3 _ _ h)) 0)
  · obtain ⟨⟨a, ha⟩, h⟩ := h4 X hX
    have ha' : a 0 ≤ l - 2 := by simpa using ha
    obtain ⟨e⟩ := h
    exact ⟨⟨a 0, by omega⟩, ⟨e ≪≫ eqToIso (congrArg S
      (Subtype.ext (funext fun i => congrArg a (Fin.ext (by have := i.isLt; omega)))))⟩⟩
  · have h : ((j : ℕ) : ℤ) = (i : ℕ) + 1 ∨ ((j : ℕ) : ℤ) = (i : ℕ) - 1 ↔
        (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 := by omega
    exact (h6 _ _).trans (if_congr (by simpa [Fin.exists_fin_two] using h) rfl rfl)

/-- `Ver q 2` has exactly `l - 1` simple objects, `V_0, …, V_k` for `k = l - 2`. -/
theorem simples_two_equiv_fin {l : ℕ} (hl : orderOf ((q : ℂ) ^ 2) = l) (h2 : 2 < l) :
    ∃ S : Fin (l - 1) → (Ver q 2).1,
      (∀ i, Simple (S i)) ∧ (∀ i j, Nonempty (S i ≅ S j) → i = j) ∧
      ∀ X : (Ver q 2).1, Simple X → ∃ i, Nonempty (X ≅ S i) := by
  obtain ⟨S, h1, h3, h4, -⟩ := finrank_hom_tensor_vector_two hl h2
  exact ⟨S, h1, h3, h4⟩

/-- At `q = exp (π i / 8)` the category `Ver q 2` has seven simple objects. -/
theorem seven_simples_of_isPrimitiveRoot_sixteen (hq : IsPrimitiveRoot (q : ℂ) 16) :
    ∃ S : Fin 7 → (Ver q 2).1,
      (∀ i, Simple (S i)) ∧ (∀ i j, Nonempty (S i ≅ S j) → i = j) ∧
      ∀ X : (Ver q 2).1, Simple X → ∃ i, Nonempty (X ≅ S i) :=
  simples_two_equiv_fin (l := 8) (hq.pow (by norm_num) (by norm_num : 16 = 2 * 8)).eq_orderOf.symm
    (by norm_num)

/-- At `q ^ 2` of order `5` the category `Ver q 3` has six simple objects, one for each of the
weights `(0, 0)`, `(1, 0)`, `(0, 1)`, `(2, 0)`, `(1, 1)`, `(0, 2)`. -/
theorem six_simples_three (h : orderOf ((q : ℂ) ^ 2) = 5) :
    ∃ S : Fin 6 → (Ver q 3).1,
      (∀ i, Simple (S i)) ∧ (∀ i j, Nonempty (S i ≅ S j) → i = j) ∧
      ∀ X : (Ver q 3).1, Simple X → ∃ i, Nonempty (X ≅ S i) := by
  obtain ⟨S, h1, h2, h3⟩ := simples_equiv_weights (n := 3) (by norm_num) h (by norm_num)
  let w : Fin 6 → Fin 2 → ℕ := ![![0, 0], ![1, 0], ![0, 1], ![2, 0], ![1, 1], ![0, 2]]
  have hw : ∀ i, ∑ j, w i j ≤ 5 - 3 := by decide
  have hinj : ∀ i j, w i = w j → i = j := by decide
  refine ⟨fun i => S ⟨w i, hw i⟩, fun i => h1 _,
    fun i j e => hinj i j (congrArg Subtype.val (h2 _ _ e)), fun X hX => ?_⟩
  obtain ⟨⟨a, ha⟩, e⟩ := h3 X hX
  have hs : a 0 + a 1 ≤ 2 := by simpa [Fin.sum_univ_two] using ha
  have key : ∀ x y : Fin 3, (x : ℕ) + y ≤ 2 → ∃ i, w i = ![(x : ℕ), y] := by decide
  obtain ⟨i, hi⟩ := key ⟨a 0, by omega⟩ ⟨a 1, by omega⟩ hs
  have hai : a = w i := by
    rw [hi]
    funext j
    fin_cases j <;> rfl
  subst hai
  exact ⟨i, e⟩

/-! ### The pivotal structure -/

theorem antipode_sq_x (i j : Fin n) :
    HopfAlgebra.antipode ℂ (HopfAlgebra.antipode ℂ (OqSL.x i j : (OqSL ℂ q n).1)) =
      ((q : ℂ) ^ ((n : ℤ) - 1 - 2 * (i : ℤ)) / (q : ℂ) ^ ((n : ℤ) - 1 - 2 * (j : ℤ))) •
        (OqSL.x i j : (OqSL ℂ q n).1) := by
  rw [← pivotWeight_eq_zpow, ← pivotWeight_eq_zpow]
  exact OqSL.antipode_antipode_x i j

theorem pivot_intertwines_doubleDual (X : FDComod ℂ (OqSL ℂ q n).1) :
    (HopfAlgebra.antipode ℂ ∘ₗ HopfAlgebra.antipode ℂ).lTensor X ∘ₗ X.coact ∘ₗ pivotMap X =
      (pivotMap X).rTensor (OqSL ℂ q n).1 ∘ₗ X.coact :=
  lTensor_antipodeSq_coact_pivotMap X

theorem pivot_bijective (X : FDComod ℂ (OqSL ℂ q n).1) : Function.Bijective (pivotMap X) :=
  pivotMap_bijective X

theorem pivot_natural {X Y : FDComod ℂ (OqSL ℂ q n).1} (f : X ⟶ Y) :
    pivotMap Y ∘ₗ FDComod.Hom.toLinearMap f = FDComod.Hom.toLinearMap f ∘ₗ pivotMap X :=
  pivotMap_comp f

theorem pivot_monoidal (X Y : FDComod ℂ (OqSL ℂ q n).1) :
    pivotMap (X ⊗ Y) = TensorProduct.map (pivotMap X) (pivotMap Y) :=
  pivotMap_tensor X Y

theorem spherical {X : FDComod ℂ (OqSL ℂ q n).1} (e : X →ₗ[ℂ] X)
    (he : ∀ x, pivotMap X (e x) = x) (f : X ⟶ X) :
    LinearMap.trace ℂ X (e ∘ₗ FDComod.Hom.toLinearMap f) = quantumTraceB X f :=
  trace_comp_eq_quantumTrace he f

theorem map_eq_zero_iff_inverse_trace {X Y : (tilting q n).FullSubcategory} (f : X ⟶ Y)
    (e : X.obj →ₗ[ℂ] X.obj) (he : ∀ x, pivotMap X.obj (e x) = x) :
    (quotientFunctor q n).map f = 0 ↔ ∀ g : Y ⟶ X,
      LinearMap.trace ℂ X.obj
        (e ∘ₗ FDComod.Hom.toLinearMap g.hom ∘ₗ FDComod.Hom.toLinearMap f.hom) = 0 := by
  rw [map_eq_zero_iff_trace]
  exact forall_congr' fun g => Eq.congr_left (spherical e he (f ≫ g).hom).symm

theorem tensor_bilinear {X Y Z : (Ver q n).1} (f g : X ⟶ Y) (c : ℂ) :
    (f + c • g) ▷ Z = f ▷ Z + c • g ▷ Z ∧ Z ◁ (f + c • g) = Z ◁ f + c • Z ◁ g := by
  constructor
  · rw [MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight]
  · rw [MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul]

theorem isZero_mk_vector_two_iff (q : ℂˣ) :
    Limits.IsZero
        (⟨⟨OqSL.vectorComodule q 2, fun _ _ _ _ hV => hV⟩⟩ : (Ver q 2).1) ↔
      (q : ℂ) ^ 2 = -1 :=
  isZero_vector_two_iff q

/-! ### Duals -/

theorem exactPairing_vector_two (q : ℂˣ) : Nonempty (ExactPairing (vector q 2) (vector q 2)) :=
  Ver.nonempty_exactPairing_vector_two q

/-- A comodule with a right dual is tilting exactly when the dual is. -/
theorem tilting_iff_dual (X Y : FDComod ℂ (OqSL ℂ q n).1) [ExactPairing X Y] :
    tilting q n X ↔ tilting q n Y :=
  tilting_iff_of_exactPairing X Y

/-- The vector comodule has a tilting dual, for every `q` and `n`. -/
theorem tilting_dual_vector (q : ℂˣ) (n : ℕ) : ∃ D : FDComod ℂ (OqSL ℂ q n).1, tilting q n D ∧
    Nonempty (ExactPairing (OqSL.vectorComodule q n) D) := by
  obtain ⟨_⟩ := FDComod.nonempty_rigidCategory
    (OqSL.isCoopAntipode_skewAntipode (q := q) (n := n))
  exact ⟨(OqSL.vectorComodule q n)ᘁ, (tilting_iff_dual _ _).1 tilting_vector, ⟨inferInstance⟩⟩

theorem tilting_closed_under_duals (X : (tilting q n).FullSubcategory) :
    Nonempty (HasRightDual X) ∧ Nonempty (HasLeftDual X) := by
  obtain ⟨_⟩ := nonempty_rigidCategory q n
  exact ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩

theorem isTensor (q : ℂˣ) (n : ℕ) : TensorCat.IsTensor ℂ (Ver q n).1 :=
  isTensor_ver q n

theorem rigid (q : ℂˣ) (n : ℕ) : Nonempty (RigidCategory (Ver q n).1) :=
  (isTensor q n).rigid

/-- For `n ≥ 2` and `q ^ 2` of order at least `n` the category is a fusion category. -/
theorem isFusion_of_le_orderOf (hn : 2 ≤ n) (hl : n ≤ orderOf (q ^ 2)) :
    TensorCat.IsFusion ℂ (Ver q n).1 :=
  Ver.isFusion q n hn hl

/-! ### The modular structures on the fusion category -/

/-- The braiding and the twist: for `n ≥ 2` and every `q` with `q ^ 2` of order at least `n` the
Verlinde fusion category has duals, a braiding and a twist that make it a ribbon category. The
braiding and the twist depend on the choice of an `n`-th root of `q`. -/
theorem exists_isPremodular (hn : 2 ≤ n) (hl : n ≤ orderOf (q ^ 2)) :
    ∃ (_ : BraidedCategory (Ver q n).1) (_ : RightRigidCategory (Ver q n).1)
      (θ : 𝟭 (Ver q n).1 ≅ 𝟭 (Ver q n).1), TensorCat.IsPremodular ℂ θ := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((q : ℂ)⁻¹) (by omega : 0 < n)
  have hc : c ^ n * (q : ℂ) = 1 := by rw [hc, inv_mul_cancel₀ q.ne_zero]
  obtain ⟨R⟩ := rigid q n
  exact ⟨Ver.braided hc, R.toRightRigidCategory, Ver.twist hc, isFusion_of_le_orderOf hn hl,
    Ver.isRibbon_twist hc hn (fun j hj hjn => pow_ne_one_of_lt_orderOf hj.ne' (hjn.trans_le hl))
      R.toRightRigidCategory⟩

/-- The Verlinde modular category: for `l > n ≥ 2`, a primitive `2 n l`-th root of unity `x` and
`q = x ^ (-n)`, so that `q ^ 2` has order `l`, the Verlinde fusion category has duals, a braiding
and a twist that make it modular. -/
theorem exists_isModular {l : ℕ} (hn : 2 ≤ n) (hnl : n < l) {x : ℂ}
    (hx : IsPrimitiveRoot x (2 * n * l)) (hq : (q : ℂ) = (x ^ n)⁻¹) :
    ∃ (_ : BraidedCategory (Ver q n).1) (_ : RightRigidCategory (Ver q n).1)
      (θ : 𝟭 (Ver q n).1 ≅ 𝟭 (Ver q n).1), TensorCat.IsModular ℂ θ := by
  have hc : x ^ n * (q : ℂ) = 1 := by
    rw [hq, mul_inv_cancel₀ (pow_ne_zero _ (hx.ne_zero
      (Nat.mul_ne_zero (Nat.mul_ne_zero two_ne_zero (by omega)) (by omega))))]
  have hl : orderOf (q ^ 2) = l := orderOf_sq_of_isPrimitiveRoot (by omega) (by omega) hx hq
  obtain ⟨R⟩ := rigid q n
  exact ⟨Ver.braided hc, R.toRightRigidCategory, Ver.twist hc,
    Ver.isModular_twist hn hnl hx hq hc R.toRightRigidCategory⟩

/-- For all `l > n ≥ 2` the Verlinde modular category exists: at some `q` with `q ^ 2` of order
`l` the category `Ver q n` is modular for some braiding and twist. -/
theorem exists_isModular_of_lt {l : ℕ} (hn : 2 ≤ n) (hnl : n < l) :
    ∃ q : ℂˣ, orderOf (q ^ 2) = l ∧
      ∃ (_ : BraidedCategory (Ver q n).1) (_ : RightRigidCategory (Ver q n).1)
        (θ : 𝟭 (Ver q n).1 ≅ 𝟭 (Ver q n).1), TensorCat.IsModular ℂ θ := by
  have hne : 2 * n * l ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero two_ne_zero (by omega)) (by omega)
  have hx : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / ((2 * n * l : ℕ) : ℂ)))
      (2 * n * l) := Complex.isPrimitiveRoot_exp _ hne
  refine ⟨(Units.mk0 _ (inv_ne_zero (pow_ne_zero n (hx.ne_zero hne)))), ?_, ?_⟩
  · exact orderOf_sq_of_isPrimitiveRoot (by omega) (by omega) hx rfl
  · exact exists_isModular hn hnl hx rfl

/-- For `SL_3` at `q ^ 2` of order `4` there are exactly three simple objects, one for each of the
weights `(0, 0)`, `(1, 0)` and `(0, 1)` of the alcove, and the category is a fusion category. -/
theorem three_simples_sl_three {q : ℂˣ} (h : orderOf ((q : ℂ) ^ 2) = 4) :
    TensorCat.IsFusion ℂ (Ver q 3).1 ∧
    ∃ S : {a : Fin 2 → ℕ // a = ![0, 0] ∨ a = ![1, 0] ∨ a = ![0, 1]} → (Ver q 3).1,
      (∀ a, Simple (S a)) ∧ (∀ a b, Nonempty (S a ≅ S b) → a = b) ∧
      ∀ X : (Ver q 3).1, Simple X → ∃ a, Nonempty (X ≅ S a) := by
  refine ⟨isFusion_of_le_orderOf (by norm_num)
    (by rw [← orderOf_units, Units.val_pow_eq_pow_val, h]; norm_num), ?_⟩
  obtain ⟨S, h1, h2, h3⟩ := simples_equiv_weights (n := 3) (by norm_num) h (by norm_num)
  have key : ∀ a : Fin 2 → ℕ, (∑ i, a i ≤ 4 - 3) ↔
      (a = ![0, 0] ∨ a = ![1, 0] ∨ a = ![0, 1]) := fun a => by
    simp only [Fin.sum_univ_two, funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    omega
  refine ⟨fun a => S ⟨a.1, (key a.1).2 a.2⟩, fun a => h1 _, fun a b hab => ?_, fun X hX => ?_⟩
  · exact Subtype.ext (congrArg Subtype.val (h2 _ _ hab) : _)
  · obtain ⟨a, ha⟩ := h3 X hX
    exact ⟨⟨a.1, (key a.1).1 a.2⟩, ha⟩

/-! ### The tilting modules of the quantum group -/

/-- The functor from the comodules of `O_q(SL_(n+1))` to the representations of the quantum group
keeps the space and the maps. If the coaction takes `x` to `∑ xᵢ ⊗ aᵢ`, an element `u` takes `x` to
`∑ ⟨u, aᵢ⟩ xᵢ`, where `⟨u, -⟩` has on the generator `x i j` the matrix coefficient of `u` in the
vector representation. -/
theorem toRep_apply (X : FDComod ℂ (OqSL ℂ q (n + 1)).1)
    (u : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA n)) ℂ q) (x : X) :
    ((toRep q n).obj X).ρ u x =
        TensorProduct.rid ℂ X ((TypeAVector.pairing q u).lTensor X (X.coact x)) ∧
      ∀ i j, TypeAVector.pairing q u (OqSL.x i j) =
        TypeAVector.restrictedAction n ℂ q u (Pi.single j 1) i :=
  ⟨rfl, fun i j => by simp [TypeAVector.pairing_apply, TypeAVector.coord_apply]⟩

/-- Through this functor the comodules are a full monoidal subcategory of the representations. -/
theorem full_faithful_monoidal_toRep :
    (toRep q n).Full ∧ (toRep q n).Faithful ∧ Nonempty (toRep q n).Monoidal :=
  ⟨inferInstance, inferInstance, ⟨inferInstance⟩⟩

/-- For every `q`, a comodule of `O_q(SL_(n+1))` is tilting exactly when its representation of the
quantum group of type `A_n` is a tilting module: it has a Weyl filtration and a dual Weyl
filtration. -/
theorem tilting_iff_tiltingModule (X : FDComod ℂ (OqSL ℂ q (n + 1)).1) :
    tilting q (n + 1) X ↔ Tilting.isTilting (CartanDatum.typeA n) q ((toRep q n).obj X) :=
  tilting_iff_isTilting X

/-- Every tilting module of the quantum group is the representation of a tilting comodule. -/
theorem exists_tilting_of_tiltingModule (hq : orderOf (q ^ 2) = 0 ∨ n < orderOf (q ^ 2))
    {M : Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA n)) ℂ q)}
    (hM : Tilting.isTilting (CartanDatum.typeA n) q M) :
    ∃ X, tilting q (n + 1) X ∧ Nonempty ((toRep q n).obj X ≅ M) :=
  exists_tilting_iso hq hM

/-- For every dominant weight `x` the indecomposable tilting module of highest weight `x` is the
representation of a tilting comodule. -/
theorem exists_tilting_of_isDominant (hq : orderOf (q ^ 2) = 0 ∨ n < orderOf (q ^ 2))
    {x : Fin n → ℤ} (hx : (CartanDatum.typeA n).IsDominant x) :
    ∃ X M, tilting q (n + 1) X ∧ Nonempty ((toRep q n).obj X ≅ M) ∧
      Tilting.IsIndecomposableTilting (CartanDatum.typeA n) q x M := by
  obtain ⟨M, hM⟩ := Tilting.exists_isIndecomposableTilting_of_isDominant_of_isFiniteType
    (CartanDatum.typeA n) q (CartanDatum.isFiniteType_typeA n) hx
  obtain ⟨X, hX, e⟩ := exists_tilting_iso hq hM.1
  exact ⟨X, M, hX, e, hM⟩

/-- The representation of the vector comodule is the indecomposable tilting module whose highest
weight is the first fundamental weight. -/
theorem exists_iso_toRep_vectorComodule (hn : 1 ≤ n) :
    ∃ M, Nonempty ((toRep q n).obj (OqSL.vectorComodule q (n + 1)) ≅ M) ∧
      Tilting.IsIndecomposableTilting (CartanDatum.typeA n) q
        (fun i => if (i : ℕ) = 0 then 1 else 0) M := by
  refine ⟨vectorModule n q, ⟨toRepVector q n⟩, ?_⟩
  convert isIndecomposableTilting_vectorModule hn q using 1
  ext i
  simp [CartanDatum.typeAWeight_apply, Pi.single_apply, Fin.ext_iff]

/-- When `q ^ 2` is not a root of unity or has order at least `n + 1`, the Verlinde category of
`SL_(n+1)` is equivalent, as a linear monoidal category, to the category of the quantum group of
type `A_n`: the quotient of the category of its tilting modules by the negligible homomorphisms. -/
theorem tensorEquivalent_quantumGroupCategory (hq : orderOf (q ^ 2) = 0 ∨ n < orderOf (q ^ 2)) :
    TensorCat.IsTensorEquivalent ℂ (Ver q (n + 1)).1
      (Tilting.quantumGroupCategory (CartanDatum.typeA n) q).1 :=
  isTensorEquivalent_quantumGroupCategory hq

/-- For `q = s ^ 2` with `q ^ 2 ≠ 1` the Verlinde category of `SL_2` is equivalent, as a linear
monoidal category, to the Verlinde category of quantum `sl₂`, in which the tilting modules are given
by matrices. -/
theorem tensorEquivalent_verlindeCat {s : ℂˣ} (hs : s ^ 4 ≠ 1) :
    TensorCat.IsTensorEquivalent ℂ (Ver (s ^ 2) 2).1 (QuantumSl2.VerlindeCat s) := by
  have h : orderOf ((s ^ 2) ^ 2) ≠ 1 := by rwa [Ne, orderOf_eq_one_iff, ← pow_mul]
  exact (tensorEquivalent_quantumGroupCategory (n := 1) (by omega)).trans
    (FurtherTheorems.VerlindeTilting.isTensorEquivalent_quantumGroupCategory s).symm

/-- When `q ^ 2 = -1` the comodule of `O_q(SL_2)` whose coefficients are the squares of the
generators has quantum dimension `-2`. -/
theorem quantumTrace_squareComodule (hq : (q : ℂ) ^ 2 = -1) :
    quantumTraceB (OqSL.squareComodule hq) (𝟙 _) = -2 := by
  rw [quantumTrace_apply, FDComod.toLinearMap_id, LinearMap.comp_id]
  refine (trace_of_forall_single (pivotMap (OqSL.squareComodule hq))
    (fun j => pivotWeight q 2 j ^ 2) fun j => ?_).trans ?_
  · change TensorProduct.rid ℂ (Fin 2 → ℂ) ((pivot q 2).toLinearMap.lTensor (Fin 2 → ℂ)
      (FDComod.matrixCoact _ (Pi.single j 1))) = _
    rw [FDComod.matrixCoact_single]
    fin_cases j <;> simp
  · rw [Fin.sum_univ_two]
    simp [pivotWeight, hq]
    norm_num

/-- At level `0` the quantum dimension of a tilting comodule is a natural number. -/
theorem exists_quantumTrace_eq_natCast (hn : 2 ≤ n) (h : orderOf ((q : ℂ) ^ 2) = n)
    {X : FDComod ℂ (OqSL ℂ q n).1} (hX : tilting q n X) : ∃ m : ℕ, quantumTraceB X (𝟙 X) = m := by
  have key (Y : (Ver q n).1) : ∃ m : ℕ, tiltingTrace Y.as (𝟙 Y.as) = m := by
    obtain ⟨m, b, rfl, ⟨hb⟩⟩ := exists_biproduct_unit_of_orderOf_eq hn h Y
    refine ⟨m, ?_⟩
    choose p hp using fun i => Ver.quotientFunctor_map_surjective b.pt.as (𝟙_ _) (b.π i)
    choose j hj using fun i => Ver.quotientFunctor_map_surjective (𝟙_ _) b.pt.as (b.ι i)
    have h1 : (negligibleIdeal q n).quotientFunctor.map (∑ i, p i ≫ j i) =
        (negligibleIdeal q n).quotientFunctor.map (𝟙 b.pt.as) := by
      rw [Functor.map_sum]
      simp only [Functor.map_comp, hp, hj]
      exact (Limits.IsBilimit.total hb : ∑ i, b.π i ≫ b.ι i = 𝟙 b.pt)
    have h2 (i) : tiltingTrace _ (j i ≫ p i) = 1 := by
      refine (Ver.tiltingTrace_eq_of_map_eq (g := 𝟙 _) ?_).trans quantumTrace_id_unit
      rw [Functor.map_comp, hp, hj]
      exact Limits.bicone_ι_π_self b i
    rw [← Ver.tiltingTrace_eq_of_map_eq h1, map_sum]
    simp only [tiltingTrace_comp_comm (p _), h2]
    simp
  exact key ⟨⟨X, hX⟩⟩

/-- A comodule that is not tilting: for `O_q(SL_2)` at `q ^ 2 = -1`, the comodule whose coefficients
are the squares of the generators. -/
theorem not_tilting_squareComodule (hq : (q : ℂ) ^ 2 = -1) :
    ¬ tilting q 2 (OqSL.squareComodule hq) := by
  intro h
  have h2 : orderOf ((q : ℂ) ^ 2) = 2 := by
    rw [hq, orderOf_neg_one, ringChar.eq_zero, if_neg two_ne_zero.symm]
  obtain ⟨m, hm⟩ := exists_quantumTrace_eq_natCast le_rfl h2 h
  rw [quantumTrace_squareComodule] at hm
  have h0 : ((m + 2 : ℕ) : ℂ) = 0 := by
    push_cast
    rw [← hm]
    norm_num
  exact absurd h0 (Nat.cast_ne_zero.2 (by omega))

/-! ### The grading -/

section Grading

variable [NeZero n]

theorem grading_unit (a : Multiplicative (ZMod n)) :
    (grading q n).component a (𝟙_ (Ver q n).1) ↔ a = 1 :=
  grading_component_unit_iff a

theorem grading_vector : (grading q n).component (Multiplicative.ofAdd 1) (vector q n) :=
  grading_component_vector

theorem grading_vector_tensor_vector :
    (grading q n).component (Multiplicative.ofAdd 2) (vector q n ⊗ vector q n) := by
  have h := (grading q n).tensor_mem (grading_component_vector (q := q) (n := n))
    (grading_component_vector (q := q) (n := n))
  rw [← ofAdd_add, one_add_one_eq_two] at h
  exact h

theorem grading_obj {a : Multiplicative (ZMod n)} {X : (tilting q n).FullSubcategory}
    (hX : (OqSL.centerGrading q n).component a X.obj) :
    (grading q n).component a ((quotientFunctor q n).obj X) :=
  grading_component_obj hX

theorem grading_obj_iff_of_decomposition {X : (tilting q n).FullSubcategory} {m : ℕ}
    (g : Fin m → Multiplicative (ZMod n)) {Y : Fin m → (tilting q n).FullSubcategory}
    (b : Limits.Bicone Y) (hb : b.IsBilimit)
    (hY : ∀ i, (OqSL.centerGrading q n).component (g i) (Y i).obj) (e : X ≅ b.pt)
    (a : Multiplicative (ZMod n)) :
    (grading q n).component a ((quotientFunctor q n).obj X) ↔
      (quotientFunctor q n).map (∑ i with g i = a, e.hom ≫ b.π i ≫ b.ι i ≫ e.inv) =
        𝟙 ((quotientFunctor q n).obj X) := by
  have h := (tiltingGrading q n).proj_eq_decompositionProj hY hb e a
  change (negligibleIdeal q n).quotientFunctor.map ((tiltingGrading q n).proj a X) = 𝟙 _ ↔ _
  rw [h]
  rfl

theorem grading_obj_iff_centerGrading {X : (tilting q n).FullSubcategory}
    (hX : ∀ f : X ⟶ X, f ∈ (negligibleIdeal q n).hom X X → f = 0)
    (a : Multiplicative (ZMod n)) :
    (grading q n).component a ((quotientFunctor q n).obj X) ↔
      (OqSL.centerGrading q n).component a X.obj := by
  refine ⟨fun h => ?_, grading_obj⟩
  classical
  have h1 : (tiltingGrading q n).proj a X = 𝟙 X := by
    have h2 : (negligibleIdeal q n).quotientFunctor.map ((tiltingGrading q n).proj a X) =
        (negligibleIdeal q n).quotientFunctor.map (𝟙 X) := by
      rw [CategoryTheory.Functor.map_id]
      exact h
    exact sub_eq_zero.1 (hX _ ((TensorIdeal.quotientFunctor_map_eq_iff _ _ _).1 h2))
  refine (tiltingGrading q n).of_proj_eq_zero fun c hc => ?_
  have h3 := TensorCat.Grading.proj_comp_proj (tiltingGrading q n) c a X
  rw [h1, Category.comp_id, if_neg hc] at h3
  exact h3

omit [NeZero n] in
/-- For `q` not a root of unity every finite-dimensional comodule is tilting. -/
theorem tilting_of_generic (hq : ¬ IsOfFinOrder q) (X : FDComod ℂ (OqSL ℂ q n).1) :
    tilting q n X :=
  tilting_of_not_isOfFinOrder hq X

omit [NeZero n] in
/-- For `q` not a root of unity the quotient functor identifies nothing. -/
theorem quotientFunctor_map_injective_of_generic (hq : ¬ IsOfFinOrder q)
    {X Y : (tilting q n).FullSubcategory} {f g : X ⟶ Y}
    (h : (quotientFunctor q n).map f = (quotientFunctor q n).map g) : f = g :=
  sub_eq_zero.1 ((mem_negligibleIdeal_iff_eq_zero_of_not_isOfFinOrder hq).1
    ((TensorIdeal.quotientFunctor_map_eq_iff _ _ _).1 h))

/-- For `q` not a root of unity the grading is the grading of the category of all
finite-dimensional comodules by the characters of the centre. -/
theorem grading_iff_centerGrading_of_generic (hq : ¬ IsOfFinOrder q)
    (X : FDComod ℂ (OqSL ℂ q n).1) (a : Multiplicative (ZMod n)) :
    (grading q n).component a ((quotientFunctor q n).obj ⟨X, tilting_of_generic hq X⟩) ↔
      (OqSL.centerGrading q n).component a X :=
  grading_obj_iff_centerGrading
    (fun _ hf => (mem_negligibleIdeal_iff_eq_zero_of_not_isOfFinOrder hq).1 hf) a

/-- For the parameter `2`, which is not a root of unity, the grading is that of the comodules by
the characters of the centre. -/
theorem grading_iff_centerGrading_two_unit
    (X : FDComod ℂ (OqSL ℂ (Units.mk0 (2 : ℂ) two_ne_zero) n).1) (a : Multiplicative (ZMod n))
    (hX : tilting (Units.mk0 (2 : ℂ) two_ne_zero) n X) :
    (grading _ n).component a ((quotientFunctor _ n).obj ⟨X, hX⟩) ↔
      (OqSL.centerGrading (Units.mk0 (2 : ℂ) two_ne_zero) n).component a X := by
  refine grading_iff_centerGrading_of_generic (fun h => ?_) X a
  obtain ⟨m, hm, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have h2 : ‖(2 : ℂ)‖ ^ m = 1 := by
    rw [← norm_pow, show (2 : ℂ) ^ m = 1 by simpa using congrArg Units.val h1, norm_one]
  rw [Complex.norm_ofNat] at h2
  have h3 : (1 : ℝ) < 2 ^ m := one_lt_pow₀ one_lt_two hm.ne'
  exact h3.ne' (by simpa using h2)

theorem grading_vector_iff (h : ∑ i : Fin n, (q : ℂ) ^ ((n : ℤ) - 1 - 2 * (i : ℤ)) ≠ 0)
    (a : Multiplicative (ZMod n)) :
    (grading q n).component a (vector q n) ↔ a = Multiplicative.ofAdd 1 := by
  refine ⟨fun ha => ?_, fun ha => ha ▸ grading_component_vector⟩
  by_contra hne
  have h0 : 𝟙 (vector q n) = 0 :=
    (grading q n).eq_zero_of_ne hne ha grading_component_vector _
  exact h (isZero_vector_iff.1 ((Limits.IsZero.iff_id_eq_zero _).2 h0))

theorem vector_not_iso_unit_of_not_isZero (hn : 2 ≤ n) (h : ¬ Limits.IsZero (vector q n)) :
    IsEmpty (vector q n ≅ 𝟙_ (Ver q n).1) := by
  refine ⟨fun e => h ?_⟩
  have hne : Multiplicative.ofAdd (1 : ZMod n) ≠ 1 := fun h1 => by
    have h2 : (1 : ZMod n) = 0 := h1
    have h3 : ((1 : ℕ) : ZMod n) = 0 := by rw [Nat.cast_one, h2]
    have h4 := (ZMod.natCast_eq_zero_iff 1 n).1 h3
    have h5 := Nat.le_of_dvd one_pos h4
    omega
  have h0 : e.hom = 0 :=
    (grading q n).eq_zero_of_ne hne grading_component_vector (grading q n).unit_mem e.hom
  rw [Limits.IsZero.iff_id_eq_zero, ← e.hom_inv_id, h0, Limits.zero_comp]

theorem grading_faithful (h : ∑ i : Fin n, (q : ℂ) ^ ((n : ℤ) - 1 - 2 * (i : ℤ)) ≠ 0) :
    (grading q n).IsFaithful :=
  grading_isFaithful fun h0 =>
    h ((Finset.sum_congr rfl fun i _ => (pivotWeight_eq_zpow i).symm).trans h0)

theorem grading_faithful_iff (hn : 2 ≤ n) (hq : orderOf (q ^ 2) = 0 ∨ n ≤ orderOf (q ^ 2)) :
    (grading q n).IsFaithful ↔ ¬ Limits.IsZero (vector q n) :=
  (grading_isFaithful_iff hn hq).trans (not_congr Ver.isZero_vector_iff.symm)

theorem not_grading_faithful_of_orderOf_eq (hn : 2 ≤ n) (h : orderOf ((q : ℂ) ^ 2) = n) :
    ¬ (grading q n).IsFaithful := fun hf =>
  (grading_faithful_iff hn (Or.inr (by rw [← orderOf_units, Units.val_pow_eq_pow_val, h]))).1 hf
    (isZero_vector_of_orderOf_eq hn h)

theorem grading_faithful_of_lt_orderOf (h : n < orderOf ((q : ℂ) ^ 2)) :
    (grading q n).IsFaithful :=
  grading_faithful fun h0 =>
    not_isZero_vector_of_lt_orderOf (Nat.pos_of_ne_zero (NeZero.ne n)) h (isZero_vector_iff.2 h0)

/-! ### The twist by a 3-cocycle -/

/-- The vector object, as an object of the twist of the Verlinde category by a 3-cocycle: the
twist has the objects of the Verlinde category. -/
noncomputable def twistVector
    (ω : Multiplicative (ZMod n) → Multiplicative (ZMod n) → Multiplicative (ZMod n) → ℂˣ)
    (hω : groupCohomology.IsMulCocycle₃B ω) : ((grading q n).Twist ω hω).1 :=
  vector q n

theorem twist_associator_vector
    (ω : Multiplicative (ZMod n) → Multiplicative (ZMod n) → Multiplicative (ZMod n) → ℂˣ)
    (hω : groupCohomology.IsMulCocycle₃B ω) :
    (α_ (twistVector (q := q) ω hω) (twistVector ω hω) (twistVector ω hω)).hom =
      ((ω (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) : ℂˣ) : ℂ) •
        (α_ (vector q n) (vector q n) (vector q n)).hom := by
  have hV : (grading q n).proj (Multiplicative.ofAdd 1) (vector q n) = 𝟙 (vector q n) := by
    rw [(grading q n).proj_of_mem grading_vector, if_pos rfl]
  exact TensorCat.Twist.associator_hom_of_proj_eq_id (grading q n).proj (grading q n).degrees
    (grading q n).proj_comp_proj (grading q n).sum_degrees_proj ω hV hV hV

/-- The unit isomorphisms of the vector object in the twist by a 3-cocycle `ω` are those of
the Verlinde category multiplied by `(ω 1 1 g)⁻¹` on the left and by `ω g 1 1` on the right,
for the generator `g` of `ℤ/n`; for a normalized cocycle they are not changed. -/
theorem twist_unitors_vector
    (ω : Multiplicative (ZMod n) → Multiplicative (ZMod n) → Multiplicative (ZMod n) → ℂˣ)
    (hω : groupCohomology.IsMulCocycle₃B ω) :
    (λ_ (twistVector (q := q) ω hω)).hom =
        (((ω 1 1 (Multiplicative.ofAdd 1))⁻¹ : ℂˣ) : ℂ) • (λ_ (vector q n)).hom ∧
      (ρ_ (twistVector (q := q) ω hω)).hom =
        ((ω (Multiplicative.ofAdd 1) 1 1 : ℂˣ) : ℂ) • (ρ_ (vector q n)).hom := by
  have hV : (grading q n).proj (Multiplicative.ofAdd 1) (vector q n) = 𝟙 (vector q n) := by
    rw [(grading q n).proj_of_mem grading_vector, if_pos rfl]
  constructor
  · change (λ_ (vector q n)).hom ≫ TensorCat.Twist.scale (grading q n).proj (grading q n).degrees
      (fun a => (((ω 1 1 a)⁻¹ : ℂˣ) : ℂ)) (vector q n) = _
    rw [TensorCat.Twist.scale_of_proj_eq_id _ _ (grading q n).proj_comp_proj
      (grading q n).sum_degrees_proj _ hV, Linear.comp_smul, Category.comp_id]
  · change (ρ_ (vector q n)).hom ≫ TensorCat.Twist.scale (grading q n).proj (grading q n).degrees
      (fun a => ((ω a 1 1 : ℂˣ) : ℂ)) (vector q n) = _
    rw [TensorCat.Twist.scale_of_proj_eq_id _ _ (grading q n).proj_comp_proj
      (grading q n).sum_degrees_proj _ hV, Linear.comp_smul, Category.comp_id]

theorem twist_associator_vector_two (hq : (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0)
    (ω : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℂˣ)
    (hω : groupCohomology.IsNormalizedMulCocycle₃ ω)
    (f : twistVector (q := q) ω hω.1 ⊗ twistVector ω hω.1 ⟶
      𝟙_ ((grading q 2).Twist ω hω.1).1) :
    (f ▷ twistVector ω hω.1) ≫ (λ_ (twistVector ω hω.1)).hom =
      (-((q : ℂ) + (q : ℂ)⁻¹) *
          ((ω (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1))⁻¹ : ℂˣ)) •
        ((α_ (twistVector ω hω.1) (twistVector ω hω.1) (twistVector ω hω.1)).hom ≫
          (twistVector ω hω.1 ◁ f) ≫ (ρ_ (twistVector ω hω.1)).hom) :=
  Ver.twist_whiskerRight_comp_leftUnitor hq ω hω (twistVector ω hω.1) rfl f

theorem twist_signCocycle_associator_vector (hq : IsPrimitiveRoot (q : ℂ) 6)
    (f : twistVector (q := q) signCocycle isNormalizedMulCocycle₃_signCocycle.1 ⊗
        twistVector signCocycle isNormalizedMulCocycle₃_signCocycle.1 ⟶
      𝟙_ ((grading q 2).Twist signCocycle isNormalizedMulCocycle₃_signCocycle.1).1) :
    (f ▷ twistVector signCocycle isNormalizedMulCocycle₃_signCocycle.1) ≫
        (λ_ (twistVector signCocycle isNormalizedMulCocycle₃_signCocycle.1)).hom =
      (α_ (twistVector signCocycle isNormalizedMulCocycle₃_signCocycle.1)
          (twistVector signCocycle isNormalizedMulCocycle₃_signCocycle.1)
          (twistVector signCocycle isNormalizedMulCocycle₃_signCocycle.1)).hom ≫
        (twistVector signCocycle isNormalizedMulCocycle₃_signCocycle.1 ◁ f) ≫
          (ρ_ (twistVector signCocycle isNormalizedMulCocycle₃_signCocycle.1)).hom := by
  obtain ⟨h4, h1⟩ := pow_four_add_of_isPrimitiveRoot_six hq
  have hs : signCocycle (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1) = -1 := by
    simp [signCocycle]
  have h := twist_associator_vector_two h4 signCocycle isNormalizedMulCocycle₃_signCocycle f
  rw [hs, h1] at h
  rw [h]
  have h2 : (-(1 : ℂ) * (((-1 : ℂˣ)⁻¹ : ℂˣ) : ℂ)) = 1 := by
    rw [inv_neg, inv_one, Units.val_neg, Units.val_one]
    ring
  rw [h2, one_smul]

theorem twist_exists_tensorEquivalent_vecG (hq : (q : ℂ) ^ 4 + (q : ℂ) ^ 2 + 1 = 0)
    (ω : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℂˣ)
    (hω : groupCohomology.IsNormalizedMulCocycle₃ ω) :
    ∃ ω' : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ,
      (∀ a b c : Multiplicative (ZMod 2), ((ω'.1 a b c : ℂˣ) : ℂ) =
        if a = Multiplicative.ofAdd 1 ∧ b = Multiplicative.ofAdd 1 ∧ c = Multiplicative.ofAdd 1
        then -((q : ℂ) + (q : ℂ)⁻¹) * ((ω (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
          (Multiplicative.ofAdd 1))⁻¹ : ℂˣ) else 1) ∧
      TensorCat.IsTensorEquivalent ℂ ((grading q 2).Twist ω hω.1).1 (TensorCat.VecG ℂ ω') :=
  Ver.exists_isTensorEquivalent_vecG_twist hq ω hω

theorem twist_signCocycle_tensorEquivalent_of_six {q' : ℂˣ} (hq : IsPrimitiveRoot (q : ℂ) 6)
    (hq' : IsPrimitiveRoot (q' : ℂ) 3) :
    TensorCat.IsTensorEquivalent ℂ
      ((grading q 2).Twist signCocycle isNormalizedMulCocycle₃_signCocycle.1).1 (Ver q' 2).1 := by
  obtain ⟨h4, h1⟩ := pow_four_add_of_isPrimitiveRoot_six hq
  obtain ⟨ω, hω, h⟩ :=
    twist_exists_tensorEquivalent_vecG h4 signCocycle isNormalizedMulCocycle₃_signCocycle
  have e : ω = 1 := by
    refine Subtype.ext (funext fun a => funext fun b => funext fun c => Units.ext ?_)
    rw [hω a b c, h1]
    simp [signCocycle]
  rw [e] at h
  exact h.trans (tensorEquivalent_vecG_one hq').symm

theorem twist_signCocycle_tensorEquivalent_of_three {q' : ℂˣ} (hq : IsPrimitiveRoot (q : ℂ) 3)
    (hq' : IsPrimitiveRoot (q' : ℂ) 6) :
    TensorCat.IsTensorEquivalent ℂ
      ((grading q 2).Twist signCocycle isNormalizedMulCocycle₃_signCocycle.1).1 (Ver q' 2).1 := by
  obtain ⟨h4, h1⟩ := pow_four_add_of_isPrimitiveRoot_three hq
  obtain ⟨ω, hω, h⟩ :=
    twist_exists_tensorEquivalent_vecG h4 signCocycle isNormalizedMulCocycle₃_signCocycle
  have hs : signCocycle (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1) = -1 := by
    simp [signCocycle]
  have e : ω = ⟨signCocycle, isNormalizedMulCocycle₃_signCocycle.1⟩ := by
    refine Subtype.ext (funext fun a => funext fun b => funext fun c => Units.ext ?_)
    rw [hω a b c, h1, hs]
    change _ = ((signCocycle a b c : ℂˣ) : ℂ)
    unfold signCocycle
    split_ifs <;> simp
  rw [e] at h
  exact h.trans (tensorEquivalent_vecG_signCocycle hq').symm

end Grading

end VerlindeSL.Sanity

namespace Supplements.VerlindeCategoryTest

open QuantumGroup _root_.VerlindeSL

/-- The objects of the Verlinde category are the tilting comodules: those that have a Weyl
filtration and whose dual has one. -/
theorem exists_obj_eq_iff_isTiltingComodule (q : ℂˣ) (n : ℕ) (X : FDComod ℂ (OqSL ℂ q n).1) :
    (∃ Y : (Ver q n).1, Y.as.obj = X) ↔ IsTiltingComodule X := by
  refine Iff.trans ⟨?_, fun h => ⟨⟨⟨X, h⟩⟩, rfl⟩⟩ (tilting_iff_isTiltingComodule q n X)
  rintro ⟨Y, rfl⟩
  exact Y.as.property

end Supplements.VerlindeCategoryTest
