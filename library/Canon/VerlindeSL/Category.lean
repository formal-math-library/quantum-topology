/-
The Verlinde category of `SL_n` at a root of unity: tilting comodules of the quantized
coordinate ring modulo negligible morphisms.
-/
import Canon.Comodule.Monoidal
import Canon.QuantumGroup.OqSL.VectorComodule
import Canon.QuantumGroup.OqSL.CenterGrading
import Canon.Lemmas.Supplements.VerlindeSL.TiltingClosure
import Canon.Lemmas.TensorCat.GradingQuotient
import Canon.TensorCat.NegligibleIdeal
import Canon.TensorCat.QuotientMonoidal
import Canon.VerlindeSL.Category.TiltingComodule
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# The Verlinde category of `SL_n`

For a unit `q` of `ℂ` and a natural number `n`:

* `VerlindeSL.Ver q n`: the Verlinde category, the quotient of the category of tilting
  comodules of the quantized coordinate ring `O_q(SL_n)` by the tensor ideal of negligible
  morphisms; when `q ^ 2` is a root of unity of order `l ≥ n` it is the Verlinde fusion
  category of `SL_n` at level `l - n`. It is a bundled `ℂ`-linear monoidal category, with
  type of objects `(Ver q n).1`;
* `VerlindeSL.grading q n`: its grading by the characters of the centre of `SL_n`.

The construction uses the following pieces, all of them stated for comodules:

* `VerlindeSL.pivot q n`: the character `x i j ↦ δ_ij q ^ (n - 1 - 2 i)` of `O_q(SL_n)`, the
  point `K_{2ρ}` of the quantum group;
* `VerlindeSL.quantumTraceB X f`: the trace of `f` composed with the action of the pivot;
* `VerlindeSL.tilting q n`: the category of the tilting comodules of `O_q(SL_n)`, those that have a
  Weyl filtration and whose dual has one, with the operations under which it is closed; that these
  add no object is `VerlindeSL.tilting_iff_isTiltingComodule`;
* `VerlindeSL.negligibleIdeal q n`: the tensor ideal of negligible morphisms, those `f` for
  which the quantum trace of `(W ⊗ f ⊗ Z) ≫ g` vanishes for all `W`, `Z` and `g`.
-/

open scoped TensorProduct

open CategoryTheory CategoryTheory.Limits MonoidalCategory QuantumGroup

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- The `i`-th diagonal entry `q ^ (n - 1 - i) / q ^ i = q ^ (n - 1 - 2 i)` of the pivot of
quantum `SL_n`; the index `i` runs from `0` to `n - 1`. -/
noncomputable def pivotWeight (q : ℂˣ) (n : ℕ) (i : Fin n) : ℂ :=
  (q : ℂ) ^ (n - 1 - (i : ℕ)) / (q : ℂ) ^ (i : ℕ)

/-- The diagonal entries of the pivot have product `1`. -/
theorem prod_pivotWeight (q : ℂˣ) (n : ℕ) : (List.ofFn (pivotWeight q n)).prod = 1 := by
  rw [List.prod_ofFn]
  unfold pivotWeight
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun i => n - 1 - i) n, Fin.sum_univ_eq_sum_range (fun i => i) n,
    Finset.sum_range_reflect (fun i => i) n]
  exact div_self (pow_ne_zero _ q.ne_zero)

/-- The pivot character of `O_q(SL_n)`: the algebra homomorphism to `ℂ` that sends the
generator `x i j` to `q ^ (n - 1 - 2 i)` if `i = j` and to `0` otherwise. It is the point
`diag (q ^ (n - 1), q ^ (n - 3), …, q ^ (1 - n))` of the quantum group. -/
noncomputable def pivot (q : ℂˣ) (n : ℕ) : (OqSL ℂ q n).1 →ₐ[ℂ] ℂ :=
  OqSL.lift (fun i j => if i = j then pivotWeight q n i else 0)
    (rel_diagonal q (pivotWeight q n) (fun _ _ => mul_comm _ _) (prod_pivotWeight q n))

/-- The pivot character on the generators. -/
@[simp]
theorem pivot_x (i j : Fin n) :
    pivot q n (OqSL.x i j) = if i = j then pivotWeight q n i else 0 :=
  OqSL.lift_x _ _ i j

/-- The action of the pivot character on a comodule `X` of `O_q(SL_n)`: the linear map
`v ↦ ∑ pivot (a_i) • v_i` when the coaction sends `v` to `∑ v_i ⊗ a_i`. -/
noncomputable def pivotMap (X : FDComod ℂ (OqSL ℂ q n).1) : X →ₗ[ℂ] X :=
  (TensorProduct.rid ℂ X).toLinearMap ∘ₗ (pivot q n).toLinearMap.lTensor X ∘ₗ X.coact

/-- The action of the pivot character commutes with every morphism of comodules. -/
theorem pivotMap_comp {X Y : FDComod ℂ (OqSL ℂ q n).1} (f : X ⟶ Y) :
    pivotMap Y ∘ₗ FDComod.Hom.toLinearMap f = FDComod.Hom.toLinearMap f ∘ₗ pivotMap X := by
  ext v
  simp only [pivotMap, LinearMap.comp_apply, LinearEquiv.coe_coe, FDComod.Hom.comm_apply]
  generalize X.coact v = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x a => simp
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- The quantum trace of an endomorphism `f` of a comodule `X` of `O_q(SL_n)`: the trace of the
linear map `pivotMap X ∘ f`, as a linear functional of `f`. -/
noncomputable def quantumTraceB (X : FDComod ℂ (OqSL ℂ q n).1) : (X ⟶ X) →ₗ[ℂ] ℂ :=
  LinearMap.trace ℂ X ∘ₗ LinearMap.compRight ℂ (pivotMap X) ∘ₗ (FDComod.homSubmodule X X).subtype

/-- The quantum trace of `f` is the trace of the pivot action followed by `f`. -/
theorem quantumTrace_apply {X : FDComod ℂ (OqSL ℂ q n).1} (f : X ⟶ X) :
    quantumTraceB X f = LinearMap.trace ℂ X (pivotMap X ∘ₗ FDComod.Hom.toLinearMap f) :=
  rfl

/-- The quantum trace is cyclic: `f ≫ g` and `g ≫ f` have the same quantum trace. -/
theorem quantumTrace_comp_comm {X Y : FDComod ℂ (OqSL ℂ q n).1} (f : X ⟶ Y) (g : Y ⟶ X) :
    quantumTraceB X (f ≫ g) = quantumTraceB Y (g ≫ f) := by
  rw [quantumTrace_apply, quantumTrace_apply, FDComod.toLinearMap_comp, FDComod.toLinearMap_comp,
    ← LinearMap.comp_assoc, pivotMap_comp g, LinearMap.comp_assoc,
    LinearMap.trace_comp_comm' (pivotMap Y ∘ₗ FDComod.Hom.toLinearMap f)
      (FDComod.Hom.toLinearMap g), LinearMap.comp_assoc]

/-- The category of the tilting comodules of `O_q(SL_n)`, as a property of comodules: the smallest
class that contains the tilting comodules and the vector comodule, which is one of them, and is
closed under tensor products, direct sums of two comodules and direct summands, read as retracts.
The tilting comodules are themselves closed under these operations, so that nothing is added, for
any `q` and `n` (`VerlindeSL.tilting_iff_isTiltingComodule`). -/
def tilting (q : ℂˣ) (n : ℕ) : ObjectProperty (FDComod ℂ (OqSL ℂ q n).1) :=
  fun X => ∀ P : ObjectProperty (FDComod ℂ (OqSL ℂ q n).1), P.IsMonoidal →
    P.IsStableUnderRetracts →
    ((∀ Y, IsTiltingComodule Y → P Y) ∧ ∀ (Y Z : FDComod ℂ (OqSL ℂ q n).1) (b : BinaryBicone Y Z),
      b.IsBilimit → P Y → P Z → P b.pt) →
    P (OqSL.vectorComodule q n) → P X

/-- The objects of the category are the tilting comodules: those that have a Weyl filtration and
whose dual has one. For every `q` and `n` they contain the vector comodule and are closed under
tensor products, direct sums and direct summands. -/
theorem tilting_iff_isTiltingComodule (q : ℂˣ) (n : ℕ) (X : FDComod ℂ (OqSL ℂ q n).1) :
    tilting q n X ↔ IsTiltingComodule X :=
  ⟨fun h => h _ (Supplements.VerlindeSL.isMonoidal_isTiltingComodule q n)
    (Supplements.VerlindeSL.isStableUnderRetracts_isTiltingComodule q n)
    ⟨fun _ => id, fun _ _ b hb => Supplements.VerlindeSL.isTiltingComodule_pt b hb⟩
    (Supplements.VerlindeSL.isTiltingComodule_vectorComodule q n), fun h _ _ _ hP _ => hP.1 X h⟩

instance tilting_isMonoidal (q : ℂˣ) (n : ℕ) : (tilting q n).IsMonoidal where
  prop_unit _ hM _ _ _ := hM.prop_unit
  prop_tensor _ _ hX hY P hM hR hB hV :=
    hM.prop_tensor _ _ (hX P hM hR hB hV) (hY P hM hR hB hV)

instance tilting_isStableUnderRetracts (q : ℂˣ) (n : ℕ) :
    (tilting q n).IsStableUnderRetracts where
  of_retract r hY P hM hR hB hV := hR.of_retract r (hY P hM hR hB hV)

/-- The quantum trace on the endomorphisms of a tilting comodule. -/
noncomputable def tiltingTrace (X : (tilting q n).FullSubcategory) : (X ⟶ X) →ₗ[ℂ] ℂ :=
  quantumTraceB X.obj ∘ₗ (InducedCategory.homLinearEquiv (R := ℂ)).toLinearMap

/-- The quantum trace on tilting comodules is cyclic. -/
theorem tiltingTrace_comp_comm {X Y : (tilting q n).FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ X) :
    tiltingTrace X (f ≫ g) = tiltingTrace Y (g ≫ f) :=
  quantumTrace_comp_comm f.hom g.hom

/-- The tensor ideal of negligible morphisms in the category of tilting comodules of `O_q(SL_n)`
over `ℂ`, the tensor ideal of the quantum trace: a morphism `f : X ⟶ Y` of tilting comodules
belongs to it when, for all tilting comodules `W` and `Z`, the quantum trace of
`(W ⊗ f ⊗ Z) ≫ g` vanishes for every morphism `g` from `(W ⊗ Y) ⊗ Z` to `(W ⊗ X) ⊗ Z`. -/
noncomputable def negligibleIdeal (q : ℂˣ) (n : ℕ) :
    TensorIdeal ℂ (tilting q n).FullSubcategory :=
  TensorIdeal.ofTrace (fun X => tiltingTrace X) tiltingTrace_comp_comm

/-- The **Verlinde fusion category** of `SL_n` at the parameter `q`: the `ℂ`-linear monoidal
category obtained from the tilting comodules of the quantized coordinate ring `O_q(SL_n)` over `ℂ`
by dividing out the tensor ideal of negligible morphisms. Its objects are the tilting comodules,
its morphisms are the classes of morphisms modulo negligible ones, and composition, linear
combinations, tensor products and structure isomorphisms are the classes of those of comodules;
the tensor product of morphisms is bilinear. The quantum trace of an endomorphism `h` is the trace
of `K ∘ h`, where `K` is the action of the pivot `diag (q ^ (n - 1), q ^ (n - 3), …, q ^ (1 - n))`;
conjugation by this character is the square of the antipode, and on tilting comodules its inverse
gives the same negligible morphisms. A morphism `f` is negligible when
`tr_q ((W ⊗ f ⊗ Z) ≫ g) = 0` for all tilting `W`, `Z` and all `g`, equivalently when
`tr_q (f ≫ g) = 0` for all `g`. When `q ^ 2` has finite order `l ≥ n ≥ 2` this is the fusion
category of `SL_n` at level `l - n` whose categorifications Kazhdan and Wenzl classify.

Convention: the Verlinde fusion category of `sl_n`: tilting modulo negligible, monoidal ℂ-linear, `q²` of order `l ≥ n ≥ 2` (others: outside domain, same formula); braiding and twist, needing an `n`-th root of `q`, are further structure, not part of it.

See more: etingof-ostrik-semisimplification p.6
See more: egno-tensor-categories p.283
See more: egno-tensor-categories p.252
See more: egno-tensor-categories p.253 -/
noncomputable def Ver (q : ℂˣ) (n : ℕ) : LinearMonoidalCat.{0, 0, 1} ℂ :=
  (negligibleIdeal q n).Quotient

/-- The grading of the category of tilting comodules of `O_q(SL_n)` by the cyclic group `ℤ/n`,
written multiplicatively: a tilting comodule is homogeneous of degree `a` when it is so as a
comodule, that is when the centre of `SL_n` acts on it through the character `ζ ↦ ζ ^ a`. -/
noncomputable def tiltingGrading (q : ℂˣ) (n : ℕ) [NeZero n] :
    TensorCat.Grading (Multiplicative (ZMod n)) (tilting q n).FullSubcategory where
  component a X := (OqSL.centerGrading q n).component a X.obj
  tensor_mem := ((OqSL.centerGrading q n).fullSubcategory (tilting q n)).tensor_mem
  eq_zero_of_ne := ((OqSL.centerGrading q n).fullSubcategory (tilting q n)).eq_zero_of_ne
  unit_mem := ((OqSL.centerGrading q n).fullSubcategory (tilting q n)).unit_mem
  exists_decomposition :=
    ((OqSL.centerGrading q n).fullSubcategory (tilting q n)).exists_decomposition
  biproduct_mem := ((OqSL.centerGrading q n).fullSubcategory (tilting q n)).biproduct_mem
  isClosedUnderIsomorphisms :=
    ((OqSL.centerGrading q n).fullSubcategory (tilting q n)).isClosedUnderIsomorphisms
  isClosedUnderKernels :=
    ((OqSL.centerGrading q n).fullSubcategory (tilting q n)).isClosedUnderKernels
  isClosedUnderCokernels :=
    ((OqSL.centerGrading q n).fullSubcategory (tilting q n)).isClosedUnderCokernels
  monoidalPreadditive :=
    ((OqSL.centerGrading q n).fullSubcategory (tilting q n)).monoidalPreadditive

/-- The grading of the Verlinde category of `SL_n` by the cyclic group `ℤ/n`, written
multiplicatively, of the characters of the centre of `SL_n`. An object, that is a tilting
comodule `X`, is homogeneous of degree `a` when the projection of `X` onto its part on which
the centre of `SL_n` acts through the character `ζ ↦ ζ ^ a` agrees with the identity of `X`
modulo negligible morphisms. So the class of a tilting comodule on which the centre acts
through `ζ ↦ ζ ^ a` is homogeneous of degree `a`, and the vector object has the degree of the
generator. The class of a tilting comodule without non-zero negligible endomorphisms is
homogeneous of degree `a` exactly when the comodule is.

Convention: for `q` not a root of unity no non-zero morphism is negligible, every comodule is tilting and this is the source's grading of the comodules of `O_q(G)` by the characters of the centre; at roots of unity it is the grading induced on the quotient, by which the source twists the Verlinde categories.

See more: egno-tensor-categories p.283 -/
noncomputable def grading (q : ℂˣ) (n : ℕ) [NeZero n] :
    TensorCat.Grading (Multiplicative (ZMod n)) (Ver q n).1 where
  component a X :=
    (negligibleIdeal q n).quotientFunctor.map ((tiltingGrading q n).proj a X.as) = 𝟙 X
  tensor_mem := ((tiltingGrading q n).quotient (negligibleIdeal q n)).tensor_mem
  eq_zero_of_ne := ((tiltingGrading q n).quotient (negligibleIdeal q n)).eq_zero_of_ne
  unit_mem := ((tiltingGrading q n).quotient (negligibleIdeal q n)).unit_mem
  exists_decomposition :=
    ((tiltingGrading q n).quotient (negligibleIdeal q n)).exists_decomposition
  biproduct_mem := ((tiltingGrading q n).quotient (negligibleIdeal q n)).biproduct_mem
  isClosedUnderIsomorphisms :=
    ((tiltingGrading q n).quotient (negligibleIdeal q n)).isClosedUnderIsomorphisms
  isClosedUnderKernels :=
    ((tiltingGrading q n).quotient (negligibleIdeal q n)).isClosedUnderKernels
  isClosedUnderCokernels :=
    ((tiltingGrading q n).quotient (negligibleIdeal q n)).isClosedUnderCokernels
  monoidalPreadditive := ((tiltingGrading q n).quotient (negligibleIdeal q n)).monoidalPreadditive

end VerlindeSL
