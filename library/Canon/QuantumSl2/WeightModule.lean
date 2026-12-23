/-
Finite-dimensional weight modules of quantum `sl₂` in a weight basis, as a linear category.
-/
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# Weight modules of quantum `sl₂`

Let `k` be a field and `q` a unit of `k`.  A finite-dimensional weight module of the quantum
group `U_q(sl₂)` is given here in a weight basis: a finite index set `ι`, an integer weight `wt i`
for every basis vector, and the matrices of the generators `E` and `F`, which raise and lower
weights by `2` and satisfy `E F - F E = [wt]_q`, the quantum integer of the weight.  The generator
`K` acts by the diagonal matrix `q ^ wt`, so that `E F - F E = (K - K⁻¹) / (q - q⁻¹)`.

Morphisms are the matrices that preserve weights and commute with `E` and `F`.  They form a
`k`-linear category.

## Main definitions

* `QuantumSl2.WeightModuleB q`: weight modules in a weight basis.
* `QuantumSl2.WeightModuleB.K`, `QuantumSl2.WeightModuleB.Kinv`: the matrices of `K` and `K⁻¹`.
* `QuantumSl2.WeightModuleB.homSubmodule X Y`: the space of morphisms, inside the matrices.
* the instances `Category`, `Preadditive` and `Linear k` on `QuantumSl2.WeightModuleB q`.
* `QuantumSl2.WeightModuleB.qTrace`, `QuantumSl2.WeightModuleB.IsNegligible`: the quantum trace
  `Tr(f K)` of an endomorphism, and the negligible morphisms.
-/

namespace QuantumSl2

open CategoryTheory

universe u

variable {k : Type u} [Field k]

/-- A finite-dimensional weight module of the quantum group `U_q(sl₂)`, given in a weight basis
indexed by the finite type `ι`: the basis vector `i` has integer weight `wt i`, the matrices `E`
and `F` of the two generators raise and lower the weight by `2` (the column `j` of a matrix is the
image of the basis vector `j`), and `E F - F E` is the diagonal matrix of the quantum integers
`[wt i]_q`.  The generator `K` acts on the basis vector `i` by `q ^ wt i`.

See more: egno-tensor-categories p.121
See more: egno-tensor-categories p.252
Convention: finite-dimensional weight modules, given in a chosen weight basis by matrices; any field `k` and unit `q` replace `ℚ(q)`, the quantum integer of `n` being `q ^ (n - 1) + ⋯ + q ^ (1 - n)` also where `q ^ 2 = 1`; `K` is no datum: it acts on a basis vector of weight `n` by `q ^ n`; no divided powers. -/
structure WeightModuleB (q : kˣ) where
  /-- The index set of the weight basis. -/
  ι : Type
  /-- The weight basis is finite. -/
  [fintype : Fintype ι]
  /-- Equality of basis indices is decidable. -/
  [decEq : DecidableEq ι]
  /-- The weight of a basis vector. -/
  wt : ι → ℤ
  /-- The matrix of the generator `E`. -/
  E : Matrix ι ι k
  /-- The matrix of the generator `F`. -/
  F : Matrix ι ι k
  /-- `E` raises weights by `2`. -/
  E_wt : ∀ i j, E i j ≠ 0 → wt i = wt j + 2
  /-- `F` lowers weights by `2`. -/
  F_wt : ∀ i j, F i j ≠ 0 → wt i = wt j - 2
  /-- The commutator of `E` and `F` is the quantum integer of the weight. -/
  comm : E * F - F * E = Matrix.diagonal fun i => QuantumGroup.qInt q (wt i)

namespace WeightModuleB

variable {q : kˣ}

/-- The weight basis of a weight module is finite. -/
instance instFintypeι (X : WeightModuleB q) : Fintype X.ι :=
  X.fintype

/-- Equality of the basis indices of a weight module is decidable. -/
instance instDecidableEqι (X : WeightModuleB q) : DecidableEq X.ι :=
  X.decEq

/-- The matrix of the generator `K` on a weight module: diagonal, with entry `q ^ wt i` at the
basis vector `i`. -/
def K (X : WeightModuleB q) : Matrix X.ι X.ι k :=
  Matrix.diagonal fun i => ((q ^ X.wt i : kˣ) : k)

/-- The matrix of `K⁻¹` on a weight module: diagonal, with entry `q ^ (-wt i)` at the basis
vector `i`. -/
def Kinv (X : WeightModuleB q) : Matrix X.ι X.ι k :=
  Matrix.diagonal fun i => ((q ^ (-X.wt i) : kˣ) : k)

/-- The sum of two matrices that commute with `E` and `F` and preserve weights does so too. -/
theorem add_mem_hom {X Y : WeightModuleB q} {f g : Matrix Y.ι X.ι k}
    (hf : f * X.E = Y.E * f ∧ f * X.F = Y.F * f ∧ ∀ i j, f i j ≠ 0 → Y.wt i = X.wt j)
    (hg : g * X.E = Y.E * g ∧ g * X.F = Y.F * g ∧ ∀ i j, g i j ≠ 0 → Y.wt i = X.wt j) :
    (f + g) * X.E = Y.E * (f + g) ∧ (f + g) * X.F = Y.F * (f + g) ∧
      ∀ i j, (f + g) i j ≠ 0 → Y.wt i = X.wt j := by
  obtain ⟨hf1, hf2, hf3⟩ := hf
  obtain ⟨hg1, hg2, hg3⟩ := hg
  refine ⟨by rw [Matrix.add_mul, Matrix.mul_add, hf1, hg1],
    by rw [Matrix.add_mul, Matrix.mul_add, hf2, hg2], fun i j h => ?_⟩
  by_cases hf : f i j = 0
  · exact hg3 i j fun hg => h (by rw [Matrix.add_apply, hf, hg, add_zero])
  · exact hf3 i j hf

/-- The zero matrix commutes with `E` and `F` and preserves weights. -/
theorem zero_mem_hom (X Y : WeightModuleB q) :
    (0 : Matrix Y.ι X.ι k) * X.E = Y.E * (0 : Matrix Y.ι X.ι k) ∧
      (0 : Matrix Y.ι X.ι k) * X.F = Y.F * (0 : Matrix Y.ι X.ι k) ∧
        ∀ i j, (0 : Matrix Y.ι X.ι k) i j ≠ 0 → Y.wt i = X.wt j :=
  ⟨by rw [Matrix.zero_mul, Matrix.mul_zero], by rw [Matrix.zero_mul, Matrix.mul_zero],
    fun _ _ h => absurd rfl h⟩

/-- A scalar multiple of a matrix that commutes with `E` and `F` and preserves weights does so
too. -/
theorem smul_mem_hom {X Y : WeightModuleB q} (c : k) {f : Matrix Y.ι X.ι k}
    (hf : f * X.E = Y.E * f ∧ f * X.F = Y.F * f ∧ ∀ i j, f i j ≠ 0 → Y.wt i = X.wt j) :
    (c • f) * X.E = Y.E * (c • f) ∧ (c • f) * X.F = Y.F * (c • f) ∧
      ∀ i j, (c • f) i j ≠ 0 → Y.wt i = X.wt j := by
  obtain ⟨hf1, hf2, hf3⟩ := hf
  refine ⟨by rw [Matrix.smul_mul, Matrix.mul_smul, hf1],
    by rw [Matrix.smul_mul, Matrix.mul_smul, hf2], fun i j h => hf3 i j fun hf => h ?_⟩
  rw [Matrix.smul_apply, hf, smul_zero]

/-- The space of morphisms between two weight modules: the matrices `f` (rows indexed by the
basis of the target) that commute with `E` and `F` and preserve weights. -/
def homSubmodule (X Y : WeightModuleB q) : Submodule k (Matrix Y.ι X.ι k) where
  carrier := {f | f * X.E = Y.E * f ∧ f * X.F = Y.F * f ∧ ∀ i j, f i j ≠ 0 → Y.wt i = X.wt j}
  add_mem' := add_mem_hom
  zero_mem' := zero_mem_hom X Y
  smul_mem' := smul_mem_hom

/-- The identity matrix is a morphism. -/
theorem one_mem_homSubmodule (X : WeightModuleB q) :
    (1 : Matrix X.ι X.ι k) ∈ homSubmodule X X := by
  refine ⟨by rw [Matrix.one_mul, Matrix.mul_one], by rw [Matrix.one_mul, Matrix.mul_one],
    fun i j h => ?_⟩
  by_cases hij : i = j
  · rw [hij]
  · exact absurd (Matrix.one_apply_ne hij) h

/-- The product of the matrices of two morphisms is a morphism. -/
theorem mul_mem_homSubmodule {X Y Z : WeightModuleB q} {f : Matrix Y.ι X.ι k}
    {g : Matrix Z.ι Y.ι k} (hf : f ∈ homSubmodule X Y) (hg : g ∈ homSubmodule Y Z) :
    g * f ∈ homSubmodule X Z := by
  obtain ⟨hf1, hf2, hf3⟩ := hf
  obtain ⟨hg1, hg2, hg3⟩ := hg
  refine ⟨by rw [Matrix.mul_assoc, hf1, ← Matrix.mul_assoc, hg1, Matrix.mul_assoc],
    by rw [Matrix.mul_assoc, hf2, ← Matrix.mul_assoc, hg2, Matrix.mul_assoc], fun i j h => ?_⟩
  rw [Matrix.mul_apply] at h
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [hg3 i l (left_ne_zero_of_mul hl), hf3 l j (right_ne_zero_of_mul hl)]

/-- Weight modules form a category: morphisms are the weight-preserving matrices commuting with
`E` and `F`, composed by matrix multiplication. -/
instance category : Category (WeightModuleB q) where
  Hom X Y := homSubmodule X Y
  id X := ⟨1, one_mem_homSubmodule X⟩
  comp f g := ⟨g.1 * f.1, mul_mem_homSubmodule f.2 g.2⟩
  id_comp _ := Subtype.ext (Matrix.mul_one _)
  comp_id _ := Subtype.ext (Matrix.one_mul _)
  assoc _ _ _ := Subtype.ext (Matrix.mul_assoc _ _ _).symm

/-- Morphisms of weight modules form abelian groups and composition is bilinear. -/
instance preadditive : Preadditive (WeightModuleB q) where
  homGroup X Y := inferInstanceAs (AddCommGroup (homSubmodule X Y))
  add_comp _ _ _ f f' g := Subtype.ext (Matrix.mul_add g.1 f.1 f'.1)
  comp_add _ _ _ f g g' := Subtype.ext (Matrix.add_mul g.1 g'.1 f.1)

/-- The category of weight modules is linear over the ground field. -/
instance linear : Linear k (WeightModuleB q) where
  homModule X Y := inferInstanceAs (Module k (homSubmodule X Y))
  smul_comp _ _ _ c f g := Subtype.ext (Matrix.mul_smul g.1 c f.1)
  comp_smul _ _ _ f c g := Subtype.ext (Matrix.smul_mul c g.1 f.1)

/-- The matrix of the identity morphism. -/
@[simp]
theorem id_val (X : WeightModuleB q) : (𝟙 X : X ⟶ X).1 = 1 :=
  rfl

/-- The matrix of a composite is the product of the matrices, in the opposite order. -/
@[simp]
theorem comp_val {X Y Z : WeightModuleB q} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).1 = g.1 * f.1 :=
  rfl

/-- The matrix of a sum of morphisms. -/
@[simp]
theorem add_val {X Y : WeightModuleB q} (f g : X ⟶ Y) : (f + g).1 = f.1 + g.1 :=
  rfl

/-- The matrix of the zero morphism. -/
@[simp]
theorem zero_val (X Y : WeightModuleB q) : (0 : X ⟶ Y).1 = 0 :=
  rfl

/-- The matrix of the negative of a morphism. -/
@[simp]
theorem neg_val {X Y : WeightModuleB q} (f : X ⟶ Y) : (-f).1 = -f.1 :=
  rfl

/-- The matrix of a difference of morphisms. -/
@[simp]
theorem sub_val {X Y : WeightModuleB q} (f g : X ⟶ Y) : (f - g).1 = f.1 - g.1 :=
  rfl

/-- The matrix of a scalar multiple of a morphism. -/
@[simp]
theorem smul_val {X Y : WeightModuleB q} (c : k) (f : X ⟶ Y) : (c • f).1 = c • f.1 :=
  rfl

/-- Two morphisms of weight modules with the same matrix are equal. -/
theorem hom_ext {X Y : WeightModuleB q} {f g : X ⟶ Y} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- Morphisms of weight modules commute with `E`. -/
theorem hom_mul_E {X Y : WeightModuleB q} (f : X ⟶ Y) : f.1 * X.E = Y.E * f.1 :=
  f.2.1

/-- Morphisms of weight modules commute with `F`. -/
theorem hom_mul_F {X Y : WeightModuleB q} (f : X ⟶ Y) : f.1 * X.F = Y.F * f.1 :=
  f.2.2.1

/-- Morphisms of weight modules preserve weights. -/
theorem hom_wt {X Y : WeightModuleB q} (f : X ⟶ Y) {i : Y.ι} {j : X.ι} (h : f.1 i j ≠ 0) :
    Y.wt i = X.wt j :=
  f.2.2.2 i j h

/-- The quantum trace `Tr(f K)` of an endomorphism `f` of a weight module of quantum `sl₂`. -/
def qTrace {X : WeightModuleB q} (f : X ⟶ X) : k :=
  Matrix.trace (f.1 * X.K)

/-- A morphism `f : X ⟶ Y` of weight modules of quantum `sl₂` is negligible when the composite
`f ≫ g` has quantum trace zero for every morphism `g : Y ⟶ X`. -/
def IsNegligible {X Y : WeightModuleB q} (f : X ⟶ Y) : Prop :=
  ∀ g : Y ⟶ X, qTrace (f ≫ g) = 0

end WeightModuleB

end QuantumSl2
