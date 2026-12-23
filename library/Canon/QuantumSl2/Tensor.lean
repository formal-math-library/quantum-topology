/-
The tensor product of weight modules of quantum `sl₂`.
-/
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Canon.BraidRep.Basic
import Canon.Lemmas.QuantumSl2.WeightModule

/-!
# The monoidal category of weight modules of quantum `sl₂`

The tensor product of two weight modules has the product basis, with weights added, and the
generators act through the coproduct

`Δ E = E ⊗ K + 1 ⊗ E`,  `Δ F = F ⊗ 1 + K⁻¹ ⊗ F`,  `Δ K = K ⊗ K`.

Matrices of tensor products are Kronecker products.  The unit is the one-dimensional module of
weight `0`, and the associativity and unit constraints are the reindexings of bases along
`(a × b) × c ≃ a × (b × c)`, `Unit × a ≃ a` and `a × Unit ≃ a`.

## Main definitions

* `QuantumSl2.WeightModuleB.tensorObj`, `QuantumSl2.WeightModuleB.tensorHom`,
  `QuantumSl2.WeightModuleB.unit`.
* `QuantumSl2.WeightModuleB.isoOfEquiv`: the isomorphism given by a bijection of weight bases.
* `QuantumSl2.WeightModuleB.monoidalCategory`: the monoidal structure.
* `QuantumSl2.stdModule q`: the fundamental two-dimensional module `V`, with weights `1`, `-1`.
* `QuantumSl2.IsFundamentalSummand q`: the property of being a retract of a finite direct sum of
  tensor powers of `V`, expressed by a decomposition of the identity into finitely many
  morphisms that factor through tensor powers of `V`.
* `QuantumSl2.FundamentalCat q`: the full subcategory of these modules, the smallest one that
  contains `V` and is closed under tensor products, finite direct sums and direct summands.
-/

namespace QuantumSl2

open CategoryTheory

open scoped Kronecker

universe u

variable {k : Type u} [Field k] {q : kˣ}

namespace WeightModuleB

/-- The matrix `E ⊗ K + 1 ⊗ E` raises the sum of the weights by `2`. -/
theorem tensor_E_wt (X Y : WeightModuleB q) (p p' : X.ι × Y.ι)
    (h : (X.E ⊗ₖ Y.K + (1 : Matrix X.ι X.ι k) ⊗ₖ Y.E) p p' ≠ 0) :
    X.wt p.1 + Y.wt p.2 = X.wt p'.1 + Y.wt p'.2 + 2 := by
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := p'
  rw [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply] at h
  by_cases h1 : X.E i i' * Y.K j j' = 0
  · rw [h1, zero_add] at h
    have hi : i = i' := by
      by_contra hne
      exact h (by rw [Matrix.one_apply_ne hne, zero_mul])
    have := Y.E_wt j j' (right_ne_zero_of_mul h)
    simp only [hi, this]
    ring
  · have hj : j = j' := by
      by_contra hne
      exact h1 (by rw [K_apply, if_neg hne, mul_zero])
    have := X.E_wt i i' (left_ne_zero_of_mul h1)
    simp only [hj, this]
    ring

/-- The matrix `F ⊗ 1 + K⁻¹ ⊗ F` lowers the sum of the weights by `2`. -/
theorem tensor_F_wt (X Y : WeightModuleB q) (p p' : X.ι × Y.ι)
    (h : (X.F ⊗ₖ (1 : Matrix Y.ι Y.ι k) + X.Kinv ⊗ₖ Y.F) p p' ≠ 0) :
    X.wt p.1 + Y.wt p.2 = X.wt p'.1 + Y.wt p'.2 - 2 := by
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := p'
  rw [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply] at h
  by_cases h1 : X.F i i' * (1 : Matrix Y.ι Y.ι k) j j' = 0
  · rw [h1, zero_add] at h
    have hi : i = i' := by
      by_contra hne
      exact h (by rw [Kinv_apply, if_neg hne, zero_mul])
    have := Y.F_wt j j' (right_ne_zero_of_mul h)
    simp only [hi, this]
    ring
  · have hj : j = j' := by
      by_contra hne
      exact h1 (by rw [Matrix.one_apply_ne hne, mul_zero])
    have := X.F_wt i i' (left_ne_zero_of_mul h1)
    simp only [hj, this]
    ring

/-- The commutator of `E ⊗ K + 1 ⊗ E` and `F ⊗ 1 + K⁻¹ ⊗ F` is the diagonal matrix of the
quantum integers of the sums of the weights. -/
theorem tensor_comm (X Y : WeightModuleB q) :
    (X.E ⊗ₖ Y.K + (1 : Matrix X.ι X.ι k) ⊗ₖ Y.E) *
        (X.F ⊗ₖ (1 : Matrix Y.ι Y.ι k) + X.Kinv ⊗ₖ Y.F) -
      (X.F ⊗ₖ (1 : Matrix Y.ι Y.ι k) + X.Kinv ⊗ₖ Y.F) *
        (X.E ⊗ₖ Y.K + (1 : Matrix X.ι X.ι k) ⊗ₖ Y.E) =
      Matrix.diagonal fun p : X.ι × Y.ι => QuantumGroup.qInt q (X.wt p.1 + Y.wt p.2) := by
  have h1 : X.E * X.Kinv = ((q ^ (2 : ℤ) : kˣ) : k) • (X.Kinv * X.E) := E_mul_Kinv X
  have h2 : Y.K * Y.F = ((q ^ (-2 : ℤ) : kˣ) : k) • (Y.F * Y.K) := K_mul_F Y
  have e : (X.E ⊗ₖ Y.K + (1 : Matrix X.ι X.ι k) ⊗ₖ Y.E) *
        (X.F ⊗ₖ (1 : Matrix Y.ι Y.ι k) + X.Kinv ⊗ₖ Y.F) -
      (X.F ⊗ₖ (1 : Matrix Y.ι Y.ι k) + X.Kinv ⊗ₖ Y.F) *
        (X.E ⊗ₖ Y.K + (1 : Matrix X.ι X.ι k) ⊗ₖ Y.E) =
      (X.E * X.F - X.F * X.E) ⊗ₖ Y.K + X.Kinv ⊗ₖ (Y.E * Y.F - Y.F * Y.E) := by
    simp only [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, h1, h2, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
      sub_kronecker, kronecker_sub]
    rw [← Units.val_mul, ← zpow_add]
    simp only [Int.reduceNeg, Int.reduceAdd, zpow_zero, Units.val_one, one_smul]
    abel
  rw [e, X.comm, Y.comm, K, Kinv, Matrix.diagonal_kronecker_diagonal,
    Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_add]
  congr 1
  funext p
  rw [QuantumGroup.qInt_add]
  ring

/-- The tensor product of two weight modules: the basis is the product of the two bases, weights
add, and the generators act through the coproduct `Δ E = E ⊗ K + 1 ⊗ E`,
`Δ F = F ⊗ 1 + K⁻¹ ⊗ F`. -/
abbrev tensorObj (X Y : WeightModuleB q) : WeightModuleB q where
  ι := X.ι × Y.ι
  wt p := X.wt p.1 + Y.wt p.2
  E := X.E ⊗ₖ Y.K + (1 : Matrix X.ι X.ι k) ⊗ₖ Y.E
  F := X.F ⊗ₖ (1 : Matrix Y.ι Y.ι k) + X.Kinv ⊗ₖ Y.F
  E_wt := tensor_E_wt X Y
  F_wt := tensor_F_wt X Y
  comm := tensor_comm X Y

/-- On a tensor product `K` acts by `K ⊗ K`. -/
theorem tensorObj_K (X Y : WeightModuleB q) : (tensorObj X Y).K = X.K ⊗ₖ Y.K := by
  rw [K, K, K, Matrix.diagonal_kronecker_diagonal]
  congr 1
  funext p
  rw [← Units.val_mul, ← zpow_add]

/-- On a tensor product `K⁻¹` acts by `K⁻¹ ⊗ K⁻¹`. -/
theorem tensorObj_Kinv (X Y : WeightModuleB q) : (tensorObj X Y).Kinv = X.Kinv ⊗ₖ Y.Kinv := by
  rw [Kinv, Kinv, Kinv, Matrix.diagonal_kronecker_diagonal]
  congr 1
  funext p
  rw [← Units.val_mul, ← zpow_add, ← neg_add]

/-- The Kronecker product of the matrices of two morphisms of weight modules is a morphism of
the tensor products. -/
theorem kronecker_mem_homSubmodule {X X' Y Y' : WeightModuleB q} (f : X ⟶ X') (g : Y ⟶ Y') :
    f.1 ⊗ₖ g.1 ∈ homSubmodule (tensorObj X Y) (tensorObj X' Y') := by
  refine ⟨?_, ?_, ?_⟩
  · change f.1 ⊗ₖ g.1 * (X.E ⊗ₖ Y.K + (1 : Matrix X.ι X.ι k) ⊗ₖ Y.E) =
      (X'.E ⊗ₖ Y'.K + (1 : Matrix X'.ι X'.ι k) ⊗ₖ Y'.E) * f.1 ⊗ₖ g.1
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hom_mul_E, hom_mul_K,
      Matrix.mul_one, Matrix.one_mul, hom_mul_E]
  · change f.1 ⊗ₖ g.1 * (X.F ⊗ₖ (1 : Matrix Y.ι Y.ι k) + X.Kinv ⊗ₖ Y.F) =
      (X'.F ⊗ₖ (1 : Matrix Y'.ι Y'.ι k) + X'.Kinv ⊗ₖ Y'.F) * f.1 ⊗ₖ g.1
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hom_mul_F, hom_mul_Kinv,
      Matrix.mul_one, Matrix.one_mul, hom_mul_F]
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    rw [Matrix.kroneckerMap_apply] at h
    change X'.wt i + Y'.wt j = X.wt i' + Y.wt j'
    rw [hom_wt f (left_ne_zero_of_mul h), hom_wt g (right_ne_zero_of_mul h)]

/-- The tensor product of two morphisms of weight modules: the Kronecker product of their
matrices. -/
def tensorHom {X X' Y Y' : WeightModuleB q} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorObj X Y ⟶ tensorObj X' Y' :=
  ⟨f.1 ⊗ₖ g.1, kronecker_mem_homSubmodule f g⟩

/-- The unit weight module: one basis vector of weight `0`, killed by `E` and `F`. -/
abbrev unit : WeightModuleB q where
  ι := Unit
  wt _ := 0
  E := 0
  F := 0
  E_wt _ _ h := absurd rfl h
  F_wt _ _ h := absurd rfl h
  comm := by
    ext i j
    simp [QuantumGroup.qInt_zero]

/-- The matrix of a bijection of the weight bases that respects the weights and the matrices of
`E` and `F` is a morphism of weight modules. -/
theorem submatrix_one_mem_homSubmodule {X Y : WeightModuleB q} (e : X.ι ≃ Y.ι)
    (hwt : ∀ i, Y.wt (e i) = X.wt i) (hE : Y.E.submatrix e e = X.E)
    (hF : Y.F.submatrix e e = X.F) :
    (1 : Matrix Y.ι Y.ι k).submatrix id e ∈ homSubmodule X Y := by
  refine ⟨?_, ?_, ?_⟩
  · rw [submatrix_one_mul, mul_submatrix_one, ← hE]
    ext i j
    simp
  · rw [submatrix_one_mul, mul_submatrix_one, ← hF]
    ext i j
    simp
  · intro i j h
    by_cases hij : i = e j
    · rw [hij, hwt]
    · exact absurd (Matrix.one_apply_ne hij) h

/-- The morphism of weight modules given by a bijection of the weight bases that respects the
weights and the matrices of `E` and `F`: it sends the basis vector `i` to the basis vector
`e i`. -/
def homOfEquiv {X Y : WeightModuleB q} (e : X.ι ≃ Y.ι) (hwt : ∀ i, Y.wt (e i) = X.wt i)
    (hE : Y.E.submatrix e e = X.E) (hF : Y.F.submatrix e e = X.F) : X ⟶ Y :=
  ⟨(1 : Matrix Y.ι Y.ι k).submatrix id e, submatrix_one_mem_homSubmodule e hwt hE hF⟩

/-- The inverse of a bijection of weight bases that respects the weights respects them. -/
theorem wt_equiv_symm {X Y : WeightModuleB q} (e : X.ι ≃ Y.ι) (hwt : ∀ i, Y.wt (e i) = X.wt i)
    (i : Y.ι) : X.wt (e.symm i) = Y.wt i := by
  rw [← hwt, Equiv.apply_symm_apply]

omit [Field k] in
/-- If a matrix is the reindexing of another along a bijection, then the second is the
reindexing of the first along the inverse bijection. -/
theorem submatrix_equiv_symm {ι ι' : Type*} (e : ι ≃ ι') {M : Matrix ι ι k}
    {N : Matrix ι' ι' k} (h : N.submatrix e e = M) : M.submatrix e.symm e.symm = N := by
  rw [← h]
  ext i j
  simp

/-- The morphism of a bijection of weight bases followed by that of the inverse bijection is the
identity. -/
theorem homOfEquiv_comp_homOfEquiv_symm {X Y : WeightModuleB q} (e : X.ι ≃ Y.ι)
    (hwt : ∀ i, Y.wt (e i) = X.wt i) (hE : Y.E.submatrix e e = X.E)
    (hF : Y.F.submatrix e e = X.F) :
    homOfEquiv e hwt hE hF ≫ homOfEquiv e.symm (wt_equiv_symm e hwt) (submatrix_equiv_symm e hE)
      (submatrix_equiv_symm e hF) = 𝟙 X := by
  apply hom_ext
  change (1 : Matrix X.ι X.ι k).submatrix id e.symm * (1 : Matrix Y.ι Y.ι k).submatrix id e = 1
  rw [submatrix_one_mul_submatrix_one]
  simp

/-- The morphism of the inverse of a bijection of weight bases followed by that of the bijection
is the identity. -/
theorem homOfEquiv_symm_comp_homOfEquiv {X Y : WeightModuleB q} (e : X.ι ≃ Y.ι)
    (hwt : ∀ i, Y.wt (e i) = X.wt i) (hE : Y.E.submatrix e e = X.E)
    (hF : Y.F.submatrix e e = X.F) :
    homOfEquiv e.symm (wt_equiv_symm e hwt) (submatrix_equiv_symm e hE)
      (submatrix_equiv_symm e hF) ≫ homOfEquiv e hwt hE hF = 𝟙 Y := by
  apply hom_ext
  change (1 : Matrix Y.ι Y.ι k).submatrix id e * (1 : Matrix X.ι X.ι k).submatrix id e.symm = 1
  rw [submatrix_one_mul_submatrix_one]
  simp

/-- The isomorphism of weight modules given by a bijection of the weight bases that respects the
weights and the matrices of `E` and `F`. -/
def isoOfEquiv {X Y : WeightModuleB q} (e : X.ι ≃ Y.ι) (hwt : ∀ i, Y.wt (e i) = X.wt i)
    (hE : Y.E.submatrix e e = X.E) (hF : Y.F.submatrix e e = X.F) : X ≅ Y where
  hom := homOfEquiv e hwt hE hF
  inv := homOfEquiv e.symm (wt_equiv_symm e hwt) (submatrix_equiv_symm e hE)
    (submatrix_equiv_symm e hF)
  hom_inv_id := homOfEquiv_comp_homOfEquiv_symm e hwt hE hF
  inv_hom_id := homOfEquiv_symm_comp_homOfEquiv e hwt hE hF

/-- The entries of `E` on a tensor product. -/
theorem tensorObj_E_apply (X Y : WeightModuleB q) (i i' : X.ι) (j j' : Y.ι) :
    (tensorObj X Y).E (i, j) (i', j') =
      X.E i i' * Y.K j j' + (1 : Matrix X.ι X.ι k) i i' * Y.E j j' :=
  rfl

/-- The entries of `F` on a tensor product. -/
theorem tensorObj_F_apply (X Y : WeightModuleB q) (i i' : X.ι) (j j' : Y.ι) :
    (tensorObj X Y).F (i, j) (i', j') =
      X.F i i' * (1 : Matrix Y.ι Y.ι k) j j' + X.Kinv i i' * Y.F j j' :=
  rfl

/-- The entries of `K` on a tensor product. -/
theorem tensorObj_K_apply (X Y : WeightModuleB q) (i i' : X.ι) (j j' : Y.ι) :
    (tensorObj X Y).K (i, j) (i', j') = X.K i i' * Y.K j j' := by
  rw [tensorObj_K]
  rfl

/-- The entries of `K⁻¹` on a tensor product. -/
theorem tensorObj_Kinv_apply (X Y : WeightModuleB q) (i i' : X.ι) (j j' : Y.ι) :
    (tensorObj X Y).Kinv (i, j) (i', j') = X.Kinv i i' * Y.Kinv j j' := by
  rw [tensorObj_Kinv]
  rfl

/-- The matrices of `E` on `(X ⊗ Y) ⊗ Z` and on `X ⊗ (Y ⊗ Z)` agree, up to reindexing. -/
theorem tensorObj_assoc_E (X Y Z : WeightModuleB q) :
    (tensorObj X (tensorObj Y Z)).E.submatrix (Equiv.prodAssoc X.ι Y.ι Z.ι)
      (Equiv.prodAssoc X.ι Y.ι Z.ι) = (tensorObj (tensorObj X Y) Z).E := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  change (tensorObj X (tensorObj Y Z)).E (a, (b, c)) (a', (b', c')) =
    (tensorObj (tensorObj X Y) Z).E ((a, b), c) ((a', b'), c')
  rw [tensorObj_E_apply, tensorObj_E_apply, tensorObj_E_apply, tensorObj_E_apply,
    tensorObj_K_apply]
  by_cases ha : a = a' <;> by_cases hb : b = b' <;>
    simp [Matrix.one_apply, ha, hb, mul_assoc, add_mul, add_assoc]

/-- The matrices of `F` on `(X ⊗ Y) ⊗ Z` and on `X ⊗ (Y ⊗ Z)` agree, up to reindexing. -/
theorem tensorObj_assoc_F (X Y Z : WeightModuleB q) :
    (tensorObj X (tensorObj Y Z)).F.submatrix (Equiv.prodAssoc X.ι Y.ι Z.ι)
      (Equiv.prodAssoc X.ι Y.ι Z.ι) = (tensorObj (tensorObj X Y) Z).F := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  change (tensorObj X (tensorObj Y Z)).F (a, (b, c)) (a', (b', c')) =
    (tensorObj (tensorObj X Y) Z).F ((a, b), c) ((a', b'), c')
  rw [tensorObj_F_apply, tensorObj_F_apply, tensorObj_F_apply, tensorObj_F_apply,
    tensorObj_Kinv_apply]
  by_cases hb : b = b' <;> by_cases hc : c = c' <;>
    simp [Matrix.one_apply, hb, hc, mul_assoc, mul_add, add_assoc]

/-- The associativity constraint of weight modules: the reindexing of the weight basis along
`(a × b) × c ≃ a × (b × c)`. -/
def associator (X Y Z : WeightModuleB q) :
    tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  isoOfEquiv (Equiv.prodAssoc X.ι Y.ι Z.ι) (fun _ => (add_assoc _ _ _).symm)
    (tensorObj_assoc_E X Y Z) (tensorObj_assoc_F X Y Z)

/-- The matrix of `E` on `1 ⊗ X` is that of `E` on `X`, up to reindexing. -/
theorem tensorObj_unit_left_E (X : WeightModuleB q) :
    X.E.submatrix (Equiv.punitProd X.ι) (Equiv.punitProd X.ι) = (tensorObj unit X).E := by
  ext ⟨⟨⟩, a⟩ ⟨⟨⟩, a'⟩
  change X.E a a' = (tensorObj unit X).E ((), a) ((), a')
  rw [tensorObj_E_apply]
  simp

/-- The matrix of `F` on `1 ⊗ X` is that of `F` on `X`, up to reindexing. -/
theorem tensorObj_unit_left_F (X : WeightModuleB q) :
    X.F.submatrix (Equiv.punitProd X.ι) (Equiv.punitProd X.ι) = (tensorObj unit X).F := by
  ext ⟨⟨⟩, a⟩ ⟨⟨⟩, a'⟩
  change X.F a a' = (tensorObj unit X).F ((), a) ((), a')
  rw [tensorObj_F_apply]
  simp [unit, Kinv]

/-- The left unit constraint of weight modules: the reindexing along `Unit × a ≃ a`. -/
def leftUnitor (X : WeightModuleB q) : tensorObj unit X ≅ X :=
  isoOfEquiv (Equiv.punitProd X.ι) (fun _ => (zero_add _).symm) (tensorObj_unit_left_E X)
    (tensorObj_unit_left_F X)

/-- The matrix of `E` on `X ⊗ 1` is that of `E` on `X`, up to reindexing. -/
theorem tensorObj_unit_right_E (X : WeightModuleB q) :
    X.E.submatrix (Equiv.prodPUnit X.ι) (Equiv.prodPUnit X.ι) = (tensorObj X unit).E := by
  ext ⟨a, ⟨⟩⟩ ⟨a', ⟨⟩⟩
  change X.E a a' = (tensorObj X unit).E (a, ()) (a', ())
  rw [tensorObj_E_apply]
  simp [unit, K]

/-- The matrix of `F` on `X ⊗ 1` is that of `F` on `X`, up to reindexing. -/
theorem tensorObj_unit_right_F (X : WeightModuleB q) :
    X.F.submatrix (Equiv.prodPUnit X.ι) (Equiv.prodPUnit X.ι) = (tensorObj X unit).F := by
  ext ⟨a, ⟨⟩⟩ ⟨a', ⟨⟩⟩
  change X.F a a' = (tensorObj X unit).F (a, ()) (a', ())
  rw [tensorObj_F_apply]
  simp

/-- The right unit constraint of weight modules: the reindexing along `a × Unit ≃ a`. -/
def rightUnitor (X : WeightModuleB q) : tensorObj X unit ≅ X :=
  isoOfEquiv (Equiv.prodPUnit X.ι) (fun _ => (add_zero _).symm) (tensorObj_unit_right_E X)
    (tensorObj_unit_right_F X)

/-- The tensor product, unit and structural isomorphisms of weight modules. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (WeightModuleB q) where
  tensorObj := tensorObj
  whiskerLeft X _ _ f := tensorHom (𝟙 X) f
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := unit
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

/-- The matrix of a tensor product of morphisms is the Kronecker product. -/
@[simp]
theorem tensorHom_val {X X' Y Y' : WeightModuleB q} (f : X ⟶ X') (g : Y ⟶ Y') :
    (tensorHom f g).1 = f.1 ⊗ₖ g.1 :=
  rfl

/-- The matrix of the morphism given by a bijection of weight bases. -/
@[simp]
theorem homOfEquiv_val {X Y : WeightModuleB q} (e : X.ι ≃ Y.ι) (hwt : ∀ i, Y.wt (e i) = X.wt i)
    (hE : Y.E.submatrix e e = X.E) (hF : Y.F.submatrix e e = X.F) :
    (homOfEquiv e hwt hE hF).1 = (1 : Matrix Y.ι Y.ι k).submatrix id e :=
  rfl

/-- The matrix of the associativity constraint. -/
theorem associator_hom_val (X Y Z : WeightModuleB q) :
    (associator X Y Z).hom.1 =
      (1 : Matrix (X.ι × Y.ι × Z.ι) (X.ι × Y.ι × Z.ι) k).submatrix id
        (Equiv.prodAssoc X.ι Y.ι Z.ι) :=
  rfl

/-- The matrix of the left unit constraint. -/
theorem leftUnitor_hom_val (X : WeightModuleB q) :
    (leftUnitor X).hom.1 = (1 : Matrix X.ι X.ι k).submatrix id (Equiv.punitProd X.ι) :=
  rfl

/-- The matrix of the right unit constraint. -/
theorem rightUnitor_hom_val (X : WeightModuleB q) :
    (rightUnitor X).hom.1 = (1 : Matrix X.ι X.ι k).submatrix id (Equiv.prodPUnit X.ι) :=
  rfl

/-- The tensor product of two identity morphisms is the identity. -/
theorem tensorHom_id_id (X Y : WeightModuleB q) : tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) :=
  hom_ext Matrix.one_kronecker_one

/-- The interchange law: the tensor product of morphisms is compatible with composition. -/
theorem tensorHom_interchange {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : WeightModuleB q} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (g₁ : Y₁ ⟶ Z₁) (g₂ : Y₂ ⟶ Z₂) :
    tensorHom f₁ f₂ ≫ tensorHom g₁ g₂ = tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂) :=
  hom_ext (Matrix.mul_kronecker_mul g₁.1 f₁.1 g₂.1 f₂.1).symm

/-- The associativity constraint is natural. -/
theorem associator_hom_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : WeightModuleB q} (f₁ : X₁ ⟶ Y₁)
    (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃) :
    tensorHom (tensorHom f₁ f₂) f₃ ≫ (associator Y₁ Y₂ Y₃).hom =
      (associator X₁ X₂ X₃).hom ≫ tensorHom f₁ (tensorHom f₂ f₃) := by
  apply hom_ext
  change (associator Y₁ Y₂ Y₃).hom.1 * ((f₁.1 ⊗ₖ f₂.1) ⊗ₖ f₃.1) =
    (f₁.1 ⊗ₖ (f₂.1 ⊗ₖ f₃.1)) * (associator X₁ X₂ X₃).hom.1
  rw [associator_hom_val, associator_hom_val, submatrix_one_mul, mul_submatrix_one]
  ext ⟨a, b, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp [mul_assoc]

/-- The left unit constraint is natural. -/
theorem leftUnitor_hom_naturality {X Y : WeightModuleB q} (f : X ⟶ Y) :
    tensorHom (𝟙 unit) f ≫ (leftUnitor Y).hom = (leftUnitor X).hom ≫ f := by
  apply hom_ext
  change (leftUnitor Y).hom.1 * ((1 : Matrix Unit Unit k) ⊗ₖ f.1) = f.1 * (leftUnitor X).hom.1
  rw [leftUnitor_hom_val, leftUnitor_hom_val, submatrix_one_mul, mul_submatrix_one]
  ext a ⟨⟨⟩, a'⟩
  simp

/-- The right unit constraint is natural. -/
theorem rightUnitor_hom_naturality {X Y : WeightModuleB q} (f : X ⟶ Y) :
    tensorHom f (𝟙 unit) ≫ (rightUnitor Y).hom = (rightUnitor X).hom ≫ f := by
  apply hom_ext
  change (rightUnitor Y).hom.1 * (f.1 ⊗ₖ (1 : Matrix Unit Unit k)) =
    f.1 * (rightUnitor X).hom.1
  rw [rightUnitor_hom_val, rightUnitor_hom_val, submatrix_one_mul, mul_submatrix_one]
  ext a ⟨a', ⟨⟩⟩
  simp

/-- The pentagon identity of the associativity constraint. -/
theorem associator_pentagon (W X Y Z : WeightModuleB q) :
    tensorHom (associator W X Y).hom (𝟙 Z) ≫ (associator W (tensorObj X Y) Z).hom ≫
        tensorHom (𝟙 W) (associator X Y Z).hom =
      (associator (tensorObj W X) Y Z).hom ≫ (associator W X (tensorObj Y Z)).hom := by
  apply hom_ext
  change ((1 : Matrix W.ι W.ι k) ⊗ₖ (associator X Y Z).hom.1) *
        (associator W (tensorObj X Y) Z).hom.1 *
      ((associator W X Y).hom.1 ⊗ₖ (1 : Matrix Z.ι Z.ι k)) =
    (associator W X (tensorObj Y Z)).hom.1 * (associator (tensorObj W X) Y Z).hom.1
  rw [associator_hom_val, associator_hom_val, associator_hom_val, associator_hom_val,
    associator_hom_val, submatrix_one_kronecker_one, one_kronecker_submatrix_one,
    submatrix_one_mul_submatrix_one, submatrix_one_mul_submatrix_one,
    submatrix_one_mul_submatrix_one]
  rfl

/-- The triangle identity of the associativity and unit constraints. -/
theorem associator_triangle (X Y : WeightModuleB q) :
    (associator X unit Y).hom ≫ tensorHom (𝟙 X) (leftUnitor Y).hom =
      tensorHom (rightUnitor X).hom (𝟙 Y) := by
  apply hom_ext
  change ((1 : Matrix X.ι X.ι k) ⊗ₖ (leftUnitor Y).hom.1) * (associator X unit Y).hom.1 =
    (rightUnitor X).hom.1 ⊗ₖ (1 : Matrix Y.ι Y.ι k)
  rw [associator_hom_val, leftUnitor_hom_val, rightUnitor_hom_val,
    submatrix_one_kronecker_one, one_kronecker_submatrix_one,
    submatrix_one_mul_submatrix_one]
  rfl

/-- Weight modules of quantum `sl₂` form a monoidal category under the tensor product given by
the coproduct `Δ E = E ⊗ K + 1 ⊗ E`, `Δ F = F ⊗ 1 + K⁻¹ ⊗ F`, `Δ K = K ⊗ K`: on the tensor
product of two modules the weights add and `E`, `F` act by these Kronecker products; the unit is
the one-dimensional module of weight `0`, and the associativity and unit constraints are the
reindexings of the weight bases. -/
instance monoidalCategory : MonoidalCategory (WeightModuleB q) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := tensorHom_id_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := tensorHom_interchange)
    (associator_naturality := associator_hom_naturality)
    (leftUnitor_naturality := leftUnitor_hom_naturality)
    (rightUnitor_naturality := rightUnitor_hom_naturality)
    (pentagon := associator_pentagon)
    (triangle := associator_triangle)

/-- The tensor product of weight modules is additive in each variable. -/
instance monoidalPreadditiveB : MonoidalPreadditive (WeightModuleB q) where
  whiskerLeft_zero := hom_ext (Matrix.kronecker_zero _)
  zero_whiskerRight := hom_ext (Matrix.zero_kronecker _)
  whiskerLeft_add _ _ := hom_ext (Matrix.kronecker_add _ _ _)
  add_whiskerRight _ _ := hom_ext (Matrix.add_kronecker _ _ _)

/-- The tensor product of weight modules is linear in each variable. -/
instance monoidalLinear : MonoidalLinear k (WeightModuleB q) where
  whiskerLeft_smul _ _ _ _ _ := hom_ext (Matrix.kronecker_smul _ _ _)
  smul_whiskerRight _ _ _ _ _ := hom_ext (Matrix.smul_kronecker _ _ _)

end WeightModuleB

/-- The fundamental module `V` of quantum `sl₂`: two basis vectors `v₀`, `v₁` of weights `1` and
`-1`, with `E v₁ = v₀`, `F v₀ = v₁` and `E v₀ = F v₁ = 0`. -/
def stdModule (q : kˣ) : WeightModuleB q where
  ι := Fin 2
  wt := ![1, -1]
  E := !![0, 1; 0, 0]
  F := !![0, 0; 1, 0]
  E_wt := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  F_wt := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h ⊢
  comm := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [QuantumGroup.qInt_neg_one]

/-- A weight module of quantum `sl₂` is a summand of tensor powers of the fundamental module `V`
when its identity is a finite sum of morphisms that factor through tensor powers of `V`;
equivalently, when it is a retract of a finite direct sum of tensor powers of `V`. -/
def IsFundamentalSummand (q : kˣ) : ObjectProperty (WeightModuleB q) := fun X =>
  ∃ (J : Type) (_ : Fintype J) (a : J → ℕ)
    (i : ∀ j, X ⟶ BraidRep.tensorPow (stdModule q) (a j))
    (p : ∀ j, BraidRep.tensorPow (stdModule q) (a j) ⟶ X), ∑ j, i j ≫ p j = 𝟙 X

/-- The category generated by the fundamental module of the quantum group `U_q(sl₂)`: the full
subcategory of the weight modules that are retracts of finite direct sums of tensor powers of the
fundamental module. -/
abbrev FundamentalCat (q : kˣ) : Type (max 1 u) :=
  (IsFundamentalSummand q).FullSubcategory

end QuantumSl2
