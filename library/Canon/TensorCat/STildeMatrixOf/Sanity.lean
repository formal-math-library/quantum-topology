import Canon.TensorCat.STildeMatrixOf
import Canon.TensorCat.Nondegenerate.Sanity
import Canon.Lemmas.TensorCat.VecG.STilde
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# Tests for the matrix `S̃` formed with given isomorphisms to the double duals

Throughout, `k` is an algebraically closed field and the categories are braided fusion
categories over `k`.

* The matrix does not depend on the isomorphisms `ψ`; it is the matrix `TensorCat.sTildeMatrix`
  of the category, and its entry at the classes of two simple objects is the number `s̃` of
  these objects, whichever representatives the classes have.
* The row and the column of the unit object consist of ones; entries at centralizing pairs are
  `1`; in a symmetric category, such as finite-dimensional vector spaces, all entries are `1`.
* The category is non-degenerate exactly when the matrix is, and in a pre-modular category the
  matrix is the normalised S-matrix.
* Graded vector spaces of a finite abelian group with the braiding of an abelian 3-cocycle
  `(ω, c)`: `s̃_{g,h} = c(g,h) c(h,g)`. For the semion category the matrix is
  `!![1, 1; 1, -1]`, which is non-degenerate; for super vector spaces the matrix is degenerate.
-/

namespace TensorCat

namespace STildeMatrixOfSanity

open CategoryTheory MonoidalCategory groupCohomology NondegenerateSanity

universe w v u

section Independence

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C] [RightRigidCategory C]

/-- The matrix formed with any isomorphisms `ψ` is the matrix `S̃` of the category. -/
theorem sTildeMatrixOf_eq_sTildeMatrix (ψ : ∀ X : C, X ≅ ((Xᘁ : C)ᘁ : C)) :
    sTildeMatrixOf k C ψ = sTildeMatrix k C := by
  ext a b
  exact (sTildeMatrix_apply_eq_and_ne_zero k a b (ψ a.out) (ψ b.out)).1.symm

/-- **Independence of `ψ`**: two families of isomorphisms with the double duals give the same
matrix. -/
theorem sTildeMatrixOf_eq_of_iso (ψ ψ' : ∀ X : C, X ≅ ((Xᘁ : C)ᘁ : C)) :
    sTildeMatrixOf k C ψ = sTildeMatrixOf k C ψ' := by
  rw [sTildeMatrixOf_eq_sTildeMatrix, sTildeMatrixOf_eq_sTildeMatrix]

/-- The isomorphisms may be those of the Drinfeld morphisms `u_X : X ⟶ X^**` of the braiding,
which are natural in `X`. -/
theorem sTildeMatrixOf_drinfeldMorphism (ψ : ∀ X : C, X ≅ ((Xᘁ : C)ᘁ : C)) :
    sTildeMatrixOf k C ψ = sTildeMatrixOf k C fun X => asIso (drinfeldMorphism X) :=
  sTildeMatrixOf_eq_of_iso k ψ _

/-- **Independence of the representatives**: the entry at the classes of simple objects `X`
and `Y` is the number `s̃_{X,Y}` formed with `X` and `Y` themselves and with any isomorphisms
of these two objects with their double duals. -/
theorem sTildeMatrixOf_mk (ψ : ∀ X : C, X ≅ ((Xᘁ : C)ᘁ : C)) {X Y : C} [Simple X] [Simple Y]
    (ψX : X ≅ ((Xᘁ : C)ᘁ : C)) (ψY : Y ≅ ((Yᘁ : C)ᘁ : C)) :
    sTildeMatrixOf k C ψ (SimpleClass.mk X) (SimpleClass.mk Y) = sTildeOf k ψX ψY := by
  rw [sTildeMatrixOf_eq_sTildeMatrix, sTildeMatrix_mk_eq_sTildeOf]

/-- The two dimensions in the denominator of an entry are not zero, and the three traces are
scalars: no default value enters the matrix. -/
theorem sTildeMatrixOf_dim_ne_zero (ψ : ∀ X : C, X ≅ ((Xᘁ : C)ᘁ : C)) (a b : SimpleClass C) :
    (∀ f : End (𝟙_ C), endScalar k f • 𝟙 (𝟙_ C) = f) ∧
      endScalar k (rightQuantumTrace (ψ a.out).inv) ≠ 0 ∧
      endScalar k (quantumTraceB (ψ b.out).hom) ≠ 0 :=
  (sTildeMatrix_apply_eq_and_ne_zero k a b (ψ a.out) (ψ b.out)).2

end Independence

section Values

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C] [RightRigidCategory C]

/-- The entry at two classes whose representatives centralize each other, that is, whose
double braiding is the identity, is `1`. -/
theorem sTildeMatrixOf_apply_eq_one_of_centralize (ψ : ∀ X : C, X ≅ ((Xᘁ : C)ᘁ : C))
    (a b : SimpleClass C) (h : Centralize a.out b.out) : sTildeMatrixOf k C ψ a b = 1 := by
  rw [sTildeMatrixOf_eq_sTildeMatrix]
  exact sTildeMatrix_apply_eq_one_of_centralize k a b h

/-- The column of the class of the unit object consists of ones. -/
theorem sTildeMatrixOf_apply_unit_right (ψ : ∀ X : C, X ≅ ((Xᘁ : C)ᘁ : C))
    (a b : SimpleClass C) (e : b.out ≅ 𝟙_ C) : sTildeMatrixOf k C ψ a b = 1 := by
  rw [sTildeMatrixOf_eq_sTildeMatrix]
  exact sTildeMatrix_apply_unit_right k a b e

/-- The row of the class of the unit object consists of ones. -/
theorem sTildeMatrixOf_apply_unit_left (ψ : ∀ X : C, X ≅ ((Xᘁ : C)ᘁ : C))
    (a b : SimpleClass C) (e : a.out ≅ 𝟙_ C) : sTildeMatrixOf k C ψ a b = 1 := by
  rw [sTildeMatrixOf_eq_sTildeMatrix]
  exact sTildeMatrix_apply_unit_left k a b e

/-- **The category is non-degenerate exactly when the matrix is**, whatever the isomorphisms
`ψ` are. -/
theorem isNondegenerate_iff_nondegenerate_sTildeMatrixOf [Finite (SimpleClass C)]
    (ψ : ∀ X : C, X ≅ ((Xᘁ : C)ᘁ : C)) :
    IsNondegenerate k C ↔ (sTildeMatrixOf k C ψ).Nondegenerate := by
  rw [sTildeMatrixOf_eq_sTildeMatrix]
  exact isNondegenerate_iff_nondegenerate_sTildeWith k ‹RightRigidCategory C›

/-- **The normalised S-matrix**: in a pre-modular category, with ribbon structure `θ`,
`s_{X,Y} = d(X) s̃_{X,Y} d(Y)`. -/
theorem sMatrix_eq_sTildeMatrixOf_mul (ψ : ∀ X : C, X ≅ ((Xᘁ : C)ᘁ : C)) (θ : 𝟭 C ≅ 𝟭 C)
    (hθ : IsRibbon θ) (a b : SimpleClass C) :
    sMatrix k θ a b =
      ribbonScalarDim k θ a.out * sTildeMatrixOf k C ψ a b * ribbonScalarDim k θ b.out := by
  rw [sTildeMatrixOf_eq_sTildeMatrix]
  exact (sMatrix_eq_sTildeMatrix_mul k θ hθ a b).1

end Values

section Symmetric

/-- In a symmetric fusion category all entries are `1`. -/
theorem sTildeMatrixOf_apply_of_symmetric (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [SymmetricCategory C]
    [RightRigidCategory C] [IsFusion k C] (ψ : ∀ X : C, X ≅ ((Xᘁ : C)ᘁ : C))
    (a b : SimpleClass C) : sTildeMatrixOf k C ψ a b = 1 := by
  rw [sTildeMatrixOf_eq_sTildeMatrix]
  exact sTildeMatrix_apply_of_symmetric k a b

/-- **Example**: for finite-dimensional vector spaces over an algebraically closed field, with
the symmetric braiding, every entry of the matrix is `1`, for every `ψ`. -/
theorem sTildeMatrixOf_fgModuleCat (k : Type u) [Field k] [IsAlgClosed k]
    (ψ : ∀ X : FGModuleCat.{u} k, X ≅ ((Xᘁ : FGModuleCat.{u} k)ᘁ : FGModuleCat.{u} k))
    (a b : SimpleClass (FGModuleCat.{u} k)) : sTildeMatrixOf k (FGModuleCat.{u} k) ψ a b = 1 := by
  have hF : IsFusion k (FGModuleCat.{u} k) := fgModuleCat_isFusion
  exact sTildeMatrixOf_apply_of_symmetric k ψ a b

end Symmetric

section GradedVectorSpaces

open VecG

variable {k : Type u} [Field k] [IsAlgClosed k] {G : Type v} [CommGroup G] [Finite G]
  (ζ : mulAbelianCocycles₃ G kˣ)

/-- **Graded vector spaces**: for the braiding of an abelian 3-cocycle `(ω, c)` the entry at the
classes of the one-dimensional objects of degrees `g` and `h` is the double braiding scalar
`c(g,h) c(h,g)`, for every `ψ`. -/
theorem sTildeMatrixOf_vecG
    (ψ : ∀ X : VecG k (mulAbelianCocycles₃.toCocycle ζ),
      X ≅ ((Xᘁ : VecG k (mulAbelianCocycles₃.toCocycle ζ))ᘁ)) (g h : G) :
    sTildeMatrixOf k (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ψ
        (SimpleClass.mk (single k (mulAbelianCocycles₃.toCocycle ζ) g))
        (SimpleClass.mk (single k (mulAbelianCocycles₃.toCocycle ζ) h)) =
      (ζ.1.2 g h : k) * (ζ.1.2 h g : k) := by
  rw [sTildeMatrixOf_eq_sTildeMatrix, sTildeMatrix_vecG]

/-- The matrix of graded vector spaces is symmetric. -/
theorem sTildeMatrixOf_vecG_symm
    (ψ : ∀ X : VecG k (mulAbelianCocycles₃.toCocycle ζ),
      X ≅ ((Xᘁ : VecG k (mulAbelianCocycles₃.toCocycle ζ))ᘁ)) (g h : G) :
    sTildeMatrixOf k (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ψ
        (SimpleClass.mk (single k (mulAbelianCocycles₃.toCocycle ζ) g))
        (SimpleClass.mk (single k (mulAbelianCocycles₃.toCocycle ζ) h)) =
      sTildeMatrixOf k (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ψ
        (SimpleClass.mk (single k (mulAbelianCocycles₃.toCocycle ζ) h))
        (SimpleClass.mk (single k (mulAbelianCocycles₃.toCocycle ζ) g)) := by
  rw [sTildeMatrixOf_vecG, sTildeMatrixOf_vecG, mul_comm]

end GradedVectorSpaces

section Semion

open VecG

/-- The semion category: graded vector spaces of the group of order two with the cyclic
abelian 3-cocycle of the fourth root of unity `i`. -/
abbrev Semion : Type 1 :=
  VecG ℂ (mulAbelianCocycles₃.toCocycle semionCyclic)

/-- The simple object of the semion category of degree `a`. -/
noncomputable abbrev semionObj (a : Multiplicative (ZMod 2)) : Semion :=
  single ℂ (mulAbelianCocycles₃.toCocycle semionCyclic) a

/-- The generator of the group of order two. -/
abbrev gen : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd 1

/-- **Value**: in the semion category the entry at the non-trivial simple object with itself is
`-1`, for every `ψ`. -/
theorem sTildeMatrixOf_semion_gen_gen (ψ : ∀ X : Semion, X ≅ ((Xᘁ : Semion)ᘁ : Semion)) :
    sTildeMatrixOf ℂ Semion ψ (SimpleClass.mk (semionObj gen)) (SimpleClass.mk (semionObj gen)) =
      -1 := by
  rw [sTildeMatrixOf_vecG, semionCyclic_braid_generator]

/-- **Value**: in the semion category the entry at the non-trivial simple object and the unit
object is `1`, for every `ψ`. -/
theorem sTildeMatrixOf_semion_gen_one (ψ : ∀ X : Semion, X ≅ ((Xᘁ : Semion)ᘁ : Semion)) :
    sTildeMatrixOf ℂ Semion ψ (SimpleClass.mk (semionObj gen)) (SimpleClass.mk (semionObj 1)) =
      1 := by
  rw [sTildeMatrixOf_vecG, (semionCyclic_braid_one gen).1, (semionCyclic_braid_one gen).2, mul_one]

/-- **Value**: in the semion category the entry at the unit object and the non-trivial simple
object is `1`, for every `ψ`. -/
theorem sTildeMatrixOf_semion_one_gen (ψ : ∀ X : Semion, X ≅ ((Xᘁ : Semion)ᘁ : Semion)) :
    sTildeMatrixOf ℂ Semion ψ (SimpleClass.mk (semionObj 1)) (SimpleClass.mk (semionObj gen)) =
      1 := by
  rw [sTildeMatrixOf_vecG, (semionCyclic_braid_one gen).1, (semionCyclic_braid_one gen).2, mul_one]

/-- **Example**: the matrix of the semion category is non-degenerate, for every `ψ`. -/
theorem nondegenerate_sTildeMatrixOf_semion
    (ψ : ∀ X : Semion, X ≅ ((Xᘁ : Semion)ᘁ : Semion)) :
    (sTildeMatrixOf ℂ Semion ψ).Nondegenerate := by
  rw [← isNondegenerate_iff_nondegenerate_sTildeMatrixOf]
  obtain ⟨_, h⟩ := isNondegenerate_semion
  exact h

/-- **Value**: in the semion category the entry at the unit object with itself is `1`. -/
theorem sTildeMatrixOf_semion_one_one (ψ : ∀ X : Semion, X ≅ ((Xᘁ : Semion)ᘁ : Semion)) :
    sTildeMatrixOf ℂ Semion ψ (SimpleClass.mk (semionObj 1)) (SimpleClass.mk (semionObj 1)) =
      1 := by
  rw [sTildeMatrixOf_vecG, (semionCyclic_braid_one 1).1, mul_one]

/-- **A degenerate matrix**: with the square root of unity `-1` in place of `i`, that is, for
super vector spaces as graded vector spaces, all entries of the matrix are `1` and the matrix is
degenerate, for every `ψ`. -/
theorem not_nondegenerate_sTildeMatrixOf_fermion :
    ∃ h : (-1 : ℂˣ) ^ (2 * 2) = 1,
      ∀ ψ : ∀ X : VecG ℂ (mulAbelianCocycles₃.toCocycle
          (mulAbelianCocycles₃.cyclic (n := 2) (-1 : ℂˣ) h h)),
        X ≅ ((Xᘁ : VecG ℂ (mulAbelianCocycles₃.toCocycle
          (mulAbelianCocycles₃.cyclic (n := 2) (-1 : ℂˣ) h h)))ᘁ),
      ¬ (sTildeMatrixOf ℂ _ ψ).Nondegenerate := by
  obtain ⟨h, hn⟩ := not_isNondegenerate_fermion
  exact ⟨h, fun ψ hψ => hn ((isNondegenerate_iff_nondegenerate_sTildeMatrixOf ℂ ψ).2 hψ)⟩

end Semion

end STildeMatrixOfSanity

end TensorCat
