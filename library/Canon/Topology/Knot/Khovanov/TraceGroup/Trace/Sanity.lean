/-
Tests for traces on preadditive categories.
-/
import Canon.Topology.Knot.Khovanov.TraceGroup.Trace
import Canon.Topology.Knot.Khovanov.TraceGroup.Trace.Widening.Agreement
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Basis
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.LinearAlgebra.Trace

/-!
# Tests for `CategoryTheory.Preadditive.Trace`

The examples are the trace of square matrices, on the category `Mat R` of matrices over a
commutative ring, and the extension of a trace on `C` to the matrices over `C` by summing over the
diagonal.  The entry `M ↦ M 0 0` of a `2 × 2` matrix is not the value of any trace.
-/

namespace PreadditiveTraceSanity

open CategoryTheory CategoryTheory.Preadditive

section General

variable {C : Type*} [Category C] [Preadditive C] {A : Type*} [AddCommGroup A]

/-- A trace vanishes on the zero endomorphism. -/
theorem trace_zero (τ : Trace C A) (X : C) : τ.toFun X 0 = 0 :=
  map_zero _

/-- A trace is additive on the endomorphisms of each object. -/
theorem trace_add (τ : Trace C A) (X : C) (f g : X ⟶ X) :
    τ.toFun X (f + g) = τ.toFun X f + τ.toFun X g :=
  map_add _ f g

/-- A trace vanishes on commutators of endomorphisms. -/
theorem trace_commutator (τ : Trace C A) (X : C) (f g : X ⟶ X) :
    τ.toFun X (f ≫ g - g ≫ f) = 0 := by
  rw [map_sub, τ.comp_comm f g, sub_self]

/-- A trace is invariant under conjugation by an isomorphism. -/
theorem trace_conj (τ : Trace C A) {X Y : C} (e : X ≅ Y) (f : X ⟶ X) :
    τ.toFun Y (e.inv ≫ f ≫ e.hom) = τ.toFun X f := by
  rw [τ.comp_comm e.inv (f ≫ e.hom), Category.assoc, e.hom_inv_id, Category.comp_id]

/-- Isomorphic objects have the same dimension: a trace takes the same value on their
identities. -/
theorem trace_id_eq_of_iso (τ : Trace C A) {X Y : C} (e : X ≅ Y) :
    τ.toFun X (𝟙 X) = τ.toFun Y (𝟙 Y) := by
  rw [← e.hom_inv_id, τ.comp_comm e.hom e.inv, e.inv_hom_id]

/-- The trace of an idempotent that factors as a retraction after a section is the dimension of
the retract. -/
theorem trace_retract (τ : Trace C A) {X Y : C} (s : Y ⟶ X) (r : X ⟶ Y) (h : s ≫ r = 𝟙 Y) :
    τ.toFun X (r ≫ s) = τ.toFun Y (𝟙 Y) := by
  rw [τ.comp_comm r s, h]

/-- Two traces with the same values are equal. -/
theorem trace_ext (τ σ : Trace C A) (h : ∀ (X : C) (f : X ⟶ X), τ.toFun X f = σ.toFun X f) :
    τ = σ := by
  cases τ
  cases σ
  congr
  funext X
  exact AddMonoidHom.ext (h X)

/-- A trace followed by an additive map is a trace. -/
def postcomp {B : Type*} [AddCommGroup B] (τ : Trace C A) (φ : A →+ B) : Trace C B where
  toFun X := φ.comp (τ.toFun X)
  comp_comm f g := congrArg φ (τ.comp_comm f g)

/-- A trace restricts along an additive functor. -/
def precomp {D : Type*} [Category D] [Preadditive D] (τ : Trace C A) (F : D ⥤ C)
    [F.Additive] : Trace D A where
  toFun X := (τ.toFun (F.obj X)).comp F.mapAddHom
  comp_comm f g := by
    simp only [AddMonoidHom.comp_apply, Functor.mapAddHom_apply, Functor.map_comp]
    exact τ.comp_comm _ _

end General

section Matrices

/-- The trace of square matrices over a commutative ring `R`, as a trace on the category `Mat R`
whose objects are the finite types and whose morphisms are the matrices. -/
noncomputable def matTrace (R : Type) [CommRing R] : Trace (Mat R) R where
  toFun X := letI : Fintype X := FintypeCat.fintype (X := X); Matrix.traceAddMonoidHom X R
  comp_comm {X Y} f g := by
    let _ : Fintype X := FintypeCat.fintype (X := X)
    let _ : Fintype Y := FintypeCat.fintype (X := Y)
    exact Matrix.trace_mul_comm (show Matrix X Y R from f) (show Matrix Y X R from g)

/-- The object of `Mat ℤ` with `n` points. -/
abbrev pt (n : ℕ) : Mat ℤ := FintypeCat.of (Fin n)

/-- A sum over the points of `pt n`, with the instance that `Mat ℤ` uses, is the sum over
`Fin n`. -/
theorem sum_pt (n : ℕ) (f : Fin n → ℤ) :
    @Finset.sum (Fin n) ℤ _ (@Finset.univ _ (FintypeCat.fintype (X := pt n))) f =
      ∑ j : Fin n, f j := by
  congr 1
  convert rfl

/-- The value of the matrix trace is the sum of the diagonal entries. -/
theorem matTrace_apply (n : ℕ) (M : pt n ⟶ pt n) :
    (matTrace ℤ).toFun (pt n) M = ∑ i : Fin n, M i i :=
  sum_pt n _

/-- Composition in `Mat ℤ` is the product of matrices, in the order of the arrows. -/
theorem comp_pt {l m n : ℕ} (f : pt l ⟶ pt m) (g : pt m ⟶ pt n) (i : Fin l) (k : Fin n) :
    (f ≫ g) i k = ∑ j : Fin m, f i j * g j k :=
  sum_pt m _

/-- The dimension of the object with `n` points, for the matrix trace, is `n`. -/
theorem matTrace_id (n : ℕ) : (matTrace ℤ).toFun (pt n) (𝟙 (pt n)) = n := by
  rw [matTrace_apply]
  simp

/-- The matrix trace of `!![1, 2; 3, 4]` is `5`. -/
theorem matTrace_example :
    (matTrace ℤ).toFun (pt 2) (Matrix.of ![![1, 2], ![3, 4]] : Matrix (Fin 2) (Fin 2) ℤ) = 5 := by
  rw [matTrace_apply]
  simp [Fin.sum_univ_two]

/-- The matrix unit `E 0 0` of size two, as an endomorphism in `Mat ℤ`. -/
abbrev e00 : pt 2 ⟶ pt 2 := (Matrix.of ![![1, 0], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℤ)

/-- The column `(1, 0)`, a morphism from two points to one in `Mat ℤ`. -/
abbrev col : pt 2 ⟶ pt 1 := (Matrix.of ![![1], ![0]] : Matrix (Fin 2) (Fin 1) ℤ)

/-- The row `(1, 0)`, a morphism from one point to two in `Mat ℤ`. -/
abbrev row : pt 1 ⟶ pt 2 := (Matrix.of ![![1, 0]] : Matrix (Fin 1) (Fin 2) ℤ)

/-- The column times the row is the matrix unit `E 0 0`. -/
theorem col_comp_row : col ≫ row = e00 := by
  ext i j
  rw [comp_pt]
  fin_cases i <;> fin_cases j <;> simp

/-- The row times the column is the identity of the one-point object. -/
theorem row_comp_col : row ≫ col = 𝟙 (pt 1) := by
  ext i j
  rw [comp_pt]
  fin_cases i; fin_cases j
  simp [Fin.sum_univ_two]

/-- Every trace on the integer matrices gives the rank one idempotent `E 0 0` of size two the
value that it gives the identity matrix of size one: a trace compares endomorphisms of
different objects. -/
theorem trace_e00 {A : Type*} [AddCommGroup A] (τ : Trace (Mat ℤ) A) :
    τ.toFun (pt 2) e00 = τ.toFun (pt 1) (𝟙 (pt 1)) := by
  rw [← col_comp_row, τ.comp_comm col row, row_comp_col]

/-- There is a trace on the integer matrices with the value `1` on the identity matrix of size
one. -/
theorem exists_trace_id_eq_one :
    ∃ τ : Trace (Mat ℤ) ℤ, τ.toFun (pt 1) (𝟙 (pt 1)) = 1 :=
  ⟨matTrace ℤ, by simpa using matTrace_id 1⟩

/-- The matrix unit `E 0 1` of size two, as an endomorphism in `Mat ℤ`. -/
abbrev e01 : pt 2 ⟶ pt 2 := (Matrix.of ![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℤ)

/-- The matrix unit `E 1 0` of size two, as an endomorphism in `Mat ℤ`. -/
abbrev e10 : pt 2 ⟶ pt 2 := (Matrix.of ![![0, 0], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℤ)

/-- No trace on the integer matrices has the upper left entry as its value on the matrices of
size two: `E 0 1 * E 1 0` has the entry `1` there and `E 1 0 * E 0 1` has `0`. -/
theorem not_exists_trace_entry :
    ¬ ∃ τ : Trace (Mat ℤ) ℤ, ∀ M : pt 2 ⟶ pt 2, τ.toFun (pt 2) M = M 0 0 := by
  rintro ⟨τ, h⟩
  have h1 := τ.comp_comm e01 e10
  rw [h, h, comp_pt, comp_pt] at h1
  simp [Fin.sum_univ_two] at h1

end Matrices

section VectorSpaces

/-- The trace of endomorphisms of finite-dimensional vector spaces over a field `F`, as a trace on
the category of these spaces with values in `F`. -/
noncomputable def fgTrace (F : Type) [Field F] : Trace (FGModuleCat F) F where
  toFun V :=
    { toFun := fun f => LinearMap.trace F V f.hom.hom
      map_zero' := by
        have h : (0 : V ⟶ V).hom.hom = 0 := rfl
        rw [h, map_zero]
      map_add' := fun f g => by
        have h : (f + g).hom.hom = f.hom.hom + g.hom.hom := rfl
        rw [h, map_add] }
  comp_comm {V W} f g := by
    have h1 : (f ≫ g).hom.hom = g.hom.hom ∘ₗ f.hom.hom := rfl
    have h2 : (g ≫ f).hom.hom = f.hom.hom ∘ₗ g.hom.hom := rfl
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, h1, h2]
    exact LinearMap.trace_comp_comm' f.hom.hom g.hom.hom

/-- The value of the trace on vector spaces is the trace of the linear map. -/
theorem fgTrace_apply (F : Type) [Field F] (V : FGModuleCat F) (f : V ⟶ V) :
    (fgTrace F).toFun V f = LinearMap.trace F V f.hom.hom :=
  rfl

/-- The dimension of a vector space, for the trace on vector spaces, is its dimension read in the
field. -/
theorem fgTrace_id (F : Type) [Field F] (V : FGModuleCat F) :
    (fgTrace F).toFun V (𝟙 V) = (Module.finrank F V : F) := by
  rw [fgTrace_apply]
  exact LinearMap.trace_one F V

end VectorSpaces

section MatrixExtension

variable {C : Type*} [Category C] [Preadditive C] {A : Type*} [AddCommGroup A]

/-- The extension of a trace on `C` to the category `Mat_ C` of matrices over `C`: the sum of the
traces of the diagonal entries. -/
def matExtension (τ : Trace C A) : Trace (Mat_ C) A where
  toFun M :=
    { toFun := fun f => ∑ i, τ.toFun (M.X i) (f i i)
      map_zero' := Finset.sum_eq_zero fun i _ => map_zero _
      map_add' := fun f g => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => map_add _ _ _ }
  comp_comm {M N} f g := by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Mat_.comp_apply, map_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => τ.comp_comm _ _

/-- The extension to matrices restricts to the given trace on the one by one matrices. -/
theorem mat_embedding (τ : Trace C A) (X : C) (f : X ⟶ X) :
    (matExtension τ).toFun ((Mat_.embedding C).obj X) ((Mat_.embedding C).map f) = τ.toFun X f :=
  (Fintype.sum_unique fun i : PUnit =>
    τ.toFun (((Mat_.embedding C).obj X).X i) ((Mat_.embedding C).map f i i) :)

end MatrixExtension

section DirectSum

variable {C : Type*} [Category C] [Preadditive C] {A : Type*} [AddCommGroup A] [DecidableEq C]

open DirectSum

/-- The additive map on `⊕_X End(X)` that a trace induces satisfies the trace relation. -/
theorem directSum_comp_comm (t : Trace C A) {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    DirectSum.toAddMonoid t.toFun (DirectSum.of (fun X : C => X ⟶ X) X (f ≫ g)) =
      DirectSum.toAddMonoid t.toFun (DirectSum.of (fun X : C => X ⟶ X) Y (g ≫ f)) :=
  Trace.toAddMonoid_comp_comm t f g

/-- An additive map on `⊕_X End(X)` that satisfies the trace relation is induced by exactly one
trace: the traces are the additive maps on the direct sum of all endomorphism groups with
`τ (F ≫ G) = τ (G ≫ F)`. -/
theorem existsUnique_trace_of_directSum (τ : (⨁ X : C, X ⟶ X) →+ A)
    (hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X),
      τ (DirectSum.of (fun X : C => X ⟶ X) X (f ≫ g)) =
        τ (DirectSum.of (fun X : C => X ⟶ X) Y (g ≫ f))) :
    ∃! t : Trace C A, DirectSum.toAddMonoid t.toFun = τ :=
  Trace.existsUnique_toAddMonoid_eq τ hτ

end DirectSum

end PreadditiveTraceSanity
