import Canon.Published3.Category.SplitK0Map
import Canon.KTheory.Shift
import Canon.KTheory.SplitK0.Sanity
import Canon.Lemmas.KTheory.GradedVectorSpace
import Canon.Lemmas.KTheory.Shift
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Tests for the functoriality of the split Grothendieck group

* The homomorphism of an additive functor `F` is the only one with `[X] ↦ [F X]`; it respects
  identities, composites and natural isomorphisms.
* Finite-dimensional rational vector spaces: the tensor product with `W` acts by the dimension of
  `W`, and the inclusion in the category of all vector spaces induces the zero homomorphism.
* The automorphism of a self-equivalence: inverse and composite.
* The shift by `n` induces the multiplication by `T ^ n`, for the module structure over the Laurent
  polynomials; on graded vector spaces the shift by `1` moves a line from degree `0` to degree `1`.
-/

namespace Published3.SplitK0Map

open CategoryTheory CategoryTheory.Limits MonoidalCategory KTheory KTheory.SplitK0
open GradedModule GradedModuleCatB LaurentPolynomial

universe v v' v'' u u' u''

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
  hasFiniteBiproducts_fgModuleCat

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
variable {E : Type u''} [Category.{v''} E] [Preadditive E] [HasFiniteBiproducts E]

/-- Property. The induced homomorphism sends the class of `X` to the class of `F X`. -/
theorem splitK0Map_of (F : C ⥤ D) [F.Additive] (X : C) : splitK0Map F (of X) = of (F.obj X) :=
  map_of F X

/-- Property. It is the only homomorphism that does so. -/
theorem eq_splitK0Map (F : C ⥤ D) [F.Additive] (g : SplitK0 C →+ SplitK0 D)
    (hg : ∀ X : C, g (of X) = of (F.obj X)) : g = splitK0Map F :=
  hom_ext fun X => (hg X).trans (splitK0Map_of F X).symm

/-- Property. The identity functor induces the identity. -/
theorem splitK0Map_id (x : SplitK0 C) : splitK0Map (𝟭 C) x = x :=
  DFunLike.congr_fun map_id x

/-- Property. A composite of additive functors induces the composite of the homomorphisms. -/
theorem splitK0Map_comp (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive] (x : SplitK0 C) :
    splitK0Map (F ⋙ G) x = splitK0Map G (splitK0Map F x) :=
  DFunLike.congr_fun (map_comp F G) x

/-- Property. Naturally isomorphic additive functors induce the same homomorphism. -/
theorem splitK0Map_congr {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G) :
    splitK0Map F = splitK0Map G :=
  map_congr e

/-- Property. The automorphism of a self-equivalence `e` sends the class of `X` to the class of
`e X`. -/
theorem splitK0Aut_of (e : C ≌ C) [e.functor.Additive] (X : C) :
    splitK0Aut e (of X) = of (e.functor.obj X) :=
  map_of e.functor X

/-- Property. The inverse of the automorphism sends the class of `X` to the class of `e⁻¹ X`. -/
theorem splitK0Aut_symm_of (e : C ≌ C) [e.functor.Additive] (X : C) :
    (splitK0Aut e).symm (of X) = of (e.inverse.obj X) :=
  map_of e.inverse X

/-- Property. The identity induces the identity. -/
theorem splitK0Aut_refl [(CategoryTheory.Equivalence.refl (C := C)).functor.Additive]
    (x : SplitK0 C) : splitK0Aut (CategoryTheory.Equivalence.refl (C := C)) x = x :=
  splitK0Map_id x

/-- Property. A composite of self-equivalences induces the composite of the automorphisms. -/
theorem splitK0Aut_trans (e f : C ≌ C) [e.functor.Additive] [f.functor.Additive]
    [(e.trans f).functor.Additive] (x : SplitK0 C) :
    splitK0Aut (e.trans f) x = splitK0Aut f (splitK0Aut e x) :=
  splitK0Map_comp e.functor f.functor x

end General

section VectorSpaces

/-- Value. On finite-dimensional rational vector spaces the functor `W ⊗ -` induces the
multiplication by the dimension of `W`. -/
theorem splitK0Map_tensorLeft (W : FGModuleCat.{0} ℚ) (x : SplitK0 (FGModuleCat.{0} ℚ)) :
    splitK0Map (tensorLeft W) x = Module.finrank ℚ W • x := by
  obtain ⟨e, he⟩ := SplitK0.Sanity.exists_equiv_int_fgModuleCat
  have h : splitK0Map (tensorLeft W) = Module.finrank ℚ W • AddMonoidHom.id _ :=
    hom_ext fun V => e.injective (by
      rw [splitK0Map_of, AddMonoidHom.smul_apply, AddMonoidHom.id_apply, map_nsmul, he, he,
        nsmul_eq_mul, ← Nat.cast_mul]
      exact congrArg Nat.cast (Module.finrank_tensorProduct (R := ℚ) (M := W) (M' := V)))
  rw [h]
  rfl

/-- Value. The inclusion of the finite-dimensional rational vector spaces in the category of all
rational vector spaces induces the zero homomorphism, although the class of the line is not zero. -/
theorem splitK0Map_forget (x : SplitK0 (FGModuleCat.{0} ℚ)) :
    splitK0Map (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)) x = 0 :=
  SplitK0.Sanity.eq_zero_moduleCat _

end VectorSpaces

section Graded

/-- The equivalence of a category with itself given by a shift is additive. -/
theorem additive_shiftEquiv (C : Type u) [Category.{v} C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] (n : ℤ) : (shiftEquiv C n).functor.Additive :=
  inferInstanceAs (shiftFunctor C n).Additive

attribute [local instance] additive_shiftEquiv

/-- Value. In an additive category with shift the equivalence `⟦n⟧` induces the multiplication by
the monomial `T ^ n`, for the module structure of the split Grothendieck group over the Laurent
polynomials. -/
theorem splitK0Aut_shift {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] (n : ℤ) (x : SplitK0 C) :
    splitK0Aut (shiftEquiv C n) x = (T n : LaurentPolynomial ℤ) • x := by
  have h : (splitK0Aut (shiftEquiv C n) : SplitK0 C →+ SplitK0 C) = laurentAction C (T n) :=
    hom_ext fun X => (splitK0Aut_of _ X).trans (by rw [laurentAction_T]; exact (map_of _ X).symm)
  exact DFunLike.congr_fun h x

/-- Value. On finite-dimensional graded rational vector spaces the shift by `1` moves the class of
the line placed in degree `0` to a class of dimension `1` in degree `1`. -/
theorem degRank_splitK0Aut_shift :
    degRank ℚ 1 (splitK0Aut (shiftEquiv (isFGProjective (trivialGrading ℚ)).FullSubcategory (1 : ℤ))
      (of ⟨concentrated (K := ℚ) ℚ 0, isFGProjective_concentrated ℚ 0⟩)) = 1 := by
  rw [splitK0Aut_of]
  refine (degRank_of_shift ℚ 1 1 _).trans ?_
  rw [sub_self, degRank_of]
  exact (congrArg Nat.cast (degFinrank_concentrated_self ℚ 0)).trans (by
    rw [Module.finrank_self, Nat.cast_one])

end Graded

end Published3.SplitK0Map
