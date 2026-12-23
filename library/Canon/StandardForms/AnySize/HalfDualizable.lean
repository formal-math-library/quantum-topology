import Canon.HigherCat.Core
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.HoMonoidal
import Canon.HigherCat.Truncation
import Canon.Lemmas.CobordismProgram.TruncationMonoidal
import Canon.StandardForms.AnySize.RightAdjointArrow
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Half dualizable objects of a symmetric monoidal (∞,2)-category of any universe

Let `C` be a symmetric monoidal complete 2-fold Segal space, in any universe, and `x` an object with
a dual `y`, evaluation `ev : x ⊗ y ⟶ 1` and coevaluation `coev`.  The object is half dualizable when
`ev` has a right adjoint `(S ⊗ 1) ∘ coev` for an automorphism `S` of `x`.  For small `C` these are
the half dualizable objects of `CobordismProgram.IsHalfDualizable`.

## Main definitions

* `StandardForms.AnySize.IsHalfDualizable hC x`: the object `x` is half dualizable.
* `StandardForms.AnySize.halfDualizableCore hC`: the part of the space of objects on them.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismProgram (isSymmetricMonoidal_truncationOne)

namespace StandardForms.AnySize

noncomputable section

/-- An object as an object of the truncation. -/
def toTruncObj {X : NUpleSimplicialSpace.{w} 2} (x : X.Obj) : ((truncation 1 1).obj X).Obj :=
  (X.map (toZero ((appendZeroFunctor 1 1).obj (zeroIndex 1))).op).app (op ⦋0⦌) x

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2}

/-- An object `x` of a symmetric monoidal (∞,2)-category `C` of any universe, that is, of a
symmetric monoidal complete 2-fold Segal space, is half dualizable when it is dualizable and its
evaluation `x ⊗ y ⟶ 1` has a right adjoint `(S ⊗ 1) ∘ coev` for an automorphism `S` of `x`: every
map `1 ⟶ x ⊗ y` has this form for exactly one endomorphism `S`.  The duality is in the symmetric
monoidal homotopy category, where by completeness two 1-morphisms agree exactly when an invertible
2-morphism relates them.  The counit runs as the disc does from the circle to the empty 1-manifold.
The monoidal structure of the homotopy category is chosen up to braided monoidal isomorphism; the
condition reads the same in every such.

See more: lurie-classification-tft-cobordism-hypothesis p.93
See more: lurie-classification-tft-cobordism-hypothesis p.94
See more: lurie-classification-tft-cobordism-hypothesis p.92
Convention: a plain auxiliary predicate, the framed hypothesis of the noncompact theorem: dualizable, evR = (S ⊗ 1) ∘ coev as on p.93 with S invertible, no left adjoint asked; by completeness 1-morphisms are taken up to invertible 2-morphisms; Definition 4.2.6 is the oriented case, with S = 1. -/
def IsHalfDualizable (hC : IsSymmetricMonoidalComplete C) (x : (C.obj (1 : ℕ)).Obj) : Prop :=
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).1
  let _ := (hoSymmMonoidal (isSymmetricMonoidal_truncationOne hC.1)).2
  let x' : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ)) := hoCat.mk (toTruncObj x)
  ∃ (y : hoCat ((C ⋙ truncation 1 1).obj (1 : ℕ))) (p : ExactPairing x' y) (S : x' ≅ x'),
    IsRightAdjointHom (C.obj (1 : ℕ)) ((β_ x' y).hom ≫ p.evaluation')
      (p.coevaluation' ≫ S.hom ▷ y)

/-- The space of half dualizable objects of a symmetric monoidal (∞,2)-category `C` of any
universe, that is, of a symmetric monoidal complete 2-fold Segal space: the simplices of the space
of objects of `C⟨1⟩` all of whose vertices are half dualizable.  It is the union of the path
components of half dualizable objects in the space of objects.

See more: lurie-classification-tft-cobordism-hypothesis p.94
See more: lurie-classification-tft-cobordism-hypothesis p.93
Convention: (2) of Theorem 4.2.11 in framed form, where the data are properties of the object; the space of objects is the level (0, 0) of C⟨1⟩, by completeness the ∞-groupoid of objects and equivalences; the union of components is written as the full simplicial subset on the half dualizable vertices. -/
def halfDualizableCore (hC : IsSymmetricMonoidalComplete C) :
    (C.obj (1 : ℕ)).core.Subcomplex where
  obj Δ := {s | ∀ v : ⦋0⦌ ⟶ Δ.unop, IsHalfDualizable hC ((C.obj (1 : ℕ)).core.map v.op s)}
  map f s hs v := by
    have h := hs (v ≫ f.unop)
    rwa [op_comp, Functor.map_comp] at h

end

end StandardForms.AnySize
