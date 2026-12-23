/-
The groupoid of knowledgeable Frobenius algebras.
-/
import Canon.Frobenius.OpenClosed.KnowledgeableAlgebra
import Mathlib.CategoryTheory.Groupoid

/-!
# The groupoid of knowledgeable Frobenius algebras

Knowledgeable Frobenius algebras over a field and their isomorphisms form a groupoid: isomorphisms
have composites and inverses.

## Main definitions

* `Published3.OpenClosed.knowledgeableGroupoid k`: the groupoid.
-/

namespace Published3.OpenClosed

open CategoryTheory

universe u v

/-- The **category of knowledgeable Frobenius algebras** over the field `k`, which is a groupoid:
its morphisms are the isomorphisms, pairs of an isomorphism of the closed and one of the open
algebras. Composites and inverses are formed in both algebras.  There are no other homomorphisms,
since an algebra map that preserves the forms and the coproducts of two Frobenius algebras is
bijective.

See more: lauda-pfeiffer-open-closed-strings p.8
Convention: the homomorphisms of the source, given as isomorphisms because they all are. -/
@[reducible]
def knowledgeableGroupoid (k : Type u) [Field k] :
    Groupoid (OpenClosed.KnowledgeableAlgebra.{u, v} k) where
  Hom K L := K.Iso L
  id K :=
    { closedEquiv := AlgEquiv.refl
      openEquiv := AlgEquiv.refl
      form_closedEquiv := fun _ => rfl
      openCounit_openEquiv := fun _ => rfl
      toOpen_comm := fun _ => rfl }
  comp e f :=
    { closedEquiv := e.closedEquiv.trans f.closedEquiv
      openEquiv := e.openEquiv.trans f.openEquiv
      form_closedEquiv := fun c => (f.form_closedEquiv _).trans (e.form_closedEquiv c)
      openCounit_openEquiv := fun a => (f.openCounit_openEquiv _).trans (e.openCounit_openEquiv a)
      toOpen_comm := fun c => (congrArg f.openEquiv (e.toOpen_comm c)).trans (f.toOpen_comm _) }
  inv e :=
    { closedEquiv := e.closedEquiv.symm
      openEquiv := e.openEquiv.symm
      form_closedEquiv := fun c => by rw [← e.form_closedEquiv, AlgEquiv.apply_symm_apply]
      openCounit_openEquiv := fun a => by
        rw [← e.openCounit_openEquiv, AlgEquiv.apply_symm_apply]
      toOpen_comm := fun c => by
        rw [AlgEquiv.symm_apply_eq, e.toOpen_comm, AlgEquiv.apply_symm_apply] }
  inv_comp e := by simp
  comp_inv e := by simp

end Published3.OpenClosed
