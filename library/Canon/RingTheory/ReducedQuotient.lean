import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# The reduced quotient of a commutative algebra

Sending a commutative algebra to its quotient by the nilradical is a functor, and the quotient
maps are natural.

## Main definitions

* `CommAlgCat.nilradicalReduction B`: the functor `R ↦ R ⧸ nilradical R`;
* `CommAlgCat.toReduction B`: the natural map to it.
-/

universe u

noncomputable section

open CategoryTheory

namespace CommAlgCat

variable (B : Type u) [CommRing B]

/-- The reduced quotient `R ↦ R ⧸ nilradical R` of commutative `B`-algebras, as a functor.

See more: standard textbooks -/
def nilradicalReduction : CommAlgCat.{u} B ⥤ CommAlgCat.{u} B where
  obj R := of B (R ⧸ nilradical R)
  map {R R'} f := ofHom (Ideal.quotientMapₐ (nilradical R') f.hom fun x hx =>
    Ideal.mem_comap.mpr (mem_nilradical.mpr ((mem_nilradical.mp hx).map f.hom)))
  map_id R := by
    ext x; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x; simp only [hom_id,
      ConcreteCategory.hom_ofHom, Ideal.quotient_map_mkₐ, AlgHom.coe_id, id_eq,
      Ideal.Quotient.mkₐ_eq_mk]
  map_comp f g := by
    ext x; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x; simp only [hom_comp,
      ConcreteCategory.hom_ofHom, Ideal.quotient_map_mkₐ, AlgHom.coe_comp, Function.comp_apply,
      Ideal.Quotient.mkₐ_eq_mk]

/-- The quotient maps `R → R ⧸ nilradical R`, naturally in `R`. -/
def toReduction : 𝟭 (CommAlgCat.{u} B) ⟶ nilradicalReduction B where
  app R := ofHom (Ideal.Quotient.mkₐ B (nilradical R))
  naturality R R' f := by ext x; simp only [nilradicalReduction, Functor.id_obj, Functor.id_map,
    hom_comp, ConcreteCategory.hom_ofHom, Ideal.quotient_map_comp_mkₐ]

end CommAlgCat

end
