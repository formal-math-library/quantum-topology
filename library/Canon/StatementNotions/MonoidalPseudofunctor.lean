/-
Monoidal pseudofunctors out of monoidal 2-categories in Segal form.
-/
import Canon.HigherCat.SegalFunctor
import Canon.Lemmas.StatementNotions.Trifunctor.SegalSpace
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.Delooping

/-!
# Monoidal pseudofunctors

A monoidal 2-category is a tricategory with one object. In Segal form, it is a simplicial diagram of
bicategories: those of the tuples of objects, together with their products. This file defines the
monoidal pseudofunctors from it to a tricategory with one object.

## Main definitions

* `StatementNotions.WeakMonoid`: the monoidal 2-categories in Segal form.
* `StatementNotions.homotopyWeakMonoid hT`: the one of a symmetric monoidal n-fold Segal space.
* `StatementNotions.IsMonoidalPseudofunctor P 𝒯 F`: the data that make `F` monoidal.
-/

universe w v u w' v' u' u₀

open CategoryTheory Bicategory Opposite Simplicial HigherCat CobordismLurie FieldTheoryResults
open FieldTheoryResults.ConcreteTwoCategory

namespace StatementNotions

set_option linter.checkUnivs false in
/-- A *weak monoid* in bicategories, or monoidal 2-category in Segal form: a simplicial diagram of
bicategories whose *Segal maps* are equivalences (`WeakMonoid.exists_toFunctor_eq_iff`). They go
from the value at `⦋m⦌` to the `m`-fold power of the value at `⦋1⦌`. So an object at `⦋m⦌` is a
string of `m` objects at `⦋1⦌`, together with their products. The product of two objects is the
inner face of the triangle that has these two as its outer faces.

See more: calaque-scheimbauer-infinity-n-cobordisms p.24
Convention: a weak monoid in a model category, taken here in bicategories and pseudofunctors with their equivalences. -/
structure WeakMonoid where
  /-- The diagram. -/
  toFunctor : SimplexCategoryᵒᵖ ⥤ Bicat.{w, v, u}
  /-- The *Segal condition*: the edges between successive vertices give an equivalence with the
  power. -/
  isProduct (m : ℕ) :
    Trifunctor.IsProduct fun i : Fin m => toFunctor.map (SimplexCategory.mkOfSucc i).op

/-- The strings of arrows of the tricategory with one object that a monoidal 2-category `P` in Segal
form is: those of `m` arrows are the objects at `⦋m⦌`. -/
def WeakMonoid.strings (P : WeakMonoid.{w, v, u}) :
    (LabelledSimplex PUnit.{1})ᵒᵖ ⥤ Bicat.{w, v, u} :=
  Functor.op { obj s := ⦋s.len⦌, map f := f.1 } ⋙ P.toFunctor

/-- Segal's functor sends the edge between two successive vertices to the projection to one
element. -/
theorem ofSimplex_map_mkOfSucc {m : ℕ} (i : Fin m) :
    SegalGamma.ofSimplex.map (SimplexCategory.mkOfSucc i).op = SegalGamma.segalMorphism m i := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun j => ?_))
  change Fin.ofNat 2 (Finset.univ.filter fun r =>
    (SimplexCategory.mkOfSucc i).toOrderHom r < j).card = if j.val = i.succ.val then 1 else 0
  rw [Finset.card_filter, Fin.sum_univ_two]
  have h₀ : ((SimplexCategory.mkOfSucc i).toOrderHom 0 < j) ↔ i.val < j.val := Iff.rfl
  have h₁ : ((SimplexCategory.mkOfSucc i).toOrderHom 1 < j) ↔ i.val + 1 < j.val := Iff.rfl
  simp only [h₀, h₁, Fin.val_succ]
  split_ifs <;> first | rfl | omega

/-- The homotopy 2-category of a symmetric monoidal n-fold Segal space `T`, `n ≥ 2`, as a monoidal
2-category in Segal form: the value at `⦋m⦌` is the homotopy 2-category of `T⟨m⟩`. The outer faces
of a triangle are given by the projections from `⟨2⟩` to `⟨1⟩`, and the inner face by the map that
folds `⟨2⟩`.

See more: standard textbooks -/
noncomputable def homotopyWeakMonoid {n : ℕ} {T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
    (hT : IsSymmetricMonoidal T) : WeakMonoid.{u, u, u} where
  toFunctor := SegalGamma.ofSimplex ⋙ homotopyBicategories T hT.1
  isProduct m := by
    have h : Trifunctor.IsProduct fun i : Fin m =>
        (homotopyBicategories T hT.1).map (SegalGamma.segalMorphism m i) :=
      Trifunctor.isProduct_of _ (isEquivalence_pi'_mapFunctor _ (hT.2 m))
        (exists_equivalent_obj _ (hT.2 m))
    exact (funext fun i =>
      congrArg (homotopyBicategories T hT.1).map (ofSimplex_map_mkOfSucc i)) ▸ h

instance (C : Dicategory smc.{u, v}) : Unique (HomotopyTwoCategory.delooping C).Obj :=
  inferInstanceAs (Unique PUnit)

/-- The data that make a pseudofunctor `F` of monoidal 2-categories a *monoidal homomorphism*:
transformations `χ` and `ι`, which compare the products and the units, with adjoint inverses, and
invertible modifications `ω`, `γ` and `δ` that satisfy the axioms (HTA1) and (HTA2). These are the
data of a trifunctor between tricategories with one object, with `F` as its action on arrows. The
source is a monoidal 2-category `P` in Segal form, and `F` is defined on its value at `⦋1⦌`. The
target is a tricategory `𝒯` with one object. By `StatementNotions.exists_isMonoidalPseudofunctor_iff`,
every monoidal bicategory `M` has a Segal form `P`, and the pseudofunctors out of `M` with these
data on `P` are exactly the monoidal homomorphisms of monoidal bicategories.

See more: schommer-pries-thesis-2d-extended-tqft p.118
See more: schommer-pries-thesis-2d-extended-tqft p.119
See more: schommer-pries-thesis-2d-extended-tqft p.110
Convention: the homomorphisms of monoidal bicategories; there is no condition on a symmetry. The source is in Segal form, so the images of its associator, unitors, pentagonator and 2-unitors are identities. `δ` is taken as the mate, for right unitors `a ⊗ 1 ⟶ a`. -/
structure IsMonoidalPseudofunctor (P : WeakMonoid.{w, v, u})
    (𝒯 : AlgebraicTricategory.{w', v', u', u₀}) [Unique 𝒯.Obj]
    (F : P.toFunctor.obj (op ⦋1⦌) ⥤ᵖ 𝒯.Hom default default) extends Trifunctor P.strings 𝒯 where
  /-- The action on arrows is `F`. -/
  hom_heq : hom ⟨1, fun _ => ⟨⟩⟩ (i := 0) (j := 1) (Fin.zero_le 1) ≍ F

end StatementNotions
