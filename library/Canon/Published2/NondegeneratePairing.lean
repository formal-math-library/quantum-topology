import Canon.HigherCat.HoMonoidal
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.Links2.HomotopyFibrePoint
import Canon.Published2.NondegeneratePairing.Space
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Nondegenerate pairings in a symmetric monoidal Segal space

A pairing `(x, y, e)` of two objects `x` and `y` by a morphism `e : x ⊗ y ⟶ 𝟙` is nondegenerate
when `e` makes `y` a dual of `x`.  The nondegenerate pairings span a part of the space of pairings.

## Main definitions

* `Published2.NondegeneratePairing.pairing c v`: the morphism `e` of the homotopy category.
* `Published2.NondegeneratePairing.IsNondegenerate c v`: the pairing `v` is nondegenerate.
* `Published2.NondegeneratePairing.nondegeneratePairings c`: the space of nondegenerate pairings.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat NUpleSimplicialSpace

namespace Published2.NondegeneratePairing

noncomputable section

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}

/-- The **morphism** `e : x ⊗ y ⟶ 𝟙` of a pairing `v = (x, y, e)`, in the symmetric monoidal
homotopy category of `A⟨1⟩`: the class of the arrow of `v`, between the isomorphisms of `c` that
compare the tensor product and the unit of the homotopy category with the images of the points of
`A⟨2⟩` and `A⟨0⟩`.

See more: harpaz-cobordism-hypothesis-dimension-1 p.5 -/
def pairing [MonoidalCategory (hoCat (A.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (A.obj (1 : ℕ)))] (c : InducedComparisons A)
    (v : (pairingSpace A) _⦋0⦌) :
    hoCat.mk ((object A 0).app (op ⦋0⦌) v) ⊗ hoCat.mk ((object A 1).app (op ⦋0⦌) v) ⟶
      𝟙_ (hoCat (A.obj (1 : ℕ))) :=
  let w := (hoPullback.snd _ _).app (op ⦋0⦌) v
  let t : (A.obj (2 : ℕ)).Obj := w.1
  let t₀ : (A.obj (0 : ℕ)).Obj := w.2
  c.tensorIso.hom.app (hoCat.mk t) ≫
    hoCat.homMk (x := objMap (A.map (SegalGamma.ofFun ![1, 1])) t)
      (y := objMap (A.map (SegalGamma.unitHom (1 : ℕ))) t₀) (hoPullback.toFibre v rfl) ≫
    c.unitIso.inv.app (hoCat.mk t₀)

/-- A pairing `v = (x, y, e)` is **nondegenerate** when `e : x ⊗ y ⟶ 𝟙` exhibits `y` as a dual of
`x`: there is a morphism `𝟙 ⟶ y ⊗ x` such that the two zigzag identities hold for it and `e`.

See more: harpaz-cobordism-hypothesis-dimension-1 p.4 -/
def IsNondegenerate [MonoidalCategory (hoCat (A.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (A.obj (1 : ℕ)))] (c : InducedComparisons A)
    (v : (pairingSpace A) _⦋0⦌) : Prop :=
  ∃ _ : ExactPairing (hoCat.mk ((object A 1).app (op ⦋0⦌) v))
    (hoCat.mk ((object A 0).app (op ⦋0⦌) v)), ε_ _ _ = pairing c v

/-- The **space of nondegenerate pairings** of a symmetric monoidal Segal space `A`, the part of the
space of pairings `(x, y, e)` on those in which `e` is nondegenerate.

See more: harpaz-cobordism-hypothesis-dimension-1 p.5
Convention: the part is the full simplicial subset on the nondegenerate points. -/
def nondegeneratePairings [MonoidalCategory (hoCat (A.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (A.obj (1 : ℕ)))] (c : InducedComparisons A) :
    (pairingSpace A).Subcomplex :=
  InfinityCat.fullSubcomplex (pairingSpace A) {v | IsNondegenerate c v}

end

end Published2.NondegeneratePairing
