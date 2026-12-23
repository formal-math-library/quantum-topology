import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.EtaleNeighbourhoods
import Canon.StatementNotions.WebsterWilliamson.WeilSystem
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.Sites.Point.Category
import Mathlib.CategoryTheory.Sites.Point.Map

/-!
# The Frobenius automorphisms of the stalks of a Weil sheaf

The stalk of a sheaf at a geometric point is the colimit of its sections on the étale neighbourhoods
of the point. If a power of the Frobenius automorphism fixes the point, then it acts on the stalk of
a Weil sheaf.

## Main definitions

* `WebsterWilliamson.QuotientStack.GeometricPoint.toPoint`: the stalks at a geometric point.
* `WebsterWilliamson.pointFrobenius`: the action of `F_(q ^ n)^*` on the stalk of a Weil sheaf at a
  point that is defined over the field with `q ^ n` elements.
-/

open CategoryTheory Limits

noncomputable section

namespace WebsterWilliamson

open QuotientStack

section

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F]

/-- The point of the lisse-étale site that belongs to a geometric point: the stalk of a sheaf there
is the colimit of its sections on the étale neighbourhoods. -/
def QuotientStack.GeometricPoint.toPoint [IsAlgClosure k F] (P : GeometricPoint S F) :
    (lisseEtaleTopology S F).Point :=
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  .ofIsCofiltered (Over.forget P ⋙ forget) P.exists_mem_sieve

instance (σ : F ≃ₐ[k] F) : (LisseEtale.conj (S := S) σ).IsCocontinuous (lisseEtaleTopology S F)
    (lisseEtaleTopology S F) where
  cover_lift {p R} hR P := by
    obtain ⟨q, f, hf, hf', hP⟩ := hR P
    let q' := (LisseEtale.conj σ.symm).obj q
    have h : q.structureMap = ((LisseEtale.conj σ).obj q').structureMap :=
      AlgHom.ext fun c ↦ congrArg q.structureMap (σ.symm_apply_apply c).symm
    let e : (LisseEtale.conj σ).obj q' ⟶ q := .mk (AlgHom.id k _) h 1
      ((one_smul _ _).trans (mapPoint_id _).symm)
    obtain ⟨g, hg⟩ := (LisseEtale.conj σ).map_surjective (e ≫ f)
    have hg' : g.algHom = f.algHom := congrArg LisseEtale.Hom.algHom hg
    refine ⟨q', g, ?_, ?_, ?_⟩
    · change R _
      rw [hg]
      exact R.downward_closed hf e
    · rw [LisseEtale.IsEtale, hg']
      exact hf'
    · rw [hg']
      exact hP

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

/-- The image of a point of the lisse-étale site under the Frobenius map. -/
def frobeniusPoint (P : (lisseEtaleTopology S F).Point) : (lisseEtaleTopology S F).Point :=
  P.map (LisseEtale.conj (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm) _

variable {R : Type} [CommRing R] (V : WeilSystem S F R)

/-- The Frobenius isomorphism `F_q^*` from the stalk of a Weil sheaf at the image of a point under
the Frobenius map to the stalk at the point. -/
def stalkFrobenius (P : (lisseEtaleTopology S F).Point) :
    V.obj.a ⋙ (frobeniusPoint P).sheafFiber ⟶ V.obj.a ⋙ P.sheafFiber :=
  Functor.whiskerLeft V.obj.a (P.sheafFiberMapIso _ _ _).hom ≫
    Functor.whiskerRight V.obj.str P.sheafFiber

/-- The powers of the Frobenius isomorphism of the stalks. -/
def stalkFrobeniusPow : ∀ (n : ℕ) (P : (lisseEtaleTopology S F).Point),
    V.obj.a ⋙ (frobeniusPoint^[n] P).sheafFiber ⟶ V.obj.a ⋙ P.sheafFiber
  | 0, _ => 𝟙 _
  | n + 1, P => stalkFrobeniusPow n (frobeniusPoint P) ≫ stalkFrobenius V P

/-- The action of `F_(q ^ n)^*` on the stalk of a Weil sheaf at a point that is defined over the
field with `q ^ n` elements: it is isomorphic to its image under the `n`-th power of the Frobenius
map. -/
def pointFrobenius {P : (lisseEtaleTopology S F).Point} {n : ℕ} (f : frobeniusPoint^[n] P ≅ P) :
    limit (V.obj.a ⋙ P.sheafFiber) ⟶ limit (V.obj.a ⋙ P.sheafFiber) :=
  limMap (Functor.whiskerLeft V.obj.a f.hom.sheafFiber ≫ stalkFrobeniusPow V n P)

end WebsterWilliamson
