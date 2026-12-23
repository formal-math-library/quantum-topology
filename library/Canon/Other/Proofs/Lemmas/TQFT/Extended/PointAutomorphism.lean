import Canon.Other.Proofs.Lemmas.Category.AdjunctionState
import Canon.Other.Proofs.Lemmas.Category.Frobenius.NormalForm.Trivial
import Canon.Other.Proofs.Lemmas.TQFT.Extended.CircleAlgebra
import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.Completeness
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.ModelCircle
import Canon.Other.Proofs.TQFT.Extended.Point

/-!
# The identity of the positive point has no automorphisms

An invertible 2-morphism of the identity of a point, bent along the evaluation, gives a state of
the circle with an inverse under pairs of pants. States of the circle are values of words and their
genera and closed components are invariants, so the state is the disc and the 2-morphism is the
identity. In particular an automorphism isomorphic to the identity is so in one way.

## Main results

* `BordismPoints.hom_eq_id_of_iso`: automorphisms of the identity of a point are trivial.
* `BordismPoints.subsingleton_iso_id`: there is at most one isomorphism to the identity.
-/

open CategoryTheory Bicategory

noncomputable section

namespace Canon

open SymmetricMonoidalBicategoryData

universe w v u

/-- If states of `l ≫ d.ev` with an inverse are the unit, for a left adjoint `l` of the evaluation
of a dual, then the identity of the dual has no automorphisms. -/
theorem DualData.hom_eq_id_of_iso {B : Type u} [Bicategory.{w, v} B]
    [SymmetricMonoidalBicategory B] {Y : B} (d : DualData Y) {l : unit ⟶ tensorObj Y d.dual}
    (adj : l ⊣ d.ev)
    (h : ∀ x y : 𝟙 (unit : B) ⟶ l ≫ d.ev,
      x ≫ (ρ_ (l ≫ d.ev)).inv ≫ (l ≫ d.ev) ◁ y ≫
          (𝟙 ((l ≫ d.ev) ≫ l ≫ d.ev) ⊗≫ l ◁ adj.counit ▷ d.ev ⊗≫ 𝟙 (l ≫ d.ev)) = adj.unit →
        x = adj.unit)
    (e : 𝟙 d.dual ≅ 𝟙 d.dual) : e.hom = 𝟙 _ := by
  have := d.isEquivalence_evFunctor d.dual
  let F := d.evFunctor d.dual
  let ι : F.obj (𝟙 d.dual) ≅ d.ev := whiskerRightIso (tensorId Y d.dual) _ ≪≫ λ_ d.ev
  let e' : d.ev ≅ d.ev := ι.symm ≪≫ F.mapIso e ≪≫ ι
  have h' : e'.hom = 𝟙 _ := adj.eq_id_of_state_eq_unit (h _ (adj.unit ≫ l ◁ e'.inv)
    ((adj.state_mul e'.hom e'.inv).trans (by simp)))
  refine F.map_injective ?_
  rw [F.map_id, ← cancel_mono ι.hom, ← cancel_epi ι.inv]
  simpa [e'] using h'

namespace BordismPoints

open MonoidalCategory in
open scoped MonObj in
/-- An invertible 2-morphism of the identity of a point is the identity. -/
theorem hom_eq_id_of_iso (a : ℤˣ) (e : 𝟙 (point a) ≅ 𝟙 (point a)) : e.hom = 𝟙 _ := by
  obtain ⟨b, rfl⟩ : ∃ b, a = -b := ⟨-a, (neg_neg a).symm⟩
  let D := Bord2.Oriented.pointCellData b
  have hD := Bord2.Oriented.isCoherent_pointCellData b
  let := D.circleMonObj hD
  let := D.circleComonObj hD
  have := D.isFrobeniusObj_circle hD
  have := D.isCommMonObj_circle hD
  have := Bord2.Oriented.connectedSpace_circle_pointCellData b
  exact (D.dualData hD).hom_eq_id_of_iso (D.coevAdjunction hD)
    (fun x y hxy ↦ FrobeniusWord.eq_one_of_whiskerLeft_mul_eq_one (A := D.circle)
      MooreBordism.exists_word_eval_eq MooreBordism.invariant_eq_of_eval_eq (x := x) (y := y) hxy)
    e

/-- Two isomorphisms from an endomorphism of a point to the identity are equal. -/
theorem subsingleton_iso_id {a : ℤˣ} (f : point a ⟶ point a) : Subsingleton (f ≅ 𝟙 (point a)) :=
  ⟨fun t t' ↦ by
    have h := hom_eq_id_of_iso a (t.symm ≪≫ t')
    ext
    simpa using congrArg (t.hom ≫ ·) h.symm⟩

end BordismPoints

end Canon
