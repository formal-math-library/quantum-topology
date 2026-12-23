import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.Discrete
import Canon.TangleGeneral.Generation.Proofs.Slots
import Canon.TangleGeneral.Higher.Proofs.Birth.Chain

/-!
# Maps over slots, slot by slot

Maps over a discrete space of slots that are homotopic lie over the same slots, and so are
homotopic on each slot.

## Main definitions

* `TangleGeneral.Higher.restrictPart`: a map over the slots, on the part over one slot.

## Main results

* `TangleGeneral.Higher.mk_restrictPart`: maps of one homotopy class restrict to one class.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace TangleGeneral.Higher

variable {X Y : SSet.{0}} {T : Type} (q : X ⟶ Canon.discreteSSet T)

/-- Homotopic maps into a space over a discrete space lie over the same points throughout. -/
theorem homotopy_comp_eq {f g : Y ⟶ X} (H : SSet.Homotopy f g) :
    H.h ≫ q = fst Y Δ[1] ≫ f ≫ q := by
  refine Canon.discreteSSet_hom_ext fun x ↦ ?_
  obtain ⟨i, hi⟩ := (SSet.stdSimplex.obj₀Equiv (n := 1)).symm.surjective x.2
  obtain ⟨y, c⟩ := x
  obtain rfl : SSet.stdSimplex.obj₀Equiv.symm i = c := hi
  have hfg : f ≫ q = g ≫ q := eq_of_homotopyClass_mk_eq_discrete
    (HomotopyClass.mk_comp_congr_left (HomotopyClass.mk_eq_of_homotopy H) q)
  fin_cases i
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (· ≫ q) H.h₀) _) y
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (· ≫ q) H.h₁) _) y).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hfg.symm _) y)

variable {A : X.Subcomplex} {t : T} (hA : ∀ L x, x ∈ A.obj L ↔ (q.app L x : T) = t)
include hA

/-- **A map over the points, on the part over one of them.** -/
def restrictPart (f : X ⟶ X) (hf : f ≫ q = q) : (A : SSet.{0}) ⟶ A :=
  SSet.Subcomplex.lift (A.ι ≫ f) (by
    rintro L _ ⟨x, rfl⟩
    exact (hA L _).2 ((ConcreteCategory.congr_hom (NatTrans.congr_app hf L) x.1).trans
      ((hA L _).1 x.2)))

/-- **Maps of one homotopy class over the points restrict to one class.** -/
theorem mk_restrictPart {f g : X ⟶ X} (h : HomotopyClass.mk f = HomotopyClass.mk g)
    (hf : f ≫ q = q) (hg : g ≫ q = q) :
    HomotopyClass.mk (restrictPart q hA f hf) = HomotopyClass.mk (restrictPart q hA g hg) := by
  rw [HomotopyClass.mk_eq_mk_iff] at h
  induction h with
  | rel f g h =>
    obtain ⟨H⟩ := h
    let G : (A : SSet.{0}) ⊗ Δ[1] ⟶ A := SSet.Subcomplex.lift ((A.ι ▷ Δ[1]) ≫ H.h) (by
      rintro L _ ⟨x, rfl⟩
      refine (hA L _).2 ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (homotopy_comp_eq q H) L)
        ((x.1.1, x.2) : (X ⊗ Δ[1]).obj L)).trans ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hf L) x.1.1).trans ((hA L _).1 x.1.2))
    refine HomotopyClass.mk_eq_of_homotopy
      { h := G
        h₀ := ?_
        h₁ := ?_
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }
    · exact SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ L) x.1)
    · exact SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ L) x.1)
  | refl f => rfl
  | symm f g _ ih => exact (ih hg hf).symm
  | trans f g e hfg _ ih₁ ih₂ =>
    have hg' : g ≫ q = q :=
      (eq_of_homotopyClass_mk_eq_discrete (HomotopyClass.mk_comp_congr_left
        (HomotopyClass.mk_eq_mk_iff.2 hfg) q)).symm.trans hf
    exact (ih₁ hf hg').trans (ih₂ hg' hg)

end TangleGeneral.Higher
