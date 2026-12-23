/-
Tests for the correspondence between homomorphisms from the link group and Wirtinger labellings.
-/
import Canon.Published3.Knot.WirtingerLabelling
import Canon.Published3.Knot.Wirtinger.Sanity
import Mathlib.SetTheory.Cardinal.Finite

namespace Published3.Wirtinger

open Diagram Diagram.Example Multiplicative

variable {D : PD} {G : Type} [Group G]

/-- A homomorphism labels every arc with the image of its meridian. -/
theorem homEquiv_apply (o : D.Orientation) (f : LinkGroup D o →* G) (a : Arc D) :
    (homEquiv G o f).1 a = f (meridian o a) :=
  rfl

/-- The homomorphism of a labelling takes every meridian to its label. -/
theorem homEquiv_symm_meridian (o : D.Orientation) (x : {x : Arc D → G // IsLabelling o x})
    (a : Arc D) : (homEquiv G o).symm x (meridian o a) = x.1 a :=
  congrFun (congrArg Subtype.val ((homEquiv G o).apply_symm_apply x)) a

/-- The trivial homomorphism labels every arc with `1`. -/
theorem homEquiv_one (o : D.Orientation) (a : Arc D) : (homEquiv G o 1).1 a = 1 :=
  rfl

/-- Applying a homomorphism of groups to a representation applies it to the labels. -/
theorem homEquiv_comp {H : Type} [Group H] (o : D.Orientation) (f : LinkGroup D o →* G) (g : G →* H)
    (a : Arc D) : (homEquiv H o (g.comp f)).1 a = g ((homEquiv G o f).1 a) :=
  rfl

/-- The homomorphisms from the group of the right-handed trefoil to `G` correspond to the pairs of
elements with `x y x = y x y`, the images of two meridians. -/
def trefoilHomEquiv (G : Type) [Group G] :
    (LinkGroup trefoilRight trefoilRightOrientation →* G) ≃
      {p : G × G // p.1 * p.2 * p.1 = p.2 * p.1 * p.2} :=
  (homEquiv G trefoilRightOrientation).trans
    { toFun x := ⟨(x.1 (arcOf ((0 : Fin 3), 0)), x.1 (arcOf ((2 : Fin 3), 0))), by
        have h := x.2
        rw [eq_trefoilLabel x.1] at h
        obtain ⟨h1, h2⟩ := (isLabelling_trefoil _ _ _).1 h
        rw [h2, mul_assoc, h1, mul_assoc]⟩
      invFun p := ⟨trefoilLabel p.1.1 p.1.2 (p.1.1 * p.1.2 * p.1.1⁻¹),
        (isLabelling_trefoil _ _ _).2 ⟨inv_mul_cancel_right _ _, by
          rw [← mul_assoc, ← mul_assoc, ← p.2, mul_inv_cancel_right]⟩⟩
      left_inv x := Subtype.ext (by
        have h := x.2
        rw [eq_trefoilLabel x.1] at h
        have h1 := eq_mul_inv_of_mul_eq ((isLabelling_trefoil _ _ _).1 h).1
        refine Eq.trans ?_ (eq_trefoilLabel x.1).symm
        rw [h1])
      right_inv p := rfl }

/-- The group of the trefoil has twelve homomorphisms to the group of permutations of three points:
the six that take all meridians to one permutation, and six with three different transpositions. -/
theorem card_trefoil_hom :
    Nat.card (LinkGroup trefoilRight trefoilRightOrientation →* Equiv.Perm (Fin 3)) = 12 := by
  rw [Nat.card_congr (trefoilHomEquiv _), Nat.card_eq_fintype_card]
  decide +kernel

end Published3.Wirtinger
