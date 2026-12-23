import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Substitution
import Canon.Other.Proofs.QuantumInvariant.RibbonGraph

/-!
# Substituting objects for colours away from the coupons

A map of the objects that colour a graph is extended to the coupons: where it fixes the ends of a
coupon the coupon keeps its morphism, and elsewhere the coupon becomes zero, a value that is not
used.

## Main definitions

* `Canon.castBox`, `Canon.substituteBox`

## Main results

* `Canon.CouponLabel.mapColours_substituteBox`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Limits.HasZeroMorphisms C] (σ : C → C)

open scoped Classical in
/-- The coupon with the ends changed by `T`: its own morphism if `T` fixes all its ends, and zero
otherwise. -/
def castBox (T : TangleEnd C → TangleEnd C) {s t : List (TangleEnd C)}
    (box : CouponColour C s t) :
    CouponColour C (s.map T) (t.map T) :=
  if h : s.map T = s ∧ t.map T = t then
    eqToHom (congrArg (endsObject id) h.1) ≫ box ≫ eqToHom (congrArg (endsObject id) h.2.symm)
  else 0

/-- The coupon with the colours changed by `σ`. -/
def substituteBox {s t : List (TangleEnd C)} (box : CouponColour C s t) :
    CouponColour C (s.map (Prod.map σ id)) (t.map (Prod.map σ id)) :=
  castBox (Prod.map σ id) box

variable {σ}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Limits.HasZeroMorphisms C] in
/-- Colours that are fixed leave a line of ends alone. -/
lemma map_ends_eq_self {s : List (TangleEnd C)} (h : ∀ e ∈ s, σ e.1 = e.1) :
    s.map (Prod.map σ id) = s := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    rw [List.map_cons, ih fun e' he' => h e' (List.mem_cons_of_mem _ he')]
    congr
    exact Prod.ext (h e List.mem_cons_self) rfl

omit [Limits.HasZeroMorphisms C] in
private lemma label_cast {s t s' t' : List (TangleEnd C)} (hs : s' = s) (ht : t' = t)
    (box : CouponColour C s t) :
    (⟨s', t', eqToHom (congrArg (endsObject id) hs) ≫ box ≫
        eqToHom (congrArg (endsObject id) ht.symm)⟩ : CouponLabel C (CouponColour C)) =
      ⟨s, t, box⟩ := by
  subst hs ht
  simp

/-- A label with ends fixed by `T` keeps its coupon. -/
theorem CouponLabel.mk_castBox (T : TangleEnd C → TangleEnd C)
    (a : CouponLabel C (CouponColour C)) (hs : a.bottom.map T = a.bottom)
    (ht : a.top.map T = a.top) :
    (⟨_, _, castBox T a.box⟩ : CouponLabel C (CouponColour C)) = a := by
  obtain ⟨s, t, box⟩ := a
  show (⟨_, _, castBox T box⟩ : CouponLabel C (CouponColour C)) = _
  rw [castBox, dif_pos ⟨hs, ht⟩]
  exact label_cast hs ht box

/-- A label whose ends are fixed is unchanged. -/
theorem CouponLabel.mapColours_substituteBox (a : CouponLabel C (CouponColour C))
    (h : ∀ e ∈ a.bottom ++ a.top, σ e.1 = e.1) :
    a.mapColours σ (substituteBox σ) = a :=
  a.mk_castBox (Prod.map σ id) (map_ends_eq_self fun e he => h e (List.mem_append_left _ he))
    (map_ends_eq_self fun e he => h e (List.mem_append_right _ he))

end Canon

end
