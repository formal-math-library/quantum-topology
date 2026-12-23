import Canon.Lemmas.Jacobi.BasedSpace

/-!
# The augmentation of the space of Jacobi diagrams

The relations between Jacobi diagrams involve no diagram without vertices. So the coefficient of the
empty diagram is well defined on the space of Jacobi diagrams.

## Main definition

* `Published2.JacobiAugmentation.augmentation k closed Y`: this coefficient, as a linear form.
-/

noncomputable section

namespace Published2.JacobiAugmentation

open Jacobi

open Classical in
/-- The **augmentation** `ε` of the space `A^f(X ∪ Y)` of Jacobi diagrams based on `X ∪ Y`: the
linear form that takes the coefficient of the empty diagram, the one without vertices. It is the
projection to the part of degree zero, which is spanned by the empty diagram.

See more: le-murakami-ohtsuki p.29
Convention: the source has neither a skeleton nor labels, `X = Y = ∅`, and complex coefficients; here `X` and `Y` are arbitrary and the coefficients are taken in any commutative ring. -/
def augmentation (k : Type*) [CommRing k] {X : Type} (closed : X → Bool) (Y : Type) :
    BasedSpace k closed Y →ₗ[k] k :=
  BasedSpace.lift k closed Y (fun D => if IsEmpty D.V ∧ IsEmpty D.L then 1 else 0)
    (fun D E ⟨f, g, _⟩ => by rw [f.isEmpty_congr, g.isEmpty_congr])
    (fun D v i j _ => by
      rw [if_neg fun h => h.1.false v, neg_zero])
    (fun D v w _ _ => by
      rw [if_neg fun h => h.1.false v, if_neg fun h => h.1.false v, if_neg fun h => h.1.false v,
        sub_zero])
    (fun D x l₁ l₂ p q _ _ => by
      rw [if_neg fun h => h.1.false none, if_neg fun h => h.2.false p, if_neg fun h => h.2.false p,
        sub_zero])

end Published2.JacobiAugmentation

end
