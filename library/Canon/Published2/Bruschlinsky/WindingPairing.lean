/-
The pairing of maps to the circle with loops.
-/
import Canon.Lemmas.CircleFibration.WindingClass
import Canon.Published2.Bruschlinsky

/-!
# The pairing of maps to the circle with loops

A map from a space `X` to the circle carries each loop of `X` to a loop of the circle, which winds
around the circle a number of times.  This number depends only on the homotopy class of the map and
on the homology class of the loop, and it is additive in both.

## Main definitions

* `Published2.Bruschlinsky.windingPairing x`: the pairing of the Bruschlinsky group of `X` with the
  first homology group, the abelianised fundamental group at `x`.
-/

namespace Published2.Bruschlinsky

variable {X : Type*} [TopologicalSpace X]

/-- The *pairing of the Bruschlinsky group with the first homology group* of a space `X`: the class
of a map `u` from `X` to the circle and the class of a loop `γ` at the point `x` are paired to the
winding number of the loop `u ∘ γ`.  It is additive in both classes.

See more: standard notion (Bruschlinsky, Math. Ann. 109, 1934)
Convention: the homology group is the abelianised fundamental group at `x`, which for a path-connected `X` is `H₁(X; ℤ)`; a counterclockwise turn counts as `1`. -/
noncomputable def windingPairing (x : X) :
    BruschlinskyGroup X →+ Additive (Abelianization (FundamentalGroup X x)) →+ ℤ :=
  AddMonoidHom.mk' (Quotient.lift (fun u : C(X, Circle) =>
    MonoidHom.toAdditiveLeft (Abelianization.lift
      ((Circle.windingNumber (u x)).comp (FundamentalGroup.map u x)))) fun u v h => by
      congr 2
      exact MonoidHom.ext fun γ => Circle.windingNumber_eq_of_homotopic_maps h γ) <| by
    rintro ⟨u⟩ ⟨v⟩
    refine AddMonoidHom.ext fun a => ?_
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective a.toMul
    exact congrArg Multiplicative.toAdd (Circle.windingNumber_mul_apply u v γ)

end Published2.Bruschlinsky
