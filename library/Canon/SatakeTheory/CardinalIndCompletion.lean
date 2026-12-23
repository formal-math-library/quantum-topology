import Canon.AlgebraicTopology.Quasicategory.FullyFaithful
import Canon.SatakeTheory.CardinalFilteredColimits

/-!
# Functors that exhibit a completion under `κ`-filtered colimits

A functor `f : C ⟶ D` of infinity-categories exhibits `D` as `Ind_κ(C)` if `D` has small
`κ`-filtered colimits, `f` is fully faithful, its values are `κ`-compact, and they generate `D`
under small `κ`-filtered colimits.  For `κ = ℵ₀` this is the notion for the Ind-completion.

## Main definitions

* `SatakeTheory.IsCardinalIndCompletion κ f`: `f` exhibits its target as the completion of its source
  under small `κ`-filtered colimits.
-/

universe w u

open CategoryTheory Simplicial

namespace SatakeTheory

/-- A map `f : C ⟶ D` *exhibits `D` as the completion of `C` under `κ`-filtered colimits* if `C`
and `D` are infinity-categories, `D` admits small `κ`-filtered colimits, `f` is fully faithful,
every value of `f` is a `κ`-compact object of `D`, and the values of `f` generate `D` under small
`κ`-filtered colimits.

See more: lurie-htt p.425
Convention: small means `w`-small, and `C` may be of the size `u` of `D`; the source takes `C` small. `κ` is any cardinal, a regular one in the source. A map between simplicial sets that are not both quasicategories exhibits no completion. -/
def IsCardinalIndCompletion (κ : Cardinal.{w}) {C D : SSet.{u}} (f : C ⟶ D) : Prop :=
  ∃ (_ : C.Quasicategory) (_ : D.Quasicategory),
    HasCardinalFilteredColimits κ D ∧ SSet.Quasicategory.IsFullyFaithful f ∧
      (∀ a : C _⦋0⦌, SSet.IsCardinalCompact.{w} κ (f.app _ a)) ∧
      GeneratesUnderCardinalFilteredColimits κ (Set.range fun a : C _⦋0⦌ => f.app _ a)

end SatakeTheory
