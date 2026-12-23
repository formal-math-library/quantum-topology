import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization
import Canon.InfinityCat.FullSubcomplex

/-!
# Small `κ`-filtered colimits in infinity-categories

The vocabulary of the universal property of `Ind_κ(C)` for a regular cardinal `κ`: targets that
admit small `κ`-filtered colimits, functors that preserve them, and sets of objects that generate
under them.  For `κ = ℵ₀` these are the notions for small filtered colimits.

## Main definitions

* `SatakeTheory.HasCardinalFilteredColimits κ C`: every small `κ`-filtered diagram in `C` has a
  colimit.
* `SatakeTheory.IsCardinalContinuous κ F`: the functor `F` preserves small `κ`-filtered colimits.
* `SatakeTheory.cardinalContinuousFunctors κ A D`: the full subcategory of `Fun(A, D)` on the
  functors that preserve small `κ`-filtered colimits.
* `SatakeTheory.GeneratesUnderCardinalFilteredColimits κ S`: every object is reached from the set
  `S` of objects by small `κ`-filtered colimits.
-/

universe w u

open CategoryTheory Simplicial

namespace SatakeTheory

variable (κ : Cardinal.{w})

/-- A simplicial set `C` admits small `κ`-filtered colimits if every diagram in it indexed by a
small `κ`-filtered infinity-category has a colimit cocone.

See more: lurie-htt p.424
Convention: small means `w`-small, `C` being of any size; `κ` is any cardinal, a regular one in the source; for `C` not a quasicategory the same condition is used. -/
def HasCardinalFilteredColimits (C : SSet.{u}) : Prop :=
  ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), SSet.IsCardinalFiltered.{w} κ K →
    ∀ p : K ⟶ C, ∃ c : (SSet.coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c

/-- A map `F` of simplicial sets is `κ`-continuous if it carries every colimit cocone of a diagram
indexed by a small `κ`-filtered infinity-category to a colimit cocone.

See more: lurie-htt p.414
Convention: small means `w`-small, the simplicial sets being of any size; `κ` is any cardinal, a regular one in the source; the source's domain is asked to admit these colimits, which is not part of the condition. -/
def IsCardinalContinuous {C D : SSet.{u}} (F : C ⟶ D) : Prop :=
  ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ C)
    (c : (SSet.coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered.{w} κ K →
      SSet.IsColimitCocone c → SSet.MapsToColimit F c

/-- The full subcategory of `Fun(A, D)` on the `κ`-continuous functors.

See more: lurie-htt p.424
Convention: small means `w`-small; `κ` is any cardinal and `A` and `D` are any simplicial sets, a regular cardinal and infinity-categories in the source. -/
noncomputable def cardinalContinuousFunctors (A D : SSet.{u}) : ((ihom A).obj D).Subcomplex :=
  InfinityCat.fullSubcomplex _ {F | IsCardinalContinuous κ (SSet.homOfVertex F)}

/-- A set `S` of objects of `D` generates `D` under small `κ`-filtered colimits if every property
of objects that holds on `S`, and that passes from the values of a small `κ`-filtered diagram to
the apex of each of its colimit cocones, holds for all objects.

See more: lurie-htt p.425
Convention: generation means that no proper full subcategory closed under small `κ`-filtered colimits in `D` contains `S`; small means `w`-small; `κ` is any cardinal, a regular one in the source. An object equivalent to one of `S` is a colimit of a diagram on a point, so `S` need not be closed under equivalence. -/
def GeneratesUnderCardinalFilteredColimits {D : SSet.{u}} (S : Set (D _⦋0⦌)) : Prop :=
  ∀ P : D _⦋0⦌ → Prop, (∀ x ∈ S, P x) →
    (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ D)
      (c : (SSet.coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered.{w} κ K →
        SSet.IsColimitCocone c → (∀ k : K _⦋0⦌, P (p.app _ k)) → P (SSet.coconeApex c)) →
    ∀ x, P x

end SatakeTheory
