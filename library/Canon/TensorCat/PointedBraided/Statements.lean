import Canon.GroupCohomology.AbelianCohomologyComap
import Canon.TensorCat.AbelianCocycleCategory
import Canon.TensorCat.Basic
import Canon.TensorCat.BraidedEquivalence
import Canon.TensorCat.Centralizer
import Canon.TensorCat.PreMetricGroupOf
import Mathlib.Algebra.CharZero.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Pointed braided fusion categories, abelian cohomology and pre-metric groups

* Pointed braided fusion categories with a given group of simple objects are classified by the
  third abelian cohomology group.
* Pointed braided fusion categories are classified by their pre-metric groups.
* Such a category is non-degenerate exactly when its quadratic form is.
-/

universe w v u v' u' x

namespace TensorCat

open CategoryTheory MonoidalCategory groupCohomology AbelianCocycleCategory

/-- For a finite abelian group `G` over an algebraically closed field `k`: every abelian
3-cocycle `ζ = (ω, c)` gives a braided fusion category in which `g ↦ δ_g` identifies `G` with
the group of simple objects; every braided fusion category with such an identification is
equivalent to one of these, by a braided equivalence carrying the simple object of `g` to `δ_g`;
and two of these are equivalent in this way exactly when their cocycles have the same class in
`H³_ab(G, kˣ)`.  Consequently, with the identification forgotten, two of these are braided
equivalent exactly when their classes lie in one orbit of the action of `Aut G`: so the braided
equivalence classes of categories whose group of simple objects is isomorphic to `G` correspond
to `H³_ab(G, kˣ) / Aut G`.

Convention: `B³_ab` takes `c(a, b) = κ(b, a) / κ(a, b)` next to `ω = dκ`; the printed `κ(a, b) / κ(b, a)`, as we read it, is no cocycle in general, so the formula taken here differs, as in `groupCohomology.mulAbelianCoboundaries₃`.

Catalogue: qt-thm-w-braided-pointed-fusion-categories-over-a-fixed-g
First proved or stated (we believe): Joyal, Street (1993), Braided tensor categories. -/
theorem pointedBraidedFusion_classified_by_abelianCohomology (k : Type w) [Field k]
    [IsAlgClosed k] (G : Type x) [CommGroup G] [Finite G] :
    (∀ ζ : mulAbelianCocycles₃ G kˣ,
      IsFusion k (AbelianCocycleCategory k ζ) ∧ IsGroupOfSimples fun g : G => delta ζ g) ∧
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [BraidedCategory C] (φ : G → C), IsFusion k C → IsGroupOfSimples φ →
      ∃ (ζ : mulAbelianCocycles₃ G kˣ) (F : C ⥤ AbelianCocycleCategory k ζ)
        (_ : F.Braided), IsBraidedEquivalence k F ∧
          ∀ g, Nonempty (F.obj (φ g) ≅ delta ζ g)) ∧
    (∀ ζ ζ' : mulAbelianCocycles₃ G kˣ,
      (∃ (F : AbelianCocycleCategory k ζ ⥤ AbelianCocycleCategory k ζ') (_ : F.Braided),
          IsBraidedEquivalence k F ∧ ∀ g, Nonempty (F.obj (delta ζ g) ≅ delta ζ' g)) ↔
        Eq (α := mulAbelianCohomology₃ G kˣ) (QuotientGroup.mk ζ) (QuotientGroup.mk ζ')) ∧
    ∀ ζ ζ' : mulAbelianCocycles₃ G kˣ,
      IsBraidedEquivalent k (AbelianCocycleCategory k ζ) (AbelianCocycleCategory k ζ') ↔
        ∃ f : MulAut G, mulAbelianCohomology₃.comap f.toMonoidHom (QuotientGroup.mk ζ') =
          (QuotientGroup.mk ζ : mulAbelianCohomology₃ G kˣ) := sorry

/-- Pointed braided fusion categories over an algebraically closed field up to braided
equivalence correspond to pre-metric groups up to isomorphism: each category has a pre-metric
group, two categories are braided equivalent exactly when their pre-metric groups are
isomorphic, and every pre-metric group occurs.

Catalogue: qt-thm-w-pointed-braided-fusion-categories-correspond-to
First proved or stated (we believe): Joyal, Street (1993), Braided tensor categories. -/
theorem pointedBraidedFusion_classified_by_preMetricGroup (k : Type w) [Field k]
    [IsAlgClosed k] :
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [BraidedCategory C], IsFusion k C → IsPointed C →
      ∃ P : PreMetricGroup.{0} kˣ, IsPreMetricGroupOf k C P) ∧
    (∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
      [BraidedCategory C] (D : Type u') [Category.{v'} D] [Preadditive D] [Linear k D]
      [MonoidalCategory D] [BraidedCategory D], IsFusion k C → IsPointed C → IsFusion k D →
      IsPointed D → ∀ (P : PreMetricGroup.{x} kˣ) (P' : PreMetricGroup.{x} kˣ),
        IsPreMetricGroupOf k C P → IsPreMetricGroupOf k D P' →
          (IsBraidedEquivalent k C D ↔ Nonempty (P.form.IsometryEquiv P'.form))) ∧
    ∀ P : PreMetricGroup.{x} kˣ,
      ∃ (C : Type (max 1 x)) (_ : Category.{w} C) (_ : Preadditive C) (_ : Linear k C)
        (_ : MonoidalCategory C) (_ : BraidedCategory C),
        IsFusion k C ∧ IsPointed C ∧ IsPreMetricGroupOf k C P := sorry

/-- A pointed braided fusion category over an algebraically closed field of characteristic zero
has trivial Müger centre if and only if the quadratic form of its pre-metric group is
non-degenerate, that is, if and only if its polar form is an isomorphism onto the characters.

Catalogue: qt-thm-w-non-degeneracy-of-a-pointed-braided-fusion-categ
First proved or stated (we believe): Joyal, Street (1993), Braided tensor categories [classification by quadratic forms]; Drinfeld, Gelaki, Nikshych, Ostrik (2007), Group-theoretical properties of nilpotent modular categories [criterion for modularity, stated as known]; Drinfeld, Gelaki, Nikshych, Ostrik (2010), On braided fusion categories I [form for centralisers]. -/
theorem hasTrivialMugerCenter_iff_polarNondegenerate (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] (hC : IsFusion k C) (hp : IsPointed C) :
    (∃ P : PreMetricGroup.{0} kˣ, IsPreMetricGroupOf k C P) ∧
      ∀ P : PreMetricGroup.{x} kˣ, IsPreMetricGroupOf k C P →
        (HasTrivialMugerCenter C ↔ P.form.PolarNondegenerate) ∧
          (P.form.PolarNondegenerate ↔ Function.Bijective P.form.polarBilin) := sorry

end TensorCat
