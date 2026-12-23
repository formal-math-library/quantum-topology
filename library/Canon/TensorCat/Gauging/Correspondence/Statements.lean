/-
Equivariantization and de-equivariantization are inverse equivalences of bicategories.
-/
import Canon.TensorCat.Gauging.Correspondence
import Canon.CategoryTheory.Bicategory.Transformation
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Equivariantization and de-equivariantization are inverse 2-equivalences

Over an algebraically closed field of characteristic zero, braided `G`-crossed fusion categories
and braided fusion categories containing `Rep(G)` form biequivalent bicategories, `G` finite.
-/

noncomputable section

namespace TensorCat

open CategoryTheory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Bicategory

universe w u

/-- **Equivariantization and de-equivariantization are inverse 2-equivalences.** For `k`
algebraically closed with `CharZero k` and a finite group `G`, the equivariantization extends to
a pseudofunctor `Φ` from braided `G`-crossed fusion categories to braided fusion categories
containing `Rep(G)`, it is an equivalence of bicategories, the de-equivariantization extends to
a pseudofunctor `Ψ` the other way, and both composites are equivalent, as pseudofunctors, to the
identities.

Convention: categories have morphism sets in the universe of `k`.

Catalogue: qt-thm-w-equivariantisation-and-de-equivariantisation-are
First proved or stated (we believe): Müger (2004), Galois extensions of braided tensor categories and braided crossed G-categories [one direction]; Kirillov (2004), On G-equivariant modular categories [reverse direction]; Drinfeld, Gelaki, Nikshych, Ostrik (2010), On braided fusion categories I [as a 2-equivalence]. -/
theorem equivariantization_deEquivariantization_inverse (k : Type w) [Field k] [IsAlgClosed k]
    [CharZero k] (G : Type w) [Group G] [Finite G] :
    ∃ (Φ : BraidedGCrossedFusion.{w, w, w, max u w} k G ⥤ᵖ
          BraidedFusionContainingRep.{w, w, max u w} k G)
      (Ψ : BraidedFusionContainingRep.{w, w, max u w} k G ⥤ᵖ
          BraidedGCrossedFusion.{w, w, w, max u w} k G),
      IsEquivariantizationFunctor Φ ∧ (∀ Y, (Ψ.obj Y).IsDeEquivariantizationOf Y) ∧
        Φ.IsEquivalence ∧
          Bicategory.Equivalent (_ ⥤ᵖ _) (Pseudofunctor.id _) (Φ.comp Ψ) ∧
            Bicategory.Equivalent (_ ⥤ᵖ _) (Pseudofunctor.id _) (Ψ.comp Φ) :=
  sorry

end TensorCat

end
