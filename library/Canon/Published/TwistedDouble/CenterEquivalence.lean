/-
The Drinfeld centre of twisted graded vector spaces and the modules over the twisted quantum double.
-/
import Canon.Lemmas.Links.TensorCategory.OppositeFunctor
import Canon.Lemmas.Links.TwistedDouble.CenterModule
import Canon.Lemmas.TensorCat.DualBraidedEquivalence
import Canon.Lemmas.TensorCat.VecG.Rigid
import Canon.TensorCat.DrinfeldCenter.Rigid

/-!
# The braided equivalence of the centre with modules over the twisted quantum double

For a finite group `G` and a normalised 3-cocycle `ω`, the Drinfeld centre of `Vec_G^ω` is braided
equivalent to the category of modules over the twisted quantum double `D^ω(G)`. The module of an
object consists of the linear functions on its dual.

* `Published.TwistedDouble.centerRepFunctor`: the equivalence, as a braided functor.
-/

universe u v

open CategoryTheory MonoidalCategory TensorCat groupCohomology

noncomputable section

namespace Published.TwistedDouble

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
  {ω : mulCocycles₃ G kˣ} (hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c)

/-- The *braided equivalence* of the Drinfeld centre of `Vec_G^ω` with the category of modules over
the twisted quantum double `D^ω(G)`, as a functor. It sends an object `X` to the linear functions on
the dual of `X`, on which `D^ω(G)` acts by the half-braiding, and a morphism to the composition of
functions with the dual morphism.

See more: naidu-nikshych-lagrangian-subcategories-braided p.2
Convention: over any field, for a normalised 3-cocycle; the functions on the dual of `X` take the place of `X` itself, because in `TwistedQuantumDouble.Rep` the associator of modules carries `ω⁻¹`. -/
def centerRepFunctor :
    DrinfeldCenter (VecG k ω) ⥤ TwistedQuantumDouble.Rep (onTriples ω) hω where
  obj X := centerModule hω Xᘁ
  map f := (centerModuleFunctor hω).map (fᘁ).op
  map_id X := by
    rw [rightAdjointMate_id]
    exact (centerModuleFunctor hω).map_id _
  map_comp f g := by
    rw [comp_rightAdjointMate]
    exact (centerModuleFunctor hω).map_comp _ _

/-- The functor from the centre to modules respects tensor products and braidings. -/
instance : (centerRepFunctor hω).Braided :=
  let _ := OppositeFunctor.opOpBraided (C := DrinfeldCenter (VecG k ω))
  let _ := OppositeFunctor.opBraided
    (rightDualOpFunctor (DrinfeldCenter (VecG k ω)) ⋙ unmopFunctor _)
  inferInstanceAs (opOp (DrinfeldCenter (VecG k ω)) ⋙
    (rightDualOpFunctor _ ⋙ unmopFunctor _).op ⋙ centerModuleFunctor hω).Braided

end Published.TwistedDouble
