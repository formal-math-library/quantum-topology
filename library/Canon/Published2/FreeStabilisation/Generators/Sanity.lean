/-
Tests for the generators of a free stabilisation of a pointed Heegaard diagram.
-/
import Canon.Geometry.Manifold.SymmetricProduct.Coordinates
import Canon.Lemmas.Links2.FreeStabilisation.FreeGenerator
import Canon.Published2.FreeStabilisation.Generators

/-!
# Tests for the generators of a free stabilisation

* The points of `x ⊗ θ` are those of `x` and `θ`.
* Every generator of the enlarged diagram contains exactly one common point of the new circles.
* The enlarged diagram has twice as many generators, and an example has some.
-/

namespace Published2.FreeStabilisation.GeneratorsSanity

open Set Matrix FloerAnalysis HeegaardFloer

variable {D : PointedDiagram} {P : NewPair D}

/-- The generator `x ⊗ θ` consists of the points of `x` and of `θ`. -/
theorem points_generatorEquiv (h : P.IsFree) (x : D.Generator)
    (θ : ↥(range P.lower ∩ range P.upper)) :
    SymmetricProductSpace.points (NewPair.generatorEquiv h (x, θ)).1 =
      θ.1 ::ₘ SymmetricProductSpace.points x.1 :=
  rfl

/-- For every new pair of circles the generator `x ⊗ θ` contains the point `θ`. -/
theorem mem_points_tensor (x : D.Generator) (θ : ↥(range P.lower ∩ range P.upper)) :
    θ.1 ∈ SymmetricProductSpace.points (P.tensor x θ).1 :=
  Multiset.mem_cons_self _ _

/-- Every generator of a free stabilisation is `x ⊗ θ` for exactly one generator `x` of the old
diagram and one common point `θ` of the new circles. -/
theorem existsUnique_tensor (h : P.IsFree) (y : P.diagram.Generator) :
    ∃! x : D.Generator × ↥(range P.lower ∩ range P.upper), P.tensor x.1 x.2 = y :=
  (NewPair.generatorEquiv h).bijective.existsUnique y

/-- A free stabilisation has twice as many generators as the diagram. -/
theorem card_generator (h : P.IsFree) :
    Nat.card P.diagram.Generator = 2 * Nat.card D.Generator := by
  rw [← Nat.card_congr (NewPair.generatorEquiv h), Nat.card_prod,
    Nat.card_coe_set_eq (range P.lower ∩ range P.upper), h.1, mul_comm]

/-- Example. Some diagram has a free stabilisation with two different generators `x ⊗ θ` and
`x ⊗ θ'`. -/
theorem exists_ne : ∃ (D : PointedDiagram) (P : NewPair D) (x : D.Generator)
    (θ θ' : ↥(range P.lower ∩ range P.upper)), P.IsFree ∧ P.tensor x θ ≠ P.tensor x θ' := by
  obtain ⟨D, P, h, ⟨x⟩⟩ := Published2.Links.exists_isFree_generator
  obtain ⟨a, b, hab, hP⟩ := Set.ncard_eq_two.1 h.1
  refine ⟨D, P, x, ⟨a, hP ▸ mem_insert _ _⟩, ⟨b, hP ▸ mem_insert_of_mem _ rfl⟩, h, fun h1 => hab ?_⟩
  exact congrArg (fun y => y.2.1) ((NewPair.generatorEquiv h).injective
    (a₁ := (x, ⟨a, hP ▸ mem_insert _ _⟩)) (a₂ := (x, ⟨b, hP ▸ mem_insert_of_mem _ rfl⟩)) h1)

end Published2.FreeStabilisation.GeneratorsSanity
