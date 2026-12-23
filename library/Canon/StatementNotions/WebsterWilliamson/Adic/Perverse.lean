import Canon.Lemmas.StatementNotions.WebsterWilliamson.SchemePoints
import Canon.StatementNotions.WebsterWilliamson.Adic.ClosedSubstack
import Canon.StatementNotions.WebsterWilliamson.Adic.Perverse.Forget
import Canon.StatementNotions.WebsterWilliamson.Adic.Perverse.Torsion
import Canon.StatementNotions.WebsterWilliamson.Adic.RationalComplex
import Mathlib.Topology.KrullDimension

/-!
# Perverse complexes on a quotient stack

A complex on the quotient of a variety by an affine algebraic group is perverse, if it is perverse
on the variety. The degrees of its cohomology on the closed subvarieties decide about this.

## Main definitions

* `WebsterWilliamson.Adic.IsIrreducibleComplement U`: the complement of `U` is irreducible.
* `WebsterWilliamson.Adic.IsComplementDim U d`: the dimension of the complement of `U` in the space.
* `WebsterWilliamson.Adic.IsPerverse K`: the complex `K` is perverse.
-/

open AlgebraicGeometry CategoryTheory DerivedCategory Limits

noncomputable section

namespace WebsterWilliamson.Adic

open QuotientStack

section

variable {k : Type} [CommRing k] {S : QuotientStack k} (U : OpenPart S)

/-- The closed complement of an open substack is irreducible: it is not empty, and two open
substacks that meet it have an intersection that meets it. -/
def IsIrreducibleComplement : Prop :=
  U.1 ≠ ⊤ ∧ ∀ V W : OpenPart S, V.1 ⊓ W.1 ≤ U.1 → V.1 ≤ U.1 ∨ W.1 ≤ U.1

/-- The points outside an open subspace in a scheme that represents the space. -/
def complement {X : Over (Spec (.of k))}
    (e : S.space ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj X) : Set X.left :=
  {x | ∀ (A : CommAlgCat.{0} k), ∀ y ∈ U.1 A, x ∉ Set.range (e.hom.app A y).left}

/-- The closed complement of an open subspace has the dimension `d` in the space: this is the Krull
dimension of the set of the points outside `U` in a scheme that represents the space. -/
def IsComplementDim (d : ℕ) : Prop :=
  ∃ (X : Over (Spec (.of k))) (e : S.space ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj X),
    topologicalKrullDim (complement U e) = d

/-- The dimension of the complement does not depend on the scheme. -/
theorem topologicalKrullDim_complement_eq {X Y : Over (Spec (.of k))}
    (e : S.space ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj X)
    (i : S.space ≅ (algSpec (.of k)).rightOp ⋙ yoneda.obj Y) :
    topologicalKrullDim (complement U e) = topologicalKrullDim (complement U i) := by
  obtain ⟨f, hf⟩ := exists_over_hom (e.symm ≪≫ i).hom
  obtain ⟨g, hg⟩ := exists_over_hom (i.symm ≪≫ e).hom
  let φ := Scheme.homeoOfIso ((Over.forget _).mapIso ⟨f, g,
    over_hom_ext fun A t ↦ by
      rw [← Category.assoc, hf, hg, Category.comp_id]
      exact congr($((e.symm ≪≫ i).hom_inv_id_app A) t),
    over_hom_ext fun A t ↦ by
      rw [← Category.assoc, hg, hf, Category.comp_id]
      exact congr($((e.symm ≪≫ i).inv_hom_id_app A) t)⟩)
  refine (φ.subtype (p := (· ∈ complement U e)) (q := (· ∈ complement U i)) fun x ↦
    forall_congr' fun A ↦ forall₂_congr fun y _ ↦ not_congr ?_).isHomeomorph.topologicalKrullDim_eq
  have : e.hom.app A y ≫ f = i.hom.app A y :=
    (hf A _).trans (congrArg (i.hom.app A) congr($(e.hom_inv_id_app A) y))
  rw [← this]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, congrArg φ hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, φ.injective hz⟩⟩

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The complex `K` on the quotient of a variety by an affine algebraic group is perverse, if the
complex `For K` on the variety is: every irreducible closed subvariety has a nonempty open part
where, for the inclusion `i` of the subvariety and its dimension `d`, the cohomology sheaves of
`i^* For K` vanish in the degrees above `-d`, and those of `i^! For K` vanish in the degrees below
`-d`. If `K` has a lattice, this holds if and only if `For K` lies in the heart of the perverse
`t`-structure that Beilinson, Bernstein and Deligne define by stratifications
(`FurtherNotions.WebsterWilliamson.isPerverse_iff_isInPerverseHeart`). It is the same to ask their
conditions for all stratifications with smooth irreducible strata where the cohomology is locally
constant (`FurtherNotions.WebsterWilliamson.isPerverse_iff_forall_isPerverseOn`). The sheaves vanish
with coefficients in the algebraic closure of `ℚ_[ℓ]`: a power of `ℓ` kills those of the lattice
(`FurtherNotions.WebsterWilliamson.isPerverse_ofLattice_iff_isZero`). All lattices give the same
(`FurtherNotions.WebsterWilliamson.isPerverse_ofLattice_iff`). Direct summands of perverse complexes are
perverse.

See more: webster-williamson-geometric-construction-colored p.15
See more: webster-williamson-geometric-construction-colored p.10
See more: bbd-faisceaux-pervers p.68
Convention: the dimension is that in the variety, not in the quotient: a complex on the quotient is perverse if and only if it is perverse on the variety. -/
def IsPerverse : ObjectProperty (RationalComplex S F E) :=
  (ObjectProperty.map (fun L ↦ ∀ (U : OpenPart S.spaceStack) (d : ℕ), IsIrreducibleComplement U →
    IsComplementDim U d → ∃ V : OpenPart S.spaceStack, ¬ V.1 ≤ U.1 ∧
      (∀ j > -(d : ℤ), IsTorsion ℓ ((closedRestriction F E U ⋙ Plus.homologyFunctor _ j ⋙
        closedImage F E U ⋙ restriction F E V).obj ((forgetGroup S F E).obj L).obj)) ∧
      ∀ j < -(d : ℤ), IsTorsion ℓ ((closedSupport F E U ⋙ Plus.homologyFunctor _ j ⋙
        closedImage F E U ⋙ restriction F E V).obj ((forgetGroup S F E).obj L).obj))
    (ofLattice S F E)).retractClosure

end WebsterWilliamson.Adic
