import Canon.Lemmas.Links2.LittleDiscs.Category
import Mathlib.AlgebraicTopology.SimplicialCategory.Basic

/-!
# The category of operators of the little discs operad

The operations of the little discs operad, with or without frames, are the morphisms of a category
that is enriched in topological spaces and so in simplicial sets.

## Main definitions

* `Published2.LittleDiscs.Operators ρ hρ`: the objects of the category of operators of the little
  discs with frames in a topological group of isometries.
* `Published2.LittleDiscs.Operators.instSimplicialCategory`: the category of operators.
-/

open CategoryTheory

noncomputable section

namespace Published2.LittleDiscs

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Group G] [TopologicalSpace G]

/-- The *category of operators* of the little discs operad of `E` with frames in the topological
group `G`, which acts on `E` by the linear isometries `ρ`.  Its objects are the natural numbers, `n`
standing for the pointed set `⟨n⟩ = {*, 1, …, n}`, or for `n` discs; a morphism from `m` to `n` is
an operation of the operad from `m` to `n` discs.
For the rotations of `ℝ^k` it is the category of operators of the framed little discs operad, for
the trivial group that of the little discs operad.

See more: lurie-ha p.932
Convention: the frame of a disc is stored as an element of `G`; in the source `G` is `SO(k)`. -/
def Operators (ρ : G →* (E ≃ₗᵢ[ℝ] E)) (_hρ : Continuous fun p : G × E => ρ p.1 p.2) : Type :=
  ℕ

variable {ρ : G →* (E ≃ₗᵢ[ℝ] E)} {hρ : Continuous fun p : G × E => ρ p.1 p.2}

namespace Operators

/-- The composite of two morphisms puts the discs of the first into the discs of the second. -/
instance instCategory : Category.{0} (Operators ρ hρ) where
  Hom m n := Operation E G (Fin m) (Fin n)
  id n := .ofEquiv (.refl (Fin n))
  comp f g := g.comp ρ f
  id_comp f := f.comp_ofEquiv_refl ρ
  comp_id f := f.ofEquiv_refl_comp ρ
  assoc f g h := (Operation.comp_assoc ρ h g f).symm

/-- The morphisms between two objects form the space of operations. -/
instance instTopologicalSpaceHom (m n : Operators ρ hρ) : TopologicalSpace (m ⟶ n) :=
  inferInstanceAs (TopologicalSpace (Operation E G (Fin m) (Fin n)))

variable [ContinuousMul G]

private theorem continuous_comp (l m n : Operators ρ hρ) :
    Continuous fun p : (l ⟶ m) × (m ⟶ n) => p.1 ≫ p.2 :=
  Operation.continuous_uncurry_comp hρ

/-- The category of operators is enriched in topological spaces. -/
instance instEnrichedOrdinaryCategory : EnrichedOrdinaryCategory TopCat.{0} (Operators ρ hρ) where
  Hom m n := TopCat.of (m ⟶ n)
  id n := TopCat.ofHom ⟨fun _ => 𝟙 n, continuous_const⟩
  comp l m n := TopCat.ofHom ⟨fun p => p.1 ≫ p.2, continuous_comp l m n⟩
  id_comp m n := by ext f; exact Category.id_comp (f : m ⟶ n)
  comp_id m n := by ext f; exact Category.comp_id (f : m ⟶ n)
  assoc l m n p := by ext f; exact Category.assoc (f.1 : l ⟶ m) f.2.1 f.2.2
  homEquiv {m n} :=
    { toFun := fun f => TopCat.ofHom ⟨fun _ => f, continuous_const⟩
      invFun := fun g => g PUnit.unit
      left_inv := fun f => rfl
      right_inv := fun g => by ext; rfl }
  homEquiv_id n := rfl
  homEquiv_comp f g := rfl

/-- The **category of operators** of the little discs operad of `E` with frames in the topological
group `G`, which acts on `E` by the linear isometries `ρ`.  A morphism from `m` to `n` is an operation
of the operad from `m` to `n` discs, and a composite puts the discs of the first operation into those
of the second.  It is a simplicial category: the morphisms from `m` to `n` form the singular simplicial
set of the space of operations.  For the rotations of `ℝ^k` it is the category of operators of the
framed little discs operad, for the trivial group that of the little discs operad.

See more: lurie-ha p.932
Convention: the frame of a disc is stored as an element of `G`; in the source `G` is `SO(k)`. -/
instance instSimplicialCategory : SimplicialCategory (Operators ρ hρ) :=
  TransportEnrichment.enrichedOrdinaryCategory (C := Operators ρ hρ) TopCat.toSSet
    SingularUnit.unitHomEquiv (fun _ _ => rfl)

end Operators

end Published2.LittleDiscs

end
