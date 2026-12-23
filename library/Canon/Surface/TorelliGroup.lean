/-
The Torelli group of an oriented surface.
-/
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.CategoryTheory.Endomorphism
import Canon.Surface.MappingClassGroup
import Canon.Lemmas.SingularHomology.Basic

/-!
# The Torelli group of an oriented surface

The mapping class group of an oriented surface `S` acts on the first homology group
`H₁(S; ℤ)`: a diffeomorphism of `S` induces an automorphism of this group, diffeomorphisms that
are isotopic induce the same automorphism, and so there is a homomorphism from the mapping class
group to the group of automorphisms of `H₁(S; ℤ)`.  The Torelli group is the kernel of this
homomorphism, the subgroup of the mapping classes that fix every element of `H₁(S; ℤ)`.

For a closed surface of genus `g` the automorphisms that arise preserve the intersection
product, so that in a symplectic basis of `H₁(S; ℤ)` the homomorphism is the one to
`Sp(2g, ℤ)`.

## Main definitions

* `Surface.torelliGroup.homology`: the functor `X ↦ H₁(X; ℤ)`.
* `Surface.torelliGroup.action o`: the homomorphism from the mapping class group
  `Surface.Mod o ∅` to the group of automorphisms of `H₁(S; ℤ)`.
* `Surface.torelliGroup o`: the Torelli group of the oriented surface, a subgroup of its mapping
  class group `Surface.Mod o ∅`.
-/

universe u

open scoped Manifold ContDiff
open CategoryTheory AlgebraicTopology

noncomputable section

namespace Surface

/-- The functor `X ↦ H₁(X; ℤ)` from spaces to abelian groups, written as modules over `ℤ`: the
first singular homology group with integer coefficients. -/
def torelliGroup.homology : TopCat.{u} ⥤ ModuleCat.{u} ℤ :=
  (singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type u} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- The homomorphism from the group of orientation-preserving diffeomorphisms of `S` to the
group of automorphisms of `H₁(S; ℤ)` that sends a diffeomorphism to the automorphism which it
induces. -/
def torelliGroup.diffeoAction :
    diffeoGroup o (∅ : Set S) →* Aut (torelliGroup.homology.obj (TopCat.of S)) :=
  (torelliGroup.homology.mapAut (TopCat.of S)).comp
    ({  toFun := fun f => TopCat.isoOfHomeo (f : S ≃ₜ S)
        map_one' := rfl
        map_mul' := fun _ _ => rfl } : diffeoGroup o (∅ : Set S) →* Aut (TopCat.of S))

/-- A diffeomorphism that is isotopic to the identity induces the identity of `H₁(S; ℤ)`: an
isotopy is a homotopy, and homotopic maps induce the same map on homology. -/
theorem torelliGroup.smoothIsotopicToOne_le_ker :
    smoothIsotopicToOne o (∅ : Set S) ≤ (torelliGroup.diffeoAction o).ker := by
  intro f hf
  obtain ⟨F, -, hs, h0, h1⟩ := hf
  have hc : Continuous (fun p : ℝ × S => F p.1 p.2) := hs.continuous
  rw [MonoidHom.mem_ker]
  ext : 1
  refine (singularHomologyFunctor_map_eq_of_homotopic _ _ ⟨⟨⟨fun p => F (p.1 : ℝ) p.2, ?_⟩,
    ?_, ?_⟩⟩).trans (torelliGroup.homology.map_id _)
  · exact hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · intro x
    change F ((0 : unitInterval) : ℝ) x = f.1 x
    rw [Set.Icc.coe_zero, h0]
  · intro x
    change F ((1 : unitInterval) : ℝ) x = x
    rw [Set.Icc.coe_one, h1]
    rfl

/-- The action of the mapping class group on the first homology: the homomorphism from the
mapping class group of `S` to the group of automorphisms of `H₁(S; ℤ)` that sends the class of
a diffeomorphism to the automorphism which the diffeomorphism induces. -/
def torelliGroup.action : Mod o (∅ : Set S) →* Aut (torelliGroup.homology.obj (TopCat.of S)) :=
  QuotientGroup.lift (smoothIsotopicToOne o ∅) (torelliGroup.diffeoAction o)
    (torelliGroup.smoothIsotopicToOne_le_ker o)

/-- The **Torelli group** of the oriented surface `S`: the subgroup of the mapping class group
of `S`, the group `Surface.Mod o ∅` of orientation-preserving diffeomorphisms modulo isotopy,
that consists of the mapping classes which fix every element of the first homology group
`H₁(S; ℤ)`.  It is the kernel of the homomorphism from the mapping class group to the group of
automorphisms of `H₁(S; ℤ)`, which for a closed surface of genus `g` and a symplectic basis of
`H₁(S; ℤ)` is the homomorphism to `Sp(2g, ℤ)`.

See more: bcgp-non-semisimple-tqft p.46
See more: bcgp-non-semisimple-tqft p.46
Convention: stated for every oriented smooth manifold in Mathlib's sense, closed or not and of any genus; the source's surfaces are the closed connected ones; the homomorphism goes to all automorphisms of `H₁(S; ℤ)`, a symplectic basis not being chosen. -/
def torelliGroup : Subgroup (Mod o (∅ : Set S)) :=
  (torelliGroup.action o).ker

end Surface
