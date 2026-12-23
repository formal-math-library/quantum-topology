/-
The action of orientation-preserving mapping classes on the fundamental group.
-/
import Canon.Surface.DehnNielsenBaer
import Canon.Surface.Homeotopy

/-!
# The outer action of the mapping class group

The mapping class group `Mod(S)` of orientation-preserving homeomorphisms maps to the extended
mapping class group by forgetting the orientation, and from there to the outer automorphisms of
the fundamental group.

## Main definitions

* `Surface.HomeoMod.toExtended`: the map to the extended mapping class group.
* `Surface.HomeoMod.outerAction`: the homomorphism `Mod(S) → Out(π₁(S, x))`.
-/

open scoped Manifold

namespace Surface.HomeoMod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  (o : Manifold.Orientation I S)

/-- The homomorphism from the mapping class group to the extended mapping class group: a class
goes to the class of its representatives among all homeomorphisms. -/
def toExtended : HomeoMod o (∅ : Set S) →* Homeomorph.MappingClassGroup S :=
  QuotientGroup.map (Homeomorph.isotopicToOne (homeoGroup o ∅))
    (Homeomorph.isotopicToOne (⊤ : Subgroup (S ≃ₜ S))) (Subgroup.inclusion le_top)
    fun _ hf => Homeomorph.mem_isotopicToOne.2 <| by
      obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hf
      exact Homeomorph.isotopicThrough_iff.2
        ⟨F, h0, h1, fun t => (hF t).imp fun _ hk => ⟨Subgroup.mem_top _, hk.2⟩⟩

/-- The **action of the mapping class group** `Mod(S)` on the fundamental group at `x` by outer
automorphisms: the class of an orientation-preserving homeomorphism `f` goes to the class of
`a ↦ γ · (f ∘ a) · γ⁻¹`, for a path `γ` from `x` to `f x`, modulo inner automorphisms.

See more: goldman-symplectic-nature p.2
See more: hain-looijenga-mapping-class-groups p.5
Convention: `Mod(S)` is the isotopy classes of orientation-preserving homeomorphisms, on a surface the components of the orientation-preserving diffeomorphism group; a boundary of `S` is fixed pointwise; classes act on loops at `x` by composition, conjugated by a path from `x` to its image. -/
noncomputable def outerAction [PathConnectedSpace S] (x : S) :
    HomeoMod o (∅ : Set S) →* OuterMulAut (FundamentalGroup.Concat S x) :=
  (Homeomorph.MappingClassGroup.toOuterMulAut x).comp (toExtended o)

end Surface.HomeoMod
