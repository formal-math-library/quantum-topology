import Canon.Topology.Homotopy.NDRPair
import Mathlib.Topology.Algebra.Monoid

universe u

open unitInterval

namespace Whiskered

variable {G : Type u} [TopologicalSpace G]

/-- The map `toProd : G′ → G × I` is multiplicative: `toProd (a * b) = toProd a * toProd b`, the
right-hand product being that of the monoid `G × I`. The same identity is proved inside the
`Monoid` instance of `Canon.Topology.Homotopy.NDRPair`, where it is local; it is proved again here
because the instance `Whiskered.continuousMul` reads it.
Not claimed here: that `toProd` is a topological embedding or a closed map.

See more: May, The geometry of iterated loop spaces, Definition A.8(ii).
Catalogue: ht-def-whiskered-continuous-mul -/
theorem toProd_mul [Monoid G] (a b : Whiskered (1 : G)) :
    toProd (a * b) = toProd a * toProd b := by
  induction a using Quot.ind; induction b using Quot.ind
  rename_i a b; rcases a with g | s <;> rcases b with g' | s' <;> refine Prod.ext ?_ ?_
  all_goals first
    | rfl
    | exact (mul_one _).symm
    | exact (one_mul _).symm
    | exact (mul_zero _).symm
    | exact (zero_mul _).symm

/-- The map `toProd : G′ → G × I` is inducing: the quotient topology of `G′` is the topology
induced from the product topology of `G × I`. An open `W ⊆ G′` with preimages `U = ι⁻¹ W ⊆ G` and
`V ⊆ I` along the whisker is `toProd⁻¹(U × V)` if `1 ∈ U` (then `0 ∈ V`), and
`toProd⁻¹(U × I ∪ G × V)` if `1 ∉ U` (then `0 ∉ V`). Here `G` is any topological space with a
point `1`; no separation hypothesis is used.
Not claimed here: that `toProd` is injective, a closed map, or a closed embedding.

See more: May, The geometry of iterated loop spaces, Definition A.8(ii).
Catalogue: ht-def-whiskered-continuous-mul -/
theorem isInducing_toProd [One G] : Topology.IsInducing (toProd (G := G)) := by
  refine ⟨le_antisymm (continuous_iff_le_induced.1 toProd.continuous) ?_⟩
  intro W hW
  have e : incl (1 : G) 1 = whisker 1 0 := Quot.sound ⟨rfl, rfl⟩
  have hU : IsOpen (incl (1 : G) ⁻¹' W) := hW.preimage (incl 1).continuous
  have hV : IsOpen (whisker (1 : G) ⁻¹' W) := hW.preimage (whisker 1).continuous
  by_cases h1 : incl (1 : G) 1 ∈ W
  · have h0 : whisker (1 : G) 0 ∈ W := by rwa [← e]
    refine isOpen_induced_iff.2 ⟨_, hU.prod hV, Set.ext fun w ↦ ?_⟩
    induction w using Quot.ind with
    | mk a =>
      rcases a with g | s
      · exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h0⟩⟩
      · exact ⟨fun h ↦ h.2, fun h ↦ ⟨h1, h⟩⟩
  · have h0 : whisker (1 : G) 0 ∉ W := fun h ↦ h1 (by rwa [e])
    refine isOpen_induced_iff.2
      ⟨_, (hU.prod isOpen_univ).union (isOpen_univ.prod hV), Set.ext fun w ↦ ?_⟩
    induction w using Quot.ind with
    | mk a =>
      rcases a with g | s
      · exact ⟨fun h ↦ Or.elim h (fun h ↦ h.1) fun h ↦ (h0 h.2).elim,
          fun h ↦ Or.inl ⟨h, Set.mem_univ _⟩⟩
      · exact ⟨fun h ↦ Or.elim h (fun h ↦ (h1 h.1).elim) fun h ↦ h.2,
          fun h ↦ Or.inr ⟨Set.mem_univ _, h⟩⟩

/-- The *whiskered topological monoid* `G′ = G ∨ I` of a topological monoid `G : Type u`: the
product of the whiskered monoid `Whiskered (1 : G)` (identity `Whiskered.pt 1`, that is `1 ∈ I`)
is jointly continuous, so `G′` is a topological monoid. It takes exactly `[Monoid G]` and
`[ContinuousMul G]` besides the topology of `G`.
Continuity is for Mathlib's product topology on `G′ × G′`, where `G′` has the quotient topology of
`G ⊔ I`, and the hypothesis on `G` is continuity for Mathlib's product topology on `G × G`. May's
product is the compactly generated one: May's statement is recovered only where the two products
agree, e.g. for `G` locally compact Hausdorff or first countable Hausdorff. A monoid of May's
whose product is continuous on the compactly generated product `G ×ₖ G` alone is not covered.
Not assumed: that `G` is compactly generated or Hausdorff, or that `{1}` is closed in `G`.
Not claimed here: that `ρ : G′ → G` is a morphism of monoids, that `toProd` is a closed
embedding, or that `(G′, 1)` is an NDR-pair.
Regime: the source assumes `G` is a topological monoid in May's category `U` of compactly
generated Hausdorff spaces, with compactly generated products; here `G` is any topological space
with a monoid structure continuous for the product topology; recovered by specialising `G` to a
compactly generated Hausdorff monoid whose square `G × G` is compactly generated.

See more: May, The geometry of iterated loop spaces, Definition A.8(ii).
Catalogue: ht-def-whiskered-continuous-mul -/
instance continuousMul [Monoid G] [ContinuousMul G] : ContinuousMul (Whiskered (1 : G)) :=
  haveI : ContinuousMul I := ⟨continuous_induced_rng.2 (by
    change Continuous fun p : I × I ↦ (p.1 : ℝ) * p.2
    fun_prop)⟩
  Topology.IsInducing.continuousMul (⟨toProd, toProd_mul⟩ : Whiskered (1 : G) →ₙ* G × I)
    isInducing_toProd

end Whiskered
