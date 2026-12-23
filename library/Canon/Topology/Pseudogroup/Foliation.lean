import Canon.Topology.Pseudogroup.Manifold
import Mathlib.Algebra.Group.Action.Defs

/-!
# Foliations with a transverse structure

Let `H` be a pseudogroup on a space `N`. On the product `E × N` of a space `E` with `N`, the
homeomorphisms between open subsets that locally have the shape `(x, y) ↦ (f (x, y), g y)` with
`g` in `H` form a pseudogroup. A manifold modelled on this pseudogroup is decomposed into
leaves, which the charts send into the slices `E × {y}`, and the leaves are locally the points
of a space that looks like `N` with the structure that `H` describes: an `H`-foliation. For
`E = ℝⁿ⁻ᵏ`, `N = ℝᵏ` and all homeomorphisms between open subsets of `ℝᵏ` these are the
foliations of codimension `k`, and for the local isometries of hyperbolic `k`-space the
hyperbolic foliations of codimension `k`.

## Main definitions

* `Topology.Pseudogroup.foliated E H`: the pseudogroup on `E × N` of the homeomorphisms between
  open subsets that locally have the shape `(x, y) ↦ (f (x, y), g y)` with `g` in `H`.
* `Topology.Pseudogroup.Foliation E H M`: the `H`-foliations of the space `M` with leaves
  modelled on `E`.
* `Topology.Pseudogroup.Manifold.charts F`: the charts of the atlases of a structure `F`, for a
  foliation its charts.
* `Topology.Pseudogroup.restrictions J N`: the pseudogroup of the restrictions of the elements
  of a group `J` acting on `N` to the open subsets of `N`; a foliation for it has a transverse
  structure modelled on `N` with the group `J`.
-/

namespace Topology.Pseudogroup

open Topology Set OpenPartialHomeomorph

variable {N : Type*} [TopologicalSpace N]

/-- The pseudogroup on `E × N` that a pseudogroup `H` on `N` defines: its members are the
homeomorphisms `φ` between open subsets of `E × N` that locally have the shape
`φ (x, y) = (f (x, y), g y)` with `g` in `H`. That is, each point `z` of the domain of `φ` has
a neighbourhood on which the second coordinate of `φ q` is `g` applied to the second coordinate
of `q`, for a member `g` of `H` whose domain contains the second coordinate of `z`. -/
def foliated (E : Type*) [TopologicalSpace E] (H : Pseudogroup N) : Pseudogroup (E × N) where
  members := {φ | ∀ z ∈ φ.source, ∃ g ∈ H, z.2 ∈ g.source ∧ ∀ᶠ q in 𝓝 z, (φ q).2 = g q.2}
  restr φ hφ W hW _ z hz := by
    rw [restr_source' _ _ hW] at hz
    exact hφ z hz.1
  comp φ₁ h₁ φ₂ h₂ z hz := by
    rw [trans_source] at hz
    obtain ⟨g₂, hg₂, hz₂, e₂⟩ := h₂ z hz.1
    obtain ⟨g₁, hg₁, hz₁, e₁⟩ := h₁ (φ₂ z) hz.2
    refine ⟨g₂.trans g₁, H.comp g₁ hg₁ g₂ hg₂, ?_, ?_⟩
    · rw [trans_source]
      refine ⟨hz₂, ?_⟩
      rw [mem_preimage, ← e₂.self_of_nhds]
      exact hz₁
    · filter_upwards [e₂, (φ₂.continuousAt hz.1).eventually e₁] with q hq hq'
      rw [coe_trans, Function.comp_apply, hq', hq]
      rfl
  symm φ hφ w hw := by
    obtain ⟨g, hg, hz, e⟩ := hφ (φ.symm w) (φ.map_target hw)
    have hw2 : w.2 = g (φ.symm w).2 := by
      rw [← e.self_of_nhds, φ.right_inv hw]
    refine ⟨g.symm, H.symm g hg, ?_, ?_⟩
    · rw [symm_source, hw2]
      exact g.map_source hz
    · have h1 : ∀ᶠ q in 𝓝 w, (φ.symm q).2 ∈ g.source :=
        (continuous_snd.continuousAt.comp (φ.continuousAt_symm hw)).eventually
          (g.open_source.mem_nhds hz)
      filter_upwards [(φ.continuousAt_symm hw).eventually e, φ.open_target.mem_nhds hw, h1]
        with q hq hq' hq''
      rw [φ.right_inv hq'] at hq
      rw [hq, g.left_inv hq'']
  locality φ 𝒰 h𝒰 hφ h z hz := by
    rw [hφ] at hz
    obtain ⟨U, hU, hzU⟩ := hz
    have hsub : U ⊆ φ.source := hφ ▸ subset_sUnion_of_mem hU
    exact h U hU z (by rw [restr_source' _ _ (h𝒰 U hU)]; exact ⟨hsub hzU, hzU⟩)
  eqOnSource φ hφ φ' h z hz := by
    rw [h.source_eq] at hz
    obtain ⟨g, hg, hz', e⟩ := hφ z hz
    refine ⟨g, hg, hz', ?_⟩
    filter_upwards [e, φ.open_source.mem_nhds hz] with q hq hq'
    rw [← hq, h.eqOn (h.source_eq ▸ hq')]

/-- An `H`-foliation of the space `M`, for a pseudogroup `H` on the space `N`, with leaves
modelled on the space `E`: a structure of manifold on `M` for the pseudogroup `foliated E H` of
the homeomorphisms between open subsets of `E × N` that locally have the shape
`(x, y) ↦ (f (x, y), g y)` with `g` in `H`. So `M` is Hausdorff and second countable and
carries a class of atlases of charts in `E × N` whose transition maps all have this shape.

See more: thurston-gt3m-notes p.73; thurston-gt3m-notes p.73
Convention: the leaves are modelled on any topological space `E`, the source's `ℝⁿ⁻ᵏ` being `EuclideanSpace ℝ (Fin (n - k))`, and `N` and `M` may be any topological spaces, where the source takes a `k`-manifold and an `n`-manifold. -/
abbrev Foliation (E : Type*) [TopologicalSpace E] (H : Pseudogroup N) (M : Type*)
    [TopologicalSpace M] : Type _ :=
  (foliated E H).Manifold M

/-- The pseudogroup of the restrictions of the elements of a group `J` that acts on the space
`N` to the open subsets of `N`: its members are the homeomorphisms between open subsets of `N`
that, near each point of their domain, agree with the action of an element of `J`. The element
may vary from point to point, as the locality axiom of a pseudogroup demands. -/
def restrictions (J N : Type*) [Group J] [TopologicalSpace N] [MulAction J N] :
    Pseudogroup N where
  members := {h | ∀ y ∈ h.source, ∃ g : J, ∀ᶠ y' in 𝓝 y, h y' = g • y'}
  restr h hh W hW _ y hy := by
    rw [restr_source' _ _ hW] at hy
    exact hh y hy.1
  comp h₁ hh₁ h₂ hh₂ y hy := by
    rw [trans_source] at hy
    obtain ⟨g₂, e₂⟩ := hh₂ y hy.1
    obtain ⟨g₁, e₁⟩ := hh₁ (h₂ y) hy.2
    refine ⟨g₁ * g₂, ?_⟩
    filter_upwards [e₂, (h₂.continuousAt hy.1).eventually e₁] with y' hy' hy''
    rw [coe_trans, Function.comp_apply, hy'', hy', mul_smul]
  symm h hh y hy := by
    obtain ⟨g, e⟩ := hh (h.symm y) (h.map_target hy)
    refine ⟨g⁻¹, ?_⟩
    filter_upwards [(h.continuousAt_symm hy).eventually e, h.open_target.mem_nhds hy]
      with y' hy' hy''
    rw [h.right_inv hy''] at hy'
    rw [eq_inv_smul_iff, ← hy']
  locality h 𝒰 h𝒰 hh hmem y hy := by
    rw [hh] at hy
    obtain ⟨U, hU, hyU⟩ := hy
    have hsub : U ⊆ h.source := hh ▸ subset_sUnion_of_mem hU
    exact hmem U hU y (by rw [restr_source' _ _ (h𝒰 U hU)]; exact ⟨hsub hyU, hyU⟩)
  eqOnSource h hh h' heq y hy := by
    rw [heq.source_eq] at hy
    obtain ⟨g, e⟩ := hh y hy
    refine ⟨g, ?_⟩
    filter_upwards [e, h.open_source.mem_nhds hy] with y' hy' hy''
    rw [← hy', heq.eqOn (heq.source_eq ▸ hy'')]

/-- The charts of a structure of manifold `F` on the space `X` for a pseudogroup `G`: the
charts of the atlases of the class that `F` holds. -/
def Manifold.charts {H : Type*} [TopologicalSpace H] {G : Pseudogroup H} {X : Type*}
    [TopologicalSpace X] (F : G.Manifold X) : Set (OpenPartialHomeomorph X H) :=
  {φ | ∃ A : G.Atlas X, Quot.mk _ A = F.atlasClass ∧ φ ∈ A.charts}

end Topology.Pseudogroup
