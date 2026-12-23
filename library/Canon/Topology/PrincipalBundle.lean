import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# Principal bundles

A map `π : P → X` from a space `P` with an action of a group `G` carrying a topology is a
principal `G`-bundle when `P` is, locally over `X`, the product of the base with `G`, the
changes of local trivialisation being left translations of `G`. The right action `p · g` of
the group on the total space is written as the left action `g⁻¹ • p`.

## Main definitions

* `IsPrincipalBundle G π`: every point of `X` lies in the base set of a local trivialisation
  of `π` with fibre `G` that carries the action of `g` to right multiplication by `g⁻¹`.
* `PrincipalBundleB G X`: a principal `G`-bundle over `X` as an object, a space with an action
  of `G` and a map to `X` that is a principal `G`-bundle.

## Main results

* `IsPrincipalBundle.exists_leftChart`, `IsPrincipalBundle.of_leftChart`: for a group with
  continuous inversion, the same bundles are given by local trivialisations that carry the
  action of `g` to left multiplication by `g`.
* `IsPrincipalBundle.continuousSMul`: the action is jointly continuous.
-/

/-- The map `π : P → X` is a principal `G`-bundle for the action of `G` on `P`: every point
of the base has a neighbourhood `U` over which `π` is trivialised by a local homeomorphism
`e : π ⁻¹' U ≃ U × G` over `U` that carries the action of `g` to right multiplication by
`g⁻¹` on the second factor. Two such trivialisations differ over a point of the base by a
left translation of `G`, so `π` is a fibre bundle with fibre `G` whose structure group is `G`
acting on itself by left translations, and `p · g = g⁻¹ • p` is the right action of `G` on
the total space that these trivialisations define.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.97.
See more: Cohen, Bundles, Manifolds, and Homotopy, Definition 2.5; Freed, Differential geometry,
Definition 9.33
Convention: the right action p · g of the group on the total space is written as the left action g⁻¹ • p; the local trivialisations are those that carry it to right multiplication on the group. -/
def IsPrincipalBundle (G : Type*) [Group G] [TopologicalSpace G] {P X : Type*}
    [TopologicalSpace P] [TopologicalSpace X] [MulAction G P] (π : P → X) : Prop :=
  ∀ x : X, ∃ e : Bundle.Trivialization G π, x ∈ e.baseSet ∧
    ∀ p ∈ e.source, ∀ g : G, g • p ∈ e.source ∧ e (g • p) = ((e p).1, (e p).2 * g⁻¹)

namespace IsPrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] {P X : Type*}
  [TopologicalSpace P] [TopologicalSpace X] [MulAction G P] {π : P → X}

/-- Around every point of the base, a principal bundle for a group with continuous inversion
has a local trivialisation that carries the action of `g` to left multiplication by `g` on
the second factor: a trivialisation of the definition followed by the inversion of `G`. -/
theorem exists_leftChart [ContinuousInv G] (h : IsPrincipalBundle G π) (x : X) :
    ∃ e : Bundle.Trivialization G π, x ∈ e.baseSet ∧
      ∀ p ∈ e.source, ∀ g : G, g • p ∈ e.source ∧ e (g • p) = ((e p).1, g * (e p).2) := by
  obtain ⟨e, hx, he⟩ := h x
  refine ⟨e.transFiberHomeomorph (Homeomorph.inv G), hx, fun p hp g => ?_⟩
  obtain ⟨h1, h2⟩ := he p hp g
  refine ⟨h1, ?_⟩
  rw [Bundle.Trivialization.transFiberHomeomorph_apply,
    Bundle.Trivialization.transFiberHomeomorph_apply, h2]
  simp

/-- A map that has, around every point of the base, a local trivialisation carrying the
action of `g` to left multiplication by `g` on the second factor is a principal bundle, for
a group with continuous inversion. -/
theorem of_leftChart [ContinuousInv G]
    (h : ∀ x : X, ∃ e : Bundle.Trivialization G π, x ∈ e.baseSet ∧
      ∀ p ∈ e.source, ∀ g : G, g • p ∈ e.source ∧ e (g • p) = ((e p).1, g * (e p).2)) :
    IsPrincipalBundle G π := by
  intro x
  obtain ⟨e, hx, he⟩ := h x
  refine ⟨e.transFiberHomeomorph (Homeomorph.inv G), hx, fun p hp g => ?_⟩
  obtain ⟨h1, h2⟩ := he p hp g
  refine ⟨h1, ?_⟩
  rw [Bundle.Trivialization.transFiberHomeomorph_apply,
    Bundle.Trivialization.transFiberHomeomorph_apply, h2]
  simp

open Topology Filter in
/-- The action on the total space of a principal bundle is jointly continuous when the
multiplication and the inversion of the group are continuous. -/
theorem continuousSMul [ContinuousMul G] [ContinuousInv G] (h : IsPrincipalBundle G π) :
    ContinuousSMul G P := by
  refine ⟨continuous_iff_continuousAt.mpr ?_⟩
  rintro ⟨g₀, p₀⟩
  obtain ⟨e, hx, he⟩ := h.exists_leftChart (π p₀)
  have hp₀ : p₀ ∈ e.source := e.mem_source.mpr hx
  have hsrc : ∀ᶠ q : G × P in 𝓝 (g₀, p₀), q.2 ∈ e.source :=
    continuousAt_snd.eventually (e.open_source.mem_nhds hp₀)
  have hformula : ∀ᶠ q : G × P in 𝓝 (g₀, p₀),
      e.toOpenPartialHomeomorph.symm ((e q.2).1, q.1 * (e q.2).2) = q.1 • q.2 := by
    filter_upwards [hsrc] with q hq
    obtain ⟨hgq, heq⟩ := he q.2 hq q.1
    rw [← heq]
    exact e.toOpenPartialHomeomorph.left_inv hgq
  refine ContinuousAt.congr ?_ hformula
  have he₀ : ContinuousAt (fun q : G × P => e q.2) (g₀, p₀) :=
    (e.continuousAt hp₀).comp continuousAt_snd
  have hmap : ContinuousAt (fun q : G × P => ((e q.2).1, q.1 * (e q.2).2)) (g₀, p₀) :=
    (continuousAt_fst.comp he₀).prodMk (continuousAt_fst.mul (continuousAt_snd.comp he₀))
  have htarget : ((e p₀).1, g₀ * (e p₀).2) ∈ e.target := by
    rw [e.mem_target, e.coe_fst hp₀]
    exact hx
  exact ContinuousAt.comp (g := e.toOpenPartialHomeomorph.symm)
    (e.toOpenPartialHomeomorph.symm.continuousAt htarget) hmap

end IsPrincipalBundle

/-- A principal `G`-bundle over the space `X`: a space `TotalSpace` with an action of the
group `G` and a map `proj` to `X` such that every point of `X` has a neighbourhood over
which `TotalSpace` is the product of that neighbourhood with `G`, an element `g` acting by
right multiplication by `g⁻¹` on the second factor, so that the changes of local
trivialisation are left translations of `G`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.97.
See more: Cohen, Bundles, Manifolds, and Homotopy, Definition 2.5; Freed, Differential geometry,
Definition 9.33
Convention: the right action p · g of the group on the total space is written as the left action g⁻¹ • p. -/
structure PrincipalBundleB (G : Type*) [Group G] [TopologicalSpace G] (X : Type*)
    [TopologicalSpace X] where
  /-- The total space of the bundle. -/
  TotalSpace : Type*
  /-- The topology of the total space. -/
  [topologicalSpace : TopologicalSpace TotalSpace]
  /-- The action of the group on the total space. -/
  [mulAction : MulAction G TotalSpace]
  /-- The projection to the base. -/
  proj : TotalSpace → X
  /-- The projection is locally the projection of a product with the group, equivariantly. -/
  isPrincipalBundle : IsPrincipalBundle G proj

namespace PrincipalBundleB

variable {G : Type*} [Group G] [TopologicalSpace G] {X : Type*} [TopologicalSpace X]

/-- The topology of the total space of a principal bundle. -/
instance instTopologicalSpaceTotalSpace (P : PrincipalBundleB G X) :
    TopologicalSpace P.TotalSpace :=
  P.topologicalSpace

/-- The action of the group on the total space of a principal bundle. -/
instance instMulActionTotalSpace (P : PrincipalBundleB G X) : MulAction G P.TotalSpace :=
  P.mulAction

/-- The action on the total space of a principal bundle for a group with continuous
multiplication and inversion is jointly continuous. -/
instance instContinuousSMul [ContinuousMul G] [ContinuousInv G] (P : PrincipalBundleB G X) :
    ContinuousSMul G P.TotalSpace :=
  P.isPrincipalBundle.continuousSMul

end PrincipalBundleB
