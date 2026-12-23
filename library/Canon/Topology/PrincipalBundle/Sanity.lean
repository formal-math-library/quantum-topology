import Canon.FiniteGauge.PrincipalBundle
import Canon.Topology.OrthonormalFrameBundle
import Canon.Topology.PrincipalBundle
import Canon.Lemmas.Topology.PrincipalBundle
import Canon.Lemmas.Topology.OrthonormalFrameTrivial
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.ZMultiples

/-!
# Tests for principal bundles

Examples: a space equivariantly homeomorphic to `X × G`, a group over a point, and the bundle
of orthonormal frames of a Riemannian vector bundle of rank `n`, for the orthogonal group
`O(n)`. Properties: the projection is invariant, continuous, open and surjective, so that the
base is the space of orbits; the action is free and transitive on fibres, and jointly
continuous for a topological group; two local trivialisations differ over a point of the base
by a left translation of the group, and for a group with continuous inversion the same
bundles are given by local trivialisations carrying the action to left multiplication. For a
discrete group the principal bundles are the
quotient covering maps of Mathlib, and the bundled ones are the principal bundles with
discrete structure group of `FiniteGauge.PrincipalBundleB`; the universal covering `ℝ → ℝ / ℤ`
of the circle is one for the translations by integers, and so is the quotient of a Hausdorff
space by a free action of a finite group. Non-examples: the identity map of a
nontrivial group acting on itself, a point with the trivial action of a nontrivial group, and
no principal bundle for a nontrivial group over a non-empty base has at most one point.
-/

namespace PrincipalBundleSanity

section Properties

/-- The projection of a principal bundle is invariant under the group. -/
theorem map_smul {G : Type*} [Group G] [TopologicalSpace G] {P X : Type*}
    [TopologicalSpace P] [TopologicalSpace X] [MulAction G P] {π : P → X}
    (h : IsPrincipalBundle G π) (g : G) (p : P) : π (g • p) = π p :=
  h.map_smul g p

/-- The group acts freely on the total space of a principal bundle. -/
theorem eq_one_of_smul_eq {G : Type*} [Group G] [TopologicalSpace G] {P X : Type*}
    [TopologicalSpace P] [TopologicalSpace X] [MulAction G P] {π : P → X}
    (h : IsPrincipalBundle G π) (g : G) (p : P) (hg : g • p = p) : g = 1 :=
  h.eq_one_of_smul_eq hg

/-- The fibres of a principal bundle are the orbits of the group. -/
theorem apply_eq_iff {G : Type*} [Group G] [TopologicalSpace G] {P X : Type*}
    [TopologicalSpace P] [TopologicalSpace X] [MulAction G P] {π : P → X}
    (h : IsPrincipalBundle G π) (p q : P) : π p = π q ↔ ∃ g : G, g • p = q :=
  h.apply_eq_iff

/-- Two points in one fibre of a principal bundle differ by exactly one group element. -/
theorem existsUnique_smul_eq {G : Type*} [Group G] [TopologicalSpace G] {P X : Type*}
    [TopologicalSpace P] [TopologicalSpace X] [MulAction G P] {π : P → X}
    (h : IsPrincipalBundle G π) (p q : P) (hpq : π p = π q) : ∃! g : G, g • p = q := by
  obtain ⟨g, hg⟩ := h.exists_smul_eq hpq
  refine ⟨g, hg, fun g' hg' => ?_⟩
  have h1 : (g⁻¹ * g') • p = p := by
    rw [mul_smul, hg', ← hg, inv_smul_smul]
  have h2 := h.eq_one_of_smul_eq h1
  exact (inv_mul_eq_one.mp h2).symm

/-- The projection of a principal bundle is a surjective continuous open map: the base is the
space of orbits of the total space. -/
theorem isOpenQuotientMap {G : Type*} [Group G] [TopologicalSpace G] {P X : Type*}
    [TopologicalSpace P] [TopologicalSpace X] [MulAction G P] {π : P → X}
    (h : IsPrincipalBundle G π) : IsOpenQuotientMap π :=
  h.isOpenQuotientMap

/-- For a topological group, the action on the total space of a principal bundle is jointly
continuous. -/
theorem continuousSMul {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] [MulAction G P] {π : P → X}
    (h : IsPrincipalBundle G π) : ContinuousSMul G P :=
  h.continuousSMul

/-- The structure group acts by left translations: two local trivialisations that carry the
action of `g` to right multiplication by `g⁻¹` differ, over each point `x` of both base sets,
by the left translation by one element `t` of the group. -/
theorem exists_forall_snd_eq_mul {G : Type*} [Group G] [TopologicalSpace G] {P X : Type*}
    [TopologicalSpace P] [TopologicalSpace X] [MulAction G P] {π : P → X}
    (h : IsPrincipalBundle G π) (e e' : Bundle.Trivialization G π)
    (he : ∀ p ∈ e.source, ∀ g : G, e (g • p) = ((e p).1, (e p).2 * g⁻¹))
    (he' : ∀ p ∈ e'.source, ∀ g : G, e' (g • p) = ((e' p).1, (e' p).2 * g⁻¹))
    (x : X) (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet) :
    ∃ t : G, ∀ p : P, π p = x → (e' p).2 = t * (e p).2 := by
  obtain ⟨p₀, hp₀⟩ := h.surjective x
  refine ⟨(e' p₀).2 * ((e p₀).2)⁻¹, fun p hp => ?_⟩
  obtain ⟨g, rfl⟩ := h.exists_smul_eq (hp₀.trans hp.symm)
  have h1 : p₀ ∈ e.source := e.mem_source.mpr (hp₀ ▸ hx)
  have h2 : p₀ ∈ e'.source := e'.mem_source.mpr (hp₀ ▸ hx')
  rw [he p₀ h1 g, he' p₀ h2 g]
  simp

/-- The same bundles in terms of left multiplication: around every point of the base, a
principal bundle for a group with continuous inversion has a local trivialisation that
carries the action of `g` to left multiplication by `g` on the group. -/
theorem exists_leftChart {G : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G]
    {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] [MulAction G P] {π : P → X}
    (h : IsPrincipalBundle G π) (x : X) :
    ∃ e : Bundle.Trivialization G π, x ∈ e.baseSet ∧
      ∀ p ∈ e.source, ∀ g : G, g • p ∈ e.source ∧ e (g • p) = ((e p).1, g * (e p).2) :=
  h.exists_leftChart x

/-- Conversely, for a group with continuous inversion, a map with local trivialisations that
carry the action of `g` to left multiplication by `g` is a principal bundle. -/
theorem of_leftChart {G : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G]
    {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] [MulAction G P] {π : P → X}
    (h : ∀ x : X, ∃ e : Bundle.Trivialization G π, x ∈ e.baseSet ∧
      ∀ p ∈ e.source, ∀ g : G, g • p ∈ e.source ∧ e (g • p) = ((e p).1, g * (e p).2)) :
    IsPrincipalBundle G π :=
  IsPrincipalBundle.of_leftChart h

end Properties

section Examples

/-- A space with a homeomorphism onto `X × G` that carries the action to left multiplication
on the second factor is a principal bundle over `X`, for a group with continuous inversion:
the trivial bundle. -/
theorem of_homeomorph {G : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G]
    {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] [MulAction G P] (f : P ≃ₜ X × G)
    (hf : ∀ (g : G) (p : P), f (g • p) = ((f p).1, g * (f p).2)) :
    IsPrincipalBundle G (fun p => (f p).1) :=
  IsPrincipalBundle.of_homeomorph f hf

/-- A group with continuous inversion acting on itself by left multiplication is a principal
bundle over a point. -/
theorem self_over_point (G : Type*) [Group G] [TopologicalSpace G] [ContinuousInv G] :
    IsPrincipalBundle G (fun _ : G => PUnit.unit) :=
  IsPrincipalBundle.of_homeomorph (Homeomorph.punitProd G).symm (fun _ _ => rfl)

/-- The bundle of orthonormal frames of the trivial bundle with fibre `ℝⁿ` is a principal
bundle for the orthogonal group. -/
theorem frameBundle_trivial (B : Type*) [TopologicalSpace B] (n : ℕ) :
    IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ)
      (Bundle.OrthonormalFrameB.proj :
        Bundle.OrthonormalFrameB n (Bundle.Trivial B (EuclideanSpace ℝ (Fin n))) → B) :=
  IsPrincipalBundle.of_homeomorph (Bundle.OrthonormalFrameB.trivialHomeomorph B n)
    Bundle.OrthonormalFrameB.trivialHomeomorph_smul

/-- The bundle of orthonormal frames of a Riemannian vector bundle of rank `n`, with the
orthogonal group acting on frames, is a principal bundle over the base. -/
theorem frameBundle {B : Type*} [TopologicalSpace B] {n : ℕ} {E : B → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ)
      (Bundle.OrthonormalFrameB.proj : Bundle.OrthonormalFrameB n E → B) :=
  Bundle.OrthonormalFrameB.isPrincipalBundle_proj

end Examples

section Bundled

variable {G : Type*} [Group G] [TopologicalSpace G] {X : Type*} [TopologicalSpace X]

/-- A principal bundle in the sense of `IsPrincipalBundle`, as an object: its total space and
projection are the given ones. -/
def ofIsPrincipalBundle {P : Type*} [TopologicalSpace P] [MulAction G P] {π : P → X}
    (h : IsPrincipalBundle G π) : PrincipalBundleB G X where
  TotalSpace := P
  proj := π
  isPrincipalBundle := h

/-- The projection of the bundled form of a principal bundle is the given map. -/
theorem ofIsPrincipalBundle_proj {P : Type*} [TopologicalSpace P] [MulAction G P] {π : P → X}
    (h : IsPrincipalBundle G π) (p : P) : (ofIsPrincipalBundle h).proj p = π p := rfl

/-- The action on the bundled form of a principal bundle is the given action. -/
theorem ofIsPrincipalBundle_smul {P : Type*} [TopologicalSpace P] [MulAction G P] {π : P → X}
    (h : IsPrincipalBundle G π) (g : G) (p : P) :
    (show (ofIsPrincipalBundle h).TotalSpace from g • p) =
      g • (show (ofIsPrincipalBundle h).TotalSpace from p) := rfl

/-- The projection of a principal bundle is invariant under the group. -/
theorem proj_smul (P : PrincipalBundleB G X) (g : G) (p : P.TotalSpace) :
    P.proj (g • p) = P.proj p :=
  P.isPrincipalBundle.map_smul g p

/-- The group acts freely on the total space of a principal bundle. -/
theorem eq_one_of_smul_eq_of_bundle (P : PrincipalBundleB G X) (g : G) (p : P.TotalSpace)
    (hg : g • p = p) : g = 1 :=
  P.isPrincipalBundle.eq_one_of_smul_eq hg

/-- The fibres of a principal bundle are the orbits of the group. -/
theorem proj_eq_iff (P : PrincipalBundleB G X) (p q : P.TotalSpace) :
    P.proj p = P.proj q ↔ ∃ g : G, g • p = q :=
  P.isPrincipalBundle.apply_eq_iff

/-- The projection of a principal bundle is a surjective continuous open map. -/
theorem isOpenQuotientMap_proj (P : PrincipalBundleB G X) : IsOpenQuotientMap P.proj :=
  P.isPrincipalBundle.isOpenQuotientMap

/-- Every point of the base of a principal bundle for a group with continuous inversion has
a neighbourhood over which the bundle is the product with the group, the group acting by
left multiplication on itself. -/
theorem exists_trivialization [ContinuousInv G] (P : PrincipalBundleB G X) (x : X) :
    ∃ e : Bundle.Trivialization G P.proj, x ∈ e.baseSet ∧
      ∀ p ∈ e.source, ∀ g : G, g • p ∈ e.source ∧ e (g • p) = ((e p).1, g * (e p).2) :=
  P.isPrincipalBundle.exists_leftChart x

/-- For a topological group the action on the total space of a principal bundle is jointly
continuous. -/
theorem continuous_smul_totalSpace [IsTopologicalGroup G] (P : PrincipalBundleB G X) :
    Continuous (fun q : G × P.TotalSpace => q.1 • q.2) :=
  continuous_smul

/-- A group with continuous inversion acting on itself by left multiplication, as a principal
bundle over a point. -/
def selfOverPoint (G : Type*) [Group G] [TopologicalSpace G] [ContinuousInv G] :
    PrincipalBundleB G PUnit where
  TotalSpace := G
  proj := fun _ => PUnit.unit
  isPrincipalBundle := self_over_point G

/-- The projection of the bundle of orthonormal frames of a Riemannian vector bundle of rank
`n` is a principal bundle for the orthogonal group. -/
theorem isPrincipalBundle_orthonormalFrameBundle {B : Type*} [TopologicalSpace B] {n : ℕ}
    {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) (Bundle.orthonormalFrameBundle n E).proj :=
  (Bundle.orthonormalFrameBundle n E).isPrincipalBundle

end Bundled

section Discrete

/-- For a discrete group the principal bundles are exactly the quotient covering maps of
Mathlib: the quotient maps by a free action in which every point has a neighbourhood disjoint
from its other translates. -/
theorem iff_isQuotientCoveringMap {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] [MulAction G P]
    (π : P → X) : IsPrincipalBundle G π ↔ IsQuotientCoveringMap π G :=
  isPrincipalBundle_iff_isQuotientCoveringMap

/-- The projection of a principal bundle for a discrete group is a covering map. -/
theorem isCoveringMap_proj {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    {X : Type*} [TopologicalSpace X] (P : PrincipalBundleB G X) : IsCoveringMap P.proj :=
  P.isPrincipalBundle.isQuotientCoveringMap.isCoveringMap

universe u v

variable {Γ : Type v} [Group Γ] [TopologicalSpace Γᵐᵒᵖ] [DiscreteTopology Γᵐᵒᵖ]
  {X : Type u} [TopologicalSpace X]

/-- A principal bundle with discrete structure group `Γ` in the sense of
`FiniteGauge.PrincipalBundleB`, where `Γ` acts on the right, is a principal bundle for the
opposite group with the discrete topology, with the same total space, action and
projection. -/
def ofFiniteGauge (Q : FiniteGauge.PrincipalBundleB Γ X) : PrincipalBundleB Γᵐᵒᵖ X where
  TotalSpace := Q.TotalSpace
  proj := Q.proj
  isPrincipalBundle := Q.isQuotientCoveringMap.isPrincipalBundle

/-- Conversely a principal bundle for the opposite group with the discrete topology is a
principal bundle with discrete structure group `Γ` in the sense of
`FiniteGauge.PrincipalBundleB`, with the same total space, action and projection. -/
def toFiniteGauge (P : PrincipalBundleB.{v, u, max u v} Γᵐᵒᵖ X) :
    FiniteGauge.PrincipalBundleB Γ X where
  TotalSpace := P.TotalSpace
  proj := P.proj
  isQuotientCoveringMap := P.isPrincipalBundle.isQuotientCoveringMap

/-- Passing to a principal bundle for the opposite group and back gives the same projection. -/
theorem toFiniteGauge_ofFiniteGauge_proj (Q : FiniteGauge.PrincipalBundleB Γ X)
    (p : Q.TotalSpace) : (toFiniteGauge (ofFiniteGauge Q)).proj p = Q.proj p := rfl

end Discrete

section Coverings

open Topology

/-- The universal covering `ℝ → ℝ / ℤ` of the circle is a principal bundle for the group of
the translations by integers, with the discrete topology. -/
theorem addCircle_coe :
    IsPrincipalBundle (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))
      ((↑) : ℝ → UnitAddCircle) :=
  ((AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toMultiplicative _).isPrincipalBundle

/-- A finite group with the discrete topology that acts freely and by homeomorphisms on a
Hausdorff space makes the quotient map to the space of orbits a principal bundle. -/
theorem quotientMk_of_finite {G E : Type*} [Group G] [Finite G] [TopologicalSpace G]
    [DiscreteTopology G] [TopologicalSpace E] [T2Space E] [MulAction G E]
    [ContinuousConstSMul G E] (hfree : ∀ (g : G) (e : E), g • e = e → g = 1) :
    IsPrincipalBundle G (Quotient.mk (MulAction.orbitRel G E)) := by
  refine IsQuotientCoveringMap.isPrincipalBundle
    { toIsQuotientMap := isQuotientMap_quotient_mk'
      continuous_const_smul := ContinuousConstSMul.continuous_const_smul
      apply_eq_iff_mem_orbit := Quotient.eq''
      disjoint := fun e => ?_ }
  have key : ∀ g : G, ∃ U ∈ 𝓝 e, g ≠ 1 → Disjoint ((g • ·) '' U) U := by
    intro g
    by_cases hg : g = 1
    · exact ⟨Set.univ, Filter.univ_mem, fun h => (h hg).elim⟩
    · obtain ⟨V, W, hV, hW, heV, heW, hVW⟩ := t2_separation (fun h => hg (hfree g e h))
      refine ⟨W ∩ (g • ·) ⁻¹' V, Filter.inter_mem (hW.mem_nhds heW)
        (((continuous_const_smul g).isOpen_preimage V hV).mem_nhds heV), fun _ => ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ hgu
      exact Set.disjoint_left.mp hVW hu.2 hgu.1
  choose U hU hdisj using key
  refine ⟨⋂ g, U g, (Filter.iInter_mem).mpr hU, fun g hg => ?_⟩
  by_contra hne
  obtain ⟨_, ⟨u, hu, rfl⟩, hgu⟩ := hg
  exact Set.disjoint_left.mp (hdisj g hne) ⟨u, Set.mem_iInter.mp hu g, rfl⟩
    (Set.mem_iInter.mp hgu g)

end Coverings

section NonExamples

/-- The identity map of a nontrivial group acting on itself by left multiplication is not a
principal bundle: it is not invariant. -/
theorem not_id (G : Type*) [Group G] [TopologicalSpace G] [Nontrivial G] :
    ¬ IsPrincipalBundle G (id : G → G) := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h1 : g * 1 = 1 := h.map_smul g 1
  exact hg (by simpa using h1)

/-- A point with the trivial action of a nontrivial group is not a principal bundle over
itself: the action is not free. -/
theorem not_point (G : Type*) [Group G] [TopologicalSpace G] [Nontrivial G] :
    ¬ IsPrincipalBundle G (fun _ : PUnit => PUnit.unit) := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (h.eq_one_of_smul_eq (g := g) (p := PUnit.unit) rfl)

/-- A principal bundle for a nontrivial group over a non-empty base has more than one point:
each fibre is a copy of the group. -/
theorem not_subsingleton_totalSpace {G : Type*} [Group G] [TopologicalSpace G] [Nontrivial G]
    {X : Type*} [TopologicalSpace X] [Nonempty X] (P : PrincipalBundleB G X) :
    ¬ Subsingleton P.TotalSpace := by
  intro hs
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨p, -⟩ := P.isPrincipalBundle.surjective (Classical.arbitrary X)
  exact hg (P.isPrincipalBundle.eq_one_of_smul_eq (Subsingleton.elim (g • p) p))

end NonExamples

end PrincipalBundleSanity
