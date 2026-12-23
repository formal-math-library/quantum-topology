import Canon.Topology.FiberBundle.Principal
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Homotopy.Contractible

/-!
# Universal principal bundles with a bundled total space

A universal principal bundle of a topological group `G` is presented by its total space `E`: a
contractible space with a free action of `G` such that the orbit map to `E / G` has a numerable
cover of the orbit space by equivariant trivialisations.

## Main definitions

* `UniversalPrincipalBundle.IsNumerable G E`: the orbit map of the `G`-space `E` has a numerable
  cover by equivariant trivialisations.
* `UniversalPrincipalBundle G`: a contractible free `G`-space with such a cover.
* `UniversalPrincipalBundle.base`, `UniversalPrincipalBundle.proj`: the orbit space and orbit map.
* `UniversalPrincipalBundle.toPrincipalBundle`: the principal bundle of the orbit map.

## Main results

* `UniversalPrincipalBundle.exists_localSection`: the orbit map has local sections.
* `UniversalPrincipalBundle.exists_translation`: the translation function `(x, g • x) ↦ g` is
  continuous.
-/

open Bundle MulOpposite Filter
open scoped Topology

universe u v

/-- The orbit map `E → E / G` has a numerable cover by equivariant trivialisations: a locally
finite partition of unity on the orbit space is indexed by local trivialisations `e` with fibre
`G`, each a map of right `G`-spaces for `x · g = g⁻¹ • x`, and the closed support of each member
lies in the base set of its trivialisation.

See more: standard textbooks
Convention: the right action `x · g` is written `g⁻¹ • x`; the numerable cover is given by a subordinate partition of unity indexed by the trivialisations themselves. -/
def UniversalPrincipalBundle.IsNumerable (G : Type u) (E : Type v) [Group G] [TopologicalSpace G]
    [TopologicalSpace E] [MulAction G E] : Prop :=
  ∃ ρ : PartitionOfUnity {e : Trivialization G (Quotient.mk (MulAction.orbitRel G E)) //
      ∀ x ∈ e.source, ∀ g : G, (e (g⁻¹ • x)).2 = (e x).2 * g}
      (Quotient (MulAction.orbitRel G E)),
    ρ.IsSubordinate fun e ↦ e.1.baseSet

/-- A universal principal `G`-bundle, given by its total space `E`: a contractible space with a
free continuous action of `G` whose orbit map `E → E / G` has a numerable cover by equivariant
trivialisations. The bundle is the orbit map, and its base is the orbit space.

See more: standard textbooks
Convention: the right action `x · g` is written on the left as `g⁻¹ • x`; the base is the orbit space itself, not a space homeomorphic to it. -/
structure UniversalPrincipalBundle (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] where
  /-- The total space. -/
  E : Type u
  /-- The topology of the total space. -/
  [topologicalSpace : TopologicalSpace E]
  /-- The action of the group on the total space. -/
  [mulAction : MulAction G E]
  /-- The action is jointly continuous. -/
  [continuousSMul : ContinuousSMul G E]
  /-- The total space is contractible. -/
  [contractibleSpace : ContractibleSpace E]
  /-- The action is free. -/
  free : ∀ (g : G) (x : E), g • x = x → g = 1
  /-- The orbit map has a numerable cover by equivariant trivialisations. -/
  isNumerable : UniversalPrincipalBundle.IsNumerable G E

attribute [instance] UniversalPrincipalBundle.topologicalSpace UniversalPrincipalBundle.mulAction
  UniversalPrincipalBundle.continuousSMul UniversalPrincipalBundle.contractibleSpace

namespace UniversalPrincipalBundle

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (P : UniversalPrincipalBundle G)

/-- The base of a universal principal bundle: the orbit space of its total space. -/
abbrev base : TopCat.{u} := TopCat.of (Quotient (MulAction.orbitRel G P.E))

/-- The orbit map of a universal principal bundle. -/
def proj : TopCat.of P.E ⟶ P.base := TopCat.ofHom ⟨Quotient.mk _, continuous_quotient_mk'⟩

/-- Every point of the base lies in the base set of an equivariant trivialisation. -/
theorem exists_equivariant_trivialization (b : Quotient (MulAction.orbitRel G P.E)) :
    ∃ e : Trivialization G (Quotient.mk (MulAction.orbitRel G P.E)), b ∈ e.baseSet ∧
      ∀ x ∈ e.source, ∀ g : G, (e (g⁻¹ • x)).2 = (e x).2 * g := by
  obtain ⟨ρ, hρ⟩ := P.isNumerable
  obtain ⟨i, hi⟩ := ρ.exists_pos (Set.mem_univ b)
  exact ⟨i.1, hρ i (subset_tsupport _ hi.ne'), i.2⟩

/-- The orbit map has continuous local sections. -/
theorem exists_localSection (b : Quotient (MulAction.orbitRel G P.E)) :
    ∃ U : Set (Quotient (MulAction.orbitRel G P.E)), IsOpen U ∧ b ∈ U ∧
      ∃ s : U → P.E, Continuous s ∧ ∀ y, Quotient.mk _ (s y) = y.1 := by
  obtain ⟨e, hb, -⟩ := P.exists_equivariant_trivialization b
  exact ⟨e.baseSet, e.open_baseSet, hb, fun y ↦ e.toOpenPartialHomeomorph.symm (y.1, 1),
    e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) fun y ↦ e.mem_target.2 y.2,
    fun y ↦ e.proj_symm_apply' y.2⟩

/-- Two points of one orbit differ by an element of the group that depends continuously on
them. -/
theorem exists_translation : ∃ τ : {p : P.E × P.E //
    Quotient.mk (MulAction.orbitRel G P.E) p.1 = Quotient.mk _ p.2} → G,
    Continuous τ ∧ ∀ p, τ p • p.1.1 = p.1.2 := by
  let mk : P.E → Quotient (MulAction.orbitRel G P.E) := Quotient.mk _
  have hex : ∀ p : {p : P.E × P.E // mk p.1 = mk p.2}, ∃ g : G, g • p.1.1 = p.1.2 := fun p ↦
    MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.exact p.2.symm))
  choose τ hτ using hex
  refine ⟨τ, continuous_iff_continuousAt.2 fun p ↦ ?_, hτ⟩
  obtain ⟨e, hb, he⟩ := P.exists_equivariant_trivialization (mk p.1.1)
  have hsrc : ∀ x, mk x ∈ e.baseSet → x ∈ e.source := fun x hx ↦ e.mem_source.2 hx
  have hfibre : ∀ x ∈ e.source, ContinuousAt (fun y ↦ (e y).2) x := fun x hx ↦
    continuous_snd.continuousAt.comp (e.toOpenPartialHomeomorph.continuousAt hx)
  have hfst : Continuous fun q : {p : P.E × P.E // mk p.1 = mk p.2} ↦ q.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have hsnd : Continuous fun q : {p : P.E × P.E // mk p.1 = mk p.2} ↦ q.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have hev : (fun q : {p : P.E × P.E // mk p.1 = mk p.2} ↦ (e q.1.2).2⁻¹ * (e q.1.1).2)
      =ᶠ[𝓝 p] τ := by
    filter_upwards [(e.open_source.preimage hfst).mem_nhds (hsrc _ hb)] with q hq
    have h := he q.1.1 hq (τ q)⁻¹
    rw [inv_inv, hτ q] at h
    rw [h, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  have hb₂ : mk p.1.2 ∈ e.baseSet := (show mk p.1.1 = mk p.1.2 from p.2) ▸ hb
  have hc₁ : ContinuousAt (fun q : {p : P.E × P.E // mk p.1 = mk p.2} ↦ (e q.1.2).2) p :=
    ContinuousAt.comp (g := fun y ↦ (e y).2) (f := fun q : {p : P.E × P.E // mk p.1 = mk p.2} ↦ q.1.2) (hfibre _ (hsrc _ hb₂))
      hsnd.continuousAt
  have hc₂ : ContinuousAt (fun q : {p : P.E × P.E // mk p.1 = mk p.2} ↦ (e q.1.1).2) p :=
    ContinuousAt.comp (g := fun y ↦ (e y).2) (f := fun q : {p : P.E × P.E // mk p.1 = mk p.2} ↦ q.1.1) (hfibre _ (hsrc _ hb))
      hfst.continuousAt
  exact (hc₁.inv.mul hc₂).congr hev

/-- The principal bundle of the orbit map, with the right action `x · g = g⁻¹ • x`. -/
def toPrincipalBundle : PrincipalBundle.{u} G P.base :=
  letI : MulAction Gᵐᵒᵖ P.E := MulAction.compHom P.E (MulEquiv.inv' G).symm.toMonoidHom
  { E := P.E
    continuousSMul := ⟨(continuous_unop.comp continuous_fst).inv.smul continuous_snd⟩
    proj := fun x ↦ P.proj x
    proj_smul := fun g x ↦ Quotient.sound (MulAction.mem_orbit x (unop g)⁻¹)
    exists_trivialization := P.exists_equivariant_trivialization }

/-- The principal bundle of a universal principal bundle is numerable. -/
theorem toPrincipalBundle_isNumerable : P.toPrincipalBundle.IsNumerable :=
  P.isNumerable

end UniversalPrincipalBundle
