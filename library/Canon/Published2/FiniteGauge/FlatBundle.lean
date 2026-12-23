/-
The flat principal bundle of a homomorphism from the fundamental group to a discrete group.
-/
import Canon.FiniteGauge.PrincipalBundle
import Canon.Lemmas.Covering.SemilocalBridge
import Canon.Lemmas.Links2.Covering.ActionCover

/-!
# The flat bundle of a homomorphism from the fundamental group

Let `ρ` be a homomorphism from the fundamental group of a space `X` at `x₀` to a discrete group
`G`.  The loops at `x₀` act on the universal cover of `X` and, by left multiplication through `ρ`,
on `G`.  The quotient of the product of the universal cover with `G` by the diagonal action is a
principal `G`-bundle over `X`, on which `G` acts from the right.

## Main definitions

* `Published2.FiniteGauge.flatBundle ρ`: this bundle.
-/

universe u v

namespace Published2.FiniteGauge

open MulOpposite

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {G : Type v} [Group G]

/-- The loops at `x₀` act on `G` by left multiplication through `ρ`. -/
private noncomputable abbrev loopAction (ρ : FundamentalGroup.Concat X x₀ →* G) :
    MulAction (FundamentalGroup.Concat X x₀) G :=
  MulAction.compHom G ρ

/-- The quotient of the product of the universal cover with `G` by the diagonal action of the
loops, which act on `G` through `ρ`. -/
private abbrev Total (ρ : FundamentalGroup.Concat X x₀ →* G) : Type (max u v) :=
  letI := loopAction ρ
  ActionCover X x₀ G

/-- The group `G` acts on this quotient from the right, the element `g` carrying the class of
`(z, h)` to the class of `(z, h * g)`. -/
private abbrev rightAction (ρ : FundamentalGroup.Concat X x₀ →* G) : MulAction Gᵐᵒᵖ (Total ρ) where
  smul g := Quot.map (fun a => (a.1, a.2 * g.unop)) (by
    rintro a _ ⟨c, rfl⟩
    exact ⟨c, Prod.ext rfl (mul_assoc _ _ _)⟩)
  one_smul := by
    rintro ⟨a⟩
    exact congrArg (Quot.mk _) (Prod.ext rfl (mul_one a.2))
  mul_smul := by
    rintro g h ⟨a⟩
    exact congrArg (Quot.mk _) (Prod.ext rfl (mul_assoc a.2 h.unop g.unop).symm)

/-- The projection of this quotient to the base is the quotient map of the free and properly
discontinuous action of `G`. -/
private theorem isQuotientCoveringMap_proj [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (ρ : FundamentalGroup.Concat X x₀ →* G) :
    letI := loopAction ρ
    letI := rightAction ρ
    IsQuotientCoveringMap (ActionCover.proj : Total ρ → X) Gᵐᵒᵖ := by
  let _ := loopAction ρ
  let _ := rightAction ρ
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  let _ := UniversalCover.mulAction x₀
  have hU := UniversalCover.isQuotientCoveringMap_proj (x₀ := x₀)
    SemilocallySimplyConnectedSpace.semilocallySimplyConnected
  refine (isQuotientCoveringMap_iff_isCoveringMap_and ..).mpr
    ⟨ActionCover.isCoveringMap_proj
      SemilocallySimplyConnectedSpace.semilocallySimplyConnected, fun x => ?_, ⟨fun g => ?_⟩,
      isCancelSMul_iff_eq_one_of_smul_eq.mpr ?_, ?_⟩
  · exact ⟨Quot.mk _ (⟨x, .mk (PathConnectedSpace.somePath x₀ x)⟩, 1), rfl⟩
  · refine continuous_quot_lift _ (continuous_quot_mk.comp ?_)
    exact continuous_fst.prodMk ((continuous_of_discreteTopology
      (f := fun h : G => h * g.unop)).comp continuous_snd)
  · rintro g ⟨a⟩ h
    obtain ⟨c, hc⟩ := (ActionCover.mk_eq_mk_iff _ _).mp h
    have h1 : c = 1 := hU.eq_one_of_smul_eq (congrArg Prod.fst hc).symm
    have h2 : a.2 = ρ c * (a.2 * g.unop) := congrArg Prod.snd hc
    rw [h1, map_one, one_mul] at h2
    exact unop_injective (mul_eq_left.mp h2.symm)
  · rintro ⟨a⟩ ⟨b⟩
    constructor
    · intro h
      obtain ⟨c, hc⟩ := hU.apply_eq_iff_mem_orbit.mp (show a.1.proj = b.1.proj from h)
      refine ⟨op ((ρ c * b.2)⁻¹ * a.2),
        (ActionCover.mk_eq_mk_iff _ _).mpr ⟨c, Prod.ext hc.symm ?_⟩⟩
      change a.2 = ρ c * (b.2 * ((ρ c * b.2)⁻¹ * a.2))
      group
    · rintro ⟨g, hg⟩
      exact (congrArg ActionCover.proj hg).symm

/-- The flat principal `G`-bundle over `X` associated to a homomorphism `ρ` from the fundamental
group of `X` at `x₀` to a group `G` with the discrete topology.  Its total space is the quotient of
the product of the universal cover of `X` with `G` by the action of the loops `c` at `x₀`,
`(z, h) ↦ (c · z, ρ c * h)`; the class of `(z, h)` lies over the end point of the path `z`, and `G`
acts from the right by `[z, h] · g = [z, h * g]`.  It is the bundle obtained from the universal
cover, a principal bundle for the fundamental group, by extending the structure group along `ρ`.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.99.
See more: Cohen, Bundles, Manifolds, and Homotopy, Ch. 5 §5.4; Whang, Nonlinear descent on moduli of
local systems, arXiv:1710.01848; Mondello, Topology of representation spaces of surface groups in
PSL_2(R), arXiv:1607.04634
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.102.
See more: Cohen, Bundles, Manifolds, and Homotopy, Ch. 5 §5.4; Whang, Nonlinear descent on moduli of
local systems, arXiv:1710.01848; Mondello, Topology of representation spaces of surface groups in
PSL_2(R), arXiv:1607.04634
See more: gtz-complex-volume-sl p.11
Convention: the structure group is discrete, so the flat connection is the covering structure; the product of two loops runs through the first factor first, and a loop acts on the universal cover, whose points are classes of paths from the base point, by being run through before the path. -/
noncomputable def flatBundle [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    [SemilocallySimplyConnectedSpace X] (ρ : FundamentalGroup.Concat X x₀ →* G) :
    _root_.FiniteGauge.PrincipalBundleB G X where
  TotalSpace := Total ρ
  mulAction := rightAction ρ
  proj := letI := loopAction ρ; ActionCover.proj
  isQuotientCoveringMap := isQuotientCoveringMap_proj ρ

end Published2.FiniteGauge
