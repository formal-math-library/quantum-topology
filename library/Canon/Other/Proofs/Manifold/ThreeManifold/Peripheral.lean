import Canon.Other.Proofs.Manifold.Topological
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Peripheral structure of a 3-manifold group

The boundary components of a 3-manifold give conjugacy classes of subgroups of its fundamental
group. An isomorphism of fundamental groups may respect these classes, and may be induced by a
map up to a change of base point along a path.
-/

noncomputable section

namespace Canon

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- The subgroups of `π₁(M, x)` that a boundary point `b` determines: for each path from `b` to
`x`, the image of the fundamental group of the boundary at `b`, moved to `x` along the path.

-/
def peripheralClass (x : M) (b : manifoldBoundary 3 M) :
    Set (Subgroup (FundamentalGroup M x)) :=
  Set.range fun p : Path (b : M) x =>
    ((FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 M, M))
      b).range).map (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom

/-- The peripheral structure of a 3-manifold at a base point: the set of conjugacy classes of
subgroups of the fundamental group determined by the boundary components.

-/
def peripheralStructure (x : M) : Set (Set (Subgroup (FundamentalGroup M x))) :=
  {C | ∃ b : manifoldBoundary 3 M, Joined (b : M) x ∧ C = peripheralClass x b}

/-- An isomorphism of fundamental groups preserves the peripheral structures when it carries the
set of peripheral conjugacy classes of the source onto that of the target.
-/
def PreservesPeripheralStructure {y : N} {x : M}
    (φ : FundamentalGroup N y ≃* FundamentalGroup M x) : Prop :=
  (fun C => Subgroup.map φ.toMonoidHom '' C) '' peripheralStructure y = peripheralStructure x

/-- A map `h` induces a homomorphism `φ` of fundamental groups up to change of base point when,
for some path from the image of the base point to the target base point, `φ` is the induced
homomorphism followed by transport along the path; thus `φ` is `h_*` up to an inner automorphism.
-/
def InducesOnFundamentalGroup (h : C(N, M)) {y : N} {x : M}
    (φ : FundamentalGroup N y →* FundamentalGroup M x) : Prop :=
  ∃ p : Path (h y) x, ∀ γ,
    φ γ = FundamentalGroup.fundamentalGroupMulEquivOfPath p (FundamentalGroup.map h y γ)

end Canon
