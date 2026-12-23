/-
Bending a representation of a group that splits over a subgroup.
-/
import Canon.GroupTheory.Splitting
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Bending

Let a group split over a subgroup `C`, as the fundamental group of a space does that is cut along a
hypersurface, and let a representation of the group and a one-parameter subgroup be given whose
elements commute with the image of `C`.  The representation is *bent* along `C`: on one side of the
hypersurface it is kept, and on the other it is conjugated by the elements of the one-parameter
subgroup.

## Main definitions

* `Published2.Splitting G`: the splittings of the group `G` over a subgroup,
  `Published2.Splitting.edge`.
* `Published2.BendingData G H`: a splitting of `G` with a representation in `H` and a one-parameter
  subgroup of `H`.
* `Published2.BendingData.bend`: the representations that arise by bending.
-/

open Monoid

noncomputable section

namespace Published2

/-- A **splitting** of the group `G` over a subgroup, taken inside `G`: an amalgamated free product
of two proper subgroups of `G`, or an HNN extension of a subgroup of `G`.

Original citation: Serre, Trees.
See more: standard notion (Scott and Swarup, Regular Neighbourhoods and Canonical Decompositions for Groups,
arXiv:math/0110210, Section 2, after Definition 2.7; Lassonde, Splittings of Non-Finitely Generated
Groups, arXiv:1105.5478, 1.2; Druţu and Kapovich, Geometric Group Theory, 7.5.1) -/
inductive Splitting (G : Type*) [Group G]
  /-- `G` is the free product of its proper subgroups `K false` and `K true`, amalgamated along
  their intersection. -/
  | amalgam (K : Bool → Subgroup G) (hK : ∀ i, K i ≠ ⊤)
    (h : Function.Bijective (Group.amalgamHom K))
  /-- `G` is the HNN extension of its subgroup `A` along the isomorphism `φ` of two subgroups of
  `A`, with the stable letter `s`: `s a s⁻¹ = φ a`. -/
  | hnn (A : Subgroup G) (C B : Subgroup A) (φ : C ≃* B) (s : G)
    (hs : ∀ a : C, s * A.subtype a = A.subtype (φ a) * s)
    (h : Function.Bijective (HNNExtension.lift A.subtype s hs))

namespace Splitting

variable {G H : Type*} [Group G] [Group H]

/-- The subgroup over which the group splits: the amalgamated subgroup, or the source of the
isomorphism along which the HNN extension is formed. -/
def edge : Splitting G → Subgroup G
  | amalgam K _ _ => ⨅ i, K i
  | hnn A C _ _ _ _ _ => C.map A.subtype

/-- The representation that is kept on one factor of an amalgam and conjugated on the other is well
defined on the amalgamated subgroup. -/
theorem amalgam_relation {K : Bool → Subgroup G} {ρ : G →* H} {c : H}
    (hc : ∀ g ∈ ⨅ i, K i, Commute c (ρ g)) (i : Bool) :
    ((cond i (MulAut.conj c).toMonoidHom (.id H)).comp (ρ.comp (K i).subtype)).comp
      (Subgroup.inclusion (iInf_le K i)) = ρ.comp (⨅ i, K i).subtype := by
  cases i
  · rfl
  · exact MonoidHom.ext fun g => (hc g.1 g.2).mul_inv_cancel

/-- The element to which the stable letter of an HNN extension is sent satisfies the relations. -/
theorem hnn_relation {A : Subgroup G} {C B : Subgroup A} {φ : C ≃* B} {s : G}
    (hs : ∀ a : C, s * A.subtype a = A.subtype (φ a) * s) {ρ : G →* H} {c : H}
    (hc : ∀ g ∈ C.map A.subtype, Commute c (ρ g)) (a : C) :
    ρ s * c * ρ.comp A.subtype a = ρ.comp A.subtype (φ a) * (ρ s * c) := by
  have h := congrArg ρ (hs a)
  rw [map_mul, map_mul] at h
  rw [mul_assoc, MonoidHom.comp_apply, (hc _ (Subgroup.mem_map_of_mem A.subtype a.2)).eq,
    ← mul_assoc, h, mul_assoc, MonoidHom.comp_apply]

/-- The representation `ρ`, bent by one element `c` that commutes with the image of the subgroup
over which the group splits. -/
def bend : (S : Splitting G) → (ρ : G →* H) → (c : H) → (∀ g ∈ S.edge, Commute c (ρ g)) → G →* H
  | amalgam K _ h, ρ, c, hc =>
    (PushoutI.lift
      (fun i => (cond i (MulAut.conj c).toMonoidHom (.id H)).comp (ρ.comp (K i).subtype))
      (ρ.comp (⨅ i, K i).subtype) (amalgam_relation hc)).comp
        (MulEquiv.ofBijective _ h).symm.toMonoidHom
  | hnn A _ _ _ s hs h, ρ, c, hc =>
    (HNNExtension.lift (ρ.comp A.subtype) (ρ s * c) (hnn_relation hs hc)).comp
      (MulEquiv.ofBijective _ h).symm.toMonoidHom

end Splitting

/-- **Bending data** for the representations of the group `G` in the topological group `H`: a
splitting of `G` over a subgroup `C`, a representation `ρ` of `G` in `H`, and a one-parameter
subgroup `c` of `H` whose elements commute with the image of `C`.

See more: standard notion (Bobb, Convex projective manifolds with a cusp of any non-diagonalizable type,
arXiv:1808.02779, Section 4.1 (after Johnson and Millson, 1987)) -/
structure BendingData (G H : Type*) [Group G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] where
  /-- The splitting along which the representation is bent. -/
  splitting : Splitting G
  /-- The representation that is bent. -/
  rep : G →* H
  /-- The one-parameter subgroup. -/
  param : Multiplicative ℝ →ₜ* H
  /-- The elements of the one-parameter subgroup commute with the image of the subgroup over which
  the group splits. -/
  commute (t : ℝ) (g : G) : g ∈ splitting.edge → Commute (param (.ofAdd t)) (rep g)

/-- The representation `ρ` **bent** by the element `c t` of the one-parameter subgroup.  If `G` is
the free product of `K false` and `K true` amalgamated along `C`, then it is `ρ` on `K false` and
the conjugate of `ρ` by `c t` on `K true`.  If `G` is the HNN extension of a subgroup `A` with
stable letter `s`, then it is `ρ` on `A` and sends `s` to `ρ s * c t`.

See more: standard notion (Bobb, Convex projective manifolds with a cusp of any non-diagonalizable type,
arXiv:1808.02779, Section 4.1 (after Johnson and Millson, 1987))
Convention: the stable letter conjugates `C` into `A`, so that `c t` stands behind `ρ s`. -/
def BendingData.bend {G H : Type*} [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (D : BendingData G H) (t : ℝ) : G →* H :=
  D.splitting.bend D.rep (D.param (.ofAdd t)) (D.commute t)

end Published2
