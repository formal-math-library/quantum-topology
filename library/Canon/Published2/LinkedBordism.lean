/-
Extended bordisms of surfaces with a framed link inside.
-/
import Canon.Bordism.ExtendedMorphism
import Canon.Bordism.Glue
import Canon.Skein.FramedLink
import Canon.Lemmas.Links2.FramedLink.Image
import Canon.Lemmas.Skein.ComponentCountUnion

/-!
# Linked bordisms

The theories of Witten, Reshetikhin and Turaev are defined on 3-dimensional bordisms which carry,
besides the integer weight that resolves the framing anomaly, a framed link in their interior.

## Main definitions

* `Published2.LinkedBordism M N`: an extended bordism from the extended surface `M` to `N` with a
  framed link in it.
* `Published2.LinkedBordism.IsEquivalent`: diffeomorphic linked bordisms.
* `Published2.LinkedBordism.comp`: composition, by gluing.
* `Published2.LinkedBordism.sum`: disjoint union.
* `Published2.LinkedBordism.mappingCylinder`: the mapping cylinder of a diffeomorphism.
* `Published2.LinkedBordism.reverse`: the reversed linked bordism.
* `Published2.LinkedBordism.reparamOut`: another parametrisation of the outgoing boundary.
-/

open scoped Manifold ContDiff
open BordismB Skein

noncomputable section

namespace Published2

/-- A **linked bordism** from the extended surface `M` to the extended surface `N`: an extended
bordism, that is a compact oriented 3-manifold with collars of its two ends and with an integer,
its weight, together with a framed link in the interior of the 3-manifold.

See more: schommer-pries-invertible-tft p.61
See more: carqueville-runkel-introductory-lectures-tqft p.10
See more: detcherry-kalfagianni-yang-tv-volume p.7
Convention: the extended bordisms of the first source in the variant with embedded submanifolds named by the second, which are framed links as in the last; a link is closed, so the surfaces carry no marked points, and it has no colours. -/
structure LinkedBordism (M N : ExtendedSurface) extends ExtendedBordismB M N where
  /-- The framed link. -/
  link : FramedLink (𝓡∂ (2 + 1)) toBordismB.carrier

namespace LinkedBordism

variable {M N P M' N' : ExtendedSurface}

/-- Two linked bordisms from `M` to `N` are **equivalent** when their weights are equal and some
orientation-preserving diffeomorphism between the 3-manifolds, which agrees with the collars of
the two ends near the boundary, carries the one link onto the other.

See more: bcgp-non-semisimple-tqft p.11
See more: carqueville-runkel-introductory-lectures-tqft p.9
Convention: with a framed link for the ribbon graph and no cohomology class; the condition on the boundary parametrisations is asked of the collars near the boundary, as in `BordismB.Equiv`. -/
def IsEquivalent (W W' : LinkedBordism M N) : Prop :=
  W.weight = W'.weight ∧
    ∃ ψ : W.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.toBordismB.carrier,
      W.toBordismB.orientation.Preserves W'.toBordismB.orientation ψ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.surface.carrier, p.1.1 0 < ε →
        ψ (W.toBordismB.inCollar p) = W'.toBordismB.inCollar p) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.surface.carrier, p.1.1 0 < ε →
        ψ (W.toBordismB.outCollar p) = W'.toBordismB.outCollar p) ∧
      ψ '' (W.link : Set W.toBordismB.carrier) = W'.link

/-- An interior point of a bordism lies on neither end. -/
private theorem notMem_ends {S T : ClosedOrientedManifold 2} {W : BordismB S T} {w : W.carrier}
    (hw : (𝓡∂ (2 + 1)).IsInteriorPoint w) :
    w ∉ W.inCollar '' {p | p.1.1 0 = 0} ∧ w ∉ W.outCollar '' {p | p.1.1 0 = 0} := by
  have h := ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint w).1 hw
  have hb : w ∉ (𝓡∂ (2 + 1)).boundary W.carrier := h
  rw [W.boundary_eq] at hb
  exact ⟨fun h' => hb (Or.inl h'), fun h' => hb (Or.inr h')⟩

/-- The **composite** of the linked bordisms `W₁` from `M` to `N` and `W₂` from `N` to `P`: the
bordism `W₁ ∪ W₂` glued along `N`, with the union of the two links and with the weight

`n₁ + n₂ - μ(W₁_*(L_M), L_N, W₂^*(L_P))`,

where `μ` is the Maslov index, for the intersection form of `N`, of the Lagrangian subspace of
`M` carried through `W₁`, that of `N`, and that of `P` carried back through `W₂`.

See more: bcgp-non-semisimple-tqft p.12
Convention: with framed links for the ribbon graphs and no cohomology classes; `W₁` comes first; homology is replaced by the Poincaré dual cohomology, as in `BordismB.ExtendedBordismB.IsGluing`. -/
def comp (W₁ : LinkedBordism M N) (W₂ : LinkedBordism N P) : LinkedBordism M P where
  toBordismB := W₁.toBordismB.glue W₂.toBordismB
  weight := W₁.weight + W₂.weight -
    N.intersectionForm.maslovIndexB (W₁.toBordismB.pushLagrangian M.lagrangian) N.lagrangian
      (W₂.toBordismB.pullLagrangian P.lagrangian)
  link :=
    { carrier := W₁.toBordismB.glueInl W₂.toBordismB '' (W₁.link : Set W₁.toBordismB.carrier) ∪
        W₁.toBordismB.glueInr W₂.toBordismB '' (W₂.link : Set W₂.toBordismB.carrier)
      exists_bands := exists_bands_union_image W₁.link W₂.link
        (injective_glueInl W₁.toBordismB W₂.toBordismB)
        (fun w hw => isLocalDiffeomorphAt_glueInl _ _ w (notMem_ends hw).2)
        (injective_glueInr W₁.toBordismB W₂.toBordismB)
        (fun w hw => isLocalDiffeomorphAt_glueInr _ _ w (notMem_ends hw).1)
        ((isGluing_glue W₁.toBordismB W₂.toBordismB).disjoint_image_framedLink W₁.link W₂.link) }

/-- The **disjoint union** of two linked bordisms: the disjoint union of the bordisms, with the
sum of the weights and the union of the two links.

See more: bcgp-non-semisimple-tqft p.13
Convention: with framed links for the ribbon graphs and no cohomology classes; the first bordism comes first. -/
def sum (W : LinkedBordism M N) (W' : LinkedBordism M' N') :
    LinkedBordism (M.sum M') (N.sum N') where
  toExtendedBordismB := W.toExtendedBordismB.sum W'.toExtendedBordismB
  link :=
    { carrier := Sum.inl '' (W.link : Set W.toBordismB.carrier) ∪
        Sum.inr '' (W'.link : Set W'.toBordismB.carrier)
      exists_bands := exists_bands_union_image W.link W'.link Sum.inl_injective
        (fun w _ => isLocalDiffeomorphAt_inl w) Sum.inr_injective
        (fun w _ => isLocalDiffeomorphAt_inr w)
        Set.disjoint_image_inl_image_inr }

/-- The **mapping cylinder** of an orientation-preserving diffeomorphism `f` from the surface of
`M` onto the surface of `N`, as a linked bordism from `M` to `N`: the cylinder `[0, 1] × N` whose
incoming end is identified with `M` by `f`, with the weight `0` and the empty link.

See more: bcgp-non-semisimple-tqft p.13
Convention: with no ribbon graph and no cohomology class; the incoming end is twisted by `f`, as in the source; `f` need not respect the Lagrangian subspaces, as for `BordismB.ExtendedBordismB.mappingCylinder`. -/
def mappingCylinder (f : M.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.surface.carrier)
    (hf : M.surface.orientation.Preserves N.surface.orientation f) : LinkedBordism M N where
  toExtendedBordismB := ExtendedBordismB.mappingCylinder f hf
  link := ∅

/-- The **reversed** linked bordism `-W` from `N` to `M` of the linked bordism `W` from `M` to
`N`: the same 3-manifold with the opposite orientation, the opposite weight and the same link.

See more: gmw-integral-bases-tqft p.8
Convention: the two surfaces keep their orientations and Lagrangian subspaces and exchange their roles, as for `BordismB.reverse`; the link is unoriented, so nothing in it is reversed. -/
def reverse (W : LinkedBordism M N) : LinkedBordism N M where
  toExtendedBordismB := W.toExtendedBordismB.reverse
  link := W.link

/-- The linked bordism `W` from `M` to `N` with **another parametrisation of its outgoing
boundary**: for an orientation-preserving diffeomorphism `g` from the surface of `N` onto that of
`N'`, the same 3-manifold with the same incoming boundary, weight and link, whose outgoing boundary
is identified with `N'` by `g⁻¹` followed by the identification with `N`.

See more: schommer-pries-invertible-tft p.62
Convention: for every linked bordism, where the source has the cylinder over a manifold; `N'` is glued in by `g⁻¹`, and `g` need not respect the Lagrangian subspaces. -/
def reparamOut (W : LinkedBordism M N) (g : N.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N'.surface.carrier)
    (hg : N.surface.orientation.Preserves N'.surface.orientation g) : LinkedBordism M N' where
  toBordismB := W.toBordismB.relabelOut g hg
  weight := W.weight
  link := W.link

end LinkedBordism

end Published2
