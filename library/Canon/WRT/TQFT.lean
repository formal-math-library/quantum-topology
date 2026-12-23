/-
The topological quantum field theory of Blanchet, Habegger, Masbaum and Vogel: the quantum
invariant of closed extended 3-manifolds and the vector spaces of extended surfaces.
-/
import Canon.WRT.Pair
import Canon.Bordism.Extended
import Canon.Skein.FramedLink

/-!
# The vector spaces of the quantum field theory derived from the Kauffman bracket

Let `A` be a root of unity of order `2p`.  The invariant of Reshetikhin and Turaev of a closed
oriented 3-manifold with a framed link becomes, for 3-manifolds with the additional structure of
`Canon.Bordism.Extended`, an invariant `θ_p` which is multiplicative for gluing along surfaces.
The universal construction of Blanchet, Habegger, Masbaum and Vogel turns it into a vector space
`V_p(Σ)` for every extended surface `Σ`: the space spanned by the 3-manifolds with boundary `Σ`,
divided by the combinations that `θ_p` cannot tell from zero after gluing.

## Main definitions

* `WRT.IsExtendedValue p A X L z`: the number `z` is a value of `θ_p` on the closed extended
  3-manifold `X` with the framed link `L`.
* `WRT.StateSpace p A S`: the vector space `V_p(S)` of the extended surface `S`.
* `WRT.StateSpace.mk p A M L`: the vector of `V_p(S)` given by an extended 3-manifold `M` with
  boundary `S` and a framed link `L` in it.
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace WRT

/-- The number `z` is a value of the quantum invariant `θ_p`, at the unit `A` of the complex
numbers (meant to be a root of unity of order `2p`), of the closed extended 3-manifold `X` with
the framed link `L` in it: the invariant `Z(M, n)` of a closed oriented 3-manifold `M` together
with an integer `n`.  A closed extended 3-manifold is written as an extended bordism between two
surfaces without points; its manifold is `M` and its weight is `n`.  The integer is the datum that
a topological quantum field theory needs beside the manifold, another form of the `p₁`-structure of
Blanchet, Habegger, Masbaum and Vogel.

The manifold is the union of finitely many pairwise disjoint connected open subsets, its
components; each component, with the orientation and the part of the framed link `L` that it
contains, has a value `v i` of the invariant `⟨M, L⟩` of Reshetikhin and Turaev
(`WRT.IsPairValue`); and `z = κ ^ n * ∏ i, v i`, where `κ` is the constant `WRT.kappa p A`.  So a
change of the integer by one multiplies the value by `κ`, and for the integer `0` and a connected
manifold the values are those of `⟨M, L⟩`.  The empty manifold with the integer `n` has the value
`κ ^ n`.  An extended bordism with an end that has a point has no value.

See more: freedman-walker-wang p.9
See more: ohtsuki-problems-invariants p.121
See more: detcherry-kalfagianni-yang-tv-volume p.7
See more: bcgp-non-semisimple-tqft p.11
Convention: as in FWW's Z(M,n) = C^(n-m) Z(M,m) and BCGP (7), the integer n stands for the p1-structure and C = κ; scale as BHMV, S³↦η (FWW: 1; sources differ), so n = 0 connected is exactly `⟨M,L⟩_r` (p=2r) or `⟨M,L⟩'_r` (p=r odd); components multiply; a relation; if κ=0, outside the source, 0^n=0 (n≠0). -/
def IsExtendedValue (p : ℕ) (A : ℂˣ) {E E' : ExtendedSurface} (X : ExtendedBordismB E E')
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) (z : ℂ) : Prop :=
  IsEmpty E.surface.carrier ∧ IsEmpty E'.surface.carrier ∧
    ∃ (n : ℕ) (U : Fin n → TopologicalSpace.Opens X.toBordismB.carrier) (v : Fin n → ℂ),
      (∀ i, IsConnected (U i : Set X.toBordismB.carrier)) ∧
      (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
      (⋃ i, (U i : Set X.toBordismB.carrier)) = Set.univ ∧
      (∀ i, ∃ (oU : Manifold.Orientation (𝓡∂ (2 + 1)) (U i))
          (Λ : Skein.FramedLink (𝓡∂ (2 + 1)) (U i)),
        oU.Preserves X.toBordismB.orientation Subtype.val ∧
        (Λ : Set (U i)) = Subtype.val ⁻¹' (L : Set X.toBordismB.carrier) ∧
        IsPairValue p A (U i) oU Λ (v i)) ∧
      z = kappa p A ^ X.weight * ∏ i, v i

/-- The extended bordisms to the extended surface `S` from extended surfaces without points,
with framed links in them: the compact oriented 3-manifolds with boundary `S`, with a weight and
a framed link. -/
def Filling (S : ExtendedSurface) : Type 1 :=
  Σ (E : {E : ExtendedSurface // IsEmpty E.surface.carrier}) (M : ExtendedBordismB E.1 S),
    Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier

/-- The number `z` is a value of the invariant `θ_p` on a gluing along `S` of the extended
bordism `M` with the framed link `L` and the extended bordism `N` with the framed link `K`: a
value on an extended bordism `X` which some maps `j₁` and `j₂` make a gluing of `M` and `N`, with
the framed link that is the union of the images of `L` and `K`. -/
def IsGluedValue (p : ℕ) (A : ℂˣ) {E S E' : ExtendedSurface} (M : ExtendedBordismB E S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) (N : ExtendedBordismB S E')
    (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier) (z : ℂ) : Prop :=
  ∃ (X : ExtendedBordismB E E') (LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
    (j₁ : M.toBordismB.carrier → X.toBordismB.carrier)
    (j₂ : N.toBordismB.carrier → X.toBordismB.carrier),
    M.IsGluing N X j₁ j₂ ∧
    (LX : Set X.toBordismB.carrier) =
      j₁ '' (L : Set M.toBordismB.carrier) ∪ j₂ '' (K : Set N.toBordismB.carrier) ∧
    IsExtendedValue p A X LX z

/-- The subspace of the formal combinations `∑ a_k M_k` of 3-manifolds with boundary `S`, with
framed links, that the invariant `θ_p` cannot tell from zero: `∑ a_k z_k = 0` whenever `N` is an
extended bordism from `S` to a surface without points, with a framed link, and `z` assigns to
every 3-manifold `M` with boundary `S` a value of `θ_p` on a gluing of `M` and `N` along `S`, and
`0` if no gluing of `M` and `N` has a value. -/
def stateKernel (p : ℕ) (A : ℂˣ) (S : ExtendedSurface) : Submodule ℂ (Filling S →₀ ℂ) :=
  ⨅ (E' : {E' : ExtendedSurface // IsEmpty E'.surface.carrier}) (N : ExtendedBordismB S E'.1)
    (K : Skein.FramedLink (𝓡∂ (2 + 1)) N.toBordismB.carrier)
    (z : {z : Filling S → ℂ //
      ∀ M : Filling S, IsGluedValue p A M.2.1 M.2.2 N K (z M) ∨
        ((¬ ∃ v, IsGluedValue p A M.2.1 M.2.2 N K v) ∧ z M = 0)}),
    LinearMap.ker (Finsupp.linearCombination ℂ z.1)

/-- The vector space `V_p(S)` of the extended surface `S`, at the unit `A` of the complex numbers
(meant to be a root of unity of order `2p`), given by the universal construction applied to the
invariant `θ_p`.  Its category of cobordisms is that of extended surfaces and extended bordisms
with framed links, so a 3-manifold bounding `S` is an extended bordism to `S` from a surface
without points, with a framed link in it.  The space has one generator for each of them, and is
divided by the right kernel of the pairing `⟨N, M⟩ = θ_p(M ∪_S N)` with the extended bordisms
`N` from `S` to surfaces without points, with framed links.

The parameter `p` is the index of Blanchet, Habegger, Masbaum and Vogel and not the level `r`: for
every `r ≥ 3`, odd or even, the space `Z_r(S)` of the `SU(2)` theory is `StateSpace (2 * r) A S`
with `A` of order `4r`, and for odd `r` the space `Z'_r(S)` of the `SO(3)` theory is
`StateSpace r A S` with `A` of order `2r`.

Two other descriptions of this space are in the library.  For the boundary of a handlebody of a
Heegaard splitting of the 3-sphere, `WRT.BHMVSpace` is the skein module of the handlebody divided
by the kernel of the pairing with the other handlebody; that the skeins of a handlebody span
`V_p(S)` is part of the theorem of Blanchet, Habegger, Masbaum and Vogel.  For a modular category,
`ReshetikhinTuraev.stateSpace` is the space of a surface of genus `g`.

See more: freedman-walker-wang p.9
See more: bcgp-non-semisimple-tqft p.2
See more: detcherry-kalfagianni-yang-tv-volume p.7
Convention: `p` is BHMV's index, not `r`: `Z_r` is `p=2r` (every r≥3, odd too; A of order 4r), `Z'_r` is `p=r` odd; generators carry framed links; Walker's Lagrangians and weights stand for `p1`-structures, as sources differ; `θ_p` a relation: kernel over all choices of values, `0` if none. -/
def StateSpace (p : ℕ) (A : ℂˣ) (S : ExtendedSurface) : Type 1 :=
  (Filling S →₀ ℂ) ⧸ stateKernel p A S
deriving AddCommGroup, Module ℂ

namespace StateSpace

variable (p : ℕ) (A : ℂˣ)

/-- The vector `[M, L]` of `V_p(S)` given by a compact oriented 3-manifold `M` with boundary
`S` and a weight, that is an extended bordism to `S` from an extended surface `E` without points,
and a framed link `L` in it: the class of the generator of the universal construction.  At
`p = 2r`, for every `r ≥ 3`, it is the vector `Z_r(M, L)`, and at `p = r` odd it is the vector
`Z'_r(M, L)`.

See more: freedman-walker-wang p.9
See more: detcherry-kalfagianni-yang-tv-volume p.7
See more: bcgp-non-semisimple-tqft p.2
Convention: `p` is BHMV's index, not `r`: `Z_r(M,L)` is `p=2r` (every r≥3, odd too; A of order 4r), `Z'_r(M,L)` is `p=r` odd; sources differ on the datum fixing the framing anomaly, which `M` must carry: here Walker's integer weight, in place of a `p1`-structure. -/
def mk {S E : ExtendedSurface} [IsEmpty E.surface.carrier] (M : ExtendedBordismB E S)
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier) : StateSpace p A S :=
  Submodule.Quotient.mk (Finsupp.single (⟨⟨E, inferInstance⟩, M, L⟩ : Filling S) 1)

end StateSpace

end WRT
