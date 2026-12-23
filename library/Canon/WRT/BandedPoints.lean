/-
Surfaces with coloured banded points and their vector spaces in the theory of Blanchet, Habegger,
Masbaum and Vogel.
-/
import Canon.WRT.TQFT
import Canon.Skein.Relative
import Canon.Skein.CableCentre
import Mathlib.Algebra.BigOperators.Fin

/-!
# The vector space of a surface with coloured banded points

A banded point of a surface is a small oriented interval in it, and carries a colour.  A banded
point of colour `c` is cabled: it stands for `c` parallel banded points of colour one with the
Jones–Wenzl idempotent `f_c` inserted next to them.  So a 3-manifold with boundary the surface
carries a framed tangle which ends at the cables, and its vector is zero when the tangle turns
back between neighbours of one cable, as `f_c` kills turnbacks and `1 - f_c` is made of them.

The space of the surface is the universal construction on these 3-manifolds with tangles: the
formal combinations are divided by those that the invariant `θ_p` cannot tell from zero after
gluing, and by the 3-manifolds with a turnback.

## Main definitions

* `WRT.BandedPoints S`: finitely many coloured banded points on the extended surface `S`;
  `WRT.BandedPoints.empty S`, the surface without points.
* `WRT.BandedPoints.IsTangle P c L`: a framed tangle of a collared manifold ending at the cables
  of the banded points, a product near the boundary.
* `WRT.PointFilling P`: the 3-manifolds with boundary `S` with such tangles.
* `WRT.PointFilling.HasTurnback F`: the tangle of `F` turns back at one of the cables.
* `WRT.PointStateSpace p A P`: the vector space `V_p` of the surface with banded points.
* `WRT.PointStateSpace.mk p A F`: the vector of a 3-manifold with a tangle.
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

namespace WRT

/-- Finitely many coloured banded points on an extended surface: disjoint embedded oriented
smooth intervals in the surface, each with a colour, a natural number.

See more: gmw-integral-bases-tqft p.7
See more: gilmer-masbaum-integral-lattices-tqft p.5
Convention: an interval is recorded by a parametrisation on `[-1, 1]`, which directs it; others in the same direction, other values outside and other numberings give isomorphic spaces; any natural colours, the theory's at odd `p` being `0, …, p - 2`, for the integral theory the even ones. -/
structure BandedPoints (S : ExtendedSurface) where
  /-- The number of banded points. -/
  count : ℕ
  /-- The intervals, parametrised by `[-1, 1]`. -/
  interval : Fin count → ℝ → S.surface.carrier
  /-- The colours. -/
  colour : Fin count → ℕ
  /-- The intervals are smooth. -/
  contMDiffOn_interval : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (interval i) (Icc (-1) 1)
  /-- The velocity of an interval vanishes nowhere. -/
  mfderivWithin_interval_ne_zero : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (interval i) (Icc (-1) 1) t ≠ 0
  /-- The intervals are embedded and pairwise disjoint. -/
  interval_injective : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
    interval i t = interval j s → i = j ∧ t = s

namespace BandedPoints

variable {S : ExtendedSurface} (P : BandedPoints S)

/-- A surface without banded points.

See more: gilmer-masbaum-integral-lattices-tqft p.6
See more: gmw-integral-bases-tqft p.7 -/
def empty (S : ExtendedSurface) : BandedPoints S where
  count := 0
  interval := fun i => i.elim0
  colour := fun i => i.elim0
  contMDiffOn_interval := fun i => i.elim0
  mfderivWithin_interval_ne_zero := fun i => i.elim0
  interval_injective := fun i => i.elim0

/-- The number of strands of all the cables: the sum of the colours. -/
def strandCount : ℕ := ∑ i, P.colour i

/-- The interval of the strand number `j` of all the cables, parametrised by `[-1, 1]`: the
strand number `k` of the banded point `i`, where `j` stands for the pair `(i, k)`. -/
def cable (j : Fin P.strandCount) (t : ℝ) : S.surface.carrier :=
  P.interval (finSigmaFinEquiv.symm j).1
    (Skein.cableStrand _ (finSigmaFinEquiv.symm j).2 t)

/-- The points of all the strands of the cables. -/
def cableSet : Set S.surface.carrier :=
  {x | ∃ j, ∃ t ∈ Icc (-1 : ℝ) 1, P.cable j t = x}

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [IsManifold (𝓡∂ (2 + 1)) ∞ X]

/-- The set `L` is a framed tangle of the manifold `X`, which has the surface of `S` in its
boundary with the collar `c`, ending at the cables of the banded points: a relative framed link
whose framed points are the strands of the cables, met in their directions, and which is the
product of the strands with the normal coordinate in a thinner collar, so that two of them glue to
a smooth band.  The directions are those of a flat band: it leaves one strand against its direction
and ends in the other along it. -/
def IsTangle (c : EuclideanHalfSpace 1 × S.surface.carrier → X) (L : Set X) : Prop :=
  Skein.IsDirectedRelLink (𝓡∂ (2 + 1)) univ
      (fun j t => c (Manifold.halfLineMk 0, P.cable j t)) L ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × S.surface.carrier,
      Manifold.halfLineCoord q.1 < ε → (c q ∈ L ↔ q.2 ∈ P.cableSet)

end BandedPoints

/-- The compact oriented 3-manifolds with boundary the surface with banded points `P`, with a
weight and a framed tangle ending at the cables of the points: extended bordisms to `S` from
surfaces without points, with such a tangle at their outgoing end. -/
def PointFilling {S : ExtendedSurface} (P : BandedPoints S) : Type 1 :=
  Σ (E : {E : ExtendedSurface // IsEmpty E.surface.carrier}) (M : ExtendedBordismB E.1 S),
    {L : Set M.toBordismB.carrier // P.IsTangle M.toBordismB.outCollar L}

namespace PointFilling

variable {S : ExtendedSurface} {P : BandedPoints S} (F : PointFilling P)

/-- The flat rectangle in the collar of `F` over the piece `[a, b]` of the interval of the banded
point `i`, of the heights up to `δ`. -/
def flatRectangle (i : Fin P.count) (a b δ : ℝ) : Set F.2.1.toBordismB.carrier :=
  (fun q : ℝ × ℝ => F.2.1.toBordismB.outCollar (Manifold.halfLineMk q.1, P.interval i q.2)) ''
    (Icc 0 δ ×ˢ Icc a b)

/-- The tangle of `F` turns back between two neighbouring strands `k` and `k'` of the cable of
a banded point `i`: for some `δ > 0` the part of the tangle in the flat rectangle of the heights
up to `δ` over the piece of the interval covered by the two strands is one component of the
tangle.  That component is then a flat band from one strand to the other, and no other part of
the tangle passes between it and the boundary. -/
def HasTurnback : Prop :=
  ∃ (i : Fin P.count) (k k' : Fin (P.colour i)) (δ : ℝ), (k : ℕ) + 1 = k' ∧ 0 < δ ∧
    let R := F.flatRectangle i (Skein.cableStrand _ k (-1)) (Skein.cableStrand _ k' 1) δ
    IsConnected (F.2.2.1 ∩ R) ∧ ∃ U, IsOpen U ∧ F.2.2.1 ∩ U = F.2.2.1 ∩ R

/-- The number `z` is a value of the invariant `θ_p` on a gluing of `F` along `S` with a
3-manifold `N` out of `S` with the tangle `K`: a value on an extended bordism `X` which some maps
`j₁`, `j₂` make such a gluing, with the framed link that is the union of the two tangles. -/
def IsGluedValue (p : ℕ) (A : ℂˣ) {E' : ExtendedSurface} (N : ExtendedBordismB S E')
    (K : Set N.toBordismB.carrier) (z : ℂ) : Prop :=
  ∃ (X : ExtendedBordismB F.1.1 E')
    (LX : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier)
    (j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier)
    (j₂ : N.toBordismB.carrier → X.toBordismB.carrier),
    F.2.1.IsGluing N X j₁ j₂ ∧
    (LX : Set X.toBordismB.carrier) = j₁ '' F.2.2.1 ∪ j₂ '' K ∧
    IsExtendedValue p A X LX z

end PointFilling

variable (p : ℕ) (A : ℂˣ) {S : ExtendedSurface} (P : BandedPoints S)
  (R : Type := ℂ) [CommRing R] [Algebra R ℂ]

/-- The formal combinations `∑ a_k F_k` over `R` of 3-manifolds with boundary `S` and tangles that
the invariant `θ_p` cannot tell from zero: `∑ a_k z_k = 0` whenever `N` is an extended bordism from
`S` to a surface without points, with a tangle `K` ending at the cables, and `z` assigns to every
`F` a value on a gluing of `F` and `N`, and `0` if there is none. -/
def pointKernel : Submodule R (PointFilling P →₀ R) :=
  ⨅ (E' : {E' : ExtendedSurface // IsEmpty E'.surface.carrier}) (N : ExtendedBordismB S E'.1)
    (K : {K : Set N.toBordismB.carrier // P.IsTangle N.toBordismB.inCollar K})
    (z : {z : PointFilling P → ℂ //
      ∀ F : PointFilling P, F.IsGluedValue p A N K.1 (z F) ∨
        ((¬ ∃ v, F.IsGluedValue p A N K.1 v) ∧ z F = 0)}),
    LinearMap.ker (Finsupp.linearCombination R z.1)

/-- The combinations supported on the 3-manifolds whose tangle has a turnback at a cable. -/
def turnbackSpan : Submodule R (PointFilling P →₀ R) :=
  Finsupp.supported R R {F : PointFilling P | F.HasTurnback}

/-- The module `V_p` over the ring `R` of a surface with coloured banded points, by the universal
construction from the invariant `θ_p` at the unit `A`.  Over `ℂ`, for the source's `p`, `A` and
colours, it is the quotient of the 3-manifolds with coloured graphs, which have Jones–Wenzl
idempotents at the points, by the left radical of the form `θ_p (M ∪ -M')`
(`Checks.ColouredGraphs.exists_linearEquiv_colouredStateSpace`).

It consists of the formal combinations of the 3-manifolds with boundary the surface, with weights
and framed tangles ending at the cables of the points, modulo those that `θ_p` cannot tell from zero
after gluing and modulo the manifolds with a turnback at a cable.  Where no ring is named it is the
complex vector space; with no banded points this is the space of `WRT.StateSpace`.

See more: gmw-integral-bases-tqft p.7
See more: gmw-integral-bases-tqft p.8
See more: gilmer-masbaum-integral-lattices-tqft p.6
Convention: `R` is any ring with a map to `ℂ`, where `θ_p` has its values, as `O[1/p]` is (default `ℂ`); any `p`, unit `A`, colours, a default outside the source's case (`p` odd, `A` a primitive `2p`-th root, colours `≤ p - 2`); colour `c` is `c` parallel points with `f_c` put in by dividing out turnbacks; kernel over all glued values; the tensor product axiom needs even colour sums on each component. -/
def PointStateSpace : Type 1 :=
  (PointFilling P →₀ R) ⧸ (pointKernel p A P R ⊔ turnbackSpan P R)
deriving AddCommGroup, Module R

namespace PointStateSpace

variable {P}

/-- The vector `Z_p(M)` of a 3-manifold with boundary the surface with banded points, with its
weight and its framed tangle: the class of the generator of the universal construction.

See more: gmw-integral-bases-tqft p.8
See more: gilmer-masbaum-integral-lattices-tqft p.6 -/
def mk (F : PointFilling P) (R : Type := ℂ) [CommRing R] [Algebra R ℂ] : PointStateSpace p A P R :=
  Submodule.Quotient.mk (Finsupp.single F 1)

end PointStateSpace

end WRT
