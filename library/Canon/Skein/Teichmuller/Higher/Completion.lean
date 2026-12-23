import Canon.FundamentalGroup.FreeLoop
import Canon.Skein.Teichmuller.FockGoncharov.Configuration
import Canon.Surface.SpinStructure
import Mathlib.Algebra.Group.Action.Sum
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Order.Circular

noncomputable section

open Set Filter Topology CategoryTheory MulAction
open scoped Manifold ContDiff NNReal

universe u

namespace HigherTeichmuller

/-- The surface `S − l` cut along a simple lamination `l` on `S`, with its holes.

`carrier` is a smooth surface without boundary, with one or several components. Near the hole `j` it
is the half-open cylinder `collar j`: the circles `r = const` run once around the hole and tend to it
as `r → ∞`. The cylinders are disjoint and closed, and what lies outside them is compact, so that the
holes are exactly the ends of the surface. `IsLBoundary j` says that the hole `j` was made by cutting
along a loop of `l` (an `l`-boundary component); the other holes are the boundary components and
punctures of `S`.

Wider than the source: any set of holes may be taken for the `l`-boundary components, whether or not
they can be glued in pairs, and the surface may be non-orientable.
See more: fock-goncharov-moduli-local-systems, Definition 13.2.
Catalogue: qt-def-the-moduli-spaces-x-un-g-s-l-and-a-un-g-s-l-of-unipotent-loc.
See more: fock-goncharov-moduli-local-systems p.198
See more: fock-goncharov-moduli-local-systems p.199
Convention: any set of holes may be taken for the `l`-boundary components, whether or not they can be glued in pairs; the surface may be non-orientable; the surface has no boundary, its holes are the ends of half-open cylinders. -/
structure CutSurface where
  /-- The surface `S − l`. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [chartedSpace : ChartedSpace ℂ carrier]
  [isManifold : IsManifold 𝓘(ℝ, ℂ) ∞ carrier]
  /-- The holes of `S − l`. -/
  Hole : Type u
  /-- The hole lies at a loop of `l`. -/
  IsLBoundary : Hole → Prop
  /-- The cylinder at a hole. -/
  collar : Hole → Circle × ℝ≥0 → carrier
  /-- The cylinders are embedded, disjoint and closed. -/
  isClosedEmbedding_collar : IsClosedEmbedding fun x : Σ _ : Hole, Circle × ℝ≥0 => collar x.1 x.2
  /-- There are no further ends: outside the open cylinders the surface is compact. -/
  isCompact_core : IsCompact (⋃ j, collar j '' {x | 0 < x.2})ᶜ
  /-- The circle `r = 0` of each cylinder is smooth. -/
  contMDiff_collar : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => collar j (Circle.exp t, 0)
  /-- The velocity of that circle vanishes nowhere. -/
  mfderiv_collar_ne_zero : ∀ j (t : ℝ),
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ => collar j (Circle.exp t, 0)) t ≠ 0

instance _root_.ComplementaryLemmas.topologicalSpaceCutSurface (S' : CutSurface.{u}) :
    TopologicalSpace S'.carrier :=
  S'.topologicalSpace

instance _root_.ComplementaryLemmas.t2SpaceCutSurface (S' : CutSurface.{u}) : T2Space S'.carrier :=
  S'.t2Space

instance _root_.ComplementaryLemmas.chartedSpaceCutSurface (S' : CutSurface.{u}) :
    ChartedSpace ℂ S'.carrier :=
  S'.chartedSpace

instance _root_.ComplementaryLemmas.isManifoldCutSurface (S' : CutSurface.{u}) :
    IsManifold 𝓘(ℝ, ℂ) ∞ S'.carrier :=
  S'.isManifold

/-- The monodromy `ρ(γ) ∈ G` of a local system `ρ : Π₁(X) ⥤ G` along a path `γ`.
See more: fock-goncharov-moduli-local-systems, Definition 13.2.
Catalogue: qt-def-the-moduli-spaces-x-un-g-s-l-and-a-un-g-s-l-of-unipotent-loc. -/
def monodromy {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]
    (ρ : FundamentalGroupoid X ⥤ SingleObj G) {x y : X} (γ : Path x y) : G :=
  ρ.map (FundamentalGroupoid.fromPath ⟦γ⟧)

/-- `g ∈ GL_n(R)` is unipotent: `g − 1` is nilpotent.
See more: fock-goncharov-moduli-local-systems, Definition 13.2.
Catalogue: qt-def-the-moduli-spaces-x-un-g-s-l-and-a-un-g-s-l-of-unipotent-loc. -/
def _root_.Matrix.GeneralLinearGroup.IsUnipotent {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (g : GL n R) : Prop :=
  IsNilpotent ((g : Matrix n n R) - 1)

variable (S' : CutSurface.{u}) {m : ℕ} {K : Type*} [Field K] (G : Subgroup (GL (Fin m) K))

/-- The bundle `T'(S − l)` of the nonzero tangent vectors of `S − l`.
See more: fock-goncharov-moduli-local-systems, Definition 13.2.
Catalogue: qt-def-the-moduli-spaces-x-un-g-s-l-and-a-un-g-s-l-of-unipotent-loc. -/
abbrev CutSurface.tangent : Type u := Manifold.PuncturedTangentBundle 𝓘(ℝ, ℂ) S'.carrier

/-- The projection `T'(S − l) → S − l` to the foot point.
See more: fock-goncharov-moduli-local-systems, Definition 13.2.
Catalogue: qt-def-the-moduli-spaces-x-un-g-s-l-and-a-un-g-s-l-of-unipotent-loc. -/
abbrev CutSurface.proj : C(S'.tangent, S'.carrier) := Manifold.PuncturedTangentBundle.proj

/-- The circle around the hole `j`, lifted to `T'(S − l)` by its velocity.
See more: fock-goncharov-moduli-local-systems, Definition 13.2.
Catalogue: qt-def-the-moduli-spaces-x-un-g-s-l-and-a-un-g-s-l-of-unipotent-loc. -/
def _root_.ComplementaryLemmas.peripheralLift (j : S'.Hole) : C(Circle, S'.tangent) :=
  Manifold.PuncturedTangentBundle.tangentLift (fun z => S'.collar j (z, 0)) (S'.contMDiff_collar j)
    (S'.mfderiv_collar_ne_zero j)

/-- The base point of the lifted circle around the hole `j`.
See more: fock-goncharov-moduli-local-systems, Definition 13.2.
Catalogue: qt-def-the-moduli-spaces-x-un-g-s-l-and-a-un-g-s-l-of-unipotent-loc. -/
abbrev CutSurface.base (j : S'.Hole) : S'.tangent := ComplementaryLemmas.peripheralLift S' j 1

/-- The tangential lift of the peripheral loop of the hole `j`, as a path: once around the lifted
circle.
See more: fock-goncharov-moduli-local-systems, Definition 13.2.
Catalogue: qt-def-the-moduli-spaces-x-un-g-s-l-and-a-un-g-s-l-of-unipotent-loc. -/
def CutSurface.loop (j : S'.Hole) : Path (S'.base j) (S'.base j) :=
  FundamentalGroup.circleLoop (ComplementaryLemmas.peripheralLift S' j)

/-- The peripheral loop of the hole `j` in `S − l`.
See more: fock-goncharov-moduli-local-systems, Definition 13.2.
Catalogue: qt-def-the-moduli-spaces-x-un-g-s-l-and-a-un-g-s-l-of-unipotent-loc. -/
def CutSurface.peripheral (j : S'.Hole) : Path (S'.proj (S'.base j)) (S'.proj (S'.base j)) :=
  (S'.loop j).map S'.proj.continuous

/-- A framed `G`-local system on `S − l`, unipotent around the `l`-boundary components: `ρ` with a
flag `β_j` at each hole invariant under the monodromy around it, that monodromy unipotent when `j`
is an `l`-boundary component.
See more: fock-goncharov-moduli-local-systems, Definition 13.2.
Catalogue: qt-def-the-moduli-spaces-x-un-g-s-l-and-a-un-g-s-l-of-unipotent-loc.
See more: fock-goncharov-moduli-local-systems p.199
See more: fock-goncharov-moduli-local-systems p.36
Convention: `B` is any set on which `G` acts, meant for the variety of flags; `G` is a group of matrices and `g` is unipotent if `g − 1` is nilpotent. The points of the moduli space are the isomorphism classes, `unipotentFramedModuli`. -/
structure UnipotentFramedLocalSystem (B : Type*) [MulAction G B] where
  ρ : FundamentalGroupoid S'.carrier ⥤ SingleObj G
  framing : S'.Hole → B
  framing_fixed : ∀ j, monodromy ρ (S'.peripheral j) • framing j = framing j
  isUnipotent : ∀ j, S'.IsLBoundary j →
    ((monodromy ρ (S'.peripheral j) : G) : GL (Fin m) K).IsUnipotent

variable {S' G} in
/-- Isomorphic framed local systems: a gauge `η` conjugates the monodromies and moves the flags.
See more: fock-goncharov-moduli-local-systems, Definition 13.2.
Catalogue: qt-def-the-moduli-spaces-x-un-g-s-l-and-a-un-g-s-l-of-unipotent-loc. -/
def UnipotentFramedLocalSystem.IsIso {B : Type*} [MulAction G B]
    (a b : UnipotentFramedLocalSystem S' G B) : Prop :=
  ∃ η : S'.carrier → G, (∀ (x y : S'.carrier) (γ : Path x y),
    monodromy b.ρ γ = η y * monodromy a.ρ γ * (η x)⁻¹) ∧
      ∀ j, b.framing j = η (S'.proj (S'.base j)) • a.framing j

/-- The moduli space `X^un_{G,S−l}`: the isomorphism classes of `UnipotentFramedLocalSystem`, with
`B` the flag variety.
See more: fock-goncharov-moduli-local-systems, Definition 13.2.
Catalogue: qt-def-the-moduli-spaces-x-un-g-s-l-and-a-un-g-s-l-of-unipotent-loc. -/
def unipotentFramedModuli (B : Type*) [MulAction G B] : Type _ :=
  Quot (UnipotentFramedLocalSystem.IsIso (S' := S') (G := G) (B := B))

/-- A twisted unipotent `G`-local system on `S − l` decorated at the holes inherited from `S`:
a local system on `T'(S − l)` with monodromy `s_G` around the circle in each fibre, unipotent
monodromy along the tangential lift of each `l`-boundary loop, and at each other hole a point of `A`
it fixes. The circle in the fibre through `v` is `t ↦ cos (2πt) v + sin (2πt) e`, for each `e` not
proportional to `v`; `e` and `-e` give its two directions, as `s_G` is its own inverse.

No invariant flag or point of `A` is kept at an `l`-boundary component. FG's Definition 13.2 is
worded as here; the paragraph after it calls the space the quotient `A_{G,S−l}/H^k`. By our
reading (not printed, not proved here) that quotient keeps an invariant flag at each `l`-boundary
component, so ours differs from it where the monodromy there is unipotent but not regular.
FG Lemma 13.1 prints that this monodromy is regular unipotent for limits of positive
configurations.
See more: fock-goncharov-moduli-local-systems, Definition 13.2.
Catalogue: qt-def-the-moduli-spaces-x-un-g-s-l-and-a-un-g-s-l-of-unipotent-loc.
See more: fock-goncharov-moduli-local-systems p.199
See more: fock-goncharov-moduli-local-systems p.41
Convention: as Definition 13.2 is worded, nothing is kept at an `l`-boundary component but the unipotent monodromy. The quotient by `H^k` named after it keeps an invariant flag there, which is the only one if the monodromy is regular unipotent (Lemma 13.1). `A` is any set with an action of `G`. -/
structure UnipotentDecoratedLocalSystem (A : Type*) [MulAction G A] (s : G) where
  ρ : FundamentalGroupoid S'.tangent ⥤ SingleObj G
  twisted : ∀ (v : S'.tangent) (e : TangentSpace 𝓘(ℝ, ℂ) v.1.1)
    (h : LinearIndependent ℝ ![v.1.2, e]),
    monodromy ρ (FundamentalGroup.circleLoop (Surface.fibreCircle v e h)) = s
  decoration : {j // ¬S'.IsLBoundary j} → A
  decoration_fixed : ∀ j, monodromy ρ (S'.loop j.1) • decoration j = decoration j
  isUnipotent : ∀ j, S'.IsLBoundary j →
    ((monodromy ρ (S'.loop j) : G) : GL (Fin m) K).IsUnipotent

variable {S' G} in
/-- Isomorphic decorated twisted local systems: a gauge on `T'(S − l)` moving the decorations.
See more: fock-goncharov-moduli-local-systems, Definition 13.2.
Catalogue: qt-def-the-moduli-spaces-x-un-g-s-l-and-a-un-g-s-l-of-unipotent-loc. -/
def UnipotentDecoratedLocalSystem.IsIso {A : Type*} [MulAction G A] {s : G}
    (a b : UnipotentDecoratedLocalSystem S' G A s) : Prop :=
  ∃ η : S'.tangent → G, (∀ (x y : S'.tangent) (γ : Path x y),
    monodromy b.ρ γ = η y * monodromy a.ρ γ * (η x)⁻¹) ∧
      ∀ j, b.decoration j = η (S'.base j.1) • a.decoration j

/-- The moduli space `A^un_{G,S−l}`: the isomorphism classes of `UnipotentDecoratedLocalSystem`, with
`A` the principal affine space. On the difference to the quotient `A_{G,S−l}/H^k` at non-regular
unipotent monodromy see there.
See more: fock-goncharov-moduli-local-systems, Definition 13.2.
Catalogue: qt-def-the-moduli-spaces-x-un-g-s-l-and-a-un-g-s-l-of-unipotent-loc. -/
def unipotentDecoratedModuli (A : Type*) [MulAction G A] (s : G) : Type _ :=
  Quot (UnipotentDecoratedLocalSystem.IsIso (S' := S') (G := G) (A := A) (s := s))

end HigherTeichmuller

namespace MulAction

variable {G B : Type*} [Group G] [MulAction G B] [TopologicalSpace B]

/-- Configurations `ψ_n` on `C` converge to the positive configuration `ψ'` on `C'` under
`p : C → C'` (a surjective map of cyclic sets in the source), `Pos` the positive configurations
on `C'`: `ψ' ∈ Pos`, and some representatives `ψ̃_n : C → B` converge pointwise to `φ ∘ p`,
`φ : C' → B` representing `ψ'`.
See more: fock-goncharov-moduli-local-systems, Definition 13.3.
Catalogue: qt-def-convergence-of-positive-configurations-of-flags-under-a-surj. -/
def ConfigurationTendsto {C C' : Type*} (Pos : Set (configurationSpace G B C')) (p : C → C')
    (ψ : ℕ → configurationSpace G B C) (ψ' : configurationSpace G B C') : Prop :=
  ψ' ∈ Pos ∧ ∃ f : ℕ → C → B, (∀ n, configurationSpace.mk (f n) = ψ n) ∧
    ∃ φ : C' → B, configurationSpace.mk φ = ψ' ∧ Tendsto f atTop (𝓝 (φ ∘ p))

end MulAction

namespace HigherTeichmuller

variable {C : Type u} [CircularOrder C] {G B : Type*} [Group G] [MulAction G B]

/-- A configuration `ψ` on `X` is positive along `q : D → C`, `e : D → X`: for every `x : Fin k → D`
with `e ∘ x` injective and `q ∘ x` in the cyclic order of `C`, the configuration `ψ ∘ e ∘ x` of `k`
points lies in `Pos k (q ∘ x)`, the set of positive configurations at the places `q ∘ x`. For flags
this set does not depend on the places (for `SL_{n+1}` it is `positiveConfigurations n k`); for
flags decorated at some of the places see `ComplementaryLemmas.decoratedPositive`. For `q = e = id` this is
positivity of a map from the cyclic set `C`; for a petal `μ`, `D = π⁻¹(μ)`.
See more: fock-goncharov-moduli-local-systems, Definition 1.5.
See more: fock-goncharov-moduli-local-systems, Definition 13.4.
Catalogue: qt-def-convergence-of-a-sequence-of-points-of-the-higher-teichm-lle. -/
def IsPositiveAlong (Pos : ∀ k : ℕ, (Fin k → C) → Set (configurationSpace G B (Fin k)))
    {D X : Type*} (q : D → C) (e : D → X) (ψ : configurationSpace G B X) : Prop :=
  ∀ (k : ℕ) (x : Fin k → D), Function.Injective (e ∘ x) →
    (∀ i j l, i < j → j < l → sbtw (q (x i)) (q (x j)) (q (x l))) →
      configurationSpace.comap (e ∘ x) ψ ∈ Pos k (q ∘ x)

/-- The positive configurations of flags decorated at the places in `F`, for the `A`-spaces. `B` are
the flags, `A` the affine flags up to `s_G`, `flag` sends an affine flag to its flag; `F ⊆ C` are the
points `F∞(S)` of `G∞(S)`, the lifts of the holes of `S`. At the places `p 0, …, p (k - 1)` there are
`k` points of `B ⊕ A`, an affine flag at those in `F` and a flag at the others; the underlying flags
form a positive configuration (`PosB`), and so do the affine flags (`PosA m`: the classes up to `s_G`
of the positive configurations of `m` affine flags).

The source works with positive maps `ψ` on the double cover of `F∞(S)` such that `ψ (σ x) = s_G ψ x`
for its involution `σ`. Up to `s_G` such a map is a map on `F∞(S)` itself; it determines `ψ` up to a
common factor `s_G`, as the signs in a positive configuration are fixed by any one of them.
See more: fock-goncharov-moduli-local-systems, §8.6, unnumbered.
See more: fock-goncharov-moduli-local-systems, Definition 13.5.
Catalogue: qt-def-completions-b-x-g-s-and-b-a-g-s-of-the-higher-teichm-ller-sp. -/
def _root_.ComplementaryLemmas.decoratedPositive {A : Type*} [MulAction G A] (F : Set C) (flag : A → B)
    (PosB : ∀ k : ℕ, Set (configurationSpace G B (Fin k)))
    (PosA : ∀ k : ℕ, Set (configurationSpace G A (Fin k))) (k : ℕ) (p : Fin k → C) :
    Set (configurationSpace G (B ⊕ A) (Fin k)) :=
  {ψ | ∃ f : Fin k → B ⊕ A, configurationSpace.mk f = ψ ∧ (∀ i, (f i).isRight ↔ p i ∈ F) ∧
    configurationSpace.mk (Sum.elim id flag ∘ f) ∈ PosB k ∧
    ∀ (m : ℕ) (i : Fin m → Fin k) (a : Fin m → A), StrictMono i → f ∘ i = Sum.inr ∘ a →
      configurationSpace.mk a ∈ PosA m}

variable (C) in
/-- `X⁺_{G,S} = Conf⁺_{C,π}(B)`: the positive configurations on `C = G∞(S)` fixed by `π = π₁(S)`.
With `Pos` from `ComplementaryLemmas.decoratedPositive` it is `A⁺_{G,S}`.
See more: fock-goncharov-moduli-local-systems, Definition 13.4.
Catalogue: qt-def-convergence-of-a-sequence-of-points-of-the-higher-teichm-lle. -/
def positiveFixedConfigurations
    (Pos : ∀ k : ℕ, (Fin k → C) → Set (configurationSpace G B (Fin k)))
    (π : Type*) [Group π] [MulAction π C] : Set (configurationSpace G B C) :=
  {ψ | IsPositiveAlong Pos (id : C → C) id ψ} ∩ fixedConfigurations G B C π

/-- `x, y ∈ C` are separated by the gluing `r`: a glued pair `a ∼ b` (the endpoints of a leaf of
the lifted lamination `l̃`, a chord of `C`) has them strictly on its two sides.
See more: fock-goncharov-moduli-local-systems, Definition 13.4.
Catalogue: qt-def-convergence-of-a-sequence-of-points-of-the-higher-teichm-lle. -/
def IsSeparated (r : Setoid C) (x y : C) : Prop := ∃ a b, r a b ∧ sbtw a x b ∧ sbtw b y a

/-- A complementary region of the glued chords: a maximal subset of `C` no two of whose points are
separated by a chord.
See more: fock-goncharov-moduli-local-systems, Definition 13.4.
Catalogue: qt-def-convergence-of-a-sequence-of-points-of-the-higher-teichm-lle. -/
def IsRegion (r : Setoid C) (R : Set C) : Prop :=
  Maximal (fun R : Set C => ∀ x ∈ R, ∀ y ∈ R, ¬IsSeparated r x y) R

/-- The petals (maximal cyclic subsets) of the cacti set `C/r`: the images in `C/r` of the
complementary regions of the glued chords.
See more: fock-goncharov-moduli-local-systems, Definition 13.4.
Catalogue: qt-def-convergence-of-a-sequence-of-points-of-the-higher-teichm-lle. -/
def cactiPieces (r : Setoid C) : Set (Set (Quotient r)) :=
  {μ | ∃ R, IsRegion r R ∧ Quotient.mk r '' R = μ}

variable (G B) in
/-- Limit data on `C/r`: a configuration `ψ^μ : μ → B` on each petal `μ`.
See more: fock-goncharov-moduli-local-systems, Definition 13.5.
Catalogue: qt-def-completions-b-x-g-s-and-b-a-g-s-of-the-higher-teichm-ller-sp. -/
abbrev CactiCell (r : Setoid C) : Type _ := ∀ μ : cactiPieces r, configurationSpace G B μ.1

/-- The positive configurations on `μ ⊆ C/r`: positive along `π⁻¹(μ) → μ`.
See more: fock-goncharov-moduli-local-systems, Definition 13.4.
Catalogue: qt-def-convergence-of-a-sequence-of-points-of-the-higher-teichm-lle. -/
def piecePositive (Pos : ∀ k : ℕ, (Fin k → C) → Set (configurationSpace G B (Fin k)))
    (r : Setoid C) (μ : Set (Quotient r)) : Set (configurationSpace G B μ) :=
  {y | IsPositiveAlong Pos (Subtype.val : {c // Quotient.mk r c ∈ μ} → C) (fun c => ⟨_, c.2⟩) y}

/-- Limit data along `r` is `π`-equivariant: for `γ ∈ π` carrying `π⁻¹(μ)` into `π⁻¹(ν)`, the data
on `ν` pulled back along `γ` is the data on `μ` (as configurations on `π⁻¹(μ)`). With no gluing
this is `MulAction.fixedConfigurations`.
See more: fock-goncharov-moduli-local-systems, Definition 13.5.
Catalogue: qt-def-completions-b-x-g-s-and-b-a-g-s-of-the-higher-teichm-ller-sp. -/
def IsEquivariantCell (π : Type*) [Group π] [MulAction π C] {r : Setoid C}
    (x : CactiCell G B r) : Prop :=
  ∀ (γ : π) (μ ν : cactiPieces r) (h : ∀ c, Quotient.mk r c ∈ μ.1 → Quotient.mk r (γ • c) ∈ ν.1),
    configurationSpace.comap (fun c : {c // Quotient.mk r c ∈ μ.1} => (⟨_, h c.1 c.2⟩ : ν.1))
      (x ν) =
    configurationSpace.comap (fun c : {c // Quotient.mk r c ∈ μ.1} => (⟨_, c.2⟩ : μ.1)) (x μ)

/-- The cyclic set `C = G∞(S)` with the action of `π = π₁(S)` and the simple laminations `l` on `S`
(`∅` included), each listed once and recorded by the gluing `glue l` of the endpoints of its preimage
`l̃` in the universal cover, so that `C / glue l = G∞(S, l)`; `∅` glues nothing.

`π` acts by automorphisms of the cyclic set, and carries `l̃` to itself. As for a simple lamination in
a cyclic set, `l̃` is a set of disjoint pairs (a class of `glue l` has at most two points), no two of
which cross; so a pair does not cross its translates either.

Wider than the source: any family of such laminations that contains `∅` may be listed, and they may
have infinitely many `π`-orbits of pairs.
See more: fock-goncharov-moduli-local-systems, §13.1, unnumbered.
See more: fock-goncharov-moduli-local-systems, Definition 13.4.
Catalogue: qt-def-convergence-of-a-sequence-of-points-of-the-higher-teichm-lle.
See more: fock-goncharov-moduli-local-systems p.198
See more: fock-goncharov-moduli-local-systems p.197
Convention: the laminations of `S` are given by their lifts to the cyclic set; any family of `π`-invariant simple laminations that contains `∅` may be listed, where the source takes the lifts of all simple laminations on `S`, and they may have infinitely many `π`-orbits of pairs. -/
structure LaminatedCyclicSet (C : Type u) [CircularOrder C] (π : Type*) [Group π]
    [MulAction π C] where
  /-- `π` preserves the cyclic order. -/
  sbtw_smul : ∀ (γ : π) (a b c : C), sbtw a b c → sbtw (γ • a) (γ • b) (γ • c)
  /-- The simple laminations. -/
  Lamination : Type u
  /-- The empty lamination. -/
  empty : Lamination
  /-- The gluing of the endpoints of the lifted lamination. -/
  glue : Lamination → Setoid C
  /-- A lamination is determined by its lift. -/
  glue_injective : Function.Injective glue
  glue_empty : glue empty = ⊥
  /-- The lifted lamination is invariant under `π`. -/
  glue_smul : ∀ l (γ : π) a b, glue l a b → glue l (γ • a) (γ • b)
  glue_pair : ∀ l a b c, glue l a b → glue l a c → a = b ∨ a = c ∨ b = c
  glue_nonCrossing : ∀ l a b c d, glue l a b → glue l c d → ¬(sbtw a c b ∧ sbtw b d a)

variable {π : Type*} [Group π] [MulAction π C]

/-- The cell of `l`: positive, `π`-equivariant limit data along `l`. (FG identify it with
`X^{+,un}_{G,S−l}`, and for decorated flags with `A^{+,un}_{G,S−l}`; these identifications are not
made here.)
See more: fock-goncharov-moduli-local-systems, Definition 13.5.
Catalogue: qt-def-completions-b-x-g-s-and-b-a-g-s-of-the-higher-teichm-ller-sp. -/
def LaminatedCyclicSet.Cell (L : LaminatedCyclicSet C π)
    (Pos : ∀ k : ℕ, (Fin k → C) → Set (configurationSpace G B (Fin k))) (l : L.Lamination) :
    Type _ :=
  {x : CactiCell G B (L.glue l) //
    (∀ μ, x μ ∈ piecePositive Pos (L.glue l) μ.1) ∧ IsEquivariantCell π x}

/-- The completion of a higher Teichmüller space: the disjoint union of the cells of the simple
laminations `l`. It is `B(X⁺_{G,S})` for the flags `B` and their positive configurations, and
`B(A⁺_{G,S})` for flags decorated at the points of `F∞(S)`, with `ComplementaryLemmas.decoratedPositive` for
`Pos`: the `A`-spaces keep an affine flag at each hole of `S`, and at an `l`-boundary component only
the flag.
See more: fock-goncharov-moduli-local-systems, Definition 13.5.
Catalogue: qt-def-completions-b-x-g-s-and-b-a-g-s-of-the-higher-teichm-ller-sp. -/
def LaminatedCyclicSet.Completion (L : LaminatedCyclicSet C π)
    (Pos : ∀ k : ℕ, (Fin k → C) → Set (configurationSpace G B (Fin k))) : Type _ :=
  Σ l : L.Lamination, L.Cell Pos l

/-- A point `ψ` of `X⁺_{G,S}` as a point of the cell of `∅` (where `C/∅ = C`): `[ψ ∘ out]` on the
petal.
See more: fock-goncharov-moduli-local-systems, Definition 13.5.
Catalogue: qt-def-completions-b-x-g-s-and-b-a-g-s-of-the-higher-teichm-ller-sp. -/
def LaminatedCyclicSet.toCompletion (L : LaminatedCyclicSet C π)
    {Pos : ∀ k : ℕ, (Fin k → C) → Set (configurationSpace G B (Fin k))}
    (ψ : positiveFixedConfigurations C Pos π) : L.Completion Pos :=
  ⟨L.empty, fun μ => configurationSpace.comap (fun y : μ.1 => y.1.out) ψ.1, by
    have hb (a b : C) (h : L.glue L.empty a b) : a = b := by
      rw [L.glue_empty, Setoid.bot_def] at h
      exact h
    have hr (c : C) : (Quotient.mk (L.glue L.empty) c).out = c := hb _ _ (Quotient.mk_out c)
    obtain ⟨ψ, hpos, hfix⟩ := ψ
    induction ψ using Quotient.inductionOn with | h f => ?_
    refine ⟨fun μ k x hx hc => ?_, fun γ μ ν h => ?_⟩
    · have := hpos k (Subtype.val ∘ x)
        (fun i j e => hx (Subtype.ext (congrArg (Quotient.mk _) e))) hc
      change configurationSpace.mk (fun i => f (Quotient.mk _ (x i).1).out) ∈ Pos k _
      simp only [hr]
      exact this
    · have e := congrArg (configurationSpace.comap
        (Subtype.val : {c // Quotient.mk (L.glue L.empty) c ∈ μ.1} → C)) (hfix γ⁻¹)
      simp only [inv_inv] at e
      change configurationSpace.mk (fun c : {c // _} => f (Quotient.mk _ (γ • c.1)).out) =
        configurationSpace.mk (fun c : {c // _} => f (Quotient.mk _ c.1).out)
      simp only [hr]
      exact e⟩

variable [TopologicalSpace B]

/-- `ψ_n` converges to `x` along `C/r`: for each petal `μ`, the restrictions `ψ_n^μ` to `π⁻¹(μ)`
converge under `π⁻¹(μ) → μ` to the positive configuration `x μ` (`ConfigurationTendsto`).
See more: fock-goncharov-moduli-local-systems, Definition 13.4.
Catalogue: qt-def-convergence-of-a-sequence-of-points-of-the-higher-teichm-lle. -/
def TendstoCell (Pos : ∀ k : ℕ, (Fin k → C) → Set (configurationSpace G B (Fin k))) (r : Setoid C)
    (ψ : ℕ → configurationSpace G B C) (x : CactiCell G B r) : Prop :=
  ∀ μ : cactiPieces r, ConfigurationTendsto (piecePositive Pos r μ.1)
    (fun c : {c // Quotient.mk r c ∈ μ.1} => (⟨_, c.2⟩ : μ.1))
    (fun n => configurationSpace.comap Subtype.val (ψ n)) (x μ)

/-- A sequence `ψ_n` of points of `X⁺_{G,S}` is convergent: along some simple lamination `l` it
converges to positive limit data.
See more: fock-goncharov-moduli-local-systems, Definition 13.4.
Catalogue: qt-def-convergence-of-a-sequence-of-points-of-the-higher-teichm-lle. -/
def LaminatedCyclicSet.IsConvergent (L : LaminatedCyclicSet C π)
    {Pos : ∀ k : ℕ, (Fin k → C) → Set (configurationSpace G B (Fin k))}
    (ψ : ℕ → positiveFixedConfigurations C Pos π) : Prop :=
  ∃ l, ∃ x : CactiCell G B (L.glue l), TendstoCell Pos (L.glue l) (fun n => (ψ n).1) x

/-- The topology of Definition 13.4: `U` is open when (a) for every `l`, the points `x` of the cell
of `l` with `⟨l, x⟩ ∈ U` form an open set in the subspace topology of `CactiCell` (product over the
petals of quotient topologies), and (b) every sequence of `X⁺_{G,S}` converging along some `l` to a
point of `U` eventually lies in `U`. This is the finest topology in which each cell inclusion is
continuous and every 13.4-convergent sequence converges to its limit; degenerations from one
non-empty cell into another are not imposed.
See more: fock-goncharov-moduli-local-systems, Definition 13.5.
Catalogue: qt-def-completions-b-x-g-s-and-b-a-g-s-of-the-higher-teichm-ller-sp. -/
instance instTopologicalSpaceCompletion (L : LaminatedCyclicSet C π)
    (Pos : ∀ k : ℕ, (Fin k → C) → Set (configurationSpace G B (Fin k))) :
    TopologicalSpace (L.Completion Pos) where
  IsOpen U := (∀ l, IsOpen[.induced (fun x : L.Cell Pos l => x.1) inferInstance]
      (Sigma.mk l ⁻¹' U)) ∧
    ∀ l (x : L.Cell Pos l), (⟨l, x⟩ : L.Completion Pos) ∈ U →
      ∀ ψ : ℕ → positiveFixedConfigurations C Pos π,
        TendstoCell Pos (L.glue l) (fun n => (ψ n).1) x.1 →
          ∀ᶠ n in atTop, L.toCompletion (ψ n) ∈ U
  isOpen_univ :=
    ⟨fun _ => @isOpen_univ _ (_), fun _ _ _ _ _ => Eventually.of_forall fun _ => trivial⟩
  isOpen_inter _ _ hU hV := ⟨fun l => @IsOpen.inter _ (_) _ _ (hU.1 l) (hV.1 l),
    fun l x hx ψ hψ => (hU.2 l x hx.1 ψ hψ).and (hV.2 l x hx.2 ψ hψ)⟩
  isOpen_sUnion S h := by
    refine ⟨fun l => ?_, fun l x hx ψ hψ => ?_⟩
    · have e : Sigma.mk l ⁻¹' ⋃₀ S = ⋃ U ∈ S, Sigma.mk l ⁻¹' U := preimage_sUnion
      exact e ▸ @isOpen_biUnion _ _ (_) _ _ fun U hU => (h U hU).1 l
    · obtain ⟨U, hU, hxU⟩ := hx
      exact ((h U hU).2 l x hxU ψ hψ).mono fun _ hn => ⟨U, hU, hn⟩

end HigherTeichmuller
