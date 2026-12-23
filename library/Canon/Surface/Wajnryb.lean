/-
The data of Wajnryb's presentation of the mapping class group.
-/
import Canon.Surface.Basic
import Canon.Lemmas.Surface.PlanarPoint
import Canon.Surface.CurveChain
import Canon.Surface.Intersection
import Canon.Surface.RegularNeighbourhood
import Canon.Surface.HomeoDehnTwist
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Commutator

/-!
# Configurations and relators for Wajnryb's presentation

Wajnryb presents the mapping class group of a closed surface on the Dehn twists about Humphries'
curves.  The curves are a chain `c 1, …, c (2 g)` and a boundary circle `c 0` of a regular
neighbourhood of the first three; the relations are braid relations, a chain relation, a lantern
relation and a hyperelliptic relation, in which some twists are written as conjugates of the
generators.

## Main definitions

* `MonoidHom.IsPresentation φ R`: `φ` presents its target with relators `R`.
* `Surface.braidRelators c`: commutation and braid relators of a family of curves.
* `Surface.IsNamedConjugate o c φ a u`: the word `u` names the twist about `a` as a conjugate of
  a generator.
* `Surface.HomeoMod.FixesCurve φ a`: the mapping class `φ` carries `a` to an isotopic curve.
* `Surface.IsChainNeighbourhood a b c d e N`: the two-holed torus around a chain of three curves
  `a`, `b`, `c`, bounded by `d` and `e`.
* `Surface.IsLanternPiece`, `Surface.IsPantsCut`: the configuration of the lantern relation.
-/

open Function
open scoped Manifold ContDiff commutatorElement

/-- The homomorphism `φ` from a free group *presents* its target with the relators `R`: it is
surjective and its kernel is the normal closure of `R`.

See more: standard textbooks
Convention: stated for any homomorphism of groups, the source being the free group on the generators in the intended use; for that source it says that `φ` induces an isomorphism of the presented group of `R` with the target. -/
def MonoidHom.IsPresentation {F G : Type*} [Group F] [Group G] (φ : F →* G) (R : Set F) : Prop :=
  Function.Surjective φ ∧ φ.ker = Subgroup.normalClosure R

namespace Surface

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

open FreeGroup (of)

/-- The braid relators of a family of curves `c`, the relations (A) of Wajnryb's presentation for
the curves of its generators: the commutator of `x i` and `x j` when `c i` and `c j` are disjoint,
and `x i x j x i (x j x i x j)⁻¹` when they cross once, for `i ≠ j`.

See more: korkmaz-low-dimensional-homology p.2
Convention: as in relations (A) of Wajnryb and for Artin, the braid relations include the commutations of disjoint twists, not only the relations of intersecting curves; written for any family, Humphries' curves intended; commutator `x y x⁻¹ y⁻¹`; other pairs give no relator. -/
def braidRelators (c : ι → Set X) : Set (FreeGroup ι) :=
  {r | ∃ i j, i ≠ j ∧ ((Disjoint (c i) (c j) ∧ r = ⁅of i, of j⁆) ∨
    (CrossOnce (c i) (c j) ∧ r = of i * of j * of i * (of j * of i * of j)⁻¹))}

/-- The subset `P` of a surface is a *lantern* with boundary curves `b`: an embedded copy of the
compact surface of genus zero with four boundary circles and no punctures, whose boundary as a
surface consists of the four pairwise disjoint simple closed curves `b k`.

See more: standard textbooks
Convention: the boundary is that of `P` as a surface, its points with no neighbourhood in `P` like the plane, so a boundary circle of the surrounding surface may be one of the four; without such boundary it is the frontier. Compact: the boundary circles are intact. -/
def IsLanternPiece (P : Set X) (b : Fin 4 → Set X) : Prop :=
  IsCompact P ∧ IsOfType P 0 4 0 ∧ (∀ k, IsSimpleClosedCurve (b k)) ∧
    Pairwise (Disjoint on b) ∧ Subtype.val '' {x : P | ¬ IsPlanarAt x} = ⋃ k, b k

/-- The curve `c` lies in the interior of the surface `P` and cuts it into two pairs of pants.

See more: standard textbooks
Convention: the interior is that of `P` as a surface, its points with a neighbourhood in `P` like the plane; where the surface around `P` has no boundary it is the topological interior. -/
def IsPantsCut (P c : Set X) : Prop :=
  IsSimpleClosedCurve c ∧ c ⊆ Subtype.val '' {x : P | IsPlanarAt x} ∧ ∃ A B : Set X,
    IsClosed A ∧ IsClosed B ∧ A ∪ B = P ∧ A ∩ B = c ∧ IsOfType A 0 3 0 ∧ IsOfType B 0 3 0

/-- The set `N` is a regular neighbourhood of the chain of three curves `a`, `b`, `c`, that is,
`a` misses `c` and `b` crosses each of them once; it is a torus with two boundary circles `d` and
`e`.

See more: korkmaz-low-dimensional-homology p.2
Convention: that the three curves are nonseparating follows from the crossings and is not asked. -/
structure IsChainNeighbourhood (a b c d e N : Set X) : Prop where
  /-- The three curves form a chain. -/
  isCurveChain : IsCurveChain ![a, b, c]
  /-- `N` is a regular neighbourhood of their union. -/
  isRegularNeighbourhood : IsRegularNeighbourhood N (a ∪ b ∪ c)
  /-- It is a torus with two boundary circles. -/
  isOfType : IsOfType N 1 2 0
  /-- The boundary circle `d` is a simple closed curve. -/
  isSimpleClosedCurve_fst : IsSimpleClosedCurve d
  /-- The boundary circle `e` is a simple closed curve. -/
  isSimpleClosedCurve_snd : IsSimpleClosedCurve e
  /-- The two circles are disjoint. -/
  disjoint_boundary : Disjoint d e
  /-- They make up the boundary. -/
  frontier_eq : frontier N = d ∪ e

section NamedConjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]

/-- The element `u` of the free group is a *named conjugate* of the curve `a`, for the curves
`c i` of the generators and the homomorphism `φ`: `u = w x_i w⁻¹` for some word `w` and label `i`
such that `φ w` carries `c i` to a curve isotopic to `a`.

See more: standard textbooks -/
def IsNamedConjugate (o : Manifold.Orientation I S) (c : ι → Set S)
    (φ : FreeGroup ι →* HomeoMod o (∅ : Set S)) (a : Set S) (u : FreeGroup ι) : Prop :=
  ∃ (w : FreeGroup ι) (i : ι) (h : homeoGroup o (∅ : Set S)),
    u = w * of i * w⁻¹ ∧ φ w = QuotientGroup.mk h ∧
      IsotopicWithCompactSupport ((h : S ≃ₜ S) '' c i) a

/-- The mapping class `φ` *fixes the curve* `a` up to isotopy: a representative of `φ` carries
`a` onto a curve isotopic to `a`.

See more: standard textbooks
Convention: isotopy has compact support; on a compact surface it does not matter which representative is taken. -/
def HomeoMod.FixesCurve {o : Manifold.Orientation I S} (φ : HomeoMod o (∅ : Set S)) (a : Set S) :
    Prop :=
  ∃ h : homeoGroup o (∅ : Set S), (QuotientGroup.mk h : HomeoMod o (∅ : Set S)) = φ ∧
    IsotopicWithCompactSupport ((h : S ≃ₜ S) '' a) a

end NamedConjugate

end Surface
