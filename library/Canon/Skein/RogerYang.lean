/-
The skein module of arcs and links of Roger and Yang.
-/
import Canon.Skein.TangleRelations
import Canon.Skein.RogerYang.Link
import Canon.Lemmas.Skein.RogerYangStack

/-!
# The skein module of arcs and links

For an oriented surface `Sbar` with a set `V` of punctures, a commutative ring `R`, a unit `s`
standing for `q ^ (1/2)` and a unit `u v` for each puncture, the skein module of arcs and links is
the free module on the isotopy classes of generalized framed links divided by four local
relations: the Kauffman bracket relation, the framing relation, the puncture-skein relation and
the puncture relation.

Diagrams are drawn with vertical framing.  The pictures at a puncture are carried by coordinate
balls that are products of an oriented chart of the surface and a change of heights, so that the
two resolutions of two consecutive ends are told apart by the orientation of the surface and by
which end is the higher one.

## Main definitions

* `Skein.RogerYang.Link.stack L₁ L₂`: the link `L₁` above the link `L₂`; `Link.empty`.
* `Skein.RogerYang.IsCrossingTriple`, `IsTrivialLoopUnion`, `IsPunctureTriple`,
  `IsPunctureLoopUnion`: the four local configurations.
* `Skein.RogerYang.relators o R s u`: the four relations.
* `Skein.RogerYang.SkeinModule o R s u` and `SkeinModule.mk`: the skein module and the class of a
  link in it.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}

/-- The empty generalized framed link: it has no component and no point.

See more: roger-yang-skein-algebra-arcs p.6 -/
def Link.empty (V : Set Sbar) : Link V :=
  ⟨∅, 0, 0, _, _, isLinkParam_empty, by simp [bandSystemSet, bandSet, arcBandSet]⟩

/-- The stack of two generalized framed links, the first above the second: the first is pushed to
the positive heights by `t ↦ exp t`, the second to the negative heights by `t ↦ -exp (-t)`.

See more: roger-yang-skein-algebra-arcs p.6
Convention: the positive and negative half-lines stand for the halves (1/2, 1) and (0, 1/2) of the source's interval. -/
def Link.stack (L₁ L₂ : Link V) : Link V :=
  ⟨Prod.map id Height.up '' L₁.1 ∪ Prod.map id Height.down '' L₂.1, by
    obtain ⟨n, m, c, a, hP, e⟩ := L₁.2
    obtain ⟨n', m', c', a', hP', e'⟩ := L₂.2
    refine ⟨_, _, _, _, hP.stack hP', ?_⟩
    rw [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp,
      TangleStack.bandSystemSet_comp, ← e, ← e']⟩

/-- The two standard strands ending at a puncture, which is the vertical axis of `ℝ³`: vertical
ribbons of half-width `1/4`, the higher one at height `1` over the negative first axis, the lower
one at height `-1` over the positive first axis. -/
def punctureStrands : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 1 = 0 ∧ p 0 ≤ 0 ∧ |p 2 - 1| ≤ 1 / 4} ∪ {p | p 1 = 0 ∧ 0 ≤ p 0 ∧ |p 2 + 1| ≤ 1 / 4}

/-- The standard resolution of the two strands on the side `e = 1` or `e = -1`: the vertical
ribbon over the graph `y = e * hill x`, descending from height `1` where `x ≤ -1` to height `-1`
where `1 ≤ x`.  For `e = 1` it runs clockwise around the axis from the higher strand to the lower
one: going along the higher strand towards the puncture one turns left and has the puncture on
the right. -/
def punctureResolution (e : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | p 1 = e * hill (p 0) ∧
    |p 2 - (1 - 2 * Real.smoothTransition ((p 0 + 1) / 2))| ≤ 1 / 4}

/-- The map `φ` is a standard ball around the puncture `v`: the product of an oriented chart of
the surface centred at `v` and an increasing change of heights, meeting the lines over the
punctures in its vertical axis only. -/
def IsPunctureBall (o : Manifold.Orientation (𝓡 2) Sbar) (V : Set Sbar) (v : Sbar)
    (φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) : Prop :=
  IsOrientedBall (thickenedOrientation o) φ ∧
    ∃ (ψ : ℝ × ℝ → Sbar) (h : ℝ → ℝ), StrictMono h ∧ ψ (0, 0) = v ∧
      (∀ p, φ p = (ψ (p 0, p 1), h (p 2))) ∧
      ∀ p ∈ standardBall, ((φ p).1 ∈ V ↔ p 0 = 0 ∧ p 1 = 0)

/-- The links `Lp`, `LA`, `LB` agree outside an oriented ball that misses the lines over the
punctures, and are inside it a crossing of two vertical ribbons, its `A`-smoothing, which joins
each end of the upper strand to the end of the lower one next clockwise seen from above, and its
`B`-smoothing. -/
def IsCrossingTriple (o : Manifold.Orientation (𝓡 2) Sbar) (Lp LA LB : Link V) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ, IsOrientedBall (thickenedOrientation o) φ ∧
    (∀ p ∈ standardBall, (φ p).1 ∉ V) ∧
    (∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ),
      IsLinkParam V c a ∧ Lp.1 = bandSystemSet c a ∧
      (IsCrossStrip c φ overRibbon ∨ IsArcCrossStrip a φ overRibbon) ∧
      (IsCrossStrip c φ underRibbon ∨ IsArcCrossStrip a φ underRibbon)) ∧
    Lp.1 ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall) ∧
    LA.1 ∩ φ '' standardBall = φ '' (ribbonASmoothing ∩ standardBall) ∧
    LB.1 ∩ φ '' standardBall = φ '' (ribbonBSmoothing ∩ standardBall) ∧
    Lp.1 \ φ '' standardBall = LA.1 \ φ '' standardBall ∧
    Lp.1 \ φ '' standardBall = LB.1 \ φ '' standardBall

/-- The link `L'` is `L` with a trivial framed knot added in an oriented ball that misses `L` and
the lines over the punctures. -/
def IsTrivialLoopUnion (o : Manifold.Orientation (𝓡 2) Sbar) (L L' : Link V) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ, IsOrientedBall (thickenedOrientation o) φ ∧
    (∀ p ∈ standardBall, (φ p).1 ∉ V) ∧ Disjoint (φ '' standardBall) L.1 ∧
    L'.1 = L.1 ∪ φ '' standardAnnulus

/-- The links `Lp`, `Ll`, `Lr` agree outside a standard ball around the puncture `v`.  Inside it
`Lp` is two strands that end at `v` at consecutive heights, and `Ll`, `Lr` join the two strands on
one side of the puncture, `Ll` by turning left when one comes along the higher strand and `Lr` by
turning right. -/
def IsPunctureTriple (o : Manifold.Orientation (𝓡 2) Sbar) (v : Sbar) (Lp Ll Lr : Link V) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ, IsPunctureBall o V v φ ∧
    Lp.1 ∩ φ '' standardBall = φ '' (punctureStrands ∩ standardBall) ∧
    Ll.1 ∩ φ '' standardBall = φ '' (punctureResolution 1 ∩ standardBall) ∧
    Lr.1 ∩ φ '' standardBall = φ '' (punctureResolution (-1) ∩ standardBall) ∧
    Lp.1 \ φ '' standardBall = Ll.1 \ φ '' standardBall ∧
    Lp.1 \ φ '' standardBall = Lr.1 \ φ '' standardBall

/-- The link `L'` is `L` with a small flat loop around the puncture `v` added, in a standard ball
around `v` that `L` does not meet. -/
def IsPunctureLoopUnion (o : Manifold.Orientation (𝓡 2) Sbar) (v : Sbar) (L L' : Link V) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ, IsPunctureBall o V v φ ∧
    Disjoint (φ '' standardBall) L.1 ∧ L'.1 = L.1 ∪ φ '' standardAnnulus

variable (o : Manifold.Orientation (𝓡 2) Sbar) (R : Type*) [CommRing R] (s : Rˣ) (u : V → Rˣ)

/-- The relations of the skein algebra of arcs and links, with `s = q ^ (1/2)` and `u v` the
variable of the puncture `v`:

* `L₊ = q L_A + q⁻¹ L_B` at a crossing;
* `v L = q ^ (1/2) L_l + q ^ (-1/2) L_r` for two consecutive ends at the puncture `v`;
* `L ⊔ O = (-q² - q⁻²) L` for a trivial knot `O`;
* `L ⊔ P = (q + q⁻¹) L` for a small loop `P` around a puncture.

See more: roger-yang-skein-algebra-arcs p.6
See more: roger-yang-skein-algebra-arcs p.7
Convention: `L_l` follows the higher strand to the puncture and turns left around it, as the positive resolution of p.9; `q` goes with the smoothing that joins each upper end to the lower end next clockwise seen from above; the puncture relation is multiplied by the invertible `v`. -/
def relators : Set (LinkClass V →₀ R) :=
  {x | ∃ Lp LA LB : Link V, IsCrossingTriple o Lp LA LB ∧
      x = Finsupp.single (LinkClass.mk Lp) 1 -
        ((s ^ 2 : Rˣ) : R) • Finsupp.single (LinkClass.mk LA) 1 -
        ((s⁻¹ ^ 2 : Rˣ) : R) • Finsupp.single (LinkClass.mk LB) 1} ∪
  {x | ∃ (v : V) (Lp Ll Lr : Link V), IsPunctureTriple o v.1 Lp Ll Lr ∧
      x = (u v : R) • Finsupp.single (LinkClass.mk Lp) 1 -
        (s : R) • Finsupp.single (LinkClass.mk Ll) 1 -
        ((s⁻¹ : Rˣ) : R) • Finsupp.single (LinkClass.mk Lr) 1} ∪
  {x | ∃ L L' : Link V, IsTrivialLoopUnion o L L' ∧
      x = Finsupp.single (LinkClass.mk L') 1 +
        (((s ^ 4 : Rˣ) : R) + ((s⁻¹ ^ 4 : Rˣ) : R)) • Finsupp.single (LinkClass.mk L) 1} ∪
  {x | ∃ (v : V) (L L' : Link V), IsPunctureLoopUnion o v.1 L L' ∧
      x = Finsupp.single (LinkClass.mk L') 1 -
        (((s ^ 2 : Rˣ) : R) + ((s⁻¹ ^ 2 : Rˣ) : R)) • Finsupp.single (LinkClass.mk L) 1}

/-- The skein module of arcs and links of Roger and Yang, in its algebraic form: over a commutative
ring `R` with a unit `s` for `q ^ (1/2)` and a unit `u v` for each puncture, the free module on the
isotopy classes of generalized framed links, the empty one included, divided by the four relations
of `Skein.RogerYang.relators`.  With the product induced by stacking and the Laurent monomials in
free variables of the punctures as central scalars it is, for `R` those Laurent polynomials over
the power series in `h` and `s = exp (h / 8)`, so that `q = exp (h / 4)`, the skein algebra as
Moon–Wong define it; the topological algebra of Roger–Yang is its `h`-adic completion.

See more: roger-yang-skein-algebra-arcs p.6
See more: moon-wong-roger-yang-skein p.38
Convention: any commutative ring with units `s` = q^(1/2), `u v` (free central variables in the source), so specialisations count; as on p.38 of Moon–Wong no topology and no completion in `h` (Roger–Yang's is the `h`-adic completion); closed surface, finite `V` in the source; product a theorem. -/
def SkeinModule : Type _ :=
  (LinkClass V →₀ R) ⧸ Submodule.span R (relators o R s u)
deriving AddCommGroup, Module R

namespace SkeinModule

/-- The class of a generalized framed link in the skein module of arcs and links.

See more: roger-yang-skein-algebra-arcs p.6
See more: moon-wong-roger-yang-skein p.38
Convention: the module is that of `SkeinModule`, as on p.38 of Moon–Wong with no completion in `h` (Roger–Yang's is its `h`-adic completion), over any commutative ring with units for `q ^ (1/2)` and the punctures; over their coefficient ring this is the link read as an element of the skein algebra. -/
def mk (L : Link V) : SkeinModule o R s u :=
  Submodule.Quotient.mk (Finsupp.single (LinkClass.mk L) 1)

end SkeinModule

end Skein.RogerYang
