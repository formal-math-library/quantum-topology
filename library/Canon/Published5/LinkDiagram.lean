/-
Multi-pointed Heegaard diagrams of links, free stabilisations and chains of moves.
-/
import Canon.FloerAnalysis.Moves
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Logic.Relation

/-!
# Multi-pointed Heegaard diagrams of links

Link Floer homology is computed from Heegaard diagrams with several pairs of basepoints on every
component of the link.  Two such diagrams of one link are connected by Heegaard moves that stay
away from the basepoints and by free stabilisations, which add one pair of basepoints together
with two small circles that meet in two points.

## Main definitions

* `Published5.LinkDiagram l`: a diagram of an oriented link with `l` numbered components.
* `Published5.LinkDiagram.IsMove`: a Heegaard move that keeps the components.
* `Published5.LinkDiagram.IsFreeStabilisation`: a free stabilisation next to the point `z i`.
* `Published5.LinkDiagram.IsStep`, `Published5.LinkDiagram.LeadsTo`: one step of either kind, and
  finite chains of steps.
-/

open Set Metric

open scoped Manifold ContDiff

namespace Published5

open FloerAnalysis

/-- A *multi-pointed Heegaard diagram* `(Σ, α, β, w, z)` *of an oriented link* with `l` numbered
components: a pointed diagram with a second family `z` of basepoints off the circles, numbered so
that `w i` and `z i` lie in one component of `Σ - α`.  In the handlebody of `α` the link runs from
`z i` to `w i`, and in the handlebody of `β` from `w i` to the point `z (ν i)` that shares its
component of `Σ - β`.  So the components of the link are the cycles of the permutation `ν`, and
every pair of basepoints carries the number of its component.

See more: manolescu-ozsvath-sarkar-combinatorial p.6 ; manolescu-ozsvath-sarkar-combinatorial p.7 ; manolescu-ozsvath-sarkar-combinatorial p.13
Convention: links in any closed oriented three-manifold, not only in the three-sphere; at least one circle in each family; the components are numbered, and each carries a pair of basepoints. -/
structure LinkDiagram (l : ℕ) extends PointedDiagram where
  /-- The basepoints of the second kind. -/
  z : Fin k → Surface
  /-- The component of the link on which a pair of basepoints lies. -/
  component : Fin k → Fin l
  /-- The two basepoints of a pair are distinct. -/
  z_ne_w : ∀ i, z i ≠ w i
  /-- The basepoints of the second kind lie off all the circles. -/
  z_notMem : ∀ i, z i ∉ (⋃ i, range (lower i)) ∪ ⋃ j, range (upper j)
  /-- The two basepoints of a pair lie in one component of the surface without the lower
  circles. -/
  lower_pair : ∀ i, z i ∈ connectedComponentIn (⋃ i, range (lower i))ᶜ (w i)
  /-- Off the upper circles the point `w i` shares its component with `z (ν i)`, for a permutation
  `ν` whose cycles are the components of the link. -/
  upper_pair : ∃ ν : Equiv.Perm (Fin k),
    (∀ i, z (ν i) ∈ connectedComponentIn (⋃ j, range (upper j))ᶜ (w i)) ∧
      ∀ i j, component i = component j ↔ ν.SameCycle i j
  /-- Every component of the link carries a pair of basepoints. -/
  component_surjective : Function.Surjective component

namespace LinkDiagram

variable {l : ℕ} (P Q : LinkDiagram l)

/-- All basepoints of the diagram, of both kinds. -/
def basepoints : Set P.Surface :=
  range P.w ∪ range P.z

/-- The map `f` carries the basepoints of `P` onto those of `Q` whose pair is not in `new`, each
kind to the same kind and each component of the link to the component with the same number. -/
def CarriesBasepoints (f : P.Surface → Q.Surface) (new : Set (Fin Q.k)) : Prop :=
  ∀ c, f '' (P.w '' {i | P.component i = c}) = Q.w '' {j | Q.component j = c ∧ j ∉ new} ∧
    f '' (P.z '' {i | P.component i = c}) = Q.z '' {j | Q.component j = c ∧ j ∉ new}

/-- The diagram `Q` is a stabilisation of `P` that keeps the components of the link: the connected
sum of `P`, at a point `p` off the circles and the basepoints, with a torus carrying one new lower
circle `a` and one new upper circle `b` that meet in exactly one point `c`. -/
def IsStabilisation : Prop :=
  ∃ (p : P.Surface) (a b : Fin Q.d) (c : Q.Surface) (f : OpenPartialHomeomorph P.Surface Q.Surface),
    p ∉ (⋃ i, range (P.lower i)) ∪ (⋃ j, range (P.upper j)) ∪ P.basepoints ∧
    range (Q.lower a) ∩ range (Q.upper b) = {c} ∧
    f.source = {p}ᶜ ∧ f.target = (range (Q.lower a) ∪ range (Q.upper b))ᶜ ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target ∧
    IsOrientationPreservingOn f f.source ∧
    range (range ∘ Q.lower) =
      insert (range (Q.lower a)) (range fun i => range (f ∘ P.lower i)) ∧
    range (range ∘ Q.upper) =
      insert (range (Q.upper b)) (range fun j => range (f ∘ P.upper j)) ∧
    CarriesBasepoints P Q f ∅

/-- The diagram `Q` is obtained from `P` by a *Heegaard move that keeps the components* of the
link: an orientation-preserving diffeomorphism of diagrams; an isotopy of the circles, or a
handleslide in one of the two families, away from all basepoints and on the same Riemann surface;
a stabilisation or a destabilisation.  Each of them identifies the basepoints of the two diagrams,
every kind with itself and every component of the link with the component of the same number.

See more: ozsvath-szabo-holomorphic-disks p.6 ; ozsvath-szabo-holomorphic-disks p.7 ; manolescu-ozsvath-sarkar-combinatorial p.9
Convention: the moves are those of `FloerAnalysis.PointedDiagram.IsMove`, with all basepoints marked and their components respected; diffeomorphisms of diagrams count as moves. -/
def IsMove : Prop :=
  (∃ e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface, CarriesBasepoints P Q e ∅ ∧
      PointedDiagram.IsPointedDiffeomorphism P.toPointedDiagram Q.toPointedDiagram e) ∨
    (∃ e : P.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.Surface, CarriesBasepoints P Q e ∅ ∧
      ((IsSmoothCircleIsotopy Q.basepoints (fun i => e ∘ P.lower i) Q.lower ∧
          IsSmoothCircleIsotopy Q.basepoints (fun j => e ∘ P.upper j) Q.upper) ∨
        (range (fun i => range (e ∘ P.lower i)) = range (range ∘ Q.lower) ∧
          IsSmoothHandleslide Q.basepoints (fun j => e ∘ P.upper j) Q.upper) ∨
        (range (fun j => range (e ∘ P.upper j)) = range (range ∘ Q.upper) ∧
          IsSmoothHandleslide Q.basepoints (fun i => e ∘ P.lower i) Q.lower))) ∨
    IsStabilisation P Q ∨ IsStabilisation Q P

/-- The diagram `Q` is obtained from `P`, up to an orientation-preserving diffeomorphism `e` of
the surfaces, by a *free stabilisation* in a small disc about the basepoint `z i`: the circles and
the basepoints of `P` are kept, and one lower circle, one upper circle and one pair of basepoints
are added.  The new circles bound discs `A` and `B` off the old circles and meet in two points; the
new `w` lies in `A ∩ B`, the new `z` in `A` outside `B`, and the old `z i` in `B` outside `A`.  So
the link passes through the new pair just before `z i`, and the new pair lies on the component of
the pair `i`.  A pair of basepoints on the link is added, not a single basepoint off it.

See more: manolescu-ozsvath-sarkar-combinatorial p.9 ; manolescu-ozsvath-sarkar-combinatorial p.11
Convention: the reverse of the destabilisation on p. 11, in the position of Figure 5; the two discs are round in one smooth chart of the surface, with any centres and radii for which the circles cross. -/
def IsFreeStabilisation (i : Fin P.k) : Prop :=
  ∃ (e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface) (n : Fin Q.k)
    (c : OpenPartialHomeomorph Q.Surface ℂ) (a b : ℂ) (r s : ℝ),
    IsOrientationPreservingOn e univ ∧ CarriesBasepoints P Q e {n} ∧
    Q.component n = P.component i ∧
    c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ Q.Surface ∧
    closedBall a r ∪ closedBall b s ⊆ c.target ∧
    (sphere a r ∩ sphere b s).encard = 2 ∧
    Disjoint (c.symm '' (closedBall a r ∪ closedBall b s))
      (e '' ((⋃ i, range (P.lower i)) ∪ ⋃ j, range (P.upper j))) ∧
    range (range ∘ Q.lower) =
      insert (c.symm '' sphere a r) (range fun i => range (e ∘ P.lower i)) ∧
    range (range ∘ Q.upper) =
      insert (c.symm '' sphere b s) (range fun j => range (e ∘ P.upper j)) ∧
    Q.w n ∈ c.symm '' (ball a r ∩ ball b s) ∧
    Q.z n ∈ c.symm '' (ball a r \ closedBall b s) ∧
    e (P.z i) ∈ c.symm '' (ball b s \ closedBall a r)

/-- One *step* between diagrams of a link: a Heegaard move that keeps the components of the link,
or a free stabilisation next to some basepoint, whose new pair lies on the component of that
basepoint.

See more: manolescu-ozsvath-sarkar-combinatorial p.9 ; manolescu-ozsvath-sarkar-combinatorial p.11 ; manolescu-ozsvath-sarkar-combinatorial p.14
Convention: free stabilisations count as steps in one direction only, the one that adds basepoints. -/
def IsStep : Prop :=
  IsMove P Q ∨ ∃ i, IsFreeStabilisation P Q i

/-- The diagram `P` *leads to* `Q`: a finite chain of steps, possibly empty, goes from `P` to `Q`.
As moves can be undone, `Q` then reduces to `P` by Heegaard moves and destabilisations.

See more: manolescu-ozsvath-sarkar-combinatorial p.9 ; manolescu-ozsvath-sarkar-combinatorial p.11 ; manolescu-ozsvath-sarkar-combinatorial p.14
Convention: the steps are Heegaard moves, in both directions, and free stabilisations; a chain may be empty and never loses basepoints. -/
def LeadsTo : Prop :=
  Relation.ReflTransGen IsStep P Q

end LinkDiagram

end Published5
