/-
Equivalence of extended surgered ribbon graphs, after Walker, On Witten's 3-manifold invariants.
-/
import Canon.CGP.SurgeryPresentation
import Canon.Knot.IntFramed
import Canon.Knot.LinkingNumber
import Canon.SurgeredRibbon.Basic
import Canon.LinearAlgebra.Matrix.Inertia

/-!
# Equivalence of extended surgered ribbon graphs

Surgery on the surgery ribbons of an extended surgered ribbon graph turns the cube into an
oriented 3-manifold with the same boundary sphere, in which the ribbon graph lies.  Two such
graphs are equivalent when these pairs are diffeomorphic relative to the boundary and the two
linking matrices of the surgery ribbons have the same signature.

The cube is read in the 3-sphere through the inverse stereographic projection, so that a surgery
on the cube is a surgery on the 3-sphere that leaves the complement of the open cube as it is.

## Main definitions

* `RibbonGraphB.ESRG.Rep.IsSurgeryTube R Tb`: the tube `Tb` of a link of the 3-sphere is a tube
  of the surgery ribbons of `R`, with their framings.
* `RibbonGraphB.ESRG.Equivalent.OfRep`: equivalence of two ribbon diagrams with surgery ribbons.
* `RibbonGraphB.ESRG.Equivalent`: equivalence of extended surgered ribbon graphs.
-/

open CategoryTheory MonoidalCategory Set Metric
open scoped Manifold ContDiff

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {P : Set C}

/-- The tube `Tb` of the link `L` of the 3-sphere is a tube of the surgery ribbons of `R`: after
a direction and a parametrisation are chosen on every surgery ribbon, the components of `L`
correspond one to one to these ribbons, read in the 3-sphere, and each ribbon is the band of its
solid torus between the core and the parallel (`CGP.IsAnnulusOf`).  So `L` consists of the cores
of the surgery ribbons and the parallels of `Tb` are their framings. -/
def ESRG.Rep.IsSurgeryTube (R : ESRG.Rep P A B) {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (Tb : Knot.Tube L) : Prop :=
  ∃ (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (e : Fin n ≃ Fin Λ.graph.ribbons),
    R.graph.IsSurgeryLink R.ribbons Λ ∧ ∀ i, CGP.IsAnnulusOf (fun x => Tb i x) Λ (e i)

/-- The ribbon diagrams with surgery ribbons `R` and `R'` give the same pair by surgery and
have linking matrices of the same signature.

There are tubes `Tb`, `Tb'` of their surgery ribbons, an oriented 3-manifold `(M, o)` and maps
`φ`, `φ'` of the 3-sphere to `M`, each exhibiting `(M, o)` as the result of the surgery on the
framed link of its tube, with the following properties.

* `φ` and `φ'` agree outside the open cube, so the two surgered cubes are the same part of `M`
  and their boundary spheres are identified by the identity.
* The ribbon graph of `R` carried by `φ` and that of `R'` carried by `φ'` are the same figure
  of `M`, with colours, directions, framings and coupons.
* The two linking matrices, with the linking number of each component with the parallel of its
  tube on the diagonal, have the same signature. -/
def ESRG.Equivalent.OfRep (R R' : ESRG.Rep P A B) : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
    (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M) (n n' : ℕ)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n')
    (Tb : Knot.Tube L) (Tb' : Knot.Tube L')
    (φ φ' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
    R.IsSurgeryTube Tb ∧ R'.IsSurgeryTube Tb' ∧
    Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ ∧
    Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb' 0 1 o φ' ∧
    (∀ x, x ∉ CGP.sphereChart '' openCube → φ x = φ' x) ∧
    Figure.image (𝓡 3) (φ ∘ CGP.sphereChart) R.graph.figure =
      Figure.image (𝓡 3) (φ' ∘ CGP.sphereChart) R'.graph.figure ∧
    ((L.linkingMatrix fun i => (Tb.corePair i).sphereLinkingNumber 0 1).map
        (Int.cast : ℤ → ℝ)).signature =
      ((L'.linkingMatrix fun i => (Tb'.corePair i).sphereLinkingNumber 0 1).map
        (Int.cast : ℤ → ℝ)).signature

/-- The extended surgered ribbon graphs `t` and `t'` are equivalent: surgery on their surgery
ribbons gives equivalent pairs of an oriented 3-manifold and a ribbon graph in it, and the
linking matrices of their surgery ribbons have the same signature.

In detail, some representatives `R` of `t` and `R'` of `t'` are related as in
`RibbonGraphB.ESRG.Equivalent.OfRep`: there is one oriented 3-manifold that both surgeries on
the 3-sphere produce, by maps which agree outside the open cube and carry the two ribbon graphs
to the same ribbon graph, and the two signatures are equal.

See more: standard textbooks
Convention: pairs are compared by orientation-preserving diffeomorphisms that are the identity on the cube's boundary and collar, the cube in the 3-sphere by stereographic projection; Kirby's generating moves are no part of the definition; any set `P` in a monoidal category with right duals stands for `R(L)`. -/
def ESRG.Equivalent (t t' : ESRG P A B) : Prop :=
  ∃ R R' : ESRG.Rep P A B, ESRG.Equivalent.OfRep R R' ∧
    @Eq (ESRG P A B) (Quot.mk _ R) t ∧ @Eq (ESRG P A B) (Quot.mk _ R') t'

end RibbonGraphB
