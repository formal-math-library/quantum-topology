/-
Surfaces of finite type, the simple diagrams they carry, and how curves on them intersect.
-/
import Canon.Skein.Link.Framed
import Canon.Skein.Surfaces
import Canon.Surface.Curve
import Canon.Surface.Intersection
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

/-!
# Simple diagrams on surfaces of finite type

We obtain a surface of finite type by removing a finite set `P` of punctures from the closed
polygon surface `Canon.Skein.ClosedSurface n`.  Diagrams on a surface `M` are represented by framed
links in `M × (-1, 1)`.  Such a link is a simple diagram if it is framed vertically and its cores
project to circles that are pairwise disjoint and do not bound discs.

Geometric intersection numbers are taken from `Canon.Surface.Intersection`.  Signs of crossings are
computed in the open cell of the polygon, with the counterclockwise orientation of the plane; the
intersection form itself is the subject of `Canon.Skein.Surface.IntersectionForm`.

## Main definitions

* `FiniteTypeSurface n P`: the surface of genus `n` with set of punctures `P`.
* `SurfaceFramedLink.core`, `SurfaceFramedLink.IsVertical`, `SurfaceFramedLink.IsSimpleDiagram`:
  the projected cores, vertical framings and simple diagrams.
* `simpleDiagrams`: the isotopy classes that simple diagrams represent.
* `FiniteTypeSurface.IsPeripheral`: simple diagrams made of peripheral loops.
* `FiniteTypeSurface.crossingSign`: the sign of a transverse crossing.
* `loopClass`: the class of a loop in first homology.
* `FiniteTypeSurface.FirstHomologyModPeripheral`: first homology modulo peripheral loops.
-/

noncomputable section

open CategoryTheory Set Topology
open scoped unitInterval

universe u

local notation "𝕀" =>
  Ioo (-1 : ℝ) 1
local notation "½" =>
  (⟨1 / 2, by norm_num, by norm_num⟩ : I)

/-- The equivalence relation on the closed disc that glues it up as a `4n`-gon: two points are
related exactly when `Canon.Skein.polygonCode n` takes the same value on them. -/
abbrev ClosedSurface.gluing (n : ℕ) :
    Setoid Canon.Skein.Disc :=
  Setoid.ker <| Canon.Skein.polygonCode n

/-- The closed orientable surface of genus `n`.  It is the polygon surface
`Canon.Skein.ClosedSurface n`, that is, a `4n`-gon whose sides are identified in pairs.

See more: fkl-dimension-trace p.6
Convention: a topological surface, oriented so that the counterclockwise orientation of the open polygon is positive; this orientation is fixed by the model and is no further datum. -/
abbrev ClosedSurface (n : ℕ) : Type :=
  Quotient (ClosedSurface.gluing n)

/-- The finite type surface `F̄ \ P`, where `F̄` is the closed surface of genus `n` and the points
of the finite set `P` are its punctures.

See more: fkl-dimension-trace p.6
Convention: `F̄` is the polygon model of the closed surface, a topological surface; its orientation is the one for which the counterclockwise orientation of the open polygon is positive, and so is not a further datum. -/
abbrev FiniteTypeSurface (n : ℕ)
    (P : Finset (ClosedSurface n)) : Type :=
  {x : ClosedSurface n // x ∉ P}

variable {M : Type*} [TopologicalSpace M]
variable {g : ℕ} {V : Finset (ClosedSurface g)}

/-- Filling in the punctures: a surface of finite type is included in its closed surface. -/
def FiniteTypeSurface.toCompletion :
    C(FiniteTypeSurface g V, ClosedSurface g) where
  toFun x := x.1

/-- The geometric intersection number `i(A, B)` of subsets `A` and `B` of a surface.  It is the
least number of points in which they meet after each is moved by a compactly supported isotopy.

See more: fkl-unicity p.12
See more: frohman-kb-structure p.5
See more: charles-marche-multicurves p.18
Convention: this is `Surface.geometricIntersection`; it is defined for any two subsets of any space, with values in `ℕ∞`. -/
def geometricIntersection (A : Set M) (B : Set M) : ℕ∞ :=
  Surface.geometricIntersection A B

/-- Tautness of a pair of subsets: they meet in finitely many points, and in no more than their
geometric intersection number requires. -/
def IsTautPair (A : Set M) (B : Set M) : Prop :=
  (A ∩ B).Finite ∧
    (A ∩ B).encard = geometricIntersection A B

namespace SurfaceFramedLink

variable (K : FramedLink (M × 𝕀))

/-- The projection to the surface `M` of the core of the `i`-th component of a framed link in
`M × (-1, 1)`, as a loop.

See more: fkl-dimension-trace p.6
See more: fkl-dimension-trace p.7 -/
def core (i : K.ι) : Circle → M :=
  fun x => (K.toFun i (x, ½, ½)).1

/-- Verticality of the framing of a link in `M × (-1, 1)`: every framing segment projects to one
point of `M`, namely the projection of the core point on it.

See more: bonahon-wong-representations-I p.5
See more: takenov-small-surfaces p.2
Convention: the thickening interval is `(-1, 1)`; the framing is the unoriented band, so only its direction along the interval is recorded. -/
def IsVertical : Prop :=
  ∀ i x r, Prod.fst (K.toFun i (x, FramedLink.band r, ½)) = core K i x

/-- The framed links that represent simple diagrams: the framing is vertical, the projected cores
are simple loops disjoint from one another, and no such loop is the boundary of a disc in the
surface.

See more: fkl-dimension-trace p.6
See more: fkl-dimension-trace p.7
Convention: loops are topological circles; the empty link is a simple diagram. -/
def IsSimpleDiagram : Prop :=
  IsVertical K ∧
    (Function.uncurry (core K)).Injective ∧
    ∀ i, ¬Surface.BoundsDisk (range (core K i))

/-- The projected core `core K i`, bundled with its continuity. -/
def coreLoop (i : K.ι) : C(Circle, M) :=
  ⟨core K i,
    continuous_fst.comp <| (K.toFun i).continuous.comp <| by fun_prop⟩

end SurfaceFramedLink

open SurfaceFramedLink

/-- The set `S(M)`: those isotopy classes of framed links in `M × (-1, 1)` that contain a simple
diagram.

See more: fkl-dimension-trace p.6
See more: fkl-dimension-trace p.7
Convention: a class of simple diagrams is recorded as the class of the vertically framed link over it. -/
def simpleDiagrams (M : Type*) [TopologicalSpace M] :
    Set (FramedLinkClass (M × 𝕀)) :=
  Quot.mk _ '' {K | IsSimpleDiagram K}

namespace FiniteTypeSurface

/-- Peripheral loops on a surface of finite type: the subsets that bound, in the closed surface,
an embedded closed disc with precisely one puncture in it.

See more: fkl-dimension-trace p.6
See more: fkl-dimension-trace p.7 -/
def IsPeripheralCurve
    (A : Set (FiniteTypeSurface g V)) : Prop :=
  ∃ e : Canon.Skein.Disc → ClosedSurface g,
    IsEmbedding e ∧
      e '' {x | ‖(x : ℂ)‖ = 1} = Subtype.val '' A ∧
      ∃! q, q ∈ V ∧ q ∈ range e

/-- A simple diagram is peripheral when all of its loops are.  In particular the empty diagram is
peripheral.

See more: fkl-dimension-trace p.6
See more: fkl-dimension-trace p.7
Convention: a loop that also bounds a disc inside the punctured surface is trivial, so it is no component of a peripheral simple diagram. -/
def IsPeripheral
    (K : FramedLink (FiniteTypeSurface g V × 𝕀)) : Prop :=
  IsSimpleDiagram K ∧ ∀ i, IsPeripheralCurve (range (core K i))

/-- The sign of a crossing whose branches have tangent vectors `a` and `b`, in this order.  It is
`1` when `(a, b)` is a positively oriented basis of the plane and `-1` when it is a negatively
oriented one.

See more: fkl-unicity p.13
Convention: the positive orientation of `ℂ` is counterclockwise; linearly dependent vectors, which do not occur at a transverse crossing, have sign `0`. -/
def crossingSign (a b : ℂ) : ℤ :=
  SignType.sign <| a.re * b.im - a.im * b.re

end FiniteTypeSurface

section LoopClass

open scoped Simplicial

variable {Y : Type u} [TopologicalSpace Y]
  (A : Type u) [Ring A] (c : C(Circle, Y))

/-- A loop as a path: it starts at the value at `1` and follows the circle counterclockwise for one
full turn. -/
def loopPath : TopCat.I ⟶ TopCat.of Y :=
  TopCat.ofHom ⟨fun r => c (Circle.exp (2 * Real.pi * r.down)), by fun_prop⟩

/-- The path `loopPath c`, regarded as a singular simplex of dimension `1`. -/
def loopSimplex : (TopCat.toSSet.obj (TopCat.of Y)) _⦋1⦌ :=
  TopCat.toSSetObj₁Equiv.symm <| loopPath c

/-- The path along a loop ends where it starts. -/
theorem loopPath_one : loopPath c 1 = loopPath c 0 := by
  change c (Circle.exp (2 * Real.pi * ((1 : I) : ℝ))) =
    c (Circle.exp (2 * Real.pi * ((0 : I) : ℝ)))
  simp

/-- The singular simplex that belongs to a loop has zero boundary. -/
theorem ιChainComplex_loopSimplex_d :
    (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
        (R := ModuleCat.of A A) (loopSimplex c) ≫
      ((TopCat.toSSet.obj (TopCat.of Y)).chainComplex
        (ModuleCat.of A A)).d 1 0 = 0 := by
  have closes := loopPath_one c
  -- The boundary is the difference of the two end points.
  rw [SSet.ιChainComplex_d, Fin.sum_univ_two]
  -- These end points agree, so the two terms cancel.
  rw [loopSimplex, TopCat.δ_zero_toSSetObj₁Equiv.symm, TopCat.δ_one_toSSetObj₁Equiv.symm, closes]
  simp

/-- The element of first singular homology represented by one counterclockwise turn along a
loop. -/
def loopClass :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} A) 1).obj
      (ModuleCat.of A A)).obj (TopCat.of Y) :=
  ((((TopCat.toSSet.obj (TopCat.of Y)).chainComplex
        (ModuleCat.of A A)).liftCycles
      ((TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex (loopSimplex c))
      0 (ChainComplex.next_nat_succ 0)
      (ιChainComplex_loopSimplex_d A c)) ≫
    ((TopCat.toSSet.obj (TopCat.of Y)).chainComplex
      (ModuleCat.of A A)).homologyπ 1).hom (1 : A)

end LoopClass

namespace FiniteTypeSurface

variable (g V)

/-- First singular homology, with integer coefficients, of a surface of finite type. -/
abbrev FirstHomology : Type :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of (FiniteTypeSurface g V))

/-- The subgroup that the peripheral loops span in first homology. -/
def peripheralHomology : AddSubgroup (FirstHomology g V) :=
  .closure (loopClass ℤ '' {e | IsEmbedding e ∧ IsPeripheralCurve (range e)})

/-- The quotient `H̄₁(F; ℤ)` of first homology by the subgroup that the peripheral loops generate.

See more: fkl-unicity p.13 -/
abbrev FirstHomologyModPeripheral : Type := FirstHomology g V ⧸ peripheralHomology g V

end FiniteTypeSurface
