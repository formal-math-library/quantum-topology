import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Complex
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Degree and homology of the disoriented complex

A chain map of disoriented complexes has a degree when its entries have the Euler characteristics
that the shifts of their states ask for. Khovanov homology is the homology after the tautological
functor, the dotted cobordisms from the empty diagram, in which a dot has degree minus two.
-/

namespace Canon.ClarkMorrisonWalker

open CategoryTheory

variable {R : Type} [CommRing R] {ω : Rˣ} {D D' : LinkDiagram}

/-- The morphisms of degree `d`: combinations of surfaces whose Euler characteristic, plus the
shift of the target less the shift of the source, is `d`.



-/
noncomputable def UndottedDisorientedCob.ofDegree (R : Type) [CommRing R] (ω : Rˣ) (d : ℤ)
    (X Y : UndottedDisorientedCob R ω) : Submodule R (X ⟶ Y) :=
  UndottedDisorientedCob.ofEulerChar R ω (d + X.shift - Y.shift) X Y

/-- A chain map of disoriented complexes is homogeneous of quantum degree `d`: its entry from
each shifted state to each is a morphism of degree `d`.

-/
def IsHomogeneous {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}
    (φ : disorientedComplex D h ⟶ disorientedComplex D' h') (d : ℤ) : Prop :=
  ∀ r (B : StateLayer D r) (B' : StateLayer D' r), φ.f r B B' ∈
    UndottedDisorientedCob.ofDegree R ω d (⟨disorientedSmoothing D B.1, stateShift D B.1⟩ :
      UndottedDisorientedCob R ω) ⟨disorientedSmoothing D' B'.1, stateShift D' B'.1⟩

variable (R ω)

/-- The functor that regards surfaces without dots as dotted cobordisms: it sends the class of each
surface to its class there, where in addition two dots on a sheet vanish. -/
noncomputable def UndottedDisorientedCob.toDotted :
    UndottedDisorientedCob R ω ⥤ DisorientedLocalCob (dottedDisorientedRelations R ω) where
  obj X := DisorientedLocalCob.of X.smoothing
  map x := (DisorientedLocalCob.toDottedRelations R ω).map x.1
  map_id _ := CategoryTheory.Functor.map_id (DisorientedLocalCob.toDottedRelations R ω) _
  map_comp _ _ := CategoryTheory.Functor.map_comp (DisorientedLocalCob.toDottedRelations R ω) _ _

instance : (UndottedDisorientedCob.toDotted R ω).Additive where
  map_add {_ _ x y} :=
    (DisorientedLocalCob.toDottedRelations R ω).map_add (f := x.1) (g := y.1)

instance : (UndottedDisorientedCob.toDotted R ω).Linear R where
  map_smul x c := (DisorientedLocalCob.toDottedRelations R ω).map_smul c x.1

/-- The tautological functor of a diagram `O`: a diagram goes to the module of morphisms from `O`
to it, a morphism to composition after it.



-/
noncomputable abbrev DisorientedLocalCob.tautologicalFunctor {R : Type} [CommRing R]
    {rels : Set (DisorientedPicture R)} (O : DisorientedLocalCob rels) :
    DisorientedLocalCob rels ⥤ ModuleCat R where
  obj X := ModuleCat.of R (O ⟶ X)
  map f := ((linearCoyoneda R (DisorientedLocalCob rels)).obj (Opposite.op O)).map f

/-- The value at a diagram of the tautological functor of the empty diagram on dotted cobordisms. -/
noncomputable abbrev TautologicalModule (S : DisorientedSmoothing) : ModuleCat R :=
  (DisorientedLocalCob.tautologicalFunctor (DisorientedLocalCob.of DisorientedSmoothing.empty :
    DisorientedLocalCob (dottedDisorientedRelations R ω))).obj (DisorientedLocalCob.of S)

/-- The chains of Khovanov homology in a height: for each state of that height, dotted cobordisms
from the empty diagram to its smoothing. -/
abbrev KhChains (D : LinkDiagram) (r : ℤ) : Type _ :=
  ∀ B : StateLayer D r, TautologicalModule R ω (disorientedSmoothing D B.1)

variable (D) in
/-- The chains of quantum degree `j`: at each state, combinations of surfaces whose degree plus
the shift of the state is `j`.



-/
noncomputable def khDegree (r j : ℤ) : Submodule R (KhChains R ω D r) :=
  Submodule.pi Set.univ fun B => Submodule.span R
    {z | ∃ f : DisorientedSurface DisorientedSmoothing.empty (disorientedSmoothing D B.1),
      f.degree + stateShift D B.1 = j ∧ z = DisorientedLocalCob.ofSurface f}

variable {R ω}

/-- The map on chains of a matrix of morphisms between states. -/
noncomputable def khAct {r r' : ℤ}
    (x : ∀ (B : StateLayer D r) (B' : StateLayer D' r'), StateHom R ω B.1 B'.1) :
    KhChains R ω D r →ₗ[R] KhChains R ω D' r' :=
  LinearMap.pi fun B' => ∑ B : StateLayer D r,
    (Linear.rightComp R (DisorientedLocalCob.of DisorientedSmoothing.empty)
      ((UndottedDisorientedCob.toDotted R ω).map (x B B') :
        (DisorientedLocalCob.of _ : DisorientedLocalCob (dottedDisorientedRelations R ω)) ⟶
          DisorientedLocalCob.of _)) ∘ₗ LinearMap.proj B

variable (R ω D)

/-- The differential on chains: what the tautological functor makes of the differential of the
disoriented complex, its surfaces regarded as dotted cobordisms.

-/
noncomputable def khDifferential (r r' : ℤ) : KhChains R ω D r →ₗ[R] KhChains R ω D r' :=
  khAct fun B B' => edgeMap ω D B.1 B'.1

/-- The cocycles of bidegree `(r, j)`. -/
noncomputable def khCycles (r j : ℤ) : Submodule R (KhChains R ω D r) :=
  khDegree R ω D r j ⊓ LinearMap.ker (khDifferential R ω D r (r + 1))

/-- The coboundaries of bidegree `(r, j)`, among the cocycles. -/
noncomputable def khBoundaries (r j : ℤ) : Submodule R (khCycles R ω D r j) :=
  ((khDegree R ω D (r - 1) j).map (khDifferential R ω D (r - 1) r)).comap
    (khCycles R ω D r j).subtype

/-- Disoriented Khovanov homology in bidegree `(r, j)`: the cocycles modulo the coboundaries of
the chains that the tautological functor makes of the disoriented complex.



-/
def KhHomology (r j : ℤ) : Type _ :=
  khCycles R ω D r j ⧸ khBoundaries R ω D r j

noncomputable instance (r j : ℤ) : AddCommGroup (KhHomology R ω D r j) :=
  Submodule.Quotient.addCommGroup (khBoundaries R ω D r j)

noncomputable instance (r j : ℤ) : Module R (KhHomology R ω D r j) :=
  Submodule.Quotient.module (khBoundaries R ω D r j)

variable {R ω D}

/-- The class of a cocycle. -/
noncomputable def khHomologyClass {r j : ℤ} :
    khCycles R ω D r j →ₗ[R] KhHomology R ω D r j :=
  (khBoundaries R ω D r j).mkQ

/-- The map on chains of a chain map of disoriented complexes. -/
noncomputable def khChainsMap {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}
    (φ : disorientedComplex D h ⟶ disorientedComplex D' h') (r : ℤ) :
    KhChains R ω D r →ₗ[R] KhChains R ω D' r :=
  khAct fun B B' => φ.f r B B'

/-- `θ` is the map on disoriented Khovanov homology of a chain map of quantum degree `d`: it takes
the class of a cocycle `v` of bidegree `(r, j)` to that of its image, of bidegree `(r, j + d)`,
and is zero between other quantum degrees.

-/
def IsInducedMap {h : IsSquareZero R ω D} {h' : IsSquareZero R ω D'}
    (φ : disorientedComplex D h ⟶ disorientedComplex D' h') (d : ℤ)
    (θ : ∀ r j j', KhHomology R ω D r j →ₗ[R] KhHomology R ω D' r j') : Prop :=
  ∀ r j, (∀ v : khCycles R ω D r j, ∃ w : khCycles R ω D' r (j + d),
      w.1 = khChainsMap φ r v.1 ∧ θ r j (j + d) (khHomologyClass v) = khHomologyClass w) ∧
    ∀ j', j' ≠ j + d → θ r j j' = 0

variable (R ω) in
open LaurentPolynomial in
/-- The graded Euler characteristic of disoriented Khovanov homology: the sum over the bidegrees
`(r, j)` of `(-1) ^ r q ^ j` times the rank.



-/
noncomputable def khEulerChar (D : LinkDiagram) : ℤ[T;T⁻¹] :=
  ∑ᶠ p : ℤ × ℤ, C ((p.1.negOnePow : ℤ) * Module.finrank R (KhHomology R ω D p.1 p.2)) * T p.2

end Canon.ClarkMorrisonWalker
