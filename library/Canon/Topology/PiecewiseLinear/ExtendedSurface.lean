/-
Extended surfaces in the piecewise linear category, and their morphisms.
-/
import Canon.Topology.ThreeManifold.Lagrangian.Surface

/-!
# Piecewise linear extended surfaces

A surface here is a finite combinatorial surface with boundary (`PLManifold 2`) with an
orientation of its triangles and a piecewise linear parameterisation of each boundary circle by
`stdPLCircle`.  An extended surface adds a Lagrangian subspace of its real first homology.

The intersection pairing enters on chains: a cycle of edges and a cycle in the dual graph meet
transversely, and `PLIntersection.crossing` is the signed number of their crossings.  Every class
is represented by a cycle of either kind, so a subspace is isotropic for the intersection form
exactly when these numbers vanish on representatives of its classes.

## Main definitions

* `PLExtendedSurface`: extended surfaces.
* `PLExtendedSurface.Homeo`, `PLExtendedSurface.Homeo.refl`: homeomorphisms of extended surfaces.
* `PLExtendedSurface.Isotopic`, `PLExtendedSurface.MappingClass`: isotopy relative to the
  boundary and isotopy classes.
* `PLExtendedSurface.Morphism`: extended morphisms.
-/

open Geometry Geometry.SimplicialComplex Set Topology

noncomputable section

open scoped Classical in
/-- `V` is isotropic for the intersection form of the oriented surface: whenever an edge cycle `c`
and a dual cycle `d` represent classes in `V`, their signed number of crossings is zero. -/
def PLIntersection.IsIsotropic {X : Type} [TopologicalSpace X] (P : PLManifold 2 X)
    (o : P.complex.Orientation 2) (V : Submodule ℝ (realH1 X)) : Prop :=
  ∀ (c : Edge P →₀ ℝ) (hc : edgeSing P c ∈ Zc ℝ X)
    (d : DualEdge P →₀ ℝ) (hd : dualSing P d ∈ Zc ℝ X),
    kap ℝ X ⟨_, hc⟩ ∈ V → kap ℝ X ⟨_, hd⟩ ∈ V → crossing P o c d = 0

open scoped Classical in
/-- An extended surface `(Y, L)`: a compact oriented piecewise linear surface `Y`, with a
parameterisation of each boundary component by the standard circle, and a Lagrangian subspace `L`
of `H₁(Y; ℝ)`, that is, a subspace maximal among those isotropic for the intersection form.

A parameterisation is an injective piecewise linear map onto its component, and it is orientation
preserving for the boundary orientation "outward normal first": a positive triangle `(a, p, q)`
on a boundary edge `pq` runs from `p` to `q` forward along the circle.

Convention: homology has real coefficients; the intersection form is read on chains, as the
signed crossing number of a cycle of edges with a cycle of the dual graph.

See more: standard textbooks -/
structure PLExtendedSurface where
  /-- The points of `Y`. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  /-- The piecewise linear structure: a finite triangulation by a combinatorial surface. -/
  pl : PLManifold 2 carrier
  /-- The orientation of the triangles. -/
  orientation : pl.complex.Orientation 2
  /-- The index set of the boundary components. -/
  boundaryIndex : Type
  /-- The parameterisation of each boundary component, an injective map. -/
  param : boundaryIndex → stdPLCircle ↪ carrier
  /-- Each parameterisation is piecewise linear. -/
  param_isPLMap : ∀ i, (stdSimplexBoundary 2).IsPLMap fun x =>
    (pl.homeo.symm (param i x) : EuclideanSpace ℝ (Fin pl.N))
  /-- Different components are disjoint. -/
  param_disjoint : Pairwise fun i j => Disjoint (range (param i)) (range (param j))
  /-- The parameterised circles make up the boundary. -/
  iUnion_range_param : ⋃ i, range (param i) =
    pl.homeo '' {x | (x : EuclideanSpace ℝ (Fin pl.N)) ∈ (pl.complex.boundary 2).space}
  /-- The parameterisations preserve orientation: short forward arcs covering the circle go
  forward along boundary edges as oriented by the triangles. -/
  param_orientation : ∀ i, ∃ S : Finset (stdPLCircle × stdPLCircle),
    (∀ z : stdPLCircle, ∃ xy ∈ S,
      (z : Fin (2 + 1) →₀ ℝ) ∈ segment ℝ (xy.1 : Fin (2 + 1) →₀ ℝ) xy.2) ∧
    ∀ xy ∈ S, stdPLCircle.IsForward xy.1 xy.2 ∧ ∃ a p q, orientation.toFun ![a, p, q] = 1 ∧
      ({p, q} : Finset _) ∈ (pl.complex.boundary 2).faces ∧
      IsForwardOnSegment p q (pl.homeo.symm (param i xy.1) : EuclideanSpace ℝ (Fin pl.N))
        (pl.homeo.symm (param i xy.2))
  /-- The distinguished subspace `L` of the first homology. -/
  lagrangian : Submodule ℝ (realH1 carrier)
  /-- `L` is Lagrangian: isotropic, and maximal with this property. -/
  isLagrangian : Maximal (PLIntersection.IsIsotropic pl orientation) lagrangian

instance (Y : PLExtendedSurface) : TopologicalSpace Y.carrier := Y.topologicalSpace

namespace PLExtendedSurface

/-- A map between extended surfaces is piecewise linear for their triangulations. -/
def IsPL (Y₁ Y₂ : PLExtendedSurface) (f : Y₁.carrier → Y₂.carrier) : Prop :=
  Y₁.pl.complex.IsPLMap fun x =>
    (Y₂.pl.homeo.symm (f (Y₁.pl.homeo x)) : EuclideanSpace ℝ (Fin Y₂.pl.N))

/-- `c` is the affine chart of a triangle whose vertices are listed positively. -/
def IsPositiveChart (Y : PLExtendedSurface) (c : C(stdPLTriangle, Y.carrier)) : Prop :=
  ∃ v : Fin (2 + 1) → EuclideanSpace ℝ (Fin Y.pl.N), Y.orientation.toFun v = 1 ∧
    ∀ x : stdPLTriangle, (Y.pl.homeo.symm (c x) : EuclideanSpace ℝ (Fin Y.pl.N)) =
      ∑ i, (x : Fin (2 + 1) → ℝ) i • v i

/-- A map preserves orientation: it takes positive charts to embedded triangles isotopic, through
embeddings, to positive charts. -/
def IsOrientationPreserving (Y₁ Y₂ : PLExtendedSurface) (f : C(Y₁.carrier, Y₂.carrier)) : Prop :=
  ∀ c, Y₁.IsPositiveChart c → ∃ c', Y₂.IsPositiveChart c' ∧
    Relation.ReflTransGen IsotopicThroughEmbeddings (f.comp c) c'

/-- A homeomorphism of extended surfaces: an orientation preserving piecewise linear
homeomorphism of the surfaces that carries each boundary parameterisation to one of the target.
Nothing is asked of the Lagrangian subspaces. -/
def Homeo (Y₁ Y₂ : PLExtendedSurface) : Type :=
  {h : Y₁.carrier ≃ₜ Y₂.carrier // IsPL Y₁ Y₂ h ∧ IsPL Y₂ Y₁ h.symm ∧
    (∀ i, ∃ j, ∀ s, h (Y₁.param i s) = Y₂.param j s) ∧
    IsOrientationPreserving Y₁ Y₂ ⟨h, h.continuous⟩}

/-- The underlying homeomorphism. -/
def Homeo.toHomeomorph {Y₁ Y₂ : PLExtendedSurface} (f : Homeo Y₁ Y₂) :
    Y₁.carrier ≃ₜ Y₂.carrier := f.1

/-- The identity of an extended surface. -/
def Homeo.refl (Y : PLExtendedSurface) : Homeo Y Y :=
  ⟨Homeomorph.refl _,
    ⟨Y.pl.isCombinatorialManifoldWithBoundary.1, Y.pl.complex,
      Y.pl.isCombinatorialManifoldWithBoundary.1, rfl,
      fun _ _ => ⟨AffineMap.id ℝ _, fun x _ => by simp⟩⟩,
    ⟨Y.pl.isCombinatorialManifoldWithBoundary.1, Y.pl.complex,
      Y.pl.isCombinatorialManifoldWithBoundary.1, rfl,
      fun _ _ => ⟨AffineMap.id ℝ _, fun x _ => by simp⟩⟩,
    fun i => ⟨i, fun _ => rfl⟩, fun c hc => ⟨c, hc, .refl⟩⟩

variable {Y₁ Y₂ : PLExtendedSurface}

/-- `H` is piecewise linear on the cylinder `[0, 1] × Y₁`: the cylinder over the triangulated
surface is covered by finitely many polytopes on each of which `H` is affine. -/
def IsPLIsotopy (H : C(unitInterval × Y₁.carrier, Y₂.carrier)) : Prop :=
  ∃ S : Finset (Finset (EuclideanSpace ℝ (Fin Y₁.pl.N) × ℝ)),
    (⋃ p ∈ S, convexHull ℝ (p : Set (EuclideanSpace ℝ (Fin Y₁.pl.N) × ℝ))) =
      Y₁.pl.complex.space ×ˢ Icc (0 : ℝ) 1 ∧
    ∀ p ∈ S, ∃ g : EuclideanSpace ℝ (Fin Y₁.pl.N) × ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin Y₂.pl.N),
      ∀ (x : Y₁.pl.complex.space) (t : unitInterval),
        ((x : EuclideanSpace ℝ (Fin Y₁.pl.N)), (t : ℝ)) ∈
            convexHull ℝ (p : Set (EuclideanSpace ℝ (Fin Y₁.pl.N) × ℝ)) →
          (Y₂.pl.homeo.symm (H (t, Y₁.pl.homeo x)) : EuclideanSpace ℝ (Fin Y₂.pl.N)) =
            g ((x : EuclideanSpace ℝ (Fin Y₁.pl.N)), (t : ℝ))

/-- Two homeomorphisms of extended surfaces are isotopic relative to the boundary: a piecewise
linear family of homeomorphisms of extended surfaces leads from one to the other and does not
move the image of any boundary point. -/
def Isotopic (f g : Homeo Y₁ Y₂) : Prop :=
  ∃ H : C(unitInterval × Y₁.carrier, Y₂.carrier), IsPLIsotopy H ∧
    (∀ y, H (0, y) = f.toHomeomorph y) ∧ (∀ y, H (1, y) = g.toHomeomorph y) ∧
    (∀ t, ∃ k : Homeo Y₁ Y₂, ∀ y, H (t, y) = k.toHomeomorph y) ∧
    ∀ t i s, H (t, Y₁.param i s) = f.toHomeomorph (Y₁.param i s)

/-- The isotopy classes of homeomorphisms from `Y₁` to `Y₂`. -/
abbrev MappingClass (Y₁ Y₂ : PLExtendedSurface) : Type := Quot (Isotopic (Y₁ := Y₁) (Y₂ := Y₂))

/-- An extended morphism `(f, n)`: an isotopy class of homeomorphisms of extended surfaces and an
integer.

See more: standard textbooks -/
structure Morphism (Y₁ Y₂ : PLExtendedSurface) where
  /-- The isotopy class `f`. -/
  mappingClass : MappingClass Y₁ Y₂
  /-- The integer `n`. -/
  framing : ℤ

end PLExtendedSurface
