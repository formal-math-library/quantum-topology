import Canon.Other.Proofs.QuantumInvariant.StringNet.CircleCategory
import Canon.Other.Proofs.QuantumInvariant.StringNet.CollarInsertion
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# String nets on a surface with boundary circles

A surface with parametrised boundary circles is a closed surface less finitely many open discs. Its
string nets with objects of the category of boundary values on the circles are pairs of a coloured
graph ending in points on the circles and morphisms from those boundary values to the objects, up to
the local relations and the passing of an annulus graph from the collars into the morphisms.
-/

open CategoryTheory MonoidalCategory Set TensorProduct
open scoped DirectSum

noncomputable section

namespace Canon.StringNet

universe t w s v u

variable {S : Type s} [TopologicalSpace S]

/-- A family of disjoint parametrised closed discs in an oriented surface, each given on the disc
of radius two and positive on its interior, so that the annulus of radii one and two is a collar
outside the disc of radius one.


-/
structure DiscFamily (o : SurfaceOrientation S) (δ : Type t) where
  /-- The discs. -/
  disc : δ → ℂ → S
  /-- Each is continuous. -/
  continuousOn : ∀ a, ContinuousOn (disc a) (Metric.closedBall 0 2)
  /-- Each is injective and they are disjoint. -/
  injOn : InjOn (fun x : δ × ℂ => disc x.1 x.2) (univ ×ˢ Metric.closedBall 0 2)
  /-- Each preserves orientation. -/
  positive : ∀ a, ∀ z ∈ Metric.ball (0 : ℂ) 2, o.IsPositiveAt (disc a) z

namespace DiscFamily

variable {o : SurfaceOrientation S} {δ : Type} (d : DiscFamily o δ)

/-- The surface less the closed discs of radius one: the inside of the surface with boundary that
is left when the open discs are deleted.


-/
def holed : Set S := (⋃ a, d.disc a '' Metric.closedBall 0 1)ᶜ

/-- The collar at a boundary circle in the coordinates of the annulus, orientation preserving, with
the outer circle on the boundary circle. -/
def collar (a : δ) (z : ℂ) : S := d.disc a (2 / z)

/-- The point of a boundary circle with the parameter `u`, in the parametrisation by the standard
circle that runs as the boundary of the surface is oriented.


-/
def circlePoint (a : δ) (u : Circle) : S := d.collar a (annulusPoint u 0)

/-- Different parameters or circles give different points. -/
theorem circlePoint_injective : Function.Injective fun x : δ × Circle => d.circlePoint x.1 x.2 := by
  rintro ⟨a, u⟩ ⟨b, v⟩ h
  simp only [circlePoint, collar] at h
  have h' := d.injOn (mk_mem_prod (mem_univ a) ?_) (mk_mem_prod (mem_univ b) ?_) h
  rotate_left
  iterate 2 simp [annulusPoint, Circle.norm_coe]
  simp [annulusPoint, div_eq_mul_inv, mul_comm] at h'
  exact Prod.ext h'.1 (Circle.ext h'.2)

variable [Fintype δ] {C : Type u}

/-- The boundary value on the surface given by boundary values on the standard circle, one for each
boundary circle.

-/
def circlesValue (V : δ → BoundaryValue Circle C) : BoundaryValue S C :=
  .ofFintype (α := Σ a, Fin (V a).size) (fun x => d.circlePoint x.1 ((V x.1).point x.2))
    (fun x => (V x.1).colour x.2) (by
      rintro ⟨a, i⟩ ⟨b, j⟩ h
      have h' := d.circlePoint_injective (a₁ := (a, (V a).point i)) (a₂ := (b, (V b).point j)) h
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, h'⟩ := h'
      rw [(V a).point_injective h'])

/-- The place of a boundary point on the circles. -/
def circlesEnd (V : δ → BoundaryValue Circle C) :
    Fin (d.circlesValue V).size ≃ Empty ⊕ Σ a, Fin (V a).size :=
  (Fintype.equivFin (Σ a, Fin (V a).size)).symm.trans (Equiv.emptySum Empty _).symm

/-- The colours on the circles. -/
@[simp]
theorem circlesValue_colour (V : δ → BoundaryValue Circle C) (x : Σ a, Fin (V a).size) :
    (d.circlesValue V).colour ((d.circlesEnd V).symm (.inr x)) = (V x.1).colour x.2 :=
  congrArg (fun y : Σ a, Fin (V a).size => (V y.1).colour y.2)
    ((Fintype.equivFin _).symm_apply_apply x)

end DiscFamily

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategory C]

/-- A boundary value on the circle as an object of the completed category of boundary values,
through the inclusion. -/
abbrev boundaryObject (V : BoundaryValue Circle C) : BoundaryCategory k C :=
  CircleObject.inclusion.obj ⟨V⟩

variable {o : SurfaceOrientation S} {δ : Type} [Fintype δ] (d : DiscFamily o δ)
  (Y : δ → BoundaryCategory k C)

/-- Pairs of a string net with some boundary value on the circles and morphisms from that value to
the objects, one for each circle, linear in each of them: the formal combinations of pairs of a
graph and morphisms, taken modulo the local relations and linearity in the morphisms. -/
abbrev BoundaryPairs : Type _ :=
  ⨁ V : δ → BoundaryValue Circle C,
    Space k o d.holed (d.circlesValue V) ⊗[k] (⨂[k] a, (boundaryObject k (V a) ⟶ Y a))

/-- Pairs form a group, as every module over a field does. -/
instance : AddCommGroup (BoundaryPairs k d Y) :=
  Module.addCommMonoidToAddCommGroup k

open Classical in
/-- The pair of a string net and morphisms. -/
def boundaryPair (V : δ → BoundaryValue Circle C) (x : Space k o d.holed (d.circlesValue V))
    (φ : ∀ a, boundaryObject k (V a) ⟶ Y a) : BoundaryPairs k d Y :=
  DirectSum.lof k _
    (fun V => Space k o d.holed (d.circlesValue V) ⊗[k] (⨂[k] a, (boundaryObject k (V a) ⟶ Y a)))
    V (x ⊗ₜ PiTensorProduct.tprod k φ)

/-- The relations that move annulus graphs in the collars into the morphisms: the graph with
annulus graphs inserted, paired with morphisms, is the graph paired with the composites.

-/
def collarSubspace : Submodule k (BoundaryPairs k d Y) :=
  Submodule.span k {p | ∃ (V W : δ → BoundaryValue Circle C)
    (G : ColouredGraph o d.holed (d.circlesValue V))
    (F : ∀ a, ColouredGraph SurfaceOrientation.plane annulus (annulusValue (V a) (W a)))
    (G' : ColouredGraph o d.holed (d.circlesValue W))
    (φ : ∀ a, boundaryObject k (W a) ⟶ Y a),
    G'.toGraphData = collarInsertion d.collar (d.circlesEnd V) (d.circlesValue_colour V)
      (d.circlesEnd W) G F ∧
    p = boundaryPair k d Y W (toSpace k o d.holed _ G') φ -
      boundaryPair k d Y V (toSpace k o d.holed _ G) fun a =>
        CircleObject.inclusion.map (toSpace k SurfaceOrientation.plane annulus _ (F a) :
          (⟨V a⟩ : CircleObject k C) ⟶ ⟨W a⟩) ≫ φ a}

/-- The string-net space (7.3) of a surface with parametrised boundary circles carrying objects
`Y a` of the category of boundary values on the circle, one for each: pairs of a string net and
morphisms from its boundary values to the objects, modulo the passing of annulus graphs from the
collars to the morphisms.


-/
abbrev BoundarySpace : Type _ :=
  BoundaryPairs k d Y ⧸ collarSubspace k d Y

/-- The string-net space is an additive monoid, as a quotient. -/
instance : AddCommMonoid (BoundarySpace k d Y) :=
  (Submodule.Quotient.addCommGroup (collarSubspace k d Y)).toAddCommMonoid

/-- The string-net space is a vector space, as a quotient. -/
instance : Module k (BoundarySpace k d Y) :=
  Submodule.Quotient.module _

/-- The class of a pair. -/
def boundaryClass (V : δ → BoundaryValue Circle C) (x : Space k o d.holed (d.circlesValue V))
    (φ : ∀ a, boundaryObject k (V a) ⟶ Y a) : BoundarySpace k d Y :=
  Submodule.Quotient.mk (boundaryPair k d Y V x φ)

end Canon.StringNet
