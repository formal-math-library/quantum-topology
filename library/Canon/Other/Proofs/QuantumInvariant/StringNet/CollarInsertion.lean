import Canon.Other.Proofs.QuantumInvariant.StringNet.Annulus
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Inserting annuli at boundary circles

A collar at a boundary circle is a map `c` of the annulus with the outer circle on the boundary. A
graph on the surface is pushed inwards along the collars, a graph on each annulus is squeezed into
the outer part of its collar, and the legs that meet the same point are joined by straight pieces at
a new two-valent vertex coloured by the coevaluation.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

namespace Canon.StringNet

universe w s v u

/-- The map of the plane that changes the distance to the origin by `f` and keeps the direction. -/
def radialMap (f : ℝ → ℝ) (z : ℂ) : ℂ := ((f ‖z‖ / ‖z‖ : ℝ) : ℂ) * z

/-- The change of radius of the inner graph: the identity up to `5/4`, and from there affine with
`2` going to `3/2`. -/
def innerRadius (r : ℝ) : ℝ := min r ((r + 5 / 2) / 3)

/-- The change of radius of the inserted graph, taking `[1, 2]` affinely onto `[7/4, 2]`. -/
def outerRadius (r : ℝ) : ℝ := min (7 / 4 * r) ((r + 6) / 4)

variable {S : Type s}

open Classical in
/-- Pushing inwards along collars: `radialMap innerRadius` in the coordinates of each collar, the
identity elsewhere. -/
def collarShrink {δ : Type} (c : δ → ℂ → S) (x : S) : S :=
  if h : ∃ a z, z ∈ closedAnnulus ∧ c a z = x then
    c h.choose (radialMap innerRadius h.choose_spec.choose)
  else x

/-- The path that runs `γ` on the first half of `[0, 1]` and `γ'` on the second. -/
def joinPaths (γ γ' : ℝ → S) (t : ℝ) : S := if t ≤ 1 / 2 then γ (2 * t) else γ' (2 * t - 1)

variable [TopologicalSpace S] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- Graph data with the vertices and edges indexed by finite types. -/
def GraphData.ofFintype {B : BoundaryValue S C} {P E : Type} [Fintype P] [Fintype E]
    (vertex : P → S) (edge : E → ℝ → S) (source : E → P) (target : E → P ⊕ Fin B.size)
    (colour : E → C) (halfEdges : P → List (TangleEnd E))
    (φ : ∀ p, 𝟙_ C ⟶ endsObject id ((halfEdges p).map fun a => (colour a.1, a.2))) :
    GraphData B where
  numVertices := Fintype.card P
  numEdges := Fintype.card E
  vertex v := vertex ((Fintype.equivFin P).symm v)
  edge e := edge ((Fintype.equivFin E).symm e)
  source e := Fintype.equivFin P (source ((Fintype.equivFin E).symm e))
  target e := (target ((Fintype.equivFin E).symm e)).map (Fintype.equivFin P) id
  colour e := colour ((Fintype.equivFin E).symm e)
  halfEdges v := (halfEdges ((Fintype.equivFin P).symm v)).map fun a =>
    (Fintype.equivFin E a.1, a.2)
  vertexColour v := φ ((Fintype.equivFin P).symm v) ≫
    eqToHom (congrArg (endsObject id) (by simp [Function.comp_def]))

/-- The leg at a boundary point. -/
def ColouredGraph.leg {o : SurfaceOrientation S} {U : Set S} {B : BoundaryValue S C}
    (G : ColouredGraph o U B) (b : Fin B.size) : Fin G.numEdges :=
  (G.existsUnique_leg b).exists.choose

/-- The leg at a boundary point ends there. -/
theorem ColouredGraph.target_leg {o : SurfaceOrientation S} {U : Set S} {B : BoundaryValue S C}
    (G : ColouredGraph o U B) (b : Fin B.size) : G.target (G.leg b) = Sum.inr b :=
  (G.existsUnique_leg b).exists.choose_spec

/-- A leg has the colour of its boundary point. -/
theorem ColouredGraph.colour_leg {o : SurfaceOrientation S} {U : Set S} {B : BoundaryValue S C}
    (G : ColouredGraph o U B) (b : Fin B.size) : G.colour (G.leg b) = B.colour b :=
  G.leg_colour _ _ (G.target_leg b)

variable [PivotalCategory C]

/-- The colour of a junction of legs coloured `X` and `Xᘁ`: the coevaluation of `Xᘁ`. -/
def junctionColour (X : C) : 𝟙_ C ⟶ endsObject id [(X, false), (Xᘁ, false)] :=
  SlicedNet.birthMap (Xᘁ, true)

variable {δ : Type} [Fintype δ] {o : SurfaceOrientation S} {U : Set S}

/-- The data of the graph got by inserting, for each collar `c a`, the annulus graph `F a` from
`V a` to `W a` at the points of the boundary value `B` of `G` that are the points of `V a` on the
outer circle of the collar, the other boundary points staying. -/
def collarInsertion (c : δ → ℂ → S) {α : Type} {B B' : BoundaryValue S C}
    {V W : δ → BoundaryValue Circle C} (pos : Fin B.size ≃ α ⊕ Σ a, Fin (V a).size)
    (hpos : ∀ x : Σ a, Fin (V a).size, B.colour (pos.symm (.inr x)) = (V x.1).colour x.2)
    (pos' : Fin B'.size ≃ α ⊕ Σ a, Fin (W a).size) (G : ColouredGraph o U B)
    (F : ∀ a, ColouredGraph SurfaceOrientation.plane annulus (annulusValue (V a) (W a))) :
    GraphData B' :=
  GraphData.ofFintype
    (P := (Fin G.numVertices ⊕ Σ a, Fin (F a).numVertices) ⊕ Σ a, Fin (V a).size)
    (E := Fin G.numEdges ⊕ Σ a, Fin (F a).numEdges)
    (Sum.elim
      (Sum.elim (fun p => collarShrink c (G.vertex p))
        fun p => c p.1 (radialMap outerRadius ((F p.1).vertex p.2)))
      fun x => c x.1 (annulusPoint ((V x.1).point x.2) (3 / 8)))
    (Sum.elim
      (fun e => match (G.target e).elim (fun _ => none) (fun b => (pos b).elim (fun _ => none) some) with
        | some x => joinPaths (fun t => collarShrink c (G.edge e t))
            fun t => c x.1 (annulusPoint ((V x.1).point x.2) (1 / 2 - t / 8))
        | none => fun t => collarShrink c (G.edge e t))
      fun e => match ((F e.1).target e.2).elim (fun _ => none)
          (fun b => (annulusEnd (V e.1) (W e.1) b).elim some fun _ => none) with
        | some x => joinPaths (fun t => c e.1 (radialMap outerRadius ((F e.1).edge e.2 t)))
            fun t => c e.1 (annulusPoint ((V e.1).point x) (1 / 4 + t / 8))
        | none => fun t => c e.1 (radialMap outerRadius ((F e.1).edge e.2 t)))
    (Sum.elim (fun e => .inl (.inl (G.source e)))
      fun e => .inl (.inr ⟨e.1, (F e.1).source e.2⟩))
    (Sum.elim
      (fun e => (G.target e).elim (fun p => .inl (.inl (.inl p)))
        fun b => (pos b).elim (fun x => .inr (pos'.symm (.inl x))) fun x => .inl (.inr x))
      fun e => ((F e.1).target e.2).elim (fun p => .inl (.inl (.inr ⟨e.1, p⟩)))
        fun b => (annulusEnd (V e.1) (W e.1) b).elim (fun x => .inl (.inr ⟨e.1, x⟩))
          fun x => .inr (pos'.symm (.inr ⟨e.1, x⟩)))
    (Sum.elim G.colour fun e => (F e.1).colour e.2)
    (Sum.elim
      (Sum.elim (fun p => (G.halfEdges p).map fun a => (.inl a.1, a.2))
        fun p => ((F p.1).halfEdges p.2).map fun a => (.inr ⟨p.1, a.1⟩, a.2))
      fun x => [(.inl (G.leg (pos.symm (.inr x))), false),
        (.inr ⟨x.1, (F x.1).leg ((annulusEnd (V x.1) (W x.1)).symm (.inl x.2))⟩, false)])
    fun p => match p with
      | .inl (.inl p) => G.vertexColour p ≫
          eqToHom (congrArg (endsObject id) (by simp [Function.comp_def]))
      | .inl (.inr p) => (F p.1).vertexColour p.2 ≫
          eqToHom (congrArg (endsObject id) (by simp [Function.comp_def]))
      | .inr x => junctionColour ((V x.1).colour x.2) ≫
          eqToHom (congrArg (endsObject id) (by
            simp [ColouredGraph.colour_leg, hpos]))

/-- The boundary points of an annulus from `V` to `W`, those on the outer circle seen as those of a
collar. -/
def stackEnds (V W : BoundaryValue Circle C) :
    Fin (annulusValue V W).size ≃ Fin V.size ⊕ Σ _ : Unit, Fin W.size :=
  (annulusEnd V W).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.uniqueSigma fun _ : Unit => Fin W.size).symm)

/-- The data of two annulus graphs stacked: `F` inserted in the collar that is the whole annulus,
so `G` is pushed inwards and `F` out. -/
def stackData {V W X : BoundaryValue Circle C}
    (G : ColouredGraph SurfaceOrientation.plane annulus (annulusValue V W))
    (F : ColouredGraph SurfaceOrientation.plane annulus (annulusValue W X)) :
    GraphData (annulusValue V X) :=
  collarInsertion (δ := Unit) (fun _ => id) (stackEnds V W)
    (fun x => annulusValue_colour V W (.inr x.2)) (stackEnds V X) G fun _ => F

end Canon.StringNet
