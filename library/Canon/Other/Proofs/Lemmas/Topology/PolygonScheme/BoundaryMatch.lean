import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.Basic
import Canon.Other.Proofs.Lemmas.Topology.PolygonScheme.Marking

/-!
# Matched free sides of two polygons and their lifts

Let a homeomorphism of the free rims of two polygons carry free sides onto free sides. An
isomorphism of the boundary path structures along it lifts: the glued sides of the first polygon
shift by elements of the free deck group of the second, and each free side gets a sheet.

## Main definitions

* `Canon.PolygonScheme.withShift`: a polygon with given shifts of the glued labels;
* `Canon.PolygonScheme.SideMatch`: matched free sides;
* `Canon.PolygonScheme.SideMatch.SheetLift`: their lifts.
-/

noncomputable section

open Set


namespace Canon

namespace PolygonScheme

variable {α β B : Type} {G : Type*} [Group G]

open scoped Classical in
/-- The polygon with given shifts of the glued labels. -/
def withShift (P : PolygonScheme Unit α PUnit) (w : P.GluedLabel → G) :
    PolygonScheme Unit α G :=
  ⟨P.word, fun y => if h : (y, true) ∈ P.word () ∧ (y, false) ∈ P.word () then w ⟨y, h⟩ else 1⟩

/-- The point at parameter `s` of the side `a` of a polygon of one disc. -/
def sidePt (P : PolygonScheme Unit α G) (g : G) (a : α × Bool) (s : ℝ) : P.Realisation :=
  haveI := Classical.decEq α
  P.pt g () (polygonPoint (P.word ()).length ((P.word ()).idxOf a + s))

/-- The free sides of two polygons matched by a homeomorphism of the free rims, linear on each
side, which takes no end of a glued side to an end of a glued side. -/
structure SideMatch (P : PolygonScheme Unit α PUnit) (T : PolygonScheme Unit β PUnit)
    (b : P.freeRim ≃ₜ T.freeRim) (B : Type) where
  /-- The free side of the first polygon. -/
  fstSide : B → α × Bool
  /-- The free side of the second polygon. -/
  sndSide : B → β × Bool
  /-- The free side is turned round. -/
  turned : B → Bool
  fst_injective : Function.Injective fstSide
  snd_injective : Function.Injective sndSide
  range_fst : range fstSide = {a | a ∈ P.word () ∧ flipSide a ∉ P.word ()}
  range_snd : range sndSide = {a | a ∈ T.word () ∧ flipSide a ∉ T.word ()}
  apply_side : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u : P.freeRim,
    P.rimIncl u = P.unshift.sidePt 1 (fstSide x) s →
      T.rimIncl (b u) = T.unshift.sidePt 1 (sndSide x) (if turned x then 1 - s else s)
  apply_end_ne : ∀ a c, a ∈ P.word () → flipSide a ∈ P.word () → c ∈ T.word () →
    flipSide c ∈ T.word () → ∀ u : P.freeRim, P.rimIncl u = P.unshift.sidePt 1 a 0 →
      T.rimIncl (b u) ≠ T.unshift.sidePt 1 c 0

namespace SideMatch

variable {P : PolygonScheme Unit α PUnit} {T : PolygonScheme Unit β PUnit}
  {b : P.freeRim ≃ₜ T.freeRim} (M : SideMatch P T b B)

/-- The place of parameter `s` of a free side in the second polygon, on a sheet. -/
def target (π : B → FreeGroup T.GluedLabel) (g : FreeGroup T.GluedLabel) (x : B) (s : ℝ) :
    T.freeShift.Realisation :=
  T.freeShift.sidePt (g * π x) (M.sndSide x) (if M.turned x then 1 - s else s)

/-- Sheets of the free sides and shifts of the glued sides along which an isomorphism of the
boundary path structures lifts to the covering with free shifts. -/
structure SheetLift
    (Θ : BoundaryPathIso P.rimIncl T.rimIncl (b : C(P.freeRim, T.freeRim))) where
  /-- The sheet of a free side. -/
  sheet : B → FreeGroup T.GluedLabel
  /-- The shift of a glued label. -/
  shift : P.GluedLabel → FreeGroup T.GluedLabel
  injective_lift : Function.Injective (FreeGroup.lift shift)
  compatible : ∀ g g' x x', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    (P.withShift shift).sidePt g (M.fstSide x) s = (P.withShift shift).sidePt g' (M.fstSide x') s' →
      M.target sheet g x s = M.target sheet g' x' s'
  induces : ∀ g g' x x', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    ∀ (Γ : Path ((P.withShift shift).sidePt g (M.fstSide x) s)
      ((P.withShift shift).sidePt g' (M.fstSide x') s')) (u v : P.freeRim)
      (hu : P.rimIncl u = (P.withShift shift).proj ((P.withShift shift).sidePt g (M.fstSide x) s))
      (hv : P.rimIncl v =
        (P.withShift shift).proj ((P.withShift shift).sidePt g' (M.fstSide x') s')),
    ∃ (Δ : Path (M.target sheet g x s) (M.target sheet g' x' s'))
      (hu' : T.rimIncl (b u) = T.freeShift.proj (M.target sheet g x s))
      (hv' : T.rimIncl (b v) = T.freeShift.proj (M.target sheet g' x' s')),
      Θ.toEquiv u v (((Path.Homotopic.Quotient.mk Γ).map
          (⟨_, (P.withShift shift).continuous_proj⟩ : C(_, _))).cast hu hv) =
        ((Path.Homotopic.Quotient.mk Δ).map (⟨_, T.freeShift.continuous_proj⟩ : C(_,
          _))).cast hu' hv'

end SideMatch

end PolygonScheme

end Canon
