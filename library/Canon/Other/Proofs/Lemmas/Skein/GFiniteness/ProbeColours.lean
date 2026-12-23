import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbeAlgebra
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ProbePieces

/-!
# Colours of probes

The pieces of probes coloured by colours on the low and on the high strands, loops with coupons
and morphisms at the vertices; the modes in which all vertices are present, and those in which all
edges are cut.

## Main definitions

* `Canon.Skein.SkeinColours.probeBoxes`: the colours and coupons of probes.
* `Canon.Skein.ProbeMode.cutEdges`, `Canon.Skein.ProbeMode.cutAll`: the modes of the two
  eliminations.
-/

noncomputable section

open Set
open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

namespace Canon.Skein

universe w v u

namespace ProbeMode

variable {Vertex Edge : Type} (endPoint : Edge × Bool → Vertex)

/-- Given edges are cut and all vertices are present. -/
def cutEdges (D : Set Edge) : ProbeMode endPoint := ⟨D, univ, fun _ _ _ => mem_univ _⟩

/-- All edges are cut and given vertices are present. -/
def cutAll (S : Set Vertex) : ProbeMode endPoint :=
  ⟨univ, S, fun _ he => absurd (mem_univ _) he⟩

/-- With all edges cut and all vertices present the two descriptions agree. -/
theorem cutEdges_univ : cutEdges endPoint univ = cutAll endPoint univ := rfl

end ProbeMode

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {Vertex Edge : Type} {endPoint : Edge × Bool → Vertex}
  {low : Set M} (P : ProbeCharts o endPoint low)
  {R : Type w} [CommRing R] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [RightRigidCategory V] [BraidedCategory V] [RibbonCategory V] [Preadditive V] [Linear R V]
  (C : SkeinColours V R)

namespace SkeinColours

/-- The coloured line at a vertex of a colouring of the edges. -/
abbrev probeLine (x : Edge → C.Colour) (v : Vertex) : List (C.Colour × Bool) :=
  (P.ends v).map fun a => (x a.1, a.2)

/-- The ends of the line at a vertex. -/
lemma map_probeLine (x : Edge → C.Colour) (v : Vertex) :
    (C.probeLine P x v).map (Prod.map C.obj id) =
      (P.ends v).map fun a => (C.obj (x a.1), a.2) :=
  List.map_map ..

open Classical in
/-- The lower end of a cut band of two colours: the turn through the colour if they are equal. -/
def closePair (a a' : C.Colour) : CouponColour V (C.bandEnds a a') [] :=
  if h : a = a' then h ▸ C.bendDown a else 0

open Classical in
/-- The upper end of a cut band of two colours: the turn through the colour if they are equal. -/
def startPair (a a' : C.Colour) : CouponColour V [] (C.bandEnds a a') :=
  if h : a = a' then h ▸ C.bendUp a else 0

/-- Probes with colours `x` on the low and `y` on the high strands, loops coloured `W` with
coupons `f`, and morphisms `φ`, `ψ` at the high and the low coupons of the vertices. -/
def probeBoxes (x y : Edge → C.Colour) (W : Edge → V) (f : ∀ e, W e ⟶ W e)
    (φ : ∀ v, 𝟙_ V ⟶ C.lineObject (C.probeLine P y v))
    (ψ : ∀ v, C.lineObject (C.probeLine P x v) ⟶ 𝟙_ V) :
    ProbeBoxes P V (CouponColour V) where
  lowColour e := C.obj (x e)
  highColour e := C.obj (y e)
  loopColour := W
  band e := C.bandBoxes (x e) (y e) (f e)
  turnStart e := cupColour (C.obj (x e), false)
  passStart e := endColour (C.obj (y e), false) (𝟙 _)
  bandStart e := C.closePair (x e) (y e)
  bandEnd e := C.startPair (x e) (y e)
  passEnd e := endColour (C.obj (x e), true) (𝟙 _)
  turnEnd e := capColour (C.obj (y e), false)
  high v := φ v ≫ eqToHom (congrArg (endsObject id) (C.map_probeLine P y v))
  lowBox v := eqToHom (congrArg (endsObject id) (C.map_probeLine P x v)).symm ≫ ψ v

/-- With equal colours the coupons at the ports are those of the coloured ends. -/
theorem portBox_probeBoxes (x : Edge → C.Colour) (W : Edge → V) (f : ∀ e, W e ⟶ W e)
    (φ : ∀ v, 𝟙_ V ⟶ C.lineObject (C.probeLine P x v))
    (ψ : ∀ v, C.lineObject (C.probeLine P x v) ⟶ 𝟙_ V) (a : Edge × Bool) :
    (C.probeBoxes P x x W f φ ψ).portBox a = C.portBox (x a.1, a.2) := by
  obtain ⟨e, _ | _⟩ := a <;>
    simp [ProbeBoxes.portBox, probeBoxes, portBox, closePair, startPair]

end SkeinColours

end Canon.Skein

end
