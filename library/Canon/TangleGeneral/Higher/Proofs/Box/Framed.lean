import Canon.Lemmas.Tangle.Higher.FramedCircle
import Canon.Lemmas.Tangle.Higher.Rectilinear
import Canon.TangleGeneral.Continuous.Proofs.Path
import Canon.TangleGeneral.Higher.Proofs.Box.Bordism

/-!
# Families of tangles which are one graph in all boxes

A graph over a moving plane, cut to the boxes, is a family of bordisms as soon as it is closed in
the boxes and transverse to the cuts.  A continuous choice of paths of planes at its points, from
the normal planes to the base plane, makes it a family of framed tangles.

## Main definitions

* `TangleGeneral.Higher.Graph.carrierIn`: the points of a graph in the boxes.
* `TangleGeneral.Higher.Graph.IsPlacedIn`: closed in the boxes and transverse to the cuts.
* `TangleGeneral.Higher.Graph.bordism`, `Graph.tangle`: the families.

## Main results

* `TangleGeneral.Higher.Graph.fibreEquation`: the members have these tangent spaces.
-/

open Set Function HigherBord HigherTangle
open TangleGeneral.Continuous (Plane)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher.Graph

variable {k n l m : ℕ} (g : Graph k n l) {q : Fin (k + n) → ℕ} {I : ∀ i, IntSimplex (q i) l}

/-- The points of a graph in the boxes. -/
def carrierIn (I : ∀ i, IntSimplex (q i) l) : Set (Total 0 (k + n) l) :=
  {x | x.2 ∈ boxFamily I ∧ position x ∈ g.carrier}

/-- A graph is placed when it is closed in the boxes and transverse to the cuts. -/
structure IsPlacedIn (I : ∀ i, IntSimplex (q i) l) : Prop where
  /-- It is closed in the boxes. -/
  isClosed : ∀ x ∈ closure (g.carrierIn I), x.2 ∈ boxFamily I → position x ∈ g.carrier
  /-- Over the intervals it maps onto the coordinates from their direction on. -/
  transverse : ∀ x ∈ g.carrierIn I, ∀ i j, (I i).a j x.2.2 ≤ x.2.1 i →
    x.2.1 i ≤ (I i).b j x.2.2 →
      Surjective fun a => fun r : {r // i ≤ r} => g.tangentMap (g.param (position x)) a r.1

/-- Near a point of the boxes the points of a graph in the boxes are the graph. -/
theorem exists_agrees {x : Total 0 (k + n) l} (hx : x ∈ g.carrierIn I) :
    ∃ V, position x ∈ V ∧ Agrees g (g.carrierIn I) V := by
  obtain ⟨W, hW, hWI⟩ := exists_isOpen_ambient_box 0 I
  let f : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → Ambient 0 (k + n) l := fun p => (0, p.1, p.2)
  have hf : ∀ y : Total 0 (k + n) l, f (position y) = y.toAmbient := fun y =>
    Prod.ext (Subsingleton.elim _ _) rfl
  refine ⟨f ⁻¹' W, ?_, hW.preimage (by fun_prop), fun y hy => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩⟩
  · rw [mem_preimage, hf]
    exact (hWI x).2 hx.1
  · rw [mem_preimage, hf] at hy
    exact (hWI y).1 hy

/-- **The family of bordisms of a placed graph.** -/
def bordism (hI : g.IsPlacedIn I) : PBordSimplex 0 n (k + n) q l where
  I := I
  M := g.carrierIn I
  subset_box _ hx := hx.1
  isBounded := (Set.toFinite (Prod.fst '' g.carrierIn I)).isBounded
  isClosed x hx hbox := ⟨hbox, hI.isClosed x hx hbox⟩
  proper _ hK hKc := isCompact_inter_preimage_of_isBounded
    (Set.toFinite (Prod.fst '' g.carrierIn I)).isBounded
    (fun x hx hbox => ⟨hbox, hI.isClosed x hx hbox⟩) hK hKc
  submersion x hx := by
    obtain ⟨V, hV, h⟩ := g.exists_agrees hx
    exact h.submersion hx hV
  cut_submersive i j x hx h₁ h₂ := by
    obtain ⟨V, hV, h⟩ := g.exists_agrees hx
    exact h.cut_submersive hx hV (hI.transverse x hx i j h₁ h₂)

/-- The points of the members of a graph in the boxes. -/
abbrev Points (I : ∀ i, IntSimplex (q i) l) : Type :=
  {p : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) × ExtSimplex l //
    p.1 ∈ fibre (g.carrierIn I) p.2}

/-- The differential of a graph at one of its points. -/
def tangentAt (p : g.Points I) : (Fin n → ℝ) →L[ℝ] (Fin (k + n) → ℝ) :=
  g.tangentMap (g.param (fun i => p.1.1 (Sum.inr i), p.1.2.1))

/-- At a point a member has a local equation and the image of the differential as tangent
space. -/
theorem fibreEquation (p : g.Points I) :
    (∃ F : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) → Fin (0 + k) → ℝ,
      IsLocalEquation (fibre (g.carrierIn I) p.1.2) p.1.1 F) ∧
      tangentSpace (fibre (g.carrierIn I) p.1.2) p.1.1 =
        ((euclidVectorL (k + n)).comp (g.tangentAt p)).range := by
  obtain ⟨V, hV, h⟩ := g.exists_agrees (I := I)
    (x := (fun i => p.1.1 (Sum.inl i), fun j => p.1.1 (Sum.inr j), p.1.2)) p.2
  exact h.exists_fibreEquation p.1.2 p.2 hV

/-- The framing of a member by paths of planes from the normal planes to the base plane. -/
def framing (γ : C(g.Points I × unitInterval, Plane k n))
    (h0 : ∀ p, (γ (p, 0)).toSubmodule = ((euclidVectorL (k + n)).comp (g.tangentAt p)).rangeᗮ)
    (h1 : ∀ p, (γ (p, 1)).toSubmodule = basePlane 0 k n) (s : ExtSimplex l) :
    Framing (StableFraming.self _) (0 + k) (fibre (g.carrierIn I) s) (basePlane 0 k n) :=
  Framing.ofEuclidean (fun v hv => (g.fibreEquation (I := I) ⟨(v, s), hv⟩).1)
    (fun v t => γ (⟨(v.1, s), v.2⟩, t))
    (γ.continuous.comp ((((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_const (y := s))).subtype_mk fun p => p.1.2).prodMk continuous_snd))
    (fun v => by rw [h0, (g.fibreEquation (I := I) ⟨(v.1, s), v.2⟩).2])
    fun v => h1 _

/-- **The family of framed tangles of a placed graph with paths of planes.** -/
def tangle (hI : g.IsPlacedIn I) (γ : C(g.Points I × unitInterval, Plane k n))
    (h0 : ∀ p, (γ (p, 0)).toSubmodule = ((euclidVectorL (k + n)).comp (g.tangentAt p)).rangeᗮ)
    (h1 : ∀ p, (γ (p, 1)).toSubmodule = basePlane 0 k n) : TangSimplex 0 k n q l where
  toPBordSimplex := g.bordism hI
  framing := g.framing γ h0 h1
  continuous_framing := γ.continuous

end TangleGeneral.Higher.Graph
