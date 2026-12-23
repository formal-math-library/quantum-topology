/-
Tests for the homeomorphisms induced by isomorphisms of graphs and of fat graphs.
-/
import Canon.Lemmas.Links2.Graph.Examples
import Canon.Lemmas.Links2.Graph.Reparametrise
import Canon.Lemmas.Links2.GraphHomology.Examples
import Canon.Published2.GraphRealization.Homeomorph

/-!
# Tests for the homeomorphisms induced by isomorphisms of graphs and of fat graphs

* The homeomorphism runs along the image of an edge as along the edge, and determines the
  isomorphism.
* The isomorphism that turns round the edge of a segment induces the reflection in its midpoint.
* The isomorphism that turns round a loop on the sphere exchanges the two sides of the loop.
-/

namespace Published2.Graph.HomeomorphSanity

open unitInterval NNReal

variable {V L W K : Type}

section Graph

open Realization

variable {Γ : LinkGraph V L} {Δ : LinkGraph W K} (φ : Iso Γ Δ)

/-- Vertices go to vertices. -/
theorem homeomorph_vertex (v : V) : φ.homeomorph (vertex Γ v) = vertex Δ (φ.onVertex v) := rfl

/-- Points of edges go to points of edges at the same time. -/
theorem homeomorph_edgePoint (e : L) (t : I) :
    φ.homeomorph (edgePoint Γ e t) = edgePoint Δ (φ.onEdge e) t := rfl

/-- The inverse isomorphism induces the inverse homeomorphism. -/
theorem homeomorph_symm : φ.symm.homeomorph = φ.homeomorph.symm := rfl

/-- It does not matter at which speed the edges are run through. -/
theorem homeomorph_reparametrise (s : I ≃ₜ I) (h : s 0 = 0) (hs : ∀ t, s (σ t) = σ (s t))
    (x : Realization Γ) :
    φ.homeomorph (reparametrise Γ s h hs x) = reparametrise Δ s h hs (φ.homeomorph x) := by
  rcases exists_eq x with ⟨v, rfl⟩ | ⟨e, t, rfl⟩ <;> rfl

/-- The homeomorphism determines the isomorphism. -/
theorem homeomorph_injective : Function.Injective (Iso.homeomorph (Γ := Γ) (Δ := Δ)) := by
  intro φ ψ h
  have h1 : φ.onVertex = ψ.onVertex := Equiv.ext fun v =>
    vertex_injective (DFunLike.congr_fun h (vertex Γ v))
  have h2 : φ.onEdge = ψ.onEdge := Equiv.ext fun e => by
    let t : I := ⟨1 / 4, by norm_num, by norm_num⟩
    have ht : ∀ s : I, (s : ℝ) ≠ 1 / 4 → t ≠ s := fun s hs h => hs (congrArg Subtype.val h).symm
    rcases (edgePoint_eq_edgePoint_iff (ht 0 (by norm_num)) (ht 1 (by norm_num))).1
      (DFunLike.congr_fun h (edgePoint Γ e t)) with ⟨h, -⟩ | ⟨-, h⟩
    · exact h.symm
    · exact absurd h (ht _ (by norm_num [t]))
  cases φ
  cases ψ
  congr

/-- The isomorphism that turns round the edge of a segment. -/
def turn : Iso segment segment :=
  ⟨Equiv.swap true false, Equiv.swap true false, by decide, by decide⟩

/-- Example. It induces the reflection in the midpoint. -/
theorem homeomorph_turn (t : I) :
    turn.homeomorph (edgePoint segment true t) = edgePoint segment true (σ t) := by
  have h := edgePoint_reverse (Γ := segment) true (σ t)
  rw [symm_symm] at h
  exact h

end Graph

section FatGraph

open Published2.FatGraph GraphHomology Thickening

variable {Γ : FatGraph V L} {Δ : FatGraph W K} (φ : FatGraph.Iso Γ Δ)

/-- The homeomorphism of the surfaces extends the one of the spines. -/
theorem thickeningHomeomorph_spine (x : Realization Γ.toLinkGraph) :
    φ.thickeningHomeomorph (spine Γ x) = spine Δ (φ.toIso.homeomorph x) := rfl

/-- Points of strips go to the points of strips with the same coordinates. -/
theorem thickeningHomeomorph_strip (e : L) (t : I) (y : ℝ≥0) :
    φ.thickeningHomeomorph (strip Γ e t y) = strip Δ (φ.onEdge e) t y := rfl

/-- Points of planes go to the points of planes with the same coordinate. -/
theorem thickeningHomeomorph_plane (v : {v : V // ∀ e, Γ.target e ≠ v}) (z : ℂ) :
    ∃ h, φ.thickeningHomeomorph (plane Γ v z) = plane Δ ⟨φ.onVertex v, h⟩ z := ⟨_, rfl⟩

/-- The inverse isomorphism induces the inverse homeomorphism. -/
theorem thickeningHomeomorph_symm :
    φ.symm.thickeningHomeomorph = φ.thickeningHomeomorph.symm := rfl

/-- The isomorphism that turns round a loop on the sphere. -/
def turnLoop : FatGraph.Iso sphereLoop sphereLoop :=
  ⟨⟨Equiv.refl _, Equiv.swap true false, by decide, by decide⟩, by decide⟩

/-- Example. It exchanges the two sides of the loop. -/
theorem thickeningHomeomorph_turnLoop (e : Bool) (t : I) (y : ℝ≥0) :
    turnLoop.thickeningHomeomorph (strip sphereLoop e t y) = strip sphereLoop (!e) t y := by
  cases e <;> rfl

end FatGraph

end Published2.Graph.HomeomorphSanity
