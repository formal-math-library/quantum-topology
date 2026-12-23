/-
Tests for the stated corner arcs.
-/
import Canon.Published2.StatedSkein.CornerArc
import Canon.Lemmas.Links2.Skein.CornerArcStateSum
import Canon.Lemmas.Skein.ReducedStatedHom
import Canon.Skein.ReducedStated.Sanity

/-!
# Tests for stated corner arcs

* The bad arcs, whose classes are divided out in the reduced stated skein algebra, are the corner
  arcs with the state `-` on the edge that leaves the puncture and `+` on the edge that arrives.
* The half-plane without the origin: the arc around the origin with the states `μ` and `ν` is the
  corner arc at the origin with these states, and with no others.
* An isotopy carries corner arcs to corner arcs.
* The half-plane has no puncture at the origin, and a surface without boundary has no corner arc.
-/

namespace Published2.StatedSkein.CornerArcSanity

open Skein Set PuncturedHalfPlane
open scoped Manifold ContDiff

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) {ψ : EuclideanHalfSpace 2 → S} {μ ν : ℤˣ}
  {T : StatedSurfaceTangle I S}

omit [FiniteDimensional ℝ E] in
/-- **The bad arcs** are the corner arcs with the states `-` and `+`. -/
theorem isBadArc_iff : T.IsBadArc o ↔ ∃ ψ, IsCornerArc o ψ (-1) 1 T :=
  ⟨fun ⟨T₀, ⟨ψ, f, hψ, hf, h1, h2⟩, h⟩ => ⟨ψ, hψ, f, T₀, hf, h1, h2, h⟩,
    fun ⟨ψ, hψ, f, T₀, hf, h1, h2, h⟩ => ⟨T₀, ⟨ψ, f, hψ, hf, h1, h2⟩, h⟩⟩

omit [FiniteDimensional ℝ E] in
/-- A tangle isotopic to a corner arc is one. -/
theorem isCornerArc_iff_of_isotopicB {T' : StatedSurfaceTangle I S} (h : T.IsotopicB T') :
    IsCornerArc o ψ μ ν T ↔ IsCornerArc o ψ μ ν T' := by
  have e : (Quot.mk _ T : StatedTangle.Class I (I.boundary S) ℤˣ) = Quot.mk _ T' := Quot.sound h
  unfold IsCornerArc
  rw [e]

omit [FiniteDimensional ℝ E] in
/-- The state sums of a corner arc over a boundary edge: the edge that contains `ψ (0, -1)` and not
`ψ (0, 1)` has the state sum `μ`, and the edge that contains `ψ (0, 1)` and not `ψ (0, -1)` has the
state sum `ν`. -/
theorem stateSum_eq [T2Space S] (h : IsCornerArc o ψ μ ν T) {C : Set S}
    (hC : ∀ x ∈ I.boundary S, x ∈ C → connectedComponentIn (I.boundary S) x ⊆ C) :
    (ψ (bd (-1)) ∈ C → ψ (bd 1) ∉ C → T.stateSum C = μ) ∧
      (ψ (bd 1) ∈ C → ψ (bd (-1)) ∉ C → T.stateSum C = ν) := by
  obtain ⟨-, f, T₀, hf, -, he, hq⟩ := h
  have e : T₀.stateSum C = T.stateSum C := by
    have := congrFun (congrArg (StatedTangle.Class.stateDegree (fun _ : Unit => C) fun _ => hC) hq) ()
    exact this
  rw [← e]
  exact Published2.Links.Skein.stateSum_eq_of_ends hf.1.continuous he C

omit [FiniteDimensional ℝ E] in
/-- A surface without boundary has no corner arc. -/
theorem not_isCornerArc_of_boundary_eq_empty (hS : I.boundary S = ∅) : ¬ IsCornerArc o ψ μ ν T :=
  fun h => not_isOrientedCorner_of_boundary_eq_empty o hS ψ h.1

end General

/-- The origin of the half-plane is a point of its boundary and not a puncture: the arc around it is
a trivial arc and not a corner arc. -/
theorem not_isCornerArc_halfPlane (μ ν : ℤˣ) (T : StatedSurfaceTangle (𝓡∂ 2) (EuclideanHalfSpace 2)) :
    ¬ IsCornerArc halfPlaneOrientation id μ ν T :=
  fun h => ReducedStatedSanity.not_isOrientedCorner_id h.1

/-- **The half-plane without the origin.** The arc around the origin, with the state `μ` over
`(0, -1)` and the state `ν` over `(0, 1)`, is the corner arc at the origin with these states, and
with no others.  The boundary runs through `(0, 1)` to the origin and from there through
`(0, -1)`. -/
theorem isCornerArc_cornerTangle_iff (μ ν μ' ν' : ℤˣ) :
    IsCornerArc (halfPlaneOrientation.restrictOpens puncturedHalfPlane) incl μ' ν'
      (cornerTangle μ ν) ↔ μ' = μ ∧ ν' = ν := by
  constructor
  · rintro ⟨-, f, T₀, hf, -, he, hq⟩
    exact Published2.Links.Skein.eq_of_class_cornerTangle hf.1.continuous he hq
  · rintro ⟨rfl, rfl⟩
    exact ⟨ReducedStatedSanity.isOrientedCorner_incl, id, cornerTangle μ' ν',
      ⟨contDiff_id, fun h => by simp⟩, cornerTangle_bands μ' ν', cornerTangle_ends μ' ν', rfl⟩

end Published2.StatedSkein.CornerArcSanity
