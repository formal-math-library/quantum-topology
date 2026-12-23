import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.BandWithin

/-!
# Pieces of a tangle

A tangle cut at finitely many interior points is a finite family of loops and of paths of framed
points, some ends of the paths being glued in pairs: near such an end the two paths continue each
other. The free ends lie over the boundary of the surface as the ends of a tangle do.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable (F : Type*) [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- Loops, paths on intervals from `0` and a pairing of some ends of the paths. An end is a path
with a sign, `false` for its start and `true` for its finish. -/
structure Pieces (κ ι : Type) where
  /-- The loops. -/
  loop : κ → ℝ → FramedPoint F
  /-- The paths. -/
  piece : ι → ℝ → FramedPoint F
  /-- The length of the interval of each path. -/
  len : ι → ℝ
  /-- The ends that are glued. -/
  glued : Finset (ι × Bool)
  /-- The end to which a glued end is glued. -/
  partner : ι × Bool → ι × Bool

variable {F}

namespace Pieces

variable {κ ι : Type} (P : Pieces F κ ι)

/-- The time of an end on its path. -/
def endPar (e : ι × Bool) : ℝ := cond e.2 (P.len e.1) 0

/-- The framed point at an end. -/
def endPt (e : ι × Bool) : FramedPoint F := P.piece e.1 (P.endPar e)

/-- The path read outwards through one of its ends, which is at time `0`. -/
def outward (e : ι × Bool) (τ : ℝ) : FramedPoint F :=
  P.piece e.1 (cond e.2 (P.len e.1 + τ) (-τ))

/-- All framed points of the loops and paths. -/
def support : Set (FramedPoint F) :=
  (⋃ k, range (P.loop k)) ∪ ⋃ i, P.piece i '' Icc 0 (P.len i)

/-- The framed points at the ends that are not glued. -/
def freePoints : Set (FramedPoint F) := P.endPt '' {e | e ∉ P.glued}

/-- The conditions under which the pieces make up a tangle. -/
structure IsValid : Prop where
  len_pos : ∀ i, 0 < P.len i
  partner_mem : ∀ e ∈ P.glued, P.partner e ∈ P.glued
  partner_partner : ∀ e ∈ P.glued, P.partner (P.partner e) = e
  partner_ne : ∀ e ∈ P.glued, P.partner e ≠ e
  loop_band : ∀ k t, IsBandWithinAt (P.loop k) univ t
  loop_periodic : ∀ k, Function.Periodic (P.loop k) 1
  loop_injective : ∀ k l s t, (P.loop k s).proj = (P.loop l t).proj →
    k = l ∧ ∃ z : ℤ, t = s + z
  loop_height : ∀ k t, (P.loop k t).height ∈ Ioo (0 : ℝ) 1
  loop_interior : ∀ k t, (𝓡∂ 2).IsInteriorPoint (P.loop k t).proj.1
  band : ∀ i, ∀ t ∈ Icc 0 (P.len i), IsBandWithinAt (P.piece i) (Icc 0 (P.len i)) t
  band_glued : ∀ e ∈ P.glued, IsBandWithinAt (P.piece e.1) univ (P.endPar e)
  germ : ∀ e ∈ P.glued, P.outward e =ᶠ[𝓝 0] fun τ => P.outward (P.partner e) (-τ)
  height : ∀ i, ∀ t ∈ Icc 0 (P.len i), (P.piece i t).height ∈ Ioo (0 : ℝ) 1
  interior : ∀ i, ∀ t ∈ Icc 0 (P.len i),
    (∀ b, (i, b) ∉ P.glued → t ≠ P.endPar (i, b)) → (𝓡∂ 2).IsInteriorPoint (P.piece i t).proj.1
  free_boundary : ∀ e ∉ P.glued, (𝓡∂ 2).IsBoundaryPoint (P.endPt e).proj.1
  free_transverse : ∀ e ∉ P.glued, ∀ v : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ,
    HasMFDerivWithinAt 𝓘(ℝ) thickeningModel (fun u => (P.piece e.1 u).proj)
      (Icc 0 (P.len e.1)) (P.endPar e) v → (v 1).1 0 ≠ 0
  free_vertical : ∀ e ∉ P.glued, ∃ c > (0 : ℝ), (P.endPt e).vector = (0, c)
  free_heights : ∀ e ∉ P.glued, ∀ e' ∉ P.glued, e ≠ e' →
    SameBoundaryEdge (P.endPt e).proj.1 (P.endPt e').proj.1 →
      (P.endPt e).height ≠ (P.endPt e').height
  injective : ∀ i j, ∀ s ∈ Icc 0 (P.len i), ∀ t ∈ Icc 0 (P.len j),
    (P.piece i s).proj = (P.piece j t).proj → (i = j ∧ s = t) ∨
      ∃ e ∈ P.glued, e.1 = i ∧ P.endPar e = s ∧ (P.partner e).1 = j ∧
        P.endPar (P.partner e) = t
  disjoint : ∀ k i s, ∀ t ∈ Icc 0 (P.len i), (P.loop k s).proj ≠ (P.piece i t).proj

variable {P}

/-- The time of an end is in the interval of its path. -/
lemma IsValid.endPar_mem (h : P.IsValid) (e : ι × Bool) : P.endPar e ∈ Icc 0 (P.len e.1) := by
  have := (h.len_pos e.1).le
  obtain ⟨i, _ | _⟩ := e <;> simp_all [endPar]

/-- The two paths at a glued pair of ends meet. -/
lemma IsValid.endPt_partner (h : P.IsValid) {e : ι × Bool} (he : e ∈ P.glued) :
    P.endPt (P.partner e) = P.endPt e := by
  have := (h.germ e he).self_of_nhds
  obtain ⟨i, _ | _⟩ := e <;> generalize hp : P.partner _ = e' at this ⊢ <;>
    obtain ⟨j, _ | _⟩ := e' <;> simpa [outward, endPt, endPar] using this.symm

end Pieces

end Canon.Skein

end
