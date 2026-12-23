import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.AdmissibleStep
import Canon.Other.Proofs.Skein.Stated.LocalModel

/-!
# Elementary slices

Three pairs of tangles that agree outside a strip around the zero level of a band and are straight
in it except at one event: two strands of neighbouring heights make a half turn about each other and
back, one strand makes a full turn of its framing and back, or a finger crosses the line twice
against one that stops short of it. A value that takes the same on the two members of each pair is
slice invariant.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- A smooth bump of the levels: one at zero, zero from distance `w / 2` on. -/
def levelBump (w x : ℝ) : ℝ := 1 - Real.smoothTransition (4 * (x / w) ^ 2)

/-- The upright straight strands at the places `τ` over the levels in `Icc (-w) w`, in band
coordinates. -/
def straightPart {N : ℕ} (w : ℝ) (τ : Fin N → ℂ) : Set ((ℝ × ℂ) × (ℝ × ℂ)) :=
  {q | ∃ j, ∃ x ∈ Icc (-w) w, q = ((x, τ j), (0, Complex.I))}

/-- Two upright strands at `p ± ρ (-1 + i)` that turn about `p` by the angle `π ε` times the
bump. -/
def exchangePart (w ρ : ℝ) (p : ℂ) (ε : ℤˣ) : Set ((ℝ × ℂ) × (ℝ × ℂ)) :=
  {q | ∃ δ : ℤˣ, ∃ x ∈ Icc (-w) w, q = ((x, p + Complex.exp ((Real.pi * (ε : ℤ) *
    levelBump w x : ℝ) * Complex.I) * ((δ : ℤ) * ρ * (-1 + Complex.I))), (0, Complex.I))}

/-- One straight strand at `p` whose framing turns by the angle `2 π ε` times the bump. -/
def twistPart (w : ℝ) (p : ℂ) (ε : ℤˣ) : Set ((ℝ × ℂ) × (ℝ × ℂ)) :=
  {q | ∃ x ∈ Icc (-w) w, q = ((x, p),
    (0, Complex.exp ((2 * Real.pi * (ε : ℤ) * levelBump w x : ℝ) * Complex.I) * Complex.I))}

/-- An upright finger that turns back at the level `δ w l`, with its arms at `p ± ρ (1 - i)`
going to the side `δ`. -/
def fingerPart (w ρ : ℝ) (p : ℂ) (δ : ℤˣ) (l : ℝ) : Set ((ℝ × ℂ) × (ℝ × ℂ)) :=
  {q | ∃ s : ℝ, (δ : ℤ) * w * (l + s ^ 2 / 2) ∈ Icc (-w) w ∧
    q = (((δ : ℤ) * w * (l + s ^ 2 / 2),
      p + (4 * turnWidth (2 * s) * ρ : ℝ) * (1 - Complex.I)), (0, Complex.I))}

/-- The places of the other strands keep their heights out of the window of radius `2 ρ` at the
height of `p`, which lies in the unit interval, and differ in height among themselves. -/
structure IsWindow {N : ℕ} (ρ : ℝ) (p : ℂ) (τ : Fin N → ℂ) : Prop where
  radius_pos : 0 < ρ
  window_mem : Icc (p.im - 2 * ρ) (p.im + 2 * ρ) ⊆ Ioo (0 : ℝ) 1
  outside : ∀ j, (τ j).im ∉ Icc (p.im - 2 * ρ) (p.im + 2 * ρ)
  heights : Injective fun j => (τ j).im

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The tangles have the same signed ends and agree outside the strip of the levels in `Icc (-w) w`,
where their framed points have the band coordinates `S` and `S'`. -/
structure IsSlicePair (b : LevelBand F) (w : ℝ) (S S' : Set ((ℝ × ℂ) × (ℝ × ℂ)))
    (α β : StatedTangle F) : Prop where
  width_pos : 0 < w
  outside : {q ∈ α.support | q.proj.1 ∉ b.strip (-w) w} =
    {q ∈ β.support | q.proj.1 ∉ b.strip (-w) w}
  ends : α.statedEnds = β.statedEnds
  left : {q ∈ α.support | q.proj.1 ∈ b.strip (-w) w} = b.point '' S
  right : {q ∈ β.support | q.proj.1 ∈ b.strip (-w) w} = b.point '' S'

/-- The value takes the same on the members of the three elementary pairs at every band, both being
admissible at the zero levels. -/
structure IsSliceInvariant {ι : Type*} (b : ι → LevelBand F) {V : Type*}
    (v : StatedTangle F → V) : Prop where
  exchange : ∀ (e : ι) (α β : StatedTangle F) (w ρ : ℝ) (p : ℂ) (ε : ℤˣ) (N : ℕ) (τ : Fin N → ℂ),
    IsWindow ρ p τ → IsAdmissible b (fun _ => 0) α.strands →
    IsAdmissible b (fun _ => 0) β.strands →
    IsSlicePair (b e) w (straightPart w τ ∪ exchangePart w ρ p ε)
      (straightPart w τ ∪
        straightPart w ![p + ρ * (-1 + Complex.I), p - ρ * (-1 + Complex.I)]) α β →
    v α = v β
  twist : ∀ (e : ι) (α β : StatedTangle F) (w ρ : ℝ) (p : ℂ) (ε : ℤˣ) (N : ℕ) (τ : Fin N → ℂ),
    IsWindow ρ p τ → IsAdmissible b (fun _ => 0) α.strands →
    IsAdmissible b (fun _ => 0) β.strands →
    IsSlicePair (b e) w (straightPart w τ ∪ twistPart w p ε)
      (straightPart w τ ∪ straightPart w ![p]) α β →
    v α = v β
  finger : ∀ (e : ι) (α β : StatedTangle F) (w ρ : ℝ) (p : ℂ) (δ : ℤˣ) (N : ℕ) (τ : Fin N → ℂ),
    IsWindow ρ p τ → IsAdmissible b (fun _ => 0) α.strands →
    IsAdmissible b (fun _ => 0) β.strands →
    IsSlicePair (b e) w (straightPart w τ ∪ fingerPart w ρ p δ (-(1 / 2)))
      (straightPart w τ ∪ fingerPart w ρ p δ (1 / 2)) α β →
    v α = v β

end Canon.Skein
