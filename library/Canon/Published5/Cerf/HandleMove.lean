/-
Handle slides and births of cancelling pairs of handles, as moves of attaching links.
-/
import Canon.Kirby.BandSum
import Canon.Published5.Cerf.BirthModel
import Canon.Published5.Cerf.Parallel

/-!
# Handle slides and births of cancelling pairs

The attaching link of a handle decomposition of a four-manifold changes in three ways when the
decomposition does: a 2-handle slides over another one, or a pair of cancelling handles is born, of
the indices two and three or of the indices one and two.

## Main definitions

* `Published5.Cerf.AttachingLink.IsSlideAlong`, `Published5.Cerf.AttachingLink.IsSlide`: slides of
  2-handles.
* `Published5.Cerf.AttachingLink.IsBirthTwoThree`: births of a 2-handle and a 3-handle.
* `Published5.Cerf.AttachingLink.IsBirthOneTwo`: births of a 1-handle and a 2-handle.
-/

open Manifold Metric Set
open scoped Manifold ContDiff

namespace Published5.Cerf

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

namespace AttachingLink

/-- The attaching link `L'` arises from the attaching link `L` by **sliding** the 2-handle `i` over
the 2-handle `j` along the thickened square `b`, the components being matched by `e`.  The map `b`
embeds the cube `[0, 1]³` in the level.  For each `u` of `[0, 1]` its slice `b (u, ·)` is a band
from the parallel of the component `i` at the distance `u` to the parallel of the component `j` at
the distance `(2 + u) / 3`, and the parallel of the new component at the distance `u` is their band
sum.  So the component `i` is replaced by its band sum with a parallel copy of `j` that follows the
framing of `j`, and the framings of the two are joined along the band.

See more: gompf-scharlemann-thompson-property-2r p.3
See more: lyubashenko-invariants-mcg p.52
Convention: the other solid tori are kept but may become thinner, which makes room for the new one; components have no direction, so the slide may add or subtract. -/
structure IsSlideAlong (L L' : AttachingLink M) (e : Fin L.numTubes ≃ Fin L'.numTubes)
    (i j : Fin L.numTubes) (b : ℝ × ℝ × ℝ → M) : Prop where
  /-- The two handles are different. -/
  ne : i ≠ j
  /-- The level stays. -/
  cut_eq : L'.cut = L.cut
  /-- The other solid tori stay or become thinner. -/
  tube_eq (k : Fin L.numTubes) (hk : k ≠ i) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
    ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → L'.tube (e k) (t, w) = L.tube k (t, r * w)
  /-- The thickened square is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) ∞ b
  /-- It is embedded. -/
  injOn : InjOn b (Icc 0 1)
  /-- It is immersed. -/
  mfderiv_injective : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 4) b p)
  /-- It lies in the level. -/
  cut_apply : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, L.cut (b p) = 0
  /-- It stays away from the other components, also from the component `j`. -/
  apply_ne_tube : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ k, k ≠ i → ∀ (t : ℝ) (w : ℂ), ‖w‖ < 2 / 3 →
    b p ≠ L.tube k (t, w)
  /-- It meets the parallels of the component `i` in its side `s = 0` alone. -/
  left : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ t : ℝ, ∀ u ∈ Icc (0 : ℝ) 1,
    b p = L.tube i (t, u) → p.2.1 = 0
  /-- It meets the parallels of the component `j` in its side `s = 1` alone. -/
  right : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ t : ℝ, ∀ u ∈ Icc (0 : ℝ) 1,
    b p = L.tube j (t, u) → p.2.1 = 1
  /-- The parallels of the new component are the band sums along the slices. -/
  isBandSum (u : ℝ) (w w' : closedBall (0 : ℂ) 1) (hu : 0 ≤ u) (hw : (w : ℂ) = u)
    (hw' : (w' : ℂ) = (2 + u) / 3) :
    Kirby.IsBandSum (fun p => b (u, p)) (L.parallel i w) (L.parallel j w') (L'.parallel (e i) w)

/-- The attaching link `L'` arises from the attaching link `L` by a **handle slide**: one of the
2-handles slides over another one, along some thickened square in the level.

See more: gompf-scharlemann-thompson-property-2r p.3 -/
def IsSlide (L L' : AttachingLink M) : Prop :=
  ∃ (e : Fin L.numTubes ≃ Fin L'.numTubes) (i j : Fin L.numTubes) (b : ℝ × ℝ × ℝ → M),
    L.IsSlideAlong L' e i j b

/-- The attaching link `L'` arises from the attaching link `L` by the **birth of a cancelling pair
of a 2-handle and a 3-handle**: the level and the solid tori are kept, and one solid torus is added,
which is split off, unknotted and trivially framed.  That is, the core of the new solid torus is the
boundary of a disc embedded in the level, which the kept solid tori do not meet, and the disc
contains the parallels of the core at the distances `u` of `[0, 1]`.

See more: barenz-barrett-dichromatic-state-sum p.29
See more: piergallini-bobtcheva-four-dimensional-2 p.27
Convention: the pair is born in a ball of the level that the other 2-handles do not meet. The disc is the image of the closed unit disc of `ℂ` under a smooth map `d : ℂ → M`. The 3-handle is attached later on and is not part of an attaching link. -/
def IsBirthTwoThree (L L' : AttachingLink M) : Prop :=
  L'.cut = L.cut ∧ ∃ (e : Option (Fin L.numTubes) ≃ Fin L'.numTubes) (d : ℂ → M),
    (∀ (k : Fin L.numTubes) (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      L'.tube (e (some k)) (t, w) = L.tube k (t, w)) ∧
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 4) ∞ d ∧ InjOn d (closedBall 0 1) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 4) d z)) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, L.cut (d z) = 0 ∧
      ∀ (k : Fin L.numTubes) (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → d z ≠ L.tube k (t, w)) ∧
    (∀ t : ℝ, L'.tube (e none) (t, 0) = d (Complex.exp (t * Complex.I))) ∧
    ∀ t : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, L'.tube (e none) (t, u) ∈ d '' closedBall 0 1

/-- The attaching link `L'` arises from the attaching link `L` by the **birth of a cancelling pair
of a 1-handle and a 2-handle**.  The function changes from `L.cut` to `L'.cut` through a family
`f s`, its parameter falling from `η` to `-η`, which is constant outside a ball of a chart `c` that
the solid tori of `L` do not meet.  In a smaller ball `f s` is `birthModel s`, and the rest of the
ball contains no critical points, so that at `s = 0` two critical points are born in the centre and
nothing else happens.  The solid tori of `L` are kept and one is added, in the smaller ball: in the
coordinates it runs about the oval `x₁² = x₀³ - η x₀`, `x₂ = x₃ = 0`, in which the descending disc
of the critical point of index two meets the new level, and it is framed by the directions of `x₂`
and `x₃`.

See more: bbrp-algebraic-presentation-4 p.35
See more: juhasz-tqft-via-surgery p.23
Convention: the pair is born in the normal form of Cerf theory, at the level, which separates the two critical points afterwards, and the 2-handle has the framing that the function gives; isotopies of attaching links are moves of their own. `δ` is the width of the new solid torus. -/
def IsBirthOneTwo (L L' : AttachingLink M) : Prop :=
  ∃ (e : Option (Fin L.numTubes) ≃ Fin L'.numTubes)
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))) (r R η δ : ℝ) (f : ℝ → M → ℝ),
    c ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M ∧ r < R ∧ closedBall 0 R ⊆ c.target ∧ 0 < η ∧ 0 < δ ∧
    (∀ (k : Fin L.numTubes) (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      L'.tube (e (some k)) (t, w) = L.tube k (t, w) ∧
      L.tube k (t, w) ∉ c.symm '' closedBall 0 R) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => f p.1 p.2) ∧
    f η = L.cut ∧ f (-η) = L'.cut ∧
    (∀ s ∈ Icc (-η) η, ∀ x ∉ c.symm '' closedBall 0 R, f s x = L.cut x) ∧
    (∀ s ∈ Icc (-η) η, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) r,
      f s (c.symm x) = birthModel s x) ∧
    (∀ s ∈ Icc (-η) η, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) R,
      IsCriticalPoint (𝓡 4) (f s) (c.symm x) → ‖x‖ ≤ r) ∧
    ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → ∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin 4)) r,
      L'.tube (e none) (t, w) = c.symm x ∧ x 2 = δ * w.re ∧ x 3 = δ * w.im

end AttachingLink

end Published5.Cerf
