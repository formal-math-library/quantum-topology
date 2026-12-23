/-
Handle slides of framed links given by embedded solid tori.
-/
import Canon.Published2.BandSum
import Canon.Published2.LevelDiagram.FramedLink

/-!
# Handle slides of framed links given by embedded solid tori

When one 2-handle of a four-manifold is slid over another one, its attaching circle is replaced by
its band sum with a parallel copy of the other attaching circle, the copy to which the framing
points.  The new circle is framed as a band sum of framed circles, and nothing else changes.

## Main definitions

* `Published2.LevelDiagram.IsSlideAlong I Y i j b T T'`: the framed link `T'` arises from `T` by
  sliding the circle `i` over the circle `j` along the band `b`.
* `Published2.LevelDiagram.IsSlide I Y T T'`: one circle is slid over another one, and the circles
  may be renumbered.
-/

open scoped Manifold ContDiff

namespace Published2.LevelDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {m n : ℕ}

/-- The framing that a solid torus gives to its parallel through the point `w` of the disc: the
velocities at the points `T (t, w)` in the direction of the real axis of the disc. -/
noncomputable def parallelFraming (T : ℝ × ℂ → M) (w : ℂ) (t : ℝ) : TangentBundle I M :=
  tangentMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) I T ⟨(t, w), (0, 1)⟩

variable [IsManifold I ∞ M]

/-- The framed link `T'` in the subset `Y` of a manifold arises from the framed link `T` by
**sliding the circle `i` over the circle `j`** along the band `b`. The new `i`-th circle is the
band sum of the old one with the parallel of the `j`-th circle to which the framing points, all
three with their framings. The band lies in `Y`; it misses the other circles, and it does not come
between the `j`-th circle and its parallel. The other circles are kept with their framings.

See more: gompf-scharlemann-thompson-property-2r p.3
Convention: the framed circles are the cores `T k (t, 0)` of embedded solid tori, framed towards `T k (t, 1)`; the solid tori around the kept circles may change; the band may have either direction, so handle addition and handle subtraction are both slides; the source's three-manifold is the subset `Y`. -/
structure IsSlideAlong (Y : Set M) (i j : Fin n) (b : ℝ × ℝ → M) (T T' : Fin n → ℝ × ℂ → M) :
    Prop where
  /-- The given solid tori form a framed link. -/
  isFramedLink_left : IsFramedLink I Y T
  /-- The new solid tori form a framed link. -/
  isFramedLink_right : IsFramedLink I Y T'
  /-- The other framed circles are kept. -/
  parallelFraming_eq : ∀ k ≠ i, parallelFraming I (T' k) 0 = parallelFraming I (T k) 0
  /-- The band lies in the subset. -/
  mem : ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, b p ∈ Y
  /-- The band misses the other circles. -/
  ne : ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, ∀ k ≠ i, ∀ t, b p ≠ T k (t, 0)
  /-- The band stays outside the solid torus between the `j`-th circle and its parallels. -/
  ne_of_norm_lt_one : ∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, ∀ t w, ‖w‖ < 1 → b p ≠ T j (t, w)
  /-- The new circle is the framed band sum of the old one and of the parallel. -/
  exists_isFramedBandSum : ∃ K₁ K₂ K : Knot.Link I M 1,
    BandSum.IsFramedBandSum b K₁ (parallelFraming I (T i) 0) K₂ (parallelFraming I (T j) 1) K
      (parallelFraming I (T' i) 0)

/-- The framed link `T'` in `Y` arises from the framed link `T` by a **handle slide**: some circle
is slid over another one along some band, and the circles may be renumbered.

See more: gompf-scharlemann-thompson-property-2r p.3
Convention: framed links are given by embedded solid tori in the subset `Y` of a manifold; `e k` is the new number of the circle `k`. -/
def IsSlide (Y : Set M) (T : Fin m → ℝ × ℂ → M) (T' : Fin n → ℝ × ℂ → M) : Prop :=
  ∃ (e : Fin m ≃ Fin n) (i j : Fin m) (b : ℝ × ℝ → M),
    IsSlideAlong I Y i j b T fun k => T' (e k)

end Published2.LevelDiagram
