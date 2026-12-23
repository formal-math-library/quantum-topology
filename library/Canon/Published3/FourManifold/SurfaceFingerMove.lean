/-
Finger moves of immersed surfaces in a 4-manifold.
-/
import Canon.Published3.FourManifold.FingerMove

/-!
# Finger moves of immersed surfaces

A finger move changes immersed surfaces in a 4-manifold inside one chart.  There they are two
disjoint planes.  A finger of the first plane is pushed across the second one, which makes two new
double points, and everything else stays where it is.

## Main definition

* `Published3.FourManifold.IsFingerMove φ e f f'`: the surfaces `f' i` come from the surfaces `f i`
  by a finger move in the chart `e`.
-/

open Set Topology

namespace Published3.FourManifold

/-- The surfaces in the 4-manifold `M` that are given by the maps `f' i` come from those given by
the maps `f i` by a **finger move** in the chart `e`.  In the coordinates `(z, w)` of the chart the
surfaces `f i` are the plane `w = 0` and the plane `im z = 0`, `re w = 1`, each covered once.  The
point `(z, 0)` of the first plane is pushed to the point `(z, φ z)` of the graph of a finger
profile, and all other points of the surfaces stay.

Original citation: Freedman, Quinn, Topology of 4-manifolds.
See more: standard notion (Singh, Distances between surfaces in 4-manifolds, arXiv:1905.00763, Definition 2.3,
finger moves)
Convention: the surfaces are any maps, so immersed discs with self-intersections off the chart are allowed; for smooth surfaces take a smooth chart and profile; the guiding arc is `z = 0`, `0 ≤ w ≤ 1`. -/
structure IsFingerMove {ι : Type*} {S : ι → Type*} {M : Type*} [TopologicalSpace M] (φ : ℂ → ℝ)
    (e : ℂ × ℂ → M) (f f' : ∀ i, S i → M) : Prop where
  /-- The chart is an open embedding. -/
  isOpenEmbedding : IsOpenEmbedding e
  /-- The height of the finger is a finger profile. -/
  isFingerProfile : IsFingerProfile φ
  /-- In the chart the surfaces are two planes, each covered once. -/
  bijOn : BijOn (fun s : Σ i, S i => f s.1 s.2) {s | f s.1 s.2 ∈ range e}
    (e '' {q | q.2 = 0 ∨ q.1.im = 0 ∧ q.2.re = 1})
  /-- The first plane is pushed to the graph of the profile. -/
  apply_plane : ∀ i s z, f i s = e (z, 0) → f' i s = e (z, φ z)
  /-- Nothing else is moved. -/
  apply_of_ne : ∀ i s, (∀ z, f i s ≠ e (z, 0)) → f' i s = f i s

end Published3.FourManifold
