import Canon.TangleGeneral.Values.Proofs.Hemispheres.HalfFraming
import Canon.TangleGeneral.Values.Proofs.Hemispheres.Sphere

/-!
# The windows which split the boundary sphere

Where the boxes keep off a pole the labels of the sphere avoid that pole.  Windows around `-1` and
`1` in every direction and one more around `0` in the last place the sphere.

## Main definitions

* `TangleGeneral.Values.northPole`, `southPole`: the two poles.
* `TangleGeneral.Values.splitSphere`: the split sphere.

## Main results

* `TangleGeneral.Values.mem_offPole_northPole`, `mem_offPole_southPole`: boxes keep off the poles.
-/

open CategoryTheory Opposite Simplicial Metric HigherBord HigherTangle

noncomputable section

namespace TangleGeneral.Values

variable {c m l : ℕ}

/-- The upper pole. -/
def northPole (m : ℕ) : RadiusSphere m :=
  ⟨EuclideanSpace.single (Fin.last m) 1, by simp⟩

/-- The lower pole. -/
def southPole (m : ℕ) : RadiusSphere m :=
  ⟨-EuclideanSpace.single (Fin.last m) 1, by simp⟩

/-- Without the upper pole the sphere keeps its first unit vector, in positive dimension. -/
theorem centre_mem_offPole_southPole (hm : 0 < m) : centre m ∈ offPole m (southPole m) :=
  fun h => by
  have := congrArg (fun u => u (Fin.last m)) h
  simp [centre, southPole, Fin.ext_iff, hm.ne'] at this

variable {K : Fin (c + 1 + m) → ℕ} {I : ∀ i, IntSimplex (K i) l}

/-- Boxes above minus one half keep off the lower pole. -/
theorem mem_offPole_northPole {hI : IsPlacedSphere I}
    (h : ∀ s, -(1 / 2) < (I (sphereAxis c (Fin.last m))).a 0 s)
    (q : Labels.points (sphereEquation I hI).carrier) :
    (⟨sphereDirection q.1.1, sphereDirection_mem (I := I) q.2⟩ : RadiusSphere m) ∈
      offPole m (northPole m) :=
  sphereDirection_ne_neg_single ((h q.1.2).trans (q.2.2.2 (sphereAxis c (Fin.last m))).1)

/-- Boxes below one half keep off the upper pole. -/
theorem mem_offPole_southPole {hI : IsPlacedSphere I}
    (h : ∀ s, (I (sphereAxis c (Fin.last m))).b (Fin.last _) s < 1 / 2)
    (q : Labels.points (sphereEquation I hI).carrier) :
    (⟨sphereDirection q.1.1, sphereDirection_mem (I := I) q.2⟩ : RadiusSphere m) ∈
      offPole m (southPole m) := fun e =>
  sphereDirection_ne_single ((q.2.2.2 (sphereAxis c (Fin.last m))).2.trans (h q.1.2))
    (e.trans (neg_neg _))

/-- The numbers of windows less one: two in the last direction, else one. -/
def splitCount (c m : ℕ) (i : Fin (c + 1 + m)) : ℕ :=
  if (i : ℕ) = c + m then 2 else 1

/-- The middle of a window. -/
def splitMark (c m : ℕ) (i : Fin (c + 1 + m)) (j : Fin (splitCount c m i + 1)) : ℝ :=
  2 * (j : ℕ) / splitCount c m i - 1

/-- The middles increase. -/
theorem splitMark_mono (i : Fin (c + 1 + m)) {j j' : Fin (splitCount c m i + 1)} (h : j ≤ j') :
    splitMark c m i j ≤ splitMark c m i j' := by
  unfold splitMark
  gcongr
  exact_mod_cast h

/-- **The windows which split the sphere.** -/
def splitIntervals (c m l : ℕ) (i : Fin (c + 1 + m)) : IntSimplex (splitCount c m i) l where
  a j _ := splitMark c m i j - 1 / 4
  b j _ := splitMark c m i j + 1 / 4
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt _ _ := by linarith
  a_mono j j' h _ := by linarith [splitMark_mono i h]
  b_mono j j' h _ := by linarith [splitMark_mono i h]

/-- They place the sphere. -/
theorem isPlacedSphere_splitIntervals : IsPlacedSphere (splitIntervals c m l) := by
  intro i t s
  simp only [splitIntervals, splitMark]
  have hK := t.is_lt
  by_cases h : (i : ℕ) = c + m
  · have e : splitCount c m i = 2 := if_pos h
    obtain h' | h' | h' : (t : ℕ) = 0 ∨ (t : ℕ) = 1 ∨ (t : ℕ) = 2 := by omega
    all_goals norm_num [e, h', h]
  · have e : splitCount c m i = 1 := if_neg h
    obtain h' | h' : (t : ℕ) = 0 ∨ (t : ℕ) = 1 := by omega
    all_goals norm_num [e, h', h]

/-- **The split sphere.** -/
def splitSphere (c m l : ℕ) :
    Labels.LabelledSimplex (Labels.pathStart (spherePlane c m)) (splitCount c m) l :=
  sphereSimplex _ isPlacedSphere_splitIntervals

/-- The count in the last direction. -/
theorem splitCount_sphereAxis_last : splitCount c m (sphereAxis c (Fin.last m)) = 2 :=
  if_pos (by simp [sphereAxis])

end TangleGeneral.Values
