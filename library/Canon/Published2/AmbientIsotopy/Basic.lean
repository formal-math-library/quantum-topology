/-
Ambient isotopies of a manifold.
-/
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Ambient isotopies

An ambient isotopy, or diffeotopy, of a manifold `M` is a smooth family of diffeomorphisms `F t` of
`M` that starts at the identity.  It is recorded by its track, the diffeomorphism
`(t, x) ↦ (t, F t x)` of `ℝ × M`.

## Main definitions

* `Published2.AmbientIsotopy I M`: the ambient isotopies of `M`.
* `Published2.AmbientIsotopy.stage`: the diffeomorphism of `M` at a given time.
* `Published2.AmbientIsotopy.support`: the closure of the set of the points that move.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- An *ambient isotopy* (diffeotopy) of a manifold `M`: a family of diffeomorphisms `F t` of `M`,
one for each time `t`, that depends smoothly on the time and is the identity at time `0`.  It is
given by its track `(t, x) ↦ (t, F t x)`, a diffeomorphism of `ℝ × M` that preserves the time.

See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Section 7.1; Ananthakrishna,
Conway, Ergen, Kosanović, Kremer, Nonino, Powell, Ray, Ruppik, Topological manifolds, Definition 8.9
Convention: the time runs over the whole real line, not only from 0 to 1, and comes first. -/
@[ext]
structure AmbientIsotopy (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] where
  /-- The track of the isotopy. -/
  track : (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M)
  /-- The track preserves the time. -/
  fst_track : ∀ p, (track p).1 = p.1
  /-- The isotopy starts at the identity. -/
  track_zero : ∀ x, track (0, x) = (0, x)

namespace AmbientIsotopy

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The inverse of the track preserves the time as well. -/
theorem fst_track_symm (F : AmbientIsotopy I M) (p : ℝ × M) : (F.track.symm p).1 = p.1 := by
  rw [← F.fst_track, F.track.apply_symm_apply]

/-- The diffeomorphism `F t` of `M` that an ambient isotopy `F` gives at the time `t`.

See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Section 7.1; Ananthakrishna,
Conway, Ergen, Kosanović, Kremer, Nonino, Powell, Ray, Ruppik, Topological manifolds, Definition
8.9 -/
def stage (F : AmbientIsotopy I M) (t : ℝ) : M ≃ₘ⟮I, I⟯ M where
  toFun x := (F.track (t, x)).2
  invFun x := (F.track.symm (t, x)).2
  left_inv x := by
    have h : (t, (F.track (t, x)).2) = F.track (t, x) := Prod.ext (F.fst_track (t, x)).symm rfl
    simp only [h, F.track.symm_apply_apply]
  right_inv x := by
    have h : (t, (F.track.symm (t, x)).2) = F.track.symm (t, x) :=
      Prod.ext (F.fst_track_symm (t, x)).symm rfl
    simp only [h, F.track.apply_symm_apply]
  contMDiff_toFun :=
    contMDiff_snd.comp (F.track.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  contMDiff_invFun :=
    contMDiff_snd.comp (F.track.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))

/-- The track takes the point `x` at time `t` to `F t x` at time `t`. -/
theorem track_apply (F : AmbientIsotopy I M) (t : ℝ) (x : M) :
    F.track (t, x) = (t, F.stage t x) :=
  Prod.ext (F.fst_track _) rfl

/-- The support of an ambient isotopy: the closure of the set of the points that it moves at some
time.

See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Section 7.1; Ananthakrishna,
Conway, Ergen, Kosanović, Kremer, Nonino, Powell, Ray, Ruppik, Topological manifolds, Definition
8.9 -/
def support (F : AmbientIsotopy I M) : Set M :=
  closure {x | ∃ t, F.stage t x ≠ x}

end AmbientIsotopy

end Published2
