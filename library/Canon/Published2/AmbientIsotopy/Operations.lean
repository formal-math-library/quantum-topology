/-
Operations on ambient isotopies.
-/
import Canon.Published2.AmbientIsotopy.Basic

/-!
# Operations on ambient isotopies

## Main definitions

All names are in the namespace `Published2.AmbientIsotopy`.

* `refl I M`: the constant isotopy.
* `symm F`: the isotopy made of the inverses of the stages.
* `trans F G`: the composite at each time, first `F` and then `G`.
* `reparam F θ`: the isotopy `F` run at the time `θ t`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.AmbientIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The constant ambient isotopy, at which no point moves.

Original citation: Hirsch, Differential Topology.
See more: Elhamdadi, Hajij, Istvan, Framed knots, arXiv:1910.10257 -/
def refl (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    AmbientIsotopy I M where
  track := Diffeomorph.refl _ _ _
  fst_track _ := rfl
  track_zero _ := rfl

/-- The inverse of an ambient isotopy: at the time `t` it is the inverse of `F t`.

Original citation: Hirsch, Differential Topology.
See more: Elhamdadi, Hajij, Istvan, Framed knots, arXiv:1910.10257 -/
def symm (F : AmbientIsotopy I M) : AmbientIsotopy I M where
  track := F.track.symm
  fst_track := F.fst_track_symm
  track_zero x := by rw [← F.track_zero x, F.track.symm_apply_apply, F.track_zero]

/-- The composite of two ambient isotopies, time by time: at the time `t` it is `F t` followed by
`G t`.

Original citation: Hirsch, Differential Topology.
See more: Elhamdadi, Hajij, Istvan, Framed knots, arXiv:1910.10257 -/
def trans (F G : AmbientIsotopy I M) : AmbientIsotopy I M where
  track := F.track.trans G.track
  fst_track p := (G.fst_track _).trans (F.fst_track p)
  track_zero x := (congrArg G.track (F.track_zero x)).trans (G.track_zero x)

/-- The ambient isotopy `t ↦ F (θ t)` given by a smooth change of time `θ` that fixes `0`.

Original citation: Hirsch, Differential Topology.
See more: Elhamdadi, Hajij, Istvan, Framed knots, arXiv:1910.10257 -/
def reparam (F : AmbientIsotopy I M) (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (h0 : θ 0 = 0) :
    AmbientIsotopy I M where
  track :=
    { toFun := fun p => (p.1, F.stage (θ p.1) p.2)
      invFun := fun p => (p.1, (F.stage (θ p.1)).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.comp (F.track.contMDiff.comp
        ((hθ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)))
      contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.comp (F.track.symm.contMDiff.comp
        ((hθ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))) }
  fst_track _ := rfl
  track_zero x := by
    change (0, (F.track (θ 0, x)).2) = (0, x)
    rw [h0, F.track_zero]

end Published2.AmbientIsotopy
