/-
Families of ambient isotopies.
-/
import Canon.Published2.AmbientIsotopy.Basic

/-!
# Level-preserving ambient isotopies and families of ambient isotopies

An ambient isotopy of a manifold `N` preserves the levels of a map `h : N → B` when no point ever
leaves its level.  For the height `M × ℝ → ℝ` these are the horizontal ambient isotopies of `M × ℝ`.
For the projection `P × M → P` they are the smooth families of ambient isotopies of `M` with
parameters in the manifold `P`.

## Main definitions

* `Published2.AmbientIsotopy.PreservesLevels F h`: `F` preserves the levels of `h`.
* `Published2.AmbientIsotopyFamily J P I M`: smooth families of ambient isotopies of `M` with
  parameters in `P`; `F.member s` is the ambient isotopy at the parameter `s`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']

/-- An ambient isotopy `F` of `M` is *level preserving* for the map `h : M → B` if every point stays
on its level: `h (F t x) = h x`.  For the projection of `S × ℝ` to `ℝ` it is a *horizontal* ambient
isotopy.

See more: standard textbooks -/
def AmbientIsotopy.PreservesLevels {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (F : AmbientIsotopy I M) {B : Type*} (h : M → B) : Prop :=
  ∀ t x, h (F.stage t x) = h x

/-- A *smooth family of ambient isotopies* of the manifold `M` with parameters in the manifold `P`:
diffeomorphisms `F s t` of `M`, for `s` in `P` and real `t`, that depend smoothly on `s` and `t` and
are the identity at `t = 0`.  It is given as the ambient isotopy `(s, x) ↦ (s, F s t x)` of `P × M`.

See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297; Cannas da Silva, Symplectic
Geometry, arXiv:math/0505366 -/
structure AmbientIsotopyFamily (J : ModelWithCorners ℝ E' H') (P : Type*) [TopologicalSpace P]
    [ChartedSpace H' P] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] where
  /-- The ambient isotopy of `P × M`. -/
  total : AmbientIsotopy (J.prod I) (P × M)
  /-- It does not move the parameter. -/
  preservesLevels : total.PreservesLevels Prod.fst

namespace AmbientIsotopyFamily

variable {J : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The member of a smooth family of ambient isotopies at the parameter `s`.

See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297; Cannas da Silva, Symplectic
Geometry, arXiv:math/0505366 -/
def member (F : AmbientIsotopyFamily J P I M) (s : P) : AmbientIsotopy I M where
  track :=
    { toFun := fun p => (p.1, (F.total.track (p.1, s, p.2)).2.2)
      invFun := fun p => (p.1, (F.total.track.symm (p.1, s, p.2)).2.2)
      left_inv := fun p => by
        have h : (p.1, s, (F.total.track (p.1, s, p.2)).2.2) = F.total.track (p.1, s, p.2) :=
          Prod.ext (F.total.fst_track (p.1, s, p.2)).symm
            (Prod.ext (F.preservesLevels p.1 (s, p.2)).symm rfl)
        simp only [h, F.total.track.symm_apply_apply]
      right_inv := fun p => by
        have hs : (F.total.track.symm (p.1, s, p.2)).2.1 = s := by
          have := F.preservesLevels p.1 ((F.total.stage p.1).symm (s, p.2))
          rw [Diffeomorph.apply_symm_apply] at this
          exact this.symm
        have h : (p.1, s, (F.total.track.symm (p.1, s, p.2)).2.2) =
            F.total.track.symm (p.1, s, p.2) :=
          Prod.ext (F.total.fst_track_symm (p.1, s, p.2)).symm (Prod.ext hs.symm rfl)
        simp only [h, F.total.track.apply_symm_apply]
      contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_snd.comp (contMDiff_snd.comp
        (F.total.track.contMDiff.comp
          (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd)))))
      contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_snd.comp (contMDiff_snd.comp
        (F.total.track.symm.contMDiff.comp
          (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd))))) }
  fst_track _ := rfl
  track_zero x := by
    change ((0 : ℝ), (F.total.track (0, s, x)).2.2) = (0, x)
    rw [F.total.track_zero]

end AmbientIsotopyFamily

end Published2
