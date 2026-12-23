import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenStage
import Canon.TangleGeneral.Higher.Proofs.Birth.MoveOfCoordinates
import Canon.TangleGeneral.Higher.Proofs.Birth.MovedMarks
import Canon.TangleGeneral.Higher.Proofs.Birth.TriangularCut

/-!
# The flattening as an isotopy

Letting the magnification grow from nothing makes the flattening an isotopy of the positions,
which pulls back by `unflatten`.  With the profile between the outer levels it takes new boxes
inside the old ones into the old ones.

## Main definitions

* `TangleGeneral.Higher.flattenAmbient`: the isotopy.

## Main results

* `TangleGeneral.Higher.pullback_flattenAmbient`: it pulls back by `unflatten`.
* `TangleGeneral.Higher.flattenAmbient_spatial`: restriction along maps of vertices.
-/

open Set HigherBord HigherTangle Function
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Generation (AmbientMove positionCoords)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {d l : ℕ} {ax last : Fin d} {g : ℝ × (Fin (l + 1) → ℝ) → ℝ}
  {Λ : (Fin (l + 1) → ℝ) → ℝ}

/-- The profile at each stage. -/
def stageProfile (g : ℝ × (Fin (l + 1) → ℝ) → ℝ) (z : ℝ × ((Fin (l + 1) → ℝ) × ℝ)) : ℝ :=
  g (z.1, z.2.1)

/-- The magnification at each stage, none at the first. -/
def stageFactor (Λ : (Fin (l + 1) → ℝ) → ℝ) (w : (Fin (l + 1) → ℝ) × ℝ) : ℝ :=
  Real.smoothTransition w.2 * Λ w.1

/-- **The flattening as an isotopy.** -/
def flattenAmbient (hne : ax ≠ last) (hg : ContDiff ℝ ∞ g) (hΛ : ContDiff ℝ ∞ Λ)
    (h0 : ∀ w, 0 ≤ Λ w) : AmbientMove 0 d l :=
  AmbientMove.ofCoordinates (flattenMove ax last (stageProfile g) (stageFactor Λ))
    (unflattenMove ax last (stageProfile g) (stageFactor Λ))
    (contDiff_flattenMove (hg.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)))
      ((Real.smoothTransition.contDiff.comp contDiff_snd).mul (hΛ.comp contDiff_fst)))
    (by
      have hc : ∀ i, ContDiff ℝ ∞
          fun q : (Fin d → ℝ) × ((Fin (l + 1) → ℝ) × ℝ) ↦ q.1 i := fun i ↦
        (contDiff_apply ℝ ℝ i).comp contDiff_fst
      have ha : ContDiff ℝ ∞ fun q : (Fin d → ℝ) × ((Fin (l + 1) → ℝ) × ℝ) ↦ stageFactor Λ q.2 :=
        ((Real.smoothTransition.contDiff.comp contDiff_snd).mul (hΛ.comp contDiff_fst)).comp
          contDiff_snd
      refine contDiff_pi.2 fun i ↦ ?_
      obtain rfl | hi := eq_or_ne i last
      · simp only [unflattenMove, update_self]
        exact ((hc i).add (ha.mul (hg.comp ((hc ax).prodMk
          (contDiff_fst.comp contDiff_snd))))).div (contDiff_const.add ha) fun q ↦ by
            have := mul_nonneg (Real.smoothTransition.nonneg q.2.2) (h0 q.2.1)
            simp only [stageFactor]
            linarith
      · simpa [unflattenMove, hi] using hc i)
    (fun y w ↦ unflattenMove_flattenMove hne (mul_nonneg (Real.smoothTransition.nonneg _) (h0 _)))
    (fun y w ↦ flattenMove_unflattenMove hne (mul_nonneg (Real.smoothTransition.nonneg _) (h0 _)))
    fun y w ↦ by simp [unflattenMove, stageFactor, Real.smoothTransition.zero]

/-- **It pulls back by `unflatten`.** -/
theorem pullback_flattenAmbient (hne : ax ≠ last) (hg : ContDiff ℝ ∞ g) (hΛ : ContDiff ℝ ∞ Λ)
    (h0 : ∀ w, 0 ≤ Λ w) (x : Total 0 d l) :
    (flattenAmbient hne hg hΛ h0).pullback x =
      unflatten ax last (fun z ↦ g (z.1, z.2.1)) (fun s ↦ Λ s.1) x := by
  rw [flattenAmbient, AmbientMove.pullback_ofCoordinates]
  simp [unflatten, unflattenMove, stageProfile, stageFactor, Real.smoothTransition.one]

/-- It takes boxes inside the old ones into the old ones when the profile is between the outer
levels. -/
theorem pullback_flattenAmbient_mem (hne : ax ≠ last) (hg : ContDiff ℝ ∞ g)
    (hΛ : ContDiff ℝ ∞ Λ) (h0 : ∀ w, 0 ≤ Λ w) {K K' : Fin d → ℕ} {I : ∀ i, IntSimplex (K i) l}
    {J : ∀ i, IntSimplex (K' i) l} (hJI : boxFamily J ⊆ boxFamily I)
    (hgI : ∀ s : ExtSimplex l, ∀ X ∈ Ioo ((J ax).a 0 s) ((J ax).b (Fin.last _) s),
      g (X, s.1) ∈ Ioo ((I last).a 0 s) ((I last).b (Fin.last _) s))
    (x : Total 0 d l) (hx : x.2 ∈ boxFamily J) :
    ((flattenAmbient hne hg hΛ h0).pullback x).2 ∈ boxFamily I := by
  rw [pullback_flattenAmbient]
  exact mapsTo_unflatten (fun s ↦ h0 s.1) hJI hgI x hx

/-- **It restricts along maps of vertices** to the flattening of the restricted profile and
magnification. -/
theorem flattenAmbient_spatial {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (hne : ax ≠ last)
    (hg : ContDiff ℝ ∞ g) (hΛ : ContDiff ℝ ∞ Λ) (h0 : ∀ w, 0 ≤ Λ w) :
    (flattenAmbient hne hg hΛ h0).spatial f =
      flattenAmbient hne (g := fun z ↦ g (z.1, ExtSimplex.pushforward f z.2))
        (Λ := Λ ∘ ExtSimplex.pushforward f)
        (hg.comp (contDiff_fst.prodMk ((ExtSimplex.pushforward f).contDiff.comp contDiff_snd)))
        (hΛ.comp (ExtSimplex.pushforward f).contDiff) (fun _ ↦ h0 _) :=
  AmbientMove.ext rfl rfl

/-- **Without magnification nothing moves.** -/
theorem flattenAmbient_toFun_of_eq_zero (hne : ax ≠ last) (hg : ContDiff ℝ ∞ g)
    (hΛ : ContDiff ℝ ∞ Λ) (h0 : ∀ w, 0 ≤ Λ w) {s : ExtSimplex l} (hs : Λ s.1 = 0) (t : ℝ)
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin d)) : (flattenAmbient hne hg hΛ h0).toFun s t v = v :=
  (positionCoords 0 d).injective (Prod.ext (Subsingleton.elim _ _)
    (by simp [flattenAmbient, AmbientMove.ofCoordinates, unflattenMove, stageFactor, hs]))

end TangleGeneral.Higher
