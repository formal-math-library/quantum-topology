import Canon.TangleGeneral.Higher.Proofs.Birth.MovedMarks
import Canon.TangleGeneral.Higher.Proofs.Birth.StarData
import Canon.TangleGeneral.Higher.Proofs.Birth.StarMember
import Canon.TangleGeneral.Higher.Proofs.Birth.TiltCut

/-!
# The tilted family

A family about a smooth star profile, whose vertical spaces have the slope of the profile at the
fold, is pulled back by the tilt of the profile into the intervals at the end of the squeeze, the
tilt following given times at the vertices; the values follow by an action.  Members with charts
give the slopes.

## Main definitions

* `TangleGeneral.Higher.tiltTimes w`: the times of the tilt.
* `TangleGeneral.Higher.tiltedFamily`: the family pulled back.

## Main results

* `TangleGeneral.Higher.HasMemberCharts.hasFoldSlopes`: the slopes from charts.
-/

open Set Filter HigherBord
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous (Plane markProj)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l : ℕ} {K : Fin (k + (n + 1)) → ℕ}

/-- The times of the tilt: affine with given values at the vertices. -/
def tiltTimes (w : Fin (l + 1) → ℝ) (y : Fin (l + 1) → ℝ) : ℝ :=
  ∑ i, y i * w i

/-- They are smooth. -/
theorem contDiff_tiltTimes (w : Fin (l + 1) → ℝ) : ContDiff ℝ ∞ (tiltTimes w) :=
  ContDiff.sum fun i _ ↦ (contDiff_apply ℝ ℝ i).mul contDiff_const

/-- On the simplex they are the affine function. -/
theorem tiltTimes_val (w : Fin (l + 1) → ℝ) (s : ExtSimplex l) :
    tiltTimes w s.1 = ExtSimplex.affine w s :=
  rfl

/-- **Members with charts give the slopes** of a profile of the fold. -/
theorem HasMemberCharts.hasFoldSlopes {p : Fin (n + 1)}
    {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} (hc : HasMemberCharts σ p) (hn : 1 ≤ n)
    (C : FoldStar σ) : HasFoldSlopes σ C.toProfile := by
  rintro ⟨x₀, y, s⟩ hx hf
  obtain rfl : x₀ = 0 := Subsingleton.elim _ _
  have hy : y ∈ foldPoints σ (y (axisDir k n), s) := ⟨hx, hf, rfl⟩
  obtain ⟨hlast, u, hu, hu1⟩ := hc.exists_slope hn hy
  have hfold : ∀ Y ∈ C.toProfile.foldSet s, Y ∈ foldSet σ s ∧
      foldValue σ (Y, s) = C.toProfile.profile (Y, s) := fun Y hY ↦ by
    obtain ⟨⟨z₀, z, t⟩, hz, rfl, rfl, hzf⟩ := C.onFold s Y hY
    obtain rfl : z₀ = 0 := Subsingleton.elim _ _
    have hz' : z ∈ foldPoints σ (z (axisDir k n), t) := ⟨hz, hzf, rfl⟩
    exact ⟨⟨z, hz'⟩, (hc.foldValue_eq_last hn hz').trans (C.isFold _ hz hzf).2⟩
  have hev : (fun Y ↦ foldValue σ (Y, s)) =ᶠ[𝓝 (y (axisDir k n))]
      fun Y ↦ C.toProfile.profile (Y, s) :=
    eventually_of_mem ((C.toProfile.star.isOpen_at s).mem_nhds (C.isFold _ hx hf).1)
      fun Y hY ↦ (hfold Y hY).2
  obtain ⟨v, hv, rfl⟩ := hu
  exact ⟨v, hv, hu1, (hlast _ ⟨v, hv, rfl⟩).trans (by rw [hev.deriv_eq, hu1, one_mul])⟩

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X] {π : C(X, Plane k (n + 1))}

/-- **The tilted family**: pulled back into the squeezed intervals by the tilt at given times. -/
def tiltedFamily
    (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l)
    (C : FoldStar σ.toPBordSimplex) (hn : 0 < n) (hs : HasFoldSlopes σ.toPBordSimplex C.toProfile)
    (α : TwistAction k (n + 1) V) (w : Fin (l + 1) → ℝ) :
    LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) K l :=
  (starTilt C.toProfile C.isSmooth hn (contDiff_tiltTimes w)).moveLabelled σ
    (foldIntervals C.toProfile C.isSmooth fun _ ↦ 1)
    (pullback_starTilt_mem C.toProfile C.isSmooth hn (contDiff_tiltTimes w))
    (isCutInto_starTilt hn (contDiff_tiltTimes w) σ.toPBordSimplex C.toProfile C.isFold hs
      C.isSmooth)
    ((starTilt C.toProfile C.isSmooth hn (contDiff_tiltTimes w)).followValue α)

end TangleGeneral.Higher
