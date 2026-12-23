import Canon.TangleGeneral.Higher.Proofs.Birth.LegDualStart
import Canon.TangleGeneral.Higher.Proofs.Birth.StandardBoxes.RestartWalls

/-!
# The saddles of the restart at the birth leg

The plane maps of data at inflections fix what the rows read by the times see, and so do these maps
between the scaled coordinates.  So the timed rows restricted by the projections at the start of
the move of framings of a leg read the horizontal coordinates with a time, and the restart there
has saddles, at any weight of the start.  They depend on the data and the ends at the parameters
alone, so they commute with maps of vertices where these do.

## Main definitions

* `TangleGeneral.Higher.IsFrameData.legRestartPath`: **the saddles.**

## Main results

* `TangleGeneral.Higher.IsFrameData.legStartProjection_reads`: the restricted rows read the times.
* `TangleGeneral.Higher.IsFrameData.legRestartPath_congr`: they see the factors over the simplex.
* `TangleGeneral.Higher.IsFrameData.legRestartPath_comap`: **they pull back with the data.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markProj)
open TangleGeneral.Generation.OpenCurve (simplexPoint simplexPoint_val)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The model forms are valued in spaces of matrices, as in the file of the path.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.IsFrameData

variable {k n i l m : ℕ} {ι : Type} [Fintype ι] {ax : Fin (k + n)} {hi : i + 1 ≤ n}
  {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {p : Fin (n + 1)}
  {K : Fin (k + (n + 1)) → ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}
  {b : C(ExtSimplex l, Mark k n)} {D : ExtSimplex l → BirthPoint k n}
  {g : ℝ × (Fin (l + 1) → ℝ) → ℝ} {μ : ExtSimplex l → ℝ}
  (h : IsFrameData ax hi A p σ b D g μ) (hn : 1 ≤ n)
include h hn

/-- **The timed rows restricted by the projections read the horizontal coordinates with a
time.** -/
theorem legStartProjection_reads {a₀ : ι} (hA : A a₀ = 1) (s : ExtSimplex l) (a : Fin (i + 1))
    (r : Fin (k + n)) (hr : (r : ℕ) = k + n + a - (i + 1)) (y : Fin (k + n) → ℝ) :
    (((timedSelection hi : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ) * A a₀ *
      legStartProjection ax hi A σ.toPBordSimplex D g μ s.1) *ᵥ y) a = y r := by
  have hr' : r = ⟨k + n - (i + 1) + a, by omega⟩ := Fin.ext (by simp; omega)
  rw [hr']
  have hfix : ∀ z, ((D (simplexPoint s.1)).planeMap hi *ᵥ z) ⟨k + n - (i + 1) + a, by omega⟩ =
      z ⟨k + n - (i + 1) + a, by omega⟩ := fun z ↦ by
    have e := congrFun (congrArg (· *ᵥ z)
      (BirthPoint.timedSelection_mul_planeMap (h.isAllowed (simplexPoint s.1)).isUnit_timed)) a
    simpa only [← mulVec_mulVec, timedSelection_mulVec] using e
  rw [hA, Matrix.mul_one, ← mulVec_mulVec, timedSelection_mulVec, legStartProjection,
    StraightFrame.startProjection, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal, hfix,
    mulVec_diagonal, Pi.inv_apply]
  exact inv_mul_cancel_left₀ (h.legSize_pos hn _ _).ne' _

variable (hax : (ax : ℕ) + 1 = k + n) {a₀ : ι} (hA : A a₀ = 1)
include hax hA

/-- The projections vary continuously. -/
theorem continuous_legStartProjection (a c : Fin (k + n)) :
    Continuous fun s : ExtSimplex l ↦
      legStartProjection ax hi A σ.toPBordSimplex D g μ s.1 a c := by
  obtain ⟨-, hsize⟩ := (h.isStraightFrame hn).contDiff_normalisingShift_size
    (h.endAxis_ne_zero hn hax hA) (fun u ↦ (h.endNumbers_spec hn u).1) h.contDiff_dataWeights
  have hm : Continuous fun u ↦ (D (simplexPoint u)).planeMap hi a c :=
    (h.isSmoothFamily.contDiff_planeMap (fun s ↦ (h.isAllowed s).isUnit_timed) a c).continuous
  have hr := fun r : Fin (k + (n + 1)) ↦ (contDiff_pi.1 hsize r).continuous
  simp only [legStartProjection, StraightFrame.startProjection, mul_diagonal, diagonal_mul,
    Pi.inv_apply]
  exact ((((hr _).inv₀ fun u ↦ (h.legSize_pos hn u _).ne').mul hm).mul (hr _)).comp
    continuous_subtype_val

variable {M : (Fin (l + 1) → ℝ) → ℝ} {endProfile : ℝ × (Fin (l + 1) → ℝ) → ℝ}
  {endFraming : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (i + 1)) ℝ}
  {endProduct : (Fin (l + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {endScale endFactor : (Fin (l + 1) → ℝ) → ℝ}
  (hE : IsDualEnds (fun a ↦ timedSelection hi * A a) a₀
    (legDualEnds ax hi A σ.toPBordSimplex D g μ M endProfile endFraming endProduct endScale
      endFactor))

/-- **The saddles of the restart at the start of the move of framings of the leg**, at the weight
of these ends: with the weight of the zoomed end, those of the raise. -/
def legRestartPath : SaddlePath k n (ExtSimplex l) unitInterval :=
  hE.restartPath (h.isStraightFrame hn).contDiff_scale (h.isStraightFrame hn).scale_pos
    (contDiff_pi.2 fun _ ↦ ((contDiff_pi.1 h.contDiff_dataWeights _).div_const 2).exp)
    (fun _ _ ↦ Real.exp_pos _)
    (h.legStartProjection_spec hn M endProfile endFraming endProduct endScale endFactor)
    (h.scale_le_legStartScale hn M endProfile endFraming endProduct endScale endFactor)
    hax hn (h.continuous_legStartProjection hn hax hA)
    fun s a r _ hr ↦ h.legStartProjection_reads hn hA s a r hr

/-- **They are saddles.** -/
theorem isSaddle_legRestartPath (hp : (p : ℕ) = i) :
    (h.legRestartPath hn hax hA hE).IsSaddle p (straightRestSign n i) :=
  IsDualEnds.isSaddle_restartPath _ _ _ _ _ _ _ _ _ _ _ hp

variable {M₁ : (Fin (l + 1) → ℝ) → ℝ} {endFactor₁ : (Fin (l + 1) → ℝ) → ℝ}
  (hE₁ : IsDualEnds (fun a ↦ timedSelection hi * A a) a₀
    (legDualEnds ax hi A σ.toPBordSimplex D g μ M₁ endProfile endFraming endProduct endScale
      endFactor₁))

/-- **They see the factors of the ends over the simplex alone.** -/
theorem legRestartPath_congr
    (heq : ∀ s : ExtSimplex l, M₁ s.1 = M s.1 ∧ endFactor₁ s.1 = endFactor s.1) :
    h.legRestartPath hn hax hA hE₁ = h.legRestartPath hn hax hA hE := by
  show _ = (h.legRestartPath hn hax hA hE).comap (ContinuousMap.id _)
  refine IsDualEnds.restartPath_comap _ _ _ _ _ _ _ hax _ _ _ hE₁ _ _ _ _ _ _ _ _
    (ContinuousMap.id _) fun s ↦ ⟨congrArg₂ (fun x y : ℝ ↦
      { (legDualEnds ax hi A σ.toPBordSimplex D g μ M endProfile endFraming endProduct endScale
          endFactor).fixed s.1 with startFactor := fun _ ↦ x, endFactor := fun _ ↦ y })
      (heq s).1 (heq s).2, rfl, rfl, rfl⟩

variable
  {σ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K m}
  {b' : C(ExtSimplex m, Mark k n)} {D' : ExtSimplex m → BirthPoint k n}
  {g' : ℝ × (Fin (m + 1) → ℝ) → ℝ} {μ' : ExtSimplex m → ℝ}
  (h' : IsFrameData ax hi A p σ' b' D' g' μ')
  {M' : (Fin (m + 1) → ℝ) → ℝ} {endProfile' : ℝ × (Fin (m + 1) → ℝ) → ℝ}
  {endFraming' : (Fin (m + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (i + 1)) ℝ}
  {endProduct' : (Fin (m + 1) → ℝ) → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {endScale' endFactor' : (Fin (m + 1) → ℝ) → ℝ}
  (hE' : IsDualEnds (fun a ↦ timedSelection hi * A a) a₀
    (legDualEnds ax hi A σ'.toPBordSimplex D' g' μ' M' endProfile' endFraming' endProduct'
      endScale' endFactor'))
include h'

/-- **They pull back with the data** and the ends. -/
theorem legRestartPath_comap {f : Fin (m + 1) → Fin (l + 1)} (hσ : σ' = σ.spatial f)
    (hdata : ∀ s, D' s = D (ExtSimplex.map f s) ∧
      (∀ Y, g' (Y, s.1) = g (Y, (ExtSimplex.map f s).1)) ∧ μ' s = μ (ExtSimplex.map f s))
    (hfixed : ∀ s : ExtSimplex m,
      (legDualEnds ax hi A σ'.toPBordSimplex D' g' μ' M' endProfile' endFraming' endProduct'
          endScale' endFactor').fixed s.1 =
        (legDualEnds ax hi A σ.toPBordSimplex D g μ M endProfile endFraming endProduct endScale
          endFactor).fixed (ExtSimplex.map f s).1) :
    h'.legRestartPath hn hax hA hE' =
      (h.legRestartPath hn hax hA hE).comap
        ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩ := by
  subst hσ
  refine IsDualEnds.restartPath_comap _ _ _ _ _ _ _ hax _ _ _ hE' _ _ _ _ _ _ _ _ _ fun s ↦ ?_
  obtain ⟨hD, hg, hμ⟩ := hdata s
  have hF : (inflectionFrame ax hi A (σ.spatial f).toPBordSimplex D' g' μ').fixed s.1 =
      (inflectionFrame ax hi A σ.toPBordSimplex D g μ).fixed (ExtSimplex.map f s).1 :=
    inflectionFrame_fixed_map ax hi A rfl (fun _ ↦ rfl) hD hg hμ
  have ht : dataWeights D' s.1 = dataWeights D (ExtSimplex.map f s).1 := by
    simp only [dataWeights, simplexPoint_val, hD]
  refine ⟨hfixed s, congrArg (fun F : StraightFrame k n i 0 ↦ F.scale 0) hF,
    congrArg (rowWeightFactor hi) ht, ?_⟩
  show StraightFrame.startProjection
      (fun _ ↦ ((inflectionFrame ax hi A (σ.spatial f).toPBordSimplex D' g' μ').fixed
        s.1).weightedNormalSize (fun _ ↦ dataWeights D' s.1) 0)
      (fun _ ↦ (D' (simplexPoint s.1)).planeMap hi) (0 : Fin 1 → ℝ) =
    StraightFrame.startProjection
      (fun _ ↦ ((inflectionFrame ax hi A σ.toPBordSimplex D g μ).fixed
        (ExtSimplex.map f s).1).weightedNormalSize
          (fun _ ↦ dataWeights D (ExtSimplex.map f s).1) 0)
      (fun _ ↦ (D (simplexPoint (ExtSimplex.map f s).1)).planeMap hi) (0 : Fin 1 → ℝ)
  rw [hF, ht, simplexPoint_val, simplexPoint_val, hD]

end TangleGeneral.Higher.IsFrameData

end
