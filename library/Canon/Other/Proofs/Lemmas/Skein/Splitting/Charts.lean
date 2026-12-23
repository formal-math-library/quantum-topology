import Canon.Other.Proofs.Lemmas.Skein.Bigon.Window
import Canon.Other.Proofs.Lemmas.Skein.LocalModel.HalfPlaneCharts
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Outlet

/-!
# Columns over windows in a slot

A window of the strip, read in the coordinates of a slot, is a positive chart of the surface, and
the column over it at the middle heights of the slot misses what lies outside an outlet. So whether
a filled outlet agrees with a local model there is a question about sets of coordinates.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Skein.Splitting

open Bigon (StripCurve coordSet windowCoord windowPoint InWindow wideRamp wideWeight)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {c m a b d : ℝ}

/-- A window as a map of the plane in itself. -/
def windowMap (c m a b d : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(windowCoord c m a b d v).1, (windowCoord c m a b d v).2]

/-- A window is smooth. -/
lemma contDiff_windowMap : ContDiff ℝ ∞ (windowMap c m a b d) :=
  contDiff_euclidean.2 fun i => by
    have h := Bigon.contDiff_windowCoord (c := c) (m := m) (a := a) (b := b) (d := d)
    fin_cases i
    exacts [h.fst, h.snd]

/-- A window is injective. -/
lemma injective_windowMap (hm : 0 < m) (hdet : 0 < d - a * b) :
    Function.Injective (windowMap c m a b d) := fun _ _ e =>
  (Bigon.isEmbedding_windowCoord hm hdet).injective
    (Prod.ext (congrArg (· 0) e) (congrArg (· 1) e))

/-- The Jacobian of a window is positive. -/
lemma cross_fderiv_windowMap_pos (hm : 0 < m) (hdet : 0 < d - a * b)
    (v : EuclideanSpace ℝ (Fin 2)) :
    0 < SmoothDisc.cross (fderiv ℝ (windowMap c m a b d) v (EuclideanSpace.single 0 1))
      (fderiv ℝ (windowMap c m a b d) v (EuclideanSpace.single 1 1)) := by
  have key : ∀ e : EuclideanSpace ℝ (Fin 2), fderiv ℝ (windowMap c m a b d) v e =
      !₂[wideWeight (v 0 + a * v 1) * (e 0 + a * e 1) / m, b * e 0 + d * e 1] := by
    intro e
    have hl : HasDerivAt (fun s : ℝ => v + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add v
    have hi : ∀ i, HasDerivAt (fun s : ℝ => (v + s • e) i) (e i) 0 := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hl
    have h1 := (((Bigon.hasDerivAt_wideRamp _).comp (0 : ℝ)
      ((hi 0).add ((hi 1).const_mul a))).div_const m).const_add c
    have h2 := ((hi 0).const_mul b).add ((hi 1).const_mul d)
    have hP := ((contDiff_windowMap (c := c) (m := m) (a := a) (b := b) (d := d)).differentiable
      (by simp) v).hasFDerivAt
    refine PiLp.ext fun i => ?_
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp v hP).comp_hasDerivAt_of_eq
      (0 : ℝ) hl (by simp)
    fin_cases i
    · exact h.unique (h1.congr_deriv (by simp))
    · exact h.unique (h2.congr_deriv (by simp))
  simp only [key, SmoothDisc.cross]
  have hw := Bigon.wideWeight_pos (v 0 + a * v 1)
  simp
  field_simp
  nlinarith [mul_pos hw hdet]

namespace Slot

variable (W : Slot o)

/-- A window of the strip read in the coordinates of a slot. -/
def window (c m a b d : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : F :=
  W.surf (windowCoord c m a b d v).1 (windowCoord c m a b d v).2

/-- A window at the edge, on the half plane. -/
def edgeWindow (m b : ℝ) (p : EuclideanHalfSpace 2) : F := W.window 0 m 0 0 b p.1

/-- A window off the edge is a positive plane chart. -/
lemma isPositivePlaneChart_window (hm : 0 < m) (hdet : 0 < d - a * b)
    (h0 : ∀ s, 0 < c + wideRamp s / m) : IsPositivePlaneChart o (W.window c m a b d) :=
  W.positive.comp_planeChart
    (isPositivePlaneChart_planeCoords contDiff_windowMap (injective_windowMap hm hdet)
      (fun _ => h0 _) (cross_fderiv_windowMap_pos hm hdet))

/-- A window at the edge is a positive half plane chart. -/
lemma isPositiveHalfPlaneChart_edgeWindow (hm : 0 < m) (hb : 0 < b) :
    IsPositiveHalfPlaneChart o (W.edgeWindow m b) := by
  have hdet : 0 < b - 0 * 0 := by simpa
  refine W.positive.comp (isPositiveHalfPlaneChart_planeCoords contDiff_windowMap
    (injective_windowMap (c := 0) hm hdet) (fun v => ?_) (cross_fderiv_windowMap_pos hm hdet))
  show 0 ≤ 0 + wideRamp (v 0 + 0 * v 1) / m ↔ 0 ≤ v 0
  rw [zero_add, zero_mul, add_zero, div_nonneg_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact Bigon.strictMono_wideRamp.le_iff_le.1 (Bigon.wideRamp_zero.le.trans h)
    · linarith
  · exact fun h => .inl ⟨Bigon.wideRamp_zero ▸ Bigon.strictMono_wideRamp.monotone h, hm.le⟩

/-- The column over a window in the coordinates of the slot. -/
lemma column_window (p : EuclideanSpace ℝ (Fin 3)) :
    column (W.window c m a b d ∘ planePoint) W.center (W.size / 4) p =
      W.point (windowPoint c m a b d p) :=
  Prod.ext rfl (by simp [column, point, height, windowPoint]; ring)

/-- The column over a window at the edge in the coordinates of the slot. -/
lemma column_edgeWindow {p : EuclideanSpace ℝ (Fin 3)} (h : 0 ≤ p 0) :
    column (W.edgeWindow m b ∘ halfPlanePoint) W.center (W.size / 4) p =
      W.point (windowPoint 0 m 0 0 b p) := by
  rw [← W.column_window]
  simp [column, edgeWindow, Bigon.halfPlanePoint_val h]

/-- The corner of a window at the edge. -/
lemma edgeWindow_origin : W.edgeWindow m b (halfPlanePoint 0) = W.surf 0 0 := by
  rw [edgeWindow, window, Bigon.halfPlanePoint_val (by simp)]
  simp [windowCoord, planePoint, Bigon.wideRamp_zero]

end Slot

namespace Outlet

variable (O : Outlet o) {π : EuclideanSpace ℝ (Fin 3) → F}
  {box : Set (EuclideanSpace ℝ (Fin 3))} {G : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ}
  {B : Set (ℝ × ℝ × ℝ)}

/-- The column over a window misses the outside and the given points off the window. -/
lemma isColumn (hG : ∀ p ∈ box, column π O.center (O.size / 4) p = O.point (G p))
    (hw : ∀ p ∈ box, InWindow (G p)) (hB : ∀ q ∈ B, 0 ≤ q.1) (hd : ∀ p ∈ box, G p ∉ B) :
    IsColumn π box O.center (O.size / 4) (O.rest ∪ O.frame '' B) := by
  have := O.size_pos
  refine ⟨by positivity, by linarith [O.bottom], by linarith [O.top], ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨k, hk, rfl⟩ ⟨p, hp, e⟩
  rw [hG p hp] at e
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw p hp
  rcases hk with hk | ⟨q, hq, rfl⟩
  · exact O.avoids k hk (e ▸ ⟨G p, ⟨⟨h1, by linarith⟩, by linarith, by linarith⟩, rfl⟩)
  · exact hd p hp (O.point_injOn h1 (hB q hq) e ▸ hq)

/-- No point of the given set off the edge is between the middle heights over the edge. -/
lemma isHeightGap (hB : ∀ q ∈ B, 0 < q.1) :
    IsHeightGap (O.surf 0 0) O.center (O.size / 4) (O.rest ∪ O.frame '' B) := by
  rintro _ (hk | ⟨q, hq, rfl⟩) he
  · exact O.gap _ hk he
  · exact absurd (connectedComponentIn_subset _ _ he)
      ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (O.isInteriorPoint_surf (hB q hq) _))

variable {O} {n m : ℕ} {loop : Fin n → StripCurve} {arc : Fin m → StripCurve}
  {ν μ : Fin m → ℤˣ} {T : StatedTangle F}

/-- A filled outlet agrees with a model in a column if the configuration does so in
coordinates. -/
lemma IsFilled.agreesInColumn (h : O.IsFilled loop arc ν μ T)
    {S : Set (EuclideanSpace ℝ (Fin 3))} {e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)}
    {D : Set ((ℝ × ℝ × ℝ) × ℤˣ)}
    (hG : ∀ p ∈ box, column π O.center (O.size / 4) p = O.point (G p))
    (he : ∀ q ∈ e, q.1 ∈ box) (ht : coordSet loop arc = B ∪ G '' (S ∩ box))
    (hE : edgeEnds arc ν μ = D ∪ (fun q => (G q.1, q.2)) '' e) :
    AgreesInColumn π box O.center (O.size / 4) (O.rest ∪ O.frame '' B)
      (O.restEnds ∪ Prod.map O.point id '' D) S e T := by
  constructor
  · rw [h.support_eq, ht, image_union, ← union_assoc, image_image]
    refine congrArg _ (image_congr fun p hp => ?_)
    exact framedPoint_ext (hG p hp.2).symm (Prod.ext rfl rfl)
  · rw [h.statedEnds_eq, hE, image_union, ← union_assoc, image_image]
    exact congrArg _ (image_congr fun q hq => Prod.ext (hG q.1 (he q hq)).symm rfl)

/-- A tangle that agrees with a model in a column fills the outlet with a configuration that does so
in coordinates. -/
lemma IsFilled.of_agreesInColumn {S : Set (EuclideanSpace ℝ (Fin 3))}
    {e : Set (EuclideanSpace ℝ (Fin 3) × ℤˣ)} {D : Set ((ℝ × ℝ × ℝ) × ℤˣ)}
    (h : AgreesInColumn π box O.center (O.size / 4) (O.rest ∪ O.frame '' B)
      (O.restEnds ∪ Prod.map O.point id '' D) S e T)
    (hG : ∀ p ∈ box, column π O.center (O.size / 4) p = O.point (G p))
    (he : ∀ q ∈ e, q.1 ∈ box) (ht : coordSet loop arc = B ∪ G '' (S ∩ box))
    (hE : edgeEnds arc ν μ = D ∪ (fun q => (G q.1, q.2)) '' e) : O.IsFilled loop arc ν μ T := by
  constructor
  · rw [h.1, ht, image_union, ← union_assoc, image_image]
    exact congrArg _ (image_congr fun p hp => framedPoint_ext (hG p hp.2) (Prod.ext rfl rfl))
  · rw [h.2, hE, image_union, ← union_assoc, image_image]
    exact congrArg _ (image_congr fun q hq => Prod.ext (hG q.1 (he q hq)) rfl)

end Outlet

end Canon.Skein.Splitting

end
