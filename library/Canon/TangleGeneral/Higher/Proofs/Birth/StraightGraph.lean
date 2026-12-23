import Canon.TangleGeneral.Higher.Proofs.Birth.AxisPlaced
import Canon.TangleGeneral.Higher.Proofs.Birth.PlaneGraph
import Canon.TangleGeneral.Higher.Proofs.Birth.SmoothForm
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightData
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightPath

/-!
# Graphs over planes are sheets over axes member by member

At a parameter at which the plane has coordinates in which the height is that of a sheet over an
axis with affine positions, the member of a graph over planes consists of the points of this sheet
in the box.  So it has an aligned birth chart.  The straight members of births have such
coordinates, read through any coordinates of the plane in which their form is aligned.

## Main results

* `TangleGeneral.Higher.IsAxisSheet.mem_planeGraphSet_iff`: the points of the member.
* `TangleGeneral.Higher.IsAxisSheet.isBirthChart_planeGraph`: its chart.
* `TangleGeneral.Higher.exists_straightSheet_planeGraph`: **straight members are such sheets.**
-/

open Set Function HigherBord
open scoped ContDiff

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher.IsAxisSheet

variable {k n l m : ℕ} {p : Fin (n + 1)} {kk : Fin (k + (n + 1)) → ℕ}
  {c : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ}
  {P : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
  {h : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ} {J : ∀ i, IntSimplex (kk i) l}
  {s : ExtSimplex l} {c₀ e : Fin (k + n) → ℝ} {T : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
  {F : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ}
  {σ : ℝ × (Fin (m + 1) → ℝ) → Fin (n + 1) → ℝ} {w : Fin (m + 1) → ℝ}
  (hsheet : IsAxisSheet p (affineBase (fun _ ↦ c₀) fun _ ↦ e) (fun _ ↦ T) F σ)
  (he : T (Pi.single p 1) = e) (hc₀ : P s.1 (c₀ - c s.1) = c₀ - c s.1)
  (hT : ∀ u, P s.1 u = u ↔ ∃ x, T x = u)
  (hF : ∀ x, h (c₀ + T x, s.1) = axisQuadratic p F (x, w))

include he in
/-- The horizontal positions are affine in the coordinates, by the one map. -/
theorem horizontal_axisSheet_const (x : Fin (n + 1) → ℝ) (w : Fin (m + 1) → ℝ) :
    horizontal k n (axisSheet p (affineBase (fun _ ↦ c₀) fun _ ↦ e) (fun _ ↦ T) F (x, w)) =
      c₀ + T x := by
  refine (horizontal_axisSheet_affine (c := fun _ ↦ c₀) (e := fun _ ↦ e) (L := fun _ ↦ T)
    x w).trans ?_
  congr 1
  show x p • e + T (CobordismGeneral.Generation.axisCross p x) = T x
  rw [← he, ← map_smul, ← map_add, ← CobordismGeneral.single_eq_smul,
    CobordismGeneral.Generation.single_add_axisCross]

include he hc₀ hT hF in
/-- **The member consists of the points of the sheet in the box.** -/
theorem mem_planeGraphSet_iff (y : Fin (k + (n + 1)) → ℝ) :
    ((0 : Fin 0 → ℝ), y, s) ∈ planeGraphSet c P h J ↔ (y, s) ∈ boxFamily J ∧
      ∃ x, axisSheet p (affineBase (fun _ ↦ c₀) fun _ ↦ e) (fun _ ↦ T) F (x, w) = y := by
  refine and_congr_right fun _ ↦ ⟨fun ⟨hy, hlast⟩ ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (hT (horizontal k n y - c₀)).1 (by
      have e' : horizontal k n y - c₀ = (horizontal k n y - c s.1) - (c₀ - c s.1) := by abel
      rw [e', map_sub, hy, hc₀])
    refine ⟨x, funext fun r ↦ ?_⟩
    have hh : c₀ + T x = horizontal k n y := by rw [hx, add_sub_cancel]
    induction r using Fin.lastCases with
    | last => exact (axisSheet_last _).trans (((hF x).symm.trans (by rw [hh])).trans hlast.symm)
    | cast r =>
      exact congrFun ((horizontal_axisSheet_const (F := F) he x w).trans hh) r
  · rintro ⟨x, rfl⟩
    refine ⟨?_, ?_⟩
    · show P s.1 (horizontal k n _ - c s.1) = horizontal k n _ - c s.1
      rw [horizontal_axisSheet_const he, add_sub_right_comm, map_add, hc₀, (hT _).2 ⟨x, rfl⟩]
    · show axisSheet p (affineBase (fun _ ↦ c₀) fun _ ↦ e) (fun _ ↦ T) F (x, w) (Fin.last (k + n)) =
        h (horizontal k n (axisSheet p (affineBase (fun _ ↦ c₀) fun _ ↦ e) (fun _ ↦ T) F (x, w)),
          s.1)
      rw [horizontal_axisSheet_const he, axisSheet_last, hF]

end TangleGeneral.Higher.IsAxisSheet

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {kk : Fin (k + (n + 1)) → ℕ}
  {c : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ}
  {P : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
  {h : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ} {J : ∀ i, IntSimplex (kk i) l}
  {s : ExtSimplex l} {c₀ e : Fin (k + n) → ℝ} {T : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
  {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {σ : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}

/-- **The chart of the member**: the sheet over the points of the box. -/
theorem IsAxisSheet.isBirthChart_planeGraph
    (hsheet : IsAxisSheet p (affineBase (fun _ ↦ c₀) fun _ ↦ e) (fun _ ↦ T) F σ)
    (he : T (Pi.single p 1) = e) (hc₀ : P s.1 (c₀ - c s.1) = c₀ - c s.1)
    (hT : ∀ u, P s.1 u = u ↔ ∃ x, T x = u)
    (hF : ∀ x, h (c₀ + T x, s.1) = axisQuadratic p F (x, (ExtSimplex.vertex (l := 0) 0).1)) :
    IsBirthChart p (memberOverPoint (planeGraphSet c P h J) s)
      {q | (axisSheet p (affineBase (fun _ ↦ c₀) fun _ ↦ e) (fun _ ↦ T) F q, s) ∈ boxFamily J}
      (axisSheet p (affineBase (fun _ ↦ c₀) fun _ ↦ e) (fun _ ↦ T) F) (axisQuadratic p F) σ := by
  set φ := axisSheet p (affineBase (fun _ ↦ c₀) fun _ ↦ e) (fun _ ↦ T) F
  have hc := hsheet.isBirthChart
  obtain ⟨W, hW, hWJ⟩ := exists_isOpen_ambient_box 0 J
  have hdom : IsOpen {q | (φ q, s) ∈ boxFamily J} := by
    have e' : {q | (φ q, s) ∈ boxFamily J} =
        (fun q ↦ ((0 : Fin 0 → ℝ), φ q, s.1)) ⁻¹' W :=
      Set.ext fun q ↦ (hWJ ((0 : Fin 0 → ℝ), φ q, s)).symm
    rw [e']
    exact hW.preimage (continuous_const.prodMk
      (hsheet.contDiff_axisSheet.continuous.prodMk continuous_const))
  exact
    { isOpen := hdom
      contDiffOn := hc.contDiffOn.mono (subset_univ _)
      injective_fderiv := fun q _ ↦ hc.injective_fderiv q (mem_univ _)
      injOn := hc.injOn.mono (subset_univ _)
      mem_iff := fun y s' ↦ by
        rw [ExtSimplex.eq_vertex_zero s']
        refine (IsAxisSheet.mem_planeGraphSet_iff he hc₀ hT hF y).trans
          ⟨fun ⟨hy, x, hx⟩ ↦ ⟨x, ?_, hx⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨?_, x, hxy⟩⟩
        · subst hx
          exact hy
        · subst hxy
          exact hx
      contDiff_height := hc.contDiff_height
      isAxisFunction := hc.isAxisFunction
      contDiff_shift := hc.contDiff_shift
      shift_axis := hc.shift_axis
      last_eq := fun q _ ↦ hc.last_eq q (mem_univ _)
      row_eq := fun q _ ↦ hc.row_eq q (mem_univ _) }

open Matrix in
/-- **A straight member of a graph over planes is a sheet over an axis**: over a plane with
coordinates `A` in which the height is a profile of the axis coordinate plus half the square of an
allowed aligned form. -/
theorem exists_straightSheet_planeGraph {m d i : ℕ} (hn : 0 < n) (hp : (p : ℕ) = i)
    {R B : Matrix (Fin (i + 1)) (Fin d) ℝ} (A : (Fin d → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
    (hR : ∀ (a : Fin (i + 1)) (r : Fin (k + n)), i + 1 ≤ n + a → (r : ℕ) = k + n + a - (i + 1) →
      ∀ u, (R *ᵥ u) a = A u r)
    {v : Fin d → ℝ} {H : Matrix (Fin d) (Fin d) ℝ} (hH : IsAlignedBirthForm B v H)
    (hS : IsSlopeForm R B H) (hB : IsUnit (B * Bᵀ).det) (hv : v ∈ slopeCone R B)
    {V : Submodule ℝ (Fin d → ℝ)} (hV : Module.finrank ℝ V = n + 1)
    (hA : ∀ u ∈ V, A u = 0 → u = 0) (hBV : ∀ c, Bᵀ *ᵥ c ∈ V)
    (hP : ∀ y, P s.1 y = y ↔ ∃ u ∈ V, A u = y) {μ : ℝ → ℝ} {x₀ : ℝ}
    (hμ : IsInflectedProfile μ x₀) (hμs : ContDiff ℝ ∞ μ) {ax : Fin (k + n)}
    (hax : (ax : ℕ) + 1 = k + n)
    (hh : ∀ u ∈ V, h (c s.1 + A u, s.1) = μ ((c s.1 + A u) ax) + 1 / 2 * (u ⬝ᵥ H *ᵥ u)) :
    ∃ (T : (Fin (n + 1) → ℝ) →L[ℝ] (Fin d → ℝ)) (e : Fin d → ℝ)
      (σ : ℝ × (Fin (m + 1) → ℝ) → Fin (n + 1) → ℝ),
      e = ((R *ᵥ v) (Fin.last i))⁻¹ • v ∧ A.comp T (Pi.single p 1) = A e ∧
      IsAxisSheet p (affineBase (fun _ : Fin (m + 1) → ℝ ↦ c s.1 - c s.1 ax • A e) fun _ ↦ A e)
        (fun _ ↦ A.comp T)
        (straightSheetHeight (fun z ↦ μ z.1) (fun _ ↦ R (Fin.last i)) (fun _ ↦ H) fun _ ↦ T) σ ∧
      P s.1 (c s.1 - c s.1 ax • A e - c s.1) = c s.1 - c s.1 ax • A e - c s.1 ∧
      (∀ y, P s.1 y = y ↔ ∃ x, A.comp T x = y) ∧
      ∀ x (w : Fin (m + 1) → ℝ), h (c s.1 - c s.1 ax • A e + A.comp T x, s.1) = axisQuadratic p
        (straightSheetHeight (fun z ↦ μ z.1) (fun _ ↦ R (Fin.last i)) (fun _ ↦ H) fun _ ↦ T)
        (x, w) := by
  obtain ⟨T, e, σ, -, hrange, he, hTp, hsheet⟩ :=
    isAxisSheet_straightPath hn hp A hR hH hS hB hv hV hA hBV hμ hμs (c s.1) hax (l := m)
  have hTV : ∀ x, T x ∈ V := fun x ↦ hrange ▸ LinearMap.mem_range_self T.toLinearMap x
  have heV : e ∈ V := hTp ▸ hTV _
  refine ⟨T, e, σ, he, congrArg A hTp, hsheet, (hP _).2 ⟨-(c s.1 ax) • e, V.smul_mem _ heV, ?_⟩,
    fun y ↦ (hP y).trans ⟨?_, ?_⟩, fun x w ↦ ?_⟩
  · rw [map_smul, neg_smul, sub_sub_cancel_left]
  · rintro ⟨u, hu, rfl⟩
    rw [← hrange] at hu
    obtain ⟨x, rfl⟩ := hu
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨T x, hTV x, rfl⟩
  have hfix : rowProjection B *ᵥ v = v := hv.1
  have hHe : H *ᵥ e = 0 := by rw [he, mulVec_smul, hH.kernel, smul_zero]
  have hrow : ∀ u, R (Fin.last i) ⬝ᵥ u = A u ax := fun u ↦
    hR (Fin.last i) ax (by simp; omega) (by simp; omega) u
  have hp₀ : (p : ℕ) + 1 ≤ n + p := by omega
  have hRe : A e ax = 1 := by
    rw [← hrow, he]
    show (R *ᵥ ((R *ᵥ v) (Fin.last i))⁻¹ • v) (Fin.last i) = 1
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hv.2.1.ne']
  have hax' : (ax : ℕ) = k + n + p - ((p : ℕ) + 1) := by omega
  have hcross : ∀ z : Fin (n + 1) → ℝ, z p = 0 → R (Fin.last i) ⬝ᵥ T z = 0 := fun z hz ↦ by
    have := hsheet.cross_row ((0 : ℝ), w) z hz p le_rfl hp₀ ax hax'
    rwa [ContinuousLinearMap.comp_apply, ← hrow, hz] at this
  have hsymm := hH.symm
  rw [congrFun (axisQuadratic_straightSheetHeight (μ := fun z ↦ μ z.1)
    (r := fun _ ↦ R (Fin.last i)) (H := fun _ ↦ H) (T := fun _ ↦ T)
    (fun _ ↦ hμ.contDiff) (fun _ ↦ hsymm) (fun _ ↦ by rw [hTp, hHe]) fun _ ↦ hcross) (x, w)]
  have hval : c s.1 - c s.1 ax • A e + A.comp T x = c s.1 + A (T x - c s.1 ax • e) := by
    rw [map_sub, map_smul, ContinuousLinearMap.comp_apply]
    abel
  rw [hval, hh _ (V.sub_mem (hTV x) (V.smul_mem _ heV))]
  show μ _ + _ = μ (R (Fin.last i) ⬝ᵥ T x) + _
  rw [hrow, Pi.add_apply, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, hRe, smul_eq_mul, mul_one,
    add_sub_cancel, mulVec_sub, mulVec_smul, hHe, smul_zero, sub_zero, sub_dotProduct,
    smul_dotProduct, dotProduct_mulVec e, ← mulVec_transpose, hsymm, hHe, zero_dotProduct,
    smul_zero, sub_zero]

end TangleGeneral.Higher
