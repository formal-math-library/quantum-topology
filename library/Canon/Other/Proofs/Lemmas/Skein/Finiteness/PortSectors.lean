import Canon.Other.Proofs.Lemmas.Skein.Finiteness.MiddleSurface
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.PortAngle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Sectors around the ports of a middle disc

Polar coordinates in the plane, and the coordinates `sectorPoint θ X ψ` of the sector about the
direction `θ`: the point over the distance `X` along that direction which lies at the angle `ψ`
from it. In these coordinates the gluing map of a port is straight: the point `(t, y)` of a slab
goes to the distance `4 - s t` and the tangent of the angle is `- s w y / (4 - s t)`.

The ends of the edges at a vertex have different directions; `portScale` is an angle small enough
to give each end a sector of its own, which stays away from the sides of its port.
-/

noncomputable section

open scoped Real ContDiff Topology
open Set Filter

namespace Canon.Skein

open BandModel (Plane area det_eq_area)

/-- The point of the plane with given polar coordinates. -/
def polarPlane (r φ : ℝ) : Plane := !₂[r * Real.cos φ, r * Real.sin φ]

/-- The point over the distance `X` along the direction `θ` at the angle `ψ` from it. -/
def sectorPoint (θ X ψ : ℝ) : Plane := polarPlane (X / Real.cos ψ) (θ + ψ)

/-- The norm of a point in polar coordinates. -/
lemma norm_polarPlane {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) : ‖polarPlane r φ‖ = r := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [polarPlane, Real.norm_eq_abs, sq_abs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ, Real.sqrt_sq hr]

/-- Polar coordinates are unique for positive radii and angles in one window of length `2π`. -/
lemma polarPlane_inj {r r' φ φ' c : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hφ : φ ∈ Ico c (c + 2 * π)) (hφ' : φ' ∈ Ico c (c + 2 * π))
    (h : polarPlane r φ = polarPlane r' φ') : r = r' ∧ φ = φ' := by
  have h0 := congrArg (fun v : Plane => ‖v‖) h
  simp only [norm_polarPlane hr.le, norm_polarPlane hr'.le] at h0
  subst h0
  have hc := congrArg (fun v : Plane => v 0) h
  have hs := congrArg (fun v : Plane => v 1) h
  simp [polarPlane, hr.ne'] at hc hs
  obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  have h1 : (-1 : ℝ) < n := by nlinarith [Real.pi_pos, hφ.1, hφ.2, hφ'.1, hφ'.2]
  have h2 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos, hφ.1, hφ.2, hφ'.1, hφ'.2]
  have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
  have h2' : n < (1 : ℤ) := by exact_mod_cast h2
  obtain rfl : n = 0 := by omega
  exact ⟨rfl, by simpa [sub_eq_zero] using hn⟩

/-- Sector coordinates are unique in one window of directions. -/
lemma sectorPoint_inj {θ θ' X X' ψ ψ' c : ℝ} (hX : 0 < X) (hX' : 0 < X') (hψ : 0 < Real.cos ψ)
    (hψ' : 0 < Real.cos ψ') (hw : θ + ψ ∈ Ico c (c + 2 * π)) (hw' : θ' + ψ' ∈ Ico c (c + 2 * π))
    (h : sectorPoint θ X ψ = sectorPoint θ' X' ψ') :
    X / Real.cos ψ = X' / Real.cos ψ' ∧ θ + ψ = θ' + ψ' :=
  polarPlane_inj (div_pos hX hψ) (div_pos hX' hψ') hw hw' h

/-- The norm of a point in sector coordinates. -/
lemma norm_sectorPoint (θ : ℝ) {X ψ : ℝ} (hX : 0 ≤ X) (hψ : 0 ≤ Real.cos ψ) :
    ‖sectorPoint θ X ψ‖ = X / Real.cos ψ :=
  norm_polarPlane (div_nonneg hX hψ) _

/-- Directions differing by full turns give the same sector coordinates. -/
lemma sectorPoint_congr {θ θ' : ℝ} (h : (θ : Real.Angle) = θ') (X ψ : ℝ) :
    sectorPoint θ X ψ = sectorPoint θ' X ψ := by
  have hc : Real.cos θ = Real.cos θ' := by rw [← Real.Angle.cos_coe, h, Real.Angle.cos_coe]
  have hs : Real.sin θ = Real.sin θ' := by rw [← Real.Angle.sin_coe, h, Real.Angle.sin_coe]
  simp [sectorPoint, polarPlane, Real.cos_add, Real.sin_add, hc, hs]

/-- A port in sector coordinates. -/
lemma planePort_eq_sectorPoint {w θ ψ : ℝ} {s : Bool} {p : Plane} (hψ : Real.cos ψ ≠ 0)
    (h : (4 - endSign s * p 0) * Real.tan ψ = -(endSign s * w * p 1)) :
    planePort w θ s p = sectorPoint θ (4 - endSign s * p 0) ψ := by
  rw [Real.tan_eq_sin_div_cos, mul_div_assoc'] at h
  rw [div_eq_iff hψ] at h
  ext i
  fin_cases i <;> simp [planePort, sectorPoint, polarPlane, Real.cos_add, Real.sin_add] <;>
    field_simp
  · linear_combination Real.sin θ * h
  · linear_combination (-Real.cos θ) * h

/-- Polar coordinates that depend smoothly on a point give a smooth point. -/
lemma contDiffAt_polarPlane {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {R Φ : V → ℝ}
    {p : V} (hR : ContDiffAt ℝ ∞ R p) (hΦ : ContDiffAt ℝ ∞ Φ p) :
    ContDiffAt ℝ ∞ (fun q => polarPlane (R q) (Φ q)) p :=
  contDiffAt_euclidean.2 fun i => by
    fin_cases i
    · simpa [polarPlane] using hR.mul (Real.contDiff_cos.contDiffAt.comp p hΦ)
    · simpa [polarPlane] using hR.mul (Real.contDiff_sin.contDiffAt.comp p hΦ)

/-- The Jacobian determinant of polar coordinates that depend on a point of the plane. -/
lemma det_fderiv_polarPlane {R Φ : Plane → ℝ} {dR dΦ : Plane →L[ℝ] ℝ} {p : Plane}
    (hR : HasFDerivAt R dR p) (hΦ : HasFDerivAt Φ dΦ p) :
    LinearMap.det (fderiv ℝ (fun q => polarPlane (R q) (Φ q)) p).toLinearMap =
      R p * area !₂[dR (EuclideanSpace.single 0 1), dΦ (EuclideanSpace.single 0 1)]
        !₂[dR (EuclideanSpace.single 1 1), dΦ (EuclideanSpace.single 1 1)] := by
  set u : Plane := !₂[Real.cos (Φ p), Real.sin (Φ p)]
  set u' : Plane := !₂[-Real.sin (Φ p), Real.cos (Φ p)]
  have he : (fun q => polarPlane (R q) (Φ q)) = fun q =>
      (R q * Real.cos (Φ q)) • (EuclideanSpace.single 0 1 : Plane) +
        (R q * Real.sin (Φ q)) • (EuclideanSpace.single 1 1 : Plane) := by
    funext q; ext i; fin_cases i <;> simp [polarPlane]
  have hd : HasFDerivAt (fun q => polarPlane (R q) (Φ q))
      ((dR.smulRight u) + (R p • dΦ).smulRight u') p := by
    rw [he]
    refine (((hR.mul hΦ.cos).smul_const (EuclideanSpace.single 0 1 : Plane)).add
      ((hR.mul hΦ.sin).smul_const (EuclideanSpace.single 1 1 : Plane))).congr_fderiv ?_
    ext q i
    fin_cases i <;> simp [u, u'] <;> ring
  rw [hd.fderiv, det_eq_area]
  simp [area, u, u']
  linear_combination R p * (dR (EuclideanSpace.single 0 1) * dΦ (EuclideanSpace.single 1 1) -
    dR (EuclideanSpace.single 1 1) * dΦ (EuclideanSpace.single 0 1)) *
    Real.cos_sq_add_sin_sq (Φ p)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

namespace GraphModel

variable (Γ : GraphModel o)

/-- An angle small enough to separate the sectors of the ends at each vertex and to keep them
inside their ports. -/
lemma exists_portScale : ∃ k : ℝ, 0 < k ∧ k ≤ 1 / 24 ∧ 7 * Real.tan k < Γ.width ∧
    (∀ a, Γ.portAngle a + 8 * k < 2 * π) ∧
    ∀ a b, Γ.portAngle a < Γ.portAngle b → Γ.endPoint a = Γ.endPoint b →
      Γ.portAngle a + 8 * k < Γ.portAngle b := by
  have hlim : ∀ c x : ℝ, c < x → ∀ᶠ k in 𝓝[>] (0 : ℝ), c + 8 * k < x := fun c x h =>
    nhdsWithin_le_nhds ((isOpen_lt (show Continuous fun k : ℝ => c + 8 * k by fun_prop)
      continuous_const).mem_nhds (by simpa using h))
  have htan : ∀ᶠ k in 𝓝[>] (0 : ℝ), 7 * Real.tan k < Γ.width := by
    refine nhdsWithin_le_nhds ?_
    have : ContinuousAt (fun k : ℝ => 7 * Real.tan k) 0 :=
      continuousAt_const.mul (Real.continuousAt_tan.2 (by simp))
    exact this.preimage_mem_nhds (Iio_mem_nhds (by simpa using Γ.width_pos))
  have h : ∀ᶠ k in 𝓝[>] (0 : ℝ), 0 < k ∧ k ≤ 1 / 24 ∧ 7 * Real.tan k < Γ.width ∧
      (∀ a, Γ.portAngle a + 8 * k < 2 * π) ∧
      ∀ a b, Γ.portAngle a < Γ.portAngle b → Γ.endPoint a = Γ.endPoint b →
        Γ.portAngle a + 8 * k < Γ.portAngle b := by
    refine Filter.eventually_and.2 ⟨self_mem_nhdsWithin, Filter.eventually_and.2 ⟨
      nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num)), Filter.eventually_and.2 ⟨htan,
      Filter.eventually_and.2 ⟨eventually_all.2 fun a => hlim _ _ (Γ.portAngle_mem a).2, ?_⟩⟩⟩⟩
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    by_cases hab : Γ.portAngle a < Γ.portAngle b
    · filter_upwards [hlim _ _ hab] with k hk _ _ using hk
    · exact .of_forall fun k h => absurd h hab
  exact h.exists

/-- The half angle of the sectors of the ends. -/
def portScale : ℝ := Γ.exists_portScale.choose

lemma portScale_pos : 0 < Γ.portScale := Γ.exists_portScale.choose_spec.1

lemma portScale_le : Γ.portScale ≤ 1 / 24 := Γ.exists_portScale.choose_spec.2.1

lemma tan_portScale_lt : 7 * Real.tan Γ.portScale < Γ.width :=
  Γ.exists_portScale.choose_spec.2.2.1

lemma portAngle_add_lt (a : Γ.Edge × Bool) : Γ.portAngle a + 8 * Γ.portScale < 2 * π :=
  Γ.exists_portScale.choose_spec.2.2.2.1 a

lemma portAngle_add_lt_portAngle {a b : Γ.Edge × Bool} (h : Γ.portAngle a < Γ.portAngle b)
    (hv : Γ.endPoint a = Γ.endPoint b) : Γ.portAngle a + 8 * Γ.portScale < Γ.portAngle b :=
  Γ.exists_portScale.choose_spec.2.2.2.2 a b h hv

/-- A small multiple of the scale has cosine above `49/50`. -/
lemma lt_cos_of_abs_lt {ψ : ℝ} (h : |ψ| ≤ 4 * Γ.portScale) : 49 / 50 < Real.cos ψ := by
  have h1 : |ψ| ≤ 1 / 6 := by linarith [Γ.portScale_le]
  have h2 : ψ ^ 2 ≤ (1 / 6) ^ 2 := by rw [← sq_abs]; gcongr
  linarith [Real.one_sub_sq_div_two_le_cos (x := ψ)]

/-- An angle off an end by less than the scale lies in the window of directions. -/
lemma mem_window (a : Γ.Edge × Bool) {ψ : ℝ} (h : |ψ| ≤ 4 * Γ.portScale) :
    Γ.portAngle a + ψ ∈ Ico (-(4 * Γ.portScale)) (-(4 * Γ.portScale) + 2 * π) := by
  obtain ⟨h1, -⟩ := Γ.portAngle_mem a
  have := Γ.portAngle_add_lt a
  have := Γ.portScale_pos
  obtain ⟨h3, h4⟩ := abs_le.1 h
  constructor <;> linarith

/-- The sectors of the ends at one vertex are disjoint and have unique coordinates. -/
lemma eq_of_sectorPoint_eq {a b : Γ.Edge × Bool} (hv : Γ.endPoint a = Γ.endPoint b)
    {X X' ψ ψ' : ℝ} (hX : 0 < X) (hX' : 0 < X') (hψ : |ψ| ≤ 4 * Γ.portScale)
    (hψ' : |ψ'| ≤ 4 * Γ.portScale)
    (h : sectorPoint (Γ.portAngle a) X ψ = sectorPoint (Γ.portAngle b) X' ψ') :
    a = b ∧ X = X' ∧ ψ = ψ' := by
  have hc := (by norm_num : (0 : ℝ) < 49 / 50).trans (Γ.lt_cos_of_abs_lt hψ)
  have hc' := (by norm_num : (0 : ℝ) < 49 / 50).trans (Γ.lt_cos_of_abs_lt hψ')
  obtain ⟨hr, hφ⟩ := sectorPoint_inj hX hX' hc hc' (Γ.mem_window a hψ) (Γ.mem_window b hψ') h
  obtain ⟨l1, l2⟩ := abs_le.1 hψ
  obtain ⟨l3, l4⟩ := abs_le.1 hψ'
  have hab : a = b := by
    rcases lt_trichotomy (Γ.portAngle a) (Γ.portAngle b) with h' | h' | h'
    · linarith [Γ.portAngle_add_lt_portAngle h' hv]
    · exact Γ.eq_of_portAngle_eq hv h'
    · linarith [Γ.portAngle_add_lt_portAngle h' hv.symm]
  subst hab
  obtain rfl : ψ = ψ' := by linarith
  exact ⟨rfl, (div_left_inj' hc.ne').1 hr, rfl⟩

end GraphModel

end Canon.Skein
