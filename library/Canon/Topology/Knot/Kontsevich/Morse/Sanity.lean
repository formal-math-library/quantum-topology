import Canon.Topology.Knot.Kontsevich.Morse
import Canon.Lemmas.Kontsevich.HumpCurve
import Canon.Lemmas.Knot.CircleMap
import Canon.Models.DiagramLiftIsotopy
import Canon.Kontsevich.Normalized

/-!
# Tests of the hump

The hump `ParametrizedKnot.hump` is the closed curve `θ ↦ (cos θ, 0, sin θ + cos² θ - 1/2)` of
`ℝ³ = ℂ × ℝ`: the round circle of the vertical plane `Im z = 0`, whose top is pushed down so that
it carries two humps. The tests check what the sources say of it:

* it lies in the vertical plane `Im z = 0` (`horizontal_hump`);
* it is a Morse knot (`isMorse_hump`), and the height has exactly four critical points on it
  (`critical_hump`, `ncard_critical_hump`): two maxima, both of height `3/4`, and two minima, of
  heights `1/2` and `-3/2` (`extrema_hump`, `height_hump_extrema`, `not_isLocalMax_hump`,
  `not_isLocalMin_hump`);
* it is an unknot (`mk_hump`), and differs from the round circle of its plane, the unknot with
  one maximum and one minimum, by one more maximum and one more minimum
  (`ncard_critical_xzCircle`);
* it is the curve of `Kontsevich.hump`, the hump of the library of links (`toLink_hump`).
-/

namespace ParametrizedKnot.MorseSanity

open Set Real
open scoped ContDiff

/-! ### The curve -/

/-- The hump along the angle of its parameter: `θ ↦ (cos θ, 0, sin θ + cos² θ - 1/2)`. -/
theorem hump_exp (θ : ℝ) : hump (Circle.exp θ) = !₂[cos θ, 0, sin θ + cos θ ^ 2 - 1 / 2] := by
  show (!₂[((Circle.exp θ : Circle) : ℂ).re, 0, ((Circle.exp θ : Circle) : ℂ).im +
    ((Circle.exp θ : Circle) : ℂ).re * ((Circle.exp θ : Circle) : ℂ).re - 1 / 2] :
    EuclideanSpace ℝ (Fin 3)) = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sq]

/-- The height along the hump. -/
theorem height_hump (θ : ℝ) : hump.height θ = sin θ + cos θ ^ 2 - 1 / 2 := by
  show hump (Circle.exp θ) 2 = _
  rw [hump_exp]
  rfl

/-- The height along the hump is the function studied in the lemma file. -/
theorem height_hump_eq : hump.height = Kontsevich.humpHeight := funext height_hump

/-- The hump lies in the vertical plane `Im z = 0`: its horizontal coordinate is the real number
`cos θ`. In particular its projection to that plane has no crossing. -/
theorem horizontal_hump (θ : ℝ) : hump.horizontal θ = (cos θ : ℂ) := by
  show (⟨hump (Circle.exp θ) 0, hump (Circle.exp θ) 1⟩ : ℂ) = _
  rw [hump_exp]
  rfl

/-! ### The critical points of the height -/

/-- The hump is a Morse knot: the critical points of the height on it are nondegenerate. -/
theorem isMorse_hump : hump.IsMorse := fun θ h => by
  rw [height_hump_eq] at h ⊢
  exact Kontsevich.deriv_deriv_humpHeight_ne_zero h

/-- The critical points of the height on the hump, in a period of the parameter. -/
theorem critical_hump : {θ | θ ∈ Ico 0 (2 * π) ∧ deriv hump.height θ = 0} =
    {π / 6, π / 2, 5 * π / 6, 3 * π / 2} := by
  rw [height_hump_eq]
  exact Kontsevich.critical_humpHeight_Ico

/-- The height has exactly four critical points on the hump. -/
theorem ncard_critical_hump : {θ | θ ∈ Ico 0 (2 * π) ∧ deriv hump.height θ = 0}.ncard = 4 := by
  rw [height_hump_eq]
  exact Kontsevich.ncard_critical_humpHeight_Ico

/-- Two of the four critical points are maxima and two are minima. -/
theorem extrema_hump : IsLocalMax hump.height (π / 6) ∧ IsLocalMax hump.height (5 * π / 6) ∧
    IsLocalMin hump.height (π / 2) ∧ IsLocalMin hump.height (3 * π / 2) := by
  rw [height_hump_eq]
  exact ⟨Kontsevich.isLocalMax_humpHeight_pi_div_six,
    Kontsevich.isLocalMax_humpHeight_five_pi_div_six, Kontsevich.isLocalMin_humpHeight_pi_div_two,
    Kontsevich.isLocalMin_humpHeight_three_pi_div_two⟩

/-- The two humps have the same height `3/4`; the minimum between them has height `1/2` and the
bottom of the curve has height `-3/2`. -/
theorem height_hump_extrema : hump.height (π / 6) = 3 / 4 ∧ hump.height (5 * π / 6) = 3 / 4 ∧
    hump.height (π / 2) = 1 / 2 ∧ hump.height (3 * π / 2) = -3 / 2 := by
  rw [height_hump_eq]
  exact ⟨Kontsevich.humpHeight_pi_div_six, Kontsevich.humpHeight_five_pi_div_six,
    Kontsevich.humpHeight_pi_div_two, Kontsevich.humpHeight_three_pi_div_two⟩

/-- No point of the hump is at once a local maximum and a local minimum of the height. -/
theorem not_isLocalMax_and_isLocalMin_hump (θ : ℝ) :
    ¬ (IsLocalMax hump.height θ ∧ IsLocalMin hump.height θ) := by
  rintro ⟨hmax, hmin⟩
  have hconst : hump.height =ᶠ[nhds θ] fun _ => hump.height θ := by
    filter_upwards [hmax, hmin] with s h1 h2 using le_antisymm h1 h2
  have h1 : deriv hump.height =ᶠ[nhds θ] fun _ => 0 := by
    filter_upwards [hconst.deriv] with s hs
    rw [hs]
    simp
  have hd : deriv (deriv hump.height) θ = 0 := by
    rw [h1.deriv_eq]
    simp
  exact isMorse_hump θ hmax.deriv_eq_zero hd

/-- The two minima are not maxima. -/
theorem not_isLocalMax_hump :
    ¬ IsLocalMax hump.height (π / 2) ∧ ¬ IsLocalMax hump.height (3 * π / 2) :=
  ⟨fun h => not_isLocalMax_and_isLocalMin_hump _ ⟨h, extrema_hump.2.2.1⟩,
    fun h => not_isLocalMax_and_isLocalMin_hump _ ⟨h, extrema_hump.2.2.2⟩⟩

/-- The two maxima are not minima. -/
theorem not_isLocalMin_hump :
    ¬ IsLocalMin hump.height (π / 6) ∧ ¬ IsLocalMin hump.height (5 * π / 6) :=
  ⟨fun h => not_isLocalMax_and_isLocalMin_hump _ ⟨extrema_hump.1, h⟩,
    fun h => not_isLocalMax_and_isLocalMin_hump _ ⟨extrema_hump.2.1, h⟩⟩

/-! ### The hump is an unknot -/

/-- The circle `(Re z, Im z, 0)` is turned about the first axis into the vertical plane
while the top is pushed down: at `u = 0` the plane circle, at `u = 1` the hump. -/
noncomputable def humpFamily (u : ℝ) (z : Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(z : ℂ).re, cos (u * (π / 2)) * (z : ℂ).im,
    sin (u * (π / 2)) * ((z : ℂ).im + (z : ℂ).re * (z : ℂ).re - 1 / 2)]

/-- The family along the angle of the parameter. -/
theorem humpFamily_exp (u θ : ℝ) :
    humpFamily u (Circle.exp θ) = Kontsevich.humpFamily u θ := by
  show (!₂[((Circle.exp θ : Circle) : ℂ).re, cos (u * (π / 2)) * ((Circle.exp θ : Circle) : ℂ).im,
    sin (u * (π / 2)) * (((Circle.exp θ : Circle) : ℂ).im +
      ((Circle.exp θ : Circle) : ℂ).re * ((Circle.exp θ : Circle) : ℂ).re - 1 / 2)] :
    EuclideanSpace ℝ (Fin 3)) = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, ← sq]
  rfl

/-- The hump is an unknot: it is isotopic, through knots, to the round circle of the plane. -/
theorem mk_hump : KnotType.mk hump = KnotType.unknot := by
  refine (DiagramLiftIsotopy.knotType_mk_eq_of_family humpFamily (fun u z w h => ?_) ?_
    (fun u t => ?_) (a := 0) (b := 1) (f := standardCircle) (g := hump) (fun z => ?_)
    (fun z => ?_)).symm
  · rw [← Circle.exp_arg z, ← Circle.exp_arg w] at h ⊢
    rw [humpFamily_exp, humpFamily_exp] at h
    obtain ⟨k, hk⟩ := Kontsevich.humpFamily_injective h
    exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
  · simp only [humpFamily_exp]
    exact Kontsevich.contDiff_humpFamily
  · simp only [humpFamily_exp]
    exact Kontsevich.deriv_humpFamily_ne_zero u t
  · show humpFamily 0 z = !₂[(z : ℂ).re, (z : ℂ).im, 0]
    simp [humpFamily]
  · show humpFamily 1 z = !₂[(z : ℂ).re, 0, (z : ℂ).im + (z : ℂ).re * (z : ℂ).re - 1 / 2]
    simp [humpFamily]

/-- The round circle of the plane `Im z = 0`, the unknot in its position with one maximum and one
minimum, has two critical points of the height: the hump has one more maximum and one more
minimum. -/
theorem ncard_critical_xzCircle :
    {θ | θ ∈ Ico 0 (2 * π) ∧ deriv DiagramLiftIsotopy.xzCircle.height θ = 0}.ncard = 2 := by
  have hh : DiagramLiftIsotopy.xzCircle.height = sin := funext fun θ => by
    show DiagramLiftIsotopy.xzCircle (Circle.exp θ) 2 = _
    rw [DiagramLiftIsotopy.xzCircle_apply, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rfl
  have hpi := pi_pos
  have hset : {θ | θ ∈ Ico 0 (2 * π) ∧ deriv DiagramLiftIsotopy.xzCircle.height θ = 0} =
      {π / 2, 3 * π / 2} := by
    ext θ
    rw [hh, Real.deriv_sin]
    simp only [mem_ofPred_eq, mem_Ico, mem_insert_iff, mem_singleton_iff, cos_eq_zero_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, k, rfl⟩
      have hk0 : (-1 : ℝ) < 2 * k + 1 := by
        by_contra hc
        nlinarith
      have hk1 : (2 * k + 1 : ℝ) < 4 := by
        by_contra hc
        nlinarith
      have hk0' : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < k)
      have hk1' : k < 2 := by exact_mod_cast (by linarith : (k : ℝ) < 2)
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · left; push_cast; ring
      · right; push_cast; ring
    · rintro (rfl | rfl)
      · exact ⟨⟨by positivity, by linarith⟩, 0, by push_cast; ring⟩
      · exact ⟨⟨by positivity, by linarith⟩, 1, by push_cast; ring⟩
  rw [hset, ncard_pair (by intro h; linarith)]

/-! ### The two parts of the library -/

/-- The hump of the library of links, `Kontsevich.hump`, is the same curve. -/
theorem toLink_hump : hump.toLink = Kontsevich.hump := by
  ext i t
  rw [toLink_apply, hump_exp]
  rfl

end ParametrizedKnot.MorseSanity
