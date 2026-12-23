/-
The twists about the two seams of the torus with two round holes, after a quarter turn.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.HoledTorus.Seams

/-!
# The seams turned by a quarter

The quarter turn `(x, y) ↦ (1/2 - y, x)` of the flat torus keeps the two round holes and carries
the seams `x = 1/2` and `x = 0` to the lines `y = 1/2` and `y = 0`.  The shears of the bands of
half width `1/10` about these lines are Dehn twists.

## Main definitions

* `StatementNotions.HoledTorus.quarterTurn`
* `StatementNotions.HoledTorus.upperTwist`, `lowerTwist`: the twists.

## Main results

* `StatementNotions.HoledTorus.isDiscHomeo_quarterTurn`
* `StatementNotions.HoledTorus.isTwistAlong_upperTwist`, `isTwistAlong_lowerTwist`
-/

open Set Metric
open BordismB.ParametrizedSurface BordismPresentation.ModularFunctor

noncomputable section

namespace StatementNotions.HoledTorus

/-! ### The holes on the torus -/

/-- Both coordinates of the centre of a hole. -/
def centre : Unit ⊕ Unit → ℝ := Sum.elim (fun _ => -(1 / 4)) fun _ => 1 / 4

variable (u : Circle)

theorem torusDisc_holes (i : Unit ⊕ Unit) (z : ℂ) : torusDisc (holes u) i z =
    torusPoint (centre i + centre i * Complex.I + u * z / 10) := by
  rcases i with i | i
  · show torusPoint ((leftHole u).disc i z - 1 / 2) = _
    congr 1
    simp only [roundHole, centre, Sum.elim_inl]
    push_cast
    ring
  · show torusPoint ((rightHole u).disc i z + ((1 / 2 : ℝ) : ℂ) - 1 / 2) = _
    congr 1
    simp only [roundHole, centre, Sum.elim_inr]
    push_cast
    ring

/-- The points of the holes are near the centres. -/
theorem abs_re_le_and_abs_im_le {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    |(u * z / 10 : ℂ).re| ≤ 1 / 10 ∧ |(u * z / 10 : ℂ).im| ≤ 1 / 10 := by
  have h : ‖(u * z / 10 : ℂ)‖ ≤ 1 / 10 := by
    rw [norm_div, norm_mul, Circle.norm_coe, one_mul, Complex.norm_ofNat]
    linarith [mem_closedBall_zero_iff.1 hz]
  exact ⟨(Complex.abs_re_le_norm _).trans h, (Complex.abs_im_le_norm _).trans h⟩

/-- The bands about the two lines avoid the holes. -/
theorem torusDisc_one_ne (i : Unit ⊕ Unit) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) {y : ℝ}
    (hy : y ∈ Icc (2 / 5 : ℝ) (3 / 5) ∨ y ∈ Icc (9 / 10 : ℝ) (11 / 10)) :
    torusDisc (holes u) i z 1 ≠ (y : AddCircle (1 : ℝ)) := by
  intro h
  have h2 := abs_le.1 (abs_re_le_and_abs_im_le u hz).2
  rw [torusDisc_holes, torusPoint_eq_coordPoint, coordPoint_one, ← sub_eq_zero,
    ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  have e : (centre i + centre i * Complex.I + u * z / 10 : ℂ).im =
      centre i + (u * z / 10 : ℂ).im := by simp
  rw [e, zsmul_eq_mul, mul_one] at hn
  have hc : centre i = -(1 / 4) ∨ centre i = 1 / 4 := by rcases i with i | i <;> simp [centre]
  have hlt : -2 < n ∧ n < 0 := ⟨by
    exact_mod_cast (show (-2 : ℝ) < n by rcases hc with h | h <;> rcases hy with ⟨_, _⟩ | ⟨_, _⟩ <;>
      linarith), by
    exact_mod_cast (show (n : ℝ) < 0 by rcases hc with h | h <;> rcases hy with ⟨_, _⟩ | ⟨_, _⟩ <;>
      linarith)⟩
  obtain rfl : n = -1 := by omega
  push_cast at hn
  rcases hc with h | h <;> rcases hy with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-! ### The quarter turn -/

/-- The quarter turn of the torus about the point `(1/4, 1/4)`. -/
def quarterTurn : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2 where
  toFun q := coordPoint (((1 / 2 : ℝ) : AddCircle (1 : ℝ)) - q 1) (q 0)
  invFun q := coordPoint (q 1) (((1 / 2 : ℝ) : AddCircle (1 : ℝ)) - q 0)
  left_inv q := by
    simp only [coordPoint_zero, coordPoint_one, sub_sub_cancel, coordPoint_eta]
  right_inv q := by
    simp only [coordPoint_zero, coordPoint_one, sub_sub_cancel, coordPoint_eta]
  continuous_toFun :=
    continuous_coordPoint ((continuous_const (y := ((1 / 2 : ℝ) : AddCircle (1 : ℝ)))).sub
      (continuous_apply 1)) (continuous_apply 0)
  continuous_invFun :=
    continuous_coordPoint (continuous_apply 1)
      ((continuous_const (y := ((1 / 2 : ℝ) : AddCircle (1 : ℝ)))).sub (continuous_apply 0))

theorem quarterTurn_torusPoint (ζ : ℂ) :
    quarterTurn (torusPoint ζ) = torusPoint (Complex.I * ζ + 1 / 2) := by
  rw [torusPoint_eq_coordPoint (_ + _)]
  have h1 : (Complex.I * ζ + 1 / 2 : ℂ).re = 1 / 2 - ζ.im := by simp; ring
  have h2 : (Complex.I * ζ + 1 / 2 : ℂ).im = ζ.re := by simp
  rw [h1, h2]
  rfl

/-- The imaginary unit as a number of norm one. -/
def quarter : Circle :=
  ⟨Complex.I, mem_sphere_zero_iff_norm.2 Complex.norm_I⟩

/-- The quarter turn keeps the holes and turns their parameters. -/
theorem isDiscHomeo_quarterTurn : IsDiscHomeo (S := torus (holes 1)) (T := torus (holes quarter))
    (_root_.Equiv.refl _) quarterTurn := by
  have : ConnectedSpace (torus (holes 1)).surface.carrier := connectedSpace_torus
  refine isDiscHomeo_of_disc (.inl ()) fun i z _ => ?_
  refine (congrArg quarterTurn (torusDisc_holes 1 i z)).trans ((quarterTurn_torusPoint _).trans
    (Eq.trans ?_ (torusDisc_holes quarter i z).symm))
  have hq : (quarter : ℂ) = Complex.I := rfl
  rw [hq, Circle.coe_one, torusPoint_eq_iff]
  rcases i with i | i
  · refine ⟨⟨-1, ?_⟩, 0, ?_⟩
    · simp [centre]
      ring
    · simp [centre]
  · refine ⟨⟨0, ?_⟩, 0, ?_⟩
    · simp [centre]
      ring
    · simp [centre]

theorem image_quarterTurn (a : AddCircle (1 : ℝ)) :
    quarterTurn '' {q | q 0 = a} = {q | q 1 = a} := by
  ext q
  refine ⟨?_, fun h => ⟨quarterTurn.symm q, h, quarterTurn.apply_symm_apply q⟩⟩
  rintro ⟨p, hp, rfl⟩
  exact hp

/-! ### The twists -/

/-- The twist about the line `y = 1/2`. -/
def upperTwist : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2 :=
  bandShear (δ := 1 / 10) (by norm_num) (by norm_num)

/-- The translation of the torus by `1/2` along the columns. -/
def raise : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2 where
  toFun q := coordPoint (q 0) (q 1 + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)))
  invFun q := coordPoint (q 0) (q 1 - ((1 / 2 : ℝ) : AddCircle (1 : ℝ)))
  left_inv q := by
    simp only [coordPoint_zero, coordPoint_one, add_sub_cancel_right, coordPoint_eta]
  right_inv q := by
    simp only [coordPoint_zero, coordPoint_one, sub_add_cancel, coordPoint_eta]
  continuous_toFun :=
    continuous_coordPoint (continuous_apply 0) ((continuous_apply 1).add continuous_const)
  continuous_invFun :=
    continuous_coordPoint (continuous_apply 0) ((continuous_apply 1).sub continuous_const)

theorem preserves_raise : (Manifold.FlatTorus.orientation 2).HomeomorphPreserves
    (Manifold.FlatTorus.orientation 2) raise := by
  have := connectedSpace_torus
  refine homeomorphPreserves_of_preservesOrientationAt continuous_torusPoint.continuousAt
    (preservesOrientationAt_torusPoint 0) ?_
  refine ((preservesOrientationAt_torusPoint _).comp_right (g := fun ζ => 1 * ζ + Complex.I / 2)
    (BordismPresentation.GenusZero.isOrientationPreservingAt_affine one_ne_zero _ 0)).congr
      (Filter.Eventually.of_forall fun ζ => ?_)
  have h1 : (1 * ζ + Complex.I / 2 : ℂ).re = ζ.re := by simp
  have h2 : (1 * ζ + Complex.I / 2 : ℂ).im = ζ.im + 1 / 2 := by simp
  refine (torusPoint_eq_coordPoint (1 * ζ + Complex.I / 2)).trans ?_
  rw [h1, h2]
  rfl

theorem image_raise : raise '' {q | q 1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ))} = {q | q 1 = 0} := by
  have h : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [← AddCircle.coe_add, AddCircle.coe_eq_zero_iff]
    exact ⟨1, by norm_num⟩
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (congrArg (· + ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) hp).trans h
  · intro hq
    refine ⟨raise.symm q, ?_, raise.apply_symm_apply q⟩
    show q 1 - ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = _
    rw [sub_eq_iff_eq_add, h]
    exact hq

/-- The twist about the line `y = 0`. -/
def lowerTwist : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2 :=
  raise.symm.trans (upperTwist.trans raise)

theorem isTwistAlong_upperTwist : (torus (holes u)).IsTwistAlong
    {q | q 1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ))} upperTwist := by
  refine ⟨bandAnnulus (1 / 10), continuousOn_bandAnnulus,
    injOn_bandAnnulus (by norm_num) (by norm_num), fun z hz => ?_, fun z hz hmem => ?_,
    image_sphere_bandAnnulus, fun z hz => bandShear_bandAnnulus (by norm_num) (by norm_num) hz,
    fun q hq => bandShear_of_notMem (by norm_num) (by norm_num) hq⟩
  · exact preservesOrientationAt_bandAnnulus (by norm_num) fun h => hz.2 (by simp [h])
  · obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 hmem
    obtain ⟨h1, h2⟩ := height_mem_of_mem_annulus (δ := 1 / 10) (by norm_num) hz
    exact torusDisc_one_ne u i hw (Or.inl ⟨by linarith, by linarith⟩) (congrFun e 1)

theorem isTwistAlong_lowerTwist : (torus (holes u)).IsTwistAlong {q | q 1 = 0} lowerTwist := by
  refine ⟨fun z => raise (bandAnnulus (1 / 10) z),
    raise.continuous.comp_continuousOn continuousOn_bandAnnulus,
    raise.injective.comp_injOn (injOn_bandAnnulus (by norm_num) (by norm_num)),
    fun z hz => ?_, fun z hz hmem => ?_, ?_, fun z hz => ?_, fun q hq => ?_⟩
  · have hz0 : z ≠ 0 := fun h => hz.2 (by simp [h])
    exact (preservesOrientationAt_bandAnnulus (by norm_num) hz0).comp_homeomorph
      (continuousAt_bandAnnulus hz0) preserves_raise
  · obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 hmem
    obtain ⟨h1, h2⟩ := height_mem_of_mem_annulus (δ := 1 / 10) (by norm_num) hz
    refine torusDisc_one_ne u i hw (y := 1 / 2 + 1 / 10 * (2 * ‖z‖ - 3) + 1 / 2)
      (Or.inr ⟨by linarith, by linarith⟩) ((congrFun e 1).trans ?_)
    rw [AddCircle.coe_add]
    rfl
  · exact (image_image raise (bandAnnulus (1 / 10)) _).symm.trans
      ((congrArg _ image_sphere_bandAnnulus).trans image_raise)
  · show raise (upperTwist (raise.symm (raise _))) = _
    rw [raise.symm_apply_apply]
    exact congrArg raise (bandShear_bandAnnulus (by norm_num) (by norm_num) hz)
  · obtain ⟨p, rfl⟩ := raise.surjective q
    show raise (upperTwist (raise.symm (raise p))) = raise p
    rw [raise.symm_apply_apply]
    exact congrArg raise (bandShear_of_notMem (by norm_num) (by norm_num)
      fun ⟨z, hz, e⟩ => hq ⟨z, hz, congrArg raise e⟩)

end StatementNotions.HoledTorus

end
