/-
A figure-eight curve in the closed half-plane and its class in the skein module.
-/
import Canon.Skein.DiagramSkein.Witnesses.Circle
import Canon.Lemmas.SurfaceDiagram.Bracket
import Canon.Lemmas.SurfaceDiagram.FigureEight

/-!
# The figure-eight curve and the kink value

The figure-eight curve of the closed half-plane, a closed curve with one double point, and the
two link diagrams `inner` and `outer` that it carries, according to the pair of opposite corners
marked at the double point, are those of `Canon.Lemmas.SurfaceDiagram.FigureEight`: with
`ξ = x₀ - 7` and `η = x₁` the curve is `η² = profile ξ`, and its double point is `(7, 0)`.

Smoothing the crossing in the explicit chart `nodeChart` gives the curve `curveH`, one closed
curve through both lobes, and the curve `curveV`, two closed curves, one in each lobe.  All three
closed curves are parametrised by the circle, and every loop in the half-plane is contractible,
so the Kauffman relation and the loop relation compute the class of the figure-eight in the skein
module: it is `-A⁻³` times a round circle when the marked corners are inside the lobes and `-A³`
times a round circle when they are outside.  These are the values of a kink in the Kauffman bracket.

## Main definitions and results

* `Skein.SurfaceDiagram.FigureEight.isContractibleCurve_curveH`, `curveV_eq`,
  `isContractibleCurve_sideCurve`: the smoothings are made of one and of two trivial loops.
* `Skein.SurfaceDiagram.FigureEight.mk_inner`, `mk_outer`: the kink values.
* `Skein.SurfaceDiagram.FigureEight.not_isotopic_inner_outer`: the two diagrams are not isotopic.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.SurfaceDiagram.FigureEight

variable (ε : ℝ) (hε : ε * ε = 1) (B : Set (EuclideanHalfSpace 2))

/-! ### The class of a crossing-free diagram made of trivial loops -/

section Loops

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}
  (R : Type*) [CommRing R] (A : Rˣ)

/-- Two link diagrams without curves are equal. -/
theorem eq_of_carrier_eq_empty [IsManifold (𝓡∂ 2) ∞ F] {D D' : SurfaceDiagram B} (h : D.carrier = ∅)
    (h' : D'.carrier = ∅) : D = D' := by
  refine ext' (h.trans h'.symm) (funext fun p => ?_)
  rw [D.mark_eq_false_of_notMem fun hp => by simpa [h] using D.crossings_subset hp,
    D'.mark_eq_false_of_notMem fun hp => by simpa [h'] using D'.crossings_subset hp]

/-- In the skein module, a link diagram without crossings whose curve is one contractible loop
is `-(A² + A⁻²)` times the empty diagram. -/
theorem mk_eq_smul_of_isContractibleCurve [IsManifold (𝓡∂ 2) ∞ F]
    {X E₀ : SurfaceDiagram B} (hX : X.crossings = ∅)
    (hC : Surface.IsContractibleCurve X.carrier) (hE : E₀.carrier = ∅) :
    DiagramSkeinModule.mk R A X =
      (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
        DiagramSkeinModule.mk R A E₀ := by
  have hconn : IsConnected X.carrier := hC.isSimpleClosedCurve.isConnected
  obtain ⟨p, hp⟩ := hconn.nonempty
  have hl : loops Surface.IsContractibleCurve X = {X.carrier} := by
    ext C
    rw [mem_singleton_iff]
    constructor
    · rintro ⟨q, hq, rfl, -, -⟩
      exact hconn.isPreconnected.connectedComponentIn hq
    · rintro rfl
      exact ⟨p, hp, (hconn.isPreconnected.connectedComponentIn hp).symm, hC,
        by rw [hX]; exact disjoint_empty _⟩
  have hs : (strip Surface.IsContractibleCurve X).carrier = ∅ := by
    rw [carrier_strip, hl, sUnion_singleton, sdiff_self]
  rw [DiagramSkeinModule.mk_eq_pow_smul_strip R A 1 X hX (by rw [hl, ncard_singleton]), pow_one,
    eq_of_carrier_eq_empty hs hE]

/-- In the skein module, a link diagram without crossings whose curves are two disjoint
contractible loops is `(A² + A⁻²)²` times the empty diagram. -/
theorem mk_eq_smul_of_isContractibleCurve_union [IsManifold (𝓡∂ 2) ∞ F]
    [T2Space F] {X E₀ : SurfaceDiagram B}
    (hX : X.crossings = ∅) {K₁ K₂ : Set F} (hK : X.carrier = K₁ ∪ K₂)
    (h₁ : Surface.IsContractibleCurve K₁) (h₂ : Surface.IsContractibleCurve K₂)
    (hd : Disjoint K₁ K₂) (hE : E₀.carrier = ∅) :
    DiagramSkeinModule.mk R A X =
      (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) ^ 2 •
        DiagramSkeinModule.mk R A E₀ := by
  have hc₁ : IsConnected K₁ := h₁.isSimpleClosedCurve.isConnected
  have hc₂ : IsConnected K₂ := h₂.isSimpleClosedCurve.isConnected
  have hcl₁ : IsClosed K₁ := h₁.isSimpleClosedCurve.isCompact.isClosed
  have hcl₂ : IsClosed K₂ := h₂.isSimpleClosedCurve.isCompact.isClosed
  obtain ⟨p₁, hp₁⟩ := hc₁.nonempty
  obtain ⟨p₂, hp₂⟩ := hc₂.nonempty
  have hcomp₁ : ∀ q ∈ K₁, connectedComponentIn X.carrier q = K₁ := fun q hq => by
    rw [hK]
    exact connectedComponentIn_union_left hc₁.isPreconnected hcl₁ hcl₂ hd hq
  have hcomp₂B : ∀ q ∈ K₂, connectedComponentIn X.carrier q = K₂ := fun q hq => by
    rw [hK, union_comm]
    exact connectedComponentIn_union_left hc₂.isPreconnected hcl₂ hcl₁ hd.symm hq
  have hl : loops Surface.IsContractibleCurve X = {K₁, K₂} := by
    ext C
    rw [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨q, hq, rfl, -, -⟩
      rw [hK] at hq
      rcases hq with hq | hq
      · exact Or.inl (hcomp₁ q hq)
      · exact Or.inr (hcomp₂B q hq)
    · rintro (rfl | rfl)
      · exact ⟨p₁, hK ▸ Or.inl hp₁, (hcomp₁ p₁ hp₁).symm, h₁, by rw [hX]; exact disjoint_empty _⟩
      · exact ⟨p₂, hK ▸ Or.inr hp₂, (hcomp₂B p₂ hp₂).symm, h₂, by rw [hX]; exact disjoint_empty _⟩
  have hne : K₁ ≠ K₂ := fun h => Set.disjoint_left.1 hd hp₁ (h ▸ hp₁)
  have hs : (strip Surface.IsContractibleCurve X).carrier = ∅ := by
    rw [carrier_strip, hl, sUnion_pair, hK, sdiff_self]
  rw [DiagramSkeinModule.mk_eq_pow_smul_strip R A 2 X hX (by rw [hl, ncard_pair hne]),
    eq_of_carrier_eq_empty hs hE]

end Loops

/-! ### Closed curves parametrised by the circle -/

/-- The coordinates of a unit complex number. -/
theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  nlinarith

/-- The real part of a unit complex number lies between `-1` and `1`. -/
theorem abs_re_le_one (z : Circle) : |(z : ℂ).re| ≤ 1 :=
  abs_le_one_iff_mul_self_le_one.2 (by nlinarith [re_sq_add_im_sq z, sq_nonneg (z : ℂ).im])

/-- The unit complex number with given coordinates. -/
def circleMk (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) : Circle :=
  ⟨⟨u, v⟩, mem_sphere_zero_iff_norm.2 (by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp only
    rw [h, Real.sqrt_one])⟩

/-- The real part of the unit complex number with given coordinates. -/
@[simp]
theorem circleMk_re (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) : (circleMk u v h : ℂ).re = u :=
  rfl

/-- The imaginary part of the unit complex number with given coordinates. -/
@[simp]
theorem circleMk_im (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) : (circleMk u v h : ℂ).im = v :=
  rfl

/-- Two unit complex numbers with the same real part, whose imaginary parts are both nonnegative
or both negative, are equal. -/
theorem circle_ext_of_re_eq {z w : Circle} (hre : (z : ℂ).re = (w : ℂ).re)
    (him : 0 ≤ (z : ℂ).im ↔ 0 ≤ (w : ℂ).im) : z = w := by
  have hz := re_sq_add_im_sq z
  have hw := re_sq_add_im_sq w
  have h2 : (z : ℂ).im ^ 2 = (w : ℂ).im ^ 2 := by rw [hre] at hz; linarith
  refine Circle.ext (Complex.ext hre ?_)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
  · exact h
  · by_cases h0 : 0 ≤ (z : ℂ).im
    · have := him.1 h0
      linarith
    · have := mt him.2 h0
      linarith

/-- Two unit complex numbers with the same imaginary part and negative real parts are equal. -/
theorem circle_ext_of_im_eq {z w : Circle} (him : (z : ℂ).im = (w : ℂ).im)
    (hz0 : (z : ℂ).re < 0) (hw0 : (w : ℂ).re < 0) : z = w := by
  have hz := re_sq_add_im_sq z
  have hw := re_sq_add_im_sq w
  have h2 : (z : ℂ).re ^ 2 = (w : ℂ).re ^ 2 := by rw [him] at hz; linarith
  refine Circle.ext (Complex.ext ?_ him)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
  · exact h
  · linarith

/-- The function on the circle equal to `f (re z)` on the upper half circle and to `-f (re z)`
on the lower half. -/
def signed (f : ℝ → ℝ) (z : Circle) : ℝ :=
  if 0 ≤ (z : ℂ).im then f (z : ℂ).re else -f (z : ℂ).re

/-- The square of the signed function of `f` is the square of `f`. -/
theorem signed_sq (f : ℝ → ℝ) (z : Circle) : signed f z ^ 2 = f (z : ℂ).re ^ 2 := by
  unfold signed
  split_ifs <;> ring

/-- On the upper half circle the signed function of `f` is `f`. -/
theorem signed_of_nonneg (f : ℝ → ℝ) {z : Circle} (h : 0 ≤ (z : ℂ).im) :
    signed f z = f (z : ℂ).re :=
  if_pos h

/-- On the open lower half circle the signed function of `f` is `-f`. -/
theorem signed_of_neg (f : ℝ → ℝ) {z : Circle} (h : (z : ℂ).im < 0) :
    signed f z = -f (z : ℂ).re :=
  if_neg (not_le.2 h)

/-- The real part is a continuous function on the circle. -/
theorem continuous_circle_re : Continuous fun z : Circle => (z : ℂ).re :=
  Complex.continuous_re.comp continuous_subtype_val

/-- The imaginary part is a continuous function on the circle. -/
theorem continuous_circle_im : Continuous fun z : Circle => (z : ℂ).im :=
  Complex.continuous_im.comp continuous_subtype_val

/-- The signed function of a continuous function that vanishes at `1` and `-1` is continuous. -/
theorem continuous_signed {f : ℝ → ℝ} (hf : Continuous f) (h1 : f 1 = 0) (h2 : f (-1) = 0) :
    Continuous (signed f) := by
  refine Continuous.if_le (hf.comp continuous_circle_re) (hf.comp continuous_circle_re).neg
    continuous_const continuous_circle_im fun z hz => ?_
  have h := re_sq_add_im_sq z
  rw [← hz] at h
  rcases sq_eq_one_iff.1 (by linarith : (z : ℂ).re ^ 2 = 1) with h' | h'
  · simp [h', h1]
  · simp [h', h2]

/-- Where `f` is positive, the signed function of `f` separates the two half circles. -/
theorem nonneg_iff_of_signed_eq {f : ℝ → ℝ} {z w : Circle} (hre : (z : ℂ).re = (w : ℂ).re)
    (hf : 0 < f (z : ℂ).re) (h : signed f z = signed f w) :
    0 ≤ (z : ℂ).im ↔ 0 ≤ (w : ℂ).im := by
  unfold signed at h
  rw [← hre] at h
  constructor
  · intro hz
    by_contra hw
    rw [if_pos hz, if_neg hw] at h
    linarith
  · intro hw
    by_contra hz
    rw [if_neg hz, if_pos hw] at h
    linarith

/-! ### The closed curve `η² = P ξ` -/

section Lens

variable (P : ℝ → ℝ) (hP : Continuous P) (h1 : P 6 = 0) (h2 : P (-6) = 0)

/-- The parametrisation by the circle of the curve `η² = P ξ`, where `ξ = x₀ - 7` and `η = x₁`,
for a function `P` that vanishes at `6` and `-6`: the unit complex number `z` is sent to the
point with `ξ = 6 re z` and `η = ± √(P ξ)`, the sign being that of the imaginary part of `z`. -/
def lensLoop : C(Circle, EuclideanHalfSpace 2) where
  toFun z := ⟨!₂[7 + 6 * (z : ℂ).re, signed (fun u => √(P (6 * u))) z], by
    have h := (abs_le.1 (abs_re_le_one z)).1
    simp only [Matrix.cons_val_zero]
    linarith⟩
  continuous_toFun := by
    have hs : Continuous (signed fun u => √(P (6 * u))) :=
      continuous_signed (by fun_prop) (by simp [h1]) (by simp [h2])
    have hre := continuous_circle_re
    exact Continuous.subtype_mk (by fun_prop) _

/-- The point of the curve `η² = P ξ` with parameter `z`. -/
theorem lensLoop_apply_val (z : Circle) :
    (lensLoop P hP h1 h2 z).1 = !₂[7 + 6 * (z : ℂ).re, signed (fun u => √(P (6 * u))) z] :=
  rfl

variable {P}

/-- The parametrisation of the curve `η² = P ξ` is injective when `P` is positive between `-6`
and `6`. -/
theorem lensLoop_injective (hpos : ∀ ξ, ξ ^ 2 < 36 → 0 < P ξ) :
    Function.Injective (lensLoop P hP h1 h2) := by
  intro z w hzw
  have h := congrArg Subtype.val hzw
  rw [lensLoop_apply_val, lensLoop_apply_val] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1'
  have hre : (z : ℂ).re = (w : ℂ).re := by linarith
  by_cases hlt : (z : ℂ).re ^ 2 < 1
  · refine circle_ext_of_re_eq hre (nonneg_iff_of_signed_eq hre ?_ h1')
    exact Real.sqrt_pos.2 (hpos _ (by nlinarith))
  · have hz := re_sq_add_im_sq z
    have hw := re_sq_add_im_sq w
    have hz0 : (z : ℂ).im = 0 := by
      have : (z : ℂ).im ^ 2 ≤ 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
    have hw0 : (w : ℂ).im = 0 := by
      have : (w : ℂ).im ^ 2 ≤ 0 := by rw [hre] at hlt; linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
    exact Circle.ext (Complex.ext hre (hz0.trans hw0.symm))

/-- The parametrisation covers exactly the curve `η² = P ξ` when `P` is positive between `-6`
and `6` and negative beyond. -/
theorem range_lensLoop (hpos : ∀ ξ, ξ ^ 2 < 36 → 0 < P ξ) (hneg : ∀ ξ, 36 < ξ ^ 2 → P ξ < 0) :
    range (lensLoop P hP h1 h2) = {x | x.1 1 ^ 2 = P (x.1 0 - 7)} := by
  have hnn : ∀ ξ, ξ ^ 2 ≤ 36 → 0 ≤ P ξ := by
    intro ξ hξ
    rcases hξ.lt_or_eq with h | h
    · exact (hpos ξ h).le
    · have h6 : ξ = 6 ∨ ξ = -6 := by
        have h' : (ξ - 6) * (ξ + 6) = 0 := by linarith
        rcases mul_eq_zero.1 h' with h'' | h''
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      rcases h6 with rfl | rfl
      · exact h1.ge
      · exact h2.ge
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    show (lensLoop P hP h1 h2 z).1 1 ^ 2 = P ((lensLoop P hP h1 h2 z).1 0 - 7)
    rw [lensLoop_apply_val]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hz := (abs_le.1 (abs_re_le_one z))
    rw [signed_sq, Real.sq_sqrt (hnn _ (by nlinarith [hz.1, hz.2])), add_sub_cancel_left]
  · intro hx
    have hx' : x.1 1 ^ 2 = P (x.1 0 - 7) := hx
    have h36 : (x.1 0 - 7) ^ 2 ≤ 36 := by
      by_contra hlt
      have := hneg _ (not_le.1 hlt)
      linarith [sq_nonneg (x.1 1)]
    set u : ℝ := (x.1 0 - 7) / 6 with hu
    have hu1 : 0 ≤ 1 - u ^ 2 := by rw [hu]; nlinarith
    have hsq : √(1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt hu1
    have hPu : P (6 * u) = x.1 1 ^ 2 := by rw [hx', hu]; congr 1; ring
    by_cases hη : 0 ≤ x.1 1
    · refine ⟨circleMk u (√(1 - u ^ 2)) (by rw [hsq]; ring), ?_⟩
      apply Subtype.ext
      rw [lensLoop_apply_val, signed_of_nonneg _ (by simp [Real.sqrt_nonneg])]
      ext i
      fin_cases i
      · show 7 + 6 * u = x.1 0
        rw [hu]
        ring
      · show √(P (6 * u)) = x.1 1
        rw [hPu, Real.sqrt_sq hη]
    · have hη' : x.1 1 < 0 := not_le.1 hη
      have hlt : u ^ 2 < 1 := by
        by_contra hge
        have h36' : (x.1 0 - 7) ^ 2 = 36 := by
          rw [hu] at hge
          nlinarith
        have hP0 : P (x.1 0 - 7) = 0 := by
          have h6 : x.1 0 - 7 = 6 ∨ x.1 0 - 7 = -6 := by
            have h' : (x.1 0 - 7 - 6) * (x.1 0 - 7 + 6) = 0 := by linarith
            rcases mul_eq_zero.1 h' with h'' | h''
            · exact Or.inl (by linarith)
            · exact Or.inr (by linarith)
          rcases h6 with h6 | h6
          · rw [h6, h1]
          · rw [h6, h2]
        rw [hP0] at hx'
        have : x.1 1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 hx'
        linarith
      have hpos' : 0 < √(1 - u ^ 2) := Real.sqrt_pos.2 (by linarith)
      refine ⟨circleMk u (-√(1 - u ^ 2)) (by rw [neg_sq, hsq]; ring), ?_⟩
      apply Subtype.ext
      rw [lensLoop_apply_val, signed_of_neg _ (by simpa using hpos')]
      ext i
      fin_cases i
      · show 7 + 6 * u = x.1 0
        rw [hu]
        ring
      · show -√(P (6 * u)) = x.1 1
        rw [hPu, Real.sqrt_sq_eq_abs, abs_of_neg hη', neg_neg]

include hP h1 h2 in
/-- The curve `η² = P ξ` is a contractible closed curve of the half-plane when `P` is continuous,
positive between `-6` and `6`, zero at `-6` and `6` and negative beyond. -/
theorem isContractibleCurve_setOf_sq_eq (hpos : ∀ ξ, ξ ^ 2 < 36 → 0 < P ξ)
    (hneg : ∀ ξ, 36 < ξ ^ 2 → P ξ < 0) :
    Surface.IsContractibleCurve {x : EuclideanHalfSpace 2 | x.1 1 ^ 2 = P (x.1 0 - 7)} := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : ContractibleSpace (EuclideanHalfSpace 2) :=
    (EuclideanHalfSpace.convex (n := 2)).contractibleSpace ⟨0, by simp⟩
  rw [← range_lensLoop hP h1 h2 hpos hneg]
  exact (Surface.isSimpleClosedCurve_range_of_injective _
    (lensLoop_injective hP h1 h2 hpos)).isContractibleCurve

end Lens

/-! ### The two closed curves of the other smoothing -/

/-- The rounded absolute value is less than `2` on the interval `(-2, 2)`. -/
theorem roundedAbs_lt_two {t : ℝ} (h : t * t < 4) : roundedAbs t < 2 := by
  have hpos := roundedAbs_pos t
  by_cases h2 : 2 ≤ t * t
  · rw [roundedAbs_eq_abs h2]
    exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
  · have := roundedAbs_sq_le t
    nlinarith

/-- The equation of the second smoothing of the figure-eight, in the coordinates `ξ = x₀ - 7` and
`η = x₁`: the curve `|ξ| = roundedAbs η` for `|ξ| < 5`, the figure-eight curve beyond. -/
def IsSide (ξ η : ℝ) : Prop :=
  (ξ ^ 2 < 25 ∧ ξ ^ 2 = roundedAbs η ^ 2) ∨ (25 ≤ ξ ^ 2 ∧ η ^ 2 = profile ξ)

/-- The equation of the second smoothing is symmetric in `ξ`. -/
theorem isSide_neg {ξ η : ℝ} : IsSide (-ξ) η ↔ IsSide ξ η := by
  unfold IsSide
  rw [neg_sq, profile_neg_eq]

/-- The equation of the second smoothing has no solution with `ξ = 0`. -/
theorem ne_zero_of_isSide {ξ η : ℝ} (h : IsSide ξ η) : ξ ≠ 0 := by
  rintro rfl
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · have := one_le_roundedAbs η
    nlinarith
  · norm_num at h

/-- The first coordinate of the parametrisation of the right-hand closed curve of the second
smoothing: the right half circle runs along the figure-eight curve from `ξ = 2` to its tip and
back, the left half circle along the cap `ξ = roundedAbs η`, `|η| ≤ 2`. -/
def sideX (z : Circle) : ℝ :=
  if 0 ≤ (z : ℂ).re then 2 + 4 * (z : ℂ).re else roundedAbs (2 * (z : ℂ).im)

/-- The second coordinate of the parametrisation of the right-hand closed curve of the second
smoothing. -/
def sideY (z : Circle) : ℝ :=
  if 0 ≤ (z : ℂ).re then signed (fun u => √(profile (2 + 4 * |u|))) z else 2 * (z : ℂ).im

/-- The first coordinate of the parametrisation on the right half circle. -/
theorem sideX_of_nonneg {z : Circle} (h : 0 ≤ (z : ℂ).re) : sideX z = 2 + 4 * (z : ℂ).re :=
  if_pos h

/-- The first coordinate of the parametrisation on the open left half circle. -/
theorem sideX_of_neg {z : Circle} (h : (z : ℂ).re < 0) :
    sideX z = roundedAbs (2 * (z : ℂ).im) :=
  if_neg (not_le.2 h)

/-- The second coordinate of the parametrisation on the right half circle. -/
theorem sideY_of_nonneg {z : Circle} (h : 0 ≤ (z : ℂ).re) :
    sideY z = signed (fun u => √(profile (2 + 4 * |u|))) z :=
  if_pos h

/-- The second coordinate of the parametrisation on the open left half circle. -/
theorem sideY_of_neg {z : Circle} (h : (z : ℂ).re < 0) : sideY z = 2 * (z : ℂ).im :=
  if_neg (not_le.2 h)

/-- The first coordinate of the parametrisation is continuous: its two pieces agree at `± i`. -/
theorem continuous_sideX : Continuous sideX := by
  have hre := continuous_circle_re
  refine Continuous.if_le (by fun_prop)
    (contDiff_roundedAbs.continuous.comp (continuous_const.mul continuous_circle_im))
    continuous_const continuous_circle_re fun z hz => ?_
  have h := re_sq_add_im_sq z
  rw [← hz] at h
  rw [← hz, roundedAbs_eq_abs (by nlinarith)]
  rcases sq_eq_one_iff.1 (by linarith : (z : ℂ).im ^ 2 = 1) with h' | h' <;> rw [h'] <;> norm_num

/-- The second coordinate of the parametrisation is continuous: its two pieces agree at
`± i`. -/
theorem continuous_sideY : Continuous sideY := by
  have hs : Continuous (signed fun u => √(profile (2 + 4 * |u|))) := by
    refine continuous_signed (Real.continuous_sqrt.comp
      (contDiff_profile.continuous.comp (by fun_prop))) ?_ ?_
    · rw [abs_one, show (2 : ℝ) + 4 * 1 = 6 by norm_num,
        profile_eq_zero_iff.2 (Or.inr (by norm_num)), Real.sqrt_zero]
    · rw [abs_neg, abs_one, show (2 : ℝ) + 4 * 1 = 6 by norm_num,
        profile_eq_zero_iff.2 (Or.inr (by norm_num)), Real.sqrt_zero]
  refine Continuous.if_le hs (continuous_const.mul continuous_circle_im) continuous_const
    continuous_circle_re fun z hz => ?_
  have h := re_sq_add_im_sq z
  rw [← hz] at h
  have hf0 : √(profile (2 + 4 * |(0 : ℝ)|)) = 2 := by
    rw [abs_zero, mul_zero, add_zero, profile_of_le (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rcases sq_eq_one_iff.1 (by linarith : (z : ℂ).im ^ 2 = 1) with h' | h'
  · rw [signed_of_nonneg _ (by rw [h']; norm_num), ← hz, hf0, h']
    norm_num
  · rw [signed_of_neg _ (by rw [h']; norm_num), ← hz, hf0, h']
    norm_num

/-- On the left half circle the imaginary part stays strictly between `-1` and `1`. -/
theorem two_im_mul_self_lt {z : Circle} (h : (z : ℂ).re < 0) :
    2 * (z : ℂ).im * (2 * (z : ℂ).im) < 4 := by
  nlinarith [re_sq_add_im_sq z, sq_pos_of_neg h]

/-- The parametrised curve lies in the half `ξ > 0`. -/
theorem sideX_pos (z : Circle) : 0 < sideX z := by
  by_cases h : 0 ≤ (z : ℂ).re
  · rw [sideX_of_nonneg h]
    linarith
  · rw [sideX_of_neg (not_le.1 h)]
    exact roundedAbs_pos _

/-- The parametrised curve lies in the half `ξ ≤ 6`. -/
theorem sideX_le (z : Circle) : sideX z ≤ 6 := by
  by_cases h : 0 ≤ (z : ℂ).re
  · rw [sideX_of_nonneg h]
    linarith [(abs_le.1 (abs_re_le_one z)).2]
  · rw [sideX_of_neg (not_le.1 h)]
    linarith [roundedAbs_lt_two (two_im_mul_self_lt (not_le.1 h))]

/-- On the right half circle the parametrisation runs along the figure-eight curve. -/
theorem sideY_sq_of_nonneg {z : Circle} (h : 0 ≤ (z : ℂ).re) :
    sideY z ^ 2 = profile (sideX z) := by
  have h1 := (abs_le.1 (abs_re_le_one z)).2
  rw [sideY_of_nonneg h, sideX_of_nonneg h, signed_sq, abs_of_nonneg h,
    Real.sq_sqrt (profile_nonneg (by nlinarith))]

/-- The parametrisation stays on the second smoothing of the figure-eight. -/
theorem isSide_side (z : Circle) : IsSide (sideX z) (sideY z) := by
  by_cases h : 0 ≤ (z : ℂ).re
  · have hY := sideY_sq_of_nonneg h
    have hX : 2 ≤ sideX z := by rw [sideX_of_nonneg h]; linarith
    by_cases h25 : sideX z ^ 2 < 25
    · refine Or.inl ⟨h25, ?_⟩
      rw [profile_of_le h25.le] at hY
      rw [roundedAbs_eq_abs (by nlinarith), sq_abs, hY]
    · exact Or.inr ⟨not_lt.1 h25, hY⟩
  · have h' := not_le.1 h
    refine Or.inl ⟨?_, ?_⟩
    · rw [sideX_of_neg h']
      have := roundedAbs_lt_two (two_im_mul_self_lt h')
      nlinarith [roundedAbs_pos (2 * (z : ℂ).im)]
    · rw [sideX_of_neg h', sideY_of_neg h']

/-- The parametrisation is injective. -/
theorem side_injective {z w : Circle} (hX : sideX z = sideX w) (hY : sideY z = sideY w) :
    z = w := by
  by_cases hz : 0 ≤ (z : ℂ).re <;> by_cases hw : 0 ≤ (w : ℂ).re
  · rw [sideX_of_nonneg hz, sideX_of_nonneg hw] at hX
    rw [sideY_of_nonneg hz, sideY_of_nonneg hw] at hY
    have hre : (z : ℂ).re = (w : ℂ).re := by linarith
    have h1 := (abs_le.1 (abs_re_le_one z)).2
    rcases h1.lt_or_eq with hlt | heq
    · refine circle_ext_of_re_eq hre (nonneg_iff_of_signed_eq hre ?_ hY)
      rw [abs_of_nonneg hz]
      exact Real.sqrt_pos.2 (profile_pos (by linarith) (by nlinarith))
    · have hz' := re_sq_add_im_sq z
      have hw' := re_sq_add_im_sq w
      rw [heq] at hz'
      rw [← hre, heq] at hw'
      have hz0 : (z : ℂ).im = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
      have hw0 : (w : ℂ).im = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
      exact Circle.ext (Complex.ext hre (hz0.trans hw0.symm))
  · exfalso
    have hw' := not_le.1 hw
    rw [sideX_of_nonneg hz, sideX_of_neg hw'] at hX
    linarith [roundedAbs_lt_two (two_im_mul_self_lt hw')]
  · exfalso
    have hz' := not_le.1 hz
    rw [sideX_of_neg hz', sideX_of_nonneg hw] at hX
    linarith [roundedAbs_lt_two (two_im_mul_self_lt hz')]
  · have hz' := not_le.1 hz
    have hw' := not_le.1 hw
    rw [sideY_of_neg hz', sideY_of_neg hw'] at hY
    exact circle_ext_of_im_eq (by linarith) hz' hw'

/-- The parametrisation reaches the points of the figure-eight curve with `2 ≤ ξ ≤ 6`. -/
theorem exists_side_eq_outer {ξ η : ℝ} (h2 : 2 ≤ ξ) (h6 : ξ ≤ 6) (h : η ^ 2 = profile ξ) :
    ∃ z, sideX z = ξ ∧ sideY z = η := by
  set r : ℝ := (ξ - 2) / 4 with hr
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  have hr1 : 0 ≤ 1 - r ^ 2 := by rw [hr]; nlinarith
  have hsq : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt hr1
  have hξ : 2 + 4 * r = ξ := by rw [hr]; ring
  by_cases hη : 0 ≤ η
  · refine ⟨circleMk r (√(1 - r ^ 2)) (by rw [hsq]; ring), ?_, ?_⟩
    · rw [sideX_of_nonneg (by simpa using hr0), circleMk_re, hξ]
    · rw [sideY_of_nonneg (by simpa using hr0), signed_of_nonneg _ (by simp [Real.sqrt_nonneg]),
        circleMk_re, abs_of_nonneg hr0, hξ, ← h, Real.sqrt_sq hη]
  · have hη' := not_le.1 hη
    have hlt : ξ < 6 := by
      refine lt_of_le_of_ne h6 fun h6' => ?_
      rw [h6', profile_eq_zero_iff.2 (Or.inr (by norm_num))] at h
      have : η = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h
      linarith
    have hpos : 0 < √(1 - r ^ 2) := Real.sqrt_pos.2 (by rw [hr]; nlinarith)
    refine ⟨circleMk r (-√(1 - r ^ 2)) (by rw [neg_sq, hsq]; ring), ?_, ?_⟩
    · rw [sideX_of_nonneg (by simpa using hr0), circleMk_re, hξ]
    · rw [sideY_of_nonneg (by simpa using hr0), signed_of_neg _ (by simpa using hpos),
        circleMk_re, abs_of_nonneg hr0, hξ, ← h, Real.sqrt_sq_eq_abs, abs_of_neg hη', neg_neg]

/-- The parametrisation reaches the points of the cap `ξ = roundedAbs η`, `|η| < 2`. -/
theorem exists_side_eq_cap {η : ℝ} (h : η * η < 4) :
    ∃ z, sideX z = roundedAbs η ∧ sideY z = η := by
  have h1 : 0 < 1 - (η / 2) ^ 2 := by nlinarith
  have hsq : √(1 - (η / 2) ^ 2) ^ 2 = 1 - (η / 2) ^ 2 := Real.sq_sqrt h1.le
  have hpos : 0 < √(1 - (η / 2) ^ 2) := Real.sqrt_pos.2 h1
  refine ⟨circleMk (-√(1 - (η / 2) ^ 2)) (η / 2) (by rw [neg_sq, hsq]; ring), ?_, ?_⟩
  · rw [sideX_of_neg (by simpa using hpos), circleMk_im]
    congr 1
    ring
  · rw [sideY_of_neg (by simpa using hpos), circleMk_im]
    ring

/-- The parametrisation reaches every point of the second smoothing with `ξ > 0`. -/
theorem exists_side_eq {ξ η : ℝ} (hξ : 0 < ξ) (h : IsSide ξ η) :
    ∃ z, sideX z = ξ ∧ sideY z = η := by
  rcases h with ⟨h25, hρ⟩ | ⟨h25, hη⟩
  · have hpos := roundedAbs_pos η
    have heq : ξ = roundedAbs η := by
      have h' : (ξ - roundedAbs η) * (ξ + roundedAbs η) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.1 h' with h'' | h''
      · linarith
      · linarith
    by_cases h4 : η * η < 4
    · obtain ⟨z, hX, hY⟩ := exists_side_eq_cap h4
      exact ⟨z, by rw [hX, heq], hY⟩
    · have h4' := not_lt.1 h4
      rw [roundedAbs_eq_abs (by linarith)] at heq
      have hsq : η ^ 2 = ξ ^ 2 := by rw [heq, sq_abs]
      refine exists_side_eq_outer (by nlinarith) (by nlinarith) ?_
      rw [profile_of_le h25.le, hsq]
  · have h36 := sq_le_of_profile_nonneg (hη ▸ sq_nonneg η)
    exact exists_side_eq_outer (by nlinarith) (by nlinarith) hη


section Side

variable (ς : ℝ) (hς : ς = 1 ∨ ς = -1)

/-- The parametrisation by the circle of one of the two closed curves of the second smoothing:
the right-hand one for `ς = 1`, the left-hand one for `ς = -1`. -/
def sideLoop : C(Circle, EuclideanHalfSpace 2) where
  toFun z := ⟨!₂[7 + ς * sideX z, sideY z], by
    have h0 := sideX_pos z
    have h6 := sideX_le z
    simp only [Matrix.cons_val_zero]
    rcases hς with rfl | rfl <;> linarith⟩
  continuous_toFun := by
    have hX := continuous_sideX
    have hY := continuous_sideY
    exact Continuous.subtype_mk (by fun_prop) _

/-- The point with parameter `z` of a closed curve of the second smoothing. -/
theorem sideLoop_apply_val (z : Circle) :
    (sideLoop ς hς z).1 = !₂[7 + ς * sideX z, sideY z] :=
  rfl

/-- One of the two closed curves of the second smoothing of the figure-eight: the part with
`ς ξ > 0`. -/
def sideCurve (ς : ℝ) : Set (EuclideanHalfSpace 2) :=
  {x | 0 < ς * (x.1 0 - 7) ∧ IsSide (x.1 0 - 7) (x.1 1)}

/-- The parametrisation of a closed curve of the second smoothing is injective. -/
theorem sideLoop_injective : Function.Injective (sideLoop ς hς) := by
  intro z w hzw
  have h := congrArg Subtype.val hzw
  rw [sideLoop_apply_val, sideLoop_apply_val] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  refine side_injective ?_ h1
  rcases hς with rfl | rfl <;> linarith

/-- The parametrisation covers exactly one of the two closed curves of the second smoothing. -/
theorem range_sideLoop : range (sideLoop ς hς) = sideCurve ς := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    show 0 < ς * ((sideLoop ς hς z).1 0 - 7) ∧
      IsSide ((sideLoop ς hς z).1 0 - 7) ((sideLoop ς hς z).1 1)
    rw [sideLoop_apply_val]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_sub_cancel_left]
    have h0 := sideX_pos z
    have hs := isSide_side z
    rcases hς with rfl | rfl
    · rw [one_mul, one_mul]
      exact ⟨h0, hs⟩
    · refine ⟨by linarith, ?_⟩
      rw [neg_one_mul, isSide_neg]
      exact hs
  · rintro ⟨h0, hs⟩
    have hs' : IsSide (ς * (x.1 0 - 7)) (x.1 1) := by
      rcases hς with rfl | rfl
      · rw [one_mul]
        exact hs
      · rw [neg_one_mul, isSide_neg]
        exact hs
    obtain ⟨z, hX, hY⟩ := exists_side_eq h0 hs'
    refine ⟨z, Subtype.ext ?_⟩
    rw [sideLoop_apply_val, hX, hY]
    ext i
    fin_cases i
    · show 7 + ς * (ς * (x.1 0 - 7)) = x.1 0
      rcases hς with rfl | rfl <;> ring
    · rfl

include hς in
/-- Each of the two closed curves of the second smoothing is a contractible closed curve of the
half-plane. -/
theorem isContractibleCurve_sideCurve : Surface.IsContractibleCurve (sideCurve ς) := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : ContractibleSpace (EuclideanHalfSpace 2) :=
    (EuclideanHalfSpace.convex (n := 2)).contractibleSpace ⟨0, by simp⟩
  rw [← range_sideLoop ς hς]
  exact (Surface.isSimpleClosedCurve_range_of_injective _
    (sideLoop_injective ς hς)).isContractibleCurve

end Side

/-- The two closed curves of the second smoothing are disjoint. -/
theorem disjoint_sideCurve : Disjoint (sideCurve 1) (sideCurve (-1)) := by
  rw [Set.disjoint_left]
  rintro x ⟨h1, -⟩ ⟨h2, -⟩
  linarith

/-! ### The two smoothings of the figure-eight -/

/-- The smoothing of the figure-eight curve that merges its two lobes: the closed curve
`η² = profile ξ + σ (2 - ξ²)`, which is `|η| = roundedAbs ξ` near the double point and the
figure-eight curve elsewhere. -/
def curveH : Set (EuclideanHalfSpace 2) :=
  {x | x.1 1 ^ 2 = profile (x.1 0 - 7) +
    Real.smoothTransition (2 - (x.1 0 - 7) * (x.1 0 - 7))}

/-- The smoothing of the figure-eight curve that separates its two lobes: the curve
`|ξ| = roundedAbs η` near the double point and the figure-eight curve elsewhere. -/
def curveV : Set (EuclideanHalfSpace 2) :=
  {x | IsSide (x.1 0 - 7) (x.1 1)}

/-- The smoothing that merges the two lobes is one contractible closed curve. -/
theorem isContractibleCurve_curveH : Surface.IsContractibleCurve curveH := by
  refine isContractibleCurve_setOf_sq_eq
    (P := fun ξ => profile ξ + Real.smoothTransition (2 - ξ * ξ))
    (contDiff_profile.continuous.add (Real.smoothTransition.continuous.comp (by fun_prop)))
    ?_ ?_ (fun ξ hξ => ?_) fun ξ hξ => ?_
  · rw [profile_eq_zero_iff.2 (Or.inr (by norm_num)),
      Real.smoothTransition.zero_of_nonpos (by norm_num), add_zero]
  · rw [profile_eq_zero_iff.2 (Or.inr (by norm_num)),
      Real.smoothTransition.zero_of_nonpos (by norm_num), add_zero]
  · by_cases h0 : ξ = 0
    · rw [h0, profile_eq_zero_iff.2 (Or.inl rfl),
        Real.smoothTransition.one_of_one_le (by norm_num)]
      norm_num
    · have := profile_pos h0 hξ
      have := Real.smoothTransition.nonneg (2 - ξ * ξ)
      linarith
  · have := profile_neg hξ
    rw [Real.smoothTransition.zero_of_nonpos (by nlinarith), add_zero]
    exact this

/-- The smoothing that separates the two lobes consists of two closed curves. -/
theorem curveV_eq : curveV = sideCurve 1 ∪ sideCurve (-1) := by
  ext x
  constructor
  · intro h
    rcases lt_or_gt_of_ne (ne_zero_of_isSide h) with h' | h'
    · exact Or.inr ⟨by linarith, h⟩
    · exact Or.inl ⟨by linarith, h⟩
  · rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact h

/-- The domain of the chart at the double point is the strip `ξ² < 25`. -/
theorem mem_nodeChart_source_iff_sq (ε : ℝ) (hε : ε * ε = 1) {q : EuclideanHalfSpace 2} :
    q ∈ (nodeChart ε hε).source ↔ (q.1 0 - 7) ^ 2 < 25 := by
  rw [mem_nodeChart_source]
  constructor
  · rintro ⟨h1, h2⟩
    nlinarith
  · intro h
    have := abs_lt_of_sq_lt_sq' (by linarith : (q.1 0 - 7) ^ 2 < 5 ^ 2) (by norm_num)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- Outside the strip `ξ² < 25` the smoothing that merges the lobes is the figure-eight
curve. -/
theorem mem_curveH_iff_of_le {q : EuclideanHalfSpace 2} (h : 25 ≤ (q.1 0 - 7) ^ 2) :
    q ∈ curveH ↔ q ∈ curve := by
  show q.1 1 ^ 2 = profile (q.1 0 - 7) + Real.smoothTransition _ ↔ _
  rw [Real.smoothTransition.zero_of_nonpos (by nlinarith), add_zero, mem_curve_iff]

/-- Outside the strip `ξ² < 25` the smoothing that separates the lobes is the figure-eight
curve. -/
theorem mem_curveV_iff_of_le {q : EuclideanHalfSpace 2} (h : 25 ≤ (q.1 0 - 7) ^ 2) :
    q ∈ curveV ↔ q ∈ curve := by
  show IsSide _ _ ↔ _
  rw [mem_curve_iff]
  constructor
  · rintro (⟨h', -⟩ | ⟨-, h'⟩)
    · exact absurd h (not_le.2 h')
    · exact h'
  · exact fun h' => Or.inr ⟨h, h'⟩

/-- Inside the strip `ξ² < 25` the smoothing that merges the lobes is `η² = roundedAbs ξ ²`. -/
theorem mem_curveH_iff_of_lt {q : EuclideanHalfSpace 2} (h : (q.1 0 - 7) ^ 2 < 25) :
    q ∈ curveH ↔ q.1 1 ^ 2 = roundedAbs (q.1 0 - 7) ^ 2 := by
  show q.1 1 ^ 2 = profile (q.1 0 - 7) + Real.smoothTransition _ ↔ _
  rw [profile_of_le h.le, roundedAbs_sq, sq (q.1 0 - 7)]

/-- Inside the strip `ξ² < 25` the smoothing that separates the lobes is
`ξ² = roundedAbs η ²`. -/
theorem mem_curveV_iff_of_lt {q : EuclideanHalfSpace 2} (h : (q.1 0 - 7) ^ 2 < 25) :
    q ∈ curveV ↔ (q.1 0 - 7) ^ 2 = roundedAbs (q.1 1) ^ 2 := by
  show IsSide _ _ ↔ _
  constructor
  · rintro (⟨-, h'⟩ | ⟨h', -⟩)
    · exact h'
    · exact absurd h' (not_le.2 h)
  · exact fun h' => Or.inl ⟨h, h'⟩

section Surgery

variable (ε : ℝ) (hε : ε * ε = 1) (B : Set (EuclideanHalfSpace 2))

/-- The curve of a surgery of the figure-eight diagram in the chart at the double point. -/
theorem carrier_eq_of_isSurgery {X : SurfaceDiagram B} {P : Set (EuclideanSpace ℝ (Fin 2))}
    {K : Set (EuclideanHalfSpace 2)}
    (h : IsSurgery (figureEight ε hε B) X (nodeChart ε hε) P)
    (hin : ∀ q : EuclideanHalfSpace 2, (q.1 0 - 7) ^ 2 < 25 → (nodeChart ε hε q ∈ P ↔ q ∈ K))
    (hout : ∀ q : EuclideanHalfSpace 2, 25 ≤ (q.1 0 - 7) ^ 2 → (q ∈ K ↔ q ∈ curve)) :
    X.carrier = K := by
  ext q
  by_cases hq : q ∈ (nodeChart ε hε).source
  · rw [(h.1 q hq).1, hin q ((mem_nodeChart_source_iff_sq ε hε).1 hq)]
  · rw [(h.2 q hq).1, figureEight_carrier,
      hout q (not_lt.1 fun h' => hq ((mem_nodeChart_source_iff_sq ε hε).2 h'))]

/-- A surgery of the figure-eight diagram in the chart at the double point has no crossing. -/
theorem crossings_eq_empty_of_isSurgery {X : SurfaceDiagram B}
    {P : Set (EuclideanSpace ℝ (Fin 2))}
    (h : IsSurgery (figureEight ε hε B) X (nodeChart ε hε) P) : X.crossings = ∅ := by
  rw [(isCrossingChart_nodeChart ε hε B).crossings_eq h, crossings_figureEight, sdiff_self]

end Surgery

/-! ### The class of the figure-eight in the skein module -/

section Value

variable (B : Set (EuclideanHalfSpace 2)) (R : Type*) [CommRing R] (A : Rˣ)

/-- With the marked corners in the lobes, the first smoothing of the figure-eight merges the two
lobes and the second separates them; with the marked corners outside the lobes it is the other
way round.  In both cases the two smoothings are made of trivial loops, one and two of them. -/
theorem exists_isKauffmanTriple_figureEight (ε : ℝ) (hε : ε * ε = 1) :
    ∃ DA DB : SurfaceDiagram B, (figureEight ε hε B).IsKauffmanTriple DA DB ∧
      DA.crossings = ∅ ∧ DB.crossings = ∅ ∧
      (∀ K : Set (EuclideanHalfSpace 2),
        (∀ q : EuclideanHalfSpace 2, (q.1 0 - 7) ^ 2 < 25 →
          (nodeChart ε hε q ∈ smoothingA ↔ q ∈ K)) →
        (∀ q : EuclideanHalfSpace 2, 25 ≤ (q.1 0 - 7) ^ 2 → (q ∈ K ↔ q ∈ curve)) →
        DA.carrier = K) ∧
      ∀ K : Set (EuclideanHalfSpace 2),
        (∀ q : EuclideanHalfSpace 2, (q.1 0 - 7) ^ 2 < 25 →
          (nodeChart ε hε q ∈ smoothingB ↔ q ∈ K)) →
        (∀ q : EuclideanHalfSpace 2, 25 ≤ (q.1 0 - 7) ^ 2 → (q ∈ K ↔ q ∈ curve)) →
        DB.carrier = K := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have hc := isCrossingChart_nodeChart ε hε B
  obtain ⟨DA, hA⟩ := hc.exists_isSurgery isPicture_smoothingA
  obtain ⟨DB, hB⟩ := hc.exists_isSurgery isPicture_smoothingB
  exact ⟨DA, DB, isKauffmanTriple_iff.2 ⟨node, _, hc, hA, hB⟩,
    crossings_eq_empty_of_isSurgery ε hε B hA, crossings_eq_empty_of_isSurgery ε hε B hB,
    fun K hin hout => carrier_eq_of_isSurgery ε hε B hA hin hout,
    fun K hin hout => carrier_eq_of_isSurgery ε hε B hB hin hout⟩

/-- The sum and the difference of the coordinates of the chart at the double point, for the
sign `1`. -/
theorem nodeChart_one (q : EuclideanHalfSpace 2) :
    nodeChart 1 (one_mul 1) q 0 + nodeChart 1 (one_mul 1) q 1 = q.1 0 - 7 ∧
      nodeChart 1 (one_mul 1) q 1 - nodeChart 1 (one_mul 1) q 0 = q.1 1 := by
  rw [nodeChart_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> ring

/-- The sum and the difference of the coordinates of the chart at the double point, for the
sign `-1`. -/
theorem nodeChart_neg_one (q : EuclideanHalfSpace 2) :
    nodeChart (-1) (by norm_num) q 0 + nodeChart (-1) (by norm_num) q 1 = q.1 1 ∧
      nodeChart (-1) (by norm_num) q 1 - nodeChart (-1) (by norm_num) q 0 = q.1 0 - 7 := by
  rw [nodeChart_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> ring

/-- **The kink value, marked corners inside the lobes.**  In the skein module of the half-plane
the figure-eight diagram whose marked corners lie in the lobes is `-A⁻³` times a round circle. -/
theorem mk_inner (a : ℝ) :
    DiagramSkeinModule.mk R A (inner B) =
      (-(((A⁻¹ : Rˣ) : R) ^ 3)) • DiagramSkeinModule.mk R A (Circle.circleDiagram B a) := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  obtain ⟨DA, DB, ht, hcA, hcB, hcarA, hcarB⟩ :=
    exists_isKauffmanTriple_figureEight B 1 (one_mul 1)
  have hA : DA.carrier = curveH := hcarA curveH (fun q hq => by
    rw [mem_smoothingA_iff_sq, (nodeChart_one q).1, (nodeChart_one q).2,
      mem_curveH_iff_of_lt hq]) fun q hq => mem_curveH_iff_of_le hq
  have hB : DB.carrier = curveV := hcarB curveV (fun q hq => by
    rw [mem_smoothingB_iff_sq, (nodeChart_one q).1, (nodeChart_one q).2,
      mem_curveV_iff_of_lt hq]) fun q hq => mem_curveV_iff_of_le hq
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A
  unfold inner
  rw [DiagramSkeinModule.mk_eq_of_isKauffmanTriple R A ht,
    mk_eq_smul_of_isContractibleCurve R A hcA (hA ▸ isContractibleCurve_curveH)
      (Circle.emptyDiagram_carrier B),
    mk_eq_smul_of_isContractibleCurve_union R A hcB (hB.trans curveV_eq)
      (isContractibleCurve_sideCurve 1 (Or.inl rfl))
      (isContractibleCurve_sideCurve (-1) (Or.inr rfl)) disjoint_sideCurve
      (Circle.emptyDiagram_carrier B),
    Circle.mk_circleDiagram B R A a, smul_smul, smul_smul, smul_smul, ← add_smul]
  congr 1
  linear_combination ((A : R) * ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) * hab

/-- **The kink value, marked corners outside the lobes.**  In the skein module of the half-plane
the figure-eight diagram whose marked corners lie outside the two lobes is `-A³` times a round
circle. -/
theorem mk_outer (a : ℝ) :
    DiagramSkeinModule.mk R A (outer B) =
      (-((A : R) ^ 3)) • DiagramSkeinModule.mk R A (Circle.circleDiagram B a) := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  obtain ⟨DA, DB, ht, hcA, hcB, hcarA, hcarB⟩ :=
    exists_isKauffmanTriple_figureEight B (-1) (by norm_num)
  have hA : DA.carrier = curveV := hcarA curveV (fun q hq => by
    rw [mem_smoothingA_iff_sq, (nodeChart_neg_one q).1, (nodeChart_neg_one q).2,
      mem_curveV_iff_of_lt hq]) fun q hq => mem_curveV_iff_of_le hq
  have hB : DB.carrier = curveH := hcarB curveH (fun q hq => by
    rw [mem_smoothingB_iff_sq, (nodeChart_neg_one q).1, (nodeChart_neg_one q).2,
      mem_curveH_iff_of_lt hq]) fun q hq => mem_curveH_iff_of_le hq
  have hab : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A
  unfold outer
  rw [DiagramSkeinModule.mk_eq_of_isKauffmanTriple R A ht,
    mk_eq_smul_of_isContractibleCurve_union R A hcA (hA.trans curveV_eq)
      (isContractibleCurve_sideCurve 1 (Or.inl rfl))
      (isContractibleCurve_sideCurve (-1) (Or.inr rfl)) disjoint_sideCurve
      (Circle.emptyDiagram_carrier B),
    mk_eq_smul_of_isContractibleCurve R A hcB (hB ▸ isContractibleCurve_curveH)
      (Circle.emptyDiagram_carrier B),
    Circle.mk_circleDiagram B R A a, smul_smul, smul_smul, smul_smul, ← add_smul]
  congr 1
  linear_combination
    (((A⁻¹ : Rˣ) : R) * ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) * hab

/-- The marked pair of corners matters: the two figure-eight diagrams, which have the same curve,
are not isotopic.  Their classes in the skein module over the rational numbers at `A = 2` differ. -/
theorem not_isotopic_inner_outer (hB : B ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2)) :
    ¬ (inner B).IsotopicB (outer B) := by
  have : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  intro h
  have h1 := DiagramSkeinModule.mk_eq_of_isotopic ℚ (Units.mk0 2 two_ne_zero) h
  rw [mk_inner B ℚ _ 0, mk_outer B ℚ _ 0, Circle.mk_circleDiagram, smul_smul, smul_smul,
    ← sub_eq_zero, ← sub_smul] at h1
  rcases smul_eq_zero.1 h1 with h2 | h2
  · norm_num at h2
  · exact DiagramSkeinModule.mk_ne_zero ℚ _ hB (Circle.isMulticurve_emptyDiagram B) h2

end Value

end Skein.SurfaceDiagram.FigureEight
