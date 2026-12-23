/-
Tests for Mondello's bracket and smooth functions on decorated Teichmüller space.
-/
import Canon.Teichmuller.MondelloBracket
import Canon.Teichmuller.MondelloBracket.Witnesses.BracketForm
import Canon.Lemmas.Analysis.AbsPow
import Canon.Lemmas.Checks.Teichmuller.BracketTriangulation
import Canon.Lemmas.Teichmuller.MondelloTorus
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates
import Canon.Lemmas.Teichmuller.Penner.LambdaSmooth
import Canon.Lemmas.Hyperbolic.SphereThreePlane
import Canon.Lemmas.Skein.TwicePuncturedPlaneSign
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-!
# Tests of Mondello's bracket

The bracket is an antisymmetric derivation, and constants and the lengths of horocycles commute
with everything.  It does not depend on the triangulation.  Two lambda lengths have the bracket
`1/16 ∑ (θ' - θ)/r λ λ'` and two lengths `1/4 ∑ (θ' - θ)/r`, the sums being over the pairs of ends;
in the directions that keep the lengths of the horocycles it is half of the inverse of the
Weil–Petersson form.  On the once-punctured torus, whose six ends of edges form one cycle at the
puncture, the two first lambda lengths have the bracket `-1/24` at `(1, 1, 1)` and `1/14` at
`(1, 2, 3)`.

Constants, sums and products of smooth functions are smooth, so are signed lengths and smooth steps
along them, a lambda length with a kink is not, and nothing is asked without an ideal triangulation.
-/

noncomputable section

namespace Teichmuller

open Finset
open scoped ContDiff

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq E]

/-- The bracket is antisymmetric. -/
theorem mondelloBracket_swap [Fintype E] (T : Surface.IdealTriangulation S F E) (y : E → ℝ)
    (f g : (E → ℝ) → ℂ) : mondelloBracket T y g f = -mondelloBracket T y f g := by
  simp only [mondelloBracket, ← mul_neg, ← sum_neg_distrib, ← neg_div, neg_sub]

/-- The bracket is a derivation in each argument. -/
theorem mondelloBracket_mul [Fintype E] (T : Surface.IdealTriangulation S F E) (y : E → ℝ)
    {f g h : (E → ℝ) → ℂ} (hg : DifferentiableAt ℝ g y) (hh : DifferentiableAt ℝ h y) :
    mondelloBracket T y f (g * h) =
      mondelloBracket T y f g * h y + g y * mondelloBracket T y f h := by
  simp only [mondelloBracket, mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  simp only [lengthDerivative, fderiv_mul hg hh, add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Complex.real_smul]
  ring

/-- A constant commutes with every function. -/
theorem mondelloBracket_const [Fintype E] (T : Surface.IdealTriangulation S F E) (y : E → ℝ) (z : ℂ)
    (g : (E → ℝ) → ℂ) : mondelloBracket T y (fun _ => z) g = 0 := by
  simp [mondelloBracket, lengthDerivative]

/-- **The bracket of two lambda lengths**: `1/16 (θ' - θ)/r λ λ'` for every two ends of the edges. -/
theorem mondelloBracket_lambdaLength [Fintype E] (T : Surface.IdealTriangulation S F E) (y : E → ℝ)
    (e k : E) : mondelloBracket T y (fun z => (z e : ℂ)) (fun z => (z k : ℂ)) =
      ((1 / 16 * (∑ p : F × Fin 3 with T.side p.1 p.2 = e, ∑ q : F × Fin 3 with T.side q.1 q.2 = k,
        (generalizedAngle T y q p - generalizedAngle T y p q) /
          (generalizedAngle T y p q + generalizedAngle T y q p)) * y e * y k : ℝ) : ℂ) := by
  rw [mondelloBracket_coordinate]
  simp only [sum_filter, ite_and, sum_ite_irrel, sum_const_zero]
  congr 1
  ring

/-- **The bracket of two lengths**: `1/4 (θ' - θ)/r` for every two ends of the edges. -/
theorem mondelloBracket_length [Fintype E] (T : Surface.IdealTriangulation S F E) {y : E → ℝ}
    (hy : ∀ e, 0 < y e) (e k : E) :
    mondelloBracket T y (fun z => ((2 * Real.log (z e) : ℝ) : ℂ))
      (fun z => ((2 * Real.log (z k) : ℝ) : ℂ)) =
      ((1 / 4 * ∑ p : F × Fin 3 with T.side p.1 p.2 = e, ∑ q : F × Fin 3 with T.side q.1 q.2 = k,
        (generalizedAngle T y q p - generalizedAngle T y p q) /
          (generalizedAngle T y p q + generalizedAngle T y q p) : ℝ) : ℂ) := by
  have h : ∀ i l, lengthDerivative y l (fun z => ((2 * Real.log (z i) : ℝ) : ℂ)) =
      if l = i then 1 else 0 := fun i l => by
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp y
      (((hasFDerivAt_apply (𝕜 := ℝ) i y).log (hy i).ne').const_mul 2)).fderiv
    rw [lengthDerivative, show (fun z : E → ℝ => ((2 * Real.log (z i) : ℝ) : ℂ)) =
      Complex.ofRealCLM ∘ fun z => 2 * Real.log (z i) from rfl, h1]
    rcases eq_or_ne l i with rfl | hl
    · have : (y l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy l).ne'
      simp
      field_simp
    · simp [hl, hl.symm]
  simp only [mondelloBracket_eq_sum, h, sum_filter]
  push_cast
  refine congrArg _ (sum_congr rfl fun p _ => ?_)
  by_cases hp : T.side p.1 p.2 = e <;> simp [hp, apply_ite Complex.ofReal]

open Classical in
/-- The length of a horocycle, the sum of the segments in the corners at its vertex, commutes with
every function. -/
theorem mondelloBracket_horocycle [Fintype E] (T : Surface.IdealTriangulation S F E)
    (hT : ∀ e, ¬ T.IsBoundaryEdge e) {y : E → ℝ} (hy : ∀ e, 0 < y e) (v : T.Vertex)
    (g : (E → ℝ) → ℂ) : mondelloBracket T y
      (fun z => ((∑ p : F × Fin 3 with T.vertex p.1 p.2 = v, cornerLength T z p : ℝ) : ℂ)) g = 0 :=
  BracketForm.mondelloBracket_horocycle hT hy v g

open Classical in
/-- **The bracket is half of the inverse of the Weil–Petersson form** `∑ dℓᵢ ∧ dτᵢ`, which in
lambda lengths is `-2` times the exchange two-form: in a direction `w` that keeps the lengths of all
horocycles, the field of the brackets with the lambda length `k` pairs with `w` to half of the speed
of that lambda length. -/
theorem lambdaTwoForm_mondelloBracket [Fintype E] (T : Surface.IdealTriangulation S F E)
    (hT : ∀ e, ¬ T.IsBoundaryEdge e) {y : E → ℝ} (hy : ∀ e, 0 < y e) (k : E) {w : E → ℝ}
    (hw : ∀ v : T.Vertex,
      fderiv ℝ (fun z => ∑ p : F × Fin 3 with T.vertex p.1 p.2 = v, cornerLength T z p) y w = 0) :
    -2 * lambdaTwoForm T y (fun e =>
      (mondelloBracket T y (fun z => (z e : ℂ)) (fun z => (z k : ℂ))).re) w = w k / 2 := by
  simp only [Checks.DiagonalExchange.mondelloBracket_endSum, Complex.ofReal_re]
  rw [BracketForm.lambdaTwoForm_endSum hT hy k fun m hm =>
    BracketForm.sum_mul_fderiv_eq_zero hT hy hw hm]
  ring

namespace DecoratedSpace

variable {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar}

open scoped Manifold ContDiff in
/-- **The bracket does not depend on the triangulation.**  Two pairs of smooth functions of the
lambda lengths of two ideal triangulations, both with the orientation of the surface, have the same
bracket at every decoration when they are the same functions on decorated Teichmüller space. -/
theorem mondelloBracket_eq_of_isSmooth {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {ι : S → Sbar} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface ι g n) {F E F' E' : Type} [Fintype F] [Fintype E]
    [DecidableEq E] [Fintype F'] [Fintype E'] [DecidableEq E']
    {T : Surface.IdealTriangulation S F E} {T' : Surface.IdealTriangulation S F' E'}
    (hT : T.IsSmooth (𝓡∂ 2) o) (hT' : T'.IsSmooth (𝓡∂ 2) o) {G H : (E → ℝ) → ℂ}
    {G' H' : (E' → ℝ) → ℂ} (hG : ContDiffOn ℝ ∞ G {y | ∀ e, 0 < y e})
    (hH : ContDiffOn ℝ ∞ H {y | ∀ e, 0 < y e}) (hG' : ContDiffOn ℝ ∞ G' {y | ∀ e, 0 < y e})
    (hH' : ContDiffOn ℝ ∞ H' {y | ∀ e, 0 < y e})
    (hGG' : ∀ x : DecoratedSpace ι, G (fun e => Real.exp (signedLength x (T.edgeSet e) / 2)) =
      G' fun e => Real.exp (signedLength x (T'.edgeSet e) / 2))
    (hHH' : ∀ x : DecoratedSpace ι, H (fun e => Real.exp (signedLength x (T.edgeSet e) / 2)) =
      H' fun e => Real.exp (signedLength x (T'.edgeSet e) / 2)) (x : DecoratedSpace ι) :
    mondelloBracket T (fun e => Real.exp (signedLength x (T.edgeSet e) / 2)) G H =
      mondelloBracket T' (fun e => Real.exp (signedLength x (T'.edgeSet e) / 2)) G' H' :=
  Checks.BracketTriangulation.mondelloBracket_eq_of_isSmooth hS hT hT' ⟨hG, fun _ => rfl⟩
    ⟨hH, fun _ => rfl⟩ ⟨hG', hGG'⟩ ⟨hH', hHH'⟩ x

/-- The lambda lengths of the edges of an ideal triangulation at a decoration. -/
def lambdaLengths {F E : Type*} (T : Surface.IdealTriangulation S F E) (x : DecoratedSpace ι)
    (e : E) : ℝ :=
  Real.exp (signedLength x (T.edgeSet e) / 2)

/-- `G` and `G'` are one smooth function on decorated Teichmüller space, written in the lambda
lengths of the ideal triangulations `T` and `T'`. -/
def IsSameFunction {F E F' E' : Type*} [Fintype E] [Fintype E'] (ι : S → Sbar)
    (T : Surface.IdealTriangulation S F E) (T' : Surface.IdealTriangulation S F' E')
    (G : (E → ℝ) → ℂ) (G' : (E' → ℝ) → ℂ) : Prop :=
  ContDiffOn ℝ ∞ G {y | ∀ e, 0 < y e} ∧ ContDiffOn ℝ ∞ G' {y | ∀ e, 0 < y e} ∧
    ∀ x : DecoratedSpace ι, G (lambdaLengths T x) = G' (lambdaLengths T' x)

open scoped Manifold ContDiff in
/-- In short: the bracket of two smooth functions is the same in the lambda lengths of all ideal
triangulations. -/
theorem mondelloBracket_lambdaLengths_eq {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {ι : S → Sbar} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface ι g n) {F E F' E' : Type} [Fintype F] [Fintype E]
    [DecidableEq E] [Fintype F'] [Fintype E'] [DecidableEq E']
    {T : Surface.IdealTriangulation S F E} {T' : Surface.IdealTriangulation S F' E'}
    (hT : T.IsSmooth (𝓡∂ 2) o) (hT' : T'.IsSmooth (𝓡∂ 2) o) {G H : (E → ℝ) → ℂ}
    {G' H' : (E' → ℝ) → ℂ} (hG : IsSameFunction ι T T' G G') (hH : IsSameFunction ι T T' H H')
    (x : DecoratedSpace ι) :
    mondelloBracket T (lambdaLengths T x) G H = mondelloBracket T' (lambdaLengths T' x) G' H' :=
  mondelloBracket_eq_of_isSmooth hS hT hT' hG.1 hH.1 hG.2.1 hH.2.1 hG.2.2 hH.2.2 x

/-- Constants are smooth. -/
theorem isSmooth_const (z : ℂ) : IsSmooth fun _ : DecoratedSpace ι => z :=
  fun _ _ _ _ => ⟨fun _ => z, contDiffOn_const, fun _ => rfl⟩

/-- The smooth functions are closed under sums and products. -/
theorem IsSmooth.add_mul {f g : DecoratedSpace ι → ℂ} (hf : IsSmooth f) (hg : IsSmooth g) :
    IsSmooth (f + g) ∧ IsSmooth (f * g) := by
  constructor
  · intro F E hE T
    obtain ⟨G, hG, eG⟩ := hf F E T
    obtain ⟨H, hH, eH⟩ := hg F E T
    exact ⟨G + H, hG.add hH, fun x => by simp [eG x, eH x]⟩
  · intro F E hE T
    obtain ⟨G, hG, eG⟩ := hf F E T
    obtain ⟨H, hH, eH⟩ := hg F E T
    exact ⟨G * H, hG.mul hH, fun x => by simp [eG x, eH x]⟩

/-- **Smooth functions are continuous**, on a punctured surface with an ideal triangulation. -/
theorem IsSmooth.continuous {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n) {F E : Type}
    [Fintype E] (T : Surface.IdealTriangulation S F E) {f : DecoratedSpace ι → ℂ}
    (hf : IsSmooth f) : Continuous f := by
  obtain ⟨Φ, -, hΦ⟩ := Checks.SmoothFunctions.exists_lengthChart hS T
  simpa [Function.comp_assoc] using ((hΦ f).1 hf).continuous.comp Φ.continuous

/-- On the sphere with three punctures smooth functions are continuous also at long horocycles,
where no edge of an ideal triangulation has a positive signed length. -/
theorem continuous_of_isSmooth_threePuncturedSphere :
    ∀ f : DecoratedSpace Surface.TwicePuncturedPlane.toSphere → ℂ, IsSmooth f → Continuous f :=
  fun _ hf => hf.continuous Surface.TwicePuncturedPlane.isPuncturedSurface_toSphere
    Hyperbolic.Pleated.planeTriangulation

/-- A lambda length with a kink at `1`, of whatever finite order of differentiability, is not
smooth. -/
theorem not_isSmooth_abs_sub_one_pow {g n : ℕ} (hS : Surface.IsPuncturedSurface ι g n)
    {F E : Type} [Fintype E] [DecidableEq E] (T : Surface.IdealTriangulation S F E) (e : E)
    (m : ℕ) : ¬ IsSmooth fun x : DecoratedSpace ι =>
      ((|Real.exp (signedLength x (T.edgeSet e) / 2) - 1| ^ (2 * m + 1) : ℝ) : ℂ) := by
  intro h
  obtain ⟨G, hG, eG⟩ := h F E T
  obtain ⟨-, -, -, Ψ, hΨ⟩ := exists_homeomorph_lambdaLength hS T
  have hval : ∀ t : ℝ, 0 < t →
      G (Function.update (fun _ : E => (1 : ℝ)) e t) = ((|t - 1| ^ (2 * m + 1) : ℝ) : ℂ) := by
    intro t ht
    have hpos : ∀ k, 0 < Function.update (fun _ : E => (1 : ℝ)) e t k := fun k => by
      by_cases hk : k = e <;> simp [hk, ht]
    have hx := fun k => hΨ (Ψ.symm fun i => ⟨_, hpos i⟩) k
    simp only [Homeomorph.apply_symm_apply] at hx
    rw [funext hx]
    simpa [← hx e] using (eG (Ψ.symm fun i => ⟨_, hpos i⟩)).symm
  have ho : IsOpen {y : E → ℝ | ∀ k, 0 < y k} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_apply k)
  have hu : ContDiff ℝ ∞ fun t : ℝ => Function.update (fun _ : E => (1 : ℝ)) e (1 + t) :=
    contDiff_pi.2 fun k => by
      by_cases hk : k = e
      · simpa [hk] using contDiff_const.add contDiff_id
      · simpa [hk] using contDiff_const
  have hd : ContDiffAt ℝ ∞
      (fun t : ℝ => Complex.reCLM (G (Function.update (fun _ : E => (1 : ℝ)) e (1 + t)))) 0 :=
    Complex.reCLM.contDiff.contDiffAt.comp 0 ((hG.contDiffAt (ho.mem_nhds fun k => by
      by_cases hk : k = e <;> simp [hk])).comp 0 hu.contDiffAt)
  refine Real.not_contDiffAt_pow_mul_abs_pow 0 m (hd.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds (neg_one_lt_zero (R := ℝ))] with t ht
  rw [hval _ (by linarith), Complex.reCLM_apply, Complex.ofReal_re, add_sub_cancel_left, pow_zero,
    one_mul]

/-- On the sphere with three punctures the odd powers of the distance of the first lambda length
from `1` are not smooth, although they are differentiable more and more often. -/
theorem not_isSmooth_pow_threePuncturedSphere (m : ℕ) :
    ¬ IsSmooth fun x : DecoratedSpace Surface.TwicePuncturedPlane.toSphere =>
      ((|Real.exp (signedLength x (Hyperbolic.Pleated.planeTriangulation.edgeSet 0) / 2) - 1| ^
        (2 * m + 1) : ℝ) : ℂ) :=
  not_isSmooth_abs_sub_one_pow Surface.TwicePuncturedPlane.isPuncturedSurface_toSphere
    Hyperbolic.Pleated.planeTriangulation 0 m

/-- On the sphere with three punctures the distance of the first lambda length from `1` is no
smooth function. -/
theorem not_isSmooth_threePuncturedSphere :
    ¬ IsSmooth fun x : DecoratedSpace Surface.TwicePuncturedPlane.toSphere =>
      ((|Real.exp (signedLength x (Hyperbolic.Pleated.planeTriangulation.edgeSet 0) / 2) - 1| :
        ℝ) : ℂ) := by
  simpa only [Nat.mul_zero, zero_add, pow_one] using not_isSmooth_pow_threePuncturedSphere 0

/-- On the sphere with three punctures the signed length of the middle edge, twice the logarithm
of a coordinate, is smooth. -/
theorem isSmooth_signedLength_threePuncturedSphere :
    IsSmooth fun x : DecoratedSpace Surface.TwicePuncturedPlane.toSphere =>
      ((signedLength x (Hyperbolic.Pleated.planeTriangulation.edgeSet 1) : ℝ) : ℂ) := by
  intro F E _ T
  classical
  have hS := Surface.TwicePuncturedPlane.isPuncturedSurface_toSphere
  obtain ⟨G, hG, eG⟩ := isSmooth_exp_signedLength hS
    (Hyperbolic.Pleated.planeTriangulation.edgeSet 1) F E T
  obtain ⟨-, -, -, Ψ, hΨ⟩ := exists_homeomorph_lambdaLength hS T
  have hne : ∀ y ∈ {y : E → ℝ | ∀ k, 0 < y k}, Complex.reCLM (G y) ≠ 0 := fun y hy => by
    have hx : y = fun k =>
        Real.exp (signedLength (Ψ.symm fun i => ⟨y i, hy i⟩) (T.edgeSet k) / 2) :=
      funext fun k => by simpa using hΨ (Ψ.symm fun i => ⟨y i, hy i⟩) k
    rw [hx, ← eG, Complex.reCLM_apply, Complex.ofReal_re]
    exact (Real.exp_pos _).ne'
  refine ⟨fun y => ((2 * Real.log (Complex.reCLM (G y)) : ℝ) : ℂ),
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_const.mul ((Complex.reCLM.contDiff.comp_contDiffOn hG).log hne)), fun x => ?_⟩
  simp only [← eG x, Complex.reCLM_apply, Complex.ofReal_re, Real.log_exp]
  push_cast
  ring

/-- So is a step from `0` to `1` along it, flat where that length vanishes. -/
theorem isSmooth_smoothTransition_threePuncturedSphere :
    IsSmooth fun x : DecoratedSpace Surface.TwicePuncturedPlane.toSphere =>
      ((Real.smoothTransition
        (signedLength x (Hyperbolic.Pleated.planeTriangulation.edgeSet 1)) : ℝ) : ℂ) := by
  intro F E _ T
  obtain ⟨G, hG, eG⟩ := isSmooth_signedLength_threePuncturedSphere F E T
  refine ⟨fun y => ((Real.smoothTransition (Complex.reCLM (G y)) : ℝ) : ℂ),
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (Real.smoothTransition.contDiff.comp_contDiffOn
        (Complex.reCLM.contDiff.comp_contDiffOn hG)), fun x => ?_⟩
  simp [← eG x]

end DecoratedSpace

/-- A point carries no ideal triangulation, so every function on its decorations is smooth. -/
theorem isSmooth_of_point (f : DecoratedSpace (id : PUnit.{1} → PUnit.{1}) → ℂ) :
    DecoratedSpace.IsSmooth f := by
  intro F E hE T
  exact (MondelloTorus.isEmpty_idealTriangulation_punit.false T).elim

namespace MondelloBracketExample

open LambdaTwoFormExample MondelloTorus

theorem cornerSucc_torus : cornerSucc torus = next := by
  funext p
  have h : ∃ q, Surface.CornerGlued torus.side q p := ⟨next p, (cornerGlued_iff p _).2 rfl⟩
  rw [cornerSucc, dif_pos h]
  exact (cornerGlued_iff p _).1 h.choose_spec

theorem generalizedAngle_torus (y : Fin 3 → ℝ) (p q : Fin 2 × Fin 3) :
    generalizedAngle torus y p q =
      ∑ i ∈ range (MondelloTorus.dist p q), cornerLength torus y (next^[i] p) := by
  have h : ∃ m, (cornerSucc torus)^[m] p = q :=
    ⟨_, by rw [cornerSucc_torus]; exact iterate_dist p q⟩
  have hf : Nat.find h = MondelloTorus.dist p q := (Nat.find_eq_iff h).2
    ⟨by rw [cornerSucc_torus]; exact iterate_dist p q, fun i hi => by
      rw [cornerSucc_torus]; exact iterate_ne_of_lt p q ⟨i, hi.trans (dist_lt p q)⟩ hi⟩
  rw [generalizedAngle, dif_pos h]
  exact Finset.sum_congr (congrArg range (by convert hf)) fun i _ => by rw [cornerSucc_torus]

/-- At `(1, 1, 1)` the first two lambda lengths have the bracket `-1/24`. -/
theorem mondelloBracket_torus_one :
    mondelloBracket torus ![1, 1, 1] (fun z => (z 0 : ℂ)) (fun z => (z 1 : ℂ)) = -(1 / 24) := by
  simp only [mondelloBracket, lengthDerivative, generalizedAngle_torus, fderiv_coordinate,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, cornerLength]
  simp [torus, torusSide, Surface.IdealTriangulation.ofSide, MondelloTorus.dist, place, next,
    sum_range_succ]
  norm_num

/-- At `(1, 2, 3)` it is `1/14`. -/
theorem mondelloBracket_torus_two :
    mondelloBracket torus ![1, 2, 3] (fun z => (z 0 : ℂ)) (fun z => (z 1 : ℂ)) = 1 / 14 := by
  simp only [mondelloBracket, lengthDerivative, generalizedAngle_torus, fderiv_coordinate,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, cornerLength]
  simp [torus, torusSide, Surface.IdealTriangulation.ofSide, MondelloTorus.dist, place, next,
    sum_range_succ]
  norm_num

end MondelloBracketExample

end Teichmuller

end
