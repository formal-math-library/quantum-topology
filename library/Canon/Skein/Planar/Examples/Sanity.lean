import Canon.Skein.Planar.Examples
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Card
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Matrix.Trace

open Set Metric Filter Topology TensorProduct
open scoped ContDiff

noncomputable section

universe u

namespace PlanarAlgebra.ExamplesSanity

open PlanarAlgebra

lemma isOrientedDiffeo_refl : IsOrientedDiffeo (Homeomorph.refl ℂ) := by
  refine ⟨contDiff_id, contDiff_id, fun z => ?_⟩
  have h : fderiv ℝ (⇑(Homeomorph.refl ℂ)) z = ContinuousLinearMap.id ℝ ℂ := fderiv_id
  rw [h, ContinuousLinearMap.coe_id, LinearMap.det_id]
  exact zero_lt_one

/-- Multiplication by `½`. -/
def half : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (1 / 2 : ℂ) (by norm_num)

lemma isOrientedDiffeo_half : IsOrientedDiffeo half := by
  have hc : (⇑half) = (1 / 2 : ℝ) • (id : ℂ → ℂ) := by
    funext w; simp [half, Complex.real_smul]
  refine ⟨?_, ?_, fun z => ?_⟩
  · rw [hc]; exact contDiff_id.const_smul (1 / 2 : ℝ)
  · rw [half, Homeomorph.mulLeft₀_symm_apply]; exact contDiff_const.mul contDiff_id
  · rw [hc, ((hasFDerivAt_id z).const_smul (1 / 2 : ℝ)).fderiv,
      ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id, LinearMap.det_smul,
      LinearMap.det_id,
      Complex.finrank_real_complex]
    norm_num

lemma mem_half_image_iff (z : ℂ) : z ∈ half '' closedBall 0 1 ↔ ‖z‖ ≤ 1 / 2 := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_closedBall_zero_iff] at hw
    simp only [half, Homeomorph.coe_mulLeft₀, norm_mul]
    norm_num; linarith
  · intro hz
    refine ⟨2 * z, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul]; norm_num; linarith
    · simp only [half, Homeomorph.coe_mulLeft₀]; ring

/-- No curves. -/
def emptyCurves : CurveSystem where
  m := 0
  l := 0
  curve := fun s => by rcases s with a | a <;> exact a.elim0
  smooth := fun s => by rcases s with a | a <;> exact a.elim0
  regular := fun s => by rcases s with a | a <;> exact a.elim0
  injOn_arc := fun a => a.elim0
  periodic := fun c => c.elim0
  injOn_loop := fun c => c.elim0
  disjoint := fun s => by rcases s with a | a <;> exact a.elim0

lemma emptyCurves_support : emptyCurves.support = ∅ := by
  ext z
  simp only [CurveSystem.support, mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
  intro s
  rcases s with a | a <;> exact a.elim0

/-- The diagram with `n ≤ 1` internal discs (`half` the disc when `n = 1`), no marks, no strings. -/
def roundDiagram (n : ℕ) (hn : n ≤ 1) : PlanarDiagram where
  n := n
  chart := fun i => if (i : ℕ) = 0 then Homeomorph.refl ℂ else half
  chart_diffeo := fun i => by split_ifs; exacts [isOrientedDiffeo_refl, isOrientedDiffeo_half]
  chart_zero := by simp
  inside := fun i => by
    simp only [Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte]
    intro z hz
    rw [mem_half_image_iff] at hz
    rw [mem_ball_zero_iff]; linarith
  disjoint := fun i j h => absurd (Fin.ext (by have := i.isLt; have := j.isLt; omega)) h
  colour := fun _ => 0
  marks := fun _ => ∅
  card_marks := fun _ => by simp
  marks_sub := fun _ => by simp
  curves := emptyCurves
  interior := by rw [emptyCurves_support]; simp
  transversal := fun x => x.1.elim0
  ends := ⟨fun x => x.1.elim0, fun x => x.1.elim0, fun p ⟨i, hi⟩ => by simp at hi⟩

lemma roundDiagram_zero_complement : (roundDiagram 0 (by norm_num)).complement = ball 0 1 := by
  ext z
  simp only [PlanarDiagram.complement, Set.mem_sdiff, mem_union, mem_iUnion]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rintro (hs | ⟨i, -⟩)
  · have h' : z ∈ emptyCurves.support := hs
    rw [emptyCurves_support] at h'; exact h'
  · exact i.elim0

lemma isPreconnected_annulus : IsPreconnected {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 1} := by
  have h : {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 1} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) ''
        (Ioo (1 / 2) 1 ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(‖z‖, Complex.arg z), ⟨⟨h1, h2⟩, trivial⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨r, θ⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      have hr : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact Complex.norm_of_nonneg (by linarith)
      exact ⟨by rw [hr]; exact h1, by rw [hr]; exact h2⟩
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- The regions exclude the internal discs: with one internal disc of radius `½` and no strings
the complement is the open annulus `½ < ‖z‖ < 1`. Would fail if the complement kept the internal
discs (regions would then be the whole open disc). Catalogue: qt-def-planar-tangle. -/
theorem roundDiagram_one_complement :
    (roundDiagram 1 le_rfl).complement = {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 1} := by
  have e : ∀ i : Fin 1, (roundDiagram 1 le_rfl).disc i.succ = half '' closedBall 0 1 :=
    fun i => by simp [PlanarDiagram.disc, roundDiagram]
  have hd : ∀ z : ℂ, (∃ i : Fin 1, z ∈ (roundDiagram 1 le_rfl).disc i.succ) ↔ ‖z‖ ≤ 1 / 2 := by
    intro z
    rw [← mem_half_image_iff]
    simp only [e]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩
  ext z
  have hs : z ∉ (roundDiagram 1 le_rfl).curves.support := fun h => by
    have h' : z ∈ emptyCurves.support := h
    rw [emptyCurves_support] at h'; exact h'
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨lt_of_not_ge fun h => h2 (Or.inr (mem_iUnion.2 ((hd z).2 h))), mem_ball_zero_iff.1 h1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨mem_ball_zero_iff.2 h2, ?_⟩
    rintro (h | h)
    · exact hs h
    · exact absurd ((hd z).1 (mem_iUnion.1 h)) (not_le.2 h1)

/-- The empty `0`-tangle, black (`b = true`) or white. -/
def emptyTangle (b : Bool) : PlanarTangle where
  diagram := roundDiagram 0 (by norm_num)
  black := if b then ball 0 1 else ∅
  black_sub := by rw [roundDiagram_zero_complement]; cases b <;> simp
  black_union := by
    intro x hx
    rw [roundDiagram_zero_complement]
    cases b
    · simp at hx
    · simpa using connectedComponentIn_subset (ball (0 : ℂ) 1) x
  alternate := by
    intro x hx y hy hne
    have hc : IsPreconnected (roundDiagram 0 (by norm_num)).complement := by
      rw [roundDiagram_zero_complement]; exact (convex_ball 0 1).isPreconnected
    rw [hc.connectedComponentIn hx, hc.connectedComponentIn hy] at hne
    exact absurd rfl hne
  star := fun _ => ∅
  star_zero := fun _ _ => rfl
  star_spec := fun _ h => (h rfl).elim

/-- The `0`-tangle with one internal `0`-disc of radius `½` and no strings; its annulus is black
(`b = true`) or white. -/
def holeTangle (b : Bool) : PlanarTangle where
  diagram := roundDiagram 1 le_rfl
  black := if b then {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 1} else ∅
  black_sub := by rw [roundDiagram_one_complement]; cases b <;> simp
  black_union := by
    intro x hx
    rw [roundDiagram_one_complement]
    cases b
    · simp at hx
    · simpa using connectedComponentIn_subset {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 1} x
  alternate := by
    intro x hx y hy hne
    have hc : IsPreconnected (roundDiagram 1 le_rfl).complement := by
      rw [roundDiagram_one_complement]; exact isPreconnected_annulus
    rw [hc.connectedComponentIn hx, hc.connectedComponentIn hy] at hne
    exact absurd rfl hne
  star := fun _ => ∅
  star_zero := fun _ _ => rfl
  star_spec := fun _ h => (h rfl).elim

lemma emptyTangle_black_mem : (0 : ℂ) ∈ (emptyTangle true).black := by
  simp [emptyTangle]

lemma zeroTangle_two_kinds :
    (emptyTangle true).IsOuterBlack ∧ ¬(emptyTangle false).IsOuterBlack := by
  refine ⟨⟨0, zero_lt_one, fun z hz => ?_⟩, ?_⟩
  · simpa [emptyTangle] using hz.2
  · rintro ⟨r, hr, h⟩
    have hmax : max r 0 < 1 := max_lt hr zero_lt_one
    have ht0 : 0 ≤ (max r 0 + 1) / 2 := by linarith [le_max_right r 0]
    have hn : ‖(((max r 0 + 1) / 2 : ℝ) : ℂ)‖ = (max r 0 + 1) / 2 := Complex.norm_of_nonneg ht0
    have := h ⟨by rw [hn]; linarith [le_max_left r 0], by rw [hn]; linarith⟩
    simp [emptyTangle] at this

/-- Diffeomorphism of tangles is reflexive. -/
lemma equiv_refl (T : PlanarTangle) : T.Equiv T := by
  refine ⟨Homeomorph.refl ℂ, isOrientedDiffeo_refl, by simp, rfl, fun i j h => ?_, by simp,
    by simp⟩
  obtain rfl := Fin.ext h
  simp

open Classical in
lemma discColour_zero {T : PlanarTangle} {i : Fin (T.diagram.n + 1)}
    (h : T.diagram.colour i = 0) : T.discColour i = .zero (decide (T.IsBlackAt i)) := by
  unfold PlanarTangle.discColour; rw [h]

/-- The zero planar algebra: every space `PUnit`. -/
def zeroPA : PlanarAlgebra ℚ (fun _ => PUnit) where
  Z _ := 0
  Z_equiv _ _ _ _ _ _ := heq_of_eq (Subsingleton.elim _ _)
  Z_renumber _ _ _ _ _ _ _ := heq_of_eq (Subsingleton.elim _ _)
  Z_comp _ _ _ _ _ _ _ _ _ _ _ := heq_of_eq (Subsingleton.elim _ _)
  Z_id _ _ _ _ := heq_of_eq (Subsingleton.elim _ _)

/-- Re-indexing a product over the discs of a composite `T ∘ᵢ S`. -/
lemma prod_insert_aux {A : Type*} [CommMonoid A] {a b c : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hia : i ≤ a)
    (hc : c + 1 = a + b) (x : Fin c → A) (y : Fin a → A) (w : Fin b → A)
    (h1 : ∀ (j : Fin a) (r : Fin c), (j : ℕ) + 1 ≠ i →
      (r : ℕ) + 1 = (if (j : ℕ) + 1 < i then (j : ℕ) + 1 else j + b) → x r = y j)
    (h2 : ∀ (j : Fin b) (r : Fin c), (r : ℕ) + 1 = i + j → x r = w j)
    (h3 : ∀ j : Fin a, (j : ℕ) + 1 = i → y j = ∏ k, w k) : ∏ r, x r = ∏ j, y j := by
  classical
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, a = i' + 1 + m := ⟨a - (i' + 1), by omega⟩
  obtain rfl : c = i' + b + m := by omega
  let X : ℕ → A := fun r => if h : r < i' + b + m then x ⟨r, h⟩ else 1
  let Y : ℕ → A := fun r => if h : r < i' + 1 + m then y ⟨r, h⟩ else 1
  let W : ℕ → A := fun r => if h : r < b then w ⟨r, h⟩ else 1
  have ex : ∏ r, x r = ∏ r ∈ Finset.range (i' + b + m), X r := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun r _ => by simp only [X, dif_pos r.isLt]
  have ey : ∏ r, y r = ∏ r ∈ Finset.range (i' + 1 + m), Y r := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun r _ => by simp only [Y, dif_pos r.isLt]
  have ew : ∏ r, w r = ∏ r ∈ Finset.range b, W r := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun r _ => by simp only [W, dif_pos r.isLt]
  rw [ex, ey, Finset.prod_range_add, Finset.prod_range_add, Finset.prod_range_add,
    Finset.prod_range_add, Finset.prod_range_one]
  have e1 : ∏ r ∈ Finset.range i', X r = ∏ r ∈ Finset.range i', Y r := by
    refine Finset.prod_congr rfl fun r hr => ?_
    have hr := Finset.mem_range.1 hr
    simp only [X, Y, dif_pos (show r < i' + b + m by omega), dif_pos (show r < i' + 1 + m by omega)]
    exact h1 ⟨r, by omega⟩ ⟨r, by omega⟩ (by dsimp only; omega) (by dsimp only; split_ifs <;> omega)
  have e2 : ∏ k ∈ Finset.range b, X (i' + k) = Y (i' + 0) := by
    simp only [Y, add_zero, dif_pos (show i' < i' + 1 + m by omega)]
    rw [h3 ⟨i', by omega⟩ rfl, ew]
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    simp only [X, W, dif_pos (show i' + k < i' + b + m by omega), dif_pos hk]
    exact h2 ⟨k, hk⟩ ⟨i' + k, by omega⟩ (by dsimp only; omega)
  have e3 : ∏ k ∈ Finset.range m, X (i' + b + k) = ∏ k ∈ Finset.range m, Y (i' + 1 + k) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk := Finset.mem_range.1 hk
    simp only [X, Y, dif_pos (show i' + b + k < i' + b + m by omega),
      dif_pos (show i' + 1 + k < i' + 1 + m by omega)]
    exact h1 ⟨i' + 1 + k, by omega⟩ ⟨i' + b + k, by omega⟩ (by dsimp only; omega)
      (by dsimp only; split_ifs <;> omega)
  rw [e1, e2, e3]

/-- The product planar algebra on a commutative `ℚ`-algebra `A`: every space `A`,
`Z(T)(x) = ∏ᵢ xᵢ` (strings and loops ignored, `δ = 1`). -/
def prodPA (A : Type) [CommRing A] [Algebra ℚ A] : PlanarAlgebra ℚ (fun _ => A) where
  Z T := MultilinearMap.mkPiAlgebra ℚ (Fin T.diagram.n) A
  Z_equiv T S h x y hxy := heq_of_eq (by
    obtain ⟨-, -, -, hn, -⟩ := h
    simp only [MultilinearMap.mkPiAlgebra_apply]
    exact Fintype.prod_equiv (finCongr hn) _ _ fun i => eq_of_heq (hxy i _ rfl))
  Z_renumber T S σ _ x y hxy := heq_of_eq (by
    simp only [MultilinearMap.mkPiAlgebra_apply]
    exact Fintype.prod_equiv σ _ _ fun i => eq_of_heq (hxy i))
  Z_comp T S R i hc x y w h1 h2 h3 := heq_of_eq (by
    obtain ⟨T', S', -, t, ⟨-, -, -, hTn, -⟩, ⟨-, -, -, hSn, -⟩, -, hti, ht0, -, -, -, hn, -⟩ := hc
    simp only [MultilinearMap.mkPiAlgebra_apply]
    have ht := t.isLt
    have ht1 : (t : ℕ) ≠ 0 := fun h => ht0 (Fin.ext h)
    refine prod_insert_aux i (by omega) (by omega) (by omega) x y w
      (fun j r hj hr => eq_of_heq (h1 j r hj hr)) (fun j r hr => eq_of_heq (h2 j r hr))
      fun j hj => ?_
    have := eq_of_heq (h3 j hj)
    rwa [MultilinearMap.mkPiAlgebra_apply] at this)
  Z_id E hE x i := heq_of_eq (by
    have : Subsingleton (Fin E.diagram.n) := by rw [hE.1]; infer_instance
    simp only [MultilinearMap.mkPiAlgebra_apply]
    exact Fintype.prod_subsingleton x i)

/-- The empty white `0`-tangle as a class of `T_0(L)`. -/
def emptyClass (L : ℕ → Type u) : TangleClasses L 0 :=
  Quot.mk _ ⟨⟨emptyTangle false, fun i => (i : Fin 0).elim0⟩, rfl,
    fun _ => zeroTangle_two_kinds.2⟩

/-- A set split by two disjoint open sets: when the trace of the first is preconnected, it is the
connected component of each of its points. -/
lemma connectedComponentIn_eq_inter {C U V : Set ℂ} (hC : C ⊆ U ∪ V) (hU : IsOpen U)
    (hV : IsOpen V) (hUV : Disjoint U V) (hp : IsPreconnected (C ∩ U)) {x : ℂ}
    (hx : x ∈ C ∩ U) : connectedComponentIn C x = C ∩ U := by
  refine Subset.antisymm (subset_inter (connectedComponentIn_subset C x) ?_)
    (hp.subset_connectedComponentIn hx inter_subset_left)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV hUV
    ((connectedComponentIn_subset C x).trans hC) ⟨x, mem_connectedComponentIn hx.1, hx.2⟩

/-- The round loop of radius `½`, counterclockwise. -/
def loopCurve (t : ℝ) : ℂ := 1 / 2 * Complex.exp (↑(2 * Real.pi * t) * Complex.I)

lemma hasDerivAt_loopCurve (t : ℝ) : HasDerivAt loopCurve
    (1 / 2 * (Complex.exp (↑(2 * Real.pi * t) * Complex.I) * (↑(2 * Real.pi) * Complex.I))) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((2 * Real.pi * t : ℝ) : ℂ)) ((2 * Real.pi : ℝ) : ℂ) t := by
    have := ((hasDerivAt_id t).const_mul (2 * Real.pi)).ofReal_comp
    rwa [mul_one] at this
  exact ((h1.mul_const Complex.I).cexp).const_mul (1 / 2)

lemma norm_loopCurve (t : ℝ) : ‖loopCurve t‖ = 1 / 2 := by
  rw [loopCurve, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; norm_num

lemma loopCurve_add_one (t : ℝ) : loopCurve (t + 1) = loopCurve t := by
  rw [loopCurve, loopCurve, show ((2 * Real.pi * (t + 1) : ℝ) : ℂ) * Complex.I =
    ↑(2 * Real.pi * t) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

/-- One closed curve, the round loop. -/
def loopCurves : CurveSystem where
  m := 0
  l := 1
  curve := fun _ => loopCurve
  smooth := fun _ => contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp)
  regular := fun _ t => by
    rw [(hasDerivAt_loopCurve t).deriv]
    refine mul_ne_zero (by norm_num) (mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) Complex.I_ne_zero))
  injOn_arc := fun a => a.elim0
  periodic := fun _ t => loopCurve_add_one t
  injOn_loop := fun _ s hs t ht h => by
    have h' : Complex.exp (↑(2 * Real.pi * s) * Complex.I) =
        Complex.exp (↑(2 * Real.pi * t) * Complex.I) :=
      mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h'
    have him := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat] at him
    have hst : s = t + n := by
      have hπ := Real.pi_pos
      have : 2 * Real.pi * s = 2 * Real.pi * (t + n) := by linarith
      exact mul_left_cancel₀ (by positivity) this
    have h1 : (n : ℝ) < 1 := by linarith [hs.1, hs.2, ht.1, ht.2]
    have h2 : (-1 : ℝ) < n := by linarith [hs.1, hs.2, ht.1, ht.2]
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    obtain rfl : n = 0 := by omega
    simpa using hst
  disjoint := fun s s' h => by
    rcases s with a | a
    · exact a.elim0
    rcases s' with b | b
    · exact b.elim0
    exact absurd (congrArg Sum.inr (Subsingleton.elim a b)) h

lemma loopCurves_support : loopCurves.support = sphere 0 (1 / 2) := by
  ext z
  simp only [CurveSystem.support, mem_iUnion, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨s, t, -, rfl⟩
    exact norm_loopCurve t
  · intro hz
    have hθ1 := Complex.neg_pi_lt_arg z
    have hθ2 := Complex.arg_le_pi z
    have hπ := Real.pi_pos
    have hz' : (1 / 2 : ℂ) * Complex.exp (↑(Complex.arg z) * Complex.I) = z := by
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I z, hz]
      push_cast; ring
    by_cases h0 : 0 ≤ Complex.arg z
    · refine ⟨.inr ⟨0, zero_lt_one⟩, Complex.arg z / (2 * Real.pi), ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_le_one (by positivity)]; linarith
      · show loopCurve _ = z
        rw [loopCurve, show 2 * Real.pi * (Complex.arg z / (2 * Real.pi)) = Complex.arg z by
          field_simp, hz']
    · refine ⟨.inr ⟨0, zero_lt_one⟩, Complex.arg z / (2 * Real.pi) + 1, ⟨?_, ?_⟩, ?_⟩
      · have : -(1 / 2 : ℝ) < Complex.arg z / (2 * Real.pi) := by
          rw [lt_div_iff₀ (by positivity)]; linarith
        linarith
      · have : Complex.arg z / (2 * Real.pi) < 0 :=
          div_neg_of_neg_of_pos (by linarith) (by positivity)
        linarith
      · show loopCurve _ = z
        rw [loopCurve_add_one, loopCurve,
          show 2 * Real.pi * (Complex.arg z / (2 * Real.pi)) = Complex.arg z by field_simp, hz']

/-- The `0`-tangle diagram with no internal discs and one round loop. -/
def loopDiagram : PlanarDiagram where
  n := 0
  chart := fun _ => Homeomorph.refl ℂ
  chart_diffeo := fun _ => isOrientedDiffeo_refl
  chart_zero := rfl
  inside := fun i => i.elim0
  disjoint := fun i => i.elim0
  colour := fun _ => 0
  marks := fun _ => ∅
  card_marks := fun _ => by simp
  marks_sub := fun _ => by simp
  curves := loopCurves
  interior := by
    rw [loopCurves_support]
    rintro z ⟨hz, -⟩
    rw [mem_sphere_zero_iff_norm] at hz
    refine ⟨by rw [mem_ball_zero_iff, hz]; norm_num, by simp⟩
  transversal := fun x => x.1.elim0
  ends := ⟨fun x => x.1.elim0, fun x => x.1.elim0, fun p ⟨i, hi⟩ => by simp at hi⟩

lemma mem_loopDiagram_complement (z : ℂ) :
    z ∈ loopDiagram.complement ↔ ‖z‖ < 1 ∧ ‖z‖ ≠ 1 / 2 := by
  have hs : loopDiagram.curves.support = sphere 0 (1 / 2) := loopCurves_support
  simp only [PlanarDiagram.complement, hs, Set.mem_sdiff, mem_union, mem_iUnion,
    mem_ball_zero_iff, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (Or.inl h)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rintro (h | ⟨i, -⟩)
    · exact h2 h
    · exact i.elim0

lemma loopDiagram_complement_sub :
    loopDiagram.complement ⊆ ball 0 (1 / 2) ∪ {z : ℂ | 1 / 2 < ‖z‖} := fun z hz => by
  rw [mem_loopDiagram_complement] at hz
  rcases lt_or_gt_of_ne hz.2 with h | h
  · exact Or.inl (mem_ball_zero_iff.2 h)
  · exact Or.inr h

lemma isOpen_norm_gt (r : ℝ) : IsOpen {z : ℂ | r < ‖z‖} :=
  isOpen_lt continuous_const continuous_norm

lemma disjoint_ball_norm_gt (r : ℝ) : Disjoint (ball (0 : ℂ) r) {z : ℂ | r < ‖z‖} :=
  Set.disjoint_left.2 fun z h1 h2 => by
    rw [mem_ball_zero_iff] at h1; exact lt_asymm h1 h2

lemma loopDiagram_inner : loopDiagram.complement ∩ ball 0 (1 / 2) = ball 0 (1 / 2) := by
  refine inter_eq_right.2 fun z hz => ?_
  rw [mem_ball_zero_iff] at hz
  rw [mem_loopDiagram_complement]
  exact ⟨by linarith, hz.ne⟩

lemma loopDiagram_outer :
    loopDiagram.complement ∩ {z : ℂ | 1 / 2 < ‖z‖} = {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 1} := by
  ext z
  simp only [mem_inter_iff, mem_loopDiagram_complement, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨⟨h2, h1.ne'⟩, h1⟩⟩

lemma loopDiagram_component_inner {x : ℂ} (hx : x ∈ ball (0 : ℂ) (1 / 2)) :
    connectedComponentIn loopDiagram.complement x = ball 0 (1 / 2) := by
  rw [← loopDiagram_inner] at hx ⊢
  exact connectedComponentIn_eq_inter loopDiagram_complement_sub isOpen_ball (isOpen_norm_gt _)
    (disjoint_ball_norm_gt _) (by rw [loopDiagram_inner]; exact (convex_ball 0 _).isPreconnected) hx

lemma loopDiagram_component_outer {x : ℂ} (hx : x ∈ loopDiagram.complement)
    (hx' : 1 / 2 < ‖x‖) :
    connectedComponentIn loopDiagram.complement x = {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 1} := by
  rw [← loopDiagram_outer]
  exact connectedComponentIn_eq_inter (loopDiagram_complement_sub.trans (union_comm _ _).le)
    (isOpen_norm_gt _) isOpen_ball (disjoint_ball_norm_gt _).symm
    (by rw [loopDiagram_outer]; exact isPreconnected_annulus) ⟨hx, hx'⟩

/-- The round loop `0`-tangle: one closed string of radius `½`, the disc inside it black, white
next to `∂D₀`. -/
def loopTangle : PlanarTangle where
  diagram := loopDiagram
  black := ball 0 (1 / 2)
  black_sub := fun z hz => by
    rw [loopDiagram_inner.symm] at hz; exact hz.1
  black_union := fun x hx => (loopDiagram_component_inner hx).le
  alternate := by
    intro x hx y hy hne _
    have hx' := loopDiagram_complement_sub hx
    have hy' := loopDiagram_complement_sub hy
    rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
    · exact absurd ((loopDiagram_component_inner hx').trans
        (loopDiagram_component_inner hy').symm) hne
    · exact iff_of_true hx' fun h => (disjoint_ball_norm_gt _).le_bot ⟨h, hy'⟩
    · exact iff_of_false (fun h => (disjoint_ball_norm_gt _).le_bot ⟨h, hx'⟩) (not_not.2 hy')
    · exact absurd ((loopDiagram_component_outer hx hx').trans
        (loopDiagram_component_outer hy hy').symm) hne
  star := fun _ => ∅
  star_zero := fun _ _ => rfl
  star_spec := fun _ h => (h rfl).elim

lemma loopTangle_isLoops : loopTangle.IsLoops 1 := ⟨rfl, rfl, rfl, rfl⟩

lemma not_isOuterBlack_loopTangle : ¬loopTangle.IsOuterBlack := by
  rintro ⟨r, hr, h⟩
  have hmax : max r (1 / 2) < 1 := max_lt hr (by norm_num)
  have ht0 : 0 ≤ (max r (1 / 2) + 1) / 2 := by linarith [le_max_right r (1 / 2)]
  have hn : ‖(((max r (1 / 2) + 1) / 2 : ℝ) : ℂ)‖ = (max r (1 / 2) + 1) / 2 :=
    Complex.norm_of_nonneg ht0
  have := h ⟨by rw [hn]; linarith [le_max_left r (1 / 2)], by rw [hn]; linarith⟩
  have h2 : ‖(((max r (1 / 2) + 1) / 2 : ℝ) : ℂ)‖ < 1 / 2 := mem_ball_zero_iff.1 this
  rw [hn] at h2
  linarith [le_max_right r (1 / 2)]

/-- The empty `0`-tangles have colour `0` of their own shading: `V₀^black` and `V₀^white` are
different spaces. Would fail if the colour forgot the shading.
Catalogue: qt-def-planar-algebra-5. -/
theorem discColour_emptyTangle (b : Bool) : (emptyTangle b).discColour 0 = .zero b := by
  rw [discColour_zero (T := emptyTangle b) (i := 0) rfl]
  cases b
  · simp [PlanarTangle.IsBlackAt, zeroTangle_two_kinds.2]
  · simp [PlanarTangle.IsBlackAt, zeroTangle_two_kinds.1]

lemma loopTangle_strings (c : Fin loopTangle.diagram.curves.l) :
    loopTangle.strings (.inr c) = sphere 0 (1 / 2) := by
  rw [← loopCurves_support]
  ext w
  simp only [PlanarTangle.strings, CurveSystem.support, mem_iUnion]
  refine ⟨fun h => ⟨.inr c, h⟩, fun ⟨s, hs⟩ => ?_⟩
  rcases s with a | a
  · exact (a : Fin 0).elim0
  · obtain rfl : a = c := Fin.ext (by
      have ha := a.isLt; have hc := c.isLt
      change (a : ℕ) < 1 at ha; change (c : ℕ) < 1 at hc; omega)
    exact hs

variable {K : Type} [Field K]

/-- `r (cos θ + i sin θ)`. -/
def polar (r θ : ℝ) : ℂ := r * (Complex.cos θ + Complex.sin θ * Complex.I)

lemma polar_eq_exp (r θ : ℝ) : polar r θ = r * Complex.exp (θ * Complex.I) := by
  rw [polar, Complex.exp_mul_I]

lemma norm_polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polar r θ‖ = r := by
  rw [polar, norm_mul, Complex.norm_cos_add_sin_mul_I, mul_one, Complex.norm_of_nonneg hr]

lemma im_polar (r θ : ℝ) : (polar r θ).im = r * Real.sin θ := by
  simp [polar, Complex.mul_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma arg_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-Real.pi) Real.pi) : (polar r θ).arg = θ := by
  rw [polar, Complex.arg_real_mul _ hr, Complex.arg_cos_add_sin_mul_I hθ]

lemma continuous_polar {f g : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun p => polar (f p) (g p) := by
  unfold polar
  exact (Complex.continuous_ofReal.comp hf).mul ((Complex.continuous_cos.comp
    (Complex.continuous_ofReal.comp hg)).add ((Complex.continuous_sin.comp
      (Complex.continuous_ofReal.comp hg)).mul continuous_const))

/-- The radius `½ + max(0, sin θ)/4` of the bead's outer boundary in direction `θ`. -/
def beadRadius (θ : ℝ) : ℝ := 1 / 2 + max 0 (Real.sin θ) / 4

lemma beadRadius_bounds (θ : ℝ) : 1 / 2 ≤ beadRadius θ ∧ beadRadius θ ≤ 3 / 4 := by
  have h1 := le_max_left 0 (Real.sin θ)
  have h2 : max 0 (Real.sin θ) ≤ 1 := max_le zero_le_one (Real.sin_le_one θ)
  unfold beadRadius; constructor <;> linarith

/-- The bead string. -/
def beadCurve (t : ℝ) : ℂ := polar (1 / 2 + Real.sin (Real.pi * t) / 4) (Real.pi * t)

/-- `H(z) = ‖z‖² - ‖z‖/2 - max(0, im z)/4`: negative inside the bead, positive outside the bead
and `D₁`, zero on the bead string. -/
def beadSep (z : ℂ) : ℝ := ‖z‖ ^ 2 - ‖z‖ / 2 - max 0 z.im / 4

lemma continuous_beadSep : Continuous beadSep := by
  unfold beadSep; fun_prop

lemma beadSep_polar {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    beadSep (polar r θ) = r * (r - beadRadius θ) := by
  have : max 0 (r * Real.sin θ) = r * max 0 (Real.sin θ) := by
    rw [mul_max_of_nonneg _ _ hr, mul_zero]
  rw [beadSep, norm_polar hr, im_polar, this, beadRadius]; ring

lemma beadSep_eq (z : ℂ) : beadSep z = ‖z‖ * (‖z‖ - beadRadius z.arg) := by
  conv_lhs => rw [← Complex.norm_mul_cos_add_sin_mul_I z]
  exact beadSep_polar (norm_nonneg z) _

lemma pi_mul_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ Real.pi * t ∧ Real.pi * t ≤ Real.pi :=
  ⟨mul_nonneg Real.pi_pos.le ht.1, mul_le_of_le_one_right Real.pi_pos.le ht.2⟩

lemma beadSep_beadCurve {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : beadSep (beadCurve t) = 0 := by
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (pi_mul_mem ht).1 (pi_mul_mem ht).2
  rw [beadCurve, beadSep_polar (by linarith) _, beadRadius, max_eq_right hs]; ring

lemma norm_beadCurve (t : ℝ) : ‖beadCurve t‖ = 1 / 2 + Real.sin (Real.pi * t) / 4 :=
  norm_polar (by linarith [Real.neg_one_le_sin (Real.pi * t)]) _

lemma beadCurve_zero : beadCurve 0 = 1 / 2 := by simp [beadCurve, polar]

lemma beadCurve_one : beadCurve 1 = -1 / 2 := by norm_num [beadCurve, polar]

lemma hasDerivAt_beadCurve (t : ℝ) : HasDerivAt beadCurve
    (((Real.pi * Real.cos (Real.pi * t) / 4 : ℝ) : ℂ) * Complex.exp (↑(Real.pi * t) * Complex.I) +
      ((1 / 2 + Real.sin (Real.pi * t) / 4 : ℝ) : ℂ) * (Complex.exp (↑(Real.pi * t) * Complex.I) *
        (↑Real.pi * Complex.I))) t := by
  have h1 : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi t := by
    simpa using (hasDerivAt_id t).const_mul Real.pi
  have hr : HasDerivAt (fun t : ℝ => ((1 / 2 + Real.sin (Real.pi * t) / 4 : ℝ) : ℂ))
      ((Real.pi * Real.cos (Real.pi * t) / 4 : ℝ) : ℂ) t := by
    convert (((h1.sin).div_const 4).const_add (1 / 2)).ofReal_comp using 1; push_cast; ring
  have he : HasDerivAt (fun t : ℝ => Complex.exp (↑(Real.pi * t) * Complex.I))
      (Complex.exp (↑(Real.pi * t) * Complex.I) * (↑Real.pi * Complex.I)) t :=
    (h1.ofReal_comp.mul_const Complex.I).cexp
  have hb : beadCurve = fun t => ((1 / 2 + Real.sin (Real.pi * t) / 4 : ℝ) : ℂ) *
      Complex.exp (↑(Real.pi * t) * Complex.I) := by
    funext t; rw [beadCurve, polar_eq_exp]
  rw [hb]; exact hr.mul he

lemma deriv_beadCurve_zero : deriv beadCurve 0 = Real.pi / 4 + Real.pi / 2 * Complex.I := by
  rw [(hasDerivAt_beadCurve 0).deriv]; simp; ring

lemma deriv_beadCurve_one : deriv beadCurve 1 = Real.pi / 4 - Real.pi / 2 * Complex.I := by
  rw [(hasDerivAt_beadCurve 1).deriv]; simp; ring

lemma beadCurves_index (s : Fin 1 ⊕ Fin 0) : s = .inl 0 := by
  rcases s with a | a
  · rw [Subsingleton.elim a 0]
  · exact a.elim0

/-- One arc, the bead string. -/
def beadCurves : CurveSystem where
  m := 1
  l := 0
  curve := fun _ => beadCurve
  smooth := fun _ => by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => Real.pi * t := contDiff_const.mul contDiff_id
    have hb : beadCurve = fun t => ((1 / 2 + Real.sin (Real.pi * t) / 4 : ℝ) : ℂ) *
        Complex.exp (↑(Real.pi * t) * Complex.I) := by
      funext t; rw [beadCurve, polar_eq_exp]
    rw [hb]
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.add
      ((Real.contDiff_sin.comp h1).div_const 4))).mul
      ((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const).cexp
  regular := fun _ t => by
    rw [(hasDerivAt_beadCurve t).deriv, show ∀ a b e : ℂ, a * e + b * (e * (↑Real.pi * Complex.I)) =
      e * (a + b * (↑Real.pi * Complex.I)) from fun a b e => by ring]
    refine mul_ne_zero (Complex.exp_ne_zero _) fun h => ?_
    have := congrArg Complex.im h
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, Complex.zero_im, zero_add, mul_zero, mul_one,
      zero_mul, add_zero] at this
    have := Real.neg_one_le_sin (Real.pi * t)
    have := Real.pi_pos
    nlinarith
  injOn_arc := fun _ s hs t ht h => by
    have h' := congrArg Complex.arg (show beadCurve s = beadCurve t from h)
    have hr : ∀ u : ℝ, 0 < 1 / 2 + Real.sin (Real.pi * u) / 4 :=
      fun u => by linarith [Real.neg_one_le_sin (Real.pi * u)]
    rw [beadCurve, beadCurve, arg_polar (hr s) ⟨by linarith [(pi_mul_mem hs).1, Real.pi_pos],
      (pi_mul_mem hs).2⟩, arg_polar (hr t) ⟨by linarith [(pi_mul_mem ht).1, Real.pi_pos],
      (pi_mul_mem ht).2⟩] at h'
    exact mul_left_cancel₀ Real.pi_ne_zero h'
  periodic := fun c => c.elim0
  injOn_loop := fun c => c.elim0
  disjoint := fun s s' h => absurd ((beadCurves_index s).trans (beadCurves_index s').symm) h

lemma mem_beadCurves_support (z : ℂ) :
    z ∈ beadCurves.support ↔ ∃ t ∈ Icc (0 : ℝ) 1, beadCurve t = z := by
  simp only [CurveSystem.support, mem_iUnion, mem_image]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨.inl ⟨0, zero_lt_one⟩, h⟩⟩

lemma fderiv_half_symm (p v : ℂ) : fderiv ℝ (⇑half.symm) p v = 2 * v := by
  have : ⇑half.symm = fun x => (1 / 2 : ℂ)⁻¹ * x := by
    funext x; rw [half, Homeomorph.mulLeft₀_symm_apply]
  have hd : HasFDerivAt (fun x : ℂ => (1 / 2 : ℂ)⁻¹ * x)
      ((1 / 2 : ℂ)⁻¹ • ContinuousLinearMap.id ℝ ℂ) p := (hasFDerivAt_id p).const_mul _
  rw [this, hd.fderiv]
  simp

lemma half_symm_apply (p : ℂ) : half.symm p = 2 * p := by
  rw [half, Homeomorph.mulLeft₀_symm_apply]; norm_num

lemma mem_half_sphere (z : ℂ) : z ∈ half '' sphere 0 1 ↔ ‖z‖ = 1 / 2 := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hw
    simp [half, hw]
  · intro hz
    refine ⟨2 * z, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_mul, hz]; norm_num
    · simp only [half, Homeomorph.coe_mulLeft₀]; ring

open Classical in
/-- The beaded-loop diagram: `D₁ = ½ D` a `1`-disc, marks `½` and `-½`, one string between them
outside `D₁`. -/
def beadDiagram : PlanarDiagram where
  n := 1
  chart := fun i => if (i : ℕ) = 0 then Homeomorph.refl ℂ else half
  chart_diffeo := fun i => by split_ifs; exacts [isOrientedDiffeo_refl, isOrientedDiffeo_half]
  chart_zero := by simp
  inside := fun i => by
    simp only [Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte]
    intro z hz
    rw [mem_half_image_iff] at hz
    rw [mem_ball_zero_iff]; linarith
  disjoint := fun i j h => absurd (Fin.ext (by have := i.isLt; have := j.isLt; omega)) h
  colour := fun i => if (i : ℕ) = 0 then 0 else 1
  marks := fun i => if (i : ℕ) = 0 then ∅ else {1 / 2, -1 / 2}
  card_marks := fun i => by
    split_ifs
    · rfl
    · rw [Finset.card_pair (by norm_num)]
  marks_sub := fun i => by
    split_ifs
    · simp
    · intro p hp
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff] at hp
      rw [mem_half_sphere]
      rcases hp with rfl | rfl <;> norm_num
  curves := beadCurves
  interior := by
    rintro z ⟨hz, hne⟩
    obtain ⟨t, ht, rfl⟩ := (mem_beadCurves_support z).1 hz
    have ht0 : t ≠ 0 := fun h => hne ⟨(⟨0, zero_lt_one⟩, false), by subst h; rfl⟩
    have ht1 : t ≠ 1 := fun h => hne ⟨(⟨0, zero_lt_one⟩, true), by subst h; rfl⟩
    have hs : 0 < Real.sin (Real.pi * t) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)))
      (mul_lt_of_lt_one_right Real.pi_pos (lt_of_le_of_ne ht.2 ht1))
    have := Real.sin_le_one (Real.pi * t)
    refine ⟨by rw [mem_ball_zero_iff, norm_beadCurve]; linarith, ?_⟩
    simp only [mem_iUnion, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte, not_exists]
    intro _ h
    rw [mem_half_image_iff, norm_beadCurve] at h
    linarith
  transversal := fun x i hx => by
    obtain ⟨a, b⟩ := x
    change beadCurve (bif b then 1 else 0) ∈ _ at hx
    change (starRingEnd ℂ ((if (i : ℕ) = 0 then Homeomorph.refl ℂ else half).symm
      (beadCurve (bif b then 1 else 0))) * fderiv ℝ (⇑(if (i : ℕ) = 0 then Homeomorph.refl ℂ
        else half).symm) (beadCurve (bif b then 1 else 0))
          (deriv beadCurve (bif b then 1 else 0))).re ≠ 0
    split_ifs at hx ⊢ with hi
    · obtain ⟨w, hw, hw'⟩ := hx
      rw [mem_sphere_zero_iff_norm] at hw
      have := congrArg norm hw'
      cases b <;> simp [beadCurve_zero, beadCurve_one, hw] at this
    · rw [fderiv_half_symm, half_symm_apply]
      cases b <;> simp only [cond_true, cond_false]
      · rw [beadCurve_zero, deriv_beadCurve_zero, show (2 : ℂ) * (1 / 2) = 1 by norm_num]
        simp [Real.pi_ne_zero]
      · rw [beadCurve_one, deriv_beadCurve_one, show (2 : ℂ) * (-1 / 2) = -1 by norm_num]
        simp [Real.pi_ne_zero]
  ends := by
    refine ⟨fun x _ => ⟨1, ?_⟩, fun x _ y _ h => ?_, fun p ⟨i, hi⟩ => ?_⟩
    · obtain ⟨a, b⟩ := x
      cases b <;> simp [CurveSystem.endpoint, beadCurves, beadCurve_zero, beadCurve_one]
    · obtain ⟨a, b⟩ := x
      obtain ⟨a', b'⟩ := y
      have ha : a = a' := Subsingleton.elim (α := Fin 1) _ _
      subst ha
      cases b <;> cases b' <;> simp [CurveSystem.endpoint, beadCurves, beadCurve_zero,
        beadCurve_one] at h ⊢ <;> norm_num at h
    · split_ifs at hi
      · simp at hi
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨(⟨0, zero_lt_one⟩, false), trivial,
            by simp [CurveSystem.endpoint, beadCurves, beadCurve_zero]⟩
        · exact ⟨(⟨0, zero_lt_one⟩, true), trivial,
            by simp [CurveSystem.endpoint, beadCurves, beadCurve_one]⟩

lemma mem_beadDiagram_complement (z : ℂ) :
    z ∈ beadDiagram.complement ↔ ‖z‖ < 1 ∧ 1 / 2 < ‖z‖ ∧ beadSep z ≠ 0 := by
  have hd : ∀ i : Fin beadDiagram.n, beadDiagram.disc i.succ = half '' closedBall 0 1 := fun i => by
    unfold PlanarDiagram.disc
    simp only [beadDiagram]
    rw [if_neg]
    exact Nat.succ_ne_zero _
  simp only [PlanarDiagram.complement, Set.mem_sdiff, mem_union, mem_iUnion, hd,
    mem_ball_zero_iff, mem_half_image_iff]
  rw [show z ∈ beadDiagram.curves.support ↔ _ from mem_beadCurves_support z]
  refine ⟨fun ⟨h1, hn⟩ => ?_, fun ⟨h1, h2, h3⟩ => ⟨h1, ?_⟩⟩
  swap
  · rintro (⟨t, ht, e⟩ | ⟨_, h⟩)
    · exact h3 (e ▸ beadSep_beadCurve ht)
    · linarith
  have h2 : 1 / 2 < ‖z‖ := lt_of_not_ge fun h => hn (Or.inr ⟨⟨0, zero_lt_one⟩, h⟩)
  refine ⟨h1, h2, fun h0 => hn (Or.inl ?_)⟩
  have hz : 0 < ‖z‖ := by linarith
  rw [beadSep_eq, mul_eq_zero, sub_eq_zero] at h0
  have hr := h0.resolve_left hz.ne'
  rw [beadRadius] at hr
  have hsin : 0 < Real.sin z.arg := by
    by_contra hn
    rw [max_eq_left (not_lt.1 hn)] at hr
    linarith
  have him : 0 ≤ z.im := by
    rw [Complex.sin_arg] at hsin
    exact (div_pos_iff_of_pos_right hz).1 hsin |>.le
  refine ⟨z.arg / Real.pi, ⟨div_nonneg (Complex.arg_nonneg_iff.2 him) Real.pi_pos.le,
    div_le_one_of_le₀ (Complex.arg_le_pi z) Real.pi_pos.le⟩, ?_⟩
  rw [beadCurve, mul_div_cancel₀ _ Real.pi_ne_zero, ← max_eq_right hsin.le, ← hr]
  exact Complex.norm_mul_cos_add_sin_mul_I z

/-- The inside of the bead (black). -/
def beadInside : Set ℂ := {z | ‖z‖ < 1 ∧ 1 / 2 < ‖z‖ ∧ beadSep z < 0}

/-- The outside of the bead and of `D₁` (white). -/
def beadOutside : Set ℂ := {z | ‖z‖ < 1 ∧ 1 / 2 < ‖z‖ ∧ 0 < beadSep z}

lemma complement_inter_neg : beadDiagram.complement ∩ {z | beadSep z < 0} = beadInside := by
  ext z
  simp only [mem_inter_iff, mem_beadDiagram_complement, mem_ofPred_eq, beadInside]
  exact ⟨fun ⟨⟨h1, h2, _⟩, h4⟩ => ⟨h1, h2, h4⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2, h3.ne⟩, h3⟩⟩

lemma complement_inter_pos : beadDiagram.complement ∩ {z | 0 < beadSep z} = beadOutside := by
  ext z
  simp only [mem_inter_iff, mem_beadDiagram_complement, mem_ofPred_eq, beadOutside]
  exact ⟨fun ⟨⟨h1, h2, _⟩, h4⟩ => ⟨h1, h2, h4⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2, h3.ne'⟩, h3⟩⟩

lemma complement_sub_sep :
    beadDiagram.complement ⊆ {z | beadSep z < 0} ∪ {z | 0 < beadSep z} := fun z hz =>
  lt_or_gt_of_ne ((mem_beadDiagram_complement z).1 hz).2.2

lemma isPreconnected_beadInside : IsPreconnected beadInside := by
  have : beadInside = (fun p : ℝ × ℝ => polar (1 / 2 + p.2 * Real.sin p.1 / 4) p.1) ''
      (Ioo 0 Real.pi ×ˢ Ioo 0 1) := by
    ext z
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hz : 0 < ‖z‖ := by linarith
      rw [beadSep_eq] at h3
      have hlt : ‖z‖ < beadRadius z.arg := by nlinarith
      rw [beadRadius] at hlt
      have hsin : 0 < Real.sin z.arg := by
        by_contra hn
        rw [max_eq_left (not_lt.1 hn)] at hlt
        linarith
      rw [max_eq_right hsin.le] at hlt
      have harg0 : 0 < z.arg := by
        by_contra hn
        exact absurd hsin (not_lt.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hn)
          (Complex.neg_pi_lt_arg z).le))
      have hargπ : z.arg < Real.pi := by
        refine lt_of_le_of_ne (Complex.arg_le_pi z) fun h => ?_
        rw [h, Real.sin_pi] at hsin; exact lt_irrefl _ hsin
      refine ⟨(z.arg, (‖z‖ - 1 / 2) * 4 / Real.sin z.arg), ⟨⟨harg0, hargπ⟩,
        div_pos (by linarith) hsin, by rw [div_lt_one hsin]; linarith⟩, ?_⟩
      dsimp only
      rw [show 1 / 2 + (‖z‖ - 1 / 2) * 4 / Real.sin z.arg * Real.sin z.arg / 4 = ‖z‖ by
        field_simp; ring]
      exact Complex.norm_mul_cos_add_sin_mul_I z
    · rintro ⟨⟨θ, s⟩, ⟨⟨hθ0, hθπ⟩, hs0, hs1⟩, rfl⟩
      dsimp only at hθ0 hθπ hs0 hs1 ⊢
      have hsin := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
      have := Real.sin_le_one θ
      have hr : 0 ≤ 1 / 2 + s * Real.sin θ / 4 := by positivity
      refine ⟨by rw [norm_polar hr]; nlinarith, by rw [norm_polar hr]; nlinarith, ?_⟩
      · rw [beadSep_polar hr, beadRadius, max_eq_right hsin.le]
        have : s * Real.sin θ < Real.sin θ := by nlinarith
        exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
  rw [this]
  exact ((convex_Ioo _ _).prod (convex_Ioo _ _)).isPreconnected.image _
    (continuous_polar (by fun_prop) continuous_fst).continuousOn

lemma continuous_beadRadius : Continuous beadRadius := by
  unfold beadRadius; fun_prop

lemma isPreconnected_beadOutside : IsPreconnected beadOutside := by
  have : beadOutside = (fun p : ℝ × ℝ => polar (beadRadius p.1 + p.2 * (1 - beadRadius p.1))
      p.1) '' (Ioc (-Real.pi) Real.pi ×ˢ Ioo 0 1) := by
    ext z
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hz : 0 < ‖z‖ := by linarith
      rw [beadSep_eq] at h3
      have hgt : beadRadius z.arg < ‖z‖ := by nlinarith
      have hR := beadRadius_bounds z.arg
      refine ⟨(z.arg, (‖z‖ - beadRadius z.arg) / (1 - beadRadius z.arg)),
        ⟨⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩, div_pos (by linarith) (by linarith),
          by rw [div_lt_one (by linarith)]; linarith⟩, ?_⟩
      dsimp only
      have hne : 1 - beadRadius z.arg ≠ 0 := by linarith
      rw [div_mul_cancel₀ _ hne, add_sub_cancel]
      exact Complex.norm_mul_cos_add_sin_mul_I z
    · rintro ⟨⟨θ, s⟩, ⟨-, hs0, hs1⟩, rfl⟩
      dsimp only at hs0 hs1 ⊢
      have hR := beadRadius_bounds θ
      have hr : 0 ≤ beadRadius θ + s * (1 - beadRadius θ) := by nlinarith
      refine ⟨by rw [norm_polar hr]; nlinarith, by rw [norm_polar hr]; nlinarith, ?_⟩
      · rw [beadSep_polar hr, add_sub_cancel_left]
        exact mul_pos (by nlinarith) (mul_pos hs0 (by linarith))
  rw [this]
  exact ((convex_Ioc _ _).prod (convex_Ioo _ _)).isPreconnected.image _
    (continuous_polar (by have := continuous_beadRadius; fun_prop) continuous_fst).continuousOn

lemma disjoint_sep : Disjoint {z : ℂ | beadSep z < 0} {z | 0 < beadSep z} :=
  Set.disjoint_left.2 fun z (h1 : beadSep z < 0) (h2 : 0 < beadSep z) => lt_asymm h1 h2

lemma component_beadInside {x : ℂ} (hx : x ∈ beadInside) :
    connectedComponentIn beadDiagram.complement x = beadInside := by
  rw [← complement_inter_neg] at hx ⊢
  exact connectedComponentIn_eq_inter complement_sub_sep
    (isOpen_lt continuous_beadSep continuous_const) (isOpen_lt continuous_const continuous_beadSep)
    disjoint_sep (by rw [complement_inter_neg]; exact isPreconnected_beadInside) hx

lemma component_beadOutside {x : ℂ} (hx : x ∈ beadOutside) :
    connectedComponentIn beadDiagram.complement x = beadOutside := by
  rw [← complement_inter_pos] at hx ⊢
  exact connectedComponentIn_eq_inter (complement_sub_sep.trans (union_comm _ _).le)
    (isOpen_lt continuous_const continuous_beadSep) (isOpen_lt continuous_beadSep continuous_const)
    disjoint_sep.symm (by rw [complement_inter_pos]; exact isPreconnected_beadOutside) hx

lemma mem_inside_or_outside {x : ℂ} (hx : x ∈ beadDiagram.complement) :
    x ∈ beadInside ∨ x ∈ beadOutside := by
  rcases complement_sub_sep hx with h | h
  · exact Or.inl (complement_inter_neg ▸ ⟨hx, h⟩)
  · exact Or.inr (complement_inter_pos ▸ ⟨hx, h⟩)

lemma not_mem_inside_of_outside {x : ℂ} (hx : x ∈ beadOutside) : x ∉ beadInside :=
  fun h => lt_asymm h.2.2 hx.2.2

lemma mem_outside_closure {w : ℂ} (hw : ‖w‖ = 1 / 2) (him : w.im < 0) :
    w ∈ closure beadOutside := by
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  set δ := min ε (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min hε (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hnb : ‖((1 + δ : ℝ) : ℂ) * w‖ = (1 + δ) / 2 := by
    rw [norm_mul, hw, Complex.norm_of_nonneg (by linarith)]; ring
  have himb : (((1 + δ : ℝ) : ℂ) * w).im < 0 := by
    rw [Complex.im_ofReal_mul]; exact mul_neg_of_pos_of_neg (by linarith) him
  refine ⟨((1 + δ : ℝ) : ℂ) * w, ⟨by rw [hnb]; linarith, by rw [hnb]; linarith, ?_⟩, ?_⟩
  · rw [beadSep, hnb, max_eq_left himb.le]; nlinarith
  · rw [dist_eq_norm, show w - ((1 + δ : ℝ) : ℂ) * w = -((δ : ℂ) * w) by push_cast; ring,
      norm_neg, norm_mul, hw, Complex.norm_of_nonneg hδ0.le]
    linarith [min_le_left ε (1 / 2)]

lemma norm_lt_of_mem_beadInside {z : ℂ} (hz : z ∈ beadInside) : ‖z‖ < 3 / 4 := by
  obtain ⟨-, h2, h3⟩ := hz
  have hm : max 0 z.im ≤ ‖z‖ := max_le (norm_nonneg _) (Complex.im_le_norm z)
  unfold beadSep at h3
  nlinarith

open Classical in
/-- The beaded loop `0`-tangle: black inside the bead, white outside. -/
def beadTangle : PlanarTangle where
  diagram := beadDiagram
  black := beadInside
  black_sub := fun z hz => by rw [← complement_inter_neg] at hz; exact hz.1
  black_union := fun x hx => (component_beadInside hx).le
  alternate := by
    intro x hx y hy hne _
    rcases mem_inside_or_outside hx with hx' | hx' <;>
      rcases mem_inside_or_outside hy with hy' | hy'
    · exact absurd ((component_beadInside hx').trans (component_beadInside hy').symm) hne
    · exact iff_of_true hx' (not_mem_inside_of_outside hy')
    · exact iff_of_false (not_mem_inside_of_outside hx') (not_not.2 hy')
    · exact absurd ((component_beadOutside hx').trans (component_beadOutside hy').symm) hne
  star := fun i => if (i : ℕ) = 0 then ∅ else connectedComponentIn
    (beadDiagram.chart i '' sphere 0 1 \ ↑(beadDiagram.marks i)) (-(1 / 2) * Complex.I)
  star_zero := fun i hi => by
    have : (i : ℕ) = 0 := by
      by_contra h
      exact absurd hi (by simp [beadDiagram, h])
    simp [this]
  star_spec := fun i hi => by
    have h0 : (i : ℕ) ≠ 0 := fun h => hi (by simp [beadDiagram, h])
    have hc : beadDiagram.chart i = half := by simp [beadDiagram, h0]
    have hm : beadDiagram.marks i = {1 / 2, -1 / 2} := by simp [beadDiagram, h0]
    simp only [h0, ↓reduceIte]
    have hmem : -(1 / 2) * Complex.I ∈ beadDiagram.chart i '' sphere 0 1 \
        ↑(beadDiagram.marks i) := by
      rw [hc, hm, Set.mem_sdiff, mem_half_sphere]
      refine ⟨by simp, ?_⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
        not_or]
      constructor <;> intro h <;> have := congrArg Complex.im h <;> norm_num at this
    have hout : -(3 / 4) * Complex.I ∈ beadOutside := by
      have hn : ‖-(3 / 4) * Complex.I‖ = 3 / 4 := by simp
      refine ⟨by rw [hn]; norm_num, by rw [hn]; norm_num, ?_⟩
      rw [beadSep, hn, max_eq_left (by simp; norm_num)]; norm_num
    refine ⟨⟨_, hmem, rfl⟩, _, ⟨complement_inter_pos ▸ hout |>.1,
      not_mem_inside_of_outside hout⟩, ?_⟩
    rw [component_beadOutside hout]
    intro w hw
    have hsub := IsPreconnected.subset_left_of_subset_union (isOpen_lt Complex.continuous_im
      continuous_const) (isOpen_lt continuous_const Complex.continuous_im)
      (Set.disjoint_left.2 fun z (h1 : z.im < 0) (h2 : 0 < z.im) => lt_asymm h1 h2)
      (s := connectedComponentIn (beadDiagram.chart i '' sphere 0 1 \ ↑(beadDiagram.marks i))
        (-(1 / 2) * Complex.I)) (u := {z : ℂ | z.im < 0}) (v := {z : ℂ | 0 < z.im})
      (fun z hz => by
        have hz' := connectedComponentIn_subset _ _ hz
        rw [hc, hm, Set.mem_sdiff, mem_half_sphere] at hz'
        rcases lt_trichotomy z.im 0 with h | h | h
        · exact Or.inl h
        · exfalso
          have hre : |z.re| = 1 / 2 := by
            rw [← hz'.1, Complex.norm_eq_sqrt_sq_add_sq, h]; simp [Real.sqrt_sq_eq_abs]
          apply hz'.2
          simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
          rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 hre with h' | h'
          · left; apply Complex.ext <;> simp [h, h']
          · right; apply Complex.ext <;> simp [h, h']; norm_num [h']
        · exact Or.inr h)
      ⟨_, mem_connectedComponentIn hmem, by simp⟩ isPreconnected_connectedComponentIn
    have hw' := connectedComponentIn_subset _ _ hw
    rw [hc, Set.mem_sdiff, mem_half_sphere] at hw'
    exact mem_outside_closure hw'.1 (hsub hw)

lemma not_isOuterBlack_beadTangle : ¬beadTangle.IsOuterBlack := by
  rintro ⟨r, hr, h⟩
  have hmax : max r (3 / 4) < 1 := max_lt hr (by norm_num)
  have ht0 : 0 ≤ (max r (3 / 4) + 1) / 2 := by linarith [le_max_right r (3 / 4)]
  have hn : ‖(((max r (3 / 4) + 1) / 2 : ℝ) : ℂ)‖ = (max r (3 / 4) + 1) / 2 :=
    Complex.norm_of_nonneg ht0
  have := norm_lt_of_mem_beadInside (h ⟨by rw [hn]; linarith [le_max_left r (3 / 4)],
    by rw [hn]; linarith⟩)
  rw [hn] at this
  linarith [le_max_right r (3 / 4)]

lemma emptyTangle_support_discs :
    (emptyTangle false).diagram.curves.support ∪
      ⋃ i : Fin (emptyTangle false).diagram.n, (emptyTangle false).diagram.disc i.succ = ∅ := by
  rw [show (emptyTangle false).diagram.curves.support = ∅ from emptyCurves_support]
  ext z
  simp only [mem_union, mem_iUnion, mem_empty_iff_false, false_or, iff_false, not_exists]
  exact fun i => (i : Fin 0).elim0

lemma isFreePair_empty (T : PlanarTangle) (hT : T.diagram.colour 0 = 0) :
    T.IsFreePair (emptyTangle false) := by
  refine ⟨hT, Homeomorph.refl ℂ, Homeomorph.refl ℂ, isOrientedDiffeo_refl, isOrientedDiffeo_refl,
    by simp, by simp, ?_, 0, fun h => absurd hT h, fun a b p q hp hq => ?_⟩
  · rw [emptyTangle_support_discs]; simp
  · have := hq.1; simp [emptyTangle, roundDiagram] at this

/-- The places of the two colours of `FC(n, a, b)` in `IsFreeFamily` agree with `IsFreePair`. -/
lemma fussCatalan_arith (a b : ℕ) :
    2 * 2 * (a / 2) + (if Even a then ((0 : Fin 2) : ℕ) else 2 * 2 - 1 - ((0 : Fin 2) : ℕ)) <
      2 * 2 * (b / 2) + (if Even b then ((1 : Fin 2) : ℕ) else 2 * 2 - 1 - ((1 : Fin 2) : ℕ)) ↔
    (a + 1) / 2 ≤ b / 2 := by
  rcases Nat.even_or_odd' a with ⟨i, rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' b with ⟨j, rfl | rfl⟩ <;>
    simp [parity_simps] <;> omega

lemma tensorContraction_discFree {ι : Type} [Fintype ι] (T : PlanarTangle) (hn : T.diagram.n = 0)
    (hm : T.diagram.curves.m = 0) (x : ∀ i : Fin T.diagram.n, Tensor K ι (T.diagram.colour i.succ))
    (f : Fin (2 * T.diagram.colour 0) → ι) :
    tensorContraction T x f = (Fintype.card ι : K) ^ T.diagram.curves.l := by
  have : IsEmpty (Fin T.diagram.n) := by rw [hn]; infer_instance
  have : IsEmpty (Fin T.diagram.curves.m) := by rw [hm]; infer_instance
  simp [tensorContraction, Finset.univ_eq_empty, hm]

/-- Contracting the empty `0`-tangle gives `1` (one state, empty product).
Catalogue: qt-con-planar-algebra-of-tensors-tensor-contraction-planar-algebra. -/
theorem tensorContraction_empty (ι : Type) [Fintype ι] (x : ∀ i : Fin (emptyTangle false).diagram.n,
    Tensor K ι ((emptyTangle false).diagram.colour i.succ)) (f : Fin 0 → ι) :
    tensorContraction (emptyTangle false) x f = 1 :=
  (tensorContraction_discFree _ rfl rfl x f).trans (pow_zero _)

/-- A closed string carries a summed index: the loop has value `dim V = #ι`.
Catalogue: qt-con-planar-algebra-of-tensors-tensor-contraction-planar-algebra. -/
theorem tensorContraction_loop (ι : Type) [Fintype ι] (x : ∀ i : Fin loopTangle.diagram.n,
    Tensor K ι (loopTangle.diagram.colour i.succ)) (f : Fin 0 → ι) :
    tensorContraction loopTangle x f = Fintype.card ι :=
  (tensorContraction_discFree _ rfl rfl x f).trans (pow_one _)

lemma isBlackAt_holeTangle_false : ¬(holeTangle false).IsBlackAt 0 ∧
    ¬(holeTangle false).IsBlackAt 1 := by
  refine ⟨fun ⟨r, hr, h⟩ => ?_, fun ⟨r, hr, h⟩ => ?_⟩
  · have ht0 : 0 ≤ (max r (1 / 2) + 1) / 2 := by linarith [le_max_right r (1 / 2)]
    have hn : ‖(((max r (1 / 2) + 1) / 2 : ℝ) : ℂ)‖ = (max r (1 / 2) + 1) / 2 :=
      Complex.norm_of_nonneg ht0
    have hmax : max r (1 / 2) < 1 := max_lt hr (by norm_num)
    have := h ⟨by rw [hn]; linarith [le_max_left r (1 / 2)], by rw [hn]; linarith⟩
    simp [holeTangle] at this
  · have hn : ‖(((1 + r) / 2 : ℝ) : ℂ)‖ = (1 + r) / 2 := Complex.norm_of_nonneg (by linarith)
    have := h ⟨_, ⟨by rw [hn]; linarith, by rw [hn]; linarith⟩, rfl⟩
    simp [holeTangle] at this

/-- The identity example on a concrete identity tangle, the blank white annulus (colour `0`):
`Z(E)(x) = x₁`, the sum over the inner disc's indices collapsing to the input.
Catalogue: qt-con-planar-algebra-of-tensors-tensor-contraction-planar-algebra. -/
theorem tensorContraction_holeTangle (ι : Type) [Fintype ι] : (holeTangle false).IsIdentity ∧
    ∀ (x : ∀ i : Fin (holeTangle false).diagram.n,
      Tensor K ι ((holeTangle false).diagram.colour i.succ))
      (f : Fin (2 * (holeTangle false).diagram.colour 0) → ι)
      (i : Fin (holeTangle false).diagram.n),
      tensorContraction (holeTangle false) x f = x i f := by
  refine ⟨⟨rfl, rfl, rfl, iff_of_false isBlackAt_holeTangle_false.1
    isBlackAt_holeTangle_false.2, fun a ha => absurd ha (by simp [holeTangle, roundDiagram])⟩,
    fun x f i => ?_⟩
  have h1 : IsEmpty (Fin (holeTangle false).diagram.curves.m ⊕
      Fin (holeTangle false).diagram.curves.l) := by
    change IsEmpty (Fin 0 ⊕ Fin 0); infer_instance
  have h2 : ∀ j : Fin (holeTangle false).diagram.n,
      IsEmpty (Fin (2 * (holeTangle false).diagram.colour j.succ)) :=
    fun j => ⟨fun a => absurd a.isLt (by change ¬(_ < 2 * 0); omega)⟩
  have h3 : IsEmpty (Fin (holeTangle false).diagram.curves.m × Bool) := by
    change IsEmpty (Fin 0 × Bool); infer_instance
  have h4 : Unique (Fin (holeTangle false).diagram.n) := by change Unique (Fin 1); infer_instance
  simp only [tensorContraction]
  rw [Fintype.sum_unique, Fintype.sum_unique, if_pos fun e => isEmptyElim e, Fintype.prod_unique]
  obtain rfl := Subsingleton.elim i default
  exact congrArg _ (Subsingleton.elim _ _)

/-- Catalogue: qt-con-planar-algebra-of-tensors-tensor-contraction-planar-algebra. -/
def TensorContractionIdTest : Prop :=
  ∀ (ι : Type) [Fintype ι] (E : PlanarTangle), E.IsIdentity → E.diagram.colour 0 = 1 →
    ∀ (x : ∀ i : Fin E.diagram.n, Tensor K ι (E.diagram.colour i.succ)) (i : Fin E.diagram.n),
      tensorContraction E x ≍ x i

/-- The round loop as a class of `T_0(L)`. -/
def loopClassOf (L : ℕ → Type u) : TangleClasses L 0 :=
  Quot.mk _ ⟨⟨loopTangle, fun i => (i : Fin 0).elim0⟩, rfl, fun _ => not_isOuterBlack_loopTangle⟩

/-- A renumbering of a tangle without internal discs is a diffeomorphism of tangles. -/
lemma equiv_of_isRenumbering {T S : PlanarTangle} {σ : Fin T.diagram.n ≃ Fin S.diagram.n}
    (h : T.IsRenumbering S σ) (hn : T.diagram.n = 0) : T.Equiv S := by
  obtain ⟨φ, h1, h2, hd, h3, h4⟩ := h
  have hm : T.diagram.n = S.diagram.n := Fin.equiv_iff_eq.1 ⟨σ⟩
  refine ⟨φ, h1, h2, hm, fun i j _ => hd i j (Or.inl ⟨Fin.ext ?_, Fin.ext ?_⟩), h3, h4⟩
  · rw [Fin.val_zero]; have := i.isLt; omega
  · rw [Fin.val_zero]; have := j.isLt; omega

/-- A property of tangles invariant under a renumbering of the internal discs holds for the
representative `Quot.out` of a class once it holds for one representative. -/
lemma out_of_rep {L : ℕ → Type u} {k : ℕ} (P : PlanarTangle → Prop)
    (hP : ∀ (T S : PlanarTangle) (σ : Fin T.diagram.n ≃ Fin S.diagram.n),
      T.IsRenumbering S σ → (P T ↔ P S)) (t : TangleClasses L k)
    (T : LabelledPlanarTangle L) (hT : t.Rep T) (h : P T.toPlanarTangle) :
    P t.out.1.toPlanarTangle := by
  obtain ⟨hT, rfl⟩ := hT
  exact Eq.mpr (congrArg (Quot.lift (fun S : {T : LabelledPlanarTangle L //
      T.diagram.colour 0 = k ∧ (k = 0 → ¬T.IsOuterBlack)} => P S.1.toPlanarTangle)
    fun a b hab => propext (hP _ _ _ hab.choose_spec.1)) (Quot.out_eq (Quot.mk _ ⟨T, hT⟩ :
      TangleClasses L k))) h

lemma tensorPresentingMap_single {ι : Type} [Fintype ι] {k : ℕ} (t : TangleClasses (Tensor K ι) k) :
    tensorPresentingMap K ι k (MonoidAlgebra.single t 1) =
      t.out.2.1 ▸ tensorContraction t.out.1.toPlanarTangle t.out.1.label := by
  simp [tensorPresentingMap]

omit [Field K] in
lemma cast_tensor_const {ι : Type} {a b : ℕ} (h : a = b) (g : Tensor K ι a) (c : K)
    (hg : ∀ f, g f = c) : (h ▸ g : Tensor K ι b) = fun _ => c := by
  subst h; exact funext hg

lemma curve_mem_support (C : CurveSystem) (s : Fin C.m ⊕ Fin C.l) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    C.curve s t ∈ C.support :=
  mem_iUnion.2 ⟨s, t, ht, rfl⟩

/-- `Φ([∅]) = 1`: the presenting map sends the empty class to the constant `1`.
Catalogue: qt-def-the-tensor-planar-algebra-p. -/
theorem tensorPresentingMap_empty (ι : Type) [Fintype ι] :
    tensorPresentingMap K ι 0 (MonoidAlgebra.single (emptyClass (Tensor K ι)) 1) = fun _ => 1 := by
  obtain ⟨hn, hs⟩ := out_of_rep (fun T => T.diagram.n = 0 ∧ T.diagram.curves.support = ∅)
    (fun T S σ ⟨φ, _, _, _, hsupp, _⟩ => by
      rw [← Fin.equiv_iff_eq.1 ⟨σ⟩, ← hsupp, image_eq_empty])
    (emptyClass (Tensor K ι)) _ ⟨_, rfl⟩ ⟨rfl, emptyCurves_support⟩
  have hm : (emptyClass (Tensor K ι)).out.1.diagram.curves.m = 0 :=
    Nat.eq_zero_of_not_pos fun hp => by
      have := curve_mem_support _ (.inl ⟨0, hp⟩) 0 ⟨le_rfl, zero_le_one⟩
      rw [hs] at this; exact this
  have hl : (emptyClass (Tensor K ι)).out.1.diagram.curves.l = 0 :=
    Nat.eq_zero_of_not_pos fun hp => by
      have := curve_mem_support _ (.inr ⟨0, hp⟩) 0 ⟨le_rfl, zero_le_one⟩
      rw [hs] at this; exact this
  rw [tensorPresentingMap_single]
  exact cast_tensor_const _ _ _ fun f =>
    (tensorContraction_discFree _ hn hm _ f).trans (by rw [hl, pow_zero])

/-- Having no marked point is invariant under a renumbering of the internal discs. -/
lemma marks_empty_iff {T S : PlanarTangle} {σ : Fin T.diagram.n ≃ Fin S.diagram.n}
    (h : T.IsRenumbering S σ) :
    (∀ i, T.diagram.marks i = ∅) ↔ ∀ j, S.diagram.marks j = ∅ := by
  obtain ⟨φ, -, -, hd, -, -⟩ := h
  refine ⟨fun hT j => ?_, fun hS i => ?_⟩
  · refine Fin.cases ?_ (fun b => ?_) j
    · have := (hd 0 0 (Or.inl ⟨rfl, rfl⟩)).2.2.1
      rw [hT, Finset.coe_empty, image_empty] at this
      exact Finset.coe_eq_empty.1 this.symm
    · have := (hd (σ.symm b).succ b.succ
        (Or.inr ⟨σ.symm b, rfl, by rw [σ.apply_symm_apply]⟩)).2.2.1
      rw [hT, Finset.coe_empty, image_empty] at this
      exact Finset.coe_eq_empty.1 this.symm
  · refine Fin.cases ?_ (fun a => ?_) i
    · have := (hd 0 0 (Or.inl ⟨rfl, rfl⟩)).2.2.1
      rw [hS, Finset.coe_empty, image_eq_empty] at this
      exact Finset.coe_eq_empty.1 this
    · have := (hd a.succ (σ a).succ (Or.inr ⟨a, rfl, rfl⟩)).2.2.1
      rw [hS, Finset.coe_empty, image_eq_empty] at this
      exact Finset.coe_eq_empty.1 this

/-- Having a connected union of strings is invariant under a renumbering of the internal discs. -/
lemma isConnected_support_iff {T S : PlanarTangle} {σ : Fin T.diagram.n ≃ Fin S.diagram.n}
    (h : T.IsRenumbering S σ) :
    _root_.IsConnected T.diagram.curves.support ↔ _root_.IsConnected S.diagram.curves.support := by
  obtain ⟨φ, -, -, -, hs, -⟩ := h
  refine ⟨fun hc => hs ▸ hc.image _ φ.continuous.continuousOn, fun hc => ?_⟩
  rw [show T.diagram.curves.support = φ.symm '' S.diagram.curves.support by
    rw [← hs]; exact (φ.symm_image_image _).symm]
  exact hc.image _ φ.symm.continuous.continuousOn

/-- A disc-free tangle without marks whose strings form a connected set has one closed string. -/
lemma curves_of_connected (T : PlanarTangle) (hmarks : ∀ i, T.diagram.marks i = ∅)
    (hc : _root_.IsConnected T.diagram.curves.support) :
    T.diagram.curves.m = 0 ∧ T.diagram.curves.l = 1 := by
  have hm : T.diagram.curves.m = 0 := Nat.eq_zero_of_not_pos fun hp => by
    obtain ⟨i, hi⟩ := T.diagram.ends.mapsTo (mem_univ (⟨0, hp⟩, false))
    rw [hmarks i] at hi; simp at hi
  refine ⟨hm, le_antisymm ?_ (Nat.one_le_iff_ne_zero.2 fun hl => ?_)⟩
  · by_contra h2
    push Not at h2
    set C := T.diagram.curves
    let c₀ : Fin C.m ⊕ Fin C.l := .inr ⟨0, by omega⟩
    let c₁ : Fin C.m ⊕ Fin C.l := .inr ⟨1, h2⟩
    have hne : c₁ ≠ c₀ := fun h => by simp [c₀, c₁] at h
    have hcl : ∀ s, IsClosed (C.curve s '' Icc 0 1) :=
      fun s => (isCompact_Icc.image (C.smooth s).continuous).isClosed
    obtain ⟨z, -, hz0, hz1⟩ := isPreconnected_closed_iff.1 hc.2 (C.curve c₀ '' Icc 0 1)
      (⋃ s ∈ {s | s ≠ c₀}, C.curve s '' Icc 0 1) (hcl c₀)
      ((toFinite _).isClosed_biUnion fun s _ => hcl s)
      (fun z hz => by
        obtain ⟨s, hs⟩ := mem_iUnion.1 hz
        by_cases h : s = c₀
        · exact Or.inl (h ▸ hs)
        · exact Or.inr (mem_biUnion h hs))
      ⟨C.curve c₀ 0, curve_mem_support _ _ _ ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      ⟨C.curve c₁ 0, curve_mem_support _ _ _ ⟨le_rfl, zero_le_one⟩,
        mem_biUnion hne ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
    obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 hz1
    exact Set.disjoint_left.1 (C.disjoint hs) hzs hz0
  · obtain ⟨z, hz⟩ := hc.1
    obtain ⟨s, -⟩ := mem_iUnion.1 hz
    rcases s with a | c
    · exact absurd a.isLt (by omega)
    · exact absurd c.isLt (by omega)

/-- `Φ([○]) = #ι`: the presenting map sends the round-loop class to the constant `dim V`.
Catalogue: qt-def-the-tensor-planar-algebra-p. -/
theorem tensorPresentingMap_loop (ι : Type) [Fintype ι] :
    tensorPresentingMap K ι 0 (MonoidAlgebra.single (loopClassOf (Tensor K ι)) 1) =
      fun _ => (Fintype.card ι : K) := by
  obtain ⟨hn, hmarks, hc⟩ := out_of_rep (fun T => T.diagram.n = 0 ∧
      (∀ i, T.diagram.marks i = ∅) ∧ _root_.IsConnected T.diagram.curves.support)
    (fun T S σ h => by
      rw [marks_empty_iff h, isConnected_support_iff h, Fin.equiv_iff_eq.1 ⟨σ⟩])
    (loopClassOf (Tensor K ι)) _ ⟨_, rfl⟩ ⟨rfl, fun _ => rfl, by
      change _root_.IsConnected loopCurves.support
      rw [loopCurves_support]
      exact isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 (by norm_num)⟩
  obtain ⟨hm, hl⟩ := curves_of_connected _ hmarks hc
  rw [tensorPresentingMap_single]
  exact cast_tensor_const _ _ _ fun f =>
    (tensorContraction_discFree _ hn hm _ f).trans (by rw [hl, pow_one])

/-- `P₀^⊗ = K` is one-dimensional (Jones's stated value here, as we read and formalise it, differs from the one shown in Lean).
Catalogue: qt-def-the-tensor-planar-algebra-p. -/
theorem finrank_tensor_zero (ι : Type) [Fintype ι] : Module.finrank K (Tensor K ι 0) = 1 := by
  simp [Tensor, Module.finrank_fintype_fun_eq_card]

/-- `P₁^⊗ = End(V)` has dimension `(#ι)²`: two indices, not one.
Catalogue: qt-def-the-tensor-planar-algebra-p. -/
theorem finrank_tensor_one (ι : Type) [Fintype ι] :
    Module.finrank K (Tensor K ι 1) = Fintype.card ι ^ 2 := by
  simp [Tensor, Module.finrank_fintype_fun_eq_card]

/-- `P₁^σ = Δ`: an off-diagonal matrix unit (`Q = 2`) is not in it.
Catalogue: qt-con-spin-model. -/
theorem single_not_mem_spinModel :
    Matrix.single (fun _ => 0) (fun _ => 1) (1 : ℚ) ∉ spinModel ℚ 2 1 := by
  intro h
  rw [spinModel, dif_neg (by decide)] at h
  have := congrFun (congrFun ((Subalgebra.mem_centralizer_iff ℚ).1 h _ ⟨![1, 0], rfl⟩)
    (fun _ => 0)) (fun _ => 1)
  simp [Matrix.mul_diagonal] at this

/-- `P₀^σ = K`: one-dimensional for every number `Q` of spins (the matrices over the one
function `Fin 0 → Fin Q`). Catalogue: qt-con-spin-model. -/
theorem finrank_spinModel_zero (Q : ℕ) : Module.finrank K (spinModel K Q 0) = 1 := by
  rw [spinModel, dif_pos (by decide : Even 0), (Subalgebra.topEquiv : (⊤ : Subalgebra K _) ≃ₐ[K]
    Matrix (Fin ((0 + 1) / 2) → Fin Q) (Fin ((0 + 1) / 2) → Fin Q) K).toLinearEquiv.finrank_eq,
    Module.finrank_matrix]
  simp

/-- The basic-tensor convention at `n = 2`: the coefficient at `(i₁, i₂)` is the matrix entry
`(i₁, i₂)` (top row `i₁`, bottom row `i₂`).
Catalogue: qt-con-spin-model. -/
theorem spinModelCoeff_two (Q : ℕ) (A : spinModel K Q 2) (a b : Fin Q) :
    spinModelCoeff K Q 2 A ![a, b] = A.1 (fun _ => a) (fun _ => b) := by
  refine congrArg₂ A.1 (funext fun j => ?_) (funext fun j => ?_) <;> fin_cases j <;> rfl

/-- The empty tangle of shading `b`, with no labels. -/
abbrev emptyPotts (Q : ℕ) (b : Bool) : LabelledPlanarTangle fun k => (Fin k → Fin Q) → K :=
  ⟨emptyTangle b, fun i => (i : Fin 0).elim0⟩

lemma ball_eq_component : ball (0 : ℂ) 1 =
    connectedComponentIn (emptyTangle true).diagram.complement 0 := by
  rw [show (emptyTangle true).diagram.complement = ball 0 1 from roundDiagram_zero_complement]
  exact ((convex_ball 0 1).isPreconnected.connectedComponentIn (mem_ball_self one_pos)).symm

lemma pottsValue_discFree {Q : ℕ} (T : LabelledPlanarTangle fun k => (Fin k → Fin Q) → K)
    (hn : T.diagram.n = 0) (hc : T.diagram.colour 0 = 0) (f : Fin (T.diagram.colour 0) → Fin Q)
    [Fintype (BlackRegion T.1)] : pottsValue T f = (Q : K) ^ Fintype.card (BlackRegion T.1) := by
  classical
  have : IsEmpty (Fin T.diagram.n) := by rw [hn]; infer_instance
  have : IsEmpty (Fin (T.diagram.colour 0)) := by rw [hc]; infer_instance
  unfold pottsValue
  rw [finsum_eq_sum_of_fintype]
  simp [Finset.univ_eq_empty]

/-- No black region, one (empty) spin configuration: `Φ₀(∅_white) = 1`. The emptiness of the
black regions is proved inside, so spins on white regions (one region) would give `Q`.
Catalogue: qt-con-the-first-planar-structure-0-on-p-potts-model. -/
theorem pottsValue_empty_white (Q : ℕ)
    (f : Fin ((emptyPotts (K := K) Q false).diagram.colour 0) → Fin Q) :
    pottsValue (emptyPotts (K := K) Q false) f = 1 := by
  have he : IsEmpty (BlackRegion (emptyTangle false)) :=
    ⟨fun C => by obtain ⟨_, z, hz, _⟩ := C; simp [emptyTangle] at hz⟩
  have : Fintype (BlackRegion (emptyPotts (K := K) Q false).1) := @Fintype.ofIsEmpty _ he
  rw [pottsValue_discFree _ rfl rfl, Fintype.card_eq_zero_iff.2 he, pow_zero]

/-- One black region carries a free spin: `Φ₀(∅_black) = Q` (`δ₁ = Q`). The one black region is
built inside, so spins on white regions (none) would give `1`.
Catalogue: qt-con-the-first-planar-structure-0-on-p-potts-model. -/
theorem pottsValue_empty_black (Q : ℕ)
    (f : Fin ((emptyPotts (K := K) Q true).diagram.colour 0) → Fin Q) :
    pottsValue (emptyPotts (K := K) Q true) f = Q := by
  have hu : Unique (BlackRegion (emptyTangle true)) :=
    { default := ⟨ball 0 1, 0, emptyTangle_black_mem, ball_eq_component⟩
      uniq := fun ⟨C, z, hz, hC⟩ => Subtype.ext (by
        have hz' : z ∈ ball (0 : ℂ) 1 := by simpa [emptyTangle] using hz
        change C = ball 0 1
        rw [hC, show (emptyTangle true).diagram.complement = ball 0 1 from
          roundDiagram_zero_complement]
        exact (convex_ball 0 1).isPreconnected.connectedComponentIn hz') }
  have : Fintype (BlackRegion (emptyPotts (K := K) Q true).1) := @Unique.fintype _ hu
  rw [pottsValue_discFree _ rfl rfl,
    Fintype.card_eq_one_iff.2 ⟨hu.default, fun C => hu.uniq C⟩, pow_one]

omit [Field K] in
lemma cast_potts_const {Q a b : ℕ} (h : a = b) (g : (Fin a → Fin Q) → K) (c : K)
    (hg : ∀ f, g f = c) : (h ▸ g : (Fin b → Fin Q) → K) = fun _ => c := by
  subst h; exact funext hg

lemma pottsPresentingMap_single {Q k : ℕ} (t : TangleClasses (fun k => (Fin k → Fin Q) → K) k) :
    pottsPresentingMap Q k (MonoidAlgebra.single t 1) = t.out.2.1 ▸ pottsValue t.out.1 := by
  simp [pottsPresentingMap]

lemma emptyTangle_black_false : (emptyTangle false).black = ∅ := by
  ext z; simp [emptyTangle]

/-- `Φ₀([∅_white]) = 1`: the presenting map sends the empty class (no black region) to the
constant `1`; spins on white regions (one region) would give `Q`.
Catalogue: qt-con-the-first-planar-structure-0-on-p-potts-model. -/
theorem pottsPresentingMap_empty (Q : ℕ) :
    pottsPresentingMap Q 0 (MonoidAlgebra.single (emptyClass fun k => (Fin k → Fin Q) → K) 1) =
      fun _ => 1 := by
  obtain ⟨hn, hb⟩ := out_of_rep (fun T => T.diagram.n = 0 ∧ T.black = ∅)
    (fun T S σ ⟨φ, _, _, _, _, hb⟩ => by
      rw [← Fin.equiv_iff_eq.1 ⟨σ⟩, ← hb, image_eq_empty])
    (emptyClass fun k => (Fin k → Fin Q) → K) _ ⟨_, rfl⟩ ⟨rfl, emptyTangle_black_false⟩
  have he : IsEmpty (BlackRegion (emptyClass fun k => (Fin k → Fin Q) → K).out.1.1) :=
    ⟨fun C => by obtain ⟨_, z, hz, _⟩ := C; rw [hb] at hz; exact hz⟩
  have : Fintype (BlackRegion (emptyClass fun k => (Fin k → Fin Q) → K).out.1.1) :=
    @Fintype.ofIsEmpty _ he
  rw [pottsPresentingMap_single]
  exact cast_potts_const _ _ _ fun f => (pottsValue_discFree _ hn
    (emptyClass fun k => (Fin k → Fin Q) → K).out.2.1 f).trans
      (by rw [Fintype.card_eq_zero_iff.2 he, pow_zero])

open Classical in
lemma smoothingExponent_eq (S : PlanarTangle) (hc : S.diagram.colour 0 = 0) :
    S.smoothingExponent = 2 * ∑ c, (if S.IsPositiveLoop c then 1 else -1) := by
  have : IsEmpty (Fin (2 * S.diagram.colour 0)) := by rw [hc, mul_zero]; infer_instance
  simp [PlanarTangle.smoothingExponent, Finset.univ_eq_empty]

/-- The empty tangle is its own smoothing, with `f = 1`.
Catalogue: qt-con-the-normalisation-factor-f-and-the-smoothing-t. -/
theorem isNormalisationFactor_empty (q : K) :
    (emptyTangle false).IsNormalisationFactor q 1 := by
  refine ⟨_, .refl _ _ rfl (equiv_refl _), ?_⟩
  have : IsEmpty (Fin (emptyTangle false).diagram.curves.l) := by
    change IsEmpty (Fin 0); infer_instance
  rw [smoothingExponent_eq _ rfl]
  simp [Finset.univ_eq_empty]

lemma not_isPositiveLoop (c : Fin loopTangle.diagram.curves.l) : ¬loopTangle.IsPositiveLoop c := by
  rintro ⟨ε, hε, h⟩
  set r : ℝ := min ε (1 / 4) / 2 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 / 8 := by have := min_le_right ε (1 / 4); linarith
  have hrε : r < ε := by have := min_le_left ε (1 / 4); linarith
  have hn : ‖((1 / 2 - r : ℝ) : ℂ)‖ = 1 / 2 - r := Complex.norm_of_nonneg (by linarith)
  have hz : ((1 / 2 - r : ℝ) : ℂ) ∈ ball (0 : ℂ) (1 / 2) := by
    rw [mem_ball_zero_iff, hn]; linarith
  rw [loopTangle_strings] at h
  refine h _ (fun hs => by rw [mem_sphere_zero_iff_norm, hn] at hs; linarith) ?_ ?_ hz
  · refine isBounded_ball.subset (IsPreconnected.subset_left_of_subset_union isOpen_ball
      (isOpen_norm_gt _) (disjoint_ball_norm_gt _) (fun w hw => ?_)
      ⟨_, mem_connectedComponentIn (fun hs => ?_), hz⟩ isPreconnected_connectedComponentIn)
    · have hw' := connectedComponentIn_subset _ _ hw
      rcases lt_trichotomy ‖w‖ (1 / 2) with h1 | h1 | h1
      · exact Or.inl (mem_ball_zero_iff.2 h1)
      · exact absurd (mem_sphere_zero_iff_norm.2 h1) hw'
      · exact Or.inr h1
    · rw [mem_sphere_zero_iff_norm, hn] at hs; linarith
  · have hd : dist ((1 / 2 - r : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ) = r := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith)]
      ring
    have hm : ((1 / 2 : ℝ) : ℂ) ∈ sphere (0 : ℂ) (1 / 2) := by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    exact lt_of_le_of_lt ((infDist_le_dist_of_mem hm).trans hd.le) hrε

/-- The loop with black inside is negatively oriented: `f(○) = q⁻² = Q^{-1/2}`.
Catalogue: qt-con-the-normalisation-factor-f-and-the-smoothing-t. -/
theorem isNormalisationFactor_loop (q : K) :
    loopTangle.IsNormalisationFactor q (q ^ (-2 : ℤ)) := by
  refine ⟨_, .refl _ _ rfl (equiv_refl _), ?_⟩
  have : Unique (Fin loopTangle.diagram.curves.l) := by change Unique (Fin 1); infer_instance
  rw [smoothingExponent_eq _ rfl, Fintype.sum_unique, if_neg (not_isPositiveLoop _)]
  norm_num

/-- In the product planar algebra `u^{⊗2} = u u⁻¹`: the second disc carries `u⁻¹`.
Catalogue: qt-def-alternating-tensor-power-u-k-of-an-invertible-element. -/
theorem isAlternatingPower_two {A : Type} [CommRing A] [Algebra ℚ A] (u u' y : A)
    (h : (prodPA A).IsAlternatingPower (V := fun _ => A) u u' 2 y) : y = u * u' := by
  obtain ⟨T, x, ⟨hn, -⟩, hx, hy⟩ := h
  have hx' : ∀ i, x i = if Even (i : ℕ) then u else u' := fun i => eq_of_heq (hx i)
  rw [← eq_of_heq hy]
  change ∏ i, x i = _
  rw [← (finCongr hn).symm.prod_comp]
  simp [Fin.prod_univ_two, hx']

/-- `u^{⊗0}` is the empty tangle's value `1`.
Catalogue: qt-def-alternating-tensor-power-u-k-of-an-invertible-element. -/
theorem isAlternatingPower_zero {A : Type} [CommRing A] [Algebra ℚ A] (u u' : A) :
    (prodPA A).IsAlternatingPower (V := fun _ => A) u u' 0 1 := by
  have : IsEmpty (Fin (emptyTangle false).diagram.n) := by change IsEmpty (Fin 0); infer_instance
  refine ⟨emptyTangle false, isEmptyElim, ⟨rfl, rfl, discColour_emptyTangle false, rfl,
    fun a d hd => absurd hd ?_⟩, isEmptyElim, heq_of_eq ?_⟩
  · have := d.isLt; change (d : ℕ) < 1 at this; omega
  · simp [prodPA, Finset.univ_eq_empty]

/-- The boundary `∂(B_k × [-1, 1])` of `P_k^H`. -/
abbrev homflyBdry (k : ℕ) : Set (standardBox k × Icc (-1 : ℝ) 1) :=
  Canon.Skein.thickenedBoundary (standardBox k) (Subtype.val ⁻¹' frontier (standardBox k))

/-- The inputs of `P_k^H`: the marks `0, 2, …` of `B_k`. -/
abbrev homflyIn (k : ℕ) : Set (standardBox k) :=
  {p | ∃ i : Fin (2 * k), Even (i : ℕ) ∧ (p : ℂ) = standardBoxMark k i}

/-- The outputs of `P_k^H`: the marks `1, 3, …` of `B_k`. -/
abbrev homflyOut (k : ℕ) : Set (standardBox k) :=
  {p | ∃ i : Fin (2 * k), Odd (i : ℕ) ∧ (p : ℂ) = standardBoxMark k i}

lemma standardBoxMark_mem (k : ℕ) (i : Fin (2 * k)) :
    standardBoxMark k i ∈ standardBox k := by
  unfold standardBoxMark
  split_ifs with h
  · have : (i : ℝ) ≤ k := by exact_mod_cast h.le
    show ((i : ℝ) + 1 ∈ Icc 0 ((k : ℝ) + 1)) ∧ (1 : ℝ) ∈ Icc 0 1
    exact ⟨⟨by positivity, by linarith⟩, ⟨zero_le_one, le_rfl⟩⟩
  · have : ((2 * k - i : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : 2 * k - (i : ℕ) ≤ k)
    show (((2 * k - i : ℕ) : ℝ) ∈ Icc 0 ((k : ℝ) + 1)) ∧ (0 : ℝ) ∈ Icc 0 1
    exact ⟨⟨by positivity, by linarith⟩, ⟨le_rfl, zero_le_one⟩⟩

lemma standardBoxMark_inj {k : ℕ} {i i' : Fin (2 * k)}
    (h : standardBoxMark k i = standardBoxMark k i') : i = i' := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  unfold standardBoxMark at hre him
  apply Fin.ext
  split_ifs at hre him with h1 h2 h2
  · exact_mod_cast add_right_cancel hre
  · exact absurd him one_ne_zero
  · exact absurd him zero_ne_one
  · have := Nat.cast_injective hre
    omega

/-- The marks `i ≡ r (mod 2)` of `B_k` as points of `B_k`: `j ↦ standardBoxMark k (2j + r)`. -/
def homflyMark (k r : ℕ) (hr : r < 2) (j : Fin k) : standardBox k :=
  ⟨standardBoxMark k ⟨2 * j + r, by omega⟩, standardBoxMark_mem _ _⟩

lemma homflyMark_injective (k r : ℕ) (hr : r < 2) : Function.Injective (homflyMark k r hr) :=
  fun j j' h => by
    have := congrArg Fin.val (standardBoxMark_inj (congrArg Subtype.val h))
    exact Fin.ext (by simp at this; omega)

lemma range_homflyMark (k : ℕ) : range (homflyMark k 0 (by norm_num)) = homflyIn k ∧
    range (homflyMark k 1 (by norm_num)) = homflyOut k := by
  refine ⟨ext fun p => ⟨?_, ?_⟩, ext fun p => ⟨?_, ?_⟩⟩
  · rintro ⟨j, rfl⟩; exact ⟨_, ⟨j, by simp; omega⟩, rfl⟩
  · rintro ⟨i, ⟨j, hj⟩, hp⟩
    refine ⟨⟨j, by omega⟩, Subtype.ext ?_⟩
    rw [hp]; exact congrArg (standardBoxMark k) (Fin.ext (show 2 * (j : ℕ) + 0 = i by omega))
  · rintro ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, rfl⟩
  · rintro ⟨i, ⟨j, hj⟩, hp⟩
    refine ⟨⟨j, by omega⟩, Subtype.ext ?_⟩
    rw [hp]; exact congrArg (standardBoxMark k) (Fin.ext (show 2 * (j : ℕ) + 1 = i by omega))

/-- The places of colour `p` as printed for `FC` (`jk + (−1)^j p + (sin² jπ/2)(k + j)`), at
`k = 2`: `p = 1`, `j = 3` gives `10` where the reading with `k + 1` for `k + j` gives `8`, and
`p = 2`, `j = 3` meets `p = 1`, `j = 4` at `9`: we read it as a likely misprint.
Catalogue: qt-def-fuss-catalan-algebra. -/
theorem isFreeFamily_printed_places_misprint :
    (3 * 2 + (-1) ^ 3 * 1 + Real.sin (3 * Real.pi / 2) ^ 2 * (2 + 3) : ℝ) = 10 ∧
    (3 * 2 + (-1) ^ 3 * 1 + Real.sin (3 * Real.pi / 2) ^ 2 * (2 + 1) : ℝ) = 8 ∧
    (3 * 2 + (-1) ^ 3 * 2 + Real.sin (3 * Real.pi / 2) ^ 2 * (2 + 3) : ℝ) = 9 ∧
    (4 * 2 + (-1) ^ 4 * 1 + Real.sin (4 * Real.pi / 2) ^ 2 * (2 + 4) : ℝ) = 9 := by
  have h3 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  have h4 : Real.sin (4 * Real.pi / 2) = 0 := by
    rw [show 4 * Real.pi / 2 = 2 * Real.pi by ring, Real.sin_two_pi]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [h3, h4]

/-- The dictionary of the places: colour `p + 1` of the page is `T_p`, its `j`-th place
`jk + (−1)^j (p + 1) + [j odd](k + 1)` (read with `k + 1`, counted from `1`) is one more than the
place of mark `j` of `T_p` in `IsFreeFamily`.
Catalogue: qt-def-fuss-catalan-algebra. -/
theorem isFreeFamily_places_reading (k p j : ℕ) (hp : p < k) :
    ((j * k : ℕ) : ℤ) + (-1) ^ j * ((p + 1 : ℕ) : ℤ) +
        (if Even j then 0 else ((k + 1 : ℕ) : ℤ)) =
      ((2 * k * (j / 2) + (if Even j then p else 2 * k - 1 - p) + 1 : ℕ) : ℤ) := by
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · have he : Even (2 * m) := even_two_mul m
    simp only [he, if_true, pow_mul, neg_one_sq, one_pow, one_mul, add_zero,
      Nat.mul_div_cancel_left m two_pos]
    push_cast
    ring
  · have ho : ¬Even (2 * m + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one m)
    obtain ⟨q, rfl⟩ : ∃ q, k = p + 1 + q := ⟨k - p - 1, by omega⟩
    have hd : (2 * m + 1) / 2 = m := by omega
    have e : 2 * (p + 1 + q) * m + (2 * (p + 1 + q) - 1 - p) + 1 =
        2 * (p + 1 + q) * m + p + 2 * q + 2 := by omega
    rw [if_neg ho, if_neg ho, hd, e, pow_succ, pow_mul, neg_one_sq, one_pow]
    push_cast
    ring

/-- The `(0,1)`-entry functional `m ↦ m₀₁` on `2 × 2` rational matrices: linear, not tracial. -/
def entry01 : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] ℚ where
  toFun m := m 0 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `E₀₁ E₁₁ = E₀₁` and `E₁₁ E₀₁ = 0` differ at the entry `(0,1)`. -/
lemma single_mul_single_entry01_ne :
    (Matrix.single 0 1 1 * Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℚ) 0 1 ≠
      (Matrix.single 1 1 1 * Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) 0 1 := by
  simp [Matrix.mul_apply, Matrix.single]

end PlanarAlgebra.ExamplesSanity
