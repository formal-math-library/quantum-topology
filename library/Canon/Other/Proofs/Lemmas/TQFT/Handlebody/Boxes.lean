import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Push
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Boxes across the handles of the standard handlebodies

Across the strip above each hole of the standard handlebodies there is a box which meets a given
compact subset in a thin core. Away from the middles of the boxes the subset and the cores lie in
one ball for each handlebody.

## Main results

* `Canon.isPositiveEmbedding_triangular`
* `Canon.exists_boxes_standardHandlebodyUnion`
-/

noncomputable section

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A map of space which is increasing in the first and last variables separately, and whose
middle coordinate increases affinely with a function of the second variable, is a positive
embedding. -/
theorem isPositiveEmbedding_triangular {X B C W Z : ℝ → ℝ} (hX : ContDiff ℝ ∞ X)
    (hB : ContDiff ℝ ∞ B) (hC : ContDiff ℝ ∞ C) (hW : ContDiff ℝ ∞ W) (hZ : ContDiff ℝ ∞ Z)
    (hX' : ∀ u, 0 < deriv X u) (hC' : ∀ u, 0 < C u) (hW' : ∀ u, 0 < deriv W u)
    (hZ' : ∀ u, 0 < deriv Z u) :
    Skein.IsPositiveEmbedding (standardOrientation 3)
      fun v : E3 => !₂[X (v 0), B (v 0) + C (v 0) * W (v 1), Z (v 2)] := by
  set f : E3 → E3 := fun v => !₂[X (v 0), B (v 0) + C (v 0) * W (v 1), Z (v 2)] with hf
  have hsm : ContDiff ℝ ∞ f := contDiff_piLp' 2 fun i => by
    fin_cases i
    exacts [hX.comp (by fun_prop),
      (hB.comp (by fun_prop)).add ((hC.comp (by fun_prop)).mul (hW.comp (by fun_prop))),
      hZ.comp (by fun_prop)]
  have hinj : Injective f := fun v w h => by
    have h0 : v 0 = w 0 := (strictMono_of_deriv_pos hX').injective
      (by simpa [hf] using congrArg (fun p : E3 => p 0) h)
    have h1 : v 1 = w 1 := (strictMono_of_deriv_pos hW').injective
      (mul_left_cancel₀ (hC' (w 0)).ne'
        (by simpa [hf, h0] using congrArg (fun p : E3 => p 1) h))
    have h2 : v 2 = w 2 := (strictMono_of_deriv_pos hZ').injective
      (by simpa [hf] using congrArg (fun p : E3 => p 2) h)
    ext i
    fin_cases i <;> assumption
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving hsm.contMDiff hinj fun p => ?_
  have hd := (hsm.differentiable (by simp) p).hasFDerivAt
  have hi : ∀ i, HasFDerivAt (fun q => f q i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ f p)) p := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p hd
  have key : ∀ {F : ℝ → ℝ}, ContDiff ℝ ∞ F → ∀ j : Fin 3,
      HasFDerivAt (fun q : E3 => F (q j)) (deriv F (p j) • EuclideanSpace.proj (𝕜 := ℝ) j) p :=
    fun hF j => (hF.differentiable (by simp) (p j)).hasDerivAt.comp_hasFDerivAt
      (f := fun q : E3 => q j) p (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have e0 := (hi 0).unique (by simpa [hf] using key hX 0)
  have e1 := (hi 1).unique (by simpa [hf] using (key hB 0).fun_add ((key hC 0).fun_mul (key hW 1)))
  have e2 := (hi 2).unique (by simpa [hf] using key hZ 2)
  have d0 : ∀ v, fderiv ℝ f p v 0 = deriv X (p 0) * v 0 := fun v => DFunLike.congr_fun e0 v
  have d1 : ∀ v, fderiv ℝ f p v 1 = deriv B (p 0) * v 0 +
      (C (p 0) * (deriv W (p 1) * v 1) + W (p 1) * (deriv C (p 0) * v 0)) :=
    fun v => DFunLike.congr_fun e1 v
  have d2 : ∀ v, fderiv ℝ f p v 2 = deriv Z (p 2) * v 2 := fun v => DFunLike.congr_fun e2 v
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, Skein.Closure.differential_eq_fderiv, b, d0, d1, d2]
  exact mul_pos (mul_pos (hX' _) (mul_pos (hC' _) (hW' _))) (hZ' _)

/-- A compact subset of the open unit interval is reached by a steep enough sigmoid near zero. -/
theorem exists_sigmoid_eq {T : Set ℝ} (hT : IsCompact T) (h : T ⊆ Ioo 0 1) :
    ∃ M, 0 < M ∧ ∀ s ∈ T, ∃ u, |u| < 1 / 5 ∧ Real.sigmoid (M * u) = s := by
  have hc : ContinuousOn (fun s : ℝ => -Real.log (s⁻¹ - 1)) T :=
    ((continuousOn_inv₀.mono fun s hs => (h hs).1.ne').sub continuousOn_const).log
      (fun s hs => (sub_pos.2 ((one_lt_inv₀ (h hs).1).2 (h hs).2)).ne') |>.neg
  obtain ⟨N, hN⟩ := hT.exists_bound_of_continuousOn hc
  refine ⟨5 * (|N| + 1), by positivity, fun s hs =>
    ⟨-Real.log (s⁻¹ - 1) / (5 * (|N| + 1)), ?_, ?_⟩⟩
  · have hb : |Real.log (s⁻¹ - 1)| ≤ N := by simpa [Real.norm_eq_abs] using hN s hs
    rw [abs_div, abs_neg, abs_of_pos (show (0 : ℝ) < 5 * (|N| + 1) by positivity),
      div_lt_iff₀ (by positivity)]
    linarith [le_abs_self N]
  · rw [mul_div_cancel₀ _ (by positivity)]
    simp [Real.sigmoid_def, Real.exp_log (sub_pos.2 ((one_lt_inv₀ (h hs).1).2 (h hs).2))]

namespace HandlebodyBoxes

/-- The centre of a hole. -/
def centre (i : ℕ) : ℝ := 3 * (i + 1)

/-- The height of the outer circle above a point of the axis. -/
def rim (g : ℕ) (x : ℝ) : ℝ := √((3 * g + 2) ^ 2 - x ^ 2)

/-- The points of the handlebody of genus `g` and index `k` at distance more than `r` from the
centres of its holes. -/
def piece (g k : ℕ) (r : ℝ) : Set E3 :=
  {p | p 2 - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ p 0 ^ 2 + p 1 ^ 2 < (3 * g + 2) ^ 2 ∧
    ∀ i : Fin g, r ^ 2 < (p 0 - centre i) ^ 2 + p 1 ^ 2}

/-- The strip above a hole. -/
def gate (g k i : ℕ) (r : ℝ) : Set E3 :=
  {p | p 2 - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ |p 0 - centre i| < (1 + 2 * r) / 3 ∧
    √(r ^ 2 - (p 0 - centre i) ^ 2) < p 1 ∧ p 1 < rim g (p 0)}

lemma mem_standardHandlebodyUnion_iff {genera : List ℕ} {p : E3} :
    p ∈ standardHandlebodyUnion genera ↔
      ∃ k : Fin genera.length, p ∈ piece (genera.get k) k 1 := by
  have hn : ∀ c : ℝ, ‖planeCoord p - c‖ ^ 2 = (p 0 - c) ^ 2 + p 1 ^ 2 := fun c => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, planeCoord_apply]
    simp
    ring
  rw [mem_standardHandlebodyUnion]
  refine exists_congr fun k => ?_
  have hout : ‖planeCoord p‖ < 3 * genera.get k + 2 ↔
      p 0 ^ 2 + p 1 ^ 2 < (3 * (genera.get k : ℝ) + 2) ^ 2 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity)]
    simpa using (iff_of_eq (congrArg (· < (3 * (genera.get k : ℝ) + 2) ^ 2) (hn 0)))
  have hhole : ∀ i : ℕ, 1 < ‖planeCoord p - 3 * ((i : ℂ) + 1)‖ ↔
      (1 : ℝ) ^ 2 < (p 0 - centre i) ^ 2 + p 1 ^ 2 := fun i => by
    rw [← sq_lt_sq₀ zero_le_one (norm_nonneg _),
      show (3 : ℂ) * ((i : ℂ) + 1) = ((centre i : ℝ) : ℂ) by simp [centre], hn]
  simp only [piece, mem_ofPred_eq, hout, hhole]
  tauto

variable {g k : ℕ} {r : ℝ}

lemma abs_lt_of_mem {p : E3} (h : p 0 ^ 2 + p 1 ^ 2 < (3 * (g : ℝ) + 2) ^ 2) :
    |p 0| < 3 * (g : ℝ) + 2 ∧ -rim g (p 0) < p 1 ∧ p 1 < rim g (p 0) := by
  have h1 : |p 0| < 3 * (g : ℝ) + 2 := by
    rw [← abs_of_pos (show (0 : ℝ) < 3 * g + 2 by positivity)]
    exact sq_lt_sq.1 (by nlinarith [sq_nonneg (p 1)])
  have h2 : |p 1| < rim g (p 0) := Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
  exact ⟨h1, abs_lt.1 h2⟩

lemma centre_bounds (i : Fin g) : 3 ≤ centre i ∧ centre i ≤ 3 * (g : ℝ) := by
  have : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.2
  exact ⟨by rw [centre]; linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)], by rw [centre]; linarith⟩

/-- Above the enlarged hole there is room up to the outer circle. -/
lemma sq_sub_lt_of_abs_le (h1 : 1 < r) (hr : r < 6 / 5) (i : Fin g) {x : ℝ}
    (hx : |x - centre i| ≤ (1 + 2 * r) / 3) :
    0 < r ^ 2 - (x - centre i) ^ 2 ∧
      r ^ 2 - (x - centre i) ^ 2 < (3 * (g : ℝ) + 2) ^ 2 - x ^ 2 := by
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  obtain ⟨hc1, hc2⟩ := centre_bounds i
  constructor
  · nlinarith
  · nlinarith

lemma sqrt_lt_rim (h1 : 1 < r) (hr : r < 6 / 5) (i : Fin g) {x : ℝ}
    (hx : |x - centre i| ≤ (1 + 2 * r) / 3) : √(r ^ 2 - (x - centre i) ^ 2) < rim g x :=
  Real.sqrt_lt_sqrt (sq_sub_lt_of_abs_le h1 hr i hx).1.le (sq_sub_lt_of_abs_le h1 hr i hx).2

lemma eq_of_abs_sub_centre {i j : ℕ} {x a b : ℝ} (hi : |x - centre i| < a)
    (hj : |x - centre j| < b) (hab : a + b ≤ 3) : i = j := by
  obtain ⟨a1, a2⟩ := abs_lt.1 hi
  obtain ⟨b1, b2⟩ := abs_lt.1 hj
  have e1 : (i : ℝ) < j + 1 := by unfold centre at *; linarith
  have e2 : (j : ℝ) < i + 1 := by unfold centre at *; linarith
  have e1' : i < j + 1 := by exact_mod_cast e1
  have e2' : j < i + 1 := by exact_mod_cast e2
  omega

lemma gate_subset (h1 : 1 < r) (hr : r < 6 / 5) (i : Fin g) : gate g k i r ⊆ piece g k 1 := by
  rintro p ⟨hz, ht, hb, hh⟩
  obtain ⟨hpos, hlt⟩ := sq_sub_lt_of_abs_le h1 hr i ht.le
  have hy : 0 < p 1 := (Real.sqrt_nonneg _).trans_lt hb
  have hb' : r ^ 2 - (p 0 - centre i) ^ 2 < p 1 ^ 2 := (Real.sqrt_lt hpos.le hy.le).1 hb
  have hh' : p 1 ^ 2 < (3 * (g : ℝ) + 2) ^ 2 - p 0 ^ 2 := (Real.lt_sqrt hy.le).1 hh
  refine ⟨hz, by linarith, fun j => ?_⟩
  rcases eq_or_ne (j : ℕ) i with e | e
  · rw [e]; nlinarith
  · by_contra hn
    refine e (eq_of_abs_sub_centre (b := (1 + 2 * r) / 3) (a := 1 + 1 / 10)
      (lt_of_le_of_lt (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 1)]) zero_le_one)
        (by norm_num)) ht (by linarith))

/-- The strip above a hole is a box, narrow about a given compact set. -/
theorem exists_box (h1 : 1 < r) (hr : r < 6 / 5) (i : Fin g) {A : Set E3} (hA : IsCompact A)
    (hAU : ∀ p ∈ A, p 2 - 2 * (k : ℝ) ∈ Icc (0 : ℝ) 1 → p ∈ piece g k r) :
    ∃ b : E3 → E3, Skein.IsPositiveEmbedding (standardOrientation 3) b ∧
      range b = gate g k i r ∧ A ∩ range b ⊆ b '' {x | x 1 ^ 2 + x 2 ^ 2 ≤ 1 / 9} ∧
      ∀ v, |b v 0 - centre i| < (2 + r) / 3 → |v 0| < 1 / 4 := by
  set c := centre i
  set w := (2 + r) / 3 with hw
  set ρ := (1 + 2 * r) / 3 with hρ
  have hwρ : w < ρ := by linarith
  have hw0 : 0 < w := by linarith
  have hroom : ∀ x, |x - c| ≤ ρ → 0 < r ^ 2 - (x - c) ^ 2 ∧
      r ^ 2 - (x - c) ^ 2 < (3 * (g : ℝ) + 2) ^ 2 - x ^ 2 := fun x =>
    sq_sub_lt_of_abs_le h1 hr i
  -- the compact sets of relative positions
  set Q : Set E3 := A ∩ ((fun p : E3 => p 2 - 2 * (k : ℝ)) ⁻¹' Icc (0 : ℝ) 1 ∩
    (fun p : E3 => |p 0 - c|) ⁻¹' Iic ρ)
  have hQ : IsCompact Q := hA.inter_right
    ((isClosed_Icc.preimage (by fun_prop)).inter (isClosed_Iic.preimage (by fun_prop)))
  let s : E3 → ℝ := fun p =>
    (p 1 - √(r ^ 2 - (p 0 - c) ^ 2)) / (rim g (p 0) - √(r ^ 2 - (p 0 - c) ^ 2))
  have hs : ContinuousOn s Q := by
    refine ContinuousOn.div (by fun_prop) (by unfold rim; fun_prop) fun p hp => ?_
    exact (sub_pos.2 (sqrt_lt_rim h1 hr i hp.2.2)).ne'
  obtain ⟨M, hM, hMT⟩ := exists_sigmoid_eq
    (((hQ.image_of_continuousOn hs).inter_right (isClosed_Icc (a := (0 : ℝ)) (b := 1))).union
      (hQ.image (show Continuous fun p : E3 => p 2 - 2 * (k : ℝ) by fun_prop))) (by
    rintro t (⟨⟨p, hp, rfl⟩, hst⟩ | ⟨p, hp, rfl⟩)
    · obtain ⟨-, hout, hhole⟩ := hAU p hp.1 hp.2.1
      have hhole : r ^ 2 < (p 0 - c) ^ 2 + p 1 ^ 2 := hhole i
      have hd : 0 < rim g (p 0) - √(r ^ 2 - (p 0 - c) ^ 2) :=
        sub_pos.2 (sqrt_lt_rim h1 hr i hp.2.2)
      refine ⟨hst.1.lt_of_ne fun e => ?_, hst.2.lt_of_ne fun e => ?_⟩
      · have : p 1 = √(r ^ 2 - (p 0 - c) ^ 2) := by
          have := (div_eq_zero_iff.1 e.symm).resolve_right hd.ne'
          linarith
        rw [this, Real.sq_sqrt (hroom _ hp.2.2).1.le] at hhole
        linarith
      · have : p 1 = rim g (p 0) := by
          have := (div_eq_one_iff_eq hd.ne').1 e
          linarith
        linarith [(abs_lt_of_mem hout).2.2]
    · exact (hAU p hp.1 hp.2.1).1)
  -- the middle of the box covers the narrow strip
  obtain ⟨u₀, hu₀⟩ : (w / ρ + 1) / 2 ∈ range Real.sigmoid := by
    rw [Real.range_sigmoid]
    have := (div_lt_one (hw0.trans hwρ)).2 hwρ
    have := div_pos hw0 (hw0.trans hwρ)
    constructor <;> linarith
  have hu : 0 < u₀ := Real.sigmoid_lt_iff.1 (by
    rw [Real.sigmoid_zero, hu₀]
    linarith [div_pos hw0 (hw0.trans hwρ)])
  let X : ℝ → ℝ := fun u => c + ρ * (2 * Real.sigmoid (4 * u₀ * u) - 1)
  have hXs : ∀ u, |X u - c| < ρ := fun u => by
    simp only [X, add_sub_cancel_left, abs_mul, abs_of_pos (hw0.trans hwρ)]
    refine mul_lt_of_lt_one_right (hw0.trans hwρ) (abs_lt.2 ⟨?_, ?_⟩)
    · linarith [Real.sigmoid_pos (4 * u₀ * u)]
    · linarith [Real.sigmoid_lt_one (4 * u₀ * u)]
  have hσ : ContDiff ℝ ∞ Real.sigmoid := contDiff_sigmoid.of_le le_top
  have hder : ∀ a b d u : ℝ, deriv (fun u => a + b * Real.sigmoid (d * u)) u =
      b * (d * (Real.sigmoid (d * u) * (1 - Real.sigmoid (d * u)))) := fun a b d u => by
    have h := (((Real.hasDerivAt_sigmoid (d * u)).comp u ((hasDerivAt_id u).const_mul d)).const_mul
      b).const_add a
    simp only [comp_def, mul_one] at h
    rw [h.deriv]
    ring
  have hpos : ∀ a b d u : ℝ, 0 < b → 0 < d →
      0 < deriv (fun u => a + b * Real.sigmoid (d * u)) u := fun a b d u hb hd => by
    rw [hder]
    exact mul_pos hb (mul_pos hd (mul_pos (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _))))
  have hXd : ContDiff ℝ ∞ X :=
    contDiff_const.add (contDiff_const.mul ((contDiff_const.mul
      (hσ.comp (contDiff_const.mul contDiff_id))).sub contDiff_const))
  have hBd : ContDiff ℝ ∞ fun u => √(r ^ 2 - (X u - c) ^ 2) :=
    (contDiff_const.sub ((hXd.sub contDiff_const).pow 2)).sqrt fun u =>
      (hroom _ (hXs u).le).1.ne'
  have hHd : ContDiff ℝ ∞ fun u => rim g (X u) :=
    (contDiff_const.sub (hXd.pow 2)).sqrt fun u =>
      ((hroom _ (hXs u).le).1.trans (hroom _ (hXs u).le).2).ne'
  set b : E3 → E3 := fun v => !₂[X (v 0), √(r ^ 2 - (X (v 0) - c) ^ 2) +
    (rim g (X (v 0)) - √(r ^ 2 - (X (v 0) - c) ^ 2)) * (0 + 1 * Real.sigmoid (M * v 1)),
    2 * (k : ℝ) + 1 * Real.sigmoid (M * v 2)] with hb
  have hb' : Skein.IsPositiveEmbedding (standardOrientation 3) b := by
    refine isPositiveEmbedding_triangular hXd hBd (hHd.sub hBd)
      (contDiff_const.add (contDiff_const.mul (hσ.comp (contDiff_const.mul contDiff_id))))
      (contDiff_const.add (contDiff_const.mul (hσ.comp (contDiff_const.mul contDiff_id))))
      (fun u => ?_) (fun u => sub_pos.2 (sqrt_lt_rim h1 hr i (hXs u).le))
      (fun u => hpos 0 1 M u one_pos hM) (fun u => hpos (2 * k) 1 M u one_pos hM)
    rw [show X = fun u => (c - ρ) + (2 * ρ) * Real.sigmoid (4 * u₀ * u) from
      funext fun u => by simp only [X]; ring]
    exact hpos _ _ _ u (by linarith) (by linarith)
  have hmem : ∀ v, b v ∈ gate g k i r := fun v => by
    have hd := sub_pos.2 (sqrt_lt_rim h1 hr i (hXs (v 0)).le)
    have h1 := Real.sigmoid_pos (M * v 1)
    have h2 := Real.sigmoid_lt_one (M * v 1)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [hb, Real.sigmoid_pos, Real.sigmoid_lt_one]
    · simpa [hb] using hXs (v 0)
    · have := mul_pos hd h1
      simp [hb, c] at this ⊢
      linarith
    · have := mul_lt_of_lt_one_right hd h2
      simp [hb]
      linarith
  have hX : ∀ x, |x - c| < ρ → ∃ u, X u = x := fun x hx => by
    obtain ⟨u, hu'⟩ : ((x - c) / ρ + 1) / 2 ∈ range Real.sigmoid := by
      rw [Real.range_sigmoid]
      obtain ⟨a1, a2⟩ := abs_lt.1 hx
      have b1 : -1 < (x - c) / ρ := by rw [lt_div_iff₀ (hw0.trans hwρ)]; linarith
      have b2 : (x - c) / ρ < 1 := by rw [div_lt_one (hw0.trans hwρ)]; linarith
      constructor <;> linarith
    refine ⟨u / (4 * u₀), ?_⟩
    simp only [X]
    rw [mul_div_cancel₀ _ (by positivity), hu']
    field_simp [(hw0.trans hwρ).ne']
    ring
  have heq : ∀ p ∈ gate g k i r, ∀ u₁ u₂, Real.sigmoid (M * u₁) = s p →
      Real.sigmoid (M * u₂) = p 2 - 2 * (k : ℝ) → ∃ u, b !₂[u, u₁, u₂] = p := by
    rintro p ⟨-, ht, -, -⟩ u₁ u₂ e₁ e₂
    obtain ⟨u, hu'⟩ := hX _ ht
    have hd := (sub_pos.2 (sqrt_lt_rim h1 hr i ht.le)).ne'
    refine ⟨u, ?_⟩
    ext j
    fin_cases j
    · simpa [hb] using hu'
    · simp [hb, hu', e₁, s, c]
      rw [mul_div_cancel₀ _ hd]
      ring
    · simp [hb, e₂]
  refine ⟨b, hb', (range_subset_iff.2 hmem).antisymm fun p hp => ?_, ?_, fun v hv => ?_⟩
  · obtain ⟨hz, ht, hlo, hhi⟩ := hp
    have hd := sub_pos.2 (sqrt_lt_rim h1 hr i ht.le)
    obtain ⟨u₁, e₁⟩ : s p ∈ range Real.sigmoid := by
      rw [Real.range_sigmoid]
      exact ⟨div_pos (sub_pos.2 hlo) hd, (div_lt_one hd).2 (sub_lt_sub_right hhi _)⟩
    obtain ⟨u₂, e₂⟩ : p 2 - 2 * (k : ℝ) ∈ range Real.sigmoid := by rwa [Real.range_sigmoid]
    obtain ⟨u, hu'⟩ := heq p ⟨hz, ht, hlo, hhi⟩ (u₁ / M) (u₂ / M)
      (by rwa [mul_div_cancel₀ _ hM.ne']) (by rwa [mul_div_cancel₀ _ hM.ne'])
    exact ⟨_, hu'⟩
  · rintro p ⟨hpA, v, rfl⟩
    obtain ⟨hz, ht, hlo, hhi⟩ := hmem v
    have hd := sub_pos.2 (sqrt_lt_rim h1 hr i ht.le)
    have hQ' : b v ∈ Q := ⟨hpA, Ioo_subset_Icc_self hz, ht.le⟩
    obtain ⟨u₁, a₁, e₁⟩ := hMT _ (.inl ⟨⟨_, hQ', rfl⟩,
      (div_pos (sub_pos.2 hlo) hd).le, ((div_lt_one hd).2 (sub_lt_sub_right hhi _)).le⟩)
    obtain ⟨u₂, a₂, e₂⟩ := hMT _ (.inr ⟨_, hQ', rfl⟩)
    obtain ⟨u, hu'⟩ := heq _ ⟨hz, ht, hlo, hhi⟩ u₁ u₂ e₁ e₂
    refine ⟨_, ?_, hu'⟩
    obtain ⟨c₁, c₂⟩ := abs_lt.1 a₁
    obtain ⟨c₃, c₄⟩ := abs_lt.1 a₂
    simp
    nlinarith
  · have h : |2 * Real.sigmoid (4 * u₀ * v 0) - 1| < w / ρ := by
      rw [lt_div_iff₀ (hw0.trans hwρ), mul_comm]
      simpa [hb, X, abs_mul, abs_of_pos (hw0.trans hwρ)] using hv
    obtain ⟨l1, l2⟩ := abs_lt.1 h
    have r1 : 4 * u₀ * v 0 < u₀ := Real.sigmoid_lt_iff.1 (by rw [hu₀]; linarith)
    have r2 : -u₀ < 4 * u₀ * v 0 := Real.sigmoid_lt_iff.1 (by
      rw [Real.sigmoid_neg, hu₀]; linarith)
    exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩

/-- The upper edge of what is left of the handlebody: the outer circle, lowered to the enlarged
holes below the middles of the gates. -/
def topEdge (g : ℕ) (r : ℝ) (χ ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  rim g x - ∑ i : Fin g, χ (x - centre i) *
    (rim g x + √(r ^ 2 - (x - centre i) ^ 2 * ψ (x - centre i)))

/-- What the middles of the gates leave of a handlebody lies in a ball. -/
theorem exists_ball (h1 : 1 < r) (hr : r < 6 / 5) :
    ∀ {Q : Set E3}, IsCompact Q → (∀ p ∈ Q, p ∈ piece g k 1) →
      (∀ p ∈ Q, ∀ i : Fin g, |p 0 - centre i| < (2 + r) / 3 →
        p 1 < -√(r ^ 2 - (p 0 - centre i) ^ 2)) →
      ∃ f : E3 → E3, Skein.IsPositiveEmbedding (standardOrientation 3) f ∧
        range f ⊆ piece g k 1 ∧ Q ⊆ f '' ball 0 1 := by
  intro Q hQ hQU hQlow
  set w := (2 + r) / 3 with hw
  set ρ := (1 + 2 * r) / 3 with hρ
  have hw1 : 1 < w := by linarith
  have hwρ : w < ρ := by linarith
  let χ : ContDiffBump (0 : ℝ) := ⟨1, w, one_pos, hw1⟩
  let ψ : ContDiffBump (0 : ℝ) := ⟨w, ρ, zero_lt_one.trans hw1, hwρ⟩
  set R : ℝ := 3 * (g : ℝ) + 2 with hR
  have hR0 : 0 < R := by positivity
  have hrad : ∀ t, 0 < r ^ 2 - t ^ 2 * ψ t := fun t => by
    rcases lt_or_ge |t| ρ with h | h
    · nlinarith [sq_lt_sq' (abs_lt.1 h).1 (abs_lt.1 h).2, ψ.le_one (x := t), ψ.nonneg (x := t)]
    · rw [ψ.zero_of_le_dist (by simpa [Real.dist_eq] using h)]
      nlinarith
  have hψ : ∀ t, |t| ≤ w → ψ t = 1 := fun t ht =>
    ψ.one_of_mem_closedBall (by simpa [mem_closedBall, Real.dist_eq] using ht)
  -- near a hole only its own term counts
  have hterm : ∀ (x : ℝ) (i : Fin g), |x - centre i| < w →
      topEdge g r χ ψ x = rim g x - χ (x - centre i) * (rim g x + √(r ^ 2 - (x - centre i) ^ 2)) :=
    fun x i hi => by
    rw [topEdge, Finset.sum_eq_single i (fun j _ hji => ?_) (by simp), hψ _ hi.le, mul_one]
    rw [χ.zero_of_le_dist (le_of_not_gt fun h => hji (Fin.ext (eq_of_abs_sub_centre
      (by simpa [Real.dist_eq] using h) hi (by linarith)))), zero_mul]
  have hfar : ∀ x, (∀ i : Fin g, w ≤ |x - centre i|) → topEdge g r χ ψ x = rim g x := fun x hx => by
    rw [topEdge, Finset.sum_eq_zero fun i _ => ?_, sub_zero]
    rw [χ.zero_of_le_dist (by simpa [Real.dist_eq] using hx i), zero_mul]
  have hedge : ∀ x, |x| < R → -rim g x < topEdge g r χ ψ x := fun x hx => by
    have h0 : 0 < rim g x := Real.sqrt_pos.2 (sub_pos.2 (sq_lt_sq' (abs_lt.1 hx).1 (abs_lt.1 hx).2))
    by_cases h : ∃ i : Fin g, |x - centre i| < w
    · obtain ⟨i, hi⟩ := h
      rw [hterm x i hi]
      nlinarith [sqrt_lt_rim h1 hr i (hi.le.trans hwρ.le), χ.le_one (x := x - centre i),
        χ.nonneg (x := x - centre i), Real.sqrt_nonneg (r ^ 2 - (x - centre i) ^ 2)]
    · push Not at h
      rw [hfar x h]
      linarith
  have hle : ∀ x, topEdge g r χ ψ x ≤ rim g x := fun x => sub_le_self _
    (Finset.sum_nonneg fun i _ => mul_nonneg χ.nonneg
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have hcont : Continuous (topEdge g r χ ψ) := by
    have hχ := χ.continuous
    have hψ := ψ.continuous
    have hH : Continuous (rim g) := by unfold rim; fun_prop
    unfold topEdge
    fun_prop
  -- the relative positions
  let s : E3 → ℝ := fun p =>
    (p 1 + rim g (p 0)) / (topEdge g r χ ψ (p 0) + rim g (p 0))
  have hlt : ∀ p ∈ Q, p 1 < topEdge g r χ ψ (p 0) := fun p hp => by
    obtain ⟨-, hout, -⟩ := hQU p hp
    by_cases h : ∃ i : Fin g, |p 0 - centre i| < w
    · obtain ⟨i, hi⟩ := h
      rw [hterm _ i hi]
      nlinarith [hQlow p hp i hi, (abs_lt_of_mem hout).2, χ.le_one (x := p 0 - centre i),
        χ.nonneg (x := p 0 - centre i), Real.sqrt_nonneg (r ^ 2 - (p 0 - centre i) ^ 2)]
    · push Not at h
      rw [hfar _ h]
      exact (abs_lt_of_mem hout).2.2
  have hden : ∀ x, |x| < R → 0 < topEdge g r χ ψ x + rim g x := fun x hx => by
    linarith [hedge x hx]
  have hs : ContinuousOn s Q := by
    refine ContinuousOn.div (by unfold rim; fun_prop) ?_ fun p hp =>
      (hden _ (abs_lt_of_mem (hQU p hp).2.1).1).ne'
    exact ((hcont.comp (by fun_prop)).add (by unfold rim; fun_prop)).continuousOn
  obtain ⟨M, hM, hMT⟩ := exists_sigmoid_eq
    (((hQ.image (show Continuous fun p : E3 => (p 0 + R) / (2 * R) by fun_prop)).union
      (hQ.image_of_continuousOn hs)).union
      (hQ.image (show Continuous fun p : E3 => p 2 - 2 * (k : ℝ) by fun_prop))) (by
    rintro t ((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
    · obtain ⟨a1, a2⟩ := abs_lt.1 (abs_lt_of_mem (hQU p hp).2.1).1
      exact ⟨div_pos (by linarith) (by positivity),
        (div_lt_one (by positivity)).2 (by linarith)⟩
    · obtain ⟨a0, a1, -⟩ := abs_lt_of_mem (hQU p hp).2.1
      exact ⟨div_pos (by linarith) (hden _ a0),
        (div_lt_one (hden _ a0)).2 (by linarith [hlt p hp])⟩
    · exact (hQU p hp).1)
  let X : ℝ → ℝ := fun u => -R + 2 * R * Real.sigmoid (M * u)
  have hXs : ∀ u, |X u| < R := fun u => abs_lt.2
    ⟨by simp only [X]; nlinarith [Real.sigmoid_pos (M * u)],
      by simp only [X]; nlinarith [Real.sigmoid_lt_one (M * u)]⟩
  have hσ : ContDiff ℝ ∞ fun u => Real.sigmoid (M * u) :=
    (contDiff_sigmoid.of_le le_top).comp (contDiff_const.mul contDiff_id)
  have hXd : ContDiff ℝ ∞ X := contDiff_const.add (contDiff_const.mul hσ)
  have hHd : ContDiff ℝ ∞ fun u => rim g (X u) :=
    (contDiff_const.sub (hXd.pow 2)).sqrt fun u =>
      (sub_pos.2 (sq_lt_sq' (abs_lt.1 (hXs u)).1 (abs_lt.1 (hXs u)).2)).ne'
  have hTd : ContDiff ℝ ∞ fun u => topEdge g r χ ψ (X u) := by
    refine hHd.sub (ContDiff.sum fun i _ => ?_)
    have ht : ContDiff ℝ ∞ fun u => X u - centre i := hXd.sub contDiff_const
    exact (χ.contDiff.comp ht).mul (hHd.add
      ((contDiff_const.sub ((ht.pow 2).mul (ψ.contDiff.comp ht))).sqrt fun u => (hrad _).ne'))
  have hpos : ∀ a b u : ℝ, 0 < b → 0 < deriv (fun u => a + b * Real.sigmoid (M * u)) u :=
    fun a b u hb => by
    have h := (((Real.hasDerivAt_sigmoid (M * u)).comp u ((hasDerivAt_id u).const_mul M)).const_mul
      b).const_add a
    simp only [comp_def, mul_one] at h
    rw [h.deriv]
    exact mul_pos hb (mul_pos (mul_pos (Real.sigmoid_pos _)
      (sub_pos.2 (Real.sigmoid_lt_one _))) hM)
  set f : E3 → E3 := fun v => !₂[X (v 0), -rim g (X (v 0)) +
    (topEdge g r χ ψ (X (v 0)) + rim g (X (v 0))) * (0 + 1 * Real.sigmoid (M * v 1)),
    2 * (k : ℝ) + 1 * Real.sigmoid (M * v 2)] with hf
  refine ⟨f, isPositiveEmbedding_triangular hXd hHd.neg (hTd.add hHd)
    (contDiff_const.add (contDiff_const.mul hσ)) (contDiff_const.add (contDiff_const.mul hσ))
    (fun u => hpos _ _ u (by positivity)) (fun u => hden _ (hXs u))
    (fun u => hpos 0 1 u one_pos) (fun u => hpos (2 * k) 1 u one_pos), ?_, fun p hp => ?_⟩
  · rintro _ ⟨v, rfl⟩
    have hd := hden _ (hXs (v 0))
    have hy1 : -rim g (f v 0) < f v 1 := by
      simp [hf]
      exact mul_pos hd (Real.sigmoid_pos _)
    have hy2 : f v 1 < topEdge g r χ ψ (f v 0) := by
      have := mul_lt_of_lt_one_right hd (Real.sigmoid_lt_one (M * v 1))
      simp [hf]
      linarith
    have hx : |f v 0| < R := by simpa [hf] using hXs (v 0)
    have hout : f v 0 ^ 2 + f v 1 ^ 2 < R ^ 2 := by
      have hy := hy2.trans_le (hle _)
      have h0 : 0 ≤ R ^ 2 - f v 0 ^ 2 :=
        (sub_pos.2 (sq_lt_sq' (abs_lt.1 hx).1 (abs_lt.1 hx).2)).le
      have h := sq_lt_sq' hy1 hy
      rw [rim, ← hR, Real.sq_sqrt h0] at h
      linarith
    refine ⟨by simp [hf, Real.sigmoid_pos, Real.sigmoid_lt_one], hout, fun i => ?_⟩
    by_contra hn
    have hti : |f v 0 - centre i| ≤ 1 :=
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (f v 1)]) zero_le_one
    have hχ : χ (f v 0 - centre i) = 1 :=
      χ.one_of_mem_closedBall (by simpa [mem_closedBall, Real.dist_eq] using hti)
    rw [hterm _ i (hti.trans_lt hw1), hχ] at hy2
    have h0 : 0 ≤ r ^ 2 - (f v 0 - centre i) ^ 2 := by
      nlinarith [(sq_le_one_iff_abs_le_one _).2 hti]
    nlinarith [Real.sq_sqrt h0, Real.sqrt_nonneg (r ^ 2 - (f v 0 - centre i) ^ 2)]
  · obtain ⟨u₀, a₀, e₀⟩ := hMT _ (.inl (.inl ⟨p, hp, rfl⟩))
    obtain ⟨u₁, a₁, e₁⟩ := hMT _ (.inl (.inr ⟨p, hp, rfl⟩))
    obtain ⟨u₂, a₂, e₂⟩ := hMT _ (.inr ⟨p, hp, rfl⟩)
    have hX : X u₀ = p 0 := by simp only [X, e₀]; field_simp; ring
    refine ⟨!₂[u₀, u₁, u₂], ?_, ?_⟩
    · rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos]
      obtain ⟨c₁, c₂⟩ := abs_lt.1 a₀
      obtain ⟨c₃, c₄⟩ := abs_lt.1 a₁
      obtain ⟨c₅, c₆⟩ := abs_lt.1 a₂
      simp [Fin.sum_univ_three]
      nlinarith
    · ext j
      fin_cases j
      · simpa [hf] using hX
      · simp [hf, hX, e₁, s]
        rw [mul_div_cancel₀ _ (hden _ (abs_lt_of_mem (hQU p hp).2.1).1).ne']
        ring
      · simp [hf, e₂]

/-- A radius beyond one still leaves the holes clear of a compact set. -/
theorem exists_radius {genera : List ℕ} {A : Set E3} (hA : IsCompact A)
    (hAU : A ⊆ standardHandlebodyUnion genera) :
    ∃ r, 1 < r ∧ r < 6 / 5 ∧ ∀ k : Fin genera.length, ∀ p ∈ A,
      p 2 - 2 * (k : ℝ) ∈ Icc (0 : ℝ) 1 → p ∈ piece (genera.get k) k r := by
  have hmem : ∀ k : Fin genera.length, ∀ p ∈ A, p 2 - 2 * (k : ℝ) ∈ Icc (0 : ℝ) 1 →
      p ∈ piece (genera.get k) k 1 := fun k p hp hk => by
    obtain ⟨j, hj⟩ := mem_standardHandlebodyUnion_iff.1 (hAU hp)
    obtain rfl : j = k := by
      have e1 : (j : ℕ) < (k : ℕ) + 1 := by
        exact_mod_cast (show (j : ℝ) < (k : ℝ) + 1 by linarith [hj.1.1, hk.2])
      have e2 : (k : ℕ) < (j : ℕ) + 1 := by
        exact_mod_cast (show (k : ℝ) < (j : ℝ) + 1 by linarith [hj.1.2, hk.1])
      exact Fin.ext (by omega)
    exact hj
  have hev : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ p ∈ A, ∀ (k : Fin genera.length) (i : Fin (genera.get k)),
      p 2 - 2 * (k : ℝ) ∈ Icc (0 : ℝ) 1 → r ^ 2 < (p 0 - centre i) ^ 2 + p 1 ^ 2 := by
    refine hA.eventually_forall_of_forall_eventually fun p hp => ?_
    refine eventually_all.2 fun k => eventually_all.2 fun i => ?_
    by_cases hk : p 2 - 2 * (k : ℝ) ∈ Icc (0 : ℝ) 1
    · refine (((isOpen_lt (f := fun z : E3 × ℝ => z.2 ^ 2)
        (g := fun z : E3 × ℝ => (z.1 0 - centre i) ^ 2 + z.1 1 ^ 2) (by fun_prop) (by fun_prop)
        ).preimage continuous_swap).mem_nhds ?_ |> eventually_of_mem) fun z hz _ => hz
      simpa using (hmem k p hp hk).2.2 i
    · filter_upwards [((isClosed_Icc.isOpen_compl.preimage
        (show Continuous fun z : ℝ × E3 => z.2 2 - 2 * (k : ℝ) by fun_prop)).mem_nhds
          (x := (1, p)) hk)] with z hz h using absurd h hz
  obtain ⟨r, hr, hr1, hr2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_set.2 (Ioo_mem_nhdsGT (show (1 : ℝ) < 6 / 5 by norm_num)))).exists
  exact ⟨r, hr1, hr2, fun k p hp hk =>
    ⟨(hmem k p hp hk).1, (hmem k p hp hk).2.1, fun i => hr p hp k i hk⟩⟩

end HandlebodyBoxes

open HandlebodyBoxes in
/-- A box crosses each handle of the standard handlebodies, narrow about a given compact subset
`A`, and a compact set around `A` and the cores of the boxes lies, off their middles, in one ball
for each handlebody. -/
theorem exists_boxes_standardHandlebodyUnion (genera : List ℕ) {A : Set E3} (hA : IsCompact A)
    (hAU : A ⊆ standardHandlebodyUnion genera) :
    ∃ (m l : ℕ) (b : Fin m → E3 → E3) (g : Fin l → E3 → E3) (S : Set E3),
      (∀ i, Skein.IsPositiveEmbedding (standardOrientation 3) (b i) ∧
        range (b i) ⊆ standardHandlebodyUnion genera) ∧
      (∀ j, Skein.IsPositiveEmbedding (standardOrientation 3) (g j) ∧
        range (g j) ⊆ standardHandlebodyUnion genera) ∧
      Pairwise (Disjoint on fun i => range (b i)) ∧
      Pairwise (Disjoint on fun j => range (g j)) ∧
      IsCompact S ∧ A ⊆ S ∧ S ⊆ standardHandlebodyUnion genera ∧
      (∀ i, S ∩ range (b i) ⊆ b i '' {x | x 1 ^ 2 + x 2 ^ 2 ≤ 1 / 9}) ∧
      (S ∪ ⋃ i, b i '' {x | |x 0| ≤ 5 ∧ x 1 ^ 2 + x 2 ^ 2 ≤ 1 / 9}) \
        (⋃ i, b i '' {x | |x 0| < 1 / 4}) ⊆ ⋃ j, g j '' ball 0 1 := by
  obtain ⟨r, h1, hr, hrA⟩ := exists_radius hA hAU
  let ι := Σ k : Fin genera.length, Fin (genera.get k)
  let e := (Fintype.equivFin ι).symm
  choose b hb hbr hbA hbm using fun q : ι => exists_box h1 hr q.2 hA (hrA q.1)
  have hgateU : ∀ q : ι, range (b q) ⊆ standardHandlebodyUnion genera := fun q p hp =>
    mem_standardHandlebodyUnion_iff.2 ⟨q.1, gate_subset h1 hr q.2 (hbr q ▸ hp)⟩
  have hlevel : ∀ {j k : Fin genera.length} {z : ℝ}, z - 2 * (j : ℝ) ∈ Ioo (0 : ℝ) 1 →
      z - 2 * (k : ℝ) ∈ Icc (0 : ℝ) 1 → j = k := fun {j k z} hj hk => by
    have e1 : (j : ℕ) < (k : ℕ) + 1 := by
      exact_mod_cast (show (j : ℝ) < (k : ℝ) + 1 by linarith [hj.1, hk.2])
    have e2 : (k : ℕ) < (j : ℕ) + 1 := by
      exact_mod_cast (show (k : ℝ) < (j : ℝ) + 1 by linarith [hj.2, hk.1])
    exact Fin.ext (by omega)
  -- what is left
  let T : Set E3 := {x | |x 0| ≤ 5 ∧ x 1 ^ 2 + x 2 ^ 2 ≤ 1 / 9}
  have hT : IsCompact T := by
    refine (isCompact_closedBall (0 : E3) 6).of_isClosed_subset
      ((isClosed_le (f := fun x : E3 => |x 0|) (by fun_prop) continuous_const).inter
        (isClosed_le (f := fun x : E3 => x 1 ^ 2 + x 2 ^ 2) (by fun_prop) continuous_const))
      fun x hx => ?_
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    obtain ⟨h5, hd⟩ := hx
    simp [Fin.sum_univ_three]
    nlinarith [sq_le_sq' (abs_le.1 h5).1 (abs_le.1 h5).2]
  let L : Set E3 := (A ∪ ⋃ q, b q '' T) \ ⋃ q, b q '' {x | |x 0| < 1 / 4}
  have hCK : IsCompact (A ∪ ⋃ q, b q '' T) :=
    hA.union (isCompact_iUnion fun q => hT.image (hb q).1.continuous)
  have hopen : IsOpen (⋃ q, b q '' {x : E3 | |x 0| < 1 / 4}) := isOpen_iUnion fun q =>
    (hb q).1.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  have hCKU : A ∪ (⋃ q, b q '' T) ⊆ standardHandlebodyUnion genera :=
    union_subset hAU (iUnion_subset fun q => (image_subset_range _ _).trans (hgateU q))
  have hball : ∀ k : Fin genera.length, ∃ f : E3 → E3,
      Skein.IsPositiveEmbedding (standardOrientation 3) f ∧
      range f ⊆ piece (genera.get k) k 1 ∧
      L ∩ (fun p : E3 => p 2 - 2 * (k : ℝ)) ⁻¹' Icc 0 1 ⊆ f '' ball 0 1 := fun k => by
    refine exists_ball h1 hr ((hCK.diff hopen).inter_right
      (isClosed_Icc.preimage (by fun_prop))) (fun p hp => ?_) fun p hp i hi => ?_
    · obtain ⟨j, hj⟩ := mem_standardHandlebodyUnion_iff.1 (hCKU hp.1.1)
      obtain rfl := hlevel hj.1 hp.2
      exact hj
    · obtain ⟨j, hj⟩ := mem_standardHandlebodyUnion_iff.1 (hCKU hp.1.1)
      obtain rfl := hlevel hj.1 hp.2
      have hwρ : |p 0 - centre i| < (1 + 2 * r) / 3 := hi.trans (by linarith)
      have hy : p 1 ≤ √(r ^ 2 - (p 0 - centre i) ^ 2) := by
        by_contra hn
        have hg : p ∈ gate (genera.get j) j i r :=
          ⟨hj.1, hwρ, not_le.1 hn, (abs_lt_of_mem hj.2.1).2.2⟩
        obtain ⟨v, hv⟩ := (hbr ⟨j, i⟩).ge hg
        exact hp.1.2 (mem_iUnion.2 ⟨⟨j, i⟩, v, hbm ⟨j, i⟩ v (by rw [hv]; exact hi), hv⟩)
      rcases hp.1.1 with hpA | hpT
      · have h := (hrA j p hpA hp.2).2.2 i
        have h0 := (sq_sub_lt_of_abs_le h1 hr i hwρ.le).1
        by_contra hn
        nlinarith [Real.sq_sqrt h0.le, Real.sqrt_nonneg (r ^ 2 - (p 0 - centre i) ^ 2)]
      · obtain ⟨⟨k', i'⟩, v, -, hv⟩ := mem_iUnion.1 hpT
        obtain ⟨hz, ht, hlo, -⟩ := (hbr ⟨k', i'⟩).le (⟨v, hv⟩ : p ∈ range (b ⟨k', i'⟩))
        obtain rfl := hlevel hz hp.2
        obtain rfl : i' = i := Fin.ext (eq_of_abs_sub_centre ht hwρ (by linarith))
        exact absurd hlo hy.not_gt
  choose f hf hfr hfL using hball
  refine ⟨_, _, fun a => b (e a), f, A, fun a => ⟨hb _, hgateU _⟩,
    fun k => ⟨hf k, fun p hp => mem_standardHandlebodyUnion_iff.2 ⟨k, hfr k hp⟩⟩, ?_, ?_, hA,
    Subset.rfl, hAU, fun a => hbA _, ?_⟩
  · refine fun a a' hne => disjoint_left.2 fun p hp hp' => hne (e.injective ?_)
    obtain ⟨hz, ht, -, -⟩ := (hbr _).le hp
    obtain ⟨hz', ht', -, -⟩ := (hbr _).le hp'
    have hkk := hlevel hz (Ioo_subset_Icc_self hz')
    rcases hq : e a with ⟨k, i⟩
    rcases hq' : e a' with ⟨k', i'⟩
    rw [hq] at ht hkk
    rw [hq'] at ht' hkk
    obtain rfl : k = k' := hkk
    obtain rfl : i = i' := Fin.ext (eq_of_abs_sub_centre ht ht' (by linarith))
    rfl
  · exact fun j j' hne => disjoint_left.2 fun p hp hp' =>
      hne (hlevel (hfr j hp).1 (Ioo_subset_Icc_self (hfr j' hp').1))
  · rintro p ⟨hp, hn⟩
    have hn' : p ∉ ⋃ q, b q '' {x : E3 | |x 0| < 1 / 4} := fun h => hn <| by
      obtain ⟨q, hq⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨e.symm q, by simpa only [e.apply_symm_apply] using hq⟩
    have hp' : p ∈ A ∪ ⋃ q, b q '' T := hp.imp id fun h => by
      obtain ⟨a, ha⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨e a, ha⟩
    obtain ⟨k, hk⟩ := mem_standardHandlebodyUnion_iff.1 (hCKU hp')
    exact mem_iUnion.2 ⟨k, hfL k ⟨⟨hp', hn'⟩, Ioo_subset_Icc_self hk.1⟩⟩

end Canon
