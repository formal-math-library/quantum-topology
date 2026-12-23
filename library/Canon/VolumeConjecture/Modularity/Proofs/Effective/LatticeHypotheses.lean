import Canon.VolumeConjecture.Modularity.Proofs.Effective.Budget
import Canon.VolumeConjecture.Modularity.Proofs.Effective.ExponentBound
import Canon.VolumeConjecture.Modularity.Proofs.Effective.LatticeBound
import Canon.VolumeConjecture.Modularity.Proofs.Effective.RegionCells

/-!
# The criterion for a q-Pochhammer sum from levels of its potential

The exponent of level `N`, displaced by `η / N`, is within a constant `tubeSlack` of `N` times the
potential at the displaced real part, over a region where the arguments stay in the strip and at
heights below a bound; with the tilt of the phase kept exact it is below that up to `tiltSlack`.
Either comparison turns levels of the potential on the lines, and on the segments and sides near
the edge of the region, into a `FacetBound` of the exponent at the displacement `Im η`.  With it,
levels on the plane off the saddle give all the hypotheses of `sum_ne_zero_of_plane` in the shape
of a `LatticeBudget`.  The plane in the variable of the sum is centred at the saddle less `η / N`,
so that it is carried exactly onto the plane of the potential: there the constant is the one
without displacement, and at the saddle one may use the bounds of that point alone.

## Main definitions

* `VolumeConjecture.Expansion.DilogData.tubeSlack`: the constant; `tiltSlack`: the one with the
  tilt of the phase taken out.
* `VolumeConjecture.Expansion.DilogData.IsTube`: the heights allowed.
* `VolumeConjecture.ModularityAux.FacetBound`: the bound on the lines, sides and segments.

## Main results

* `VolumeConjecture.Expansion.DilogData.abs_re_exponent_sub_le_tubeSlack`,
  `re_exponent_le_add_tilt`: the comparisons.
* `VolumeConjecture.ModularityAux.sum_ne_zero_of_levels`: the criterion.
-/

noncomputable section

open Complex MeasureTheory Metric Set Matrix
open Canon.QuantumDilog
open Canon.FiveTwo (strip isOpen_strip)
open VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.Expansion.DilogData

variable {n : ℕ} (D : DilogData n)

/-- The heights below `H` in every coordinate and below `Y` along every symbol. -/
def IsTube (Y : Fin D.numTerms → ℝ) (H : Fin n → ℝ) (y : Fin n → ℝ) : Prop :=
  (∀ i, |y i| ≤ H i) ∧ ∀ j, |(D.term j).dir y| ≤ Y j

/-- The constant between the exponent and `N` times the potential from the level `N₀` on, for
heights `IsTube Y H` and logarithmic bounds `L` of the sines of the arguments, at the imaginary
displacement `δ`. -/
def tubeSlack (N₀ : ℕ) (Y L : Fin D.numTerms → ℝ) (H δ : Fin n → ℝ) : ℝ :=
  ∑ j, |((D.term j).sign : ℝ)| * (π * Real.exp (π * Y j + L j) / (10 * N₀) +
      |((D.term j).shift).re| * (L j + 2 * π * Y j) + π * |(D.term j).dir δ|) +
    2 * π * (∑ i, D.phaseWeight i * |δ i| + ∑ i, |D.phaseSlope i| * H i)

/-- The constant between the exponent and `N` times the potential with the tilt of the phase
taken out, from the level `N₀` on, at the imaginary displacement `δ`. -/
def tiltSlack (N₀ : ℕ) (Y L : Fin D.numTerms → ℝ) (δ : Fin n → ℝ) : ℝ :=
  ∑ j, |((D.term j).sign : ℝ)| * (π * Real.exp (π * Y j + L j) / (10 * N₀) +
      |((D.term j).shift).re| * (L j + 2 * π * Y j) + π * |(D.term j).dir δ|) +
    2 * π * (∑ i, |D.phaseSlope i| * |δ i|) / N₀

/-- The arguments over `x`, and displaced at level `N`, are in the unit interval with the sines
bounded below by `exp (-L) / 2`. -/
def HasArgBounds (N : ℕ) (L : Fin D.numTerms → ℝ) (x : Fin n → ℝ) : Prop :=
  (∀ i, |x i| ≤ 1) ∧ ∀ j, (D.term j).realArg x ∈ Set.Ioo (0 : ℝ) 1 ∧
    (D.term j).realArg x + ((D.term j).shift).re / N ∈ Set.Ioo (0 : ℝ) 1 ∧
    Real.exp (-L j) ≤ 2 * Real.sin (π * (D.term j).realArg x) ∧
    Real.exp (-L j) ≤ 2 * Real.sin (π * ((D.term j).realArg x + ((D.term j).shift).re / N))

variable {D}

/-- The bounds from intervals of the arguments, at every later level. -/
theorem hasArgBounds_of_mem_Icc {N₀ N : ℕ} (h0 : 0 < N₀) (hN : N₀ ≤ N)
    {L lo hi : Fin D.numTerms → ℝ} {x : Fin n → ℝ} (hx : ∀ i, |x i| ≤ 1)
    (hmem : ∀ j, (D.term j).realArg x ∈ Set.Icc (lo j) (hi j))
    (hlo : ∀ j, 0 < lo j - |((D.term j).shift).re| / N₀)
    (hhi : ∀ j, hi j + |((D.term j).shift).re| / N₀ < 1)
    (hsl : ∀ j, Real.exp (-L j) ≤ 2 * Real.sin (π * (lo j - |((D.term j).shift).re| / N₀)))
    (hsh : ∀ j, Real.exp (-L j) ≤ 2 * Real.sin (π * (hi j + |((D.term j).shift).re| / N₀))) :
    D.HasArgBounds N L x := by
  refine ⟨hx, fun j => ?_⟩
  set s := ((D.term j).shift).re
  set a := lo j - |s| / N₀
  set b := hi j + |s| / N₀
  have hpos : 0 ≤ |s| / (N₀ : ℝ) := by positivity
  have hle : |s / N| ≤ |s| / (N₀ : ℝ) := by
    rw [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_left (abs_nonneg s) (Nat.cast_pos.2 h0) (Nat.cast_le.2 hN)
  have h1 : (D.term j).realArg x ∈ Set.Icc a b :=
    ⟨by linarith [(hmem j).1], by linarith [(hmem j).2]⟩
  have h2 : (D.term j).realArg x + s / N ∈ Set.Icc a b :=
    ⟨by linarith [(hmem j).1, (abs_le.1 hle).1], by linarith [(hmem j).2, (abs_le.1 hle).2]⟩
  have key : ∀ t ∈ Set.Icc a b, t ∈ Set.Ioo (0 : ℝ) 1 ∧ Real.exp (-L j) ≤ 2 * Real.sin (π * t) :=
    fun t ht => ⟨⟨(hlo j).trans_le ht.1, ht.2.trans_lt (hhi j)⟩, by
      have := le_sin_pi_of_mem (s := Real.exp (-L j) / 2) (hlo j).le (hhi j).le
        (by linarith [hsl j]) (by linarith [hsh j]) ht
      linarith⟩
  exact ⟨(key _ h1).1, (key _ h2).1, (key _ h1).2, (key _ h2).2⟩

/-- The exponent at `x + i (y + δ / N)` against `N` times the potential at `x + i y`. -/
theorem abs_re_exponent_sub_le_tubeSlack {N₀ N : ℕ} (h32 : 32 ≤ N₀) (hN : N₀ ≤ N)
    {Y L : Fin D.numTerms → ℝ} (hL : ∀ j, Real.log 2 ≤ L j) {H δ x y : Fin n → ℝ}
    (hx : D.HasArgBounds N L x) (hy : D.IsTube Y H fun i => y i + δ i / N) :
    |(D.exponent N (complexPoint x fun i => y i + δ i / N)).re -
        N * (D.potential (complexPoint x y)).re| ≤ D.tubeSlack N₀ Y L H δ := by
  have h0 : (0 : ℝ) < N₀ := Nat.cast_pos.2 (by omega)
  refine (D.abs_re_exponent_sub_le (h32.trans hN) hx.1 (fun j => (hx.2 j).1)
    (fun j => (hx.2 j).2.1) hy.2 hL (fun j => (hx.2 j).2.2.1) fun j => (hx.2 j).2.2.2).trans ?_
  refine add_le_add (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add ?_ le_rfl) le_rfl) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hy.1 i) (abs_nonneg _))) Real.two_pi_pos.le)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hN) (by norm_num))

/-- **The exponent below `N` times the potential and the tilt.** -/
theorem re_exponent_le_add_tilt {N₀ N : ℕ} (h32 : 32 ≤ N₀) (hN : N₀ ≤ N)
    {Y L : Fin D.numTerms → ℝ} (hL : ∀ j, Real.log 2 ≤ L j) {δ x y : Fin n → ℝ}
    (hx : D.HasArgBounds N L x) (hy : ∀ j, |(D.term j).dir fun i => y i + δ i / N| ≤ Y j) :
    (D.exponent N (complexPoint x fun i => y i + δ i / N)).re ≤
      N * (D.potential (complexPoint x y)).re + D.tilt x y δ + D.tiltSlack N₀ Y L δ := by
  have h0 : 0 < N₀ := by omega
  have h0' : (0 : ℝ) < N₀ := Nat.cast_pos.2 h0
  have h := (abs_le.1 (D.abs_re_exponent_sub_sub_tilt_le (h32.trans hN) (fun j => (hx.2 j).1)
    (fun j => (hx.2 j).2.1) hy hL (fun j => (hx.2 j).2.2.1) fun j => (hx.2 j).2.2.2)).2
  have ht := D.tilt_displaced_le h0 hN x y δ
  have hs : ∀ j, |((D.term j).sign : ℝ)| * (π * Real.exp (π * Y j + L j) / (10 * N) +
      |((D.term j).shift).re| * (L j + 2 * π * Y j) + π * |(D.term j).dir δ|) ≤
      |((D.term j).sign : ℝ)| * (π * Real.exp (π * Y j + L j) / (10 * N₀) +
      |((D.term j).shift).re| * (L j + 2 * π * Y j) + π * |(D.term j).dir δ|) := fun j =>
    mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left (div_le_div_of_nonneg_left
      (by positivity) (by positivity) (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hN)
        (by norm_num))) _) _) (abs_nonneg _)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hs j
  rw [tiltSlack]
  linarith

/-- The constant does not decrease when the displacement grows. -/
theorem tubeSlack_smul_le (N₀ : ℕ) (Y L : Fin D.numTerms → ℝ) (H δ : Fin n → ℝ) {r : ℝ}
    (hr : |r| ≤ 1) : D.tubeSlack N₀ Y L H (r • δ) ≤ D.tubeSlack N₀ Y L H δ := by
  have h : ∀ a : ℝ, |r * a| ≤ |a| := fun a => by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hr
  refine add_le_add (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ?_ ?_) le_rfl) Real.two_pi_pos.le)
  · rw [DilogTerm.dir_smul]; exact h _
  · exact h _
  · exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)

/-- The exponent at the saddle from bounds at that point. -/
theorem sub_tubeSlack_le_re_exponent {N₀ N : ℕ} (h32 : 32 ≤ N₀) (hN : N₀ ≤ N)
    {Y L : Fin D.numTerms → ℝ} (hL : ∀ j, Real.log 2 ≤ L j) {H x v : Fin n → ℝ} {ς : ℝ}
    (hx : D.HasArgBounds N L x) (hv : D.IsTube Y H v)
    (hς : ς ≤ (D.potential (complexPoint x v)).re) :
    N * ς - D.tubeSlack N₀ Y L H 0 ≤ (D.exponent N (complexPoint x v)).re := by
  have h := abs_re_exponent_sub_le_tubeSlack h32 hN hL (δ := 0) hx (y := v) (by simpa using hv)
  simp only [Pi.zero_apply, zero_div, add_zero] at h
  have h' := mul_le_mul_of_nonneg_left hς (Nat.cast_nonneg (α := ℝ) N)
  linarith [(abs_le.1 h).1]

/-- The exponent is holomorphic where all displaced arguments lie in the strip. -/
theorem differentiableOn_exponent {N : ℕ} (hN : 0 < N) :
    DifferentiableOn ℂ (D.exponent N)
      {z | ∀ j, (D.term j).arg z + (D.term j).shift / N ∈ strip} := by
  set U := {z : Fin n → ℂ | ∀ j, (D.term j).arg z + (D.term j).shift / N ∈ strip}
  have hq : DifferentiableOn ℂ (qdilog N) strip := Canon.FiveTwo.differentiableOn_qdilog hN
  exact ((DifferentiableOn.fun_sum fun j _ => ((hq.comp
    (((D.term j).differentiable_arg.add_const _).differentiableOn)
    fun z (hz : z ∈ U) => hz j).sub_const _).const_mul _).neg).add
      (Differentiable.differentiableOn (by unfold phase; fun_prop))

end VolumeConjecture.Expansion.DilogData

namespace VolumeConjecture.ModularityAux

variable {n : ℕ}

/-- A displacement in real and imaginary parts. -/
theorem complexPoint_add_div (x y : Fin n → ℝ) (η : Fin n → ℂ) (N : ℕ) :
    (complexPoint x y + fun i => η i / (N : ℂ)) =
      complexPoint (fun i => x i + (η i).re / N) fun i => y i + (η i).im / N := by
  funext i
  apply Complex.ext <;> simp [Complex.div_natCast_re, Complex.div_natCast_im]

/-- The level `ℓ` on the lines over a region `R` and, off the inner region `R'`, on the sides and
on the segments to the plane, carried to the exponent at the imaginary displacement `δ` with the
constant `C`, from the level `N₀` on. -/
structure FacetBound (D : DilogData n) (N₀ : ℕ) (x₀ v : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (R R' : Set (Fin n → ℝ)) (Yl ℓ : ℝ) (δ : Fin n → ℝ) (C : ℝ) : Prop where
  line : ∀ N : ℕ, N₀ ≤ N → ∀ x ∈ R, ∀ j y, |y| = Yl →
    (D.exponent N (complexPoint x fun i => (Pi.single j y : Fin n → ℝ) i + δ i / N)).re ≤
      N * (ℓ + 2 * π * Yl) + C
  side : ∀ N : ℕ, N₀ ≤ N → ∀ x ∈ R, x ∉ R' → ∀ j y, |y| ≤ Yl →
    (D.exponent N (complexPoint x fun i => (Pi.single j y : Fin n → ℝ) i + δ i / N)).re ≤
      N * (ℓ + 2 * π * |y|) + C
  segment : ∀ N : ℕ, N₀ ≤ N → ∀ x ∈ R, x ∉ R' → ∀ s ∈ Icc (0 : ℝ) 1,
    (D.exponent N (complexPoint x fun i =>
      (s • (v + A *ᵥ (x - x₀))) i + (1 - s) * δ i / N)).re ≤ N * ℓ + C

/-- **A q-Pochhammer sum does not vanish**: the terms are `c exp (exponent N (w + η / N))` at the
centres of the cubes inside `K` and at most `‖c‖ exp b₀` elsewhere; the level `ℓ` bounds the
exponent on the lines, sides and segments with the constant `C`, the potential is at most `ς - μ`
on the plane off `G`, and `N ς - C₀` is at most the real exponent at the saddle. -/
theorem sum_ne_zero_of_levels (D : DilogData n) {P : LatticeBudget} (hP : P.check n = true)
    (h32 : 32 ≤ P.level) {N : ℕ} (hN : P.level ≤ N) (η : Fin n → ℂ)
    {x₀ v : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {T : Finset (Fin n → ℤ)} {a : (Fin n → ℤ) → ℂ} {c : ℂ} {b₀ : ℝ}
    {K R R' G : Set (Fin n → ℝ)} {Y L : Fin D.numTerms → ℝ} {H : Fin n → ℝ} {Yl ℓ ς μ C C₀ : ℝ}
    (hT : (T.card : ℝ) ≤ (N : ℝ) ^ n) (hST : innerCells N K ⊆ T) (hc : c ≠ 0)
    (ha : ∀ k ∈ innerCells N K, a k = c *
      Complex.exp (D.exponent N (complexPoint (cellCenter N k) 0 + fun i => η i / (N : ℂ))))
    (hrest : ∀ k ∈ T, k ∉ innerCells N K → ‖a k‖ ≤ ‖c‖ * Real.exp b₀)
    (hK : K ⊆ Icc 0 1) (hvol : volume.real K ≤ P.volume)
    (hR : ∀ x ∈ K, (fun i => x i + (η i).re / N) ∈ R)
    (hedge : ∀ x ∈ K, (∃ y ∉ K, dist y x ≤ (N : ℝ)⁻¹) → (fun i => x i + (η i).re / N) ∉ R')
    (hargs : ∀ x ∈ R, D.HasArgBounds N L x) (hL : ∀ j, Real.log 2 ≤ L j)
    (hYl : 0 < Yl) (hYl' : Yl ≤ P.height) (hexp : 1 ≤ 6 * P.level * Yl)
    (htubePlane : ∀ x ∈ R, D.IsTube Y H (v + A *ᵥ (x - x₀)))
    (hfacets : FacetBound D P.level x₀ v A R R' Yl ℓ (fun i => (η i).im) C)
    (hflux : ∀ x ∈ R, ∀ s ∈ Icc (0 : ℝ) 1, ∀ j,
      ‖((1 + ((s : ℂ) * Complex.I) • A.map Complex.ofReal).adjugate *ᵥ
        fun i => Complex.I * (((v + A *ᵥ (x - x₀)) i - (η i).im / N : ℝ) : ℂ)) j‖ ≤ P.flux)
    (hfar : ∀ x ∈ R, (fun i => x i - (η i).re / N) ∉ G →
      (D.potential (complexPoint x (v + A *ᵥ (x - x₀)))).re ≤ ς - μ)
    (hsaddle : N * ς - C₀ ≤ (D.exponent N (complexPoint x₀ v)).re)
    (hG : G ⊆ ⋃ k ∈ innerCells N K, cell N k) (hGm : MeasurableSet G)
    (hdet : (P.det : ℝ) ≤ ‖(1 + Complex.I • A.map Complex.ofReal).det‖)
    (hI : (P.core : ℝ) * √(2 * π / N) ^ n ≤
      (∫ x in G, Complex.exp
        (D.exponent N (complexPoint (fun i => x i + (η i).re / N)
            (v + A *ᵥ (x - fun i => x₀ i - (η i).re / N))) -
          D.exponent N (complexPoint x₀ v))).re)
    (hb₀ : b₀ - (N * ς - C₀) ≤ P.outside.exponent N)
    (hslack : C + C₀ ≤ P.facets.slack)
    (hrate : (P.facets.rate : ℝ) ≤ ς - ℓ)
    (hslack₁ : D.tubeSlack P.level Y L H 0 + C₀ ≤ P.plane.slack)
    (hrate₁ : (P.plane.rate : ℝ) ≤ μ) :
    ∑ k ∈ T, a k ≠ 0 := by
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  set δ : Fin n → ℝ := fun i => (η i).im
  set C₁ := D.tubeSlack P.level Y L H 0
  set x₁ : Fin n → ℝ := fun i => x₀ i - (η i).re / N
  set v₁ : Fin n → ℝ := fun i => v i - δ i / N with hv₁
  set p : (Fin n → ℝ) → Fin n → ℝ := fun x i => x i + (η i).re / N
  set h : (Fin n → ℂ) → ℂ := fun w => D.exponent N (w + fun i => η i / (N : ℂ))
  set U : Set (Fin n → ℂ) := (fun w => w + fun i => η i / (N : ℂ)) ⁻¹'
    {z | ∀ j, (D.term j).arg z + (D.term j).shift / N ∈ strip}
  have hU : IsOpen U := by
    refine IsOpen.preimage (by fun_prop) ?_
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_strip.preimage
      ((D.term j).differentiable_arg.add_const _).continuous
  have hh : DifferentiableOn ℂ h U := (DilogData.differentiableOn_exponent hN0).comp
    (Differentiable.differentiableOn (by fun_prop)) fun w hw => hw
  have hmem : ∀ x ∈ K, ∀ y, complexPoint x y ∈ U := fun x hx y => by
    show ∀ j, (D.term j).arg (complexPoint x y + _) + _ ∈ strip
    intro j
    rw [complexPoint_add_div, DilogTerm.arg_complexPoint]
    have := ((hargs _ (hR x hx)).2 j).2.1
    simpa [strip, Complex.div_natCast_re] using this
  have hh' : ∀ x w : Fin n → ℝ, h (complexPoint x w) =
      D.exponent N (complexPoint (p x) fun i => w i + δ i / N) := fun x w => by
    simp only [h, p, δ, complexPoint_add_div]
  have hshift : ∀ x : Fin n → ℝ, x - x₁ = p x - x₀ := fun x => by
    funext i; simp [x₁, p]; ring
  have hplane : ∀ x : Fin n → ℝ, complexPoint x (v₁ + A *ᵥ (x - x₁)) + (fun i => η i / (N : ℂ)) =
      complexPoint (fun i => x i + (η i).re / N) (v + A *ᵥ (x - x₁)) := fun x => by
    rw [complexPoint_add_div]
    exact congrArg _ (funext fun i => by simp [v₁, δ]; ring)
  have hcell : ∀ k ∈ innerCells N K, cell N k ⊆ K := fun k hk =>
    cell_subset_of_mem_innerCells hk
  have hfacet : ∀ j x, IsOuterFacet N (innerCells N K) j x → p x ∈ R ∧ p x ∉ R' :=
    fun j x hx => by
      obtain ⟨hxK, hy⟩ := exists_notMem_of_isOuterFacet hN0 hK hx
      exact ⟨hR x hxK, hedge x hxK hy⟩
  -- the value at the saddle
  have hr : N * ς - C₀ ≤ (h (complexPoint x₁ v₁)).re := by
    refine hsaddle.trans_eq (congrArg (fun z => (D.exponent N z).re) ?_)
    rw [complexPoint_add_div]
    exact congrArg₂ _ (funext fun i => by simp [x₁]) (funext fun i => by simp [v₁, δ])
  have hI' : (P.core : ℝ) * √(2 * π / N) ^ n ≤ (∫ x in G, Complex.exp
      (h (complexPoint x (v₁ + A *ᵥ (x - x₁))) - h (complexPoint x₁ v₁))).re := by
    simp only [h, hplane]
    rw [show complexPoint x₁ v₁ + (fun i => η i / (N : ℂ)) = complexPoint x₀ v by
      rw [complexPoint_add_div]
      exact congrArg₂ _ (funext fun i => by simp [x₁]) (funext fun i => by simp [v₁, δ])]
    exact hI
  refine sum_ne_zero_of_plane (h := h) (Y := fun _ => Yl) (Ym := Yl) (b := N * ℓ + C) (b₀ := b₀)
    (b₁ := N * (ς - μ) + C₁) (L := P.flux) (x₀ := x₁) (v := v₁) (A := A) (G := G)
    (h₀ := h (complexPoint x₁ v₁)) (I := (P.core : ℝ) * √(2 * π / N) ^ n) hU hh hN0 (fun _ => hYl)
    (fun _ => le_rfl) (fun _ => ?_) hST hc ha hrest (fun k hk x hx _ _ _ => hmem x (hcell k hk hx) _)
    (fun k hk x hx _ _ => hmem x (hcell k hk hx) _) ?_ ?_ ?_ ?_ hG hGm hI' ?_ ?_
  · have h6 : (1 : ℝ) ≤ 2 * π * N * Yl := by
      refine hexp.trans ?_
      gcongr
      linarith [Real.pi_gt_three]
    calc Real.exp (-(2 * π * N * Yl)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  · intro k hk x hx j y hy
    rw [hh']
    linarith [hfacets.line N hN _ (hR x (hcell k hk hx)) j y hy]
  · intro j x hx y hy
    rw [hh']
    linarith [hfacets.side N hN _ (hfacet j x hx).1 (hfacet j x hx).2 j y hy]
  · intro j x hx s hs
    rw [hshift, hh', show (fun i => (s • (v₁ + A *ᵥ (p x - x₀))) i + δ i / N) =
      fun i => (s • (v + A *ᵥ (p x - x₀))) i + (1 - s) * δ i / N from
      funext fun i => by simp [v₁]; ring]
    exact hfacets.segment N hN _ (hfacet j x hx).1 (hfacet j x hx).2 s hs
  · intro j x hx s hs
    rw [hshift]
    convert hflux _ (hfacet j x hx).1 s hs j using 6 with i
    simp [v₁, δ]
    ring
  · intro k hk x hx hxG
    have hp : p x ∈ R := hR x (hcell k hk hx)
    rw [hshift, hh', show (fun i => (v₁ + A *ᵥ (p x - x₀)) i + δ i / N) = v + A *ᵥ (p x - x₀) from
      funext fun i => by simp [v₁]; ring]
    have := DilogData.abs_re_exponent_sub_le_tubeSlack (δ := 0) (y := v + A *ᵥ (p x - x₀)) h32 hN
      hL (hargs _ hp) (by simpa [Pi.add_def] using htubePlane _ hp)
    simp only [Pi.zero_apply, zero_div, add_zero] at this
    have h' := mul_le_mul_of_nonneg_left
      (hfar _ hp (by simpa [p] using hxG)) hN'.le
    linarith [(abs_le.1 this).2]
  · have hlog : ∀ t : DecayBound, (t.slack : ℝ) - t.rate * N ≤ t.exponent N := fun t => by
      have : 0 ≤ (t.order : ℝ) / 2 * Real.log N := mul_nonneg (by positivity)
        (Real.log_nonneg (Nat.one_le_cast.2 hN0))
      rw [DecayBound.exponent]
      linarith
    refine LatticeBudget.lt_of_check hP hN hT (Nat.cast_nonneg _)
      ((card_innerCells_le hN0 hK).trans (mul_le_mul_of_nonneg_left hvol (by positivity))) hYl'
      le_rfl hdet le_rfl ((by linarith : b₀ - (h (complexPoint x₁ v₁)).re ≤ _).trans hb₀) ?_ ?_
    · refine le_trans ?_ (hlog _)
      have := mul_le_mul_of_nonneg_left hrate hN'.le
      linarith
    · refine le_trans ?_ (hlog _)
      have := mul_le_mul_of_nonneg_left hrate₁ hN'.le
      linarith

end VolumeConjecture.ModularityAux

end
