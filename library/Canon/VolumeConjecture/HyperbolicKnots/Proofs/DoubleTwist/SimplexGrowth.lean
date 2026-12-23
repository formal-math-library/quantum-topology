import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.SimplexFlip
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.SimplexHeight
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.SimplexSaddle

/-!
# The growth of the sum over the simplex of a double twist knot

The sum of the mixed derivatives of the terms over the lattice points of the simplex is a
combination of four integrals.  The symmetries of the simplex carry the saddle of one of them to the
others, and the four contributions are equal.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.exists_flip_saddle`: the saddles of the four integrals.
* `KashaevVolumeConjecture.DoubleTwist.tendsto_sum_simplexTerm`: the growth of the sum.
-/

noncomputable section

open Complex Filter Topology MeasureTheory
open VolumeConjecture.Expansion
open WRT.FigureEightAsymptotics (lobDeriv)
open scoped Real Matrix

namespace KashaevVolumeConjecture.DoubleTwist

open LatticeSaddle

variable {k l : ℤ} {σ τ η ρ c : ℝ} {z : Fin 3 → ℂ} {y x₀ : Fin 3 → ℝ}

/-- The points over a part of the simplex. -/
def simplexPart (η : ℝ) : Set (Fin 3 → ℂ) := {z | ∀ i, η < (corner z i).re}

/-- The part of the simplex away from its boundary is open. -/
theorem isOpen_simplexPart (η : ℝ) : IsOpen (simplexPart η) := by
  simp only [simplexPart, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (continuous_re.comp (differentiable_corner i).continuous)

/-- The symmetries permute the corners of the real points. -/
theorem exists_realCorner_flip (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    ∃ e : Equiv.Perm (Fin 4), ∀ x i,
      realCorner (flipMatrix σ τ *ᵥ x + flipVector σ τ) i = realCorner x (e i) := by
  obtain ⟨e, he, -⟩ := exists_corner_flip hσ hτ
  refine ⟨e, fun x i => ofReal_injective ?_⟩
  rw [← corner_complexPoint_zero, ← corner_complexPoint_zero, ← he, flip, affineMap_complexPoint,
    Matrix.mulVec_zero]

/-- The flips map the shrunk simplex to itself. -/
theorem preimage_shrunkSimplex (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (η : ℝ) :
    (fun x => flipMatrix σ τ *ᵥ x + flipVector σ τ) ⁻¹' shrunkSimplex η = shrunkSimplex η := by
  obtain ⟨e, he⟩ := exists_realCorner_flip hσ hτ
  ext x
  simp only [shrunkSimplex, Set.mem_preimage, Set.mem_ofPred_eq, he]
  exact e.forall_congr_left.trans (by simp)

/-- The flips map the part with large values to itself. -/
theorem preimage_highPart (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    (fun x => flipMatrix σ τ *ᵥ x + flipVector σ τ) ⁻¹' highPart = highPart := by
  obtain ⟨e, he⟩ := exists_realCorner_flip hσ hτ
  ext x
  simp only [highPart, Set.mem_preimage, Set.mem_ofPred_eq, he,
    Equiv.sum_comp e fun i => Hyperbolic.lobachevsky (π * realCorner x i)]
  exact and_congr_left fun _ => e.forall_congr_left.trans (by simp)

/-- At a critical point the products of the sines of the first and of the last two angles agree. -/
theorem sin_mul_sin_eq (hz : z ∈ simplexDomain)
    (h : fderiv ℂ (linePotential (simplexPotential k l) σ τ) z = 0) :
    sin (π * corner z 0) * sin (π * corner z 1) = sin (π * corner z 2) * sin (π * corner z 3) := by
  have hd : DifferentiableAt ℂ (linePotential (simplexPotential k l) σ τ) z := by
    unfold linePotential
    exact ((differentiableOn_simplexPotential k l).differentiableAt
      (isOpen_simplexDomain.mem_nhds hz)).fun_sub (by fun_prop)
  have h1 : lineDeriv ℂ (linePotential (simplexPotential k l) σ τ) z ![0, 0, 1] = 0 := by
    rw [hd.lineDeriv_eq_fderiv, h, zero_apply]
  have h2 : HasDerivAt (fun t : ℂ => linePotential (simplexPotential k l) σ τ (z + t • ![0, 0, 1]))
      _ 0 := ((hasDerivAt_simplexPotential (k := k) (l := l) hz ![0, 0, 1]).sub_const
        (2 * π * I * (σ * z 0 + τ * z 1))).congr_of_eventuallyEq
          (.of_forall fun t => by simp [linePotential])
  rw [lineDeriv, h2.deriv] at h1
  have h3 : ∀ i, cexp (-lobDeriv (π * corner z i) / 2) = 2 * sin (π * corner z i) := fun i => by
    obtain ⟨h4, h5⟩ := pi_mul_corner_mem hz i
    rw [WRT.FigureEightAsymptotics.lobDeriv_eq h4 h5, neg_mul, neg_neg, mul_div_cancel_left₀ _
      two_ne_zero, exp_log (mul_ne_zero two_ne_zero (sin_pi_mul_corner_ne_zero hz i))]
  have h4 : cexp (-lobDeriv (π * corner z 0) / 2) * cexp (-lobDeriv (π * corner z 1) / 2) =
      cexp (-lobDeriv (π * corner z 2) / 2) * cexp (-lobDeriv (π * corner z 3) / 2) := by
    rw [← exp_add, ← exp_add]
    congr 1
    simp [Fin.sum_univ_four] at h1
    linear_combination -h1 / 2
  simp only [h3] at h4
  linear_combination h4 / 4

/-- The symmetries carry the saddle to the other three lines, with the same value and the same
contribution. -/
theorem exists_flip_saddle
    (h : IsSaddleAbove (linePotential (simplexPotential k l) 1 1) (simplexPart η) (shrunkSimplex ρ)
      highPart 0 y x₀ c) (hη : 0 ≤ η) (h0 : y 0 < 0) (h1 : y 1 < 0)
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) :
    ∃ y' x' c', IsSaddleAbove (linePotential (simplexPotential k l) σ τ) (simplexPart η)
        (shrunkSimplex ρ) highPart 0 y' x' c' ∧
      σ * y' 0 < 0 ∧ τ * y' 1 < 0 ∧
      (∀ N : ℕ, cexp (N * linePotential (simplexPotential k l) σ τ (complexPoint x' y')) =
        cexp (N * linePotential (simplexPotential k l) 1 1 (complexPoint x₀ y))) ∧
      σ * τ * lineContribution (simplexPotential k l) simplexLimit σ τ (complexPoint x' y') =
        lineContribution (simplexPotential k l) simplexLimit 1 1 (complexPoint x₀ y) := by
  have hP := flipMatrix_mul_self hσ hτ
  set P := flipMatrix σ τ with hPdef
  set b := flipVector σ τ with hbdef
  obtain ⟨c', h2⟩ := h.exists_comp P b hP
  replace h2 := h2.add_const (π * I * (2 - σ - τ))
  have h3 : (fun z => linePotential (simplexPotential k l) 1 1 (affineMap P b z) +
      π * I * (2 - σ - τ)) = linePotential (simplexPotential k l) σ τ :=
    funext fun z => (linePotential_flip k l hσ hτ).symm
  have hU : affineMap P b ⁻¹' simplexPart η = simplexPart η :=
    Set.ext fun z => forall_corner_flip (p := fun w => η < w.re) hσ hτ
  have hp : affineMap P b (complexPoint (P *ᵥ (x₀ - b)) (P *ᵥ y)) = complexPoint x₀ y := by
    rw [affineMap_complexPoint, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hP, Matrix.one_mulVec,
      Matrix.one_mulVec, sub_add_cancel]
  rw [h3, hU, preimage_shrunkSimplex hσ hτ, preimage_highPart hσ hτ, Matrix.mulVec_zero] at h2
  refine ⟨P *ᵥ y, P *ᵥ (x₀ - b), c', h2, ?_, ?_, fun N => ?_, ?_⟩
  · have h4 : (P *ᵥ y) 0 = σ * y 0 := by simp [hPdef, flipMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    rw [h4, ← mul_assoc]
    rcases hσ with rfl | rfl <;> simpa
  · have h4 : (P *ᵥ y) 1 = τ * y 1 := by simp [hPdef, flipMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
    rw [h4, ← mul_assoc]
    rcases hτ with rfl | rfl <;> simpa
  · rw [linePotential_flip k l hσ hτ, flip, ← hPdef, ← hbdef, hp, mul_add, exp_add, mul_eq_left₀
      (exp_ne_zero _), exp_eq_one_iff]
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
    · exact ⟨0, by push_cast; ring⟩
    · exact ⟨N, by push_cast; ring⟩
    · exact ⟨N, by push_cast; ring⟩
    · exact ⟨2 * N, by push_cast; ring⟩
  · have h4 := simplexLimit_flip hσ hτ (sin_mul_sin_eq (fun i => hη.trans_lt (h2.saddle_mem i))
      h2.fderiv_eq_zero)
    rw [flip, ← hPdef, ← hbdef, hp] at h4
    rw [lineContribution, lineContribution, ← mul_assoc, ← h4, ← h3, ← hp]
    simp only [saddleForm_add_const]
    rw [integral_saddleForm_comp P b hP]

/-- **The growth of the sum over the simplex**: the saddle above the part with a large rate
determines the growth of the sum over the cubes in a shrunk simplex. -/
theorem tendsto_sum_simplexTerm {S : ℕ → Finset (Fin 3 → ℤ)} (hη : 0 < η)
    (h : IsSaddleAbove (fun z => simplexPotential k l z - 2 * π * I * (z 0 + z 1)) simplexDomain
      (shrunkSimplex η) highPart 0 y x₀ c) (h0 : y 0 < 0) (h1 : y 1 < 0)
    (hV : 0 < (simplexPotential k l (complexPoint x₀ y) -
      2 * π * I * (complexPoint x₀ y 0 + complexPoint x₀ y 1)).re)
    (hS : ∀ᶠ N in atTop, ∀ κ, (κ ∈ S N → cell N κ ⊆ shrunkSimplex η) ∧
      ((cell N κ ∩ highPart).Nonempty → κ ∈ S N)) :
    ∃ C ≠ 0, Tendsto (fun N : ℕ => ((√N ^ 3 : ℝ) : ℂ) *
        (∑ κ ∈ S N, mixedDeriv (simplexTerm N k l) (complexPoint (cellCenter N κ) 0)) /
        (N ^ 5 * cexp (N * (simplexPotential k l (complexPoint x₀ y) -
          2 * π * I * (complexPoint x₀ y 0 + complexPoint x₀ y 1))))) atTop (𝓝 C) := by
  have hpart : ∀ x ∈ shrunkSimplex η, ∀ y, complexPoint x y ∈ simplexPart (η / 2) :=
    fun x hx y i => by
      rw [corner_complexPoint]
      simpa using (half_lt_self hη).trans_le (hx i)
  have hsub : simplexPart (η / 2) ⊆ simplexDomain := fun z hz i => (half_pos hη).trans (hz i)
  have e1 : (fun z => simplexPotential k l z - 2 * π * I * (z 0 + z 1)) =
      linePotential (simplexPotential k l) 1 1 := by
    funext z
    simp [linePotential]
  have e2 : simplexPotential k l (complexPoint x₀ y) -
      2 * π * I * (complexPoint x₀ y 0 + complexPoint x₀ y 1) =
        linePotential (simplexPotential k l) 1 1 (complexPoint x₀ y) := congrFun e1 _
  rw [e1] at h
  replace h : IsSaddleAbove (linePotential (simplexPotential k l) 1 1) (simplexPart (η / 2))
      (shrunkSimplex η) highPart 0 y x₀ c := { h with
        isOpen := isOpen_simplexPart _
        differentiableOn := h.differentiableOn.mono hsub
        base_mem := fun x hx => hpart x hx _
        mem := fun x hx s _ => hpart x (h.subset hx) _ }
  rw [e2] at hV ⊢
  have hsign : ∀ σ ∈ ({1, -1} : Finset ℝ), σ = 1 ∨ σ = -1 := fun σ hσ => by simpa using hσ
  have hflip := fun σ (hσ : σ ∈ ({1, -1} : Finset ℝ)) τ (hτ : τ ∈ ({1, -1} : Finset ℝ)) =>
    exists_flip_saddle h (half_pos hη).le h0 h1 (hsign σ hσ) (hsign τ hτ)
  choose! y' x' c' hf1 hf2 hf3 hf4 hf5 using hflip
  obtain ⟨T, hT, hTlt⟩ := exists_re_simplexPotential_lt k l hV
  have hpos : ∀ x ∈ shrunkSimplex η, ∀ i, 0 < realCorner x i := fun x hx i => hη.trans_le (hx i)
  have h2 := tendsto_sum_mixedDeriv (F := fun N => simplexTerm N k l) (A := simplexLimit) (S := S)
    (V := linePotential (simplexPotential k l) 1 1 (complexPoint x₀ y)) (T := T)
    (isOpen_simplexPart _) ((differentiableOn_simplexPotential k l).continuousOn.mono hsub) ?_
    ((tendstoLocallyUniformlyOn_simplexTerm k l).mono hsub) h.isCompact_base
    (fun σ hσ τ hτ => ⟨hf1 σ hσ τ hτ, hf2 σ hσ τ hτ, hf3 σ hσ τ hτ, hf4 σ hσ τ hτ⟩) hS hT
    (fun x hx t _ => hpart x hx _) (fun x hx hxD t _ => ?_)
    (fun x hx t ht => hTlt x (hpos x hx) t ht)
  · have hsum : ∑ σ ∈ ({1, -1} : Finset ℝ), ∑ τ ∈ ({1, -1} : Finset ℝ), (σ : ℂ) * τ *
        lineContribution (simplexPotential k l) simplexLimit σ τ
          (complexPoint (x' σ τ) (y' σ τ)) =
        4 * lineContribution (simplexPotential k l) simplexLimit 1 1 (complexPoint x₀ y) := by
      rw [Finset.sum_congr rfl fun σ hσ => Finset.sum_congr rfl fun τ hτ => hf5 σ hσ τ hτ]
      have : ({1, -1} : Finset ℝ).card = 2 := by
        rw [Finset.card_pair]
        norm_num
      simp only [Finset.sum_const, this]
      ring
    rw [hsum] at h2
    refine ⟨_, ?_, (h2.const_mul (-4 * (π : ℂ) ^ 2)).congr fun N => ?_⟩
    · have h3 := h.integral_ne_zero ((StableMappingClass.Moduli.differentiableOn_fderiv h.isOpen
        h.differentiableOn).differentiableAt (h.isOpen.mem_nhds h.saddle_mem))
      have h4 : ∀ i, y i < 0 → sin (2 * π * complexPoint x₀ y i) ≠ 0 := fun i hi hs => by
        obtain ⟨m, hm⟩ := sin_eq_zero_iff.1 hs
        have := congrArg im hm
        simp [complexPoint_apply, hi.ne, Real.pi_ne_zero] at this
      have h5 := fun i => sin_pi_mul_corner_ne_zero (hsub h.saddle_mem) i
      exact mul_ne_zero (by simp) (mul_ne_zero (by norm_num) (mul_ne_zero (div_ne_zero
        (mul_ne_zero (h4 0 h0) (h4 1 h1)) (mul_ne_zero (by norm_num)
          (mul_ne_zero (h5 0) (h5 1)))) h3))
    · rw [show (2 * π * I * N ^ 2) ^ 2 * (N : ℂ) = -4 * π ^ 2 * N ^ 5 by
        rw [mul_pow, mul_pow, I_sq]; ring, mul_assoc (-4 * (π : ℂ) ^ 2), mul_div_assoc',
        mul_div_mul_left _ _ (by simp)]
  · have h3 : ∀ᶠ N : ℕ in atTop, 1 ≤ 2 * (η / 2) * N :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).eventually_ge_atTop 1
    exact h3.mono fun N hN => differentiableOn_simplexTerm hN
  · refine (re_simplexPotential_le k l (hpos x hx) t).trans_lt ?_
    have h3 := h.re_lt_of_notMem x hx hxD
    have h4 : (linePotential (simplexPotential k l) 1 1 (complexPoint x 0)).re =
        (simplexPotential k l (complexPoint x 0)).re := by
      simp [linePotential, complexPoint_apply]
    rwa [h4] at h3

end KashaevVolumeConjecture.DoubleTwist

end
