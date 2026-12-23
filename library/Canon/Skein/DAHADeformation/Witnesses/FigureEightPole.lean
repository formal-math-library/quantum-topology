/-
The peripheral trace quotient of the figure-eight knot at its pole `(2, -2)`.
-/
import Canon.CharacterVariety.Character
import Canon.Topology.Knot.VolumeConjecture.Sanity

/-!
# Two values over one boundary character

On the characters of the figure-eight knot group a regular function `G` with
`(tr μ ^ 2 - 4) G = tr (μ ℓ) - tr (μ ℓ⁻¹)` takes the values `∓ 2 √-3` at the two parabolic
characters, although these restrict to one character of the boundary torus. So the quotient
`(tr μ ℓ - tr μ ℓ⁻¹) / (tr μ ^ 2 - 4)`, regular on the characters of the knot group, has no value
at that point of their image in the characters of the boundary torus.

In the normal form `μ = (M α; 0 M⁻¹)` of Riley the longitude `ℓ` is upper triangular and the
difference of its diagonal entries is `-(M - M⁻¹) (M + M⁻¹) (2 α - M² - 1 + M⁻²)`.

## Main results

* `CharacterVariety.FigureEightPole.longitude_diag_sub`: this factorisation.
* `CharacterVariety.FigureEightPole.exists_two_values`: the two values.
-/

open Complex Filter Topology
open scoped MatrixGroups

noncomputable section

namespace CharacterVariety.FigureEightPole

/-- The longitude in the normal form, after the common factor `M - M⁻¹` is taken out. -/
theorem longitude_diag_sub {M α : ℂ} (hM : M ≠ 0) (hR : rileyPoly M α = 0) :
    ((longitudeWord (normA M α hM) (normB M) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 -
        ((longitudeWord (normA M α hM) (normB M) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
      -((M - M⁻¹) * ((M + M⁻¹) * (2 * α - (M ^ 2 + 1 - M⁻¹ ^ 2)))) := by
  unfold rileyPoly at hR
  simp only [longitudeWord, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    coe_normA, coe_normB, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two]
  simp
  linear_combination (-M ^ 4 + M ^ 2 * α - 2 * M ^ 2 + M⁻¹ ^ 2 * α + 2 * M⁻¹ ^ 2 + 2 * α + 1) * hR +
    (2 * M ^ 4 * α + M ^ 3 * M⁻¹ * α + 2 * M ^ 3 * M⁻¹ - 2 * M ^ 2 * M⁻¹ ^ 2 * α -
      4 * M ^ 2 * α ^ 2 + M ^ 2 * α + 2 * M ^ 2 - M * M⁻¹ ^ 3 * α - M * M⁻¹ ^ 3 -
      M * M⁻¹ * α ^ 2 - M * M⁻¹ * α + 2 * M⁻¹ ^ 2 * α ^ 2 + M⁻¹ ^ 2 * α - M⁻¹ ^ 2 + 2 * α ^ 3 -
      α ^ 2 - α) * mul_inv_cancel₀ hM

/-- The two roots of Riley's polynomial for real `M` near `1`, told apart by `ε`. -/
def root (ε M : ℝ) : ℂ :=
  (((M ^ 2 + 1 - M⁻¹ ^ 2 : ℝ) : ℂ) +
    ε * I * Real.sqrt (4 * M ^ 2 - (M ^ 2 + 1 - M⁻¹ ^ 2) ^ 2)) / 2

/-- Both roots satisfy Riley's equation where the discriminant allows it. -/
theorem rileyPoly_root {ε M : ℝ} (hε : ε ^ 2 = 1)
    (h : 0 ≤ 4 * M ^ 2 - (M ^ 2 + 1 - M⁻¹ ^ 2) ^ 2) : rileyPoly (M : ℂ) (root ε M) = 0 := by
  set s := Real.sqrt (4 * M ^ 2 - (M ^ 2 + 1 - M⁻¹ ^ 2) ^ 2)
  have hs : (s : ℂ) ^ 2 = 4 * (M : ℂ) ^ 2 - ((M : ℂ) ^ 2 + 1 - (M : ℂ)⁻¹ ^ 2) ^ 2 := by
    exact_mod_cast Real.sq_sqrt h
  have he : (ε : ℂ) ^ 2 = 1 := by exact_mod_cast hε
  unfold rileyPoly root
  push_cast
  linear_combination (-(1 : ℂ) / 4) * hs + ((ε : ℂ) ^ 2 * (s : ℂ) ^ 2 / 4) * Complex.I_sq -
    (s : ℂ) ^ 2 / 4 * he

open scoped Classical in
/-- The representations of the normal form, continued trivially where it is undefined. -/
def rep (ε M : ℝ) : FigureEightGroup →* SL(2, ℂ) :=
  if h : (M : ℂ) ≠ 0 ∧ rileyPoly (M : ℂ) (root ε M) = 0 then
    PresentedGroup.toGroup (figureEightRel_of (normA_relation h.1 h.2))
  else 1

/-- The values of the family on the two generators. -/
theorem rep_spec {ε M : ℝ} (hM : (M : ℂ) ≠ 0) (hR : rileyPoly (M : ℂ) (root ε M) = 0) :
    rep ε M (PresentedGroup.of 0) = normA M (root ε M) hM ∧
      rep ε M (PresentedGroup.of 1) = normB M := by
  rw [rep, dif_pos ⟨hM, hR⟩]
  exact ⟨PresentedGroup.toGroup.of _, PresentedGroup.toGroup.of _⟩

/-- Near `M = 1` the normal form is defined. -/
theorem eventually_spec {ε : ℝ} (hε : ε ^ 2 = 1) :
    ∀ᶠ M in 𝓝 (1 : ℝ), ((M : ℝ) : ℂ) ≠ 0 ∧ rileyPoly (M : ℂ) (root ε M) = 0 := by
  have hc : ContinuousAt (fun M : ℝ => 4 * M ^ 2 - (M ^ 2 + 1 - M⁻¹ ^ 2) ^ 2) 1 := by
    fun_prop (disch := norm_num)
  have h1 := hc.eventually (lt_mem_nhds (a := 0) (by norm_num))
  have h2 : ∀ᶠ M in 𝓝 (1 : ℝ), M ≠ 0 := eventually_ne_nhds one_ne_zero
  filter_upwards [h1, h2] with M hd hM
  exact ⟨by exact_mod_cast hM, rileyPoly_root hε hd.le⟩

/-- The roots are continuous at `M = 1`. -/
theorem continuousAt_root (ε : ℝ) : ContinuousAt (root ε) 1 := by
  unfold root
  fun_prop (disch := norm_num)

/-- The family is continuous at `M = 1`, element by element. -/
theorem continuousAt_rep {ε : ℝ} (hε : ε ^ 2 = 1) (g : FigureEightGroup) :
    ContinuousAt (fun M : ℝ => (rep ε M g : Matrix (Fin 2) (Fin 2) ℂ)) 1 := by
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := figureEightRels))) := by
    rw [PresentedGroup.closure_range_of]
    trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · refine ContinuousAt.congr (f := fun M : ℝ =>
        (!![(M : ℂ), root ε M; 0, (M : ℂ)⁻¹] : Matrix (Fin 2) (Fin 2) ℂ)) ?_ ?_
      · refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
        have := continuousAt_root ε
        fin_cases i <;> fin_cases j <;> simp <;> fun_prop (disch := norm_num)
      · filter_upwards [eventually_spec hε] with M h
        exact (congrArg Subtype.val (rep_spec h.1 h.2).1).symm
    · refine ContinuousAt.congr (f := fun M : ℝ =>
        (!![0, -1; 1, (M : ℂ) + (M : ℂ)⁻¹] : Matrix (Fin 2) (Fin 2) ℂ)) ?_ ?_
      · refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
        fin_cases i <;> fin_cases j <;> simp <;> fun_prop (disch := norm_num)
      · filter_upwards [eventually_spec hε] with M h
        exact (congrArg Subtype.val (rep_spec h.1 h.2).2).symm
  | one => simpa using continuousAt_const
  | mul x y _ _ hx hy =>
    simp only [map_mul, Matrix.SpecialLinearGroup.coe_mul]
    exact hx.mul hy
  | inv x _ hx =>
    simp only [map_inv, Matrix.SpecialLinearGroup.coe_inv]
    exact (continuous_id.matrix_adjugate).continuousAt.comp hx

/-- A regular function of the characters varies continuously along the family. -/
theorem continuousAt_regular {ε : ℝ} (hε : ε ^ 2 = 1)
    {G : characterSet FigureEightGroup → ℂ}
    (hG : G ∈ characterCoordinateRing FigureEightGroup) :
    ContinuousAt (fun M : ℝ => G (characterMapB (rep ε M))) 1 := by
  induction hG using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨g, rfl⟩ := hf
    exact (continuous_id.matrix_trace).continuousAt.comp (continuousAt_rep hε g)
  | algebraMap c => exact continuousAt_const
  | add f f' _ _ hf hf' => exact hf.add hf'
  | mul f f' _ _ hf hf' => exact hf.mul hf'

/-- The diagonal of a power of an upper triangular element of `SL₂(ℂ)`. -/
theorem zpow_upper {U : SL(2, ℂ)} {u : ℂ} (h10 : (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0)
    (h00 : (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = u) (n : ℤ) :
    ((U ^ n : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 ∧
      ((U ^ n : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = u ^ n ∧
      ((U ^ n : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = u ^ (-n) := by
  have hdet : u * (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
    have := U.2
    rwa [Matrix.det_fin_two, h10, h00, mul_zero, sub_zero] at this
  have hu : u ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have h11 : (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = u⁻¹ := (inv_eq_of_mul_eq_one_right hdet).symm
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, b, c⟩ := ih
    simp only [zpow_add_one, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      h10, h00, h11, a, b, c, mul_zero, zero_mul, add_zero, zero_add, true_and]
    exact ⟨(zpow_add_one₀ hu _).symm, by rw [neg_add, zpow_add₀ hu, zpow_neg_one]⟩
  | pred k ih =>
    obtain ⟨a, b, c⟩ := ih
    simp only [zpow_sub_one, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one, h10, h00, h11, a, b, c, neg_zero, mul_zero, zero_mul, add_zero,
      zero_add, true_and]
    exact ⟨(zpow_sub_one₀ hu _).symm, by rw [neg_sub', zpow_sub₀ hu, zpow_neg_one, div_inv_eq_mul]⟩

/-- The longitude in the family. -/
theorem rep_longitude {ε M : ℝ} (hM : (M : ℂ) ≠ 0) (hR : rileyPoly (M : ℂ) (root ε M) = 0) :
    rep ε M figureEightLongitude = longitudeWord (normA M (root ε M) hM) (normB M) := by
  rw [map_figureEightLongitude, (rep_spec hM hR).1, (rep_spec hM hR).2]

/-- The trace of a product of powers of upper triangular elements. -/
theorem trace_zpow_mul_zpow {U V : SL(2, ℂ)} {u v : ℂ}
    (hU10 : (U : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0) (hU : (U : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = u)
    (hV10 : (V : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0) (hV : (V : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = v)
    (a b : ℤ) : Matrix.trace (U ^ a * V ^ b).1 = u ^ a * v ^ b + u ^ (-a) * v ^ (-b) := by
  obtain ⟨a1, a2, a3⟩ := zpow_upper hU10 hU a
  obtain ⟨b1, b2, b3⟩ := zpow_upper hV10 hV b
  simp [Matrix.trace_fin_two, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two, a1, a2, a3, b1, b2, b3]

/-- At `M = 1` the longitude has eigenvalue `-1`. -/
theorem lamFn_one {α : ℂ} (hR : rileyPoly 1 α = 0) : lamFn 1 α = -1 := by
  unfold rileyPoly at hR
  simp only [inv_one, one_pow] at hR
  unfold lamFn
  simp only [inv_one, one_pow, mul_one, one_mul]
  linear_combination (4 * α + 2) * hR

/-- Boundary traces at the parabolic point: both branches give `2 (-1) ^ b`. -/
theorem trace_boundary_one {ε : ℝ} (hε : ε ^ 2 = 1) (a b : ℤ) :
    traceFunction (figureEightMeridian ^ a * figureEightLongitude ^ b)
      (characterMapB (rep ε 1)) = (-1) ^ b + (-1) ^ (-b) := by
  obtain ⟨hM, hR⟩ := (eventually_spec hε).self_of_nhds
  have h0 : ((rep ε 1 figureEightMeridian : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![((1 : ℝ) : ℂ), root ε 1; 0, ((1 : ℝ) : ℂ)⁻¹] :=
    congrArg Subtype.val (rep_spec hM hR).1
  have hl := rep_longitude hM hR
  have hl10 := longitudeWord_norm_one_zero hM hR
  have hl00 := longitudeWord_norm (α := root ε 1) hM
  rw [← hl] at hl10 hl00
  have hlam : lamFn ((1 : ℝ) : ℂ) (root ε 1) = -1 := by
    rw [Complex.ofReal_one] at hR ⊢
    exact lamFn_one hR
  show Matrix.trace (rep ε 1 (_ * _)).1 = _
  rw [map_mul, map_zpow, map_zpow,
    trace_zpow_mul_zpow (u := 1) (v := -1) (by rw [h0]; rfl)
      (by rw [h0]; exact Complex.ofReal_one) hl10 (hl00.trans hlam)]
  simp

/-- The value of a regular quotient at the parabolic point of a branch. -/
theorem value_one {ε : ℝ} (hε : ε ^ 2 = 1) {G : characterSet FigureEightGroup → ℂ}
    (hG : G ∈ characterCoordinateRing FigureEightGroup)
    (heq : ∀ χ, (traceFunction figureEightMeridian χ ^ 2 - 4) * G χ =
      traceFunction (figureEightMeridian * figureEightLongitude) χ -
        traceFunction (figureEightMeridian * figureEightLongitude⁻¹) χ) :
    G (characterMapB (rep ε 1)) = -2 * (2 * root ε 1 - 1) := by
  let P : ℝ → ℂ := fun M =>
    -(((M : ℂ) + (M : ℂ)⁻¹) * (2 * root ε M - ((M : ℂ) ^ 2 + 1 - (M : ℂ)⁻¹ ^ 2)))
  have hP : ContinuousAt P 1 := by
    have := continuousAt_root ε
    fun_prop (disch := norm_num)
  have key : (fun M : ℝ => G (characterMapB (rep ε M))) =ᶠ[𝓝[>] 1] P := by
    filter_upwards [(eventually_spec hε).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with M h hM1
    obtain ⟨hM, hR⟩ := h
    have hne : (M : ℂ) - (M : ℂ)⁻¹ ≠ 0 := by
      intro e
      field_simp at e
      have e'' : (M : ℂ) ^ 2 - 1 = 0 := by simpa using e
      have e' : M ^ 2 - 1 = 0 := by exact_mod_cast e''
      nlinarith [Set.mem_Ioi.1 hM1]
    have hd := longitude_diag_sub hM hR
    have h10 := longitudeWord_norm_one_zero hM hR
    have h := heq (characterMapB (rep ε M))
    simp only [traceFunction, characterMapB, character, map_mul, map_inv, rep_longitude hM hR,
      figureEightMeridian, (rep_spec hM hR).1] at h
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, coe_normA,
      Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, h10] at h
    rw [show G (characterMapB (rep ε M)) = G ⟨character (rep ε M), Set.mem_range_self _⟩ from rfl]
    refine mul_left_cancel₀ (mul_ne_zero hne hne) ?_
    linear_combination h + ((M : ℂ) - (M : ℂ)⁻¹) * hd +
      (-4 * G ⟨character (rep ε M), Set.mem_range_self _⟩) * mul_inv_cancel₀ hM
  have := tendsto_nhds_unique (((continuousAt_regular hε hG).tendsto.mono_left
    nhdsWithin_le_nhds).congr' key) (hP.tendsto.mono_left nhdsWithin_le_nhds)
  rw [this]
  simp only [P, Complex.ofReal_one, inv_one, one_pow]
  ring

/-- **Two values at one boundary character.** Two characters of the figure-eight group agree on
the whole peripheral subgroup, and every regular quotient takes different values at them. -/
theorem exists_two_values :
    ∃ χ χ' : characterSet FigureEightGroup,
      (∀ a b : ℤ, traceFunction (figureEightMeridian ^ a * figureEightLongitude ^ b) χ =
        traceFunction (figureEightMeridian ^ a * figureEightLongitude ^ b) χ') ∧
      ∀ G ∈ characterCoordinateRing FigureEightGroup,
        (∀ ψ, (traceFunction figureEightMeridian ψ ^ 2 - 4) * G ψ =
          traceFunction (figureEightMeridian * figureEightLongitude) ψ -
            traceFunction (figureEightMeridian * figureEightLongitude⁻¹) ψ) →
        G χ ≠ G χ' := by
  refine ⟨characterMapB (rep 1 1), characterMapB (rep (-1) 1), fun a b => ?_, fun G hG h e => ?_⟩
  · rw [trace_boundary_one (by norm_num), trace_boundary_one (by norm_num)]
  · rw [value_one (by norm_num) hG h, value_one (by norm_num) hG h] at e
    have e' := congrArg Complex.im e
    simp [root] at e'
    have h3 : 0 < Real.sqrt (4 - 1) := Real.sqrt_pos.2 (by norm_num)
    linarith

end CharacterVariety.FigureEightPole

end
