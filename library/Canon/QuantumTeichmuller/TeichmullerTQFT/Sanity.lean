import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Gauge
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Moves
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Uniqueness
import Canon.QuantumTeichmuller.OrderedTriangulation.Sanity
import Canon.QuantumTeichmuller.PartitionFunction.Sanity
import Canon.QuantumTeichmuller.TeichmullerTQFT

/-!
# Tests of the Teichmüller TQFT

The phase of the level, the value `F_ℏ` of a leveled tetrahedron by the formula of Andersen and
Kashaev for every `ℏ > 0` and that of the leveled H-triangulation of the trefoil in closed form,
the values of a Teichmüller TQFT on a tetrahedron and on the opposite
tetrahedron, the failure of the zero assignment and of every assignment outside the parameters of
`ℏ > 0`, and for `ℏ = 1/4`, `b = 1` the existence of one and its values on every admissible
triangulation, which use the union and the gluing clauses and characterise it.
-/

noncomputable section

open Filter Topology MeasureTheory
open scoped SchwartzMap ComplexConjugate

namespace QuantumTeichmuller

open OrderedTriangulation

variable {X : OrderedTriangulation}

/-- The level `0` gives the partition function, a shift of the level by `4ℏ` a change of sign and
one by `8ℏ` nothing, where `ℏ = (b + b⁻¹) ^ (-2)`. -/
theorem leveledPartitionFunction_values {ħ : ℝ} (hħ : ħ ≠ 0) {b : ℂ}
    (hb : ((b + b⁻¹) ^ 2)⁻¹ = (ħ : ℂ)) (α : X.Shape) (ℓ : ℝ)
    (φ : (X.BoundaryFace → ℝ) → ℂ) :
    leveledPartitionFunction b α 0 φ = α.partitionFunction b φ ∧
      leveledPartitionFunction b α (ℓ + 4 * ħ) φ = -leveledPartitionFunction b α ℓ φ ∧
      leveledPartitionFunction b α (ℓ + 8 * ħ) φ = leveledPartitionFunction b α ℓ φ := by
  have hz : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hħ
  have hQ : (b + b⁻¹) ^ 2 = (ħ : ℂ)⁻¹ := by rw [← hb, inv_inv]
  have e : ∀ k : ℕ,
      Complex.exp (Real.pi * Complex.I * ((ℓ + 4 * k * ħ : ℝ) : ℂ) * (b + b⁻¹) ^ 2 / 4) =
      (-1) ^ k * Complex.exp (Real.pi * Complex.I * ℓ * (b + b⁻¹) ^ 2 / 4) := fun k => by
    rw [← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul, ← Complex.exp_add, hQ]
    congr 1
    push_cast
    field_simp
    ring
  refine ⟨by simp [leveledPartitionFunction], ?_, ?_⟩
  · have := e 1
    simp only [Nat.cast_one, mul_one, pow_one] at this
    rw [leveledPartitionFunction, this, leveledPartitionFunction]
    ring
  · have := e 2
    rw [show (ℓ + 4 * ((2 : ℕ) : ℝ) * ħ) = ℓ + 8 * ħ by norm_num] at this
    rw [leveledPartitionFunction, this, leveledPartitionFunction]
    ring

/-- On the domain, `ℏ > 0` with `0 < re b`, the parameter has `b + b⁻¹ = ℏ ^ (-1/2)` and the phase
of the level has modulus one. -/
theorem leveledPartitionFunction_norm {ħ : ℝ} (hħ : 0 < ħ) {b : ℂ} (hb0 : 0 < b.re)
    (hb : ((b + b⁻¹) ^ 2)⁻¹ = (ħ : ℂ)) (α : X.Shape) (ℓ : ℝ)
    (φ : (X.BoundaryFace → ℝ) → ℂ) :
    b + b⁻¹ = (((Real.sqrt ħ)⁻¹ : ℝ) : ℂ) ∧
      ‖leveledPartitionFunction b α ℓ φ‖ = ‖α.partitionFunction b φ‖ := by
  have hre : 0 < (b + b⁻¹).re := by
    rw [Complex.add_re]
    exact add_pos hb0 (AndersenKashaev.inv_re_pos hb0)
  have hsq : (b + b⁻¹) ^ 2 = (((Real.sqrt ħ)⁻¹ : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt hħ.le, Complex.ofReal_inv, ← hb, inv_inv]
  have hQ : b + b⁻¹ = (((Real.sqrt ħ)⁻¹ : ℝ) : ℂ) := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with h | h
    · exact h
    · exfalso
      rw [h, Complex.neg_re, Complex.ofReal_re] at hre
      have : 0 < (Real.sqrt ħ)⁻¹ := by positivity
      linarith
  refine ⟨hQ, ?_⟩
  rw [leveledPartitionFunction, norm_mul,
    show (Real.pi * Complex.I * ℓ * (b + b⁻¹) ^ 2 / 4 : ℂ) =
      ((Real.pi * ℓ * ((Real.sqrt ħ)⁻¹) ^ 2 / 4 : ℝ) : ℂ) * Complex.I by
        rw [hQ]; push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- For every `ℏ > 0` the value on a positive tetrahedron of level `ℓ` is the kernel
`exp (iπℓ/(4ℏ)) δ(x₀ + x₂ - x₁) exp (2πi (x₃ - x₂)(x₀ + α₃/(2i√ℏ)) + πi φ_T/(4ℏ)) /
Φ_b(x₃ - x₂ + (1 - α₁)/(2i√ℏ))`, where `π α₁`, `π α₃` are the angles at `23`, `12` and
`φ_T = α₁ α₃ + (α₁ - α₃)/3 - (2ℏ + 1)/6`. -/
theorem leveledPartitionFunction_tetrahedron {ħ : ℝ} (hħ : 0 < ħ) {b : ℂ} (hb0 : 0 < b.re)
    (hb : ((b + b⁻¹) ^ 2)⁻¹ = (ħ : ℂ)) (α : (tetrahedron 1).Shape) (ℓ : ℝ)
    (φ : 𝓢((tetrahedron 1).BoundaryFace → ℝ, ℂ)) :
    let a₁ : ℂ := ((α.angle 0 0 / Real.pi : ℝ) : ℂ)
    let a₃ : ℂ := ((α.angle 0 2 / Real.pi : ℝ) : ℂ)
    let r : ℂ := 2 * Complex.I * (Real.sqrt ħ : ℝ)
    leveledPartitionFunction b α ℓ φ =
      Complex.exp (Real.pi * Complex.I * ℓ / (4 * ħ)) *
        ∫ x : Fin 4 → ℝ,
          Complex.exp (2 * Real.pi * Complex.I * (x 3 - x 2) * (x 0 + a₃ / r) +
              Real.pi * Complex.I * (a₁ * a₃ + (a₁ - a₃) / 3 - (2 * (ħ : ℂ) + 1) / 6) /
                (4 * ħ)) /
            Complex.faddeevPhiC b (x 3 - x 2 + (1 - a₁) / r) * φ (fun s => x s.1.2) ∂deltaFactor := by
  intro a₁ a₃ r
  obtain ⟨hQ, -⟩ := leveledPartitionFunction_norm hħ hb0 hb α ℓ φ
  have hs : (0 : ℝ) < Real.sqrt ħ := Real.sqrt_pos.2 hħ
  have hm : Measurable fun x => α.integrand b x * φ ((tetrahedron 1).boundaryValues x) :=
    ((α.continuous_integrand (inv_pos.2 hs) hQ).mul
      (φ.continuous.comp continuous_boundaryValues)).measurable
  have hi : ∀ [i : Fintype (tetrahedron 1).BoundaryFace]
      (ψ : 𝓢((tetrahedron 1).BoundaryFace → ℝ, ℂ)),
      Integrable (fun x => α.integrand b x * ψ ((tetrahedron 1).boundaryValues x))
        (tetrahedron 1).constraintMeasure := by
    intro i
    obtain rfl : i = instFintypeBoundaryFace _ := Subsingleton.elim _ _
    exact (α.isAbsolutelyConvergent_of_forall_boundary (fun _ => rfl) (inv_pos.2 hs) hQ).2.1
  rw [leveledPartitionFunction, partitionFunction_tetrahedron_weight 1 α b _ hm (hi φ),
    tetrahedralWeight]
  have hphase : (Real.pi * Complex.I * ℓ * (b + b⁻¹) ^ 2 / 4 : ℂ) =
      Real.pi * Complex.I * ℓ / (4 * (ħ : ℂ)) := by
    rw [show (b + b⁻¹) ^ 2 = (ħ : ℂ)⁻¹ by rw [← hb, inv_inv]]
    ring
  rw [hphase]
  refine congrArg (Complex.exp (Real.pi * Complex.I * ℓ / (4 * (ħ : ℂ))) * ·)
    (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  simp only [tetrahedralFactor, if_true, r, a₁, a₃]
  refine congrArg (· * _) ?_
  have h1 : ∀ c : ℂ, c * ((Real.sqrt ħ : ℝ) : ℂ)⁻¹ / (2 * Complex.I) =
      c / (2 * Complex.I * (Real.sqrt ħ : ℝ)) := fun c => by ring
  rw [hb, hQ, Complex.ofReal_inv, h1, h1]

/-- The leveled H-triangulation of the trefoil in the three-sphere has, for `0 < b ≤ 1` and every
shape `2πa, 2πb', 2πc`, the value `exp (iπℓ/(4ℏ) - iπ/6) ν_{b',a} / Φ_b(2 c_b c - c_b)`: its
partition function of p.25 times the phase of the level. -/
theorem leveledPartitionFunction_trefoilH {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (α : trefoilH.Shape) (ℓ : ℝ) :
    let a : ℝ := α.angle 0 0 / (2 * Real.pi)
    let b' : ℝ := α.angle 0 1 / (2 * Real.pi)
    let c : ℝ := α.angle 0 2 / (2 * Real.pi)
    let cb : ℂ := Complex.I * StateIntegral.phiHalfWidth b
    let ħ : ℝ := ((b + b⁻¹) ^ 2)⁻¹
    leveledPartitionFunction b α ℓ (fun _ => 1) =
      Complex.exp (Real.pi * Complex.I * ℓ / (4 * (ħ : ℂ)) - Real.pi * Complex.I / 6) *
        (Complex.exp (4 * Real.pi * Complex.I * cb ^ 2 * b' * (b' + a)) *
          Complex.exp (-(Real.pi * Complex.I * cb ^ 2 * (4 * (b' - a) + 1) / 6))) /
        Complex.faddeevPhiC b (2 * cb * c - cb) := by
  intro a b' c cb ħ
  rw [leveledPartitionFunction, (trefoilH_closed_formula hb hb1 α).2,
    show (Real.pi * Complex.I * ℓ / (4 * (ħ : ℂ))) =
      Real.pi * Complex.I * ℓ * ((b : ℂ) + (b : ℂ)⁻¹) ^ 2 / 4 by
        simp only [ħ]; push_cast; rw [div_mul_eq_div_div_swap, div_inv_eq_mul],
    Complex.exp_sub, Complex.exp_neg]
  simp only [a, b', c, cb]
  ring

/-- The Gaussian of a gluing is positive, at most `n + 1`, and equal to it where both variables
vanish. -/
theorem gluingGaussian_values (n : ℕ) (u v : ℝ) :
    0 < gluingGaussian n u v ∧ gluingGaussian n u v ≤ n + 1 ∧ gluingGaussian n 0 0 = n + 1 := by
  refine ⟨by unfold gluingGaussian; positivity, ?_, by simp [gluingGaussian]⟩
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 Real.pi_pos.le) (by positivity)

/-- On a tetrahedron alone a Teichmüller TQFT changes sign when the level grows by `4ℏ`. -/
theorem isTeichmullerTQFT_tetrahedron {ħ : ℝ} (hħ : ħ ≠ 0) {b : ℂ}
    (hb : ((b + b⁻¹) ^ 2)⁻¹ = (ħ : ℂ))
    {G : (X : OrderedTriangulation) → X.Shape → ℝ → 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ}
    (hG : IsTeichmullerTQFT b G) (h1 : Fintype.card X.Tet = 1) (hp : ∀ s, X.partner s = s)
    (α : X.Shape) (ℓ : ℝ) (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) :
    G X α (ℓ + 4 * ħ) φ = -G X α ℓ φ := by
  rw [(hG.1 _ α _ h1 hp).2, (hG.1 _ α _ h1 hp).2]
  exact (leveledPartitionFunction_values hħ hb α ℓ φ).2.1

/-- The zero assignment is no Teichmüller TQFT: a tetrahedron has a nonzero partition
function. -/
theorem not_isTeichmullerTQFT_zero :
    ¬ IsTeichmullerTQFT 1 fun _ _ _ => 0 := by
  intro h
  obtain ⟨φ, hφ⟩ := Shape.exists_partitionFunction_ne_zero (X := tetrahedron 1) (b := 1) (Q := 2)
    (fun _ => rfl) two_pos (by norm_num) (regularShape (tetrahedron 1))
  have := (h.1 _ (regularShape (tetrahedron 1)) 0 (Fintype.card_fin 1) fun _ => rfl).2 φ
  rw [(leveledPartitionFunction_values (ħ := 1 / 4) (b := 1) (by norm_num) (by norm_num) _ 0 φ).1]
    at this
  exact hφ this.symm

/-- At `ℏ = 1/4` the phase of the level is `exp (iπℓ)`. -/
theorem leveledPartitionFunction_one (α : X.Shape) (ℓ : ℝ) (φ : (X.BoundaryFace → ℝ) → ℂ) :
    leveledPartitionFunction 1 α ℓ φ =
      Complex.exp (((Real.pi * 2 ^ 2 / 4 * ℓ : ℝ) : ℂ) * Complex.I) * α.partitionFunction 1 φ := by
  rw [leveledPartitionFunction]
  congr 2
  push_cast
  rw [inv_one]
  ring

/-- For `ℏ = 1/4` and `b = 1` the value of a Teichmüller TQFT on every admissible triangulation,
glued or in several components, is `F_ℏ`. -/
theorem isTeichmullerTQFT_eq_leveledPartitionFunction :
    ∀ G : (X : OrderedTriangulation) → X.Shape → ℝ → 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ,
      IsTeichmullerTQFT 1 G → ∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ),
        X.IsAdmissible →
          ∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ), G X α ℓ φ = leveledPartitionFunction 1 α ℓ φ := by
  intro G hG X α ℓ hX φ
  have hQ : (1 : ℂ) + (1 : ℂ)⁻¹ = ((2 : ℝ) : ℂ) := by norm_num
  rw [leveledPartitionFunction_one]
  exact eq_partitionFunction_of_axioms two_pos hQ
    (fun ℓ => Complex.exp (((Real.pi * 2 ^ 2 / 4 * ℓ : ℝ) : ℂ) * Complex.I))
    (fun _ => Complex.exp_ne_zero _)
    (fun ℓ ℓ' => by simp only [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add])
    G (fun X α ℓ hc h0 φ =>
      ((hG.1 X α ℓ hc h0).2 φ).trans (leveledPartitionFunction_one α ℓ φ))
    (fun X Y α β ℓ B hX hY h => hG.2.2.1 X Y α β ℓ ℓ B hX hY (Or.inl ⟨rfl, h⟩))
    hG.2.2.2.1 hG.2.2.2.2.1 X α ℓ hX φ

/-- For `ℏ = 1/4` and `b = 1` the Teichmüller TQFTs are the assignments with the value `F_ℏ` on
every admissible leveled shaped triangulation. -/
theorem isTeichmullerTQFT_iff_forall_admissible
    (G : (X : OrderedTriangulation) → X.Shape → ℝ → 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ) :
    IsTeichmullerTQFT 1 G ↔ ∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ),
      X.IsAdmissible →
        ∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ), G X α ℓ φ = leveledPartitionFunction 1 α ℓ φ := by
  refine ⟨isTeichmullerTQFT_eq_leveledPartitionFunction G, fun hG => ?_⟩
  have hQ : (1 : ℂ) + (1 : ℂ)⁻¹ = ((2 : ℝ) : ℂ) := by norm_num
  refine ⟨fun X α ℓ _ h0 => ?_, fun X α β ℓ ℓ' hX h => ?_,
    fun X Y α β ℓ ℓ' B hX hY hmove φ ψ hψ => ?_, fun X Y α β ℓ ℓ' hX hY φ ψ χ hχ => ?_,
    fun X Y α β ℓ e h hX hY φ ψ hψ => ?_, fun X α ℓ hX φ ψ hψ => ?_⟩
  · have hX := isAdmissible_of_partner_eq h0
    exact ⟨α.isConvergent_of_isNondegenerate two_pos hQ hX.isNondegenerate, hG X α ℓ hX⟩
  · ext φ
    rw [hG X β ℓ' hX, hG X α ℓ hX, leveledPartitionFunction_one, leveledPartitionFunction_one]
    exact (Shape.damped_eq_of_isBasedGaugeEquivalent two_pos hQ h hX.isNondegenerate φ).symm
  · rw [hG Y β ℓ' hY, hG X α ℓ hX, leveledPartitionFunction_one, leveledPartitionFunction_one]
    rcases hmove with ⟨rfl, e, h⟩ | h
    · rw [Shape.partitionFunction_of_isIsomorphism h hY.isNondegenerate.1 ψ]
      simp only [hψ, Equiv.symm_apply_apply]
    · rw [Shape.damped_eq_of_isThreeTwoMove two_pos hQ h hX.isNondegenerate hY.isNondegenerate φ,
        ← funext hψ]
  · rw [hG _ _ _ (hX.disjointUnion hY), hG X α ℓ hX, hG Y β ℓ' hY, leveledPartitionFunction_one,
      leveledPartitionFunction_one, leveledPartitionFunction_one,
      Shape.partitionFunction_disjointUnion_of_isNondegenerate two_pos hQ hX.isNondegenerate
        hY.isNondegenerate α β φ ψ χ hχ]
    simp only [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  · simp only [hG X α ℓ hX, hG Y β ℓ hY, leveledPartitionFunction_one]
    exact (h.tendsto_partitionFunction_of_isNondegenerate two_pos hQ hX.isNondegenerate
      hY.isNondegenerate φ ψ hψ).const_mul _
  · rw [hG _ _ _ (isAdmissible_reverse_iff.2 hX), hG X α ℓ hX, leveledPartitionFunction_one,
      leveledPartitionFunction_one, map_mul,
      Shape.partitionFunction_reverse_of_isNondegenerate two_pos hQ hX.isNondegenerate α φ ψ hψ]
    refine congrArg (· * conj (α.partitionFunction 1 ψ)) ?_
    simp only [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring_nf

/-- For `ℏ = 1/4` and `b = 1` there is a Teichmüller TQFT: adding the levels in a disjoint union and
negating the level with the orientation are consistent with the tetrahedral values. -/
theorem exists_isTeichmullerTQFT :
    ∃ G : (X : OrderedTriangulation) → X.Shape → ℝ → 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ,
      IsTeichmullerTQFT 1 G := by
  have hZ : ∀ (X : OrderedTriangulation) (α : X.Shape) (ℓ : ℝ),
      ∃ Z : 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ, X.IsAdmissible →
        ∀ φ : 𝓢(X.BoundaryFace → ℝ, ℂ), Z φ = leveledPartitionFunction 1 α ℓ φ :=
    fun X α ℓ => by
      by_cases hX : X.IsAdmissible
      · obtain ⟨Z, hZ⟩ := α.exists_clm_of_isNondegenerate two_pos
          (show (1 : ℂ) + (1 : ℂ)⁻¹ = ((2 : ℝ) : ℂ) by norm_num) hX.isNondegenerate
        exact ⟨Complex.exp (((Real.pi * 2 ^ 2 / 4 * ℓ : ℝ) : ℂ) * Complex.I) • Z, fun _ φ => by
          rw [smul_apply, smul_eq_mul, hZ, leveledPartitionFunction_one]⟩
      · exact ⟨0, fun h => absurd h hX⟩
  choose G hG using hZ
  exact ⟨G, (isTeichmullerTQFT_iff_forall_admissible G).2 hG⟩

/-- The opposite of a positive tetrahedron, with level `ℓ`, has the complex conjugate kernel and the
phase `exp (iπℓ/(4ℏ))`, for every Teichmüller TQFT and every `ℏ > 0`. -/
theorem isTeichmullerTQFT_opposite_tetrahedron {ħ : ℝ} (hħ : 0 < ħ) {b : ℂ} (hb0 : 0 < b.re)
    (hb : ((b + b⁻¹) ^ 2)⁻¹ = (ħ : ℂ))
    {G : (X : OrderedTriangulation) → X.Shape → ℝ → 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ}
    (hG : IsTeichmullerTQFT b G) (α : (tetrahedron 1).Shape) (ℓ : ℝ)
    (φ : 𝓢((tetrahedron 1).reverse.BoundaryFace → ℝ, ℂ)) :
    let a₁ : ℂ := ((α.angle 0 0 / Real.pi : ℝ) : ℂ)
    let a₃ : ℂ := ((α.angle 0 2 / Real.pi : ℝ) : ℂ)
    let r : ℂ := 2 * Complex.I * (Real.sqrt ħ : ℝ)
    G (tetrahedron 1).reverse α.reverse ℓ φ =
      Complex.exp (Real.pi * Complex.I * ℓ / (4 * ħ)) *
        ∫ x : Fin 4 → ℝ,
          conj (Complex.exp (2 * Real.pi * Complex.I * (x 3 - x 2) * (x 0 + a₃ / r) +
              Real.pi * Complex.I * (a₁ * a₃ + (a₁ - a₃) / 3 - (2 * (ħ : ℂ) + 1) / 6) /
                (4 * ħ)) /
            Complex.faddeevPhiC b (x 3 - x 2 + (1 - a₁) / r)) * φ (fun s => x s.1.2)
              ∂deltaFactor := by
  intro a₁ a₃ r
  have hF : ∀ {i : Fintype (tetrahedron 1).BoundaryFace}
      (ψ : 𝓢((tetrahedron 1).BoundaryFace → ℝ, ℂ)), leveledPartitionFunction b α (-ℓ) ψ =
        Complex.exp (Real.pi * Complex.I * ((-ℓ : ℝ) : ℂ) / (4 * ħ)) * ∫ x : Fin 4 → ℝ,
          Complex.exp (2 * Real.pi * Complex.I * (x 3 - x 2) * (x 0 + a₃ / r) +
              Real.pi * Complex.I * (a₁ * a₃ + (a₁ - a₃) / 3 - (2 * (ħ : ℂ) + 1) / 6) /
                (4 * ħ)) /
            Complex.faddeevPhiC b (x 3 - x 2 + (1 - a₁) / r) * ψ (fun s => x s.1.2)
              ∂deltaFactor := by
    intro i ψ
    obtain rfl : i = Subtype.fintype _ := Subsingleton.elim _ _
    exact leveledPartitionFunction_tetrahedron hħ hb0 hb α (-ℓ) ψ
  have hconj : ∀ (Y : OrderedTriangulation) (χ : 𝓢(Y.reverse.BoundaryFace → ℝ, ℂ)),
      ∃ ψ : 𝓢(Y.BoundaryFace → ℝ, ℂ), ∀ x, ψ x = conj (χ x) := fun Y χ =>
    ⟨SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) χ, fun _ => rfl⟩
  obtain ⟨ψ, hψ⟩ := hconj (tetrahedron 1) φ
  have h := hG.2.2.2.2.2 (tetrahedron 1) α (-ℓ) (isAdmissible_of_partner_eq fun _ => rfl) φ ψ hψ
  rw [neg_neg, (hG.1 _ α _ (Fintype.card_fin 1) fun _ => rfl).2, hF ψ, map_mul,
    ← Complex.exp_conj, ← integral_conj] at h
  rw [h]
  refine congrArg₂ (· * ·) (congrArg Complex.exp ?_) (integral_congr_ae
    (Filter.Eventually.of_forall fun x => ?_))
  · simp only [Complex.ofReal_neg, map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      map_ofNat]
    ring
  · simp only [map_mul, hψ, Complex.conj_conj]
    rfl

/-- The parameter is that of some `ℏ > 0`: at `b = 0`, and wherever `re b ≤ 0` or `b + b⁻¹` is
not real, there is no Teichmüller TQFT. -/
theorem not_isTeichmullerTQFT_of_regime {b : ℂ} (hb : b.re ≤ 0 ∨ (b + b⁻¹).im ≠ 0)
    (G : (X : OrderedTriangulation) → X.Shape → ℝ → 𝓢(X.BoundaryFace → ℝ, ℂ) →L[ℂ] ℂ) :
    ¬ IsTeichmullerTQFT b G := fun h => by
  have := (h.1 (tetrahedron 1) (regularShape _) 0 (Fintype.card_fin 1) fun _ => rfl).1
  rcases hb with hb | hb
  · exact not_lt.2 hb this.2.2.1
  · exact hb this.2.2.2

end QuantumTeichmuller

end
