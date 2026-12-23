import Canon.Lemmas.Analysis.StoneVonNeumann.Gaussian
import Canon.Lemmas.Analysis.UnitaryGroup.WeylInjective
import Canon.Lemmas.Analysis.WeylSystem.StoneVonNeumann
import Canon.Published3.Analysis.WeylSystem

/-!
# Tests for the Weyl multiplier and the Gaussian average

The Weyl multiplier is a cocycle, and the phase by which the product of two operators of a Weyl
system differs from the operator of the sum. For a compatible norm the Gaussian average is a
multiple of an orthogonal projection, and not zero; the Schrödinger representation is an example.
-/

noncomputable section

open MeasureTheory Published.Quantum
open scoped InnerProductSpace

namespace Published3.WeylSystem.Sanity

section Multiplier

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}

/-- Property. The multiplier is a cocycle: both ways to multiply three operators give the same
phase. -/
theorem multiplier_cocycle (u v w : V) :
    weylMultiplier ω u v * weylMultiplier ω (u + v) w
      = weylMultiplier ω v w * weylMultiplier ω u (v + w) := by
  simp only [weylMultiplier, ← Complex.exp_add]
  congr 1
  simp only [map_add, LinearMap.add_apply]
  push_cast
  ring

/-- Value. For two vectors with `ω(u, v) = π` the multiplier is `-i`, so the operators of `u` and
`v` anticommute. -/
theorem multiplier_pi {u v : V} (h : ω u v = Real.pi) : weylMultiplier ω u v = -Complex.I := by
  rw [weylMultiplier, h, show -Complex.I * (Real.pi : ℂ) / 2 = -(Real.pi / 2 * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- Property. In a Weyl system on a space other than zero, the multiplier of `u` and `v` is the
factor `c` in `W u W v = c W (u + v)`. -/
theorem mul_eq_smul_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] {W : V → unitary (H →L[ℂ] H)} (hW : IsWeylSystem ω W) (u v : V) (c : ℂ) :
    (W u * W v : H →L[ℂ] H) = c • (W (u + v) : H →L[ℂ] H) ↔ c = weylMultiplier ω u v := by
  have h : (W u * W v : H →L[ℂ] H) = weylMultiplier ω u v • (W (u + v) : H →L[ℂ] H) := by
    rw [hW.mul_eq, weylMultiplier]
    congr 2
    push_cast
    ring
  rw [h]
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have h0 : (W (u + v) : H →L[ℂ] H) x ≠ 0 := by
    rwa [← norm_ne_zero_iff, Unitary.norm_map, norm_ne_zero_iff]
  exact (smul_left_injective ℂ h0 (DFunLike.congr_fun e x)).symm

end Multiplier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ω : LinearMap.BilinForm ℝ V} {W : V → unitary (H →L[ℂ] H)}

/-- Property. For a norm that is compatible with the symplectic form, the Gaussian average `P` is
symmetric and satisfies `P (W u) P = (2π)^n exp (-‖u‖² / 4) P`, where `2 n` is the dimension of `V`.
So `P` is `(2π)^n` times an orthogonal projection; and it is not zero. -/
theorem gaussianAverage_projection (hW : IsWeylSystem ω W) (J : V →ₗᵢ[ℝ] V)
    (hJ : ∀ u v, ω u v = ⟪J u, v⟫_ℝ) {n : ℕ} (hn : Module.finrank ℝ V = 2 * n) :
    (∀ x y, ⟪gaussianAverage hW x, y⟫_ℂ = ⟪x, gaussianAverage hW y⟫_ℂ) ∧
      (∀ u, gaussianAverage hW * W u * gaussianAverage hW
        = ((2 * Real.pi) ^ n * Real.exp (-‖u‖ ^ 2 / 4) : ℂ) • gaussianAverage hW) ∧
      (Nontrivial H → gaussianAverage hW ≠ 0) := by
  have hJ2 : ∀ v, J (J v) = -v := by
    intro v
    refine ext_inner_right ℝ fun w => ?_
    rw [← hJ, ← hW.isAlt.neg_eq, hJ, J.inner_map_map, real_inner_comm, inner_neg_left]
  have hW' : _root_.WeylSystem.IsWeylSystem J fun v => (W v : H →L[ℂ] H) := by
    refine ⟨fun u v x => ?_, fun v x => Unitary.norm_map (W v) x,
      ((Published.Links.WeylSystem.isWeylSystem_iff W).1 hW).continuous_apply⟩
    refine (DFunLike.congr_fun (hW.mul_eq u v) x).trans ?_
    rw [_root_.WeylSystem.phase, ← hJ, smul_apply]
    congr 2
    push_cast
    ring
  have hP : gaussianAverage hW = _root_.WeylSystem.gaussianAverage hW' := by
    ext x
    refine integral_congr_ae (.of_forall fun v => ?_)
    simp only [_root_.WeylSystem.weight, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  rw [hP]
  refine ⟨_root_.WeylSystem.inner_gaussianAverage hW' hJ2, fun u => ?_, fun _ h => ?_⟩
  · ext x
    refine (_root_.WeylSystem.gaussianAverage_mul_mul hW' hJ2 u x).trans ?_
    rw [_root_.WeylSystem.constant, hn, _root_.WeylSystem.weight]
    push_cast
    rw [mul_div_cancel_left₀ _ (two_ne_zero' ℂ), Complex.cpow_natCast,
      show -(1 / 4 : ℂ) * (‖u‖ : ℂ) ^ 2 = -(‖u‖ : ℂ) ^ 2 / 4 by ring]
    rfl
  · obtain ⟨x, hx⟩ := exists_ne (0 : H)
    exact hx (_root_.WeylSystem.eq_zero_of_forall_gaussianAverage hW' hJ2 fun u => by rw [h]; rfl)

/-- Example. On the Euclidean space of dimension `2 m` the Schrödinger representation is a Weyl
system for a symplectic form that is compatible with the norm, so its Gaussian average is `(2π)^m`
times an orthogonal projection other than zero. -/
theorem exists_compatible (m : ℕ) :
    ∃ (ω : LinearMap.BilinForm ℝ (EuclideanSpace ℝ (Fin m ⊕ Fin m)))
      (W : EuclideanSpace ℝ (Fin m ⊕ Fin m) →
        unitary (Lp ℂ 2 (volume : Measure (Fin m → ℝ)) →L[ℂ] Lp ℂ 2 (volume : Measure (Fin m → ℝ))))
      (hW : IsWeylSystem ω W), (∃ J : EuclideanSpace ℝ (Fin m ⊕ Fin m) →ₗᵢ[ℝ] _,
        ∀ u v, ω u v = ⟪J u, v⟫_ℝ) ∧ gaussianAverage hW ≠ 0 ∧
        gaussianAverage hW * gaussianAverage hW = ((2 * Real.pi) ^ m : ℂ) • gaussianAverage hW := by
  obtain ⟨W, -, hW⟩ := (Published.Links.WeylSystem.weylSystem_iff _).1
    (_root_.WeylSystem.weylSystem_schrodinger (ι := Fin m))
  have hnt := Schrodinger.nontrivial_L2_pi (Fin m)
  let e := _root_.WeylSystem.pairCoords m
  let ω := (_root_.WeylSystem.stdForm (Fin m)).compl₁₂ e.toLinearMap e.toLinearMap
  have hω : ∀ u v, ω u v = ⟪_root_.WeylSystem.rotation m u, v⟫_ℝ :=
    _root_.WeylSystem.stdForm_pairCoords m
  have hW' : IsWeylSystem ω fun v => W (e v) := by
    refine ⟨fun v => hW.isAlt (e v), fun u v => ?_, fun u x => ?_⟩
    · rw [map_add]
      exact hW.mul_eq (e u) (e v)
    · simp only [map_smul]
      exact hW.continuous (e u) x
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin m ⊕ Fin m)) = 2 * m := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, two_mul]
  obtain ⟨-, h2, h3⟩ := gaussianAverage_projection hW' _ hω hn
  refine ⟨ω, _, hW', ⟨_, hω⟩, h3 hnt, ?_⟩
  have h := h2 0
  rw [((Published.Links.WeylSystem.isWeylSystem_iff _).1 hW').map_zero, mul_one, norm_zero] at h
  simpa using h

end Published3.WeylSystem.Sanity

end
