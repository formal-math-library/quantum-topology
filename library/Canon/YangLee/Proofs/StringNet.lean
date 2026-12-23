import Canon.Lemmas.YangLeeNet.GroundRank
import Canon.Lemmas.YangLeeNet.Model
import Canon.YangLee.Statements

/-!
# The Yang-Lee string net is gapped and not Hermitian: proof

The results of `Canon.Lemmas.YangLeeNet` hold for every parameter `s` with `s⁴ = s² + 1`; here
they are carried to the model at `s = i φ^{-1/2}` and at `s = √φ`.
-/

noncomputable section

namespace YangLee

open YangLeeNet StringNet

variable {L : ℕ} [NeZero L]

/-- The Hamiltonian of the model is the Hamiltonian matrix, carried along `stateEquiv`. -/
private theorem hamiltonian_eq_conj (p : Param ℂ) (hL : L ≠ 1) :
    (hamiltonian (L := L) 1 p.s - ((L : ℂ) ^ 2) • 1) =
      (stateEquiv L).symm.conj (Matrix.toLin' (hamiltonianMatrix p hL hL)) := by
  rw [hamiltonian_eq p hL, transport_apply]

/-- The eigenspaces of the Hamiltonian of the model are those of the matrix. -/
private theorem eigenspace_hamiltonian (p : Param ℂ) (hL : L ≠ 1) (μ : ℂ) :
    Module.End.eigenspace ((hamiltonian (L := L) 1 p.s - ((L : ℂ) ^ 2) • 1)) μ =
      (Module.End.eigenspace (Matrix.toLin' (hamiltonianMatrix p hL hL)) μ).map
        (stateEquiv L).symm.toLinearMap := by
  rw [hamiltonian_eq_conj p hL, eigenspace_conj]

/-- The part of the theorem that does not mention Hermitian operators, for every parameter. -/
private theorem spectrum_hamiltonian (p : Param ℂ) (hL : 3 ≤ L) :
    (∀ f : ZMod L × ZMod L, IsIdempotentElem (plaquetteOperator p.s f)) ∧
      (∀ f g : ZMod L × ZMod L,
        Commute (plaquetteOperator p.s f) (plaquetteOperator p.s g)) ∧
      (⨆ μ : ℂ, Module.End.eigenspace ((hamiltonian (L := L) 1 p.s - ((L : ℂ) ^ 2) • 1)) μ) = ⊤ ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue ((hamiltonian (L := L) 1 p.s - ((L : ℂ) ^ 2) • 1)) μ →
        ∃ k : ℕ, k ≤ L ^ 2 ∧ μ = -(k : ℂ)) ∧
      Module.finrank ℂ
        (Module.End.eigenspace ((hamiltonian (L := L) 1 p.s - ((L : ℂ) ^ 2) • 1)) (-(L : ℂ) ^ 2)) =
          4 := by
  have h1 : L ≠ 1 := by omega
  have hc : LoopsCommute p h1 h1 := loopsCommute_of_three_le p hL hL
  refine ⟨fun f => ?_, fun f g => ?_, ?_, fun μ hμ => ?_, ?_⟩
  · rw [plaquetteOperator_eq p h1]
    exact IsIdempotentElem.map (plaquetteMatrix_mul_self p h1 h1 f) (transport L)
  · rw [plaquetteOperator_eq p h1, plaquetteOperator_eq p h1]
    exact (plaquetteMatrix_comm p h1 h1 hc f g).map (transport L)
  · simp only [eigenspace_hamiltonian p h1, ← Submodule.map_iSup,
      iSup_eigenspace_hamiltonianMatrix p h1 h1 hc, Submodule.map_top]
    exact LinearEquiv.range _
  · rw [sq]
    refine exists_nat_of_hasEigenvalue_hamiltonianMatrix p h1 h1 hc ?_
    rw [Module.End.hasEigenvalue_iff, eigenspace_hamiltonian p h1] at hμ
    exact Module.End.hasEigenvalue_iff.2 fun h => hμ (by rw [h, Submodule.map_bot])
  · rw [eigenspace_hamiltonian p h1, LinearEquiv.finrank_map_eq]
    have h := finrank_eigenspace_hamiltonianMatrix p h1 h1 hc
    rw [Nat.cast_mul] at h
    rw [show (-(L : ℂ) ^ 2) = -((L : ℂ) * L) by ring, h]
    exact finrank_groundStates p hL hL

/-- The Yang-Lee string-net Hamiltonian is gapped and not Hermitian.

Route: the algebra of loops is done uniformly in a parameter `s` with `s⁴ = s² + 1` and used at
`s = i φ^{-1/2}` and `s = √φ`, in place of transport along the Galois conjugation. In the place of
the cited properties of the Levin-Wen model stand `YangLeeNet.plaquetteMatrix_mul_self` for the
projectors, `YangLeeNet.loop_face_comm`, by local pentagon identities at a shared edge, for their
commutation, and `YangLeeNet.finrank_groundStates` for the degeneracy on the torus, which removes
columns of faces down to `2 × 2` faces. An imaginary `s` makes the matrices differ from their
adjoints: `YangLeeNet.not_isHermitian_plaquetteMatrix` and
`YangLeeNet.not_isHermitian_hamiltonianMatrix`. -/
theorem yangLee_stringNet_gapped_not_hermitian_proved (L : ℕ) [NeZero L] (hL : 3 ≤ L) (s : ℂ)
    (hs : s = Complex.I * (((√Real.goldenRatio)⁻¹ : ℝ) : ℂ)) :
    let H : ℂ → Module.End ℂ (EuclideanSpace ℂ (Labelling L)) :=
      fun t => hamiltonian 1 t - ((L : ℂ) ^ 2) • 1
    ((∀ p : ZMod L × ZMod L, IsIdempotentElem (plaquetteOperator s p)) ∧
      (∀ p q : ZMod L × ZMod L, Commute (plaquetteOperator s p) (plaquetteOperator s q)) ∧
      (⨆ μ : ℂ, Module.End.eigenspace (H s) μ) = ⊤ ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (H s) μ →
        ∃ k : ℕ, k ≤ L ^ 2 ∧ μ = -(k : ℂ)) ∧
      Module.End.HasEigenvalue (H s) (-(L : ℂ) ^ 2) ∧
      Module.finrank ℂ (Module.End.eigenspace (H s) (-(L : ℂ) ^ 2)) = 4 ∧
      (Module.finrank ℂ (Module.End.eigenspace
          (H ((√Real.goldenRatio : ℝ) : ℂ)) (-(L : ℂ) ^ 2)) = 4 ∧
        ∀ μ : ℂ, Module.End.HasEigenvalue (H ((√Real.goldenRatio : ℝ) : ℂ)) μ →
          -(L : ℝ) ^ 2 ≤ μ.re) ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue (H s) μ → μ ≠ -(L : ℂ) ^ 2 →
        1 ≤ μ.re + (L : ℝ) ^ 2) ∧
    (∀ p : ZMod L × ZMod L, ¬ (plaquetteOperator s p).IsSymmetric) ∧
      ¬ (H s).IsSymmetric := by
  intro H
  have h1 : L ≠ 1 := by omega
  have hφ : (√Real.goldenRatio) ^ 2 = Real.goldenRatio :=
    Real.sq_sqrt Real.goldenRatio_pos.le
  have hs4 : s ^ 4 = s ^ 2 + 1 := by
    have hI : Complex.I ^ 4 = 1 := by simp
    rw [hs, mul_pow, mul_pow, Complex.I_sq, hI, one_mul, neg_one_mul]
    norm_cast
    rw [inv_pow, inv_pow, show 4 = 2 * 2 from rfl, pow_mul, hφ]
    rw [← inv_pow, show Real.goldenRatio⁻¹ = Real.goldenRatio - 1 from
      inv_eq_of_mul_eq_one_right (by linear_combination Real.goldenRatio_sq)]
    linear_combination Real.goldenRatio_sq
  have hF4 : ((√Real.goldenRatio : ℝ) : ℂ) ^ 4 = ((√Real.goldenRatio : ℝ) : ℂ) ^ 2 + 1 := by
    norm_cast
    rw [show 4 = 2 * 2 from rfl, pow_mul, hφ, Real.goldenRatio_sq]
  obtain ⟨hid, hcomm, hspan, hev, hrank⟩ := spectrum_hamiltonian ⟨s, hs4⟩ hL
  obtain ⟨-, -, -, hevF, hrankF⟩ := spectrum_hamiltonian ⟨_, hF4⟩ hL
  have hconj : (starRingEnd ℂ) (⟨s, hs4⟩ : Param ℂ).s = -(⟨s, hs4⟩ : Param ℂ).s := by
    simp [hs, Complex.conj_ofReal]
  refine ⟨⟨hid, hcomm, hspan, hev, ?_, hrank, ⟨hrankF, fun μ hμ => ?_⟩, fun μ hμ hne => ?_⟩,
    fun f hf => ?_, fun hf => ?_⟩
  · rw [Module.End.hasEigenvalue_iff]
    intro h
    rw [h, finrank_bot] at hrank
    exact absurd hrank (by norm_num)
  · obtain ⟨k, hk, rfl⟩ := hevF μ hμ
    rw [Complex.neg_re, Complex.natCast_re, neg_le_neg_iff]
    exact_mod_cast hk
  · obtain ⟨k, hk, rfl⟩ := hev μ hμ
    have hlt : k + 1 ≤ L ^ 2 := by
      refine lt_of_le_of_ne hk fun h => hne ?_
      rw [h, Nat.cast_pow]
    have hlt' : (k : ℝ) + 1 ≤ (L : ℝ) ^ 2 := by exact_mod_cast hlt
    rw [Complex.neg_re, Complex.natCast_re]
    linarith
  · refine not_isHermitian_plaquetteMatrix _ hconj h1 h1 f ((isSymmetric_transport_iff _).1 ?_)
    rwa [← plaquetteOperator_eq _ h1]
  · refine not_isHermitian_hamiltonianMatrix _ hconj h1 h1 ((isSymmetric_transport_iff _).1 ?_)
    rwa [← hamiltonian_eq _ h1]

end YangLee

end
