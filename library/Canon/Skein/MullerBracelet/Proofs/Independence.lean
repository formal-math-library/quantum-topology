/-
The quantum bracelets of a triangulated marked surface are linearly independent.
-/
import Canon.Skein.MullerBracelet.Proofs.Positivity.ThetaSeparation

/-!
# The quantum bracelets are independent

In the seed of a triangulation the quantum bracelet of a lamination is a theta function: it has a
leading monomial, with coefficient one, which determines it. So different bracelets have different
leading monomials and are linearly independent.

## Main results

* `FurtherProofs.MullerBracelet.linearIndependent_of_isPointedExpansion`: pointed elements with
  different exponents are independent.
* `FurtherProofs.MullerBracelet.linearIndepOn_quantumBracelet`: the bracelets are independent.
-/

noncomputable section

open Set Matrix
open scoped LaurentPolynomial

namespace FurtherProofs.MullerBracelet

open Canon Canon.MarkedSurface Canon.QuantumSeed

section Pointed

variable {κ F J : Type*} [DecidableEq κ] [Fintype κ] {ex : Finset κ} [DivisionRing F]
  [Algebra ℤ[T;T⁻¹] F] (Q : Canon.QuantumSeed halfVariable F ex)

/-- **Pointed elements with different exponents are linearly independent.** -/
theorem linearIndependent_of_isPointedExpansion {m : J → κ → ℤ} (hm : Function.Injective m)
    {P : J → (ex →₀ ℕ) → ℤ[T;T⁻¹]} {f : J → F} (h : ∀ j, Q.IsPointedExpansion (m j) (P j) (f j)) :
    LinearIndependent ℤ[T;T⁻¹] f := by
  classical
  choose c hc hcoeff using fun j => exists_coeff_eq_weylCoeff (h j).isExpansion
  have hc1 : ∀ j, c j (m j) = 1 := fun j => eval₂_qUnit_injective <| by
    have hw := (hcoeff j _).trans (weylCoeff_apply Q.seriesExponent_injective _ 0)
    rw [seriesExponent_zero, add_zero, seriesPairing_zero, zpow_zero, Units.val_one, one_mul,
      Function.comp_apply, (h j).1, map_one] at hw
    exact hw
  have hcs : ∀ j a, c j a ≠ 0 → ∃ n : ex →₀ ℕ, a = m j + seriesExponent Q.B n := fun j a ha =>
    (exists_of_weylCoeff_ne_zero Q.seriesExponent_injective fun h0 =>
      ha (eval₂_qUnit_injective (((hcoeff j a).trans h0).trans (map_zero _).symm))).imp
        fun _ => And.left
  have hadd : ∀ n n' : ex →₀ ℕ,
      seriesExponent Q.B (n + n') = seriesExponent Q.B n + seriesExponent Q.B n' := fun n n' => by
    simp only [seriesExponent, ← Matrix.mulVec_add]
    exact congrArg _ (funext fun j => by simp)
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hne
  let _ : Preorder J :=
    { le := fun a b => ∃ n : ex →₀ ℕ, m b = m a + seriesExponent Q.B n
      le_refl := fun a => ⟨0, by rw [seriesExponent_zero, add_zero]⟩
      le_trans := fun a b d ⟨n, hn⟩ ⟨n', hn'⟩ => ⟨n + n', by rw [hn', hn, hadd, add_assoc]⟩ }
  obtain ⟨a, ha, hmin⟩ := (s.filter fun j => g j ≠ 0).exists_minimal
    ⟨i, Finset.mem_filter.2 ⟨hi, hne⟩⟩
  obtain ⟨has, ha0⟩ := Finset.mem_filter.1 ha
  have hsum : Finsupp.linearCombination ℤ[T;T⁻¹] Q.M (∑ j ∈ s, g j • c j) = 0 := by
    rw [map_sum, ← hg]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, ← hc]
  have h0 := congrArg (fun c => c (m a)) (linearIndependent_iff.1 Q.linearIndependent_M _ hsum)
  simp only [Finsupp.finsetSum_apply, Finsupp.coe_zero, Pi.zero_apply] at h0
  rw [Finset.sum_eq_single a (fun j hj hja => ?_) fun hn => absurd has hn] at h0
  · rw [Finsupp.smul_apply, hc1, smul_eq_mul, mul_one] at h0
    exact ha0 h0
  · by_cases hgj : g j = 0
    · rw [hgj, zero_smul, Finsupp.zero_apply]
    · rw [Finsupp.smul_apply, smul_eq_mul]
      by_contra hprod
      obtain ⟨n, hn⟩ := hcs j (m a) fun e => hprod (by rw [e, mul_zero])
      obtain ⟨n', hn'⟩ := hmin (Finset.mem_filter.2 ⟨hj, hgj⟩) ⟨n, hn⟩
      have hz : seriesExponent Q.B (n' + n) = seriesExponent Q.B 0 := by
        rw [hadd, seriesExponent_zero]
        rw [hn', add_assoc] at hn
        exact left_eq_add.1 hn
      have hnz : n = 0 := by
        have := Q.seriesExponent_injective hz
        ext b
        have hb := DFunLike.congr_fun this b
        simp only [Finsupp.add_apply, Finsupp.zero_apply] at hb
        simpa using (Nat.add_eq_zero_iff.1 hb).2
      rw [hnz, seriesExponent_zero, add_zero] at hn
      exact hja (hm hn).symm

end Pointed

/-- **The quantum bracelets are linearly independent** in the algebra of links of a triangulated
marked surface with its marked points on the boundary. -/
theorem linearIndepOn_quantumBracelet {S : Canon.MarkedSurface} (hS : S.BoundaryMarked)
    (T : Canon.IdealTriangulation S) :
    LinearIndepOn ℤ[T;T⁻¹] id
      (range fun μ : IntegerLamination S => μ.quantumBracelet ℤ[T;T⁻¹] halfVariable) := by
  obtain ⟨D, _, _, ι, Q, hι, hQ⟩ := exists_fractionDivisionRing_seed hS T halfVariable
  obtain ⟨B⟩ := exists_shiftBoxes hS
  choose c hc using exists_hasNormalColour_single B T
  have hθ := fun μ : IntegerLamination S => μ.isThetaFunction_quantumBracelet hS hι hQ (hc μ)
  choose μ hμ using fun b : range fun μ : IntegerLamination S =>
    μ.quantumBracelet ℤ[T;T⁻¹] halfVariable => b.2
  choose P hP _ using fun b => (hθ (μ b)).isPointedExpansion
  have hli := linearIndependent_of_isPointedExpansion Q (fun b b' h => Subtype.ext <| by
    have e := hι.1 ((h ▸ hθ (μ b)).unique (hθ (μ b')))
    exact (hμ b).symm.trans (e.trans (hμ b'))) hP
  rw [show (fun b => ι ((μ b).quantumBracelet ℤ[T;T⁻¹] halfVariable)) = fun b => ι b.1 from
    funext fun b => congrArg ι (hμ b)] at hli
  exact LinearIndependent.of_comp ι.toLinearMap hli

end FurtherProofs.MullerBracelet
