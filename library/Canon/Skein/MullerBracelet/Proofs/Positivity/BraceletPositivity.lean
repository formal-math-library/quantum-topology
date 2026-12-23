/-
The structure constants of the bracelets of a triangulated surface are positive.
-/
import Canon.Skein.MullerBracelet.Proofs.Positivity.ThetaSeparation

/-!
# The positivity of the bracelets

An element of the skein algebra that is positive in the seeds of all triangulations is a
combination of bracelets with positive coefficients only: near a chamber one coefficient of the
expansion is the coefficient of one bracelet. Products of bracelets are such elements.

## Main results

* `FurtherProofs.coeff_mem_nonneg_of_mem_positiveTorus`
* `FurtherProofs.coeff_mem_nonneg_of_quantumBracelet_mul`
* `FurtherProofs.exists_nonneg_quantumBracelet_mul`
-/

noncomputable section

open Function Canon Canon.MarkedSurface Canon.QuantumSeed Canon.IdealTriangulation
open scoped LaurentPolynomial

namespace FurtherProofs

variable {S : Canon.MarkedSurface} {D : Type} [DivisionRing D] [Algebra ℤ[T;T⁻¹] D]
  {ι : MullerAlgebra S ℤ[T;T⁻¹] halfVariable →ₐ[ℤ[T;T⁻¹]] D}

/-- Positive elements in the seed of a triangulation are positive in every seed that models it. -/
theorem positiveTorus_le {T : IdealTriangulation S} {κ : Type*} [DecidableEq κ] [Fintype κ]
    {ex : Finset κ} {σ : Fin T.numEdges ≃ κ} {Q : QuantumSeed halfVariable D ex}
    (hm : T.IsSeedModel ι σ Q) {Q₁ : QuantumSeed halfVariable D T.gluing.interiorEdges}
    (h₁ : T.IsTriangulationSeed ι Q₁) : positiveTorus Q₁ ≤ positiveTorus Q := by
  rintro _ ⟨L, hL, rfl⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Subsemiring.sum_mem _ fun a _ => smul_mem_positiveTorus (hL a) ?_
  rw [← (hm.haveRelabelledMatrices h₁).M_eq (hm.single_eq h₁) a]
  exact M_mem_positiveTorus Q _

/-- **Universally positive elements.** If a combination of different bracelets is positive in the
seeds of all triangulations, its coefficients are positive. -/
theorem coeff_mem_nonneg_of_mem_positiveTorus (hb : S.BoundaryMarked)
    (hι : IsFractionDivisionRing ι) {T : IdealTriangulation S}
    {Q : QuantumSeed halfVariable D T.gluing.interiorEdges} (hQ : T.IsTriangulationSeed ι Q)
    {J : Type*} {s : Finset J} {X : J → IntegerLamination S}
    (hX : Set.InjOn (fun j => (X j).quantumBracelet ℤ[T;T⁻¹] halfVariable) s) {c : J → ℤ[T;T⁻¹]}
    (hpos : ∀ (T' : IdealTriangulation S) (Q' : QuantumSeed halfVariable D T'.gluing.interiorEdges),
      T'.IsTriangulationSeed ι Q' →
        ι (∑ j ∈ s, c j • (X j).quantumBracelet ℤ[T;T⁻¹] halfVariable) ∈ positiveTorus Q')
    {i : J} (hi : i ∈ s) : c i ∈ LaurentPolynomial.nonneg ℤ := by
  classical
  obtain ⟨B⟩ := exists_shiftBoxes hb
  have hseed := exists_isTriangulationSeed hb hι
  choose col hcol using exists_hasNormalColour_single B
  obtain ⟨e, -, hcomp, hle⟩ := exists_localized_embedding hb hι hQ
  have hmem : ι.range ≤ Q.quantumUpperClusterAlgebra :=
    hcomp ▸ (AlgHom.range_comp_le_range _ e).trans hle
  set m : J → Fin T.numEdges → ℤ := fun j => (X j).colouredExponent T (col T (X j))
  have hθ : ∀ j, Q.IsThetaFunction (m j) (ι ((X j).quantumBracelet ℤ[T;T⁻¹] halfVariable)) :=
    fun j => (X j).isThetaFunction_quantumBracelet hb hι hQ (hcol T (X j))
  obtain ⟨K₀, hK₀⟩ := exists_coeff_eq_ite s (fun j _ => hθ j) (fun j _ => hmem ⟨_, rfl⟩) (m i)
  obtain ⟨K₁, hK₁, hK⟩ := exists_tropicalSteps_smul_add_one_nonneg hb (hasExchangeFlips hb) hseed
    hseed hQ (m i)
  obtain ⟨T', σ, Q', x', hm, hsteps, hx'⟩ :=
    hK (K₁ * (K₀.toNat + 1)) (Nat.mul_pos hK₁ (Nat.succ_pos _)) (dvd_mul_right _ _)
  obtain ⟨Q₁, h₁⟩ := hseed T'
  have hexp : ∀ j, ∃ m' P', Q'.IsPointedExpansion m' P'
      (ι ((X j).quantumBracelet ℤ[T;T⁻¹] halfVariable)) := fun j => by
    obtain ⟨P, hP, -⟩ :=
      ((X j).isThetaFunction_quantumBracelet hb hι h₁ (hcol T' (X j))).isPointedExpansion
    exact ⟨_, _, hm.isPointedExpansion h₁ hP⟩
  obtain ⟨a, ha⟩ := hK₀ _ (by
    have : K₀ ≤ K₀.toNat := Int.self_le_toNat _
    push_cast
    nlinarith) Q' x' hsteps hx' fun j _ => hexp j
  choose L hL using fun j =>
    let ⟨m', P', h⟩ := hexp j
    let ⟨L, hL, _⟩ := exists_coeff_eq_weylCoeff h.isExpansion
    (⟨L, hL⟩ : ∃ L : (Fin T.numEdges → ℤ) →₀ ℤ[T;T⁻¹],
      Finsupp.linearCombination ℤ[T;T⁻¹] Q'.M L =
        ι ((X j).quantumBracelet ℤ[T;T⁻¹] halfVariable))
  obtain ⟨L₀, hL₀, e₀⟩ := positiveTorus_le hm h₁ (hpos T' Q₁ h₁)
  obtain rfl : L₀ = ∑ j ∈ s, c j • L j :=
    Q'.linearIndependent_M.finsuppLinearCombination_injective <| by
      rw [e₀, map_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul, hL]
  have h := hL₀ a
  rwa [Finsupp.finsetSum_apply, Finset.sum_eq_single i, Finsupp.smul_apply, ha i hi _ (hL i),
    if_pos rfl, smul_eq_mul, mul_one] at h
  · intro j hj hji
    rw [Finsupp.smul_apply, ha j hj _ (hL j), if_neg, smul_zero]
    exact fun h => hji (hX hj hi (hι.1 ((h ▸ hθ j).unique (hθ i))))
  · exact fun h => absurd hi h

/-- **Positivity of the bracelets.** On a surface with a triangulation, if the product of two
bracelets is a combination of different bracelets, the coefficients are Laurent polynomials in `v`
with nonnegative coefficients. -/
theorem coeff_mem_nonneg_of_quantumBracelet_mul (hb : S.BoundaryMarked) (T : IdealTriangulation S)
    {J : Type*} {s : Finset J} {X : J → IntegerLamination S}
    (hX : Set.InjOn (fun j => (X j).quantumBracelet ℤ[T;T⁻¹] halfVariable) s) {c : J → ℤ[T;T⁻¹]}
    {Y Z : IntegerLamination S}
    (h : Y.quantumBracelet ℤ[T;T⁻¹] halfVariable * Z.quantumBracelet ℤ[T;T⁻¹] halfVariable =
      ∑ j ∈ s, c j • (X j).quantumBracelet ℤ[T;T⁻¹] halfVariable) {i : J} (hi : i ∈ s) :
    c i ∈ LaurentPolynomial.nonneg ℤ := by
  obtain ⟨D, _, _, ι, Q, hι, hQ⟩ :=
    exists_fractionDivisionRing_seed hb T (halfVariable : ℤ[T;T⁻¹]ˣ)
  refine coeff_mem_nonneg_of_mem_positiveTorus hb hι hQ hX (fun T' Q' hQ' => ?_) hi
  rw [← h, map_mul]
  exact Subsemiring.mul_mem _ (quantumBracelet_mem_positiveTorus hQ' Y)
    (quantumBracelet_mem_positiveTorus hQ' Z)

/-- The same for the set of the bracelets: a product of two that lies in their span is a
combination with positive coefficients. -/
theorem exists_nonneg_quantumBracelet_mul (hb : S.BoundaryMarked) (T : IdealTriangulation S)
    {A : Set (MullerAlgebra S ℤ[T;T⁻¹] halfVariable)}
    (hA : A = Set.range fun X : IntegerLamination S => X.quantumBracelet ℤ[T;T⁻¹] halfVariable)
    (x y : A) (h : (x * y : MullerAlgebra S ℤ[T;T⁻¹] halfVariable) ∈ Submodule.span ℤ[T;T⁻¹] A) :
    ∃ m : A →₀ ℤ[T;T⁻¹], (∀ z, m z ∈ LaurentPolynomial.nonneg ℤ) ∧
      (x * y : MullerAlgebra S ℤ[T;T⁻¹] halfVariable) = m.sum fun z c => c • z.1 := by
  have hex : ∀ z : A, ∃ X : IntegerLamination S, X.quantumBracelet _ halfVariable = z.1 := fun z =>
    hA ▸ z.2
  choose X hX using hex
  obtain ⟨m, hm⟩ := (Finsupp.mem_span_iff_linearCombination _ _ _).1 h
  rw [Finsupp.linearCombination_apply] at hm
  refine ⟨m, fun z => ?_, hm.symm⟩
  by_cases hz : z ∈ m.support
  · refine coeff_mem_nonneg_of_quantumBracelet_mul hb T (Y := X x) (Z := X y) (X := X)
      (s := m.support) (fun a _ b _ hab => Subtype.ext ?_) ?_ hz
    · simpa only [hX] using hab
    · simp only [hX]
      exact hm.symm
  · rw [Finsupp.notMem_support_iff.1 hz]
    exact Subsemiring.zero_mem _

end FurtherProofs

end
