import Canon.Lemmas.TopologicalTheories.Subfactor.Quotient.WordCount
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.FlipQuotientModel
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.UnitProjection

/-!
# The second quotient of `A₃ * A₄` is not self-dual

The flip quotient has a projection of the weight of a Jones projection other than it in `A 0 2`,
from its intermediate factor of index `2`, and none in `A 1 3`, only the identity fixing the small
factor. So it differs from its dual and from every inclusion with an intermediate factor of index
`2` at the top, such as the tensor product. Its algebra `A 0 4` has dimension at least `45`, one
more than the forty-four words.

## Main results

* `FarTopology.Subfactor.le_finrank_alg_four_of_not_word`
* `FarTopology.Subfactor.exists_flipQuotient_unitProjection`
* `FarTopology.Subfactor.not_haveIsomorphicStandardInvariants_dual`
-/

open VonNeumannAlgebra (jonesIndex)
open Subfactor SmallIndexSubfactors

universe u v

namespace FarTopology.Subfactor

/-- **More than the words.** An intermediate factor of index `2` over the bottom with an element of
the fourth relative commutant that is no word makes `A 0 4` at least `45`-dimensional. -/
theorem le_finrank_alg_four_of_not_word {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {P Q R : VonNeumannAlgebra K} (hQ : Q.IsIIOneFactor)
    (hPQ : P ≤ Q) (hQR : Q ≤ R) {r : ℝ} (hr1 : 1 < r) (hr2 : r ≠ 2) (h2 : jonesIndex P Q = 2)
    (hr : jonesIndex Q R = ENNReal.ofReal r)
    (hw : ∀ (B : Type (max u v)) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
      (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) (S : ℕ → StarSubalgebra ℂ B)
      (f : ℕ → B), IsJonesTower P R T e tr → IsIntermediateTower P Q R T e tr S f →
        ∃ q z : B, (∀ k, 1 ≤ k → k < 4 → q * f k = 0) ∧
          z ∈ relativeCommutant (T 0) (T 4) ∧ ∀ c : ℂ, q * z ≠ c • q)
    {𝔄 : Type v} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    {G : CommutingSquareLattice 𝔄} (hG : IsStandardInvariant P R G) :
    45 ≤ Module.finrank ℂ (G.alg 0 4) := by
  obtain ⟨-, B, _, _, _, _, T, e, tr, hT, φ, hφ, -⟩ := hG
  have hr0 : 0 < r := one_pos.trans hr1
  have ha : 0 < √r := Real.sqrt_pos.2 hr0
  have hb : 0 < √2 := by positivity
  have h2' : jonesIndex P Q = ENNReal.ofReal ((√2) ^ 2) := by
    rw [h2, Real.sq_sqrt two_pos.le]; norm_num
  have hr' : jonesIndex Q R = ENNReal.ofReal ((√r) ^ 2) := by rw [hr, Real.sq_sqrt hr0.le]
  obtain ⟨S, f, hI⟩ := Intermediate.exists_isIntermediateTower hQ hPQ hQR ha hb h2' hr' hT
  obtain ⟨ρ, hs, hρ⟩ :=
    Intermediate.exists_isSequence_of_isIntermediateTower hQ ha hb h2' hr' hT hI
  obtain ⟨q, z, hq, hz, hne⟩ := hw B T e tr S f hT hI
  have hρe : ∀ k, Even k → ρ k = ((r⁻¹ : ℝ) : ℂ) := fun k hk => by
    rw [hρ, if_pos hk, Real.sq_sqrt hr0.le]
  have hρ1 : ρ 1 = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [hρ, if_neg (by decide), Real.sq_sqrt two_pos.le]
  have hτ : tr (e 1) = (((r * 2)⁻¹ : ℝ) : ℂ) := by
    rw [Intermediate.tr_e_one_eq hQ hPQ hQR h2' hr' hT, mul_pow, Real.sq_sqrt hr0.le,
      Real.sq_sqrt two_pos.le]
  obtain ⟨w, hwmem, hwind⟩ := exists_linearIndependent_of_not_word hT.isAlgebraic hs
    (by rw [hρe 0 ⟨0, rfl⟩, hτ, ne_eq, Complex.ofReal_inj, inv_inj]; intro h; linarith)
    (by rw [hρe 0 ⟨0, rfl⟩, ne_eq, Complex.ofReal_eq_one, inv_eq_one]; exact hr1.ne')
    (by rw [hρ1, ne_eq, Complex.ofReal_eq_one]; norm_num)
    (by
      rw [hρ1, hρe 0 ⟨0, rfl⟩, hτ, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_mul, ne_eq, Complex.ofReal_inj]
      field_simp
      intro h; exact hr2 (by linarith))
    (by rw [hρe 2 ⟨1, rfl⟩, ne_eq, Complex.ofReal_eq_one, inv_eq_one]; exact hr1.ne')
    hq hz hne
  have hU : ∀ z, z ∈ relativeCommutant (T 0) (T 4) →
      z ∈ (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B) := fun z hz =>
    le_iSup (fun j => relativeCommutant (T 0) (T j)) 4 hz
  let v : Fin 45 → G.alg 0 4 := fun i => ⟨φ.symm ⟨w i, hU _ (hwmem i)⟩, (hφ 0 4 _).2 (by
    rw [φ.apply_symm_apply]; exact hwmem i)⟩
  have hv : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff] at hwind ⊢
    refine fun g hg => hwind g ?_
    have h1 := congrArg (fun y : G.alg 0 4 => ((φ y : _) : B)) hg
    simpa [v, map_sum, map_smul] using h1
  have := G.alg_finite 0 4
  simpa using hv.fintype_card_le_finrank

/-- **The second quotient with its invariant.** An inclusion of index `3 + √5`, not
Temperley–Lieb–Jones, every standard invariant of which has the projection in `A 0 2`, none in
`A 1 3` and `A 0 4` of dimension at least `45`, and with an intermediate tower whose words do not
fill the fourth relative commutant. -/
theorem exists_flipQuotient_unitProjection :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (P R : VonNeumannAlgebra K), P.IsIIOneFactor ∧ R.IsIIOneFactor ∧ IsIrreducible P R ∧
        jonesIndex P R = ENNReal.ofReal (3 + √5) ∧ 5 < jonesIndex P R ∧
        jonesIndex P R ≤ ENNReal.ofReal (21 / 4) ∧ ¬ IsTemperleyLiebJones P R ∧
        (∀ (𝔄 : Type v) [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
          (G : CommutingSquareLattice 𝔄), IsStandardInvariant P R G →
            HasUnitProjection G 0 ∧ ¬ HasUnitProjection G 1 ∧
              45 ≤ Module.finrank ℂ (G.alg 0 4)) ∧
        ∃ Q : VonNeumannAlgebra K, Q.IsIIOneFactor ∧ P ≤ Q ∧ Q ≤ R ∧ jonesIndex P Q = 2 ∧
          jonesIndex Q R = ENNReal.ofReal ((3 + √5) / 2) ∧
          ∀ (B : Type (max u v)) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
            (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ) (S : ℕ → StarSubalgebra ℂ B)
            (f : ℕ → B), IsJonesTower P R T e tr → IsIntermediateTower P Q R T e tr S f →
              ∃ q z : B, (∀ k, 1 ≤ k → k < 4 → q * f k = 0) ∧
                z ∈ relativeCommutant (T 0) (T 4) ∧ ∀ c : ℂ, q * z ≠ c • q := by
  obtain ⟨K, _, _, _, P, Q, R, hP, hQ, hR, hPQ, hQR, h2, hr, hirr, hidx, h5, h21, hT, hsym,
    hword⟩ := exists_flipQuotient.{u, max u v}
  refine ⟨K, inferInstance, inferInstance, inferInstance, P, R, hP, hR, hirr, hidx, h5, h21, hT,
    fun 𝔄 _ _ _ _ G hG => ⟨?_, fun h => ?_, ?_⟩, Q, hQ, hPQ, hQR, h2, hr, hword⟩
  · exact hasUnitProjection_zero_of_intermediate hP hQ hR hPQ hQR (by positivity) h2 hr hG
  · obtain ⟨θ, hθ, x, hx⟩ := exists_symmetry_of_hasUnitProjection hirr hG h
    exact hx (hsym θ hθ x)
  · have h5' : 1 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    exact le_finrank_alg_four_of_not_word hQ hPQ hQR (by linarith) (by linarith) h2 hr hword hG

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}
  {𝔄 : Type v} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {G : CommutingSquareLattice 𝔄}

/-- An inclusion with the projection in `A 0 2` and none in `A 1 3` is not self-dual. -/
theorem not_haveIsomorphicStandardInvariants_dual (hG : IsStandardInvariant N M G)
    (h0 : HasUnitProjection G 0) (h1 : ¬ HasUnitProjection G 1)
    (hd : HaveDualStandardInvariants N M P Q) :
    ¬ HaveIsomorphicStandardInvariants N M P Q := fun e => by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, G₁, G₂, h₁, h₂, d⟩ := hd
  exact h1 (((hasUnitProjection_iff_of_isDual d).1 ((hasUnitProjection_congr e hG h₂ 0).1
    h0)).of_isomorphic (standardInvariant_isomorphic h₁ hG))

end FarTopology.Subfactor
