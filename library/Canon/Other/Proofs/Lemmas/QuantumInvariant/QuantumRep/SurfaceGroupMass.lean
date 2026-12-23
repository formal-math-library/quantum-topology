import Canon.Other.Proofs.Lemmas.CharacterVariety.SeedRank
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.LetterWord
import Canon.Other.Proofs.Lemmas.LinearAlgebra.BandedFamily.Word
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Comb.Colourings
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CyclicExpansion.MassBound
import Canon.Other.Proofs.Lemmas.QuantumInvariant.NormalisedTraceConjugate
import Canon.Other.Proofs.QuantumInvariant.WRT.TracePolynomial

/-!
# A banded push forbids a trace polynomial of two units

Suppose that at arbitrarily large levels an operator of finite order on a space about `j + 1` times
as large as that of the closed surface has the normalised trace of a diagram, and acts on a family
of vectors indexed by the colourings of combs as one banded operator whose binomials have blocks
of nearly full rank. Then the trace polynomial of the diagram is zero or a monomial with unit
coefficient.

## Main results

* `Canon.QuantumRep.isUnit_of_actsAt_banded`
* `Canon.QuantumRep.isUnit_of_letterOperators`: the same from the operators of the letters of a
  word that the free group does not kill.
-/

noncomputable section

open scoped LaurentPolynomial
open Canon.BandedFamily

namespace Canon.QuantumRep

open StrandShift
open TL (petalMultiplicity)

/-- The polynomial of a diagram whose normalised traces are those of finite order operators acting
as a banded family with blocks of nearly full rank is a unit. -/
theorem isUnit_of_actsAt_banded {D : LinkDiagram} {S : Finset D.Component} {n j g : ℕ}
    {P : ℤ[T;T⁻¹]} (hP : D.IsTracePolynomial S n P) (hP0 : P ≠ 0) (hg : 2 ≤ g) (hj : Even j)
    (hj0 : 1 ≤ j) (k : ℤ) (F : BandedFamily (CombIndex g) (Fin (j + 1))) (w : ℕ)
    (hblock : ∀ es : List ℤ, ∀ N > 0, ∀ ε > 0, ∀ L₀ : ℕ, ∃ (σ₀ : CombIndex g → ℤ) (L : ℕ), L₀ ≤ L ∧
      (∀ σ ∈ cube σ₀ L, MvPolynomial.aeval (point (RatFunc.X : RatFunc ℂ) σ)
        (binomialFamily F N es).den ≠ 0) ∧
      (((j + 1 : ℕ) : ℝ) - 1 - ε) * (L : ℝ) ^ Fintype.card (CombIndex g) ≤
        ((binomialFamily F N es).block σ₀ L).rank)
    (hlevel : ∀ r₁ : ℕ, ∃ r ≥ r₁, ∃ A : ℂˣ, IsPrimitiveRoot A (4 * r) ∧
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
        (U : Module.End ℂ W) (e : (CombIndex g → ℤ) → Fin (j + 1) → W),
        IsOfFinOrder U ∧
        (∀ t : ℂ, D.IsNormalisedTrace S n (2 * r) A t → t = ((A ^ k : ℂˣ) : ℂ) *
          LinearMap.trace ℂ W U /
            ((∑ a : Fin g → Fin (r - 1), petalMultiplicity (r - 2) (fun i => (a i : ℕ)) 0 : ℕ) : ℂ)) ∧
        Module.finrank ℂ W ≤
          ∑ a : Fin g → Fin (r - 1), petalMultiplicity (r - 2) (fun i => (a i : ℕ)) j ∧
        LinearIndependent ℂ (fun x : combPoints g j r w × Fin (j + 1) => e x.1 x.2) ∧
        ∀ σ ∈ combPoints g j r w, F.ActsAt e U A σ) :
    IsUnit P := by
  by_contra hP1
  obtain ⟨t, ht, hexp⟩ := hP
  refine (CyclicExpansion.two_le_sum_abs_coeff hP0 hP1).not_gt ?_
  set es : List ℤ := P.coeff.support.toList.map fun l => l - k with hes
  obtain ⟨c, hc, hbounds⟩ := exists_combPoints_bounds (j := j) hg hj w
  refine CyclicExpansion.sum_abs_coeff_lt_two hexp k (j + 1) (by omega)
    (fun N => binomialFamily F N es) (fun N => (es.length + 1) * (N * F.radius)) 1 hc
    (fun N hN ε hε L₀ => hblock es N hN ε hε L₀) fun N _ ε hε M r₁ => ?_
  obtain ⟨r₀, hr₀⟩ := hbounds ε hε M
  obtain ⟨r, hr, A, hA, W, i₁, i₂, i₃, U, e, hU, htr, hdim, hli, hact⟩ :=
    hlevel (max (max r₀ r₁) 3)
  obtain ⟨hcD, hW, hB, hint⟩ := hr₀ r (le_of_max_le_left (le_of_max_le_left hr))
  have hcard : Fintype.card (CombIndex g) = 3 * g - 3 := card_combIndex hg
  have hr3 : 3 ≤ r := le_of_max_le_right hr
  refine ⟨r, le_of_max_le_right (le_of_max_le_left hr), A, hA, W, i₁, i₂, i₃, U,
    ((∑ a : Fin g → Fin (r - 1), petalMultiplicity (r - 2) (fun i => (a i : ℕ)) 0 : ℕ) : ℝ), e,
    combPoints g j r w, hU, fun τ => ?_, ?_, ?_, ?_, hli, fun σ hσ => ?_, hint⟩
  · have hA2 : IsPrimitiveRoot A (2 * (2 * r)) := by rwa [← mul_assoc]
    have hp : 6 ≤ 2 * r ∧ Even (2 * r) := ⟨by omega, even_two_mul r⟩
    simpa using LinkDiagram.normalisedTrace_map_eq (fun b hb => ht _ hp.1 hp.2 b hb) hA2
      (htr _ (ht _ hp.1 hp.2 A hA2)) τ
  · rwa [hcard]
  · refine (Nat.cast_le.2 hdim).trans ?_
    rw [hcard]
    exact_mod_cast hW
  · intro σ hσ i
    simpa using hB σ hσ i
  · have hprod : ∏ l ∈ P.coeff.support,
        (Polynomial.X ^ N - Polynomial.C ((A ^ ((l - k) * N) : ℂˣ) : ℂ)) =
          (es.map fun x : ℤ => Polynomial.X ^ N - Polynomial.C ((A : ℂ) ^ (x * (N : ℤ)))).prod := by
      rw [hes, List.map_map, ← Finset.prod_map_toList]
      simp [Function.comp_def]
    rw [hprod]
    refine ActsAt.binomialFamily A.ne_zero N es fun τ hτ => hact τ (hσ τ fun i => ?_)
    exact_mod_cast hτ i

/-- The polynomial of a diagram is a unit if at arbitrarily large levels a petal model has
operators of the letters whose product along a word, with free image other than one, has finite
order and the normalised trace of the diagram. -/
theorem isUnit_of_letterOperators {D : LinkDiagram} {S : Finset D.Component} {n j g : ℕ}
    {P : ℤ[T;T⁻¹]} (hP : D.IsTracePolynomial S n P) (hP0 : P ≠ 0) (hg : 2 ≤ g) (hj : Even j)
    (hj0 : 1 ≤ j) (k : ℤ) (e : Fin g → Bool → ℤ) (he : ∀ i pos, Even (e i pos))
    (ps : List ((Fin g × Bool) × List (Fin g × ℤ)))
    (hps : (ps.map fun p => (HandleLetter.upper p.1.1 p.1.2 : HandleLetter g).freeImage).prod ≠ 1)
    (hlevel : ∀ w₀ r₁ : ℕ, ∃ r ≥ r₁, ∃ A : ℂˣ, IsPrimitiveRoot A (4 * r) ∧
      ∃ (δ : ℂ) (R : Type) (_ : Ring R) (_ : Algebra ℂ R) (Sh : StrandShift δ R) (W : Type)
        (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
        (M : Sh.PetalModel j g W) (U : Fin g → Bool → Module.End ℂ W)
        (Dt : Fin g → (Module.End ℂ W)ˣ),
        δ = -qInt (A ^ 2) 2 ∧ (∀ a x, M.v a (Sh.projection (A ^ 2) j * x) = M.v a x) ∧
        (∀ i pos σ, IsInterior j r w₀ σ → ∀ l, U i pos (combVector M A σ l) =
          ((A ^ e i pos : ℂˣ) : ℂ) • M.v ((HandleLetter.upper i pos).colours j (petalColours σ))
            (Sh.letterMove A j (petalColours σ) (.upper i pos) *
              Sh.comb (A ^ 2) j σ l (2 * g))) ∧
        (∀ m σ, IsInterior j r 0 σ → ∀ l, (Dt m : Module.End ℂ W) (combVector M A σ l) =
          ((-1 : ℂ) ^ σ (.inl m) * (A : ℂ) ^ (σ (.inl m) ^ 2 + 2 * σ (.inl m))) •
            combVector M A σ l) ∧
        IsOfFinOrder (ps.map (letterOperator U Dt)).prod ∧
        (∀ t : ℂ, D.IsNormalisedTrace S n (2 * r) A t → t = ((A ^ k : ℂˣ) : ℂ) *
          LinearMap.trace ℂ W (ps.map (letterOperator U Dt)).prod /
            ((∑ a : Fin g → Fin (r - 1), petalMultiplicity (r - 2) (fun i => (a i : ℕ)) 0 : ℕ) : ℂ)) ∧
        Module.finrank ℂ W ≤
          ∑ a : Fin g → Fin (r - 1), petalMultiplicity (r - 2) (fun i => (a i : ℕ)) j ∧
        ∀ w : ℕ, LinearIndependent ℂ
          (fun x : combPoints g j r w × Fin (j + 1) => combVector M A x.1 x.2)) :
    IsUnit P := by
  obtain ⟨T, w₀, hlim, -, hact⟩ := exists_wordFamily hj hg e he
  set w := w₀ + 7 * wordRadius (ps.map (conjugatedLetter T)) with hw
  have hfst : (ps.map fun p => (conjugatedLetter T p,
      (HandleLetter.upper p.1.1 p.1.2 : HandleLetter g))).map Prod.fst =
      ps.map (conjugatedLetter T) := by
    simp [List.map_map, Function.comp_def]
  refine isUnit_of_actsAt_banded hP hP0 hg hj hj0 k (wordFamily (ps.map (conjugatedLetter T))) w
    (fun es => ?_) fun r₁ => ?_
  · rw [← hfst]
    refine CharacterVariety.exists_block_rank_seed hg hj _ (fun p hp => ?_) ?_ es
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
      exact ⟨w₀, fun r σ hσ => hlim q _ _ r σ hσ⟩
    · rwa [List.map_map]
  · obtain ⟨r, hr, A, hA, δ, R, i₁, i₂, Sh, W, i₃, i₄, i₅, M, U, Dt, hδ, hM, hU, hDt, hfin, htr,
      hdim, hli⟩ := hlevel w₀ (max r₁ 3)
    have hr3 : 3 ≤ r := le_of_max_le_right hr
    have hA' : IsPrimitiveRoot (A : ℂ) (4 * r) := IsPrimitiveRoot.coe_units_iff.2 hA
    refine ⟨r, le_of_max_le_left hr, A, hA, W, i₃, i₄, i₅, _, combVector M A, hfin, htr, hdim,
      hli w, fun σ hσ => ?_⟩
    refine hact A δ R Sh r hδ (hA'.pow_ne_one_of_pos_of_lt (by omega) (by omega))
      (fun d hd hdr => qInt_ne_zero_of_isPrimitiveRoot_sq (m := r) ?_ hd hdr) W M hM U Dt hU hDt ps σ
      (by classical exact (Finset.mem_filter.1 hσ).2)
    rw [Units.val_pow_eq_pow_val, ← pow_mul]
    exact hA'.pow (by omega) rfl

end Canon.QuantumRep

end
