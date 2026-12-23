/-
Proof that the coefficients of the quantum knot invariants are Vassiliev invariants.
-/
import Canon.QuantumInvariant.FiniteType.Statements
import Canon.Lemmas.QuantumInvariant.KnotValueUnique
import Canon.Lemmas.QuantumInvariant.KnotValueExists
import Canon.Lemmas.QuantumInvariant.CrossingChangeCongruence
import Canon.Lemmas.Vassiliev.SingularCriterion
import Canon.Lemmas.Vassiliev.SingularAlexander
import Canon.Lemmas.Braid.MarkedWordSum
import Canon.Lemmas.Braid.MarkedWordOfWord
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.LaurentSubalgebra
import Canon.Lemmas.MelvinMorton.FiniteType

/-!
# Proof: coefficients of quantum invariants are Vassiliev invariants

The proof follows the argument for the Jones polynomial, with the state sum on closed braids in
place of the skein relation.

* Every knot has a value of the quantum invariant
  (`QuantumInvariant.IsKnotValue.exists_of_isDominant`): the irreducible module of a dominant
  highest weight has finite dimension, and the knot is isotopic to a closed braid.
* Every value of the quantum invariant of a knot is the deframed state sum of the irreducible
  module on any braid word whose closure is the knot
  (`QuantumInvariant.IsKnotValue.eq_deframe_wordTrace`), and it is the value of a Laurent
  polynomial in `X` with integer coefficients.
* A singular knot with `k` double points has a positive resolution by the closures of one braid
  word with `k` marked letters (`Vassiliev.exists_markedWord_isPositiveResolution_of_knot`).
* The braiding and its inverse are congruent modulo `X - 1` on the lattice of divided powers
  (`QuantumGroup.congruentMod_braiding`), so the alternating sum of the state sums over the
  resolutions of a marked word is divisible by `(X - 1) ^ k`
  (`QuantumInvariant.exists_altSum_wordTrace_eq`).
* After the substitution `X = e ^ (h / (2 D))` a Laurent polynomial divisible by `(X - 1) ^ k`
  has no coefficients below `h ^ k` (`ColoredJones.coeff_expExpansion_eq_zero_of_mem_ker_pow`).
-/

open scoped Manifold

namespace QuantumInvariant

open QuantumGroup

/-- **Coefficients of quantum invariants are Vassiliev invariants** (Birman–Lin, Bar-Natan).

Route: the argument of the source, the one of its Theorem 3.6.1 for the Jones polynomial: the
R-matrix and its inverse are congruent modulo `h`, here the braiding and its inverse modulo `X - 1`
on the lattice of divided powers (`QuantumGroup.congruentMod_braiding`), so the alternating sum over
`k` crossing changes is divisible by `(X - 1) ^ k` (`QuantumInvariant.exists_altSum_wordTrace_eq`)
and has no terms below `h ^ k` (`ColoredJones.coeff_expExpansion_eq_zero_of_mem_ker_pow`).
Departures: the invariant is the state sum on closed braids over `ℚ(X)`, so a singular knot is
presented by a braid word with marked letters
(`Vassiliev.exists_markedWord_isPositiveResolution_of_knot`,
`Knot.Link.isVassilievOfOrderLE_of_exists_isPositiveResolution`); and what the source takes from the
construction of the invariant is proved: every knot has a value
(`QuantumInvariant.IsKnotValue.exists_of_isDominant`, from the irreducible module of finite
dimension `QuantumInvariant.exists_isHighestWeightSum_const` and Alexander's theorem), and the state
sum is an invariant of the knot (`QuantumInvariant.IsKnotValue.eq_deframe_wordTrace`, from
`Braid.markovEquiv_of_equivalent_closures`, `QuantumInvariant.trace_wordOp_eq_of_markovEquiv` and
`QuantumGroup.isBraiding_braiding`). -/
theorem exists_isVassilievOfOrderLE_coeff_isKnotValue_proved {I : Type*} [Fintype I]
    [DecidableEq I] (C : CartanDatum I) (hC : C.IsFiniteType) (wt : I → ℤ)
    (hwt : C.IsDominant wt) :
    ∃ θ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 → LaurentPolynomial ℤ,
      (∀ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (x : RatFunc ℚ),
        IsKnotValue C (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) wt K x ↔
          x = LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
            (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) (θ K)) ∧
        ∀ n : ℕ, Knot.Link.IsVassilievOfOrderLE n fun K =>
          PowerSeries.coeff n
            (PowerSeries.rescale (1 / (2 * (C.index : ℚ)))
              (LaurentPolynomial.expSubstB (θ K))) := by
  classical
  simp only [LaurentPolynomial.rescale_expSubst]
  set X : (RatFunc ℚ)ˣ := Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero with hX
  have hs : ¬ IsOfFinOrder X := fun h => by
    obtain ⟨k, hk, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    rw [← zpow_natCast] at h1
    exact hk.ne' (by exact_mod_cast ratFuncX_zpow_eq_one (F := ℚ) k h1)
  have hq := pow_index_pow_ne_one C X hC hs
  -- every knot has a value
  have hex := IsKnotValue.exists_of_isDominant C X hC hs hwt
  -- the irreducible module of the highest weight and a longest word
  obtain ⟨N, ρ', hN, hρ'⟩ := exists_isHighestWeightSum_const C X hC hq hwt
  obtain ⟨w₀, hw₀⟩ := hC.exists_isLongestWord
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  -- the deframed state sum of the module, a Laurent polynomial on every word
  have hP : ∀ (m : ℕ) (u : List (Fin (m - 1) × Bool)), ∃ p : LaurentPolynomial ℤ,
      IsKnotValue.deframe C X wt (wordWrithe u) (wordTrace C X ρ' w₀ u) =
        LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) X p := by
    intro m u
    obtain ⟨q, hq⟩ := exists_altSum_wordTrace_eq C wt ρ' hρ' w₀ hw₀
      (Braid.MarkedWord.ofWord u) (Braid.MarkedWord.isMarked_ofWord u)
    rw [Braid.MarkedWord.altSum_ofWord, pow_zero, one_mul] at hq
    exact ⟨q, hq⟩
  choose P hP using hP
  have hinj : Function.Injective
      (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) X) := by
    intro p p' hpp'
    apply laurentAEval_injective (R₀ := ℤ) X transcendental_int_ratFunc_X
    change LaurentPolynomial.eval₂ (algebraMap ℤ (RatFunc ℚ)) X p =
      LaurentPolynomial.eval₂ (algebraMap ℤ (RatFunc ℚ)) X p'
    rw [show algebraMap ℤ (RatFunc ℚ) = Int.castRingHom (RatFunc ℚ) from RingHom.ext_int _ _]
    exact hpp'
  -- Alexander's theorem
  have hbraid : ∀ κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      ∃ (m : ℕ) (u : List (Fin (m - 1) × Bool)),
        Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk u)) κ := by
    intro κ
    obtain ⟨κ₁, h01, hbr⟩ := κ.exists_isotopic_braided
    obtain ⟨m, β, w, L₀, rfl, hw, hiso⟩ := Braid.IsBraided.exists_isClosure hbr
    exact ⟨m, w, w, L₀, rfl, hw, hiso.trans h01.symm⟩
  choose m u hu using hbraid
  -- every value of a knot is the value of the Laurent polynomial of its word
  have hval : ∀ (κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (x : RatFunc ℚ),
      IsKnotValue C X wt κ x →
        x = LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) X (P (m κ) (u κ)) := by
    intro κ x hx
    rw [← hP]
    exact IsKnotValue.eq_deframe_wordTrace C X wt hx ρ' hρ' w₀ hw₀ (u κ) (hu κ)
  -- the state sums of all the words that close to one knot agree
  have hθ : ∀ (κ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (m' : ℕ)
      (u' : List (Fin (m' - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk m' (FreeGroup.mk u')) κ → P m' u' = P (m κ) (u κ) := by
    intro κ m' u' h'
    obtain ⟨x, hx⟩ := hex κ
    apply hinj
    rw [← hP, ← hP, ← IsKnotValue.eq_deframe_wordTrace C X wt hx ρ' hρ' w₀ hw₀ u' h',
      ← IsKnotValue.eq_deframe_wordTrace C X wt hx ρ' hρ' w₀ hw₀ (u κ) (hu κ)]
  refine ⟨fun κ => P (m κ) (u κ), fun K x => ⟨hval K x, ?_⟩, fun n => ?_⟩
  · rintro rfl
    obtain ⟨x, hx⟩ := hex K
    rw [← hval K x hx]
    exact hx
  have hiso : ∀ L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, L.IsotopicB L' →
      PowerSeries.coeff n (LaurentPolynomial.expExpansion (1 / (2 * (C.index : ℚ)))
        (P (m L) (u L))) =
      PowerSeries.coeff n (LaurentPolynomial.expExpansion (1 / (2 * (C.index : ℚ)))
        (P (m L') (u L'))) := by
    intro L L' hLL'
    have h1 : Braid.IsClosure (Braid.BraidGroup.mk (m L) (FreeGroup.mk (u L))) L' := by
      obtain ⟨w, L₁, h1, h2, h3⟩ := hu L
      exact ⟨w, L₁, h1, h2, h3.trans hLL'⟩
    rw [hθ L' _ _ h1]
  refine Knot.Link.isVassilievOfOrderLE_of_exists_isPositiveResolution n _ hiso ?_
  intro k K hk
  obtain ⟨T, m', w, hT, hw, hcl⟩ := Vassiliev.exists_markedWord_isPositiveResolution_of_knot K
  refine ⟨T, hT, ?_⟩
  have hval' : ∀ ε : Fin k → Bool,
      PowerSeries.coeff n (LaurentPolynomial.expExpansion (1 / (2 * (C.index : ℚ)))
        (P (m (T ε)) (u (T ε)))) =
      PowerSeries.coeff n (LaurentPolynomial.expExpansion (1 / (2 * (C.index : ℚ)))
        (P m' (w.resolve ε))) := fun ε => by rw [hθ (T ε) m' _ (hcl ε)]
  simp only [hval']
  obtain ⟨q, hq⟩ := exists_altSum_wordTrace_eq C wt ρ' hρ' w₀ hw₀ w hw
  have h2 : w.altSum (P m') = (LaurentPolynomial.T 1 - 1) ^ k * q := by
    apply hinj
    rw [← hq]
    refine (Braid.MarkedWord.altSum_map (LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ))
      X).toAddMonoidHom (P m') w).symm.trans ?_
    congr 1
    funext u'
    exact (hP m' u').symm
  have h3 := Braid.MarkedWord.altSum_map
    ((PowerSeries.coeff (R := ℚ) n).toAddMonoidHom.comp
      (LaurentPolynomial.expExpansion (1 / (2 * (C.index : ℚ)))).toAddMonoidHom) (P m') w
  refine h3.trans ?_
  rw [h2]
  refine ColoredJones.coeff_expExpansion_eq_zero_of_mem_ker_pow _ ?_ hk
  refine Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow ?_ _)
  rw [RingHom.mem_ker]
  simp

end QuantumInvariant
