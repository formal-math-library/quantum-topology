import Canon.Soergel.EulerCharacteristic.Statements
import Canon.Lemmas.PLMarkov.ClosedBraidWords
import Canon.Lemmas.Soergel.EulerFinite
import Canon.Lemmas.Soergel.EulerHomfly

/-!
# The Euler characteristic of triply graded homology is the HOMFLY-PT polynomial: proof

The triply graded homology of the Rouquier complex of a braid word is finite in the sense needed
to form its Euler characteristic; the Euler characteristic, normalised by the number of strands
and the exponent sum, is `(a - a⁻¹) / (q - q⁻¹)` times the HOMFLY-PT polynomial of the closure at
`z = q - q⁻¹`; and it is the same for two words whose braids have equivalent closures.
-/

namespace Soergel

open LaurentPolynomial

open scoped Manifold

attribute [local instance 100000] chartedSpaceSelf

/-- **The Euler characteristic of triply graded homology is the HOMFLY-PT polynomial.**  Let
`w` be a braid word on `n ≥ 1` strands, with exponent sum `e`, and let `H^{i,p,k}` be the part
of Hochschild degree `i`, polynomial degree `p` and cohomological degree `k` of the triply
graded homology of the Rouquier complex of `w` over `ℚ`.  Every `H^{i,p,k}` is a
finite-dimensional vector space; for each `p` only finitely many of the `H^{i,p,k}` are not
zero; and the `p` for which some `H^{i,p,k}` is not zero are bounded below.  The Euler
characteristic `χ`, the sum of the
`(-1) ^ (i + k) * dim H^{i,p,k} * a ^ (2 * i - n - e) * q ^ (p + n)`, has the sum over `i` and
`k` of `(-1) ^ (i + k) * dim H^{i,m-n,k} * a ^ (2 * i - n - e)` as its coefficient of `q ^ m`
and satisfies
`(q - q⁻¹) * χ = (a - a⁻¹) * P(a, q - q⁻¹)`, where `P(a, z)` is the HOMFLY-PT polynomial of the
closure of `w`; and if `w'` is a braid word on `n'` strands and closures of the braids of `w` and
`w'` are equivalent oriented links in `ℝ³`, then the Euler characteristics of `w` and `w'` are
equal.

Route: Khovanov obtains this as a consequence of his Theorem 1, which identifies the triply graded
homology with the Khovanov–Rozansky homology of matrix factorisations, whose Euler characteristic is
known to be the HOMFLY-PT polynomial. Departure: matrix factorisations are not used; the Euler
characteristic is shown directly to be a Markov function of the braid with the skein relation of the
Hecke algebra, and such a function is the HOMFLY-PT polynomial. Invariance under Markov equivalence
is `Soergel.eulerCharacteristic_rouquierEH_eq_of_markovEquiv`: words of one braid by Rouquier's
homotopy equivalences (`Soergel.rouquierEH_htpyEquiv_of_mk_eq`), conjugation by the trace property
`Soergel.tripleHomology_rouquierEH_append_comm`, stabilisation by
`Soergel.nonempty_tripleHomology_rouquierEH_stabilisation_pos` and
`Soergel.nonempty_tripleHomology_rouquierEH_stabilisation_neg`. The skein relation
`Soergel.eulerCharacteristic_rouquierEH_skein` is proved on chains: the Rouquier complex is homotopy
equivalent to a model with finite-dimensional pieces (`Soergel.rouquierEH_htpyEquiv_rouquierModel`),
by the Euler–Poincaré principle the Euler characteristic is computed from the Hochschild homology of
the terms of the model (`Soergel.eulerCharacteristic_skein`), and the terms at the letters `σᵢ` and
`σᵢ⁻¹` split into a common summand and shifted copies of the terms of the word without the letter
(`Soergel.nonempty_hochschildHomology_rouquierModel_pos`,
`Soergel.nonempty_hochschildHomology_rouquierModel_neg`). The model also gives the finiteness,
`Soergel.finite_tripleHomology_rouquierEH`. By the finiteness the coefficients of the Euler
characteristic vanish below some power of `q`, so that no default value of
`Soergel.braidEulerCharacteristic` is taken and its coefficients are the stated sums. The series
`q - q⁻¹` is `-q⁻¹ * (1 - q ^ 2)`, a unit of the ring of Laurent series by
`HahnSeries.isUnit_of_orderTop_pos`. The comparison
`Soergel.eulerCharacteristic_rouquierEH_mul_eq_homflyPT` is made in the field of fractions of the
ring of Laurent series: the polynomial of the closure diagram, which satisfies the skein relation
and is invariant under Reidemeister moves (`LinkPoly.isHomflyPT_homflyPT`), and the function
`(q - q⁻¹) χ / (a - a⁻¹)` on braids, which is `1` on one strand by
`Soergel.eulerCharacteristic_regular_one`, are both the normalised Ocneanu trace of the braid
(`LinkPoly.IsHomflyPT.apply_closureDiagram_eq_of_skein_of_markovEquiv`,
`HeckeAlgebraB.eq_ocneanuTrace_of_skein_of_markovEquiv`; the trace exists by
`HeckeAlgebraB.exists_isOcneanuTrace`). The last clause uses Markov's theorem for closures in `ℝ³`,
`Braid.markovEquiv_of_equivalent_closures_of_one_le`. -/
theorem eulerCharacteristic_rouquierEH_eq_homflyPT_proved {n : ℕ} (hn : 1 ≤ n)
    (w : List (Fin (n - 1) × Bool)) :
    (∀ i p k : ℤ, Module.Finite ℚ (tripleHomology (rouquierEH ℚ n w) i p k)) ∧
    (∀ p : ℤ, {x : ℤ × ℤ | Nontrivial (tripleHomology (rouquierEH ℚ n w) x.1 p x.2)}.Finite) ∧
    BddBelow {p : ℤ | ∃ i k : ℤ, Nontrivial (tripleHomology (rouquierEH ℚ n w) i p k)} ∧
    (∀ m : ℤ, (braidEulerCharacteristic n w).coeff m =
      ∑ᶠ x : ℤ × ℤ,
        (((x.1 + x.2).negOnePow : ℤ) *
            (Module.finrank ℚ (tripleHomology (rouquierEH ℚ n w) x.1 (m - n) x.2) : ℤ)) •
          (T (2 * x.1 - n - Multiplicative.toAdd
            (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) :
            LaurentPolynomial ℤ)) ∧
    (∃ u : (LaurentSeries (LaurentPolynomial ℤ))ˣ,
      (u : LaurentSeries (LaurentPolynomial ℤ)) =
        HahnSeries.single 1 1 - HahnSeries.single (-1) 1 ∧
      (u : LaurentSeries (LaurentPolynomial ℤ)) * braidEulerCharacteristic n w =
        HahnSeries.C (T 1 - T (-1)) *
          LaurentPolynomial.eval₂ HahnSeries.C u
            (LinkPoly.homflyPT (Braid.closureDiagram w) (Braid.closureOrientation w))) ∧
    ∀ {n' m : ℕ} (w' : List (Fin (n' - 1) × Bool))
      (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L →
      Braid.IsClosure (Braid.BraidGroup.mk n' (FreeGroup.mk w')) L' → L.Equivalent L' →
      braidEulerCharacteristic n w = braidEulerCharacteristic n' w' := by
  have hfin := finite_tripleHomology_rouquierEH (K := ℚ) w
  -- `q - q⁻¹ = -q⁻¹ * (1 - q ^ 2)` is a unit of the ring of Laurent series
  have h1 : IsUnit (HahnSeries.single (-1) 1 : LaurentSeries (LaurentPolynomial ℤ)) :=
    IsUnit.of_mul_eq_one (HahnSeries.single 1 1) (by
      rw [HahnSeries.single_mul_single]
      norm_num)
  have h2 : IsUnit (1 - HahnSeries.single 2 1 : LaurentSeries (LaurentPolynomial ℤ)) := by
    refine HahnSeries.isUnit_of_orderTop_pos ?_
    rw [sub_sub_cancel_left, HahnSeries.orderTop_neg, HahnSeries.orderTop_single one_ne_zero]
    norm_num
  have e : (HahnSeries.single 1 1 - HahnSeries.single (-1) 1 :
      LaurentSeries (LaurentPolynomial ℤ)) =
      -(HahnSeries.single (-1) 1 * (1 - HahnSeries.single 2 1)) := by
    rw [mul_sub, mul_one, HahnSeries.single_mul_single]
    norm_num
  obtain ⟨u, hu⟩ := (h1.mul h2).neg
  rw [← e] at hu
  -- the coefficients of the Euler characteristic vanish below some power of `q`
  have hb : BddBelow (Function.support (eulerCoeff (rouquierEH ℚ n w) (Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))))) := by
    obtain ⟨c, hc⟩ := hfin.2.2
    refine ⟨c + n, fun m hm => ?_⟩
    by_contra hlt
    refine hm (finsum_eq_zero_of_forall_eq_zero fun x => ?_)
    have hs : Subsingleton (tripleHomology (rouquierEH ℚ n w) x.1 (m - n) x.2) := by
      by_contra hns
      have := hc ⟨x.1, x.2, not_subsingleton_iff_nontrivial.mp hns⟩
      omega
    rw [Module.finrank_zero_of_subsingleton]
    simp
  have hcoeff : ∀ m : ℤ, (braidEulerCharacteristic n w).coeff m =
      eulerCoeff (rouquierEH ℚ n w) (Multiplicative.toAdd
        (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)))) m := fun m => by
    rw [braidEulerCharacteristic, eulerCharacteristic, dif_pos hb, HahnSeries.coeff_ofSuppBddBelow]
  exact ⟨hfin.1, hfin.2.1, hfin.2.2, hcoeff,
    ⟨u, hu, eulerCharacteristic_rouquierEH_mul_eq_homflyPT hn w u hu⟩,
    fun w' L L' hL hL' h => eulerCharacteristic_rouquierEH_eq_of_markovEquiv w w'
      (Braid.markovEquiv_of_equivalent_closures_of_one_le hn hL hL' h)⟩

end Soergel
