/-
Proof of the theorem on Lusztig's canonical basis of the algebra `f`.
-/
import Canon.QuantumGroup.LusztigCanonicalBasis.Statements
import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Existence
import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Uniqueness
import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Canonical
import Canon.Lemmas.QuantumGroup.LusztigPBW.CanonicalBijection
import Canon.Lemmas.QuantumGroup.Positivity.Objects.PositivityTheorem

/-!
# Lusztig's canonical basis of `f`: proofs

The existence and uniqueness up to signs of the canonical basis of `f`, and its congruence with
the PBW monomials of a longest word in finite type, are deduced from the lemmas of
`Canon/Lemmas/QuantumGroup/LusztigCanonicalBasis` and `Canon/Lemmas/QuantumGroup/LusztigPBW`: the
basis is Kashiwara's lower global basis.  Its positivity for symmetric data is deduced from the
lemmas of `Canon/Lemmas/QuantumGroup/Positivity`.
-/

namespace QuantumGroup

/-- Existence and uniqueness of Lusztig's canonical basis of `f`.  For every Cartan datum the
canonical basis is a basis of the integral form `A_f` over `ℤ[q, q⁻¹]` that is fixed elementwise
by the bar involution and almost orthonormal, and it contains `1`; two bases with these
properties differ by a bijection changing each element at most by a sign; and in finite type, for
every reduced word of the longest element of the Weyl group, the canonical basis is in bijection
with the PBW monomials of that word, each element being congruent to its monomial modulo the
`q ℤ[q]`-span of the PBW monomials.

Route: Lusztig obtains the basis from perverse sheaves on the varieties of representations of a
quiver. Departure: here it is Kashiwara's lower global basis `LusztigAlgebraB.globalBasis`
(`LusztigAlgebraB.canonicalBasis_eq_globalBasis`), built algebraically by the grand loop
(`IntegrableModule.RootForm.loopOutput`), and no geometry is used. Its properties are
`LusztigAlgebraB.isCanonicalBasisUpToSign_globalBasis`: it spans the integral form
(`LusztigAlgebraB.span_int_globalBasis`), it is almost orthonormal
(`LusztigAlgebraB.isAlmostOrthonormal_globalBasis`) and fixed by the bar involution, and it contains
`1` (`LusztigAlgebraB.one_mem_globalBasis`).

Uniqueness up to signs is Lusztig's argument
(`LusztigAlgebraB.IsCanonicalBasisUpToSign.exists_equiv_eq_or_eq_neg`): a bar-invariant element of
square length in `1 + q ℤ[[q]]` in the span of an almost orthonormal bar-invariant basis is plus or
minus one of its members.

The congruence with Lusztig's PBW bases is
`LusztigAlgebraB.exists_pbwMonomial_sub_mem_of_mem_globalBasis`, and the assignment is a bijection
by `LusztigAlgebraB.exists_equiv_pbwMonomials`. His embedding of `f` into the quantum group is
`LusztigAlgebraB.toUq` (`LusztigAlgebraB.toUq_injective`), his braid operators on `f` are
`LusztigAlgebraB.braidInv` (`LusztigAlgebraB.toUq_braidInv`), isometries between kernels of
derivations (`LusztigAlgebraB.form_braidInv_braidInv`); so the PBW monomials are orthogonal
(`LusztigAlgebraB.form_eq_zero_of_mem_pbwMonomials`), of known square length
(`LusztigAlgebraB.exists_form_self_of_mem_pbwMonomials`), and they span `f`
(`LusztigAlgebraB.span_pbwMonomials`). Departure: his comparison of the lattices of the PBW bases of
different reduced words is not used. That the integral form lies in the `ℤ[q, q⁻¹]`-span of the PBW
monomials (`LusztigAlgebraB.integralForm_le_span_pbwMonomials`) comes from the braid operators of
the modules `V(λ)` (`IntegrableModule.RootForm.braidInv_smul_braidOp`), and the sign from their
crystal bases (`IntegrableModule.RootForm.pbwMonomial_smul_vector`). -/
theorem lusztig_canonical_basis_negative_half_proved {I : Type*} [Fintype I]
    (C : CartanDatum I) :
    (LusztigAlgebraB.IsCanonicalBasisUpToSign C (LusztigAlgebraB.canonicalBasis C) ∧
      (1 : LusztigAlgebraB C) ∈ LusztigAlgebraB.canonicalBasis C) ∧
    (∀ B B' : Set (LusztigAlgebraB C),
      LusztigAlgebraB.IsCanonicalBasisUpToSign C B → (1 : LusztigAlgebraB C) ∈ B →
      LusztigAlgebraB.IsCanonicalBasisUpToSign C B' → (1 : LusztigAlgebraB C) ∈ B' →
      ∃ e : B ≃ B', ∀ b : B, (e b : LusztigAlgebraB C) = b ∨ (e b : LusztigAlgebraB C) = -b) ∧
    (C.IsFiniteType → ∀ w : List I, C.IsLongestWord w →
      ∃ e : LusztigAlgebraB.canonicalBasis C ≃ LusztigAlgebraB.pbwMonomials C w,
        ∀ b : LusztigAlgebraB.canonicalBasis C,
          (b : LusztigAlgebraB C) - e b ∈
            Submodule.span (Algebra.adjoin ℤ {(RatFunc.X : RatFunc ℚ)})
              ((fun x => (RatFunc.X : RatFunc ℚ) • x) '' LusztigAlgebraB.pbwMonomials C w)) := by
  classical
  have hcb : LusztigAlgebraB.canonicalBasis C = LusztigAlgebraB.globalBasis C :=
    LusztigAlgebraB.canonicalBasis_eq_globalBasis
      (IntegrableModule.RootForm.loopOutput C) (LusztigAlgebraB.globalInv C)
  refine ⟨?_, fun B B' hB _ hB' _ =>
      LusztigAlgebraB.IsCanonicalBasisUpToSign.exists_equiv_eq_or_eq_neg (B := B) (B' := B') hB hB',
    fun hC w hw => LusztigAlgebraB.exists_equiv_pbwMonomials hC hw⟩
  rw [hcb]
  exact ⟨LusztigAlgebraB.isCanonicalBasisUpToSign_globalBasis C,
    LusztigAlgebraB.one_mem_globalBasis C⟩

/-- Lusztig's positivity of the structure constants of the canonical basis.  For a symmetric
Cartan datum, one with `i · i = 2` for every `i`, the canonical basis `B` of `f`, which is a
canonical basis up to signs with its signs fixed from `1`, contains `1` and all divided powers
`θ_i^(n)`; the products `b b'` of elements of `B` are combinations of elements of `B` with
coefficients in `ℕ[q, q⁻¹]`, and the images `r (b)` are combinations of the `b' ⊗ b''` with
coefficients in `ℕ[q, q⁻¹]`; in both cases the coefficients are unique.

Route: Lusztig's proof (Introduction to quantum groups, 14.4.13) reads the coefficients as
multiplicities of simple perverse sheaves in inductions and restrictions of such sheaves on spaces
of quiver representations. Departures: neither sheaves nor these spaces are used.

In the place of semisimple complexes stand pieces cut by idempotents out of graded operators between
words on polynomial rings (`PositivityRoute.operatorLaws`), with the indecomposable ones
(`PositivityRoute.nonempty_indecomposables`) for the simple sheaves. Induction is juxtaposition of
operators (`PositivityRoute.Indecomposables.summandData`), and restriction is
`PositivityRoute.OperatorLaws.restrictDecomposition`. The decomposition theorem is replaced by
`PositivityRoute.hasCentredDecomposition_of_isMixedHR`, and hard Lefschetz and purity by the mixed
Hodge-Riemann property of towers of flag bundles
(`HodgeRiemann.Configuration.IsValidWith.isMixedHR_of_layer`,
`HodgeRiemann.Configuration.IsValidWith.isMixedHR_of_fullFlags`), proved with closed forms and weak
Hodge theory for Kähler forms (`HodgeRiemann.ChartAtlas.IsKahler.integral_mul_self_nonneg`).

The classes of the pieces form a basis of `f`
(`PositivityRoute.DecompositionData.exists_positive_basis`); with its signs it is the canonical
basis (`LusztigAlgebraB.eq_canonicalBasis_of_positive`). That the pieces correspond to Lusztig's
sheaves is not claimed. -/
theorem lusztig_canonical_basis_positivity_proved {I : Type*} [Finite I] (C : CartanDatum I)
    (hC : ∀ i, C.pairing i i = 2) :
    LusztigAlgebraB.IsCanonicalBasisUpToSign C (LusztigAlgebraB.canonicalBasis C) ∧
      ((1 : LusztigAlgebraB C) ∈ LusztigAlgebraB.canonicalBasis C ∧ ∀ (i : I) (n : ℕ),
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) n ∈ LusztigAlgebraB.canonicalBasis C) ∧
      (∀ b ∈ LusztigAlgebraB.canonicalBasis C, ∀ b' ∈ LusztigAlgebraB.canonicalBasis C,
        ∃ c : LusztigAlgebraB.canonicalBasis C →₀ RatFunc ℚ,
        (b * b' = c.sum (fun b'' a => a • (b'' : LusztigAlgebraB C)) ∧
          ∀ c' : LusztigAlgebraB.canonicalBasis C →₀ RatFunc ℚ,
            b * b' = c'.sum (fun b'' a => a • (b'' : LusztigAlgebraB C)) → c' = c) ∧
        ∀ b'', c b'' ∈ Subsemiring.closure {(RatFunc.X : RatFunc ℚ), RatFunc.X⁻¹}) ∧
      (∀ b ∈ LusztigAlgebraB.canonicalBasis C,
        ∃ d : LusztigAlgebraB.canonicalBasis C × LusztigAlgebraB.canonicalBasis C →₀ RatFunc ℚ,
        (LusztigAlgebraB.comul C b = d.sum (fun p a =>
            a • TensorProduct.tmul (RatFunc ℚ) (p.1 : LusztigAlgebraB C)
                (p.2 : LusztigAlgebraB C)) ∧
          ∀ d' : LusztigAlgebraB.canonicalBasis C × LusztigAlgebraB.canonicalBasis C →₀ RatFunc ℚ,
            LusztigAlgebraB.comul C b = d'.sum (fun p a =>
            a • TensorProduct.tmul (RatFunc ℚ) (p.1 : LusztigAlgebraB C)
                (p.2 : LusztigAlgebraB C)) →
            d' = d) ∧
        ∀ p, d p ∈ Subsemiring.closure {(RatFunc.X : RatFunc ℚ), RatFunc.X⁻¹}) := by
  obtain ⟨B, hB, ⟨h1, hdp⟩, hmul, hcomul⟩ := PositivityRoute.exists_positive_basis C hC
  obtain rfl : B = LusztigAlgebraB.canonicalBasis C :=
    LusztigAlgebraB.eq_canonicalBasis_of_positive hB h1 hdp fun b hb b' hb' =>
      let ⟨c, hc, hc'⟩ := hmul b hb b' hb'
      ⟨c, hc.1, hc'⟩
  exact ⟨hB, ⟨h1, hdp⟩, hmul, hcomul⟩

end QuantumGroup
