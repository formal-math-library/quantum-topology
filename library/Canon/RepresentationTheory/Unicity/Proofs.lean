import Canon.RepresentationTheory.Unicity.Statements
import Canon.Lemmas.MatrixRep.Assembly
import Canon.Lemmas.Unicity.Generic
import Canon.Lemmas.RingTheory.RankOverCenter

/-!
# Proof of the unicity theorem

The theorem is assembled from the lemma files under `Canon/Lemmas/Unicity` and
`Canon/Lemmas/MatrixRep`. The open dense set is the set of characters that do not vanish at one
nonzero central element `c`, chosen so that every fibre `R ⧸ (ker τ) R` with `τ c ≠ 0` is a
simple ring whose dimension is the rank of `R` over its centre.
-/

open scoped Topology

/-- The unicity theorem for a prime finitely generated algebra over an algebraically closed
field that is spanned over its centre by `r` elements: the central character map is onto, and on
a dense open set of characters its fibres are single classes of one dimension `N`, where `N ^ 2`
is the rank over the centre; the other fibres have at most `r` classes of dimension at most `N`.

Route: the Artin-Tate lemma (Lemma 2.1) is `Unicity.finiteType_center_of_span_eq_top` and the weak
Nullstellensatz is `Unicity.exists_algHom_apply_ne_zero` with `Unicity.dense_setOf_apply_ne_zero`;
the case of Posner's theorem (Theorem 2.3 (a)) that is needed is `Unicity.fracTensor_prime`,
`Unicity.fracTensor_isCentral` and `Unicity.isSimpleRing_of_prime_of_finiteDimensional`; Proposition
2.2 is `Unicity.smul_eq_zero_of_mem_fibreIdeal`; Wedderburn and Burnside on a fibre are
`Unicity.finrank_sq_eq_finrank_quotient_of_isSimpleRing` and
`Unicity.nonempty_linearEquiv_of_isSimpleRing_quotient`; the passage between matrices and modules is
`MatrixRep.Irrep.unicity_of_modules` and the rank is compared by
`Unicity.rankOverCenter_eq_finrank_fractionRing`. Departures: the Razmyslov polynomial, the
Artin-Procesi theorem (Theorem 2.5), Theorem 2.6 and Proposition 2.4 are not used; instead the
sandwich map of the central simple algebra of fractions is onto (`Unicity.mulLeftRight_surjective`,
by Jacobson density) and clearing denominators (`Unicity.exists_generic_data`) gives a nonzero
central element over whose nonvanishing set the fibres are simple of dimension the rank
(`Unicity.exists_simple_fibres`, `Unicity.exists_generic_fibres`), so that the rank is a square
because one fibre is a matrix algebra. The bound of the dimension by the PI degree (Theorem 2.3 (b))
is replaced by the Capelli sum, `Unicity.finrank_sq_le_of_span_eq_top`. Existence, in place of lying
over, takes a maximal left ideal above the ideal of a character, which is proper by Nakayama
(`Unicity.exists_isSimpleModule_character`). The bound `r` on a fibre is
`Unicity.card_le_of_span_range_center_eq_top`, by Jacobson density on a product of simple modules.
-/
theorem MatrixRep.unicity_of_isPrimeRing_proved (k : Type*) (R : Type*) [Field k] [IsAlgClosed k]
    [Ring R] [Algebra k R] (hprime : IsPrimeRingB R) (hfg : Algebra.FiniteType k R)
    (r : ℕ) (x : Fin r → R)
    (hx : Submodule.span (Subalgebra.center k R) (Set.range x) = ⊤) :
    Function.Surjective (MatrixRep.Irrep.centralCharacter (k := k) (R := R)) ∧
    ∃ (N : ℕ) (V : Set (Subalgebra.center k R →ₐ[k] k)),
      IsOpen[AlgHom.zariskiTopology k (Subalgebra.center k R)] V ∧
      @Dense _ (AlgHom.zariskiTopology k (Subalgebra.center k R)) V ∧
      Ring.rankOverCenterB R = ((N ^ 2 : ℕ) : Cardinal) ∧
      (∀ τ ∈ V, ∃! ρ : MatrixRep.Irrep k R, ρ.centralCharacter = τ) ∧
      (∀ τ ∈ V, ∀ ρ : MatrixRep.Irrep k R, ρ.centralCharacter = τ → ρ.dim = N) ∧
      (∀ τ ∉ V, (MatrixRep.Irrep.centralCharacter ⁻¹' {τ}).encard ≤ r ∧
        ∀ ρ : MatrixRep.Irrep k R, ρ.centralCharacter = τ → ρ.dim ≤ N) := by
  classical
  obtain ⟨hnt, hp⟩ := hprime
  have hs : Submodule.span (Subalgebra.center k R)
      ((Finset.univ.image x : Finset R) : Set R) = ⊤ := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hx
  have : Module.Finite (Subalgebra.center k R) R := ⟨⟨_, hs⟩⟩
  have : IsDomain (Subalgebra.center k R) := Unicity.center_isDomain_of_prime hp
  have : Algebra.FiniteType k (Subalgebra.center k R) :=
    Unicity.finiteType_center_of_span_eq_top k R _ hs
  obtain ⟨c, N, hc, hNpos, hN, hfib⟩ := Unicity.exists_generic_fibres (k := k) hp _ hs
  have hmain := MatrixRep.Irrep.unicity_of_modules x hx N {τ | τ c ≠ 0}
    (fun τ hτ M _ _ _ _ _ _ hchar => by
      obtain ⟨hsimple, hfin⟩ := hfib τ hτ
      exact Unicity.finrank_eq_of_simple_fibre τ hfin hchar)
    (fun τ hτ M M' _ _ _ _ _ _ _ _ _ _ _ _ hchar hchar' => by
      obtain ⟨hsimple, hfin⟩ := hfib τ hτ
      have : Module.Finite k (R ⧸ Unicity.fibreIdeal τ) :=
        Module.finite_of_finrank_pos (by rw [hfin]; positivity)
      exact Unicity.nonempty_linearEquiv_of_simple_fibre τ hchar hchar')
    (fun M _ _ _ _ _ _ => by
      have h := Unicity.finrank_sq_le_of_span_eq_top (k := k) (M := M) hp _ hs
      rw [← hN] at h
      exact (Nat.pow_le_pow_iff_left two_ne_zero).mp h)
  refine ⟨hmain.1, N, {τ | τ c ≠ 0}, ?_, ?_, ?_, hmain.2.1, hmain.2.2.1, hmain.2.2.2⟩
  · exact Unicity.isOpen_setOf_apply_ne_zero (AlgHom.kerMaximal k _) (fun _ => rfl) c
  · exact Unicity.dense_setOf_apply_ne_zero (AlgHom.kerMaximal k _) (fun _ => rfl) hc
  · rw [Unicity.rankOverCenter_eq_finrank_fractionRing k, hN]
