/-
The two geometric bases of the bigon over Laurent polynomials: proof.
-/
import Canon.StandardForms.BigonBases.Statements
import Canon.Lemmas.Skein.BigonPositivity
import Canon.Lemmas.StandardForms.BigonBases.Indexed
import Canon.Lemmas.StandardForms.BigonBases.Positivity

/-!
# Bases and positivity in the bigon over `ℤ[q^{±1/2}]`: the proof

The proof of `StandardForms.BigonBases.bases_and_positivity`.
-/

open scoped Manifold TensorProduct
open Skein Skein.Bigon

namespace StandardForms.BigonBases

/-- **Bigon bases and positivity over Laurent polynomials** (Costantino–Lê): the proof.

Route: the proof of Proposition 3.10 of Costantino and Lê with the bases of its setting. The
source's Theorem 3.4 is `Skein.Bigon.exists_algEquiv_oqSL2` and the coproduct is
`Skein.Bigon.exists_isCoproduct`, unique by `Skein.Bigon.triangularDecomposition_unique`. That
the source's Theorem 2.9 basis and, by equation (69), the reversed family are bases is
`StandardForms.BigonBases.exists_basis_of_monotone`, which rests on
`Skein.Bigon.linearIndependent_basisDiagram_one` and
`Skein.Bigon.exists_basisDiagram_neg_one_eq_smul`. Positivity is
`Skein.Bigon.image_basis_eq_kashiwaraBasis_and_positivity_of_algEquiv`, read on the coefficients
by `StandardForms.BigonBases.repr_mul_mem` and `StandardForms.BigonBases.repr_coproduct_mem`.
Departures: Theorem 2.9 is not used; the canonical family is a basis as the preimage of
Kashiwara's monomial basis, the other as its multiple by units. -/
theorem bases_and_positivity_proved :
    let A := LaurentPolynomial ℤ
    let r : Aˣ := (LaurentPolynomial.isUnit_T (R := ℤ) 1).unit
    let Nq : Subsemiring A :=
      (LaurentPolynomial.nonneg ℤ).map (LaurentPolynomial.eval₂ (Int.castRingHom A) (r ^ 2))
    let S := Skein.StatedSkein Skein.Bigon.orientation A r
    let I := Σ n : ℕ, {x : (Fin n → ℤˣ) × (Fin n → ℤˣ) // Monotone x.1 ∧ Monotone x.2}
    let positive : I → S := fun x => positiveArcs A r x.2.1.1 x.2.1.2
    let canonical : I → S := fun x => Skein.Bigon.arcs A r (fun j => x.2.1.1 j.rev) x.2.1.2
    (Set.range positive = Skein.Bigon.positiveBasis A r ∧
        Set.range canonical = Skein.Bigon.canonicalBasis A r) ∧
      (∃! Δ : S →ₐ[A] ⨂[A] _ : Fin 2, S, Skein.Bigon.IsCoproduct A r Δ) ∧
      ∀ f ∈ ({positive, canonical} : Set (I → S)),
        ∃ b : Module.Basis I A S, ⇑b = f ∧
          (∀ x y z, b.repr (b x * b y) z ∈ Nq) ∧
          ∃ bb : Module.Basis (I × I) A (⨂[A] _ : Fin 2, S),
            (∀ x y, bb (x, y) = PiTensorProduct.tprod A ![b x, b y]) ∧
            ∀ Δ : S →ₐ[A] ⨂[A] _ : Fin 2, S, Skein.Bigon.IsCoproduct A r Δ →
              ∀ x z, bb.repr (Δ (b x)) z ∈ Nq := by
  intro A r Nq S I positive canonical
  obtain ⟨φ, hφ⟩ := exists_algEquiv_oqSL2 A r
  obtain ⟨Δ₀, hΔ₀⟩ := exists_isCoproduct A r
  obtain ⟨bneg, hbneg, hneg⟩ := exists_basis_of_monotone A r (-1)
  obtain ⟨bone, hbone, hone⟩ := exists_basis_of_monotone A r 1
  refine ⟨⟨(congrArg Set.range (funext hbneg)).symm.trans
      (hneg.trans (range_basisDiagram_neg_one A r)),
    (congrArg Set.range (funext hbone)).symm.trans (hone.trans (range_basisDiagram_one A r))⟩,
    ⟨Δ₀, hΔ₀, fun Δ' hΔ' =>
      (triangularDecomposition_unique A r φ hφ Δ₀ hΔ₀ Δ' hΔ').symm⟩, ?_⟩
  have key : ∀ b : Module.Basis I A S,
      Set.range b ∈ ({canonicalBasis A r, positiveBasis A r} : Set (Set S)) →
        (∀ x y z, b.repr (b x * b y) z ∈ Nq) ∧
          ∃ bb : Module.Basis (I × I) A (⨂[A] _ : Fin 2, S),
            (∀ x y, bb (x, y) = PiTensorProduct.tprod A ![b x, b y]) ∧
            ∀ Δ : S →ₐ[A] ⨂[A] _ : Fin 2, S, Skein.Bigon.IsCoproduct A r Δ →
              ∀ x z, bb.repr (Δ (b x)) z ∈ Nq := by
    intro b hb
    refine ⟨repr_mul_mem A r b hb,
      (Basis.piTensorProduct fun _ : Fin 2 => b).reindex (finTwoArrowEquiv I),
      fun x y => ?_, fun Δ hΔ x z => ?_⟩
    · rw [Module.Basis.reindex_apply, Basis.piTensorProduct_apply]
      congr 1
      funext k
      fin_cases k <;> rfl
    · rw [Module.Basis.repr_reindex_apply]
      exact repr_coproduct_mem A r b hb hΔ x _
  rintro f (rfl | rfl)
  · exact ⟨bneg, funext hbneg, key bneg (Or.inr (hneg.trans (range_basisDiagram_neg_one A r)))⟩
  · exact ⟨bone, funext hbone, key bone (Or.inl (hone.trans (range_basisDiagram_one A r)))⟩

end StandardForms.BigonBases
