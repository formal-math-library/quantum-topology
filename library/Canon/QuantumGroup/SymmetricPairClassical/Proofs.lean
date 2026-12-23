import Canon.QuantumGroup.SymmetricPairClassical.Statements
import Canon.Lemmas.QuantumGroup.SymmetricPair.Coideal
import Canon.Lemmas.FurtherTheory.ClassicalLimit.Image
import Canon.QuantumGroup.SymmetricPairClassical.Proofs.Symmetrised
import Canon.QuantumGroup.SymmetricPairClassical.Proofs.Comparison
import Canon.Lemmas.FurtherTheory.ClassicalLimit.Lattice
import Canon.Lemmas.QuantumGroup.SymmetricPair.Relations
import Canon.Lemmas.FurtherTheory.ClassicalLimit.Specialisation
import Canon.Lemmas.FurtherTheory.ClassicalLimit.ThetaPositiveValues
import Canon.Lemmas.QuantumGroup.SymmetricPair.TwistingCharacter

/-!
# Proof of Letzter's coideal subalgebra theorem

The theorem is put together from the coideal property, the involution, the specialisation at
`q = 1` and the image of `B_{c,s} ∩ U_A`.

* `QuantumGroup.quantumSymmetricPair_isRightCoideal_and_specialises_proved`
-/

noncomputable section

namespace QuantumGroup

open FurtherTheory (classicalRing classicalEval)
open FurtherTheory.ClassicalLimit FurtherTheory.ClassicalLimit.Uq
open FurtherTheorems.SymmetricPair (IsClassicalIdentification IsRowAdmissible)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Admissibility of the parameters is stable under `c ↦ -c`. -/
theorem CartanDatum.IsWordAdmissibleParameters.neg {I : Type*} [DecidableEq I] {C : CartanDatum I}
    {X : Set I} {τ : Equiv.Perm I} {w : List I} {k : Type*} [Field k] {c s : {i // i ∉ X} → k}
    (h : C.IsWordAdmissibleParameters X τ w c s) : C.IsWordAdmissibleParameters X τ w (-c) s :=
  ⟨fun i => neg_ne_zero.2 (h.1 i), fun i j h1 h2 h3 => congrArg Neg.neg (h.2.1 i j h1 h2 h3),
    h.2.2⟩

/-- **Letzter's quantum symmetric pair coideal subalgebras**, proved: `B_{c,s}` is a right coideal
subalgebra and specialises at `q = 1` to the enveloping algebra of the fixed points of the
involution.

Route: Kolb's proofs (Sections 5–7 and 10 of his paper). His coideal proposition (p. 21) is
`Uq.isRightCoideal_of_isAdmissiblePair`. The specialisation of `U_A` (p. 39) is
`Uq.exists_isQuotientSpecialisation`, `Uq.IsQuotientSpecialisation.exists_algEquiv` and
`Uq.specialise_algEquiv_ext`; the specialisation
of the quantum involution and of the `B_i` (p. 39) is
`Uq.IsQuotientSpecialisation.apply_braidImageE` with
`CartanDatum.existsUnique_isWordInvolution` and `CartanDatum.isSymmetricPairInvolution_iff`, and the
generators of `𝔨` are
`FurtherTheory.ClassicalLimit.IsWordInvolution.fixed_iff`. The relations of Section 7 and the
spanning by the `a B_J` (p. 28) are `Uq.wordSubalgebra_le_span`. The triangular decomposition over
`A` (p. 40) is replaced by `Uq.classicalForm_eq_mul`, `Uq.exists_integralWordBasis` and
`Uq.IsQuotientSpecialisation.apply_mem_adjoin_of_mem_thetaPositive`, and the equality of the
image with `U(𝔨)` (p. 41) is `Uq.image_wordSubalgebra`. Departures: the homomorphism to
`U(𝔤)` comes from the `h`-adic quantum group and its kernel from the universal property of
`U(𝔤)`; the braid images of the generators are computed by word independence
(`Uq.braidWord_eq_of_wordProd_eq`), not by the adjoint action; freeness of the `B_J` is not used,
and the image is found by induction on the length of the words, for all parameters with even
columns. The coideal property and the twisting character need no hypothesis on the symmetrizers, and
neither do the involution and its fixed algebra, found for the symmetrizers `d + d ∘ τ`
(`CartanDatum.IsAdmissiblePair.existsUnique_involution_and_fixed_iff`). -/
theorem quantumSymmetricPair_isRightCoideal_and_specialises_proved {I : Type*} [Fintype I]
    [DecidableEq I] (C : CartanDatum I) (hC : C.IsFiniteType) (X : Set I) (τ : Equiv.Perm I)
    (hadm : C.IsAdmissiblePair X τ) :
    (∃ σ : I → ℂ, C.IsTwistingCharacter X τ σ) ∧
      (∃ σ : I → RatFunc ℂ, C.IsTwistingCharacter X τ σ) ∧
      (∃! φ, IsClassicalIdentification C φ) ∧
      ∀ σ' : {σ : I → RatFunc ℂ // C.IsTwistingCharacter X τ σ},
      (∀ c s : {i // i ∉ X} → RatFunc ℂ, @Bialgebra.IsRightCoideal (RatFunc ℂ) _ _ _
        (Uq.bialgebraCop (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
          (RootDatum.rootLattice C))
        (Uq.symmetricPairSubalgebra (RatFunc ℂ)
          (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
          C X τ σ' (fun i => (σ'.1 (τ i))⁻¹ * c i) s)) ∧
      ∀ φ, IsClassicalIdentification C φ →
        ∀ σ : I → ℂ, C.IsTwistingCharacter X τ σ →
          (∃! θ, C.IsSymmetricPairInvolution X τ σ θ) ∧
          ∀ θ, C.IsSymmetricPairInvolution X τ σ θ →
            (∀ x, θ x = x ↔ x ∈ LieSubalgebra.lieSpan ℂ (Matrix.ToLieAlgebra ℂ C.cartan)
              ({y | ∃ j ∈ X, y = C.serreGenerator (.E j) ∨ y = C.serreGenerator (.F j)} ∪
                {y | y ∈ Submodule.span ℂ (Set.range fun i => C.serreGenerator (.H i)) ∧ θ y = y} ∪
                {y | ∃ i ∉ X, y = C.serreGenerator (.F i) + θ (C.serreGenerator (.F i))})) ∧
            ((∀ i, C.d (τ i) = C.d i) →
              ∀ c s : {i // i ∉ X} → RatFunc ℂ,
              IsRowAdmissible C X τ c s → C.IsAdmissibleParameters X τ c s →
              (∀ i, ∃ a : classicalRing, (a : RatFunc ℂ) = c i ∧
                  classicalEval a = σ (τ i)) →
              (∀ i, ∃ a : classicalRing, (a : RatFunc ℂ) = s i ∧ classicalEval a = 0) →
              (fun x => φ (Uq.specialise C x)) '' {x |
                  (x : Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
                    (RootDatum.rootLattice C)) ∈
                  Uq.symmetricPairSubalgebra (RatFunc ℂ)
                    (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero) C X τ σ'
                    (fun i => (σ'.1 (τ i))⁻¹ * c i) s} =
                (Algebra.adjoin ℂ {z : C.Enveloping | ∃ x, θ x = x ∧
                  z = (UniversalEnvelopingAlgebra.ι ℂ x : C.Enveloping)} : Set C.Enveloping)) := by
  obtain ⟨e, he⟩ := exists_ringHom_ratFunc_complex
  have hw := C.isLongestWordIn_longestWordOf hadm.exists_isLongestWordIn
  obtain ⟨sp, hsp⟩ := Uq.exists_isQuotientSpecialisation (C := C) hC
  obtain ⟨φ, hφ⟩ := hsp.exists_algEquiv
  have hgen : IsClassicalIdentification C φ := fun i =>
    ⟨(hφ _).trans (hsp.apply_E i), (hφ _).trans (hsp.apply_F i),
      (hφ _).trans (hsp.apply_smul_K_single_sub_one i)⟩
  have huniq (ψ) (hψ : IsClassicalIdentification C ψ) : ψ = φ := Uq.specialise_algEquiv_ext fun
    | .E i => (hψ i).1.trans (hgen i).1.symm
    | .F i => (hψ i).2.1.trans (hgen i).2.1.symm
    | .H i => by
      rw [Uq.specialise_classicalGenerator_H]
      exact (hψ i).2.2.trans (hgen i).2.2.symm
  refine ⟨hadm.exists_isTwistingCharacter, hadm.exists_isTwistingCharacter, ⟨φ, hgen, huniq⟩,
    fun σ' => ?_⟩
  simp only [Uq.symmetricPairSubalgebra_inv_mul σ']
  refine ⟨fun _ _ => Uq.isRightCoideal_of_isAdmissiblePair he hC hadm hw, fun ψ hψ σ hσ => ?_⟩
  obtain rfl := huniq ψ hψ
  obtain ⟨hex, hfixed⟩ := hadm.existsUnique_involution_and_fixed_iff C hC hσ
  refine ⟨hex, fun θ hθ => ⟨hfixed θ hθ, fun hd c s _ hcs hc hs => ?_⟩⟩
  have hF : C.IsFormAdmissiblePair X τ := ⟨hadm, hd⟩
  have hθ' := ((CartanDatum.isSymmetricPairInvolution_iff hC hsp hd).1 hθ).2.2
  rw [funext hφ]
  have hfix := hfixed θ hθ
  obtain ⟨W, hWspan, -, hWint⟩ := Uq.exists_integralWordBasis (C := C)
  exact Uq.image_wordSubalgebra hsp hθ'
    (fun j hj => hF.thetaWord_single_of_mem hw hj)
    (fun v => hF.thetaWord_thetaWord hw v)
    (fun i hi => Uq.braidImageE_mem_borelPart he hC hw fun h => hi ((hadm.apply_mem_iff i).1 h))
    (fun β => Uq.K_mem_classicalForm β) (fun β => hsp.apply_K β)
    (fun β => Uq.smul_K_sub_one_mem_classicalForm β) (fun β => hsp.apply_smul_K_sub_one β)
    W hWspan hWint
    (Uq.wordSubalgebra_le_span he hC hF hw (CartanDatum.IsWordAdmissibleParameters.neg hcs) W
      hWspan)
    (fun x hx => hsp.apply_mem_adjoin_of_mem_thetaPositive x hx)
    hfix hc hs

end QuantumGroup
