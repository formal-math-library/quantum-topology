/-
Proof of the theorem on the twisted doubles of the group of order 55.
-/
import Canon.Lemmas.TensorCat.Equivalence.SameModularData
import Canon.Lemmas.TensorCat.MignardSchauenburg.OrderFiftyFive
import Canon.Lemmas.TwistedQuantumDouble.CenterEquivalence
import Canon.TensorCat.TwistedDoubleModularData.Statements

/-!
# Proof of the theorem on the twisted doubles of the group of order 55

* `TensorCat.exists_twistedDouble_order55_haveSameModularData_not_isBraidedEquivalent_proved`.
-/

open CategoryTheory MonoidalCategory groupCohomology
open scoped SemidirectProduct

namespace TensorCat

/-- The two twisted doubles of the group of order `55` of Mignard and Schauenburg: equivalent to
the centres of the twisted groups, modular with positive dimensions and `49` simple classes, with
the same modular data, and not braided equivalent.

Route: the example after the corollary in Section 4 of the source, with `p = 5`, `q = 11`, `n = 3`
and the exponents `u = 1, 4`. The equivalence of `Rep D^ω G` with the centre of `Vec_G^ω`, quoted
there from Dijkgraaf–Pasquier–Roche, is
`TwistedQuantumDouble.isBraidedEquivalent_rep_drinfeldCenter`; the spherical structure of the
centre (`VecG.isModularTensorCategory_centerTwist`) is carried back along it
(`TensorCat.exists_twist_of_isBraidedEquivalent`). The simple objects, quoted from the same
authors, are `MignardSchauenburg.Frame.labelEquiv`, and their number is
`MignardSchauenburg.Frame.card_simpleClass`; the formulas of Coste–Gannon–Ruelle for the modular
data are `VecG.endScalar_sPairing_center` and `VecG.twistScalar_eq_of_diag`. Departures: the Galois
symmetry of modular data (de Boer–Goeree, Coste–Gannon; Dong–Lin–Ng) is replaced by the explicit
relabelling `MignardSchauenburg.Frame.haveSameModularData`; the inequivalence does not go through
Morita equivalence and the classification of group-theoretical categories
(Etingof–Nikshych–Ostrik, Ostrik, Naidu, Goff–Mason–Ng) but through an invariant of the braiding
(`MignardSchauenburg.Frame.not_isBraidedEquivalent`). -/
theorem exists_twistedDouble_order55_haveSameModularData_not_isBraidedEquivalent_proved :
    ∃ φ : Multiplicative (ZMod 5) →* MulAut (Multiplicative (ZMod 11)),
      (∀ a : ZMod 11,
        φ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd a) = Multiplicative.ofAdd (3 * a)) ∧
      ∃ (_ : Fintype (Multiplicative (ZMod 11) ⋊[φ] Multiplicative (ZMod 5)))
        (ω ω' : mulCocycles₃ (Multiplicative (ZMod 11) ⋊[φ] Multiplicative (ZMod 5)) ℂˣ)
        (hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c)
        (hω' : IsNormalizedMulCocycle₃ fun a b c => ω'.1 a b c)
        (_ : RightRigidCategory (TwistedQuantumDouble.Rep (fun p => ω.1 p.1 p.2.1 p.2.2) hω))
        (_ : RightRigidCategory (TwistedQuantumDouble.Rep (fun p => ω'.1 p.1 p.2.1 p.2.2) hω'))
        (θ : 𝟭 (TwistedQuantumDouble.Rep (fun p => ω.1 p.1 p.2.1 p.2.2) hω) ≅
          𝟭 (TwistedQuantumDouble.Rep (fun p => ω.1 p.1 p.2.1 p.2.2) hω))
        (θ' : 𝟭 (TwistedQuantumDouble.Rep (fun p => ω'.1 p.1 p.2.1 p.2.2) hω') ≅
          𝟭 (TwistedQuantumDouble.Rep (fun p => ω'.1 p.1 p.2.1 p.2.2) hω')),
        (IsBraidedEquivalent ℂ (TwistedQuantumDouble.Rep (fun p => ω.1 p.1 p.2.1 p.2.2) hω)
            (DrinfeldCenter.linearMonoidalCat ℂ (VecG ℂ ω)) ∧
          IsBraidedEquivalent ℂ (TwistedQuantumDouble.Rep (fun p => ω'.1 p.1 p.2.1 p.2.2) hω')
            (DrinfeldCenter.linearMonoidalCat ℂ (VecG ℂ ω'))) ∧
        (IsModularTensorCategory ℂ θ ∧ IsPositiveTwist (RingHom.id ℂ) θ) ∧
        (IsModularTensorCategory ℂ θ' ∧ IsPositiveTwist (RingHom.id ℂ) θ') ∧
        (rank (TwistedQuantumDouble.Rep (fun p => ω.1 p.1 p.2.1 p.2.2) hω) = 49 ∧
          rank (TwistedQuantumDouble.Rep (fun p => ω'.1 p.1 p.2.1 p.2.2) hω') = 49) ∧
        HaveSameModularData ℂ θ θ' ∧
        ¬ IsBraidedEquivalent ℂ (TwistedQuantumDouble.Rep (fun p => ω.1 p.1 p.2.1 p.2.2) hω)
          (TwistedQuantumDouble.Rep (fun p => ω'.1 p.1 p.2.1 p.2.2) hω') := by
  obtain ⟨φ, hφ, hfin, ω, ω', hω, hω', ⟨hr, hr'⟩, hdata, hne⟩ :=
    MignardSchauenburg.exists_cocycles_order55
  have e := TwistedQuantumDouble.isBraidedEquivalent_rep_drinfeldCenter hω
  have e' := TwistedQuantumDouble.isBraidedEquivalent_rep_drinfeldCenter hω'
  obtain ⟨i, θ, hm, hp, hk, hd⟩ := exists_twist_of_isBraidedEquivalent e
    (VecG.isModularTensorCategory_centerTwist ω) (VecG.isPositiveTwist_centerTwist ω)
  obtain ⟨i', θ', hm', hp', hk', hd'⟩ := exists_twist_of_isBraidedEquivalent e'
    (VecG.isModularTensorCategory_centerTwist ω') (VecG.isPositiveTwist_centerTwist ω')
  exact ⟨φ, hφ, hfin, ω, ω', hω, hω', i, i', θ, θ', ⟨e, e'⟩, ⟨hm, hp⟩, ⟨hm', hp'⟩,
    ⟨hk.trans hr, hk'.trans hr'⟩, hd.trans (hdata.trans hd'.symm),
    fun h => hne (e.symm.trans (h.trans e'))⟩

end TensorCat
