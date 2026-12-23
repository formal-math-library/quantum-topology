/-
The Hecke relation and the factorisation through the double affine Hecke algebra: proof.
-/
import Canon.Lemmas.FurtherTheorems.QuantumDModule.Functor
import Canon.Lemmas.QuantumGroup.QuantumDModule.AdjointMoment
import Canon.Lemmas.QuantumGroup.QuantumDModule.SlNRibbon
import Canon.Lemmas.QuantumGroup.QuantumDModule.SlNTorusAction
import Canon.Lemmas.StatementNotions.JosephLetzter.LocallyFinite
import Canon.QuantumGroup.QuantumDModule.Statements

/-!
# Hecke relation and DAHA for `U_t(sl_N)`: proof
-/

universe u w

open TensorProduct FurtherTheory

namespace QuantumGroup.SlN

open Hopf.RibbonCompletion in
/-- **The Hecke relation and the action of the double affine Hecke algebra** for `U_t(sl_N)`.

Route: Jordan quotes the standard ribbon structure of `U_t(sl_N)` and the Hecke relation of
`σ_{V,V}`, and adds the latter to the action of the elliptic braid group of his preceding
sections. Here the structure is constructed (`SlN.exists_isStandard`): the R-matrix as Cartan part
times the quasi-R-matrix, and the ribbon element as `K_{2ρ}⁻¹` times the Drinfeld element, which
also serves as a Casimir operator for complete reducibility. The elliptic braid group acts by
`exists_isJordanAction`, where the relation that closes the torus is the ribbon argument of the
paper (`commutator_eq_pointLoop`). The Hecke relation is computed on the weight basis
(`braiding_hecke`), and the action factors through the DAHA by its presentation
(`exists_daha_lift`). The quantum moment map, which Jordan takes from Varagnolo and
Vasserot, is given by the moment matrices of `D_q(U)`, carried to `U'` by Rosso's map, and gives the
adjoint action since both have the same values (`DiffOp.exists_momentMap_comp_eq`). Rosso's map is
injective with image `U'` by the theorem of Joseph and Letzter
(`StatementNotions.exists_rossoEquiv_slN`). -/
theorem hecke_and_daha_factorisation_proved {k : Type u} [Field k] (q : kˣ)
    (hgen : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) (m : ℕ) (_hm : 0 < m) :
    let V := definingRep m q
      (fun h => hgen ((m + 1) * 2) (Nat.mul_pos (Nat.succ_pos m) two_pos)
        ((pow_mul q (m + 1) 2).trans h))
    let a : k := ((q ^ m : kˣ) : k)
    let b : k := (((q ^ (m + 2))⁻¹ : kˣ) : k)
    let U' := Hopf.locallyFinitePart k (Algebra m (q ^ (m + 1)))
    (∃ 𝓡 : Hopf.RibbonCompletion k (Algebra m (q ^ (m + 1))),
      Nonempty 𝓡.LOperators ∧ IsStandard m q 𝓡) ∧
    ∀ (𝓡 : Hopf.RibbonCompletion k (Algebra m (q ^ (m + 1)))) [𝓡.LOperators], IsStandard m q 𝓡 →
      ∃ hV : 𝓡.category V,
        ((𝓡.braiding V V hV hV - a • (1 : Module.End k (V.V ⊗[k] V.V))) *
          (𝓡.braiding V V hV hV + b • (1 : Module.End k (V.V ⊗[k] V.V))) = 0) ∧
        (∃ μ : U'.1 →ₐ[k] 𝓡.EllipticDouble,
          IsQuantumMomentMap U'.2.1 U'.2.2 𝓡.EllipticDouble.2.1 μ ∧
            (DiffOp.ofEllipticDouble 𝓡).comp μ = DiffOp.adjoint 𝓡) ∧
        ∀ (n : ℕ) {M : Type w} [AddCommGroup M] [Module k M] (α : 𝓡.DiffOp →ₐ[k] Module.End k M),
          let W := momentInvariants (α.comp (DiffOp.adjoint 𝓡)) (tensorPower V (n + 1))
          ∃ ρ : EllipticBraid.TorusBraidGroup (n + 1) →* (W ≃ₗ[k] W),
            IsJordanAction 𝓡 hV α ρ ∧
            (∀ i : Fin (n + 1 - 1),
              ((ρ (EllipticBraid.TorusBraidGroup.T i)).toLinearMap - a • (1 : Module.End k W)) *
                ((ρ (EllipticBraid.TorusBraidGroup.T i)).toLinearMap +
                  b • (1 : Module.End k W)) = 0) ∧
            ∃ φ : EllipticBraid.DAHA k (n + 1) q (q ^ (m + 1)) →ₐ[k] Module.End k W,
              ∀ g, φ (EllipticBraid.DAHA.ofGroup k (n + 1) q (q ^ (m + 1)) g) =
                (ρ g).toLinearMap := by
  refine ⟨exists_isStandard hgen, fun 𝓡 _ h => ⟨category_definingRep h _, braiding_hecke h _,
    (StatementNotions.exists_rossoEquiv_slN h hgen).elim fun _ he =>
      DiffOp.exists_momentMap_comp_eq he, fun n _ _ _ α => ?_⟩⟩
  exact (FurtherTheorems.QuantumDModule.exists_isJordanAction (category_definingRep h _) α n).imp
    fun _ hρ => ⟨hρ, exists_daha_lift h _ hρ⟩

end QuantumGroup.SlN
