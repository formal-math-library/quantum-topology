/-
The elliptic braid group acts on invariants of quantum D-modules: proof.
-/
import Canon.Lemmas.BraidGroup.PuncturedTorus.Generation
import Canon.Lemmas.Supplements.QuantumDModule.MomentMapKernel
import Canon.Lemmas.QuantumGroup.QuantumDModule.InvariantFunctoriality
import Canon.Lemmas.QuantumGroup.QuantumDModule.MomentMapOperator
import Canon.QuantumGroup.QuantumDModule.Statements

/-!
# Elliptic braid groups act on invariants of quantum D-modules: proof
-/

universe u v w

open TensorProduct FurtherTheory

namespace Hopf.RibbonCompletion

/-- **Jordan's action of the elliptic braid groups** on the invariants of `V^{⊗ n} ⊗ M`.

Route: Jordan builds the operators on `V^{⊗ n} ⊗ M` and checks the relations by braid diagrams.
Their invertibility and the reflection equation come from fusion with `V*` and naturality
(`IsFusionFamily.isUnit`, `IsFusionFamily.reflection`), the cross relation is the defining one
(`EllipticDouble.cross_matB_matA`) and the braid relation follows from the hexagon. His lemma that
the operators keep the invariants is `commute_map_coact`: a matrix `t` over `D_q(U)` with
`x ▷ t = S(x₁) t x₂` commutes with `x₁ ⊗ μ(x₂)`, for every quantum moment map `μ`. Departure: for a
general `μ` the torus is punctured, since his relation `Ỹ X_i = X_i Ỹ` needs the ribbon element. For
the canonical `μ` it holds on the invariants, as a formula for the commutator of the loops of the
last point (`commutator_eq_pointLoop`): the invariance at `V*` is turned on the last factor `V`.
The braid group is the fundamental group of configurations, not a presented group, so the
homomorphism is the monodromy of small motions (`PuncturedTorusBraid.GenRel.exists_torusBraidHom`),
and generation is proved directly. The copy of `U'`
and the moment map are fusion families read through Rosso's map inverted
(`exists_algHom_of_isFusionFamily`); the copy is injective since `D_q(U)` acts on the completion of
`U`, with `B_W` the multiplication by `R₂₁ R` (`FurtherNotions.QuantumDModule.exists_action`). The
moment map equation follows from the commuting of `R₂₁ μ₁ R₁₂` with `A₂` and `B₂`
(`commute_momentLeg_fst`, `commute_momentLeg_snd`), and its kernel acts as zero on `U`
(`Supplements.QuantumDModule.momentMap_injective`). Functoriality in `M` is naturality of the
operators on the generators (`EllipticDouble.lTensor_braidGroup_action`). -/
theorem ellipticBraidGroup_action_proved {k : Type u} [Field k] {U : Type v} [Ring U]
    [HopfAlgebra k U] (𝓡 : RibbonCompletion k U) :
    let a := EllipticDouble.matA 𝓡
    let b := EllipticDouble.matB 𝓡
    let U' := locallyFinitePart k U
    (Subalgebra.toSubmodule U'.1 = HopfAlgebra.adLocallyFinitePart k U ∧
      ∀ x : U'.1, U'.1.val.toLinearMap.lTensor U (U'.2.1.coact x) = Coalgebra.comul (x : U)) ∧
    (𝓡.HasEnoughModules → ∀ e : 𝓡.coefficientSpace ≃ₗ[k] U'.1,
      𝓡.IsRossoMap (U'.1.val.toLinearMap ∘ₗ e.toLinearMap) →
        (∃ copy : U'.1 →ₐ[k] 𝓡.EllipticDouble, Function.Injective copy ∧ ∀ W hW,
          (copy.toLinearMap ∘ₗ e.toLinearMap).lTensor _ (𝓡.canonicalElement W hW) = b W hW) ∧
        ∃ μ : U'.1 →ₐ[k] 𝓡.EllipticDouble,
          IsQuantumMomentMap U'.2.1 U'.2.2 𝓡.EllipticDouble.2.1 μ ∧
          ((∀ x : U'.1, (∀ u, HopfAlgebra.adjointAction (k := k) (x : U) u = 0) → x = 0) →
            Function.Injective μ) ∧
          ∀ f : U'.1 →ₐ[k] 𝓡.EllipticDouble, f = μ ↔ ∀ W hW,
            (f.toLinearMap ∘ₗ e.toLinearMap).lTensor _ (𝓡.canonicalElement W hW) =
              𝓡.momentMatrix W hW (a W hW) (b W hW)) ∧
    ∀ μ : U'.1 →ₐ[k] 𝓡.EllipticDouble, IsQuantumMomentMap U'.2.1 U'.2.2 𝓡.EllipticDouble.2.1 μ →
      ∀ hole : Prop, (hole ∨ 𝓡.HasEnoughModules ∧
        ∃ e : 𝓡.coefficientSpace →ₗ[k] U'.1, 𝓡.IsRossoMap (U'.1.val.toLinearMap ∘ₗ e) ∧
          ∀ W hW, (μ.toLinearMap ∘ₗ e).lTensor _ (𝓡.canonicalElement W hW) =
            𝓡.momentMatrix W hW (a W hW) (b W hW)) →
      ∀ (n : ℕ) (V : FDRep k U) (hV : 𝓡.category V) {M : Type w} [AddCommGroup M] [Module k M]
        (α : 𝓡.EllipticDouble →ₐ[k] Module.End k M),
      let dA := actOn k V.V 𝓡.EllipticDouble α (a V hV)
      let dB := actOn k V.V 𝓡.EllipticDouble α (b V hV)
      let P := tensorPower V (n + 1)
      let inv := momentInvariants (α.comp μ) P
      (IsUnit dA ∧ IsUnit dB ∧
        ∀ x, Commute (momentAction (α.comp μ) V x) dA ∧ Commute (momentAction (α.comp μ) V x) dB) ∧
      Subgroup.closure (Set.range (EllipticBraid.exchange hole (n := n + 1)) ∪
        {EllipticBraid.horizontalLoop hole (Fin.last n),
          EllipticBraid.verticalLoop hole (Fin.last n)}) = ⊤ ∧
      ∃ ρ : EllipticBraid.PuncturedTorusBraidGroup hole (n + 1) →* (inv ≃ₗ[k] inv), (∀ z : inv,
        (∀ i : Fin (n + 1 - 1), (ρ (EllipticBraid.exchange hole i) z : P.V ⊗[k] M) =
          𝓡.braidOperator M V hV (n + 1) i z) ∧
        (ρ (EllipticBraid.horizontalLoop hole (Fin.last n)) z : P.V ⊗[k] M) =
          lastFactorOperator α V n (a V hV) z ∧
        (ρ (EllipticBraid.verticalLoop hole (Fin.last n)) z : P.V ⊗[k] M) =
          lastFactorOperator α V n (b V hV) z) ∧
        ∀ {M' : Type w} [AddCommGroup M'] [Module k M']
          (α' : 𝓡.EllipticDouble →ₐ[k] Module.End k M') (f : M →ₗ[k] M'),
          (∀ d m, f (α d m) = α' d (f m)) →
          let inv' := momentInvariants (α'.comp μ) P
          (∀ z ∈ inv, f.lTensor P.V z ∈ inv') ∧
          ∀ ρ' : EllipticBraid.PuncturedTorusBraidGroup hole (n + 1) →* (inv' ≃ₗ[k] inv'),
            (∀ z : inv',
              (∀ i : Fin (n + 1 - 1), (ρ' (EllipticBraid.exchange hole i) z : P.V ⊗[k] M') =
                𝓡.braidOperator M' V hV (n + 1) i z) ∧
              (ρ' (EllipticBraid.horizontalLoop hole (Fin.last n)) z : P.V ⊗[k] M') =
                lastFactorOperator α' V n (a V hV) z ∧
              (ρ' (EllipticBraid.verticalLoop hole (Fin.last n)) z : P.V ⊗[k] M') =
                lastFactorOperator α' V n (b V hV) z) →
            ∀ g (z : inv) (z' : inv'), (z' : P.V ⊗[k] M') = f.lTensor P.V (z : P.V ⊗[k] M) →
              (ρ' g z' : P.V ⊗[k] M') = f.lTensor P.V (ρ g z : P.V ⊗[k] M) := by
  intro a b U'
  have hcoact : ∀ x : U'.1, U'.1.val.toLinearMap.lTensor U (U'.2.1.coact x) =
      Coalgebra.comul (x : U) :=
    CoidealSubalgebra.map_coact CoidealSubalgebra.isCoidealSubalgebra_adLocallyFinite
  refine ⟨⟨rfl, hcoact⟩, fun hU e he => ⟨EllipticAction.exists_copy hU he,
    (EllipticAction.exists_isQuantumMomentMap hU he hcoact fun _ _ => rfl).imp fun μ hμ =>
      ⟨hμ.1, Supplements.QuantumDModule.momentMap_injective he ((hμ.2 μ).1 rfl) hU hcoact hμ.1,
        hμ.2⟩⟩,
    fun μ hμ hole hp n V hV M _ _ α => ?_⟩
  obtain ⟨hA, hB, hc⟩ := EllipticDouble.isUnit_actOn_commute V hV α hμ
  refine ⟨⟨hA, hB, hc⟩, EllipticBraid.closure_standard_generators n,
    (EllipticDouble.exists_torusBraidGroup_action V hV α hμ (fun h => ?_) n).imp fun ρ hρ =>
      ⟨hρ, fun α' f hf => ?_⟩⟩
  · obtain ⟨hU, e, he, hv⟩ := hp.resolve_left h
    exact momentOperator_apply_of_isRossoMap α hU he hv
  have hf' : ∀ d, f ∘ₗ α d = α' d ∘ₗ f := fun d => LinearMap.ext (hf d)
  exact ⟨fun _ hz => lTensor_mem_momentInvariants (fun x => hf' (μ x)) hz,
    fun ρ' hρ' => EllipticDouble.lTensor_braidGroup_action α α' hf' V hV n ρ ρ' hρ hρ'⟩

end Hopf.RibbonCompletion
