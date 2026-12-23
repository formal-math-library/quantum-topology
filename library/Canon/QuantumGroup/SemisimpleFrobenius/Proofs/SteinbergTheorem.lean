/-
The quantum Steinberg tensor product theorem.
-/
import Canon.QuantumGroup.SemisimpleFrobenius.Statements
import Canon.QuantumGroup.SemisimpleFrobenius.Proofs.Existence
import Canon.QuantumGroup.SemisimpleFrobenius.Proofs.Steinberg
import Canon.Lemmas.QuantumGroup.SmallFrobenius.SteinbergFlip

/-!
# The quantum Steinberg tensor product theorem

* `QuantumGroup.CartanDatum.steinberg_tensor_product_proved`: the theorem.
-/

noncomputable section

open scoped TensorProduct

namespace QuantumGroup.CartanDatum

/-- **The quantum Steinberg tensor product theorem.**

Route: Lusztig's argument.  The quantum Frobenius map, which he constructs in the same paper, is
`QuantumGroup.CartanDatum.exists_quantumFrobenius`.  The classification of the simple modules by
their highest weights is `QuantumGroup.RestrictedUq.exists_irreducible_of_isDominant` with
`QuantumGroup.RestrictedUq.exists_linearEquiv_of_irreducible`, by quotients of Weyl modules.  With
restricted highest weight the vectors killed by all `E_i` form a line
(`QuantumGroup.RestrictedUq.mem_span_of_E_one_apply_eq_zero`) and the `F_i` generate
(`QuantumGroup.RestrictedUq.eq_top_of_F_one_mem_of_restricted`), so that the tensor product is
irreducible; that it is the simple module is
`QuantumGroup.CartanDatum.exists_linearEquiv_tensorRep_comp`.  Departures: the simple `𝔤`-modules
are those of highest weight `l x` (`QuantumGroup.CartanDatum.exists_isSimpleLieModule`), in place
of the classical theory; the exchange of the two factors is
`QuantumGroup.RestrictedUq.KillsSmall.isRepHom_comm`. -/
theorem steinberg_tensor_product_proved {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSemisimple) (l : ℕ) (hl : Odd l) (hl1 : 1 < l)
    (hG2 : C.HasFactorG2 → ¬3 ∣ l) (q : ℂˣ) (hq : IsPrimitiveRoot (q : ℂ) l) :
    (∀ x : I → ℤ, C.IsDominant x →
      (∃ (m : ℕ) (ρ : C.lusztigQuantumGroup ℂ q →ₐ[ℂ] Module.End ℂ (Fin m → ℂ)),
        C.IsSimpleTypeOneModule q ρ x) ∧
      (∀ (V V' : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
        (ρ : C.lusztigQuantumGroup ℂ q →ₐ[ℂ] Module.End ℂ V)
        (ρ' : C.lusztigQuantumGroup ℂ q →ₐ[ℂ] Module.End ℂ V'),
        C.IsSimpleTypeOneModule q ρ x → C.IsSimpleTypeOneModule q ρ' x →
        ∃ φ : V ≃ₗ[ℂ] V', Hopf.IsRepHom ρ ρ' φ.toLinearMap) ∧
      (∃ (m : ℕ) (π : C.Enveloping →ₐ[ℂ] Module.End ℂ (Fin m → ℂ)),
        C.IsSimpleLieModule π x) ∧
      ∃! p : (I → ℤ) × (I → ℤ),
        C.IsRestrictedWeight l p.1 ∧ C.IsDominant p.2 ∧ x = p.1 + (l : ℤ) • p.2) ∧
    ∃ Fr : C.lusztigQuantumGroup ℂ q →ₐc[ℂ] C.Enveloping,
      C.IsQuantumFrobenius q Fr ∧
        (∀ i, Fr (RestrictedUq.K (RootDatum.rootLattice C) ℂ q (Finsupp.single i 1)) = 1) ∧
      ∀ (x x₀ x₁ : I → ℤ), C.IsRestrictedWeight l x₀ → C.IsDominant x₁ →
        x = x₀ + (l : ℤ) • x₁ →
        ∀ (V V₀ W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup V₀] [Module ℂ V₀]
          [AddCommGroup W] [Module ℂ W]
          (ρ : C.lusztigQuantumGroup ℂ q →ₐ[ℂ] Module.End ℂ V)
          (ρ₀ : C.lusztigQuantumGroup ℂ q →ₐ[ℂ] Module.End ℂ V₀)
          (π : C.Enveloping →ₐ[ℂ] Module.End ℂ W),
          C.IsSimpleTypeOneModule q ρ x → C.IsSimpleTypeOneModule q ρ₀ x₀ →
          C.IsSimpleLieModule π x₁ →
          ∃ φ : V ≃ₗ[ℂ] V₀ ⊗[ℂ] W,
            Hopf.IsRepHom ρ (Hopf.tensorRep ρ₀ (π.comp Fr.toAlgHom)) φ.toLinearMap ∧
              Hopf.IsRepHom ρ (Hopf.tensorRep (π.comp Fr.toAlgHom) ρ₀)
                (φ.trans (TensorProduct.comm ℂ V₀ W)).toLinearMap := by
  obtain ⟨Fr, hFr, hK, hsurj⟩ := exists_quantumFrobenius hC hl hl1 hG2 hq
  refine ⟨fun x hx => ⟨exists_isSimpleTypeOneModule hC q hx,
      fun V V' _ _ _ _ ρ ρ' h h' => h.exists_linearEquiv hC h',
      exists_isSimpleLieModule hC hl hl1 hG2 hq hx,
      existsUnique_restricted_add_smul hl1 hx⟩,
    Fr, hFr, fun i => hK _, fun x x₀ x₁ h₀ _ hx V V₀ W _ _ _ _ _ _ ρ ρ₀ π h h' hπ => ?_⟩
  obtain ⟨φ, hφ⟩ :=
    exists_linearEquiv_tensorRep_comp hC hl hl1 hG2 hq hFr hK hsurj h₀ hx h h' hπ
  have hks := hFr.killsSmall hq hK hl hl1 (hC.isPrimitiveRoot_units_pow_d hl hG2 hq)
  have hflip := RestrictedUq.KillsSmall.isRepHom_comm (ρ := ρ₀) (σ := π.comp Fr.toAlgHom)
    ⟨hl1, hl, hks.primitive, fun i => (congrArg π (hks.map_E_one i)).trans (map_zero π),
      fun i => (congrArg π (hks.map_F_one i)).trans (map_zero π),
      fun μ => (congrArg π (hks.map_K μ)).trans (map_one π)⟩ h'.typeOne
  exact ⟨φ, hφ, fun a => LinearMap.ext fun v =>
    ((congrArg _ (LinearMap.congr_fun (hφ a) v)).trans
      (LinearMap.congr_fun (hflip a) (φ v)))⟩

end QuantumGroup.CartanDatum

end
