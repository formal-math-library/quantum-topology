/-
Tests for the classical limit of a module over the h-adic quantized enveloping algebra.
-/
import Canon.Lemmas.Links3.QuantumGroup.VectorModH
import Canon.Lemmas.QuantumGroup.UhSl2Rep
import Canon.Published3.QuantumGroup.UhClassicalLimit.Sanity
import Canon.Published3.QuantumGroup.UhModuleLimit

/-!
# Tests for the classical limit of a module over `U_h(𝔤)`

* The reduction of `x` acts by the class of `x m`, and this determines the limit
  (`moduleLimit_toEnveloping`, `eq_moduleLimit`).
* The Chevalley generators act as the generators of `U_h(𝔤)` (`moduleLimit_generators`).
* A homomorphism of modules has a limit (`mapQ_moduleLimit`).
* A representation by matrices reduces to the matrices of the constant coefficients
  (`moduleLimit_matrix`); for `𝔰𝔩₂` the limit of the vector representation is the
  vector representation (`moduleLimit_vector`).
-/

noncomputable section

namespace Published3.DrinfeldJimbo

open PowerSeries QuantumGroup QuantumGroup.ReductiveDatum.lieAlgebra

section General

variable {k : Type*} [Field k] [Algebra ℚ k] {I : Type*} [DecidableEq I] {C : CartanDatum I}
  {t : k⟦X⟧} {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M] [Module k M] [IsScalarTower k k⟦X⟧ M]
  (ρ : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ M)

/-- The reduction of `x` sends the class of `m` to the class of `x m`. -/
theorem moduleLimit_toEnveloping (x : UhB k C t) (m : M) :
    moduleLimit ρ (toEnveloping k C t x) (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (ρ x m) :=
  congrArg (fun y => modHAction ρ y (Submodule.Quotient.mk m))
    ((modHEquiv k C t).symm_apply_apply (UhB.toModH k C t x))

/-- The classical limit is the only representation in which the reduction of `x` acts by `x`. -/
theorem eq_moduleLimit
    (σ : UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan) →ₐ[k]
      Module.End k (M ⧸ (Ideal.span {(X : k⟦X⟧)} • ⊤ : Submodule k⟦X⟧ M)))
    (hσ : ∀ x m, σ (toEnveloping k C t x) (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (ρ x m)) : σ = moduleLimit ρ := by
  refine AlgHom.ext fun z => LinearMap.ext fun m => ?_
  obtain ⟨x, rfl⟩ := toEnveloping_surjective k C t z
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [hσ, moduleLimit_toEnveloping]

/-- The Chevalley generators `e_i`, `f_i`, `h_i` act as the generators `E_i`, `F_i`, `H_i`. -/
theorem moduleLimit_generators (i : I) (m : M) :
    moduleLimit ρ (UniversalEnvelopingAlgebra.ι k (serreE k C.cartan i))
        (Submodule.Quotient.mk m) = Submodule.Quotient.mk (ρ (UhB.E k C t i) m) ∧
      moduleLimit ρ (UniversalEnvelopingAlgebra.ι k (serreF k C.cartan i))
        (Submodule.Quotient.mk m) = Submodule.Quotient.mk (ρ (UhB.F k C t i) m) ∧
      moduleLimit ρ (UniversalEnvelopingAlgebra.ι k (serreH k C.cartan i))
        (Submodule.Quotient.mk m) = Submodule.Quotient.mk (ρ (UhB.H k C t i) m) := by
  obtain ⟨h1, h2, h3⟩ := toEnveloping_generators k C t i
  rw [← h1, ← h2, ← h3]
  exact ⟨moduleLimit_toEnveloping .., moduleLimit_toEnveloping .., moduleLimit_toEnveloping ..⟩

/-- A homomorphism of modules over `U_h(𝔤)` reduces to a homomorphism of modules over `U(𝔤)`. -/
theorem mapQ_moduleLimit {N : Type*} [AddCommGroup N] [Module k⟦X⟧ N] [Module k N]
    [IsScalarTower k k⟦X⟧ N] (ρ' : UhB k C t →ₐ[k⟦X⟧] Module.End k⟦X⟧ N) (f : M →ₗ[k⟦X⟧] N)
    (hf : ∀ x m, f (ρ x m) = ρ' x (f m))
    (z : UniversalEnvelopingAlgebra k (Matrix.ToLieAlgebra k C.cartan))
    (m : M ⧸ (Ideal.span {(X : k⟦X⟧)} • ⊤ : Submodule k⟦X⟧ M)) :
    Submodule.mapQ _ _ f (Submodule.smul_top_le_comap_smul_top _ f) (moduleLimit ρ z m) =
      moduleLimit ρ' z (Submodule.mapQ _ _ f (Submodule.smul_top_le_comap_smul_top _ f) m) := by
  obtain ⟨x, rfl⟩ := toEnveloping_surjective k C t z
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [moduleLimit_toEnveloping, Submodule.mapQ_apply, Submodule.mapQ_apply,
    moduleLimit_toEnveloping, hf]

/-- A representation by matrices over the power series reduces to the matrices of the constant
coefficients. -/
theorem moduleLimit_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (φ : UhB k C t →ₐ[k⟦X⟧] Matrix n n k⟦X⟧) (x : UhB k C t) (u : n → k) :
    moduleLimit (Matrix.toLinAlgEquiv'.toAlgHom.comp φ) (toEnveloping k C t x)
        (Submodule.Quotient.mk fun j => PowerSeries.C (u j)) =
      Submodule.Quotient.mk fun j =>
        PowerSeries.C (((φ x).map constantCoeff).mulVec u j) := by
  rw [moduleLimit_toEnveloping, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, mk_pi_eq_zero_iff]
  intro j
  change constantCoeff ((φ x).mulVec (fun j => PowerSeries.C (u j)) j - PowerSeries.C _) = 0
  simp [Matrix.mulVec, dotProduct]

/-- For `𝔰𝔩₂` the vector representation of `U_h(𝔤)` reduces to the vector representation: on the
classes `v₀`, `v₁` of the basis vectors, which are not zero, `e v₁ = v₀`, `f v₀ = v₁`, `h v₀ = v₀`
and `h v₁ = -v₁`. -/
theorem moduleLimit_vector [Subsingleton I] (i : I) :
    let σ := moduleLimit (Matrix.toLinAlgEquiv'.toAlgHom.comp (UhB.rankOneRep k C t))
    let v : Fin 2 → (Fin 2 → k⟦X⟧) ⧸ (Ideal.span {(X : k⟦X⟧)} • ⊤ : Submodule k⟦X⟧ _) :=
      fun a => Submodule.Quotient.mk (Pi.single a 1)
    (∀ a, v a ≠ 0) ∧
      σ (UniversalEnvelopingAlgebra.ι k (serreE k C.cartan i)) (v 1) = v 0 ∧
      σ (UniversalEnvelopingAlgebra.ι k (serreF k C.cartan i)) (v 0) = v 1 ∧
      σ (UniversalEnvelopingAlgebra.ι k (serreH k C.cartan i)) (v 0) = v 0 ∧
      σ (UniversalEnvelopingAlgebra.ι k (serreH k C.cartan i)) (v 1) = -v 1 := by
  intro σ v
  refine ⟨fun a h => ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := (mk_pi_eq_zero_iff _).1 h a
    simp at h1
  · refine (moduleLimit_generators _ i _).1.trans (congrArg Submodule.Quotient.mk ?_)
    change (UhB.rankOneRep k C t (UhB.E k C t i)).mulVec _ = _
    rw [UhB.rankOneRep_E]
    ext a : 1
    fin_cases a <;> simp
  · refine (moduleLimit_generators _ i _).2.1.trans (congrArg Submodule.Quotient.mk ?_)
    change (UhB.rankOneRep k C t (UhB.F k C t i)).mulVec _ = _
    rw [UhB.rankOneRep_F]
    ext a : 1
    fin_cases a <;> simp
  · refine (moduleLimit_generators _ i _).2.2.trans (congrArg Submodule.Quotient.mk ?_)
    change (UhB.rankOneRep k C t (UhB.H k C t i)).mulVec _ = _
    rw [UhB.rankOneRep_H]
    ext a : 1
    fin_cases a <;> simp
  · refine (moduleLimit_generators _ i _).2.2.trans (congrArg Submodule.Quotient.mk ?_)
    change (UhB.rankOneRep k C t (UhB.H k C t i)).mulVec _ = -Pi.single 1 1
    rw [UhB.rankOneRep_H]
    ext a : 1
    fin_cases a <;> simp

end General

end Published3.DrinfeldJimbo

end
