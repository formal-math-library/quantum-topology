import Canon.RingTheory.HopfAlgebra.QuasiHopf.Associator

noncomputable section

open scoped TensorProduct

namespace AssociatorWideningLawlessData

/-- The data on `ℚ × ℚ`: `Δ(x) = 1 ⊗ x`, `ε(x, y) = x`, `Φ = 1`. -/
def lawless : QuasiBialgebraStruct ℚ (ℚ × ℚ) :=
  ⟨Algebra.TensorProduct.includeRight, AlgHom.fst ℚ ℚ ℚ, 1⟩

/-- The antipode map of the instance: the identity of the commutative `ℚ × ℚ`, read into the
opposite algebra. -/
def idOp : ℚ × ℚ →ₐ[ℚ] (ℚ × ℚ)ᵐᵒᵖ := (AlgEquiv.toOpposite ℚ (ℚ × ℚ)).toAlgHom

/-- The declaration holds at the instance: `ℚ · 1` is a quasi-Hopf subalgebra of `lawless` with
the triple `(idOp, 1, 1)`. -/
theorem isQuasiHopfSubalgebra_bot : lawless.IsQuasiHopfSubalgebra idOp 1 1 ⊥ := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, Subalgebra.one_mem _, Subalgebra.one_mem _⟩
  · obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
    rw [AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ c
  · obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
    rw [AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op]
    exact Subalgebra.algebraMap_mem _ c
  · exact Subalgebra.one_mem _
  · rw [show lawless.assoc = 1 from rfl, inv_one]
    exact Subalgebra.one_mem _

/-- The subalgebra of the instance is proper: `(0, 1) ∉ ℚ · 1`, so `ℚ · 1 ≠ ℚ × ℚ`. -/
theorem bot_ne_top : (⊥ : Subalgebra ℚ (ℚ × ℚ)) ≠ ⊤ := by
  intro h
  have hm : ((0 : ℚ), (1 : ℚ)) ∈ (⊥ : Subalgebra ℚ (ℚ × ℚ)) := h ▸ Algebra.mem_top
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp hm
  have h1 : c = 0 := congrArg Prod.fst hc
  have h2 : c = 1 := congrArg Prod.snd hc
  exact zero_ne_one (h1.symm.trans h2)

/-- The source's assumption fails of the instance: `lawless` is not a quasi-bialgebra, since
`(id ⊗ ε)Δ(0, 1) = (1, 1) ⊗ 0` is `(0, 0)` and not `(0, 1)`. -/
theorem not_isQuasiBialgebra : ¬ lawless.IsQuasiBialgebra := by
  intro h
  have e := h.counit_right ((0 : ℚ), (1 : ℚ))
  simp only [lawless, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, Algebra.TensorProduct.rid_tmul] at e
  change (0 : ℚ) • (1 : ℚ × ℚ) = ((0 : ℚ), (1 : ℚ)) at e
  rw [zero_smul] at e
  have e2 : (0 : ℚ) = 1 := congrArg Prod.snd e
  exact zero_ne_one e2

end AssociatorWideningLawlessData
