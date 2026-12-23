import Canon.RepresentationTheory.Lie.TensorMultiplicity

open LieAlgebra Module TensorProduct

namespace TensorMultiplicitySanity

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Lie algebra `𝔤𝔩₁`, the endomorphisms of the line `ℚ`.
See more: Sawin, Quantum groups at roots of unity and modularity, §5, eq. (6), pdf p. 22.

Catalogue: rt-def-classical-tensor-multiplicity. -/
abbrev GL1 : Type := Module.End ℚ ℚ

/-- The trivial `𝔤𝔩₁`-module `ℚ`.
See more: Sawin, Quantum groups at roots of unity and modularity, §5, eq. (6), pdf p. 22.

Catalogue: rt-def-classical-tensor-multiplicity. -/
abbrev Triv : Type := TrivialLieModule ℚ GL1 ℚ

/-- The trivial module is the line `ℚ`, finite-dimensional.
See more: Sawin, Quantum groups at roots of unity and modularity, §5, eq. (6), pdf p. 22.

Catalogue: rt-def-classical-tensor-multiplicity. -/
instance : Module.Finite ℚ Triv := inferInstanceAs (Module.Finite ℚ ℚ)

/-- The vector `1` of the trivial module.
See more: Sawin, Quantum groups at roots of unity and modularity, §5, eq. (6), pdf p. 22.

Catalogue: rt-def-classical-tensor-multiplicity. -/
def one : Triv := (1 : ℚ)

/-- In `V ⊗ V` the identity of `𝔤𝔩₁` acts by `2`: the action on a tensor product is diagonal.
See more: Sawin, Quantum groups at roots of unity and modularity, §5, eq. (6), pdf p. 22.

Catalogue: rt-def-classical-tensor-multiplicity. -/
theorem id_lie_tmul (t : ℚ ⊗[ℚ] ℚ) : ⁅(LinearMap.id : GL1), t⁆ = (2 : ℚ) • t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
    rw [LieModule.lie_tmul_right]
    simp only [Module.End.lie_apply, LinearMap.id_apply, two_smul]
  | add s t hs ht => rw [lie_add, hs, ht, smul_add]

/-- `V` does not occur in `V ⊗ V`: the multiplicity is `0` (weights `1` and `2` differ).
See more: Sawin, Quantum groups at roots of unity and modularity, §5, eq. (6), pdf p. 22.
Catalogue: rt-def-classical-tensor-multiplicity. -/
theorem tensorMultiplicity_V_VV : LieModule.tensorMultiplicity ℚ GL1 ℚ ℚ ℚ = 0 := by
  unfold LieModule.tensorMultiplicity
  have : Subsingleton (ℚ →ₗ⁅ℚ, GL1⁆ ℚ ⊗[ℚ] ℚ) := by
    refine ⟨fun f g => ?_⟩
    have key : ∀ h : ℚ →ₗ⁅ℚ, GL1⁆ ℚ ⊗[ℚ] ℚ, h = 0 := by
      intro h
      have h1 := h.map_lie (LinearMap.id : GL1) (1 : ℚ)
      rw [id_lie_tmul, Module.End.lie_apply, LinearMap.id_apply] at h1
      have h2 : h 1 = 0 := by
        have : (2 : ℚ) • h 1 - h 1 = 0 := by rw [← h1, sub_self]
        rwa [two_smul, add_sub_cancel_right] at this
      ext m
      have : m = m • (1 : ℚ) := by rw [smul_eq_mul, mul_one]
      rw [this, map_smul, h2, smul_zero]
      rfl
    rw [key f, key g]
  exact Module.finrank_zero_of_subsingleton

/-- Forgetting the Lie structure, as a `ℚ`-linear map.
See more: Sawin, Quantum groups at roots of unity and modularity, §5, eq. (6), pdf p. 22.

Catalogue: rt-def-classical-tensor-multiplicity. -/
def forget : (ℚ →ₗ⁅ℚ, GL1⁆ ℚ ⊗[ℚ] Triv) →ₗ[ℚ] (ℚ →ₗ[ℚ] ℚ ⊗[ℚ] Triv) where
  toFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Forgetting the Lie structure is injective.
See more: Sawin, Quantum groups at roots of unity and modularity, §5, eq. (6), pdf p. 22.

Catalogue: rt-def-classical-tensor-multiplicity. -/
theorem forget_injective : Function.Injective forget :=
  fun _ _ h => LieModuleHom.ext fun m => LinearMap.congr_fun h m

/-- The embedding `v ↦ v ⊗ 1` of `V` into `V ⊗ ℚ`, a morphism of `𝔤𝔩₁`-modules.
See more: Sawin, Quantum groups at roots of unity and modularity, §5, eq. (6), pdf p. 22.

Catalogue: rt-def-classical-tensor-multiplicity. -/
noncomputable def embed : ℚ →ₗ⁅ℚ, GL1⁆ ℚ ⊗[ℚ] Triv where
  toLinearMap := (TensorProduct.mk ℚ ℚ Triv).flip one
  map_lie' {x m} := by
    change ⁅x, m⁆ ⊗ₜ[ℚ] one = ⁅x, m ⊗ₜ[ℚ] one⁆
    rw [LieModule.lie_tmul_right, show ⁅x, one⁆ = (0 : Triv) from trivial_lie_zero GL1 Triv x one,
      tmul_zero, add_zero]

/-- `V` occurs once in `V ⊗ ℚ`: the multiplicity is `1`.
See more: Sawin, Quantum groups at roots of unity and modularity, §5, eq. (6), pdf p. 22.
Catalogue: rt-def-classical-tensor-multiplicity. -/
theorem tensorMultiplicity_V_VTriv : LieModule.tensorMultiplicity ℚ GL1 ℚ ℚ Triv = 1 := by
  unfold LieModule.tensorMultiplicity
  have hT : finrank ℚ (ℚ →ₗ[ℚ] ℚ ⊗[ℚ] Triv) = 1 := by
    rw [Module.finrank_linearMap, Module.finrank_tensorProduct, Module.finrank_self, one_mul,
      one_mul]
    exact Module.finrank_self ℚ
  have : FiniteDimensional ℚ (ℚ →ₗ⁅ℚ, GL1⁆ ℚ ⊗[ℚ] Triv) :=
    Module.Finite.of_injective forget forget_injective
  refine le_antisymm ?_ ?_
  · exact hT ▸ LinearMap.finrank_le_finrank_of_injective forget_injective
  · refine Nat.one_le_iff_ne_zero.mpr fun h0 => ?_
    have hs := Module.finrank_zero_iff.mp h0
    have h1 : embed 1 = 0 := by rw [Subsingleton.elim embed 0]; rfl
    have h2 : embed 1 = (1 : ℚ) ⊗ₜ[ℚ] one := rfl
    rw [h2] at h1
    have h3 := congrArg (TensorProduct.lid ℚ Triv) h1
    rw [TensorProduct.lid_tmul, one_smul, map_zero] at h3
    have h4 : (1 : ℚ) = 0 := h3
    exact one_ne_zero h4

/-- Through `U(𝔤𝔩₁)`, the Lie module made from the `U(𝔤𝔩₁)`-module `V` gives back the action of
`𝔤𝔩₁` on `V` by evaluation, `⁅x, v⁆ = x v` (not a right action, not `ι x` read in `U(𝔤𝔩₁)`).
See more: Sawin, Quantum groups at roots of unity and modularity, §5, eq. (6), pdf p. 22.
Catalogue: rt-def-classical-tensor-multiplicity. -/
theorem ofModule_bracket (x : GL1) (v : ℚ) :
    letI := LieModule.universalEnvelopingModule ℚ GL1 ℚ
    @Bracket.bracket GL1 ℚ
      (UniversalEnvelopingAlgebra.lieRingModuleOfModule ℚ GL1 ℚ).toBracket x v = x v := by
  change UniversalEnvelopingAlgebra.lift ℚ (LieModule.toEnd ℚ GL1 ℚ)
    (UniversalEnvelopingAlgebra.ι ℚ x) v = x v
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

/-- A value: `3 · id` acts on `2` by `6` in the Lie module made from the `U(𝔤𝔩₁)`-module `V`.
See more: Sawin, Quantum groups at roots of unity and modularity, §5, eq. (6), pdf p. 22.
Catalogue: rt-def-classical-tensor-multiplicity. -/
theorem ofModule_bracket_three_two :
    letI := LieModule.universalEnvelopingModule ℚ GL1 ℚ
    @Bracket.bracket GL1 ℚ
      (UniversalEnvelopingAlgebra.lieRingModuleOfModule ℚ GL1 ℚ).toBracket
      ((3 : ℚ) • LinearMap.id) (2 : ℚ) = 6 := by
  rw [ofModule_bracket]
  norm_num

end TensorMultiplicitySanity
