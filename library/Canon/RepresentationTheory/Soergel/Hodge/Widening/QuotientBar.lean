import Canon.RepresentationTheory.Soergel.Hodge
import Mathlib.Algebra.MonoidAlgebra.Grading

open TensorProduct

namespace GradedBimodule.BarWidening

/-- The ring of Laurent polynomials `ℚ[x, x⁻¹]`, as the monoid algebra of `ℤ` (`x = single 1 1`).

See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1, unnumbered, pdf p. 5.
Catalogue: rt-def-quotient-bimodule-b-bar-graded-pieces. -/
abbrev L : Type := AddMonoidAlgebra ℚ ℤ

/-- The grading of `ℚ[x, x⁻¹]` by the exponent of `x`.

See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1, unnumbered, pdf p. 5.
Catalogue: rt-def-quotient-bimodule-b-bar-graded-pieces. -/
abbrev 𝓛 : ℤ → Submodule ℚ L := AddMonoidAlgebra.grade ℚ

/-- `a ⊗ op b ↦ ab`.

See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1, unnumbered, pdf p. 5.
Catalogue: rt-def-quotient-bimodule-b-bar-graded-pieces. -/
noncomputable def mulHom : L ⊗[ℚ] Lᵐᵒᵖ →ₐ[ℚ] L :=
  Algebra.TensorProduct.lift (AlgHom.id ℚ L)
    ((AlgHom.id ℚ L).comp (AlgEquiv.toOpposite ℚ L).symm.toAlgHom) fun _ _ => Commute.all _ _

/-- `ℚ[x, x⁻¹]` as a bimodule over itself.

See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1, unnumbered, pdf p. 5.
Catalogue: rt-def-quotient-bimodule-b-bar-graded-pieces. -/
noncomputable def regularBimod : ModuleCat.{0} (L ⊗[ℚ] Lᵐᵒᵖ) :=
  letI := Module.compHom L mulHom.toRingHom
  ModuleCat.of _ L

/-- The action on `ℚ[x, x⁻¹]` is multiplication through `mulHom`.

See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1, unnumbered, pdf p. 5.
Catalogue: rt-def-quotient-bimodule-b-bar-graded-pieces. -/
theorem regular_smul (y : L ⊗[ℚ] Lᵐᵒᵖ) (m : regularBimod) :
    @id L (y • m) = mulHom y * @id L m := rfl

/-- `mulHom` on pure tensors.

See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1, unnumbered, pdf p. 5.
Catalogue: rt-def-quotient-bimodule-b-bar-graded-pieces. -/
theorem mulHom_tmul (a : L) (b : Lᵐᵒᵖ) : mulHom (a ⊗ₜ b) = a * b.unop := by
  rw [mulHom, Algebra.TensorProduct.lift_tmul]; rfl

/-- The grading of `ℚ[x, x⁻¹]` as a bimodule over itself.

See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1, unnumbered, pdf p. 5.
Catalogue: rt-def-quotient-bimodule-b-bar-graded-pieces. -/
noncomputable def lGrading : ℤ → AddSubgroup regularBimod := fun i => (𝓛 i).toAddSubgroup

/-- Membership in `lGrading`.

See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1, unnumbered, pdf p. 5.
Catalogue: rt-def-quotient-bimodule-b-bar-graded-pieces. -/
theorem mem_lGrading {i : ℤ} {m : regularBimod} : m ∈ lGrading i ↔ @id L m ∈ 𝓛 i := Iff.rfl

/-- `ℚ[x, x⁻¹]` as a graded bimodule over itself, graded by the exponent of `x`.

See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1, unnumbered, pdf p. 5.
Catalogue: rt-def-quotient-bimodule-b-bar-graded-pieces. -/
noncomputable def regular : GradedBimodule.{0, 0} 𝓛 where
  bimod := regularBimod
  grading := lGrading
  isGrading :=
    { isInternal := DirectSum.Decomposition.isInternal 𝓛
      left_mem := fun {i j r m} hr hm => by
        rw [mem_lGrading, regular_smul, mulHom_tmul, MulOpposite.unop_one, mul_one]
        exact SetLike.mul_mem_graded hr (mem_lGrading.mp hm)
      right_mem := fun {i j r m} hr hm => by
        rw [mem_lGrading, regular_smul, mulHom_tmul, MulOpposite.unop_op, one_mul, mul_comm]
        exact SetLike.mul_mem_graded (mem_lGrading.mp hm) hr }

/-- `x`, of degree `1`.

See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1, unnumbered, pdf p. 5.
Catalogue: rt-def-quotient-bimodule-b-bar-graded-pieces. -/
noncomputable def x : L := AddMonoidAlgebra.single 1 1

/-- `x⁻¹`, of degree `-1`.

See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1, unnumbered, pdf p. 5.
Catalogue: rt-def-quotient-bimodule-b-bar-graded-pieces. -/
noncomputable def xInv : L := AddMonoidAlgebra.single (-1) 1

/-- `x⁻¹ x = 1`.

See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1, unnumbered, pdf p. 5.
Catalogue: rt-def-quotient-bimodule-b-bar-graded-pieces. -/
theorem xInv_mul_x : xInv * x = 1 := by
  rw [xInv, x, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
  norm_num

/-- Fact (1), the sub-bimodule: over `ℚ[x, x⁻¹]`, `B R₊ = B` for `B = R`: every `m = (m x⁻¹) x` is a
generator of `GradedBimodule.rightPositive`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1, unnumbered, pdf p. 5.
Catalogue: rt-def-quotient-bimodule-b-bar-graded-pieces. -/
theorem mem_rightPositive (m : L) : (show regular.bimod from m) ∈ regular.rightPositive :=
  Submodule.subset_span ⟨1, x, m * xInv, one_pos, AddMonoidAlgebra.single_mem_grade 1 1, by
    show m = mulHom ((1 : L) ⊗ₜ[ℚ] MulOpposite.op x) * (m * xInv)
    rw [mulHom_tmul, MulOpposite.unop_op, one_mul, mul_comm x, mul_assoc, xInv_mul_x, mul_one]⟩

/-- Fact (1), the quotient: over `ℚ[x, x⁻¹]`, `B̄ = 0` for `B = R`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1, unnumbered, pdf p. 5.
Catalogue: rt-def-quotient-bimodule-b-bar-graded-pieces. -/
theorem bar_eq_zero (y : regular.bar) : y = 0 := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective regular.rightPositive y
  exact (Submodule.Quotient.mk_eq_zero _).mpr (mem_rightPositive (show L from m))

/-- Fact (1), the graded pieces, a corollary of `bar_eq_zero`: every `(B̄)ᵢ` is zero, `(B̄)₀`
included. It holds for any subgroup of `B̄` and does not test the body of `barPiece`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1, unnumbered, pdf p. 5.
Catalogue: rt-def-quotient-bimodule-b-bar-graded-pieces. -/
theorem barPiece_eq_bot (i : ℤ) : regular.barPiece i = ⊥ :=
  (AddSubgroup.eq_bot_iff_forall _).mpr fun y _ ↦ bar_eq_zero y

/-- The bimodule `B = ℚ[x, x⁻¹]` itself is not zero: `B̄ = 0` is no collapse of `B`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1, unnumbered, pdf p. 5.
Catalogue: rt-def-quotient-bimodule-b-bar-graded-pieces. -/
theorem one_ne_zero_bimod : (show regular.bimod from (1 : L)) ≠ 0 :=
  one_ne_zero (α := L)

/-- Fact (2): the source's standing assumption on `R` (the coordinate ring of `𝔥`, linear terms in
degree `2`, so `R` vanishes in negative degrees) fails for
`ℚ[x, x⁻¹]`: `x⁻¹ ≠ 0` lies in degree `-1`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.1, unnumbered, pdf p. 15.
Catalogue: rt-def-quotient-bimodule-b-bar-graded-pieces. -/
theorem not_forall_neg_eq_bot : ¬ ∀ i : ℤ, i < 0 → 𝓛 i = ⊥ := by
  intro h
  have hmem : xInv ∈ 𝓛 (-1) := AddMonoidAlgebra.single_mem_grade (-1) 1
  rw [h (-1) (by norm_num), Submodule.mem_bot] at hmem
  have h1 : xInv * x = 0 := by rw [hmem, zero_mul]
  rw [xInv_mul_x] at h1
  exact one_ne_zero h1

end GradedBimodule.BarWidening
