import Canon.Lemmas.ComplementaryLemmas.ContinuousVariation.Models.GeneralLinear
import Canon.Lemmas.ComplementaryLemmas.LocalTrait.UnipotentRepresentation

noncomputable section

namespace ComplementaryLemmas

open CategoryTheory AlgebraicGeometry GeneralLinearCorep

section General

variable {K : Type} [Field K] [TopologicalSpace K] {n : ℕ} {π : Type} [Group π]
  [TopologicalSpace π] {R : Type} [CommRing R] [Algebra K R]

/-- The maps of `finiteContinuousMaps` are the continuous maps to finite-dimensional subspaces. -/
theorem mem_finiteContinuousMaps_iff_continuous [IsTopologicalRing K] {T M : Type*}
    [TopologicalSpace T] [AddCommGroup M] [Module K M] (o : T → M) :
    o ∈ finiteContinuousMaps K T M ↔ ∃ (W : Submodule K M) (_ : Module.Finite K W)
      (h : ∀ t, o t ∈ W), @Continuous _ _ _ (moduleTopology K W) fun t => (⟨o t, h t⟩ : W) :=
  mem_finiteContinuousMaps_iff

/-- For a discrete group of loops, restricted variation is the Betti notion of the library. -/
theorem isContinuousVariation_discrete_iff [DiscreteTopology π]
    {G : CommAlgCat.{0} K ⥤ GrpCat.{0}} {R : CommAlgCat.{0} K}
    (F : LoopGroupoid π ⥤ ActionCategory (G.obj R) PUnit.{1}) :
    IsContinuousVariation F ↔ IsRestrictedVariation G F :=
  isContinuousVariation_iff

variable [IsTopologicalRing K] [ContinuousInv π]

/-- For `Ǧ = GLₙ`, a homomorphism `π → GLₙ(R)` has restricted variation exactly when its matrix
coefficients are continuous maps to finite-dimensional subspaces of `R`. -/
theorem isContinuousVariation_matrix_iff (r : π →* (Matrix (Fin n) (Fin n) R)ˣ) :
    IsContinuousVariation (matrixLocalSystem K r) ↔
      ∀ i j, (fun γ => (r γ : Matrix (Fin n) (Fin n) R) i j) ∈ finiteContinuousMaps K π R := by
  rw [isContinuousVariation_generalLinear_iff fun _ => continuous_inv (G := π)]
  simp only [glMatEquiv_matrixLocalSystem]
  exact ⟨fun h => h (LoopGroupoid.base π), fun h _ => h⟩

/-- For `Ǧ = GLₙ` and coefficients in the field `K`, the local systems of restricted variation are
the continuous representations `π → GLₙ(K)`. -/
theorem isContinuousVariation_matrix_self_iff (r : π →* (Matrix (Fin n) (Fin n) K)ˣ) :
    IsContinuousVariation (matrixLocalSystem K r) ↔
      ∀ i j, Continuous fun γ => (r γ : Matrix (Fin n) (Fin n) K) i j := by
  simp only [isContinuousVariation_matrix_iff, mem_finiteContinuousMaps_self]

end General

section Examples

/-- The action of `ℤ_p` on `ℚ_p²` by `x ↦ [[1, x], [0, 1]]`, the monodromy of a `p`-adic local
system around a puncture, has restricted variation. -/
theorem isContinuousVariation_unipotent (p : ℕ) [Fact p.Prime] :
    IsContinuousVariation (matrixLocalSystem ℚ_[p] ((unipotentHom ℚ_[p]).comp
      (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.toMultiplicative)) := by
  rw [isContinuousVariation_matrix_self_iff]
  intro i j
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact continuous_subtype_val.comp continuous_toAdd
  · exact continuous_const
  · exact continuous_const

/-- Some homomorphism `ℤ_2 → GL₂(ℚ_3)` is not of restricted variation: it is not continuous. -/
theorem exists_not_isContinuousVariation_padic :
    ∃ r : Multiplicative ℤ_[2] →* (Matrix (Fin 2) (Fin 2) ℚ_[3])ˣ,
      ¬ IsContinuousVariation (matrixLocalSystem ℚ_[3] r) := by
  obtain ⟨f, hf⟩ := LocalTrait.exists_addMonoidHom_ne_zero
  refine ⟨(unipotentHom ℚ_[3]).comp f.toMultiplicative, fun h => hf ?_⟩
  rw [isContinuousVariation_matrix_self_iff] at h
  have hc : Continuous f := (h 0 1).comp continuous_ofAdd
  refine LocalTrait.eq_zero_of_isContinuousLinear f ?_
  rw [Representation.IsContinuousLinear, ← eq_moduleTopology ℚ_[3] (ℚ_[3] × ℚ_[3])]
  exact (((continuous_fst.comp continuous_snd).add ((hc.comp (continuous_toAdd.comp
    continuous_fst)).mul (continuous_snd.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))

/-- Continuity is a condition, also with coefficients in the field. -/
theorem exists_not_isContinuousVariation : ∃ (Γ : Type) (_ : Groupoid.{0} Γ)
    (_ : ∀ x : Γ, TopologicalSpace (x ⟶ x)) (F : Γ ⥤ ActionCategory
      ((Module.generalLinearGroupFunctor ℚ_[3] (Fin 2 → ℚ_[3])).obj (CommAlgCat.of ℚ_[3] ℚ_[3]))
      PUnit.{1}),
    ¬ IsContinuousVariation F := by
  obtain ⟨r, hr⟩ := exists_not_isContinuousVariation_padic
  exact ⟨_, _, _, _, hr⟩

/-- The local system on the circle with monodromy `t` over `ℚ[t, t⁻¹]` is not of restricted
variation: the powers of `t` span a space of infinite dimension. -/
theorem not_isContinuousVariation_laurent :
    ¬ IsContinuousVariation (matrixLocalSystem ℚ
      ((Units.map (Matrix.scalar (Fin 1)).toMonoidHom).comp
        (AddMonoidAlgebra.of ℚ ℤ).toHomUnits)) := by
  intro h
  rw [isContinuousVariation_matrix_iff] at h
  have hb : LinearIndependent ℚ fun m : Multiplicative ℤ => AddMonoidAlgebra.of ℚ ℤ m := by
    refine (congrArg (fun v => LinearIndependent ℚ v) (funext fun m => ?_)).mpr
      ((AddMonoidAlgebra.basis ℤ ℚ).linearIndependent.comp _ Multiplicative.toAdd.injective)
    rw [Function.comp_apply, AddMonoidAlgebra.basis_apply]
    rfl
  have h1 : (Submodule.span ℚ (Set.range fun m : Multiplicative ℤ =>
      AddMonoidAlgebra.of ℚ ℤ m)).FG := mem_finiteContinuousMaps_iff_fg.1 (h 0 0)
  have := Module.Finite.iff_fg.mpr h1
  exact Module.Finite.not_linearIndependent_of_infinite _ (linearIndependent_span hb)

/-- Restricted variation is a condition, also for discrete groups of loops. -/
theorem exists_not_isContinuousVariation_discrete : ∃ (Γ : Type) (_ : Groupoid.{0} Γ)
    (_ : ∀ x : Γ, TopologicalSpace (x ⟶ x)) (_ : ∀ x : Γ, DiscreteTopology (x ⟶ x))
    (R : CommAlgCat.{0} ℚ) (F : Γ ⥤ ActionCategory
      ((Module.generalLinearGroupFunctor ℚ (Fin 1 → ℚ)).obj R) PUnit.{1}),
    ¬ IsContinuousVariation F :=
  ⟨_, _, _, fun _ => inferInstance, _, _, not_isContinuousVariation_laurent⟩

end Examples

end ComplementaryLemmas

end
