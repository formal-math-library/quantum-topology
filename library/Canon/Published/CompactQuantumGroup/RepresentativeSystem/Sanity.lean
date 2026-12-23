import Canon.Lemmas.Links.CompactQuantumGroup.Representatives
import Canon.Published.CompactQuantumGroup.RepresentativeSystem
import Canon.Published.QuantumGroup.CorepresentationFamily.Sanity
import Canon.StandardForms.CompactQuantumGroup.Sanity

/-!
# Tests of representatives of the irreducible corepresentations

Representatives exist and are unique up to equivalence. Inequivalent irreducible corepresentations
represent all classes when their coefficients span, such as the two characters of the group with two
elements.
-/

noncomputable section

open CompactMatrixQuantumGroup StandardForms.CompactQuantumGroup Published.QuantumGroup

universe u

namespace Published.CompactQuantumGroup.RepresentativeSystemSanity

section General

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {ι κ : Type*}
  {d : ι → ℕ} {e : κ → ℕ} {u : ∀ x, Matrix (Fin (d x)) (Fin (d x)) A}
  {w : ∀ x, Matrix (Fin (e x)) (Fin (e x)) A}

/-- Property. Representatives exist. -/
theorem exists_representatives (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) :
    ∃ (ι : Type u) (d : ι → ℕ) (u : ∀ x, Matrix (Fin (d x)) (Fin (d x)) A),
      IsRepresentativeSystem Δ u :=
  exists_isRepresentativeSystem Δ

/-- Property. Two choices of representatives are indexed by the same set and consist of equivalent
corepresentations. -/
theorem existsUnique_equiv (hu : IsRepresentativeSystem Δ u) (hw : IsRepresentativeSystem Δ w) :
    ∃! f : ι ≃ κ, ∀ x, IsUnitarilyEquivalent (u x) (w (f x)) := by
  choose f hf using fun x =>
    hw.exists_isUnitarilyEquivalent (hu.isUnitaryCorepMatrix x) (hu.isIrreducibleMatrix x)
  choose g hg using fun y =>
    hu.exists_isUnitarilyEquivalent (hw.isUnitaryCorepMatrix y) (hw.isIrreducibleMatrix y)
  have hui : ∀ x y, IsUnitarilyEquivalent (u x) (u y) → x = y := fun x y h =>
    of_not_not fun hne => hu.not_isUnitarilyEquivalent hne h
  have hwi : ∀ x y, IsUnitarilyEquivalent (w x) (w y) → x = y := fun x y h =>
    of_not_not fun hne => hw.not_isUnitarilyEquivalent hne h
  refine ⟨⟨f, g, fun x => (hui _ _ ((hf x).trans (hg _))).symm,
    fun y => (hwi _ _ ((hg y).trans (hf _))).symm⟩, hf, fun f' hf' => Equiv.ext fun x =>
      hwi _ _ ((hf' x).symm.trans (hf x))⟩

/-- Property. Inequivalent irreducible corepresentations represent all classes exactly when their
coefficients span all coefficients. -/
theorem isRepresentativeSystem_iff (hΔ : IsCompactQuantumGroup Δ)
    (hu : IsInequivalentIrreducible Δ u) : IsRepresentativeSystem Δ u ↔ matrixCoefficients Δ ≤
      Submodule.span ℂ (Set.range fun p : Σ x, Fin (d x) × Fin (d x) => u p.1 p.2.1 p.2.2) := by
  refine ⟨fun h => (matrixCoefficients_eq_span h).le, fun h => ⟨hu, fun {m v} hv hi => ?_⟩⟩
  by_contra! hne
  obtain ⟨ℓ, h₁, h₂⟩ := exists_dual hΔ hv hi ⟨0, hi.1⟩ ⟨0, hi.1⟩
  have hle : Submodule.span ℂ (Set.range fun p : Σ x, Fin (d x) × Fin (d x) => u p.1 p.2.1 p.2.2) ≤
      LinearMap.ker ℓ := Submodule.span_le.2 (by
    rintro _ ⟨⟨x, i, j⟩, rfl⟩
    exact h₂ _ _ (hu.isUnitaryCorepMatrix x).comul_apply (fun T hT => of_not_not fun h₀ =>
      hne x (isUnitarilyEquivalent_of_ne_zero (hu.isUnitaryCorepMatrix x).mem_unitary
        hv.mem_unitary (hu.isIrreducibleMatrix x) hi hT h₀).symm) i j)
  have h₀ := hle (h (apply_mem_matrixCoefficients hv ⟨0, hi.1⟩ ⟨0, hi.1⟩))
  rw [LinearMap.mem_ker, h₁, if_pos ⟨rfl, rfl⟩] at h₀
  exact one_ne_zero h₀

end General

/-! ## The group with two elements -/

open FinitePoints QuantumGroup.CorepresentationFamilySanity
  StandardForms.CompactQuantumGroupSanity

/-- Example. The two characters represent the irreducible corepresentations of the group with two
elements. -/
theorem isRepresentativeSystem_characters :
    IsRepresentativeSystem (d := fun _ : Fin 2 => 1) (comul fun x y : Fin 2 => x + y)
      characters := by
  refine (isRepresentativeSystem_iff (isCompactQuantumGroup_of_group add_assoc add_right_injective
    add_left_injective) isInequivalentIrreducible_characters).2 fun f _ => ?_
  have h : ∀ i, characters i 0 0 ∈ Submodule.span ℂ (Set.range fun p : Σ _ : Fin 2, Fin 1 × Fin 1 =>
      characters p.1 p.2.1 p.2.2) := fun i => Submodule.subset_span ⟨⟨i, 0, 0⟩, rfl⟩
  have hf : f = ((f 0 + f 1) / 2) • characters 0 0 0 + ((f 0 - f 1) / 2) • characters 1 0 0 := by
    ext i
    fin_cases i <;> simp [characters] <;> ring
  rw [hf]
  exact add_mem (Submodule.smul_mem _ _ (h 0)) (Submodule.smul_mem _ _ (h 1))

/-- Non-example. The trivial character alone does not represent all of them. -/
theorem not_isRepresentativeSystem_one :
    ¬IsRepresentativeSystem (d := fun _ : Unit => 1) (comul fun x y : Fin 2 => x + y)
      fun _ => 1 := fun h => by
  obtain ⟨_, T, h₁, -, h₂⟩ := h.exists_isUnitarilyEquivalent
    (isInequivalentIrreducible_characters.isUnitaryCorepMatrix 1)
    (isInequivalentIrreducible_characters.isIrreducibleMatrix 1)
  have h₃ : T 0 0 = 0 := by
    have := congrFun (congrFun (congrFun h₂ 0) 0) 1
    simp [characters, Matrix.mul_apply] at this
    exact self_eq_neg.1 this.symm
  have h₄ := congrFun (congrFun h₁ 0) 0
  simp [Matrix.mul_apply, h₃] at h₄

end Published.CompactQuantumGroup.RepresentativeSystemSanity

end
