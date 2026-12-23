import Canon.Lemmas.QuantumGroup.CompactMatrix.Transfer
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.ConverseCorep
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.MonoidalEquivalence
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.RecognitionEquiv
import Canon.QuantumGroup.FreeOrthogonal.Proofs.FusionRules
import Canon.QuantumGroup.FreeOrthogonal.Statements

/-!
# The monoidal classification of free orthogonal quantum groups

Two free orthogonal quantum groups are monoidally equivalent exactly when their deformation
parameters agree, equivalently when their ratios `Tr(F* F)/c` agree, and a compact quantum group
is monoidally equivalent to `O⁺(F₁)` exactly when it is some `O⁺(F)` with the same ratio.
-/

open CategoryTheory MonoidalCategory Matrix

namespace CompactMatrixQuantumGroup

/-- The monoidal classification of the groups `O⁺(F)` by the parameter `q`, among themselves.

Route: equal ratios give models of cup data with the same parameter, hence an equivalence
(`FreeOrth.isMonoidallyEquivalent_freeOrthogonal`).  Conversely, in place of the uniqueness of
unitary fiber functors used by the source: by the fusion rules
(`freeOrthogonal_fusion_rules_proved`) an equivalence carries the fundamental corepresentation to
the fundamental one, and a unitary monoidal functor preserves the snake of the cup vector
(`FreeOrth.trace_div_eq_of_isMonoidallyEquivalent`). -/
theorem freeOrthogonal_monoidalEquivalence_iff {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (F₁ : GL (Fin n₁) ℂ) (F₂ : GL (Fin n₂) ℂ) (c₁ c₂ : ℝ) (hF₁ : IsAdmissibleParameter F₁ c₁)
    (hF₂ : IsAdmissibleParameter F₂ c₂) :
    (∃! q : ℝ, IsDeformationParameter F₁ c₁ q) ∧ (∃! q : ℝ, IsDeformationParameter F₂ c₂ q) ∧
      (∀ q₁ q₂ : ℝ, IsDeformationParameter F₁ c₁ q₁ → IsDeformationParameter F₂ c₂ q₂ →
        (IsMonoidallyEquivalent (freeOrthogonal F₁) (freeOrthogonal F₂) ↔ q₁ = q₂)) ∧
      (IsMonoidallyEquivalent (freeOrthogonal F₁) (freeOrthogonal F₂) ↔
        ((F₁ : Matrix (Fin n₁) (Fin n₁) ℂ).conjTranspose *
            (F₁ : Matrix (Fin n₁) (Fin n₁) ℂ)).trace.re / c₁ =
          ((F₂ : Matrix (Fin n₂) (Fin n₂) ℂ).conjTranspose *
            (F₂ : Matrix (Fin n₂) (Fin n₂) ℂ)).trace.re / c₂) := by
  have : NeZero n₁ := ⟨by omega⟩
  have : NeZero n₂ := ⟨by omega⟩
  have main : IsMonoidallyEquivalent (freeOrthogonal F₁) (freeOrthogonal F₂) ↔
      ((F₁ : Matrix (Fin n₁) (Fin n₁) ℂ).conjTranspose *
          (F₁ : Matrix (Fin n₁) (Fin n₁) ℂ)).trace.re / c₁ =
        ((F₂ : Matrix (Fin n₂) (Fin n₂) ℂ).conjTranspose *
          (F₂ : Matrix (Fin n₂) (Fin n₂) ℂ)).trace.re / c₂ := by
    refine ⟨fun h => ?_,
      fun h => FreeOrth.isMonoidallyEquivalent_freeOrthogonal hn₁ hn₂ hF₁ hF₂ h⟩
    obtain ⟨u₁, hirr₁, hne₁, hall₁, hzero₁, hone₁, hfus₁⟩ :=
      freeOrthogonal_fusion_rules_proved hn₁ F₁ c₁ hF₁
    obtain ⟨u₂, hirr₂, hne₂, hall₂, hzero₂, hone₂, hfus₂⟩ :=
      freeOrthogonal_fusion_rules_proved hn₂ F₂ c₂ hF₂
    apply FreeOrth.trace_div_eq_of_isMonoidallyEquivalent hn₁ hn₂ F₁ F₂ c₁ c₂ hF₁ hF₂ <;>
      assumption
  refine ⟨FreeOrth.existsUnique_qParameter hn₁
      (FreeOrth.ne_zero_of_mul_conj ((Matrix.isUnit_iff_isUnit_det _).1 F₁.isUnit) hF₁) hF₁,
    FreeOrth.existsUnique_qParameter hn₂
      (FreeOrth.ne_zero_of_mul_conj ((Matrix.isUnit_iff_isUnit_det _).1 F₂.isUnit) hF₂) hF₂,
    fun q₁ q₂ h₁ h₂ => main.trans
      (FreeOrth.qParameter_eq_iff h₁.1 h₂.1 h₁.2.1 h₂.2.1 h₁.2.2 h₂.2.2).symm, main⟩

/-- An admissible matrix whose ratio `Tr(F* F)/c` has absolute value at least two has size at
least two. -/
theorem two_le_of_two_le_abs_ratio {k : ℕ} {F : GL (Fin k) ℂ} {c : ℝ}
    (hF : IsAdmissibleParameter F c)
    (h : 2 ≤ |((F : Matrix (Fin k) (Fin k) ℂ).conjTranspose *
      (F : Matrix (Fin k) (Fin k) ℂ)).trace.re / c|) : 2 ≤ k := by
  by_contra hk
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · norm_num [Matrix.trace] at h
  · have e := congrArg Complex.re (congrFun (congrFun hF 0) 0)
    simp [Matrix.mul_apply] at e
    simp [Matrix.trace, Matrix.mul_apply, ← e] at h
    rw [abs_div] at h
    exact absurd h (not_le.2 ((div_self_le_one _).trans_lt one_lt_two))

/-- The monoidal classification of the free orthogonal quantum groups.

Route: the source deduces the corollary from its theorem on the unitary fiber functors of `A_o(F)`:
every `F₁` with the same ratio gives one, and there are no others.  Departure: neither fiber
functors nor Tannaka–Krein reconstruction are used.

* Equal ratios, in place of the first half of that theorem
  (`FreeOrth.isMonoidallyEquivalent_freeOrthogonal`): the morphisms between the tensor powers of the
  two fundamental corepresentations are Temperley–Lieb operators of the same parameter.  That there
  are no other morphisms, for which the source cites Banica, is `FreeOrth.isTLModel_freeOrthogonal`.
* The converse among the groups `O⁺(F)`, in place of the second half
  (`FreeOrth.trace_div_eq_of_isMonoidallyEquivalent`): by Banica's fusion rules
  (`freeOrthogonal_fusion_rules_proved`) an equivalence carries the fundamental corepresentation to
  the fundamental one, and a unitary monoidal functor preserves the snake of the cup vector.  Both
  directions together are `freeOrthogonal_monoidalEquivalence_iff`.
* The converse for any quantum group, in place of the second half
  (`FreeOrth.exists_isIsomorphic_of_isMonoidallyEquivalent`): an equivalence with `O⁺(F₁)` pulls the
  fundamental corepresentation back to a corepresentation `v` with an isometric vector of the same
  snake parameter; dimension counting makes `v` a Temperley–Lieb model, so the universal morphism
  from `A_o(F)` is bijective on the coefficient algebras.
* Isomorphic quantum groups are monoidally equivalent (`IsIsomorphic.isMonoidallyEquivalent`). -/
theorem freeOrthogonal_monoidal_classification_proved {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (F₁ : GL (Fin n₁) ℂ) (F₂ : GL (Fin n₂) ℂ) (c₁ c₂ : ℝ) (hF₁ : IsAdmissibleParameter F₁ c₁)
    (hF₂ : IsAdmissibleParameter F₂ c₂) :
    (∃! q : ℝ, IsDeformationParameter F₁ c₁ q) ∧ (∃! q : ℝ, IsDeformationParameter F₂ c₂ q) ∧
      (∀ q₁ q₂ : ℝ, IsDeformationParameter F₁ c₁ q₁ → IsDeformationParameter F₂ c₂ q₂ →
        (IsMonoidallyEquivalent (freeOrthogonal F₁) (freeOrthogonal F₂) ↔ q₁ = q₂)) ∧
      (IsMonoidallyEquivalent (freeOrthogonal F₁) (freeOrthogonal F₂) ↔
        ((F₁ : Matrix (Fin n₁) (Fin n₁) ℂ).conjTranspose *
            (F₁ : Matrix (Fin n₁) (Fin n₁) ℂ)).trace.re / c₁ =
          ((F₂ : Matrix (Fin n₂) (Fin n₂) ℂ).conjTranspose *
            (F₂ : Matrix (Fin n₂) (Fin n₂) ℂ)).trace.re / c₂) ∧
      ∀ (m : ℕ) (G : CompactMatrixQuantumGroup.{0} m),
        IsMonoidallyEquivalent G (freeOrthogonal F₁) ↔
          ∃ (k : ℕ) (F : GL (Fin k) ℂ) (c : ℝ), IsAdmissibleParameter F c ∧
            ((F : Matrix (Fin k) (Fin k) ℂ).conjTranspose *
                (F : Matrix (Fin k) (Fin k) ℂ)).trace.re / c =
              ((F₁ : Matrix (Fin n₁) (Fin n₁) ℂ).conjTranspose *
                (F₁ : Matrix (Fin n₁) (Fin n₁) ℂ)).trace.re / c₁ ∧
            IsIsomorphic G (freeOrthogonal F) := by
  have : NeZero n₁ := ⟨by omega⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ :=
    freeOrthogonal_monoidalEquivalence_iff hn₁ hn₂ F₁ F₂ c₁ c₂ hF₁ hF₂
  refine ⟨h₁, h₂, h₃, h₄, fun m G =>
    ⟨FreeOrth.exists_isIsomorphic_of_isMonoidallyEquivalent hn₁ F₁ hF₁, ?_⟩⟩
  rintro ⟨k, F, c, hF, hr, hiso⟩
  have hc₁ := FreeOrth.ne_zero_of_mul_conj ((Matrix.isUnit_iff_isUnit_det _).1 F₁.isUnit) hF₁
  have hk : 2 ≤ k := two_le_of_two_le_abs_ratio hF
    (hr ▸ FreeOrth.two_le_abs_trace_div hn₁ hc₁ hF₁)
  exact hiso.isMonoidallyEquivalent.trans
    (FreeOrth.isMonoidallyEquivalent_freeOrthogonal hk hn₁ hF hF₁ hr)

end CompactMatrixQuantumGroup
