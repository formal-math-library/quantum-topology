import Canon.Lemmas.StatementNotions.AdjointSectionBracket.TrivialTorsor
import Canon.StatementNotions.AdjointSectionBracket

/-!
# Tests for the bracket of sections of the adjoint bundle

* The value of a bracket along any map to the torsor is the bracket of the values.
* The bracket is alternating, additive, bilinear over the functions on the base and satisfies the
  Jacobi identity; for a commutative group it vanishes.
* On a trivial torsor there are sections with any two values at the unit, and the value of their
  bracket is the bracket of these values.  For `SL₂` the bracket of sections with the upper and
  the lower nilpotent matrix as values has the value `diag(1, -1)`; such sections exist and their
  bracket is not zero.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
open HopfAlgebra ClassicalLanglands
open scoped MonObj

namespace StatementNotions.AdjointSectionBracketSanity

section General

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}

/-- The value of a bracket along a map to the torsor is the bracket of the values. -/
theorem value_bracket {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ P.tot)
    (s s' : Γ(P.adjointBundle, ⊤)) :
    (SchemeTorsor.functionsMap g).toLinearMap.rTensor (PointDerivation k H)
        (P.sectionFunction (adjointSectionBracket P s s')) =
      ⁅(SchemeTorsor.functionsMap g).toLinearMap.rTensor (PointDerivation k H)
          (P.sectionFunction s),
        (SchemeTorsor.functionsMap g).toLinearMap.rTensor (PointDerivation k H)
          (P.sectionFunction s')⁆ :=
  rTensor_lie _ _ _

/-- A section is determined by its function. -/
theorem ext_sectionFunction {s s' : Γ(P.adjointBundle, ⊤)}
    (h : P.sectionFunction s = P.sectionFunction s') : s = s' :=
  Subtype.ext h

/-- The bracket of a section with itself is zero. -/
theorem bracket_self (s : Γ(P.adjointBundle, ⊤)) : adjointSectionBracket P s s = 0 :=
  ext_sectionFunction (lie_self (P.sectionFunction s))

/-- Swapping the two sections changes the sign. -/
theorem bracket_swap (s s' : Γ(P.adjointBundle, ⊤)) :
    adjointSectionBracket P s' s = -adjointSectionBracket P s s' :=
  ext_sectionFunction (lie_skew (P.sectionFunction s') (P.sectionFunction s)).symm

/-- The bracket is additive in each section. -/
theorem bracket_add (s t s' : Γ(P.adjointBundle, ⊤)) :
    adjointSectionBracket P (s + t) s' =
        adjointSectionBracket P s s' + adjointSectionBracket P t s' ∧
      adjointSectionBracket P s' (s + t) =
        adjointSectionBracket P s' s + adjointSectionBracket P s' t :=
  ⟨ext_sectionFunction (add_lie (P.sectionFunction s) (P.sectionFunction t) (P.sectionFunction s')),
    ext_sectionFunction (lie_add (P.sectionFunction s') (P.sectionFunction s) (P.sectionFunction t))⟩

/-- The bracket is linear over the functions on the base. -/
theorem bracket_smul (r : Γ(Y.left, ⊤)) (s s' : Γ(P.adjointBundle, ⊤)) :
    adjointSectionBracket P (r • s) s' = r • adjointSectionBracket P s s' :=
  ext_sectionFunction (smul_lie (show totalSections Y.hom P.proj.left ⊤ from (P.proj.left.app ⊤).hom r)
    (P.sectionFunction s) (P.sectionFunction s'))

/-- The Jacobi identity. -/
theorem bracket_jacobi (a b c : Γ(P.adjointBundle, ⊤)) :
    adjointSectionBracket P a (adjointSectionBracket P b c) +
        adjointSectionBracket P b (adjointSectionBracket P c a) +
      adjointSectionBracket P c (adjointSectionBracket P a b) = 0 :=
  ext_sectionFunction (lie_jacobi (P.sectionFunction a) (P.sectionFunction b) (P.sectionFunction c))

/-- For a commutative group every bracket of sections is zero. -/
theorem bracket_eq_zero_of_isCocomm [Coalgebra.IsCocomm k H] (s s' : Γ(P.adjointBundle, ⊤)) :
    adjointSectionBracket P s s' = 0 := by
  refine ext_sectionFunction ?_
  have hLie : ∀ ξ η' : PointDerivation k H, ⁅ξ, η'⁆ = 0 := fun ξ η' => PointDerivation.ext fun a => by
    rw [PointDerivation.toForm_lie, mul_comm]
    simp
  show (⁅P.sectionFunction s, P.sectionFunction s'⁆ :
    totalSections Y.hom P.proj.left ⊤ ⊗[k] PointDerivation k H) = 0
  induction P.sectionFunction s with
  | zero => exact zero_lie (P.sectionFunction s')
  | add x y hx hy =>
    exact (add_lie x y (P.sectionFunction s')).trans
      ((congrArg₂ (· + ·) hx hy).trans (add_zero _))
  | tmul a ξ =>
    induction P.sectionFunction s' with
    | zero => exact lie_zero (a ⊗ₜ[k] ξ)
    | add x y hx hy =>
      exact (lie_add (a ⊗ₜ[k] ξ) x y).trans ((congrArg₂ (· + ·) hx hy).trans (add_zero _))
    | tmul b η' => rw [LieAlgebra.ExtendScalars.bracket_tmul, hLie, tmul_zero]

variable [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]

/-- On a trivial torsor two sections with values `ξ` and `ζ` at the unit have a bracket with value
`⁅ξ, ζ⁆` there. -/
theorem exists_sections_bracket_value (ξ ζ : PointDerivation k H) :
    ∃ s s' : Γ((trivialTorsor H Y).adjointBundle, ⊤),
      let e := (SchemeTorsor.functionsMap (unitSection H Y)).toLinearMap.rTensor (PointDerivation k H)
      e (SchemeTorsor.sectionFunction _ s) = 1 ⊗ₜ[k] ξ ∧
        e (SchemeTorsor.sectionFunction _ s') = 1 ⊗ₜ[k] ζ ∧
        e (SchemeTorsor.sectionFunction _ (adjointSectionBracket _ s s')) = 1 ⊗ₜ[k] ⁅ξ, ζ⁆ := by
  obtain ⟨s, hs⟩ := exists_section_value_unit (Y := Y) ξ
  obtain ⟨s', hs'⟩ := exists_section_value_unit (Y := Y) ζ
  refine ⟨s, s', hs, hs', ?_⟩
  rw [value_bracket, hs, hs', LieAlgebra.ExtendScalars.bracket_tmul, mul_one]

end General

section SpecialLinear

open HopfAlgebra.SpecialLinearFunctions (tangentMatrix tangentMatrix_lie)

/-- For `SL₂` on the point: if two sections have the upper and the lower nilpotent matrix as values
at the unit, their bracket has the value `diag(1, -1)` there. -/
theorem specialLinear_upper_lower :
    ∀ (s s' : Γ((trivialTorsor (SpecialLinearFunctions ℚ 2) pointSpec).adjointBundle, ⊤))
      (ξ ζ : PointDerivation ℚ (SpecialLinearFunctions ℚ 2)),
      tangentMatrix ξ = !![0, 1; 0, 0] → tangentMatrix ζ = !![0, 0; 1, 0] →
      valueAtUnit (SchemeTorsor.sectionFunction _ s) = 1 ⊗ₜ[ℚ] ξ →
      valueAtUnit (SchemeTorsor.sectionFunction _ s') = 1 ⊗ₜ[ℚ] ζ →
      ∃ h, tangentMatrix h = !![1, 0; 0, -1] ∧
        valueAtUnit (SchemeTorsor.sectionFunction _ (adjointSectionBracket _ s s')) =
          1 ⊗ₜ[ℚ] h := by
  intro s s' ξ ζ hξ hζ hs hs'
  refine ⟨⁅ξ, ζ⁆, ?_, ?_⟩
  · rw [tangentMatrix_lie, hξ, hζ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · exact (valueAtUnit_lie _ _).trans (by
      rw [hs, hs', LieAlgebra.ExtendScalars.bracket_tmul, mul_one])

/-- For `SL₂` on the point there are such sections, and their bracket is not zero. -/
theorem specialLinear_bracket_ne_zero :
    ∃ s s' : Γ((trivialTorsor (SpecialLinearFunctions ℚ 2) pointSpec).adjointBundle, ⊤),
      adjointSectionBracket _ s s' ≠ 0 := by
  obtain ⟨s, s', ξ, ζ, hξ, hζ, hs, hs'⟩ := exists_upper_lower
  refine ⟨s, s', fun hz => ?_⟩
  obtain ⟨h, hm, hv⟩ := specialLinear_upper_lower s s' ξ ζ hξ hζ hs hs'
  rw [hz] at hv
  have h0 : h = 0 := one_tmul_injective (hv.symm.trans
    ((map_zero valueAtUnit).trans (tmul_zero _ _).symm))
  rw [h0] at hm
  have := congrFun (congrFun hm 0) 0
  simp at this

end SpecialLinear

end StatementNotions.AdjointSectionBracketSanity

end
