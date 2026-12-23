import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Invariance.SystemValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Redundant.Steps

/-!
# The number of two maximal cut systems depends only on their handlebodies

The number of two systems does not depend on the isotopic transverse system by which it is
computed, and neutral steps on either side keep it.

## Main results

* `IsSystemValue.eq`: there is only one number;
* `IsSystemValue.of_neutralPath`: neutral steps on either side keep it.
-/

noncomputable section

open Set Module Function
open scoped Manifold ContDiff

namespace Canon.CodeValue

universe u

variable {k : Type u} [Field k] {E : CodeValue k} {F : Type} [TopologicalSpace F] [T2Space F]
  [CompactSpace F] [ConnectedSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
      [IsManifold (𝓡 2) ∞ F] {g : ℕ}
  {o : ManifoldOrientation (𝓡 2) F} {x x' y y' : CutVertex g F} {z z' : k}

/-- Isotopic upper systems transverse to a lower family have one value. -/
theorem IsCurveValue.congr_isotopyStep {a : Fin g → SimpleClosedCurve (𝓡 2) F}
    (ha : Pairwise (Disjoint on fun j => (a j).range)) (hA : ContainsCutSystem a)
    (h : y.IsIsotopyStep y')
    (hy : ∀ i j, (a j).IsTransverse (y.curve i)) (hy' : ∀ i j, (a j).IsTransverse (y'.curve i))
    (hz : IsCurveValue E o a y.curve z) : IsCurveValue E o a y'.curve z := by
  obtain ⟨f, σ, hf, hrange⟩ := h
  have h1 := hz.of_isotopy_upper hf ha (pairwise_disjoint_curve y) hA y.containsCutSystem hy
      (b' := y'.curve ∘ σ)
    (fun i j => hy' (σ i) j) fun i => (hrange i).symm
  have h2 := h1.comp_equiv (Equiv.refl _) σ.symm
  simpa [comp_assoc] using h2

/-- Two systems have only one number. -/
theorem IsSystemValue.eq (h : IsSystemValue E o x y z) (h' : IsSystemValue E o x y z') :
    z = z' := by
  obtain ⟨y₁, w, h₁, ht₁, hw, rfl⟩ := h
  obtain ⟨y₂, w', h₂, ht₂, hw', rfl⟩ := h'
  rw [(hw.congr_isotopyStep (pairwise_disjoint_curve x) x.containsCutSystem (h₁.symm.trans h₂) ht₁
      ht₂).unique hw']

/-- A neutral step of the lower system keeps the number. -/
theorem IsSystemValue.of_neutralStep_lower (h : IsSystemValue E o x y z)
    (hs : x.IsNeutralStep x') : IsSystemValue E o x' y z := by
  obtain ⟨y₁, w, h₁, ht₁, hw, rfl⟩ := h
  obtain ⟨y₂, h₂, ht₂⟩ := CutVertex.exists_isTransverse_family o
    (Sum.elim x.curve x'.curve) y₁
  have hx : ∀ i j, (x.curve j).IsTransverse (y₂.curve i) := fun i j => ht₂ (.inl j) i
  have hx' : ∀ i j, (x'.curve j).IsTransverse (y₂.curve i) := fun i j => ht₂ (.inr j) i
  exact ⟨y₂, w, h₁.trans h₂, hx',
    (hw.congr_isotopyStep (pairwise_disjoint_curve x) x.containsCutSystem h₂ ht₁
        hx).of_isNeutralStep_lower hs
      (pairwise_disjoint_curve y₂) hx hx' y₂.containsCutSystem, rfl⟩

/-- A neutral step of the upper system keeps the number. -/
theorem IsSystemValue.of_neutralStep_upper (h : IsSystemValue E o x y z)
    (hs : y.IsNeutralStep y') : IsSystemValue E o x y' z := by
  obtain ⟨x₁, hx₁, ht⟩ := CutVertex.exists_isTransverse_family o (Sum.elim y.curve y'.curve) x
  have hy : ∀ i j, (x₁.curve j).IsTransverse (y.curve i) := fun i j => (ht (.inl i) j).symm
  have hy' : ∀ i j, (x₁.curve j).IsTransverse (y'.curve i) := fun i j => (ht (.inr i) j).symm
  obtain ⟨y₁, w, h₁, ht₁, hw, rfl⟩ := h.of_neutralStep_lower (x' := x₁) (.inl hx₁)
  have hw' : IsSystemValue E o x₁ y' ((E.handleFactor ^ g)⁻¹ * w) :=
    ⟨y', w, .refl y', hy',
      (hw.congr_isotopyStep (pairwise_disjoint_curve x₁) x₁.containsCutSystem h₁.symm ht₁
          hy).of_isNeutralStep_upper hs
        (pairwise_disjoint_curve x₁) hy hy' x₁.containsCutSystem, rfl⟩
  exact hw'.of_neutralStep_lower (.inl hx₁.symm)

/-- Chains of neutral steps on either side keep the number. -/
theorem IsSystemValue.of_neutralPath (h : IsSystemValue E o x y z)
    (hx : Relation.ReflTransGen CutVertex.IsNeutralStep x x')
    (hy : Relation.ReflTransGen CutVertex.IsNeutralStep y y') : IsSystemValue E o x' y' z := by
  have h' : IsSystemValue E o x' y z := by
    induction hx with
    | refl => exact h
    | tail _ hs ih => exact ih.of_neutralStep_lower hs
  induction hy with
  | refl => exact h'
  | tail _ hs ih => exact ih.of_neutralStep_upper hs

end Canon.CodeValue

end
