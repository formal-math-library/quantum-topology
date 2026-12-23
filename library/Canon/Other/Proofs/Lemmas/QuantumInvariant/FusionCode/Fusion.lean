import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Bigon
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Handle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Invariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.ReverseLower
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.SlideLowerValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.SlideUpperValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Sum

/-!
# The value of codes of a spherical fusion category

The weighted sum over colours by the classes of simple objects does not change under the moves of
Heegaard diagrams, and a circle without crossings or a handle multiplies it by fixed scalars.

## Main definitions

* `Canon.fusionValue`: the value of codes of a spherical fusion category of non-zero dimension.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] (A : Type u) [Category.{v} A]
  [Abelian A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [RigidCategory A] [PivotalCategory A] [IsSpherical A] [IsFusionCategory k A]
  (hdim : globalDim k A ≠ 0)

/-- The invariant value of codes that a spherical fusion category of non-zero dimension gives. -/
def fusionValue : CodeValue k :=
  haveI : Finite (SimpleClass A) := IsMultifusionCategory.finite_simpleClass (k := k)
  haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := A)
  { value := fun c => c.categoryValue k fun s : SimpleClass A => s.rep
    lowerFactor := 1
    upperFactor := globalDim k A
    handleFactor := 1
    lowerFactor_ne_zero := one_ne_zero
    upperFactor_ne_zero := hdim
    handleFactor_ne_zero := one_ne_zero
    value_equiv := fun c c₁ e σ τ h hu hl hs =>
      CrossingCode.categoryValue_eq_of_isRotated k _ h e σ τ
        (fun i => (hu i) ▸ List.IsRotated.refl _) (fun j => (hl j) ▸ List.IsRotated.refl _) hs
    value_isRotated := fun c c₁ h hu hl hs =>
      CrossingCode.categoryValue_eq_of_isRotated k _ h (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
        (fun i => by simpa using hu i) (fun j => by simpa using hl j) (fun p => congrFun hs p)
    value_reverseUpper := fun c i h =>
      CrossingCode.categoryValue_reverseUpper k _ (isCompleteSimpleFamily_rep k) h i
    value_reverseLower := fun c j h => CrossingCode.categoryValue_reverseLower k _ h j
    value_bigon := fun c c₁ h hc hc₁ hb =>
      CrossingCode.categoryValue_bigon k _ (fun s => qdim_simple_ne_zero s.rep) h hc.1 hc₁.1 hb
    value_slideLower := fun c c₁ h hc hc₁ hs =>
      CrossingCode.categoryValue_slideLower k _ h hc.1 hc₁.1 hs
    value_slideUpper := fun c c₁ h hc hc₁ hs =>
      CrossingCode.categoryValue_slideUpper k (isCompleteSimpleFamily_rep k) h hc.1 hc₁.1 hs
    value_addHandle := fun c σ h => by
      rw [one_mul]; exact h.categoryValue_addHandle (isCompleteSimpleFamily_rep k) σ
    value_addEmptyLower := fun c h => by rw [one_mul]; exact h.categoryValue_addEmptyLower _
    value_addEmptyUpper := fun c h => by
      rw [← familyDimension_rep]; exact h.categoryValue_addEmptyUpper _ }

/-- It is the weighted sum over colours by representatives of the simple classes. -/
theorem fusionValue_value {g g' n : ℕ} (c : CrossingCode g g' n) :
    haveI : Finite (SimpleClass A) := IsMultifusionCategory.finite_simpleClass (k := k)
    haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := A)
    (fusionValue k A hdim).value c = c.categoryValue k fun s : SimpleClass A => s.rep :=
  rfl

end Canon
