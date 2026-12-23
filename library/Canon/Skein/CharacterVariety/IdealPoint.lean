import Canon.Skein.CharacterVariety.Trace
import Canon.RepresentationTheory.Smooth.BruhatTits.Tree
import Canon.NumberTheory.GlobalField.Adele
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.GroupTheory.HNNExtension
import Mathlib.GroupTheory.PushoutI
import Mathlib.RingTheory.AlgebraicIndependent.Basic

open scoped MatrixGroups

noncomputable section

universe u v w

namespace Skein

variable (π : Type u) [Group π]

structure CharacterCurve (F : Type v) [Field F] [Algebra ℂ F] where
  χ : characterRing ℂ 2 π →ₐ[ℂ] F
  trdeg : Algebra.trdeg ℂ F = 1
  gen : IntermediateField.adjoin ℂ (Set.range χ) = ⊤

variable {π}

namespace CharacterCurve

variable {F : Type v} [Field F] [Algebra ℂ F] (C : CharacterCurve π F)

def traceFn (γ : π) : F :=
  C.χ (characterTrace ℂ 2 π γ)

def points : Set (sl2CharacterVariety π) :=
  {x | RingHom.ker C.χ ≤ x.asIdeal}

def IsIdealPoint (x : FunctionField.Place ℂ F) : Prop :=
  ∃ a, C.χ a ∉ x.1

def IsRegularAt (x : FunctionField.Place ℂ F) (γ : π) : Prop :=
  C.traceFn γ ∈ x.1

end CharacterCurve

namespace RepresentationCurve

variable {F' : Type w} [Field F'] [Algebra ℂ F']

def treeAct (ρ : π →* SL(2, F')) (O : ValuationSubring F') (γ : π)
    (v : BruhatTits.TreeVertex O F') : BruhatTits.TreeVertex O F' :=
  Matrix.SpecialLinearGroup.toGL (ρ γ) • v

def IsNontrivialTreeAction (ρ : π →* SL(2, F')) (O : ValuationSubring F') : Prop :=
  ∀ v, ∃ γ, treeAct ρ O γ v ≠ v

end RepresentationCurve

variable (π) in
structure SLnCharacterCurve (n : ℕ) (F : Type v) [Field F] [Algebra ℂ F] where
  χ : characterRing ℂ n π →ₐ[ℂ] F
  trdeg : Algebra.trdeg ℂ F = 1
  gen : IntermediateField.adjoin ℂ (Set.range χ) = ⊤

namespace SLnCharacterCurve

variable {n : ℕ} {F : Type v} [Field F] [Algebra ℂ F] (C : SLnCharacterCurve π n F)

def slnTraceFn (γ : π) : F :=
  C.χ (characterTrace ℂ n π γ)

def slnPoints : Set (MaximalSpectrum (characterRing ℂ n π)) :=
  {x | RingHom.ker C.χ ≤ x.asIdeal}

def IsSLnIdealPoint (x : FunctionField.Place ℂ F) : Prop :=
  ∃ a, C.χ a ∉ x.1

end SLnCharacterCurve

def IsNontrivialVertexAction (G : Type*) (V : Type*) [Group G] [MulAction G V] : Prop :=
  ∀ v : V, MulAction.stabilizer G v ≠ ⊤

end Skein

def Group.SplitsNontrivially (G : Type u) [Group G] : Prop :=
  (∃ A : Bool → Subgroup G, (∀ b, A b ≠ ⊤) ∧
    Function.Bijective (Monoid.PushoutI.lift (φ := fun b => Subgroup.inclusion
        (show A true ⊓ A false ≤ A b by cases b; exacts [inf_le_right, inf_le_left]))
      (fun b => (A b).subtype) (A true ⊓ A false).subtype
      (fun _ => MonoidHom.ext fun _ => rfl))) ∨
  ∃ (H : Type u) (_ : Group H) (A B : Subgroup H) (φ : A ≃* B),
    Nonempty (G ≃* HNNExtension H A B φ)
