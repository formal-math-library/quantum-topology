import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.UnitInterval

/-!
# Reduced mapping cones of based maps

The reduced mapping cone of a based map of spaces, glued at time `0`, with the maps out of it.
-/

noncomputable section

namespace Canon

open scoped unitInterval

variable {A X Z : Type} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Z]

/-- The points of a reduced mapping cone are glued by these relations. -/
def coneRel (i : C(A, X)) (a₀ : A) (x₀ : X) (u v : (A × I) ⊕ X) : Prop :=
  ∃ a τ, u = .inl (a, τ) ∧
    ((τ = 0 ∧ v = .inr (i a)) ∨ ((τ = 1 ∨ a = a₀) ∧ v = .inr x₀))

/-- The reduced mapping cone of a based map, glued at time `0`. -/
abbrev MappingCone (i : C(A, X)) (a₀ : A) (x₀ : X) : Type := Quot (coneRel i a₀ x₀)

namespace MappingCone

variable {i : C(A, X)} {a₀ : A} {x₀ : X}

/-- The inclusion of the target. -/
def ofTarget (i : C(A, X)) (a₀ : A) (x₀ : X) : C(X, MappingCone i a₀ x₀) :=
  ⟨fun x => Quot.mk _ (.inr x), continuous_quot_mk.comp continuous_inr⟩

/-- The lines of the cone. -/
def ofLine (i : C(A, X)) (a₀ : A) (x₀ : X) : C(A × I, MappingCone i a₀ x₀) :=
  ⟨fun p => Quot.mk _ (.inl p), continuous_quot_mk.comp continuous_inl⟩

theorem ofLine_zero (a : A) : ofLine i a₀ x₀ (a, 0) = ofTarget i a₀ x₀ (i a) :=
  Quot.sound ⟨a, 0, rfl, .inl ⟨rfl, rfl⟩⟩

theorem ofLine_one (a : A) : ofLine i a₀ x₀ (a, 1) = ofTarget i a₀ x₀ x₀ :=
  Quot.sound ⟨a, 1, rfl, .inr ⟨.inl rfl, rfl⟩⟩

theorem ofLine_base (τ : I) : ofLine i a₀ x₀ (a₀, τ) = ofTarget i a₀ x₀ x₀ :=
  Quot.sound ⟨a₀, τ, rfl, .inr ⟨.inr rfl, rfl⟩⟩

/-- A property of the points of the cone holds everywhere when it holds on both pieces. -/
theorem induction {P : MappingCone i a₀ x₀ → Prop} (line : ∀ a τ, P (ofLine i a₀ x₀ (a, τ)))
    (target : ∀ x, P (ofTarget i a₀ x₀ x)) (c : MappingCone i a₀ x₀) : P c := by
  obtain ⟨⟨a, τ⟩ | x⟩ := c
  exacts [line a τ, target x]

/-- A map out of a mapping cone. -/
def desc (f : C(X, Z)) (H : C(A × I, Z)) (h₀ : ∀ a, H (a, 0) = f (i a))
    (h₁ : ∀ a, H (a, 1) = f x₀) (hb : ∀ τ, H (a₀, τ) = f x₀) : C(MappingCone i a₀ x₀, Z) where
  toFun := Quot.lift (Sum.elim H f) (by
    rintro _ _ ⟨a, τ, rfl, ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩⟩
    exacts [h₀ a, h₁ a, hb τ])
  continuous_toFun := continuous_quot_lift _ (continuous_sumElim.2 ⟨H.continuous, f.continuous⟩)

end MappingCone

end Canon

end
