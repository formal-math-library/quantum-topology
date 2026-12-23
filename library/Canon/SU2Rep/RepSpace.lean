import Canon.SU2Rep.Irreducible
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The space of `SU(2)`-representations of a group up to conjugation

The group `SU(2)` acts by conjugation on the set of representations
`Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ` of a group `Γ`.  The quotient, with the quotient of
the topology of pointwise convergence, is the *representation space* of `Γ`.  For a topological
space `X` with base point `x` one takes `Γ = FundamentalGroup X x`.

## Main definitions

* `SU2Rep.RepSpace Γ`: the topological space `Hom(Γ, SU(2)) / SU(2)`.
* `SU2Rep.RepSpace.mk ρ`: the conjugacy class of a representation `ρ`.
* `SU2Rep.irreducibleLocus Γ`: the set of classes of irreducible representations.
* `SU2Rep.RepSpace.IsRestriction f x y`: the class `y` is the restriction of the class `x` along
  a group homomorphism `f`.
-/

open Matrix

namespace SU2Rep

variable {Γ Γ' : Type*} [Group Γ] [Group Γ']

/-- The conjugate `γ ↦ g * ρ γ * g⁻¹` of a representation `ρ` of `Γ` in `SU(2)` by an element
`g` of `SU(2)`. -/
def conj (g : specialUnitaryGroup (Fin 2) ℂ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) :
    Γ →* specialUnitaryGroup (Fin 2) ℂ :=
  (MulAut.conj g).toMonoidHom.comp ρ

/-- Conjugacy of representations of `Γ` in `SU(2)`: `ρ` and `σ` are related when `σ` is the
conjugate of `ρ` by some element of `SU(2)`. -/
def conjSetoid (Γ : Type*) [Group Γ] : Setoid (Γ →* specialUnitaryGroup (Fin 2) ℂ) where
  r ρ σ := ∃ g : specialUnitaryGroup (Fin 2) ℂ, conj g ρ = σ
  iseqv :=
    { refl := fun ρ => ⟨1, by ext1 γ; simp [conj]⟩
      symm := by
        rintro ρ σ ⟨g, rfl⟩
        exact ⟨g⁻¹, by ext1 γ; simp [conj, mul_assoc]⟩
      trans := by
        rintro ρ σ τ ⟨g, rfl⟩ ⟨h, rfl⟩
        exact ⟨h * g, by ext1 γ; simp [conj, mul_assoc]⟩ }

/-- The topology of pointwise convergence on the set of representations of `Γ` in `SU(2)`: the
coarsest topology for which the evaluation `ρ ↦ ρ γ` is continuous for every `γ` in `Γ`. -/
@[reducible] noncomputable def homTopology (Γ : Type*) [Group Γ] :
    TopologicalSpace (Γ →* specialUnitaryGroup (Fin 2) ℂ) :=
  ⨅ γ : Γ, TopologicalSpace.induced (fun ρ => ρ γ) inferInstance

/-- The `SU(2)`-representation space of a group `Γ`: the topological space whose points are the
homomorphisms from `Γ` to `SU(2)` modulo conjugation by elements of `SU(2)`, with the quotient of
the topology of pointwise convergence.  A set of classes is open when the representations whose
classes lie in it form an open set.  For a space `X` with base point `x`, the representation
space of `X` is `RepSpace (FundamentalGroup X x)`.

See more: charles-marche-multicurves p.1
See more: charles-marche-multicurves p.5
Convention: representations are taken up to conjugation by SU(2) itself and all homomorphisms are included, reducible ones too; the natural topology is the quotient of the topology of pointwise convergence on the homomorphisms, which is the coarsest topology for which every trace function is continuous. -/
noncomputable def RepSpace (Γ : Type*) [Group Γ] : TopCat :=
  @TopCat.of (Quotient (conjSetoid Γ))
    (TopologicalSpace.coinduced (Quotient.mk (conjSetoid Γ)) (homTopology Γ))

/-- The class in the representation space of a representation `ρ` of `Γ` in `SU(2)`. -/
def RepSpace.mk (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) : RepSpace Γ :=
  Quotient.mk (conjSetoid Γ) ρ

/-- The irreducible locus of the representation space of `Γ`: the set of classes of irreducible
representations of `Γ` in `SU(2)`.

See more: charles-marche-multicurves p.5
See more: marche-santharoubane-asymptotics p.7 -/
def irreducibleLocus (Γ : Type*) [Group Γ] : Set (RepSpace Γ) :=
  {x | ∃ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ, RepSpace.mk ρ = x ∧ IsIrreducible ρ}

/-- Restriction of classes along a group homomorphism `f : Γ' →* Γ`, as a relation between the
two representation spaces: `IsRestriction f x y` says that the class `y` of representations of
`Γ'` is the restriction of the class `x` of representations of `Γ`, that is, `x` is the class of
some `ρ` and `y` is the class of `ρ ∘ f`.  For a continuous map of pointed spaces and `f` the
induced homomorphism of fundamental groups this is the restriction of representations.

See more: standard textbooks
Convention: the restriction map is given by its graph; every class has exactly one restriction. -/
def RepSpace.IsRestriction (f : Γ' →* Γ) (x : RepSpace Γ) (y : RepSpace Γ') : Prop :=
  ∃ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ, RepSpace.mk ρ = x ∧ RepSpace.mk (ρ.comp f) = y

end SU2Rep
