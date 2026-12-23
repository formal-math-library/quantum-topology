import Canon.Skein.Quandle.Structure
import Canon.Topology.Knot.FiniteType.WeightSystem
import Canon.Topology.ThreeManifold.KnotComplement
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Group

universe u v

open Quandles Topology
open scoped Manifold

noncomputable section

local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace KnotTube

variable {f : Circle → 𝕊³} (T : KnotTube f)

set_option hygiene false in
local notation "π₁K" => FundamentalGroup (↥(Set.range f)ᶜ) (T.torus (1, 1))

/-- The meridian `μ ∈ π₁(S³ ∖ K, T(1,1))`, the class of the loop `w ↦ T(1, w)`.
See more: ohtsuki-problems-invariants, §5.2, unnumbered, prose (p. 458).
Catalogue: qt-def-knot-quandle. -/
def meridianElement : π₁K :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T.meridian)

set_option hygiene false in
local notation "μ" => KnotTube.meridianElement T

/-- The peripheral subgroup `P`, the image of `π₁` of the boundary torus, intersected with the
centraliser of `μ` (which contains it, `π₁(T²)` being abelian), so that `μ` commutes with `P`.
See more: ohtsuki-problems-invariants, §5.2, unnumbered, prose (p. 458).
Catalogue: qt-def-knot-quandle. -/
def peripheralSubgroup : Subgroup π₁K :=
  (FundamentalGroup.map T.torus (1, 1)).range ⊓ Subgroup.centralizer {μ}

end KnotTube

namespace Quandle

variable (X : Type u) [Quandle X] (A : Type v) [AddCommGroup A]

/-- `C²_Q(X; A)`: the maps `g : X × X → A` (curried) with `g(x, x) = 0`; `C¹_Q(X; A) = X → A`.
See more: ohtsuki-problems-invariants, §5.3, unnumbered, prose (p. 459).
Catalogue: qt-def-quandle-cochain-complex. -/
def cochains₂ : AddSubgroup (X → X → A) where
  carrier := {g | ∀ x, g x x = 0}
  add_mem' hg hh x := by simp only [Pi.add_apply, hg x, hh x, add_zero]
  zero_mem' _ := rfl
  neg_mem' hg x := by simp only [Pi.neg_apply, hg x, neg_zero]

/-- `C³_Q(X; A)`: the maps `g : X³ → A` with `g(x, x, y) = 0` and `g(x, y, y) = 0`.
See more: ohtsuki-problems-invariants, §5.3, unnumbered, prose (p. 459).
Catalogue: qt-def-quandle-cochain-complex. -/
def cochains₃ : AddSubgroup (X → X → X → A) where
  carrier := {g | ∀ x y, g x x y = 0 ∧ g x y y = 0}
  add_mem' hg hh x y := ⟨by simp only [Pi.add_apply, (hg x y).1, (hh x y).1, add_zero],
    by simp only [Pi.add_apply, (hg x y).2, (hh x y).2, add_zero]⟩
  zero_mem' _ _ := ⟨rfl, rfl⟩
  neg_mem' hg x y := ⟨by simp only [Pi.neg_apply, (hg x y).1, neg_zero],
    by simp only [Pi.neg_apply, (hg x y).2, neg_zero]⟩

variable {X A}

/-- The coboundary `d₁ f(x, y) = f(x) − f(x ∗ y)`.
See more: ohtsuki-problems-invariants, §5.3, unnumbered, prose (p. 459).
Catalogue: qt-def-quandle-coboundary-operator. -/
def coboundary₁ : (X → A) →+ (X → X → A) where
  toFun f x y := f x - f (y ◃ x)
  map_zero' := by ext; simp only [Pi.zero_apply, sub_self]
  map_add' f g := by ext x y; simp only [Pi.add_apply]; abel

/-- The coboundary `d₂ g(x, y, z) = g(x, z) − g(x, y) − g(x ∗ y, z) + g(x ∗ z, y ∗ z)`.
See more: ohtsuki-problems-invariants, §5.3, unnumbered, prose (p. 459).
Catalogue: qt-def-quandle-coboundary-operator. -/
def coboundary₂ : (X → X → A) →+ (X → X → X → A) where
  toFun g x y z := g x z - g x y - g (y ◃ x) z + g (z ◃ x) (z ◃ y)
  map_zero' := by ext; simp only [Pi.zero_apply, sub_self, add_zero]
  map_add' f g := by ext x y z; simp only [Pi.add_apply]; abel

variable (X A)

/-- The quandle 2-cocycles `ker d₂ ⊆ C²_Q(X; A)`.
See more: ohtsuki-problems-invariants, §5.3, unnumbered, prose (p. 459).
Catalogue: qt-def-quandle-cohomology. -/
def cocycles₂ : AddSubgroup (X → X → A) := cochains₂ X A ⊓ (coboundary₂ (X := X) (A := A)).ker

/-- `H²_Q(X; A) = ker d₂ / im d₁`, the cocycles modulo the coboundaries among them.
See more: ohtsuki-problems-invariants, §5.3, unnumbered, prose (p. 459).
Catalogue: qt-def-quandle-cohomology. -/
abbrev cohomology₂ : Type (max u v) :=
  cocycles₂ X A ⧸ (coboundary₁ (X := X) (A := A)).range.addSubgroupOf (cocycles₂ X A)

/-- The boundary `∂₂(x, y) = (x) − (x ∗ y)` of the chain complex dual to `C^*_Q(X; ℤ)`.
See more: ohtsuki-problems-invariants, §5.3, unnumbered, prose (p. 459).
Catalogue: qt-def-quandle-homology. -/
def boundary₂ : (X × X →₀ ℤ) →ₗ[ℤ] (X →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun p => Finsupp.single p.1 1 - Finsupp.single (p.2 ◃ p.1) 1

/-- `∂₃(x, y, z) = (x, z) − (x, y) − (x ∗ y, z) + (x ∗ z, y ∗ z)`, dual to `d₂`.
See more: ohtsuki-problems-invariants, §5.3, unnumbered, prose (p. 459).
Catalogue: qt-def-quandle-homology. -/
def boundary₃ : (X × X × X →₀ ℤ) →ₗ[ℤ] (X × X →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun p => Finsupp.single (p.1, p.2.2) 1 - Finsupp.single (p.1, p.2.1) 1
    - Finsupp.single (p.2.1 ◃ p.1, p.2.2) 1 + Finsupp.single (p.2.2 ◃ p.1, p.2.2 ◃ p.2.1) 1

/-- `H₂^Q(X)`: the 2-cycles modulo the boundaries `∂₃(C₃)` and the degenerate chains `(x, x)`
(the homology of `C_*^R(X)/D_*(X)` in degree 2; no 1-chain is degenerate).
See more: ohtsuki-problems-invariants, §5.3, unnumbered, prose (p. 459).
Catalogue: qt-def-quandle-homology. -/
abbrev homology₂ : Type u :=
  LinearMap.ker (boundary₂ X) ⧸ (LinearMap.range (boundary₃ X) ⊔
    Submodule.span ℤ (Set.range fun x : X => Finsupp.single (x, x) 1)).submoduleOf
      (LinearMap.ker (boundary₂ X))

variable {X A}

/-- The abelian extension `A → Y → X` of `X` by the 2-cocycle `φ`: the set `Y = A × X`.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (Remark, continued from a previous page).
Catalogue: qt-con-abelian-extension-of-a-quandle. -/
def AbelianExtension (_φ : cocycles₂ X A) : Type (max u v) := A × X

/-- `(a₁, x₁) ∗ (a₂, x₂) = (a₁ + φ(x₁, x₂), x₁ ∗ x₂)`: self-distributive as `d₂φ = 0`,
idempotent as `φ(x, x) = 0`.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (Remark, continued from a previous page).
Catalogue: qt-con-abelian-extension-of-a-quandle. -/
instance AbelianExtension.instQuandle (φ : cocycles₂ X A) : Quandle (AbelianExtension φ) where
  act (q p : A × X) := (p.1 + (φ : X → X → A) p.2 q.2, q.2 ◃ p.2)
  self_distrib := by
    rintro ⟨a₃, x₃⟩ ⟨a₂, x₂⟩ ⟨a₁, x₁⟩
    refine Prod.ext ?_ Shelf.self_distrib
    have h : coboundary₂ (φ : X → X → A) x₁ x₂ x₃ = 0 := congrFun (congrFun (congrFun
      (AddMonoidHom.mem_ker.mp (AddSubgroup.mem_inf.mp φ.2).2) x₁) x₂) x₃
    change _ - _ - _ + _ = (0 : A) at h
    change a₁ + _ + _ = a₁ + _ + _
    rw [← sub_eq_zero, ← neg_eq_zero, ← h]
    abel
  invAct (q p : A × X) := (p.1 - (φ : X → X → A) (q.2 ◃⁻¹ p.2) q.2, q.2 ◃⁻¹ p.2)
  left_inv := by
    rintro ⟨b, y⟩ ⟨a, x⟩
    exact Prod.ext (by change a + _ - _ = a; rw [Rack.invAct_act_eq, add_sub_cancel_right])
      (Rack.invAct_act_eq y x)
  right_inv := by
    rintro ⟨b, y⟩ ⟨a, x⟩
    exact Prod.ext (sub_add_cancel a _) (Rack.act_invAct_eq y x)
  fix := by
    rintro ⟨a, x⟩
    have hφ : ∀ x, (φ : X → X → A) x x = 0 := (AddSubgroup.mem_inf.mp φ.2).1
    exact Prod.ext (by change a + _ = a; rw [hφ, add_zero]) Quandle.fix

/-- The projection `p : Y = A × X → X`, `(a, x) ↦ x`, a quandle homomorphism.
See more: ohtsuki-problems-invariants, §5.4, unnumbered (Remark, continued from a previous page).
Catalogue: qt-con-abelian-extension-of-a-quandle. -/
def AbelianExtension.proj (φ : cocycles₂ X A) : AbelianExtension φ →◃ X := ⟨Prod.snd, rfl⟩

end Quandle

namespace LinkDiagram

variable {n : ℕ} (L : LinkDiagram n) {X : Type u} [Quandle X] {A : Type v} [AddCommGroup A]

open Classical in
/-- The weight `W(τ, C) ∈ A` of the crossing `τ = (q, u)` (over, under parameter) in the colouring
`c`: `φ(x, y)` at a positive crossing (`x = c(u)` the incoming under-arc, `y = c(q)` the over-arc),
`−φ(x, y)` at a negative one (`x = c(u) ∗⁻¹ y` the outgoing under-arc, `x ∗ y = c(u)` incoming).
See more: ohtsuki-problems-invariants, §5.4, unnumbered, prose, equation (35) (p. 461).
Catalogue: qt-def-quandle-cocycle-invariant. -/
def crossingWeight (φ : Quandle.cocycles₂ X A) (c : Fin n × Circle → X)
    (τ : (Fin n × Circle) × (Fin n × Circle)) : A :=
  if L.HasCrossingSign τ.1 1 then (φ : X → X → A) (c τ.2) (c τ.1)
  else -(φ : X → X → A) (c τ.1 ◃⁻¹ c τ.2) (c τ.1)

end LinkDiagram
