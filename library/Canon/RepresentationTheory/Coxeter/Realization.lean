import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Coxeter.Inversion
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Reflection
import Mathlib.RepresentationTheory.Basic

/-!
# Realizations of Coxeter systems

A realization of a Coxeter system over a commutative ring `k` is a free `k`-module `𝔥` of finite
rank with coroots `α_s^∨ ∈ 𝔥` and roots `α_s ∈ 𝔥*`, one for each simple reflection `s`, such that
`⟨α_s^∨, α_s⟩ = 2`, the maps `v ↦ v - ⟨v, α_s⟩ α_s^∨` define a representation of the Coxeter group
on `𝔥`, and the two-coloured quantum numbers `[m_st]` vanish at the pairings of the coroots and
roots of `s ≠ t`.

## Main definitions

* `CoxeterMatrix.Realization M k 𝔥`: the realizations of the Coxeter matrix `M` over `k` on `𝔥`.
* `CoxeterMatrix.Realization.representation`: the representation of the Coxeter group on `𝔥`.
* `CoxeterMatrix.Realization.IsFaithful`: the representation is faithful.
-/

open Module

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- The two-coloured quantum numbers `([n]_x, [n]_y)` at `x y : k`: `[0]_x = [0]_y = 0`,
`[1]_x = [1]_y = 1`, `[n + 2]_x = x * [n + 1]_y - [n]_x` and `[n + 2]_y = y * [n + 1]_x - [n]_y`;
so `[2]_x = x` and `[2]_y = y`. -/
def Realization.twoColorQuantum {k : Type*} [CommRing k] (x y : k) : ℕ → k × k
  | 0 => (0, 0)
  | 1 => (1, 1)
  | n + 2 => (x * (twoColorQuantum x y (n + 1)).2 - (twoColorQuantum x y n).1,
      y * (twoColorQuantum x y (n + 1)).1 - (twoColorQuantum x y n).2)

/-- A realization of the Coxeter matrix `M` over the commutative ring `k` on a free `k`-module
`h` of finite rank: coroots `α_s^∨ ∈ h` and roots `α_s ∈ h*` with `⟨α_s^∨, α_s⟩ = 2`, such that the
maps `v ↦ v - ⟨v, α_s⟩ α_s^∨` satisfy the Coxeter relations of `M`, so that they define a
representation of the Coxeter group on `h`, and such that for `s ≠ t` with `m_st` finite the
two-coloured quantum numbers `[m_st]_x` and `[m_st]_y` vanish at the pairings of `s` and `t`.

See more: elias-williamson-soergel-calculus p.18; elias-williamson-soergel-calculus p.18
Convention: an infinite `m_st` is the entry `0` of `M`; `[m_st]_x`, `[m_st]_y` are taken at `x = -⟨α_s^∨, α_t⟩`, `y = -⟨α_t^∨, α_s⟩`, where they vanish exactly when they vanish at the source's `x = ⟨α_s^∨, α_t⟩`, `y = ⟨α_t^∨, α_s⟩`, as `[n](-x, -y) = (-1)^(n + 1) [n](x, y)`. -/
structure Realization (k h : Type*) [CommRing k] [AddCommGroup h] [Module k h] [Module.Free k h]
    [Module.Finite k h] where
  coroot : B → h
  root : B → Dual k h
  root_coroot (s : B) : root s (coroot s) = 2
  isLiftable : M.IsLiftable fun s ↦ preReflection (coroot s) (root s)
  twoColorQuantum_eq_zero (s t : B) : s ≠ t → M s t ≠ 0 →
    Realization.twoColorQuantum (-root t (coroot s)) (-root s (coroot t)) (M s t) = (0, 0)

namespace Realization

variable {M} {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h] [Module.Free k h]
  [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- The representation of the Coxeter group `W` on `h` given by a realization: the simple
reflection `s` acts by `v ↦ v - ⟨v, α_s⟩ α_s^∨`.

See more: elias-williamson-soergel-calculus p.18; elias-williamson-soergel-calculus p.18 -/
noncomputable def representation : Representation k W h := cs.lift ⟨_, P.isLiftable⟩

/-- A realization is faithful when the action of the Coxeter group on `h` is faithful: distinct
elements of `W` act by distinct endomorphisms.

See more: elias-williamson-soergel-calculus p.18; elias-williamson-soergel-calculus p.18 -/
def IsFaithful : Prop := Function.Injective (P.representation cs)

@[simp] theorem representation_simple (s : B) :
    P.representation cs (cs.simple s) = preReflection (P.coroot s) (P.root s) :=
  cs.lift_apply_simple P.isLiftable s

/-- The Cartan matrix `(⟨α_s^∨, α_t⟩)_{s,t}` of a realization. -/
def cartanMatrix : Matrix B B k := Matrix.of fun s t ↦ P.root t (P.coroot s)

/-- A realization is symmetric when `⟨α_s^∨, α_t⟩ = ⟨α_t^∨, α_s⟩` for all `s`, `t`. -/
def IsSymmetric : Prop := ∀ s t, P.root t (P.coroot s) = P.root s (P.coroot t)

/-- A realization is minimal when the coroots form a basis of `h`. -/
def IsMinimal : Prop :=
  LinearIndependent k P.coroot ∧ Submodule.span k (Set.range P.coroot) = ⊤

end Realization

/-- A matrix is a Cartan matrix of `M` over `k` when it is the Cartan matrix of a realization on
the free module on `B` whose coroots are the basis vectors. -/
def IsCartanMatrix {k : Type*} [CommRing k] [Finite B] (A : Matrix B B k) : Prop :=
  ∃ P : M.Realization k (B →₀ k), (∀ s, P.coroot s = Finsupp.single s 1) ∧ P.cartanMatrix = A

/-- The matrix `(-2 cos (π / m_st))_{s,t}` of the geometric representation, with `π / ∞ = 0`. -/
noncomputable def geometricCartanMatrix : Matrix B B ℝ :=
  Matrix.of fun s t ↦ if M s t = 0 then -2 else -2 * Real.cos (Real.pi / M s t)

/-- The root `α_s` of the geometric representation on the free real module on `B`. -/
noncomputable def geometricRoot (s : B) : Dual ℝ (B →₀ ℝ) :=
  Finsupp.linearCombination ℝ fun r ↦ M.geometricCartanMatrix r s

/-- The reflection `v ↦ v - ⟨v, α_s⟩ e_s` of the geometric representation. -/
noncomputable def geometricReflection (s : B) : End ℝ (B →₀ ℝ) :=
  preReflection (Finsupp.single s 1) (M.geometricRoot s)

/-- The geometric representation of a Coxeter group on the free real module on `B`, given that
the geometric reflections satisfy the Coxeter relations. -/
noncomputable def geometricRepresentation {W : Type*} [Group W] (cs : CoxeterSystem M W)
    (hM : M.IsLiftable M.geometricReflection) : Representation ℝ W (B →₀ ℝ) :=
  cs.lift ⟨_, hM⟩

namespace Realization

variable {M}

/-- A real realization is one of Soergel's when its roots and its coroots are linearly
independent, its Cartan matrix is the geometric one, and `h` has the least dimension for which
this can be. -/
def IsSoergelGeometric {h : Type*} [AddCommGroup h] [Module ℝ h] [Module.Free ℝ h]
    [Module.Finite ℝ h] (P : M.Realization ℝ h) : Prop :=
  LinearIndependent ℝ P.root ∧ LinearIndependent ℝ P.coroot ∧
    P.cartanMatrix = M.geometricCartanMatrix ∧
    ∀ (n : ℕ) (r : B → Dual ℝ (Fin n → ℝ)) (c : B → Fin n → ℝ), LinearIndependent ℝ r →
      LinearIndependent ℝ c → (∀ s t, r t (c s) = M.geometricCartanMatrix s t) →
      finrank ℝ h ≤ n

/-- A realization over a field is a Soergel realization when it is faithful and either the field
is infinite of characteristic other than `2` and the elements `w` with `ρ(w) - 1` of rank one
are the reflections of `W`, or it is a minimal realization with the geometric Cartan matrix over
a copy of `ℝ`. -/
def IsSoergel {k h : Type*} [Field k] [AddCommGroup h] [Module k h] [Module.Free k h]
    [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W] (cs : CoxeterSystem M W) :
    Prop :=
  P.IsFaithful cs ∧
    ((Infinite k ∧ ringChar k ≠ 2 ∧
        ∀ w, finrank k (LinearMap.range (P.representation cs w - 1)) = 1 ↔ cs.IsReflection w) ∨
      ∃ f : ℝ →+* k, Function.Bijective f ∧ P.IsMinimal ∧
        P.cartanMatrix = M.geometricCartanMatrix.map f)

end Realization

end CoxeterMatrix
