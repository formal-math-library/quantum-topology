import Canon.RepresentationTheory.Hecke.KazhdanLusztig.Parabolic

noncomputable section

open LaurentPolynomial Module

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable (L : B → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j)

/-- A natural number `N` is a bound for the weighted Coxeter group `(W, L)` if
`v^{-N} f_{x,y,z} ∈ A_{≤0}` for all `x, y, z ∈ W`, where `T_x T_y = Σ_z f_{x,y,z} T_z` in the
Hecke algebra with `(T_s − v_s)(T_s + v_s⁻¹) = 0`; equivalently, every `f_{x,y,z}` has degree
in `v` at most `N` (`f_{x,y,z} = 0` is allowed).
See more: Lusztig, *Hecke algebras with unequal parameters*, §13.2 (p. 55).
Catalogue: rt-def-bound-w-l-bounded-weighted-coxeter-system. -/
def IsHeckeBound (N : ℕ) : Prop :=
  ∀ x y z : W, (cs.klStructureConstF L hL x y z).degree ≤ (N : ℤ)

/-- The weighted Coxeter group `(W, L)` is bounded if some natural number `N` is a bound for
`(W, L)` (`IsHeckeBound`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §13.2 (p. 55).
Catalogue: rt-def-bound-w-l-bounded-weighted-coxeter-system. -/
def IsHeckeBounded : Prop :=
  ∃ N : ℕ, cs.IsHeckeBound L hL N

end CoxeterSystem

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B}

section Ordered

variable {k h : Type*} [CommRing k] [PartialOrder k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)

/-- The intersection over `s ∈ S` of the open half-spaces `{ρ ∈ 𝔥^* | ρ(α_s^∨) > 0}` of a
realization `(𝔥, {α_s^∨}, {α_s})`: the admissible choices of `ρ`. It is non-empty when the
coroots are linearly independent, and equals `𝔥^*` when `S` is empty.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.1, unnumbered (p. 15).
Catalogue: rt-con-choice-rho. -/
def strictlyDominant : Set (Dual k h) :=
  {ρ | ∀ s, 0 < ρ (P.coroot s)}

/-- Membership in `strictlyDominant`: `ρ(α_s^∨) > 0` for every `s ∈ S`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.1, unnumbered (p. 15).
Catalogue: rt-con-choice-rho. -/
@[simp] theorem mem_strictlyDominant (ρ : Dual k h) :
    ρ ∈ P.strictlyDominant ↔ ∀ s, 0 < ρ (P.coroot s) :=
  Iff.rfl

end Ordered

section Field

variable {k h : Type*} [Field k] [AddCommGroup h] [Module k h] [Module.Free k h]
  [Module.Finite k h] (P : M.Realization k h)

/-- The fixed element `ρ ∈ 𝔥^*` with `ρ(α_s^∨) > 0` for all `s ∈ S`, for a realization whose
coroots `{α_s^∨}` are linearly independent: an extension to `𝔥` of the functional on
`span {α_s^∨}` that takes the value `1` on every coroot (the coordinate sum with respect to the
coroots). Its values off the span of the coroots are a choice.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §3.1, unnumbered (p. 15).
Catalogue: rt-con-choice-rho. -/
def rho (hP : LinearIndependent k P.coroot) : Dual k h :=
  Classical.choose (LinearMap.exists_extend
    ((Finsupp.linearCombination k fun _ : B ↦ (1 : k)) ∘ₗ hP.repr))

end Field

end CoxeterMatrix.Realization
