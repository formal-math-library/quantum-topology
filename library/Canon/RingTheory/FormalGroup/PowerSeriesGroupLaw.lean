import Canon.NumberTheory.LocalField.LubinTate.Extension
import Canon.RingTheory.FormalGroup.Logarithm
import Canon.RingTheory.FormalGroup.OneDimensional
import Canon.RingTheory.MvPowerSeries.MultiIndex
import Mathlib.RingTheory.LocalRing.RingHom.Basic

noncomputable section

namespace FormalGroup

variable {A : Type*} [CommRing A]

section MaximalIdeal

variable (B : Type*) [CommRing B] [IsLocalRing B] [Algebra A B]

/-- The group `(m_B, +_F)` attached to a formal group law `F` over `A` and a local `A`-algebra
`B`: the elements of the maximal ideal `m_B`, with `x +_F y = F(x, y)` (the `Add` instance of
`FormalGroup.IdealPoint` when `B` is complete and `m_B`-adic). For `K` a nonarchimedean local field,
`B = 𝒪[K]` gives `(m_K, +_F)` and `B = 𝒪[L]` gives `(m_L, +_F)` for finite extensions `L/K`.
Original citation: Milne (2020), Class Field Theory, §2.
See more: Sutherland, 18.786 Number theory II, Lecture 32 (Spring 2018), §32.2.
Catalogue: nt-con-group-m-k-f-attached-to-a-formal-group-law. -/
abbrev MaximalIdealPoint (F : FormalGroup A) : Type _ :=
  F.IdealPoint (IsLocalRing.maximalIdeal B)

variable {B} {C : Type*} [CommRing C] [IsLocalRing C] [Algebra A C]

/-- The map `(m_B, +_F) → (m_C, +_F)`, `x ↦ φ(x)`, along a local `A`-algebra homomorphism
`φ : B → C`; for `φ : 𝒪[K] → 𝒪[L]` the inclusion `(m_K, +_F) ↪ (m_L, +_F)`.
Original citation: Milne (2020), Class Field Theory, §2.
See more: Sutherland, 18.786 Number theory II, Lecture 32, §32.2; Sharifi, Algebraic Number Theory,
Definition 9.7.9.
Catalogue: nt-con-group-m-k-f-attached-to-a-formal-group-law. -/
def MaximalIdealPoint.map (F : FormalGroup A) (φ : B →ₐ[A] C) [IsLocalHom φ] :
    F.MaximalIdealPoint B → F.MaximalIdealPoint C :=
  fun x ↦ ⟨φ x.val, map_nonunit (φ : B →+* C) x.val x.mem⟩

end MaximalIdeal

section Logarithm

variable (K : Type*) [CommRing K] [Algebra A K]

/-- The logarithm `log_F` of a commutative formal group law `F` over `A`, for a
`ℚ`-algebra `K` over `A` (Milne: `A = O_K`, `K` its field of fractions, `F = F_f` Lubin–Tate): the
logarithm `ℓ` of `F` over `K`, `FormalGroup.IsLogarithm (F.map (algebraMap A K)) ℓ`, i.e.
`ℓ(T) = T + ⋯` and `ℓ(F(X, Y)) = ℓ(X) + ℓ(Y)` in `K[[X, Y]]` (it exists and is unique, a theorem;
this chooses it).
Original citation: Milne, Class Field Theory, p. 35.
See more: Lurie, Math 205, Lecture 23: Formal groups, Definition 7.
Catalogue: nt-def-logarithm-of-a-formal-group-law. -/
def FGL.logarithmOver [Algebra ℚ K] (F : FGL A) : PowerSeries K :=
  @Classical.epsilon _ ⟨0⟩ (IsLogarithm (F.toFormalGroup.map (algebraMap A K)))

end Logarithm

end FormalGroup
