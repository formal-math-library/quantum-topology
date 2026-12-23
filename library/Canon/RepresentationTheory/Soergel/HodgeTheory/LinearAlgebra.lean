import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Function
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basic

namespace DirectSum

variable {K H : Type*} [CommRing K] [AddCommGroup H] [Module K H]

/-- A graded vector space `H = ⊕ H^n` is *even* if `H^n = 0` for every odd `n` (`H^odd = 0`).
The zero space is both even and odd.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §2, unnumbered.
Catalogue: rt-def-even-odd-graded-vector-space. -/
def IsEvenGrading (𝒢 : ℤ → Submodule K H) : Prop :=
  ∀ n : ℤ, Odd n → 𝒢 n = ⊥

/-- A graded vector space `H = ⊕ H^n` is *odd* if `H^n = 0` for every even `n` (`H^even = 0`).
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §2, unnumbered.
Catalogue: rt-def-even-odd-graded-vector-space. -/
def IsOddGrading (𝒢 : ℤ → Submodule K H) : Prop :=
  ∀ n : ℤ, Even n → 𝒢 n = ⊥

end DirectSum

namespace Module.End

variable {K H : Type*} [CommRing K] [AddCommGroup H] [Module K H]

/-- `L` satisfies the *hard Lefschetz theorem* on `H = ⊕ H^n` if for every `i ≥ 0` the power
`L^i` restricts to a bijection (hence a linear isomorphism) `H^{-i} → H^i`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §2, unnumbered.
Catalogue: rt-def-hard-lefschetz-theorem. -/
def IsHardLefschetz (𝒢 : ℤ → Submodule K H) (L : Module.End K H) : Prop :=
  ∀ i : ℕ, Set.BijOn ⇑(L ^ i) (𝒢 (-(i : ℤ)) : Set H) (𝒢 (i : ℤ))

/-- The *primitive subspace* `P_L^{-i} = ker(L^{i+1}) ⊂ H^{-i}`, for `i ≥ 0`: the kernel of
`L^{i+1}` restricted to `H^{-i}`. For `H = B̄x` and `L = ρ` this is `Pρ^{-i} ⊂ (B̄x)_{-i}`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §2, unnumbered.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1, unnumbered (within
Theorem 1.4).
Catalogue: rt-def-primitive-subspace-2, rt-def-primitive-subspace. -/
def primitiveSubspace (𝒢 : ℤ → Submodule K H) (L : Module.End K H) (i : ℕ) :
    Submodule K (𝒢 (-(i : ℤ))) :=
  LinearMap.ker ((L ^ (i + 1)).domRestrict (𝒢 (-(i : ℤ))))

/-- `L` satisfies *hard Lefschetz shifted by `d ∈ ℤ`*: `L^i : H^{-d-i} → H^{-d+i}` is a
bijection for every `i ≥ 0`; for `d = 0` this is the hard Lefschetz theorem.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §2, unnumbered (setup for
Lemma 2.5).
Catalogue: rt-def-shifted-primitive-decomposition. -/
def IsShiftedHardLefschetz (𝒢 : ℤ → Submodule K H) (L : Module.End K H) (d : ℤ) : Prop :=
  ∀ i : ℕ, Set.BijOn ⇑(L ^ i) (𝒢 (-d - i) : Set H) (𝒢 (-d + i))

/-- The *shifted primitive space* in degree `n = -d-i`: `Q_L^{-d-i} = ker(L^{i+1}) ⊂ H^{-d-i}`
for `i ≥ 0`, and `Q_L^{-d-i} = 0` for `i < 0` (that is, for `n > -d`).
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §2, unnumbered (setup for
Lemma 2.5).
Catalogue: rt-def-shifted-primitive-decomposition. -/
def shiftedPrimitiveSubspace (𝒢 : ℤ → Submodule K H) (L : Module.End K H) (d n : ℤ) :
    Submodule K (𝒢 n) :=
  if n ≤ -d then LinearMap.ker ((L ^ ((-d - n).toNat + 1)).domRestrict (𝒢 n)) else ⊥

/-- The `j`-th summand `L^j Q_L^{m-2j} ⊂ H` of the shifted primitive decomposition
`H^m = ⊕_{j ≥ 0} L^j Q_L^{m-2j}` of the degree-`m` piece.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §2, unnumbered (setup for
Lemma 2.5).
Catalogue: rt-def-shifted-primitive-decomposition. -/
def shiftedPrimitiveSummand (𝒢 : ℤ → Submodule K H) (L : Module.End K H) (d m : ℤ) (j : ℕ) :
    Submodule K H :=
  (shiftedPrimitiveSubspace 𝒢 L d (m - 2 * j)).map ((L ^ j) ∘ₗ (𝒢 (m - 2 * j)).subtype)

end Module.End

namespace LinearMap.BilinForm

section CommRing

variable {K H : Type*} [CommRing K] [AddCommGroup H] [Module K H]

/-- The *Lefschetz form* on `H^{-i}`, `i ≥ 0`: `(h, h')_L^{-i} = ⟨h, L^i h'⟩`. For `H = B̄x`,
`⟨-,-⟩` the intersection form and `L = ρ`, this is `(α, β)_{ρ^{-i}}` on `(B̄x)_{-i}`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §2, unnumbered.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.1, unnumbered (within
Theorem 1.4).
Catalogue: rt-def-lefschetz-form-2, rt-def-lefschetz-form. -/
def lefschetzForm (B : LinearMap.BilinForm K H) (𝒢 : ℤ → Submodule K H) (L : Module.End K H)
    (i : ℕ) : LinearMap.BilinForm K (𝒢 (-(i : ℤ))) :=
  LinearMap.BilinForm.restrict (B.compl₂ (L ^ i)) (𝒢 (-(i : ℤ)))

end CommRing

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- `H` and `L` satisfy the *Hodge–Riemann bilinear relations*: `L` satisfies hard Lefschetz,
`H` is even (`j = 0`) or odd (`j = 1`), and for some `ε ∈ {±1}` and every `i ≥ 0` the Lefschetz
form on `P_L^{-i}` is `ε(-1)^{(-i+j)/2}`-definite: positive definite after multiplying by that
sign when `-i + j` is even, and `P_L^{-i} = 0` when `-i + j` is odd.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §2, unnumbered.
Catalogue: rt-def-hodge-riemann-bilinear-relations. -/
def IsHodgeRiemann (B : LinearMap.BilinForm ℝ H) (𝒢 : ℤ → Submodule ℝ H)
    (L : Module.End ℝ H) : Prop :=
  L.IsHardLefschetz 𝒢 ∧ ∃ j : ℤ,
    ((j = 0 ∧ DirectSum.IsEvenGrading 𝒢) ∨ (j = 1 ∧ DirectSum.IsOddGrading 𝒢)) ∧
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ i : ℕ,
      (Even (j - i) → ((ε * (-1) ^ ((j - i) / 2).natAbs) • LinearMap.BilinMap.toQuadraticMap
        (LinearMap.BilinForm.restrict (B.lefschetzForm 𝒢 L i)
          (L.primitiveSubspace 𝒢 i))).PosDef) ∧
      (Odd (j - i) → L.primitiveSubspace 𝒢 i = ⊥)

/-- `H` and `L` satisfy the Hodge–Riemann relations with the standard sign: they satisfy the
Hodge–Riemann relations, and the Lefschetz form is positive definite on the lowest nonzero
degree piece `H^{-i}` of `H`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §2, unnumbered.
Catalogue: rt-def-hodge-riemann-relations-standard-sign. -/
def IsHodgeRiemannStandardSign (B : LinearMap.BilinForm ℝ H) (𝒢 : ℤ → Submodule ℝ H)
    (L : Module.End ℝ H) : Prop :=
  B.IsHodgeRiemann 𝒢 L ∧ ∀ i : ℕ, 𝒢 (-(i : ℤ)) ≠ ⊥ → (∀ m : ℤ, m < -(i : ℤ) → 𝒢 m = ⊥) →
    (LinearMap.BilinMap.toQuadraticMap (B.lefschetzForm 𝒢 L i)).PosDef

end LinearMap.BilinForm
