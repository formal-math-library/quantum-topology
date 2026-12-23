import Canon.RepresentationTheory.Hecke.KazhdanLusztig
import Canon.RepresentationTheory.Hecke.KazhdanLusztig.Basis
import Canon.GroupTheory.Coxeter.SmallGroups

noncomputable section

open LaurentPolynomial

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The weight `L(w) = L(s_1) + ⋯ + L(s_q)` of `w` for the chosen reduced expression
`w = s_1 ⋯ s_q` (independence of the choice is a result).
See more: Lusztig, *Hecke algebras with unequal parameters*, §7.1, unnumbered (p. 32).
Catalogue: rt-con-element-w-dihedral-hecke-algebra. -/
def reducedWeight (L : B → ℤ) (w : W) : ℤ :=
  ((Classical.choose (cs.exists_isReduced w)).map L).sum

end CoxeterSystem

namespace CoxeterSystem

variable {W : Type*} [Group W] {M : CoxeterMatrix (Fin 2)} (cs : CoxeterSystem M W)

/-- The alternating element `a_k = s_a s_{a'} s_a ⋯` (`k` factors, starting with `s_a`, where
`a' ≠ a`): Lusztig's `1_k` (`a = 0`) and `2_k` (`a = 1`); `a_0 = 1`. An alias: `1_k` is
`cs.alternatingS k` and `2_k` is `cs.alternatingR k` (Libedinsky's `s(k)`, `r(k)`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §7.1, unnumbered (p. 32).
Catalogue: rt-con-element-w-dihedral-hecke-algebra. -/
def dihedralAlternating : Fin 2 → ℕ → W
  | 0 => cs.alternatingS
  | 1 => cs.alternatingR

variable (L : Fin 2 → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j)

/-- Lusztig's `Γ_w = Σ_{y ≤ w} v^{−L(w)+L(y)} T_y ∈ H`, the sum over the Bruhat interval below `w`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §7.1, unnumbered (p. 32).
Catalogue: rt-con-element-w-dihedral-hecke-algebra. -/
def dihedralGamma (w : W) : cs.iwahoriHeckeAlgebra (.lusztig L hL) :=
  ∑ᶠ y ∈ {y | cs.BruhatLE y w},
    (T (cs.reducedWeight L y - cs.reducedWeight L w) : ℤ[T;T⁻¹]) •
      cs.iwahoriHeckeStandard (.lusztig L hL) y

/-- The formula `Γ'_{2,2k+1} = Σ_{s ∈ [0,k−1]} (1 − v^{2L₁} + ⋯ + (−1)^s v^{2sL₁}) v^{−sL₁−sL₂}
(T_{2,2k−2s+1} + v^{−L₂}T_{2,2k−2s} + v^{−L₂}T_{1,2k−2s} + v^{−2L₂}T_{1,2k−2s−1})
+ (1 − v^{2L₁} + ⋯ + (−1)^k v^{2kL₁}) v^{−kL₁−kL₂} (T_{2,1} + v^{−L₂}T_{2,0})`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §7.4, unnumbered (p. 32).
Catalogue: rt-con-elements-w-l2-l1-dihedral-hecke-algebra. -/
def dihedralGammaPrimeTwo (k : ℕ) : cs.iwahoriHeckeAlgebra (.lusztig L hL) :=
  let Tw : Fin 2 → ℕ → cs.iwahoriHeckeAlgebra (.lusztig L hL) := fun a n ↦
    cs.iwahoriHeckeStandard (.lusztig L hL) (cs.dihedralAlternating a n)
  let c : ℕ → ℤ[T;T⁻¹] := fun s ↦
    (∑ j ∈ Finset.range (s + 1), (-1) ^ j * T (2 * (j : ℤ) * L 0)) *
      T (-((s : ℤ) * L 0) - s * L 1)
  let v : ℤ → ℤ[T;T⁻¹] := T
  ∑ s ∈ Finset.range k, c s • (Tw 1 (2 * k - 2 * s + 1) + v (-L 1) • Tw 1 (2 * k - 2 * s) +
      v (-L 1) • Tw 0 (2 * k - 2 * s) + v (-2 * L 1) • Tw 0 (2 * k - 2 * s - 1)) +
    c k • (Tw 1 1 + v (-L 1) • Tw 1 0)

/-- The formula `Γ'_{1,2k+1} = T_{1,2k+1} + v^{−L₁}T_{1,2k} + v^{−L₁}T_{2,2k} + v^{−2L₁}T_{2,2k−1}
+ Σ_{y ≤ 1_{2k−1}} v^{−L(w)+L(y)} (1 + v^{2L₁}) T_y`, `w = 1_{2k+1}`, `L(w) = (k + 1)L₁ + kL₂`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §7.4, unnumbered (p. 32).
Catalogue: rt-con-elements-w-l2-l1-dihedral-hecke-algebra. -/
def dihedralGammaPrimeOne (k : ℕ) : cs.iwahoriHeckeAlgebra (.lusztig L hL) :=
  let Tw : Fin 2 → ℕ → cs.iwahoriHeckeAlgebra (.lusztig L hL) := fun a n ↦
    cs.iwahoriHeckeStandard (.lusztig L hL) (cs.dihedralAlternating a n)
  let v : ℤ → ℤ[T;T⁻¹] := T
  Tw 0 (2 * k + 1) + v (-L 0) • Tw 0 (2 * k) + v (-L 0) • Tw 1 (2 * k) +
    v (-2 * L 0) • Tw 1 (2 * k - 1) +
    ∑ᶠ y ∈ {y | cs.BruhatLE y (cs.dihedralAlternating 0 (2 * k - 1))},
      (T (cs.reducedWeight L y - ((k + 1) * L 0 + k * L 1)) * (1 + T (2 * L 0)) : ℤ[T;T⁻¹]) •
        cs.iwahoriHeckeStandard (.lusztig L hL) y

open Classical in
/-- Lusztig's `Γ'_w` (§7.4, for `L₂ > L₁`): `Γ'_{2,2k+1}` at `w = 2_{2k+1}` (`2k + 1 < m`),
`Γ'_{1,2k+1}` at `w = 1_{2k+1}` (`3 ≤ 2k + 1 < m`), and `Γ_w` for `ℓ(w)` even and `w = 1_1`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §7.4, unnumbered (p. 32).
Catalogue: rt-con-elements-w-l2-l1-dihedral-hecke-algebra. -/
def dihedralGammaPrime (w : W) : cs.iwahoriHeckeAlgebra (.lusztig L hL) :=
  if Odd (cs.length w) ∧ (M 0 1 = 0 ∨ cs.length w < M 0 1) ∧
      w = cs.dihedralAlternating 1 (cs.length w) then
    cs.dihedralGammaPrimeTwo L hL (cs.length w / 2)
  else if Odd (cs.length w) ∧ (M 0 1 = 0 ∨ cs.length w < M 0 1) ∧ 3 ≤ cs.length w ∧
      w = cs.dihedralAlternating 0 (cs.length w) then
    cs.dihedralGammaPrimeOne L hL (cs.length w / 2)
  else cs.dihedralGamma L hL w

end CoxeterSystem

namespace LaurentPolynomial

/-- `ζ = v^{L₂−L₁} + v^{L₁−L₂} ∈ A` for the weights `L₁ = L 0`, `L₂ = L 1` of a dihedral system.
See more: Lusztig, *Hecke algebras with unequal parameters*, §17.1 (p. 75).
Catalogue: rt-not-notation-infinite-dihedral-case-f-m-n. -/
def dihedralZeta (L : Fin 2 → ℤ) : ℤ[T;T⁻¹] :=
  T (L 1 - L 0) + T (L 0 - L 1)

/-- `f_a = v^{L_a} + v^{−L_a} ∈ A` for `a ∈ {1, 2}` (here `a : Fin 2`, `L_a = L a`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §17.1 (p. 75).
Catalogue: rt-not-notation-infinite-dihedral-case-f-m-n. -/
def dihedralF (L : Fin 2 → ℤ) (a : Fin 2) : ℤ[T;T⁻¹] :=
  T (L a) + T (-L a)

/-- `δ_{m<n} ∈ A`: `1` if `m < n` and `0` otherwise (`m, n ∈ ℤ`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §17.1 (p. 75).
Catalogue: rt-not-notation-infinite-dihedral-case-f-m-n. -/
def ltIndicator (m n : ℤ) : ℤ[T;T⁻¹] :=
  if m < n then 1 else 0

end LaurentPolynomial
