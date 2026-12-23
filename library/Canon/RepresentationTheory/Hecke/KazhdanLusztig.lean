import Canon.RepresentationTheory.Hecke.Iwahori
import Canon.RepresentationTheory.Hecke.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Set.Card

noncomputable section

open LaurentPolynomial

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable (L : B → ℤ) (hL : ∀ i j, Odd (M i j) → L i = L j)

/-- The standard-basis coordinates of `T̄_w` in the Hecke algebra of the weighted Coxeter group
`(W, L)`: `T̄_w δ_1 = T_{s_1}⁻¹ ⋯ T_{s_q}⁻¹ δ_1` for the chosen reduced expression
`w = s_1 ⋯ s_q`, with `T_s² = (v_s − v_s⁻¹) T_s + 1` and `T_s⁻¹ = T_s − (v_s − v_s⁻¹)`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §4.3, unnumbered (p. 25).
Catalogue: rt-def-coefficients-r-y-w. -/
def heckeBarStandard (w : W) : W →₀ ℤ[T;T⁻¹] :=
  (((Classical.choose (cs.exists_isReduced w)).map fun i ↦
      cs.iwahoriHeckeOperator ⟨fun i ↦ T (L i) - T (-L i), fun _ ↦ 1,
        fun i j h ↦ ⟨by rw [hL i j h], rfl⟩⟩ i - (T (L i) - T (-L i) : ℤ[T;T⁻¹]) • 1).prod :
    Module.End ℤ[T;T⁻¹] (W →₀ ℤ[T;T⁻¹])) (Finsupp.single 1 1)

/-- Auxiliary: the coefficient of `T_y` in `T̄_w`, i.e. `r̄_{y,w}` in `T̄_w = Σ_y r̄_{y,w} T_y`;
Lusztig's `r_{y,w}` is its bar, `heckeRCoeff`. Not claimed: `r̄_{y,w} = sgn(yw) r_{y,w}` (4.5).
See more: Lusztig, *Hecke algebras with unequal parameters*, §4.3, unnumbered (p. 25) (auxiliary; the
printed notion is `r_{y,w}`, `heckeRCoeff`).
Catalogue: rt-def-coefficients-r-y-w. -/
def heckeBarCoeff (y w : W) : ℤ[T;T⁻¹] := cs.heckeBarStandard L hL w y

/-- Lusztig's coefficients `r_{y,w} ∈ A`, defined by `T̄_w = Σ_y r̄_{y,w} T_y`: the bar (`invert`)
of the coefficient `heckeBarCoeff y w` of `T_y` in `T̄_w`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §4.3, unnumbered (p. 25).
Catalogue: rt-def-coefficients-r-y-w. -/
def heckeRCoeff (y w : W) : ℤ[T;T⁻¹] := invert (cs.heckeBarCoeff L hL y w)

open Classical in
/-- The Kazhdan–Lusztig recursion with fuel `n`: `1` on the diagonal; for `x ≠ w`, minus the
negative-degree part of `Σ_{x<y≤w} r_{x,y} p_{y,w}` (the `p_{y,w}` computed with fuel `n − 1`);
`0` off the diagonal at fuel `0`. With fuel `ℓ(w) − ℓ(x)` it is `p_{x,w}`.

This is a device, not a printed notion: the passages cited below define `klPolynomial`
(and `klPolynomialClassical`), which call it with the fuel `ℓ(w) − ℓ(x)`.
`n` is fuel: the value is the printed one only once `n ≥ ℓ(w) − ℓ(x)` (for `x < w` and `n = 0` it
is `0`); for every such `n` the value is the same (proved separately), and off the diagonal it
lies in `A_{<0}` for every `n`. It follows the existence proof of Lusztig's Theorem 5.2
(§5.2, p. 27), with `u_x` in place of `p_{x,w}`, in Lusztig's `v` (`= T 1`) and for any weight
`L : S → ℤ` (Lusztig's §3.1 allows any integer weight; §5.5 gives
`c_s = T_s + v_s⁻¹, T_s − v_s, T_s` for `L(s) > 0, < 0, = 0`).
Against Libedinsky §3.1 (p. 13), whose relation is `h_s² = (v⁻¹ − v) h_s + 1`, the dictionary
at `L ≡ 1` is `T = v⁻¹`, `T_s = h_s`, `c_w = b_w`: the stable value read in Libedinsky's `v` is
his `h_{x,w}`, not his `p_{x,w} = v^{ℓ(w)−ℓ(x)} h_{x,w}`. That `Σ_x p_{x,w} T_x` is fixed by the
bar map is the Kazhdan–Lusztig theorem; it is not proved here.
See more: Bernstein, *Algebraic theory of D-modules*.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §3.1, prose after Thm 3.2 (p. 13).
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 104.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, Remark 3.2 (p. 15).
See more: de Cataldo–Migliorini, *The decomposition theorem …*, §4.4, unnumbered (p. 68).
See more: Frenkel–Gaitsgory–Kazhdan–Vilonen, *Geometric realization of Whittaker functions*.
See more: Schommer-Pries, *The classification of two-dimensional extended TQFTs*, Definition A.5.
Catalogue: rt-def-kazhdan-lusztig-polynomial. -/
def klPolynomialAux : ℕ → W → W → ℤ[T;T⁻¹]
  | 0, x, w => if x = w then 1 else 0
  | n + 1, x, w => if x = w then 1 else
      -AddMonoidAlgebra.ofCoeff (Finsupp.filter (· < 0)
        (∑ᶠ y ∈ {y | cs.BruhatLE x y ∧ x ≠ y ∧ cs.BruhatLE y w},
          invert (cs.heckeBarCoeff L hL x y) * klPolynomialAux n y w).coeff)

/-- The Kazhdan–Lusztig polynomial `p_{x,w} ∈ A` of the weighted Coxeter group `(W, L)`: the
coefficient of `T_x` in the canonical basis element `c_w = Σ_x p_{x,w} T_x`.

It is Lusztig's `p_{x,w}` (§5.3, p. 29; `c_w` of Theorem 5.2, p. 27) in Lusztig's `v = T 1`, for
any integer weight `L` (Lusztig does not ask `L > 0` there): the recursion of `klPolynomialAux`
with the fuel `ℓ(w) − ℓ(x)`. That it is the coefficient of the bar-invariant `c_w` rests on the
Kazhdan–Lusztig theorem, which is not proved here. Against Libedinsky §3.1 (p. 13), with
`h_s² = (v⁻¹ − v) h_s + 1`, the dictionary at `L ≡ 1` is `T = v⁻¹`, `T_s = h_s`, `c_w = b_w`:
read in his `v`, `klPolynomial x w` is his `h_{x,w}` (unrescaled), not his `p_{x,w}` (the same
as `p̄_{x,w} = h_{x,w}` in one variable). No factor `v^{ℓ(w)−ℓ(x)}` is applied.
See more: Bernstein, *Algebraic theory of D-modules*, Last stop, unnumbered (p. 52).
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §3.1, prose after Thm 3.2 (p. 13).
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 104.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, Remark 3.2 (p. 15).
See more: de Cataldo–Migliorini, *The decomposition theorem …*, §4.4, unnumbered (p. 68).
See more: Frenkel–Gaitsgory–Kazhdan–Vilonen, *Geometric realization of Whittaker functions*, §6.4.
See more: …*, §2.9, unnumbered (p. 8).
Catalogue: rt-def-kazhdan-lusztig-polynomial. -/
def klPolynomial (x w : W) : ℤ[T;T⁻¹] :=
  cs.klPolynomialAux L hL (cs.length w - cs.length x) x w

/-- The classical Kazhdan–Lusztig polynomial `P_{x,w} ∈ ℤ[q]` (equal parameters `L = ℓ`):
`p_{x,w} = v^{ℓ(x)−ℓ(w)} P_{x,w}(v²)`, so the coefficient of `q^n` is that of `v^{2n−ℓ(w)+ℓ(x)}`.

`q = T²`; in Libedinsky's `v` (`T = v⁻¹`) that is `q = v⁻²` and
`P_{x,w}(v⁻²) = v^{ℓ(x)−ℓ(w)} h_{x,w}`, i.e. `h_{x,w} = v^{ℓ(w)−ℓ(x)} P_{x,w}(v⁻²)`, the customary
relation. Libedinsky §3.1 (p. 13) appears to print `p_{y,x} = v^{l(x)−l(y)} h_{y,x}`, the
opposite sign of the exponent (it gives `p_{e,s} = v²`); if so, this differs from the print;
not settled here.
Only the coefficients of `v^{2n−d}`, `0 ≤ n ≤ d = ℓ(w) − ℓ(x)`, are read; that `p_{x,w}` has no
other coefficients is a result, not proved here.
See more: Bernstein, *Algebraic theory of D-modules*.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §3.1, prose after Thm 3.2 (p. 13).
See more: Miličić, *Localization and representation theory of reductive Lie groups*, p. 104.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, Remark 3.2 (p. 15).
See more: de Cataldo–Migliorini, *The decomposition theorem …*, §4.4, unnumbered (p. 68).
See more: Frenkel–Gaitsgory–Kazhdan–Vilonen, *Geometric realization of Whittaker functions*.
See more: Schommer-Pries, *The classification of two-dimensional extended TQFTs*, Definition A.5.
Catalogue: rt-def-kazhdan-lusztig-polynomial. -/
def klPolynomialClassical (x w : W) : Polynomial ℤ :=
  ∑ n ∈ Finset.range (cs.length w - cs.length x + 1), Polynomial.monomial n
    ((cs.klPolynomial (fun _ ↦ 1) (fun _ _ _ ↦ rfl) x w).coeff
      (2 * (n : ℤ) - ((cs.length w - cs.length x : ℕ) : ℤ)))

/-- Lusztig's `q'_{y,w} = Σ (−1)^n p_{z_0,z_1} p_{z_1,z_2} ⋯ p_{z_{n−1},z_n}`, the sum over the
chains `y = z_0 < z_1 < ⋯ < z_n = w` in the Bruhat order (`n ≥ 0`; the chain is `[z_1, …, z_n]`).
See more: Lusztig, *Hecke algebras with unequal parameters*, §10.1, unnumbered (p. 46).
Catalogue: rt-def-inversion-coefficients-q-y-w-q-y-w. -/
def klInversionChainSum (y w : W) : ℤ[T;T⁻¹] :=
  ∑ᶠ c ∈ {c : List W | (y :: c).IsChain (fun a b ↦ cs.BruhatLE a b ∧ a ≠ b) ∧
      (y :: c).getLast (List.cons_ne_nil y c) = w},
    (-1) ^ c.length * (List.zipWith (cs.klPolynomial L hL) (y :: c) c).prod

/-- Lusztig's inversion coefficient `q_{y,w} = sgn(y) sgn(w) q'_{y,w}`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §10.1, unnumbered (p. 46).
Catalogue: rt-def-inversion-coefficients-q-y-w-q-y-w. -/
def klInversionCoeff (y w : W) : ℤ[T;T⁻¹] :=
  ((cs.sign y * cs.sign w : ℤˣ) : ℤ) • cs.klInversionChainSum L hL y w

end CoxeterSystem

namespace Equiv.Perm

/-- `l₀(σ) = #(Y_σ⁰/τ_{2p})/2` for `σ` in the group of type `C̃_p`: half the number of
inversions `(i, j)` (`i < j`, `σ(i) > σ(j)`) with `i + j ≢ 1 (mod 2p)`, up to `τ_{2p}`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.13 (p. 16).
Catalogue: rt-con-decomposition-length-function-type-c-p-l0-l-l. -/
def affineCLengthZero (p : ℕ) (σ : Equiv.Perm ℤ) : ℕ :=
  {ij : ℤ × ℤ | 1 - (p : ℤ) ≤ ij.1 ∧ ij.1 ≤ p ∧ ij.1 < ij.2 ∧ σ ij.2 < σ ij.1 ∧
    ¬ij.1 + ij.2 ≡ 1 [ZMOD 2 * p]}.ncard / 2

/-- `l'(σ) = Σ_{1−p ≤ i ≤ p} #{x ∈ 2pℤ | i ≤ x < σ(i)}`: the inversions with `i + j ≡ 1 (mod 2p)`
whose reflection is conjugate to `s'_0`, up to `τ_{2p}`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.13 (p. 16).
Catalogue: rt-con-decomposition-length-function-type-c-p-l0-l-l. -/
def affineCLengthPrime (p : ℕ) (σ : Equiv.Perm ℤ) : ℕ :=
  {ix : ℤ × ℤ | 1 - (p : ℤ) ≤ ix.1 ∧ ix.1 ≤ p ∧ ix.1 ≤ ix.2 ∧ ix.2 < σ ix.1 ∧
    ix.2 ≡ 0 [ZMOD 2 * p]}.ncard

/-- `l''(σ) = Σ_{1−p ≤ i ≤ p} #{x ∈ p + 2pℤ | i ≤ x < σ(i)}`: the inversions with
`i + j ≡ 1 (mod 2p)` whose reflection is conjugate to `s'_p`, up to `τ_{2p}`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.13 (p. 16).
Catalogue: rt-con-decomposition-length-function-type-c-p-l0-l-l. -/
def affineCLengthPrimePrime (p : ℕ) (σ : Equiv.Perm ℤ) : ℕ :=
  {ix : ℤ × ℤ | 1 - (p : ℤ) ≤ ix.1 ∧ ix.1 ≤ p ∧ ix.1 ≤ ix.2 ∧ ix.2 < σ ix.1 ∧
    ix.2 ≡ p [ZMOD 2 * p]}.ncard

end Equiv.Perm
