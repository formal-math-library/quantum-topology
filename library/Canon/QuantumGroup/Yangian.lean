/-
The Yangian of a Cartan datum, highest weight vectors and Drinfeld polynomials.
-/
import Canon.QuantumGroup.CartanDatum
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The Yangian in Drinfeld's current presentation

For a Cartan datum `C` with Cartan matrix `a` and symmetrizers `d`, and a complex parameter `ħ`,
the Yangian `Yangian C ħ` is the complex algebra on generators `x⁺_{i,r}`, `x⁻_{i,r}`, `ξ_{i,r}`
with Drinfeld's relations: the presentation of Gautam and Toledano Laredo for a complex
semisimple Lie algebra, read for any Cartan datum.  When the Cartan matrix is invertible, as it is
in the semisimple case, some combination of the `ξ_{i,0}` has any prescribed eigenvalues on the
simple roots, so that the Cartan subalgebra needs no generators of its own.

* `QuantumGroup.Yangian C ħ`: the algebra, with `Yangian.x`, `Yangian.xi`.
* `QuantumGroup.Yangian.IsHighestWeightVector`: a cyclic highest weight vector.
* `QuantumGroup.Yangian.IsDrinfeldPolynomial`: the equation between a highest weight and its
  Drinfeld polynomial.
* `QuantumGroup.Yangian.HasDrinfeldPolynomials`: a module with given Drinfeld polynomials.
-/

noncomputable section

universe u v

namespace QuantumGroup

namespace Yangian

variable {I : Type u}

/-- The generators of the Yangian: `x s i r` is `x^±_{i,r}`, with `s = true` for `+`, and
`xi i r` is `ξ_{i,r}`.

See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.13 -/
inductive Gen (I : Type u) : Type u
  /-- The generators `x^±_{i,r}`; the sign is `+` for `true`. -/
  | x (s : Bool) (i : I) (r : ℕ)
  /-- The generators `ξ_{i,r}`. -/
  | xi (i : I) (r : ℕ)

/-- The complex sign `1` of `+` (`true`) and `-1` of `-` (`false`). -/
def sgn (s : Bool) : ℂ :=
  if s then 1 else -1

/-- A generator, in the free algebra on the generators. -/
abbrev free (g : Gen I) : FreeAlgebra ℂ (Gen I) :=
  FreeAlgebra.ι ℂ g

/-- Drinfeld's relations of the Yangian with parameter `ħ`: the `ξ_{i,r}` commute;
`[ξ_{i,0}, x^±_{j,s}] = ± d_i a_{ij} x^±_{j,s}`; the two exchange relations, with coefficient
`± ħ d_i a_{ij} / 2`; `[x^+_{i,r}, x^-_{j,s}] = δ_{ij} ξ_{i,r+s}`; and the symmetrised Serre
relations in `1 - a_{ij}` currents for `i ≠ j`.

See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.13
Convention: p.13 states these relations for a semisimple Lie algebra; they are read for any Cartan datum. A singular matrix gets no further Cartan generators, so the Kac–Moody Yangian with its larger Cartan subalgebra is not what this gives. -/
inductive Rel (C : CartanDatum I) (ħ : ℂ) :
    FreeAlgebra ℂ (Gen I) → FreeAlgebra ℂ (Gen I) → Prop
  /-- The `ξ_{i,r}` commute. -/
  | xi_xi (i j : I) (r s : ℕ) : Rel C ħ ⁅free (.xi i r), free (.xi j s)⁆ 0
  /-- The weight relation. -/
  | xi_zero_x (ε : Bool) (i j : I) (s : ℕ) :
      Rel C ħ ⁅free (.xi i 0), free (.x ε j s)⁆ ((sgn ε * C.pairing i j) • free (.x ε j s))
  /-- The exchange relation between `ξ` and `x^±`. -/
  | xi_x (ε : Bool) (i j : I) (r s : ℕ) :
      Rel C ħ
        (⁅free (.xi i (r + 1)), free (.x ε j s)⁆ - ⁅free (.xi i r), free (.x ε j (s + 1))⁆)
        ((sgn ε * ħ * C.pairing i j / 2) •
          (free (.xi i r) * free (.x ε j s) + free (.x ε j s) * free (.xi i r)))
  /-- The exchange relation between currents of the same sign. -/
  | x_x (ε : Bool) (i j : I) (r s : ℕ) :
      Rel C ħ
        (⁅free (.x ε i (r + 1)), free (.x ε j s)⁆ - ⁅free (.x ε i r), free (.x ε j (s + 1))⁆)
        ((sgn ε * ħ * C.pairing i j / 2) •
          (free (.x ε i r) * free (.x ε j s) + free (.x ε j s) * free (.x ε i r)))
  /-- Opposite currents of the same simple root. -/
  | xPlus_xMinus (i : I) (r s : ℕ) :
      Rel C ħ ⁅free (.x true i r), free (.x false i s)⁆ (free (.xi i (r + s)))
  /-- Opposite currents of different simple roots commute. -/
  | xPlus_xMinus_of_ne (i j : I) (h : i ≠ j) (r s : ℕ) :
      Rel C ħ ⁅free (.x true i r), free (.x false j s)⁆ 0
  /-- The Serre relation. -/
  | serre (ε : Bool) (i j : I) (h : i ≠ j) (rs : Fin (C.serreExp i j) → ℕ) (s : ℕ) :
      Rel C ħ (∑ π : Equiv.Perm (Fin (C.serreExp i j)),
        (List.ofFn fun k => free (.x ε i (rs (π k)))).foldr (fun a b => ⁅a, b⁆)
          (free (.x ε j s))) 0

end Yangian

/-- The Yangian `Y_ħ(g)` of a Cartan datum, in Drinfeld's current presentation: the complex
algebra on the generators `Yangian.Gen` with the relations `Yangian.Rel`.

See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.13
Convention: p.13's presentation read for any Cartan datum, with its symmetrizers as given: `Y_ħ(g)` for semisimple `g`, of finite type; for a singular matrix only this presentation, without the extra Cartan generators of a Kac–Moody algebra. -/
abbrev Yangian {I : Type u} (C : CartanDatum I) (ħ : ℂ) : Type u :=
  RingQuot (Yangian.Rel C ħ)

namespace Yangian

variable {I : Type u} (C : CartanDatum I) (ħ : ℂ)

/-- The element `x^+_{i,r}` (for `s = true`) or `x^-_{i,r}` (for `s = false`). -/
def x (s : Bool) (i : I) (r : ℕ) : Yangian C ħ :=
  RingQuot.mkAlgHom ℂ _ (FreeAlgebra.ι ℂ (.x s i r))

/-- The element `ξ_{i,r}`. -/
def xi (i : I) (r : ℕ) : Yangian C ħ :=
  RingQuot.mkAlgHom ℂ _ (FreeAlgebra.ι ℂ (.xi i r))

variable {V : Type v} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]

/-- The vector `v` makes the module a highest weight representation of highest weight `(λ, c)`: it
is nonzero, every `x^+_{i,r}` kills it, `ξ_{i,r} v = c_{i,r} v`, and it generates the module.  The
weight `λ` is the one with `d_i λ(α_i^∨) = c_{i,0}`, so it is determined by `c`: for semisimple `𝔤`
the Cartan subalgebra is spanned by the coroots, `d_i α_i^∨` acts as `ξ_{i,0}`, and `h v = λ(h) v`
for all `h` is the eigenvalue condition at `r = 0`, namely that `v` has weight `λ`.

See more: gautam-toledano-laredo-yangians-quantum-loop p.16
Convention: `v ≠ 0`, where the source is silent, as for every highest weight vector (Chari–Pressley's is nonzero): the zero module has no highest weight, so that a highest weight is unique. Semisimple `𝔤` (finite type) is meant, where `h` is spanned by the `ξ_{i,0}` (tested), so `h v = λ(h) v` is their condition at `r = 0` and `λ` is recorded through `c_{i,0}`; `V` is a `ℂ`-linear module. -/
def IsHighestWeightVector [IsScalarTower ℂ (Yangian C ħ) V] (c : I → ℕ → ℂ) (v : V) : Prop :=
  v ≠ 0 ∧ (∀ i r, x C ħ true i r • v = 0) ∧ (∀ i r, xi C ħ i r • v = c i r • v) ∧
    Submodule.span (Yangian C ħ) {v} = ⊤

/-- The polynomial `P` is monic and `1 + ħ ∑_r c_r u^{-r-1}` is the expansion in powers of `u⁻¹`
of the rational function `P (u + d ħ) / P u`.  With `t = u⁻¹` and `n` the degree of `P`, the
polynomials `t ^ n P (1/t)` and `t ^ n P (1/t + d ħ)` are the reverses of `P` and of
`P (u + d ħ)`, which turns the equation into one between power series in `t`.

See more: gautam-toledano-laredo-yangians-quantum-loop p.16
Convention: the source has `ħ ≠ 0`; at `ħ = 0` every monic polynomial satisfies the equation. -/
def IsDrinfeldPolynomial (d : ℂ) (c : ℕ → ℂ) (P : Polynomial ℂ) : Prop :=
  P.Monic ∧
    PowerSeries.mk (fun n => if n = 0 then 1 else ħ * c (n - 1)) * (P.reverse : PowerSeries ℂ) =
      ((P.comp (Polynomial.X + Polynomial.C (d * ħ))).reverse : PowerSeries ℂ)

variable (V) in
/-- The module `V` is a highest weight module whose Drinfeld polynomials are `P`: it has a
highest weight vector whose eigenvalues at the node `i` belong to the monic polynomial `P i`
with shift `d_i ħ`, and `ħ` is not zero.

See more: gautam-toledano-laredo-yangians-quantum-loop p.16
Convention: `ħ ≠ 0`, as in the source, so that the `P i` are unique and the equation gives `c_{i,0} = d_i deg P_i`; the weight `λ` is not recorded. -/
def HasDrinfeldPolynomials [IsScalarTower ℂ (Yangian C ħ) V] (P : I → Polynomial ℂ) : Prop :=
  ħ ≠ 0 ∧ ∃ (c : I → ℕ → ℂ) (v : V), IsHighestWeightVector C ħ c v ∧
    ∀ i, IsDrinfeldPolynomial ħ (C.d i) (c i) (P i)

end Yangian

end QuantumGroup

end
