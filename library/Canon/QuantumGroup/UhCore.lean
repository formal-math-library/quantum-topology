/-
The quantum group over `k⟦√h⟧`, its monomials `e_h(n)` and the submodule `X_h`.
-/
import Canon.QuantumGroup.UhCartan
import Canon.QuantumGroup.PBW
import Canon.RootSystem.ReducedWord
import Canon.Hadic.Convergent

/-!
# The submodule `X_h` of the quantum group over `k⟦√h⟧`

Habiro and Lê extend the scalars of the `h`-adic quantum group `U_h(𝔤)`, taken at `v = e^{h/2}`,
from `ℂ⟦h⟧` to `ℂ⟦√h⟧`, and single out in the resulting algebra `U_√h` a submodule `X_h`, which
they show to be a core subalgebra.  Here the family `QuantumGroup.UhB k C t` already contains
`U_√h`: it is the member at the parameter `t = X / 2`, the variable `X` of the ground ring
`k⟦X⟧` playing the role of `√h`.

## Main definitions

* `QuantumGroup.UhB.pbwElement k C t w n`: the monomial `e_h(n) = F^(n₁) K_(n₁) H^(n₂) E^(n₃)`
  along a word `w`.
* `QuantumGroup.UhSqrt k C`: the algebra `U_√h` over `k⟦X⟧`, `X = √h`.
* `QuantumGroup.UhSqrt.coreSubmodule k C w`: the submodule `X_h` of `U_√h` along a word `w`.
-/

namespace QuantumGroup

open PowerSeries

variable {I : Type*} [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)

/-- The monomial `e_h(n) = F^(n₁) K_(n₁) H^(n₂) E^(n₃)` of the `h`-adic quantum group `UhB k C t`
along a word `w` of length `l`, for `n = (n₁, n₂, n₃)` with `n₁`, `n₃` families of natural numbers
indexed by the positions of `w` and `n₂` a family of exponents indexed by the simple roots: the
product of

* `F^(n₁)`, the ordered product of the divided powers of the root vectors `F_r` of `w`;
* `K_(n₁)`, the product of the `K_(γ_r) ^ n₁ r` over the positions `r`, where `γ_r` is the root
  of `w` at `r`; it is `K_γ` for `γ = ∑ r, n₁ r • γ_r`;
* `H^(n₂)`, the monomial in the Cartan elements of the simple roots;
* `E^(n₃)`, the ordered product of the divided powers of the root vectors `E_r` of `w`.

The root vectors are formed with the braid operators at `v = e^{t h}` and the `K_i`.  For a
longest reduced word these monomials are the members of the topological basis of `U_h(𝔤)` of
Poincaré–Birkhoff–Witt type.

See more: habiro-le-unified-simple-lie p.46
See more: habiro-le-unified-simple-lie p.42
Convention: the source's `U_h` is the case `t = 1/2`; the index is the triple `(n₁, n₂, n₃)`, with `n₂` a finitely supported family on the index set of the simple roots. -/
noncomputable def UhB.pbwElement (t : k⟦X⟧) (w : List I)
    (n : (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ)) : UhB k C t :=
  pbwDividedF (UhB.q k t) C (UhB.E k C t) (UhB.F k C t) (fun i => (UhB.K k C t i : UhB k C t))
      (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) w n.1 *
    (UhB.rootK k C t (∑ r, n.1 r • C.wordRoot w r) : UhB k C t) *
    UhB.cartanMonomial k C t n.2.1 *
    pbwDividedE (UhB.q k t) C (UhB.E k C t) (UhB.F k C t) (fun i => (UhB.K k C t i : UhB k C t))
      (fun i => ((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ)) w n.2.2

/-- The parameter `t = X / 2` in `k⟦X⟧` at which the family of `h`-adic quantum groups gives
`U_√h`: for it `v = e^{t X} = e^{X² / 2}`, which is `e^{h / 2}` for `h = X ^ 2`. -/
noncomputable def UhSqrt.parameter : k⟦X⟧ :=
  (2⁻¹ : ℚ) • (X : k⟦X⟧)

noncomputable section

/-- The quantum group `U_√h`: the `h`-adic quantum group `U_h(𝔤)` of Habiro and Lê, taken at
`v = e^{h/2}`, with its scalars extended from power series in `h` to power series in `√h` and
completed.  It is the algebra over `k⟦X⟧`, complete for the `X`-adic topology, with the
generators and relations of `U_h(𝔤)` in which `h` is the square of the variable `X`; that is,
the member `UhB k C t` of the family of `h`-adic quantum groups at the parameter `t = X / 2`, for
which `v = e^{t X} = e^{X² / 2}` and `K_i = e^{d_i X² H_i / 2}`.  The type is a synonym of that
member and carries its ring and algebra structure.  It has the universal property of the
completed extension of scalars, along `h ↦ X ^ 2`, of the member at the parameter `t = 1/2`.

See more: habiro-le-unified-simple-lie p.46
Convention: the variable `X` of the ground ring `k⟦X⟧` is `√h`, so `h = X ^ 2`. -/
@[instance_reducible]
def UhSqrt : Type _ :=
  UhB k C (UhSqrt.parameter k)
deriving Ring, Algebra k⟦X⟧, IsAdicComplete (Ideal.span {(X : k⟦X⟧)})

end

/-- The submodule `X_h` of the quantum group `U_√h` over `k⟦X⟧`, `X = √h`, along a word `w`: the
elements that are sums, in the `X`-adic topology of `U_√h`, of combinations
`∑ a_n • X ^ ‖n‖ • e_h(n)` of the monomials `e_h(n)` of `w` scaled by `X ^ ‖n‖ = h^{‖n‖/2}`,
with coefficients `a_n` in `k⟦X⟧` tending to `0`.  Here `‖n‖` is the sum of all the entries of
`n = (n₁, n₂, n₃)`.  For a longest reduced word the scaled monomials are a topological basis of
this module, which is the one written `X_h` in the source.

See more: habiro-le-unified-simple-lie p.49 -/
noncomputable def UhSqrt.coreSubmodule (w : List I) : Submodule k⟦X⟧ (UhSqrt k C) :=
  Hadic.convergentSpan k fun n : (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ) =>
    (X ^ (∑ r, n.1 r + (n.2.1.sum fun _ m => m) + ∑ r, n.2.2 r) : k⟦X⟧) •
      UhB.pbwElement k C (UhSqrt.parameter k) w n

end QuantumGroup
