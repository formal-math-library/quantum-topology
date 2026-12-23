/-
The Hopf algebra structure of the h-adic quantum group: coproduct, counit and antipode together,
with the Hopf algebra axioms.
-/
import Canon.QuantumGroup.UhHopf
import Canon.Lemmas.Hadic.Antipode

/-!
# The Hopf algebra structure of `U_h(𝔤)`

The `h`-adic quantum group `QuantumGroup.UhB k C t` is a topological Hopf algebra over the power
series ring `k⟦X⟧`, `h = X`: its tensor powers are completed.  This file puts its three structure
maps together, with the laws that make them a Hopf algebra structure.

## Main definitions

* `QuantumGroup.UhB.IsHopfStructure k C t Δ ε S`: the laws of a Hopf algebra structure on
  `U_h(𝔤)`, for a coproduct `Δ`, a counit `ε` and a linear map `S`.
* `QuantumGroup.UhB.hopfStructure k C t`: the triple `(Δ, ε, S)` of the coproduct
  `Δ : U_h(𝔤) → U_h(𝔤) ⊗̂ U_h(𝔤)`, the counit `ε : U_h(𝔤) → k⟦X⟧` and the antipode
  `S : U_h(𝔤) → U_h(𝔤)`, as an element of the type of the triples with these laws.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧)

/-- The laws of a Hopf algebra structure on the `h`-adic quantum group `UhB k C t`, for a
homomorphism of `k⟦X⟧`-algebras `Δ` to the completed tensor square, a homomorphism of
`k⟦X⟧`-algebras `ε` to `k⟦X⟧` and a `k⟦X⟧`-linear map `S`:

* `Hadic.IsAntipode k Δ ε S`, the axioms of a topological Hopf algebra: `Δ` is coassociative,
  `ε` is a counit for `Δ` on both sides, `∑ S(x₁) x₂ = ε(x) 1 = ∑ x₁ S(x₂)` where
  `Δ x = ∑ x₁ ⊗̂ x₂`, and `S` is bijective;
* `S` is an anti-homomorphism of algebras: `S(1) = 1` and `S(x y) = S(y) S(x)`. -/
def IsHopfStructure (Δ : UhB k C t →ₐ[k⟦X⟧] Hadic.completedTensor k (UhB k C t) (UhB k C t))
    (ε : UhB k C t →ₐ[k⟦X⟧] k⟦X⟧) (S : UhB k C t →ₗ[k⟦X⟧] UhB k C t) : Prop :=
  Hadic.IsAntipode k Δ ε S ∧ S 1 = 1 ∧ ∀ x y, S (x * y) = S y * S x

/-- The Hopf algebra structure of the `h`-adic quantum group `UhB k C t` of a Cartan datum `C`
over `k⟦X⟧`, with `h = X`.  It is the triple `(Δ, ε, S)`, taken in the type of the triples that
satisfy the laws `IsHopfStructure k C t Δ ε S` of a Hopf algebra structure, of

* the comultiplication `Δ = comul k C t`, a homomorphism of `k⟦X⟧`-algebras from `UhB k C t` to
  its completed tensor square, with `Δ(E_i) = E_i ⊗̂ 1 + K_i ⊗̂ E_i`,
  `Δ(F_i) = F_i ⊗̂ K_i⁻¹ + 1 ⊗̂ F_i` and `Δ(H_i) = H_i ⊗̂ 1 + 1 ⊗̂ H_i`;
* the counit `ε`, the homomorphism of `k⟦X⟧`-algebras from `UhB k C t` to `k⟦X⟧` with
  `ε(E_i) = ε(F_i) = ε(H_i) = 0`, which the universal property of `UhB k C t` gives;
* the antipode `S = antipode k C t`, a `k⟦X⟧`-linear map from `UhB k C t` to itself that is an
  anti-homomorphism of algebras, with `S(E_i) = -K_i⁻¹ E_i`, `S(F_i) = -F_i K_i` and
  `S(H_i) = -H_i`.

Each of the three maps is the only one of its kind with these values on the generators.  Here
`K_i = exp(t h d_i H_i)`, which at `t = 1/2` is `exp(h H_α / 2)` for the Cartan element
`H_α = d_i • H_i` of the simple root `α = α_i`.  A map that is linear over `k⟦X⟧` carries the
multiples of `h^n` to multiples of `h^n`, so the three maps are continuous for the `h`-adic
topologies and continuity is no further condition.

See more: habiro-le-unified-simple-lie p.37
See more: habiro-le-unified-simple-lie p.37
Convention: wider than the source (`k = ℂ`, `t = 1/2`, simple Lie algebra, `K_i = exp(h H_α / 2)`): any Cartan datum, `ℚ`-algebra `k`, `t`; `H_i` is the coroot, the source's `H_α` is `d_i • H_i`, same values. Hopf algebra as on the source's p.14, `S` invertible; `k⟦X⟧`-linear maps are `h`-adically continuous. -/
noncomputable def hopfStructure :
    {s : (UhB k C t →ₐ[k⟦X⟧] Hadic.completedTensor k (UhB k C t) (UhB k C t)) ×
        (UhB k C t →ₐ[k⟦X⟧] k⟦X⟧) × (UhB k C t →ₗ[k⟦X⟧] UhB k C t) //
      IsHopfStructure k C t s.1 s.2.1 s.2.2} :=
  ⟨(comul k C t, lift k C t (fun _ => 0) (fun _ => 0) (fun _ => 0) (counit_relations k C t),
      antipode k C t),
    isAntipode_antipode k C t, antipode_one k C t, antipode_mul k C t⟩

end UhB

end QuantumGroup
