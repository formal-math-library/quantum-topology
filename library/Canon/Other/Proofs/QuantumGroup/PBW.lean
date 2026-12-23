import Canon.Other.Proofs.QuantumGroup.Basic
import Canon.Other.Proofs.QuantumGroup.WeylGroup

/-!
# Root vectors and PBW monomials

The symmetries `Tᵢ` of a quantum group are given by formulas on the generators. They are used
here as endomorphisms of the free algebra on the generators, so that the root vectors attached to
a word need no proof that the formulas respect the defining relations: a root vector is the image
in the quantum group of the composed endomorphisms applied to a generator.

## Main definitions

* `Canon.RootDatum.braidLift`: `Tᵢ` on the free algebra of generators.
* `Canon.QuantumGroup.rootVectorE`, `rootVectorF`: the root vectors of a word.
* `Canon.QuantumGroup.pbwE`, `pbwF`, `pbwDividedE`, `pbwDividedF`, `pbwCartan`: PBW monomials.
-/

noncomputable section

open Finsupp

namespace Canon

namespace RootDatum

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] (R : RootDatum D X)
  {k : Type*} [Field k] (q : kˣ)

/-- The lift of Jantzen's symmetry `Tᵢ` to the free algebra: the endomorphism on the symbols `E j`,
`F j`, `K γ` given by `K γ ↦ K (sᵢ γ)`, `E i ↦ -(F i * K αᵢ)`, `F i ↦ -(K (-αᵢ) * E i)` and, for
`j ≠ i` with `r = -a i j` and `qᵢ = q ^ d i`,
`E j ↦ ∑ (-1)^s qᵢ^(-s) E i^(r-s) * E j * E i^(s)` and
`F j ↦ ∑ (-1)^s qᵢ^s F i^(s) * F j * F i^(r-s)`, the exponents being divided powers `x ^ n / [n]!`
at `qᵢ`. On the root lattice, for `q` no root of unity, it induces the symmetry of the
quantum group. A coefficient with a vanishing factorial
(`qᵢ` a root of unity, outside the intended domain) is `0`. -/
def braidLift (i : I) : R.QuantumGroupFree k →ₐ[k] R.QuantumGroupFree k :=
  open scoped Classical in
  FreeAlgebra.lift k <| Sum.elim
    (fun j =>
      if j = i then
        -(FreeAlgebra.ι k (Sum.inr (Sum.inl i)) * FreeAlgebra.ι k (Sum.inr (Sum.inr (R.root i))))
      else
        ∑ s ∈ Finset.range ((-D.a i j).toNat + 1),
          ((-1 : k) ^ s * (((q ^ D.d i) ^ (-(s : ℤ)) : kˣ) : k) /
              (qFactorial (q ^ D.d i) ((-D.a i j).toNat - s) * qFactorial (q ^ D.d i) s)) •
            (FreeAlgebra.ι k (Sum.inl i) ^ ((-D.a i j).toNat - s) * FreeAlgebra.ι k (Sum.inl j) *
              FreeAlgebra.ι k (Sum.inl i) ^ s))
    (Sum.elim
      (fun j =>
        if j = i then
          -(FreeAlgebra.ι k (Sum.inr (Sum.inr (-R.root i))) * FreeAlgebra.ι k (Sum.inl i))
        else
          ∑ s ∈ Finset.range ((-D.a i j).toNat + 1),
            ((-1 : k) ^ s * (((q ^ D.d i) ^ (s : ℤ) : kˣ) : k) /
                (qFactorial (q ^ D.d i) s * qFactorial (q ^ D.d i) ((-D.a i j).toNat - s))) •
              (FreeAlgebra.ι k (Sum.inr (Sum.inl i)) ^ s *
                FreeAlgebra.ι k (Sum.inr (Sum.inl j)) *
                FreeAlgebra.ι k (Sum.inr (Sum.inl i)) ^ ((-D.a i j).toNat - s)))
      fun γ => FreeAlgebra.ι k (Sum.inr (Sum.inr (R.reflection i γ))))

/-- The composite `T_{i₁} ⋯ T_{iₙ}` along a word; the rightmost letter acts first. -/
def braidWord (w : List I) : R.QuantumGroupFree k →ₐ[k] R.QuantumGroupFree k :=
  w.foldr (fun i f => (R.braidLift q i).comp f) (AlgHom.id k _)

end RootDatum

namespace QuantumGroup

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X]
  {k : Type*} [Field k] (R : RootDatum D X) (q : kˣ) (w : List I)

/-- The root vector `E_{γ_r} = T_{i₁} ⋯ T_{i_{r-1}} (E_{i_r})` of the `r`-th position of a word
`i₁ ⋯ iₜ`.



-/
def rootVectorE (r : Fin w.length) : QuantumGroup R q :=
  mk R q (R.braidWord q (w.take r) (FreeAlgebra.ι k (Sum.inl (w.get r))))

/-- The root vector `F_{γ_r} = T_{i₁} ⋯ T_{i_{r-1}} (F_{i_r})` of the `r`-th position of a word
`i₁ ⋯ iₜ`.



-/
def rootVectorF (r : Fin w.length) : QuantumGroup R q :=
  mk R q (R.braidWord q (w.take r) (FreeAlgebra.ι k (Sum.inr (Sum.inl (w.get r)))))

/-- The monomial `e^m = e₁^{m₁} ⋯ eₜ^{mₜ}` in the root vectors of a word, in increasing order.

-/
def pbwE (m : Fin w.length → ℕ) : QuantumGroup R q :=
  (List.ofFn fun r => rootVectorE R q w r ^ m r).prod

/-- The monomial `f^n = fₜ^{nₜ} ⋯ f₁^{n₁}` in the root vectors of a word, in decreasing order.

-/
def pbwF (n : Fin w.length → ℕ) : QuantumGroup R q :=
  (List.ofFn fun r => rootVectorF R q w r ^ n r).reverse.prod

/-- The monomial `E^(n) = Eₜ^(nₜ) ⋯ E₁^(n₁)` in the divided powers of the root vectors of a
word, in decreasing order.


-/
def pbwDividedE (n : Fin w.length → ℕ) : QuantumGroup R q :=
  (List.ofFn fun r =>
    (qFactorial (q ^ D.d (w.get r)) (n r))⁻¹ • rootVectorE R q w r ^ n r).reverse.prod

/-- The monomial `F^(n) = Fₜ^(nₜ) ⋯ F₁^(n₁)` in the divided powers of the root vectors of a
word, in decreasing order.


-/
def pbwDividedF (n : Fin w.length → ℕ) : QuantumGroup R q :=
  (List.ofFn fun r =>
    (qFactorial (q ^ D.d (w.get r)) (n r))⁻¹ • rootVectorF R q w r ^ n r).reverse.prod

/-- The element `K_n = K_{n₁ γ₁ + ⋯ + nₜ γₜ}` of the roots of a word, read in the lattice of the
root datum.

-/
def pbwCartan (n : Fin w.length → ℕ) : QuantumGroup R q :=
  K (∑ r, n r • R.rootHom (D.wordRoot w r))

/-- The monomial `f^n K_j e^m` of a word, with `j` in the lattice of the root datum.


-/
def pbwMonomial (n : Fin w.length → ℕ) (j : X) (m : Fin w.length → ℕ) : QuantumGroup R q :=
  pbwF R q w n * K j * pbwE R q w m

/-- The monomial `F^(m) K_m K_γ E^(n)` of a word.

-/
def pbwDividedMonomial (m : Fin w.length → ℕ) (γ : X) (n : Fin w.length → ℕ) :
    QuantumGroup R q :=
  pbwDividedF R q w m * pbwCartan R q w m * K γ * pbwDividedE R q w n

/-- The monomial `F^(m) K_m K_γ² E^(n)` of a word, as in the basis of the even subalgebra.

-/
def pbwEvenMonomial (m : Fin w.length → ℕ) (γ : X) (n : Fin w.length → ℕ) : QuantumGroup R q :=
  pbwDividedF R q w m * pbwCartan R q w m * K γ ^ 2 * pbwDividedE R q w n

end QuantumGroup

end Canon

end
