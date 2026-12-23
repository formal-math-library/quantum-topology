import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.RMatrix
import Mathlib.Data.Finset.NoncommProd

/-!
# PBW monomials of the quantum group over formal power series

The root vectors of a word, the Cartan elements `K γ = exp (ℏ H_γ / 2)` and the monomials
`F^(m) K_m H^k E^(n)` of `U_ℏ`.

## Main definitions

* `Canon.FormalQuantumGroup.rootVectorE`, `rootVectorF`: the root vectors of a word.
* `Canon.FormalQuantumGroup.K`: the group-like element of a combination of simple roots.
* `Canon.FormalQuantumGroup.pbwMonomial`: the monomials of the topological PBW basis.
-/

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  (a : I → I → ℤ) (d : I → kˣ)

/-- The root vector `E_{γ_r} = T_{i₁} ⋯ T_{i_{r-1}} (E_{i_r})` of the `r`-th position of a word
`i₁ ⋯ iₜ`.



-/
def rootVectorE (w : List I) (r : Fin w.length) : FormalQuantumGroup a d :=
  mk a d (braidWord a d (w.take r) (freeE (w.get r)))

/-- The root vector `F_{γ_r} = T_{i₁} ⋯ T_{i_{r-1}} (F_{i_r})` of the `r`-th position of a word
`i₁ ⋯ iₜ`.



-/
def rootVectorF (w : List I) (r : Fin w.length) : FormalQuantumGroup a d :=
  mk a d (braidWord a d (w.take r) (freeF (w.get r)))

/-- The element `K γ = exp (ℏ H_γ / 2)` of a combination `γ = ∑ γ i α i` of simple roots, with
`H_γ = ∑ γ i d i H i`. The coefficients may lie in any ring mapping to `k`; the integral ones give
the root lattice.


-/
def K {R : Type*} [CommRing R] [Algebra R k] (γ : I →₀ R) : FormalQuantumGroup a d :=
  mk a d (expSeries (k := k) (∑ i, (algebraMap R k (γ i) * half d i) • freeH i))

omit [Fintype I] [DecidableEq I] in
/-- The generators `H i` commute with one another. -/
theorem commute_H (i j : I) : Commute (H a d i) (H a d j) := by
  have : mk a d (PowerSeries.C (freeH i * freeH j - freeH j * freeH i)) = mk a d 0 :=
    mk_eq_mk_iff.2 (by rw [sub_zero]; exact HAdic.subset_closedSpan _ (Rel.H_H i j))
  simpa [Commute, SemiconjBy, H, sub_eq_zero] using this

/-- The monomial `H^k = ∏ (d j H j) ^ k j` in the Cartan generators `H_{α_j} = d j H j`.


-/
def cartanMonomial (m : I → ℕ) : FormalQuantumGroup a d :=
  Finset.univ.noncommProd (fun j => ((d j : k) • H a d j) ^ m j) fun i _ j _ _ =>
    ((((commute_H a d i j).smul_left (d i : k)).smul_right (d j : k)).pow_pow _ _)

/-- The monomial `F^(m) K_m H^κ E^(n)` of a word of the Cartan matrix of `D`: divided powers of the
root vectors, the last position first, with `K_m = K (∑ m_r γ_r)` for the roots `γ_r` of the word.


-/
def pbwMonomial (D : CartanDatum I) (d : I → kˣ) (w : List I) (m : Fin w.length → ℕ) (κ : I → ℕ)
    (n : Fin w.length → ℕ) : FormalQuantumGroup D.a d :=
  (List.ofFn fun r => algebraMap (PowerSeries k) (FormalQuantumGroup D.a d)
      (invFactorial d (w.get r) (m r)) * rootVectorF D.a d w r ^ m r).reverse.prod *
    K D.a d (∑ r, m r • D.wordRoot w r) * cartanMonomial D.a d κ *
    (List.ofFn fun r => algebraMap (PowerSeries k) (FormalQuantumGroup D.a d)
      (invFactorial d (w.get r) (n r)) * rootVectorE D.a d w r ^ n r).reverse.prod

end Canon.FormalQuantumGroup

end
