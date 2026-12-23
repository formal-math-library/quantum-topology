import Canon.RingTheory.NilHecke.Polynomial
import Canon.RingTheory.NilHecke.Schubert.Length
import Canon.RingTheory.NilHecke.Schubert.Word

noncomputable section

namespace MvPolynomial

open Equiv Equiv.Perm

variable (R : Type*) [CommRing R] [IsDomain R] {n : ℕ}

/-- Let `w` be a permutation of `n + 1` letters. For every reduced word `l = [i₁, …, iᵣ]` whose
product `s_{i₁} ⋯ s_{iᵣ}` is `w`, the composite `∂_{i₁} ⋯ ∂_{iᵣ}` of Lauda's divided difference
operators on `R[X₀, …, Xₙ]` is `∂_w`, the composite along the chosen reduced word of `w`: the
operator `∂_w` does not depend on the reduced word.

Catalogue: qt-con-polynomial-representation-of-the-nilhecke-ring. -/
theorem prod_divDiff_eq_divDiffOfPerm (w : Perm (Fin (n + 1))) :
    ∀ l, IsReducedWord n l → (l.map (coxeterGen n)).prod = w →
      (l.map (divDiff R)).prod = divDiffOfPerm R w := by
  intro l hl hw
  subst hw
  exact Schubert.prod_eq_divDiffOfPerm R n (Schubert.hGenMul n) (Schubert.hDesc2 n)
    (Schubert.hDesc3 n) l hl

end MvPolynomial
