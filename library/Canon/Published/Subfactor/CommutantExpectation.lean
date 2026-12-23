import Canon.Lemmas.Links.Subfactor.BasisSum
import Canon.Lemmas.Subfactor.JonesTowerStructure

/-!
# The conditional expectation between the commutants of two levels of a Jones tower

Let `T 0 ⊆ T 1 ⊆ ⋯` be the Jones tower of an inclusion `N ⊆ M` of factors of type II₁ of finite
index. The commutants of the levels decrease, and there is a conditional expectation of the
commutant of `T i` onto the commutant of `T (i + 1)`. Pimsner and Popa compute it from a finite
basis `b` of `T (i + 1)` over `T i`, as `x ↦ [M : N]⁻¹ • ∑ k, b k * x * star (b k)`.

## Main definitions

* `Published.Subfactor.commutantExpectation h i hb`: this map, for the basis `b`.
-/

namespace Published.Subfactor

open _root_.Subfactor

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The *conditional expectation of the commutant of the level `T i` of a Jones tower onto the
commutant of the next level*, written through a Pimsner–Popa basis: for a finite family `b` in
`T (i + 1)` with `∑ k, b k * e (i + 1) * star (b k) = 1`, it is the linear map
`x ↦ [M : N]⁻¹ • ∑ k, b k * x * star (b k)`. The commutants are taken in the star-algebra `B` that
contains the tower. The map does not depend on the basis.

See more: jones-planar-algebras-i p.82
See more: jones-penneys-embedding-theorem-finite p.6
Convention: the levels are `T 0 = N`, `T 1 = M`, so the source's map from the commutant of `N` onto that of `M` is the case `i = 0`; the star-algebra `B` stands for the algebra of all bounded operators on a space on which the levels act. -/
noncomputable def commutantExpectation (h : IsJonesTower N M T e tr) (i : ℕ) {ι : Type*} [Fintype ι]
    {b : ι → T (i + 1)} (hb : ∑ k, (b k : B) * e (i + 1) * star (b k : B) = 1) :
    StarSubalgebra.centralizer ℂ (T i : Set B) →ₗ[ℂ]
      StarSubalgebra.centralizer ℂ (T (i + 1) : Set B) where
  toFun x := ⟨((VonNeumannAlgebra.jonesIndex N M).toReal⁻¹ : ℂ) •
      ∑ k, (b k : B) * (x : B) * star (b k : B),
    (StarSubalgebra.centralizer ℂ (T (i + 1) : Set B)).smul_mem
      (sum_mul_mul_mem_centralizer h.isAlgebraic i (fun k => (b k).2)
        (fun k => star_mem (b k).2) hb x.2) _⟩
  map_add' x y := Subtype.ext <| by
    simp [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c x := Subtype.ext <| by
    simp [← Finset.smul_sum, smul_comm c]

end Published.Subfactor
