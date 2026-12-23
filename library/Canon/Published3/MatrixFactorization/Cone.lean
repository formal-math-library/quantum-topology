/-
Mapping cones of homomorphisms of matrix factorizations.
-/
import Canon.Algebra.Homology.MatrixFactorization.Duplex

/-!
# Mapping cones of factorizations

A homomorphism `f : M → N` between factorizations of the same element `w` has a mapping cone, as a
chain map has: the sum of the shifted factorization `M[1]` and `N`, with `f` as a further part of
the differential.  It is a factorization of `w` again.

## Main definitions

* `Published3.Factorization.cone`: the mapping cone of a homomorphism.
-/

universe v u

open CategoryTheory

namespace Published3.Factorization

variable {R : Type u} [CommRing R] {w : R}

/-- The mapping cone of a homomorphism `f : M → N` of factorizations of `w`: the sum `M[1] ⊕ N`
with the differential `(m, n) ↦ (-d m, f m + d n)`.  Its even part is `M¹ ⊕ N⁰` and its odd part
is `M⁰ ⊕ N¹`.

See more: gorsky-hogancamp-hilbert-schemes-y p.20
Convention: a factorization is a duplex here, graded by the two parities and not by the integers; its modules need not be free. -/
def cone {M N : Duplex.{v} R w} (f : M ⟶ N) : Duplex.{v} R w where
  X₀ := ModuleCat.of R (M.X₁ × N.X₀)
  X₁ := ModuleCat.of R (M.X₀ × N.X₁)
  d₀ := (-M.d₁ ∘ₗ LinearMap.fst R M.X₁ N.X₀).prod (f.f₁.coprod N.d₀)
  d₁ := (-M.d₀ ∘ₗ LinearMap.fst R M.X₀ N.X₁).prod (f.f₀.coprod N.d₁)
  d₁_comp_d₀ := by
    have hM (x : M.X₁) : M.d₀ (M.d₁ x) = w • x := LinearMap.congr_fun M.d₀_comp_d₁ x
    have hN (x : N.X₀) : N.d₁ (N.d₀ x) = w • x := LinearMap.congr_fun N.d₁_comp_d₀ x
    have hf (x : M.X₁) : f.f₀ (M.d₁ x) = N.d₁ (f.f₁ x) := LinearMap.congr_fun f.comm₁ x
    exact LinearMap.ext fun x => Prod.ext (by simp [hM]) (by simp [hN, hf])
  d₀_comp_d₁ := by
    have hM (x : M.X₀) : M.d₁ (M.d₀ x) = w • x := LinearMap.congr_fun M.d₁_comp_d₀ x
    have hN (x : N.X₁) : N.d₀ (N.d₁ x) = w • x := LinearMap.congr_fun N.d₀_comp_d₁ x
    have hf (x : M.X₀) : f.f₁ (M.d₀ x) = N.d₀ (f.f₀ x) := LinearMap.congr_fun f.comm₀ x
    exact LinearMap.ext fun x => Prod.ext (by simp [hM]) (by simp [hN, hf])

end Published3.Factorization
