/-
The inclusions of the Frobenius kernels of the general linear group, and the Frobenius map.
-/
import Canon.Lemmas.Links3.AlgebraicGroup.GLFrobeniusKernel
import Canon.Published3.AlgebraicGroup.GLFrobeniusKernel
import Mathlib.RingTheory.Bialgebra.Hom

/-!
# The maps between the Frobenius kernels of the general linear group

The Frobenius kernels `G₁ ⊆ G₂ ⊆ ⋯` of `G = GL_n` over a ring of prime characteristic `p` form a
chain, and the Frobenius map of `G`, which raises the entries of a matrix to the power `p`, takes
`Gᵣ₊₁` to `Gᵣ`.  Both kinds of homomorphism are given by their comorphisms, which are homomorphisms
of the coordinate Hopf algebras.

## Main definitions

* `Published3.GLFrobeniusKernel.restrict k n p h`: the restriction of functions from `Gᵣ` to `Gₛ`,
  for `h : s ≤ r`.
* `Published3.GLFrobeniusKernel.frobenius k n p r`: the comorphism of the Frobenius map from `Gᵣ₊₁`
  to `Gᵣ`.
-/

noncomputable section

open TensorProduct

namespace Published3.GLFrobeniusKernel

variable {k : Type*} [CommRing k] {n : Type*} [DecidableEq n] {p : ℕ} [CharP k p] [Fact p.Prime]
  {r s : ℕ}

/-- The `p ^ r`-th powers of the entries of the generic matrix. -/
theorem entry_pow (i j : n) :
    entry k n p r i j ^ p ^ r = (1 : Matrix n n (GLFrobeniusKernel k n p r)) i j :=
  congrFun₂ entry_map i j

variable [Fintype n]

/-- A matrix `M` over a bialgebra gives a homomorphism of bialgebras if the iterated Frobenius map
takes it to the identity matrix and the counit and the comultiplication have the same values on its
entries as on those of the generic matrix. -/
def liftBialgHom {B : Type*} [CommRing B] [Bialgebra k B] (M : Matrix n n B)
    (hM : ∀ i j, M i j ^ p ^ r = (1 : Matrix n n B) i j)
    (counit : ∀ i j, Coalgebra.counit (R := k) (M i j) = (1 : Matrix n n k) i j)
    (comul : ∀ i j, Coalgebra.comul (R := k) (M i j) = ∑ l, M i l ⊗ₜ[k] M l j) :
    GLFrobeniusKernel k n p r →ₐc[k] B :=
  .ofAlgHom (lift M (Matrix.ext hM)) (algHom_ext fun i j => by simp [counit, counit_entry])
    (algHom_ext fun i j => by simp [comul, comul_entry])

@[simp]
theorem liftBialgHom_entry {B : Type*} [CommRing B] [Bialgebra k B] (M : Matrix n n B)
    (hM : ∀ i j, M i j ^ p ^ r = (1 : Matrix n n B) i j)
    (counit : ∀ i j, Coalgebra.counit (R := k) (M i j) = (1 : Matrix n n k) i j)
    (comul : ∀ i j, Coalgebra.comul (R := k) (M i j) = ∑ l, M i l ⊗ₜ[k] M l j) (i j : n) :
    liftBialgHom M hM counit comul (entry k n p r i j) = M i j :=
  lift_entry M (Matrix.ext hM) i j

/-- A homomorphism of bialgebras is determined by the image of the generic matrix. -/
@[ext]
theorem bialgHom_ext {B : Type*} [CommRing B] [Bialgebra k B]
    {f g : GLFrobeniusKernel k n p r →ₐc[k] B}
    (h : ∀ i j, f (entry k n p r i j) = g (entry k n p r i j)) : f = g :=
  BialgHom.coe_toAlgHom_injective (algHom_ext h)

variable (k n p)

/-- The **restriction of functions** from the `r`-th Frobenius kernel of the general linear group to
the `s`-th one, for `s ≤ r`: it sends each entry of the generic matrix to the same entry.  It is the
comorphism of the inclusion of the smaller kernel.

See more: standard notion (Ciappara, Williamson, Lectures on the geometry and modular representation theory of
algebraic groups, arXiv:2004.14791, Section 3, Definition 3.4) -/
def restrict (h : s ≤ r) : GLFrobeniusKernel k n p r →ₐc[k] GLFrobeniusKernel k n p s :=
  liftBialgHom (entry k n p s)
    (fun i j => by
      rw [← Nat.add_sub_of_le h, pow_add, pow_mul, entry_pow, Matrix.one_apply, ite_pow, one_pow,
        zero_pow (pow_pos (Fact.out : p.Prime).pos _).ne'])
    counit_entry comul_entry

@[simp]
theorem restrict_entry (h : s ≤ r) (i j : n) :
    restrict k n p h (entry k n p r i j) = entry k n p s i j :=
  liftBialgHom_entry (entry k n p s) _ _ _ i j

/-- The comorphism of the **Frobenius map** from the Frobenius kernel of order `r + 1` of the
general linear group to the one of order `r`: it sends each entry of the generic matrix to its
`p`-th power.

See more: standard notion (Ciappara, Williamson, Lectures on the geometry and modular representation theory of
algebraic groups, arXiv:2004.14791) -/
def frobenius (r : ℕ) : GLFrobeniusKernel k n p r →ₐc[k] GLFrobeniusKernel k n p (r + 1) :=
  liftBialgHom ((entry k n p (r + 1)).map (· ^ p))
    (fun i j => by rw [Matrix.map_apply, ← pow_mul, ← pow_succ', entry_pow])
    (fun i j => by
      rw [Matrix.map_apply, Bialgebra.counit_pow, counit_entry, Matrix.one_apply, ite_pow, one_pow,
        zero_pow (Fact.out : p.Prime).ne_zero])
    (fun i j => by
      have h := map_sum (frobeniusPow k p 1 _)
        (fun l => entry k n p (r + 1) i l ⊗ₜ[k] entry k n p (r + 1) l j) Finset.univ
      rw [Matrix.map_apply, Bialgebra.comul_pow, comul_entry]
      exact (congrArg (_ ^ ·) (pow_one p).symm).trans (h.trans (by simp [frobeniusPow])))

@[simp]
theorem frobenius_entry (r : ℕ) (i j : n) :
    frobenius k n p r (entry k n p r i j) = entry k n p (r + 1) i j ^ p :=
  liftBialgHom_entry ((entry k n p (r + 1)).map (· ^ p)) _ _ _ i j

end Published3.GLFrobeniusKernel

end
