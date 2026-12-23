import Canon.Lemmas.Subfactor.PimsnerPopa
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Matrices over a factor as matrices over a subfactor

Let `E` be a conditional expectation of the von Neumann algebra `M` onto `N` and let `b` be a
finite family in `M` with `x = ∑ j, b j * E (star (b j) * x)` for every `x` in `M`. For factors of
type II₁ of finite index and the expectation that preserves the trace, `b` is a Pimsner–Popa basis
of `M` over `N`. The coordinates `E (star (b j) * x)` identify `M` with a direct summand of a free
right `N`-module of finite rank, and left multiplication by an element `a` of `M` becomes the
matrix over `N` with the entries `E (star (b j) * a * b l)`. In the same way a matrix over `M`,
which acts on the columns over `M`, becomes a larger matrix over `N`.

## Main definition

* `Published.Subfactor.basisMatrix`: the `*`-homomorphism from the matrices over `M` to the
  matrices over `N`.
-/

open Subfactor

namespace Published.Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {ι : Type*} [Fintype ι]
  {b : ι → H →L[ℂ] H}

/-- The coefficients of elements of `M` in a quasi-basis multiply like matrix entries. -/
theorem sum_expectation_mul_expectation (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) :
    ∑ j, E (x * b j) * E (star (b j) * y) = E (x * y) := by
  calc ∑ j, E (x * b j) * E (star (b j) * y)
      = ∑ j, E (x * (b j * E (star (b j) * y))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, hE.map_mul_right (mul_mem hx (hb.mem j))
          (hE.map_mem (mul_mem (star_mem (hb.mem j)) hy))]
    _ = E (x * y) := by
        rw [← hE.map_sum _ fun j _ => mul_mem hx (mul_mem (hb.mem j)
          (hE.map_mem' (mul_mem (star_mem (hb.mem j)) hy))), ← Finset.mul_sum, hb.expansion hy]

/-- The linear map `x ↦ E (star (b j) * x * b l)` of `M` into `N`. -/
noncomputable def basisEntry (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b) (j l : ι) :
    M.toStarSubalgebra →ₗ[ℂ] N.toStarSubalgebra where
  toFun x := ⟨E (star (b j) * x * b l),
    hE.map_mem (mul_mem (mul_mem (star_mem (hb.mem j)) x.2) (hb.mem l))⟩
  map_add' x y := Subtype.ext <| by
    change E (star (b j) * ((x : H →L[ℂ] H) + y) * b l) = _
    rw [mul_add, add_mul, hE.map_add (mul_mem (mul_mem (star_mem (hb.mem j)) x.2) (hb.mem l))
      (mul_mem (mul_mem (star_mem (hb.mem j)) y.2) (hb.mem l))]
    rfl
  map_smul' c x := Subtype.ext <| by
    change E (star (b j) * (c • (x : H →L[ℂ] H)) * b l) = _
    rw [mul_smul_comm, smul_mul_assoc,
      hE.map_smul c (mul_mem (mul_mem (star_mem (hb.mem j)) x.2) (hb.mem l))]
    rfl

/-- The entries of a product are sums of products of entries. -/
theorem sum_basisEntry_mul (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b) (j l : ι)
    (x y : M.toStarSubalgebra) :
    ∑ r, basisEntry hE hb j r x * basisEntry hE hb r l y = basisEntry hE hb j l (x * y) := by
  refine Subtype.ext ?_
  rw [AddSubmonoidClass.coe_finsetSum]
  change ∑ r, E (star (b j) * x * b r) * E (star (b r) * y * b l) = E (star (b j) * (x * y) * b l)
  have h := sum_expectation_mul_expectation hE hb (mul_mem (star_mem (hb.mem j)) x.2)
    (mul_mem y.2 (hb.mem l))
  simpa only [mul_assoc] using h

/-- The entries of an adjoint. -/
theorem basisEntry_star (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b) (j l : ι)
    (x : M.toStarSubalgebra) : basisEntry hE hb j l (star x) = star (basisEntry hE hb l j x) := by
  refine Subtype.ext ?_
  change E (star (b j) * star (x : H →L[ℂ] H) * b l) = star (E (star (b l) * x * b j))
  rw [← hE.map_star (mul_mem (mul_mem (star_mem (hb.mem l)) x.2) (hb.mem j)), star_mul, star_mul,
    star_star, mul_assoc]

/-- Let `E` be a conditional expectation of `M` onto `N` and `b` a finite basis of `M` over `N`
for `E`, such as a Pimsner–Popa basis of a factor `M` of type II₁ over a subfactor `N` of finite
index. A `κ × κ` matrix `T` over `M` is sent to the `(κ × ι) × (κ × ι)` matrix over `N` with the
entry `E (star (b j) * T i i' * b l)` in row `(i, j)` and column `(i', l)`: the matrix of left
multiplication by `T` in the basis. This map is a `*`-homomorphism, which need not be unital: the
image of `1` is a projection. For a one-element type `κ` it is the `*`-homomorphism of `M` itself
into the matrices over `N`.

See more: standard notion (M. Pimsner, S. Popa, Entropy and index for subfactors)
Convention: `M` is a right module over `N` and `b` satisfies `x = ∑ j, b j * E (star (b j) * x)` on `M`; the algebras need not be factors and `E` need not preserve a trace. -/
noncomputable def basisMatrix (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    (κ : Type*) [Fintype κ] :
    Matrix κ κ M.toStarSubalgebra →⋆ₙₐ[ℂ] Matrix (κ × ι) (κ × ι) N.toStarSubalgebra where
  toFun T := .of fun p q => basisEntry hE hb p.2 q.2 (T p.1 q.1)
  map_smul' _ _ := Matrix.ext fun _ _ => (basisEntry hE hb _ _).map_smul _ _
  map_zero' := Matrix.ext fun _ _ => (basisEntry hE hb _ _).map_zero
  map_add' _ _ := Matrix.ext fun _ _ => (basisEntry hE hb _ _).map_add _ _
  map_mul' S T := Matrix.ext fun p q => by
    simp only [Matrix.of_apply, Matrix.mul_apply, map_sum, Fintype.sum_prod_type,
      sum_basisEntry_mul]
  map_star' _ := Matrix.ext fun _ _ => basisEntry_star hE hb _ _ _

end Published.Subfactor
