/-
Lusztig's algebra `f` of a Cartan datum.
-/
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Quotient.Basic
import Canon.QuantumGroup.LusztigForm
import Canon.Lemmas.QuantumGroup.LusztigForm

/-!
# Lusztig's algebra `f`

For a Cartan datum `C` on `I`, Lusztig's algebra `f` over `ℚ(q) = RatFunc ℚ` is the quotient of
the free algebra `'f` on the `θ_i` by the radical of Lusztig's bilinear form.  The parameter `q`
is Lusztig's `v⁻¹`.

## Main definitions

* `QuantumGroup.LusztigFree.formRadical C`: the radical of the form, a two-sided ideal of `'f`.
* `QuantumGroup.LusztigAlgebraB C`: the algebra `f`, with generators `LusztigAlgebraB.theta C i`.
* `QuantumGroup.LusztigAlgebraB.form C`: the induced bilinear form on `f`.
* `QuantumGroup.LusztigAlgebraB.der C i`, `derRight C i`: the maps `_i r` and `r_i` on `f`.
* `QuantumGroup.LusztigAlgebraB.bar C`: the bar involution of `f`.
* `QuantumGroup.LusztigAlgebraB.weightSpace C ν`: the weight space `f_ν`.
-/

namespace QuantumGroup

variable {I : Type*} (C : CartanDatum I)

/-- The radical of Lusztig's bilinear form on the free algebra `'f`: the set of `x` with
`(x, y) = 0` for all `y`.  It is a two-sided ideal of `'f`. -/
noncomputable def LusztigFree.formRadical : Ideal (FreeAlgebra (RatFunc ℚ) I) where
  carrier := {x | ∀ y, LusztigFree.form C x y = 0}
  add_mem' := fun ha hb y => by rw [map_add, LinearMap.add_apply, ha y, hb y, add_zero]
  zero_mem' := fun y => by rw [map_zero, LinearMap.zero_apply]
  smul_mem' := fun a _ hx => LusztigFree.form_mul_eq_zero_left C a hx

/-- The elements of the radical are orthogonal to everything. -/
theorem LusztigFree.form_eq_zero_of_mem_radical {x : FreeAlgebra (RatFunc ℚ) I}
    (hx : x ∈ LusztigFree.formRadical C) (y : FreeAlgebra (RatFunc ℚ) I) :
    LusztigFree.form C x y = 0 :=
  hx y

/-- The radical is stable under multiplication on the right. -/
theorem LusztigFree.mul_mem_radical {x : FreeAlgebra (RatFunc ℚ) I}
    (hx : x ∈ LusztigFree.formRadical C) (b : FreeAlgebra (RatFunc ℚ) I) :
    x * b ∈ LusztigFree.formRadical C :=
  LusztigFree.form_mul_eq_zero_right C b hx

/-- The radical is stable under `_i r`. -/
theorem LusztigFree.der_mem_radical (i : I) {x : FreeAlgebra (RatFunc ℚ) I}
    (hx : x ∈ LusztigFree.formRadical C) : LusztigFree.der C i x ∈ LusztigFree.formRadical C :=
  LusztigFree.form_der_eq_zero C i hx

/-- The radical is stable under `r_i`. -/
theorem LusztigFree.derRight_mem_radical (i : I) {x : FreeAlgebra (RatFunc ℚ) I}
    (hx : x ∈ LusztigFree.formRadical C) :
    LusztigFree.derRight C i x ∈ LusztigFree.formRadical C :=
  LusztigFree.form_derRight_eq_zero C i hx

/-- The radical is stable under the bar involution. -/
theorem LusztigFree.bar_mem_radical {x : FreeAlgebra (RatFunc ℚ) I}
    (hx : x ∈ LusztigFree.formRadical C) : LusztigFree.bar x ∈ LusztigFree.formRadical C :=
  LusztigFree.form_bar_eq_zero C hx

instance LusztigFree.formRadical_isTwoSided : (LusztigFree.formRadical C).IsTwoSided :=
  ⟨fun b hx => LusztigFree.mul_mem_radical C hx b⟩

noncomputable section

/-- Lusztig's algebra `f` of a Cartan datum, over `ℚ(q)`: the quotient of the free associative
algebra `'f` on generators `θ_i`, `i : I`, by the radical of Lusztig's bilinear form.

See more: khovanov-lauda-i p.37
Convention: `q` is Lusztig's `v⁻¹`; `f` is defined by the radical of the form, not by the quantum Serre relations. -/
def LusztigAlgebraB : Type _ :=
  FreeAlgebra (RatFunc ℚ) I ⧸ LusztigFree.formRadical C
deriving Ring, Algebra (RatFunc ℚ)

end

namespace LusztigAlgebraB

/-- The structure of `ℚ`-vector space of `f`, through the inclusion of `ℚ` in `ℚ(q)`. -/
noncomputable instance instModuleRat : Module ℚ (LusztigAlgebraB C) :=
  Module.compHom (LusztigAlgebraB C) (algebraMap ℚ (RatFunc ℚ))

/-- The quotient map from the free algebra `'f` onto `f`. -/
noncomputable def mk : FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] LusztigAlgebraB C :=
  Ideal.Quotient.mkₐ (RatFunc ℚ) (LusztigFree.formRadical C)

/-- The generator `θ_i` of Lusztig's algebra `f`.

See more: khovanov-lauda-i p.37 -/
noncomputable def theta (i : I) : LusztigAlgebraB C :=
  mk C (FreeAlgebra.ι (RatFunc ℚ) i)

/-- The linear map on `f` induced by a linear map on `'f` that vanishes on the radical. -/
noncomputable def liftLinear {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
    (g : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] M)
    (hg : ∀ x ∈ LusztigFree.formRadical C, g x = 0) : LusztigAlgebraB C →ₗ[RatFunc ℚ] M :=
  (Submodule.liftQ ((LusztigFree.formRadical C).restrictScalars (RatFunc ℚ)) g
      (fun x hx => hg x hx)).comp
    (Submodule.Quotient.restrictScalarsEquiv (RatFunc ℚ)
      (LusztigFree.formRadical C)).symm.toLinearMap

/-- Lusztig's symmetric bilinear form on `f`, induced by the form on the free algebra `'f`:
`(1, 1) = 1`, `(θ_i, θ_j) = δ_ij (1 - q_i²)⁻¹` with `q_i = q^(d_i)`, and
`(θ_i x, y) = (1 - q_i²)⁻¹ (x, _i r (y))`.  It is nondegenerate, since `f` is the quotient by the
radical.

See more: khovanov-lauda-i p.37
Convention: `q` is Lusztig's `v⁻¹`. -/
noncomputable def form :
    LusztigAlgebraB C →ₗ[RatFunc ℚ] LusztigAlgebraB C →ₗ[RatFunc ℚ] RatFunc ℚ :=
  liftLinear C
    (liftLinear C (LusztigFree.form C).flip
      (fun y hy => LinearMap.ext fun x => (LusztigFree.form_symm C x y).trans
        (LusztigFree.form_eq_zero_of_mem_radical C hy x))).flip
    (fun x hx => LinearMap.ext fun y => by
      induction y using Submodule.Quotient.induction_on with
      | H y => exact LusztigFree.form_eq_zero_of_mem_radical C hx y)

/-- Lusztig's linear map `_i r` on `f`, which is Kashiwara's `e_i'`: the `ℚ(q)`-linear map with
`_i r (1) = 0` and `_i r (θ_j x) = δ_ij x + q^(-i·j) θ_j _i r (x)`.

See more: standard textbooks
Convention: `q` is Lusztig's `v⁻¹`, so Lusztig's twist `v^(i·|x|)` reads `q^(-i·|x|)`. -/
noncomputable def der (i : I) : LusztigAlgebraB C →ₗ[RatFunc ℚ] LusztigAlgebraB C :=
  liftLinear C ((mk C).toLinearMap ∘ₗ LusztigFree.der C i)
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (LusztigFree.der_mem_radical C i hx))

/-- Lusztig's linear map `r_i` on `f`, the right skew derivation: the `ℚ(q)`-linear map with
`r_i (θ_j) = δ_ij` and `r_i (x y) = q^(-i·|y|) r_i (x) y + x r_i (y)` for `y` homogeneous of
weight `|y|`.  It is induced by the map `r_i` of the free algebra `'f`.

See more: standard textbooks
See more: balagovic-kolb-universal-k-matrix p.13, khovanov-lauda-i p.37
Convention: `q` is Lusztig's `v⁻¹`, as in khovanov-lauda-i p.37; Balagović–Kolb write `q` for Lusztig's `v`, so their `q^((α_i, ν))` reads `q^(-i·ν)` here; `f`, the quotient of `'f` by the radical of the form, takes the place of their `U⁺`. -/
noncomputable def derRight (i : I) : LusztigAlgebraB C →ₗ[RatFunc ℚ] LusztigAlgebraB C :=
  liftLinear C ((mk C).toLinearMap ∘ₗ LusztigFree.derRight C i)
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (LusztigFree.derRight_mem_radical C i hx))

/-- The bar involution of `f`: the ring automorphism fixing every `θ_i` and sending `q` to
`q⁻¹`; it is semilinear over the bar involution `ratFuncBar` of `ℚ(q)`.

See more: khovanov-lauda-i p.37 -/
noncomputable def bar : LusztigAlgebraB C →+* LusztigAlgebraB C :=
  Ideal.Quotient.lift (LusztigFree.formRadical C) ((mk C).toRingHom.comp LusztigFree.bar)
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (LusztigFree.bar_mem_radical C hx))

/-- The weight space `f_ν` of `f`, for `ν ∈ ℕ[I]`: the `ℚ(q)`-span of the monomials
`θ_{i₁} ⋯ θ_{iₙ}` with `i₁ + ⋯ + iₙ = ν`.

See more: khovanov-lauda-i p.37 -/
noncomputable def weightSpace (ν : I →₀ ℕ) : Submodule (RatFunc ℚ) (LusztigAlgebraB C) :=
  Submodule.span (RatFunc ℚ) {x | ∃ w : List I, LusztigFree.weight w = ν ∧
    x = mk C (LusztigFree.word w)}

end LusztigAlgebraB

end QuantumGroup
