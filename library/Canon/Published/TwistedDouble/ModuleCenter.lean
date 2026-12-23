/-
Objects of the Drinfeld centre of twisted graded vector spaces from modules over the twisted quantum
double.
-/
import Canon.Lemmas.Links.TwistedDouble.Exchange
import Canon.RingTheory.HopfAlgebra.YetterDrinfeld.DoubleRep

/-!
# Central objects from modules over the twisted quantum double

Every module `M` over the twisted quantum double `D^ω(G)` of a finite group gives an object of the
Drinfeld centre of `Vec_G^ω`: the dual space of `M` with the half-braiding
`f ⊗ u ↦ u ⊗ (m ↦ f (x m))` for `u` of degree `x`. As objects of the matrix model of `Vec_G^ω` come
with a homogeneous basis, `M` comes with a basis `b` whose vector `b i` has degree `d i`, and the
dual space has the dual basis.

* `Published.TwistedDouble.moduleExchange`: the isomorphism that exchanges this object with another
  object of `Vec_G^ω`.
* `Published.TwistedDouble.moduleHalfBraiding`: the half-braiding formed by these isomorphisms.
-/

universe u v

open CategoryTheory MonoidalCategory TensorCat groupCohomology Module

noncomputable section

namespace Published.TwistedDouble

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
  {ω : mulCocycles₃ G kˣ} {hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c}
  {M : TwistedQuantumDouble.Rep (onTriples ω) hω}
  {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι k M) (d : ι → G)

/-- The matrix by which `g`, the sum of all basis elements `e (h, g)` of `D^ω(G)`, acts on a module
with a homogeneous basis `b` of degrees `d`: the entry at `(i, j)` is the coefficient of `b i` in
`g (b j)`. -/
def moduleMat (g : G) : Matrix ι ι k :=
  Matrix.of fun i j => b.repr (M.op (d i) g (b j)) i

variable {b d} (hb : ∀ i, M.proj (d i) (b i) = b i)

include hb in
/-- The coordinates of the component of degree `a` of a vector. -/
theorem repr_proj (a : G) (v : M) (i : ι) :
    b.repr (M.proj a v) i = if d i = a then b.repr v i else 0 := by
  rw [← b.sum_repr v]
  simp only [map_sum, map_smul, TwistedQuantumDouble.RepObj.proj_of_mem (hb _),
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, b.repr_self]
  split_ifs with hi
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · rw [hj, if_pos hi.symm, b.repr_self]
    · split_ifs
      · rw [b.repr_self]
      · rw [map_zero, Finsupp.zero_apply, Finsupp.single_eq_of_ne (Ne.symm hj)]
  · refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hj
    · rw [b.repr_self, Finsupp.single_eq_of_ne, mul_zero]
      rintro rfl
      exact hi hj.symm
    · rw [map_zero, Finsupp.zero_apply, mul_zero]

include hb in
/-- The coordinates of the result of a basis element of `D^ω(G)`. -/
theorem repr_op (a g : G) (v : M) (i : ι) :
    b.repr (M.op a g v) i = if d i = a then b.repr (M.op (d i) g v) i else 0 := by
  rw [← TwistedQuantumDouble.RepObj.proj_op, repr_proj hb]
  split_ifs with h
  · rw [h]
  · rfl

omit [DecidableEq ι] in
/-- The product of a matrix with the coordinates of a vector. -/
theorem sum_moduleMat (g : G) (v : M) (i : ι) :
    ∑ j, moduleMat b d g i j * b.repr v j = b.repr (M.op (d i) g v) i := by
  conv_rhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [Fintype ι] [DecidableEq ι] in
include hb in
/-- The matrix of `g` sends vectors of degree `h` to vectors of degree `g * h * g⁻¹`. -/
theorem moduleMat_eq_zero {g : G} {i j : ι} (h : d i * g ≠ g * d j) : moduleMat b d g i j = 0 := by
  rw [moduleMat, Matrix.of_apply, TwistedQuantumDouble.RepObj.op_eq_zero (hb j) fun e => h ?_,
    map_zero, Finsupp.zero_apply]
  rw [e, inv_mul_cancel_right]

include hb in
/-- The matrices of `g`, `h` and `g * h`. -/
theorem theta_mul_moduleMat (g h : G) (i l : ι) :
    (TwistedQuantumDouble.theta (onTriples ω) (d i) g h : k) *
      moduleMat b d (g * h) i l = ∑ j, moduleMat b d g i j * moduleMat b d h j l := by
  have e : ∀ j, moduleMat b d h j l = b.repr (M.op (h * d l * h⁻¹) h (b l)) j := fun j => by
    rw [repr_op hb]
    split_ifs with hj
    · rfl
    · exact moduleMat_eq_zero hb fun e => hj (by rw [← e, mul_inv_cancel_right])
  simp only [e]
  rw [sum_moduleMat, TwistedQuantumDouble.RepObj.op_op]
  split_ifs with hi
  · rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    rfl
  · rw [map_zero, Finsupp.zero_apply, moduleMat_eq_zero hb fun e => hi ?_, mul_zero]
    rw [eq_mul_inv_iff_mul_eq, ← mul_assoc, ← mul_assoc, eq_mul_inv_iff_mul_eq, mul_assoc, e]

include hb in
/-- The identity of the group acts as the identity. -/
theorem moduleMat_one : moduleMat b d 1 = 1 := by
  ext i j
  have h := repr_proj hb (d i) (b j) i
  rw [if_pos rfl, b.repr_self] at h
  exact h.trans (by rw [Finsupp.single_apply, Matrix.one_apply]; simp only [eq_comm])

variable (b d) in
/-- The inverse of the matrix of `g`. -/
def moduleMatInv (g : G) : Matrix ι ι k :=
  Matrix.of fun i j => moduleMat b d g⁻¹ i j *
    (((TwistedQuantumDouble.theta (onTriples ω) (d j) g g⁻¹)⁻¹ : kˣ) : k)

omit [Fintype ι] [DecidableEq ι] in
include hb in
/-- The inverse matrix of `g` sends vectors of degree `h` to vectors of degree `g⁻¹ * h * g`. -/
theorem moduleMatInv_eq_zero {g : G} {i j : ι} (h : g * d i ≠ d j * g) :
    moduleMatInv b d g i j = 0 := by
  rw [moduleMatInv, Matrix.of_apply, moduleMat_eq_zero hb fun e => h ?_, zero_mul]
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq] at e
  exact e

include hb in
/-- The matrix of `g` is invertible. -/
theorem moduleMat_mul_moduleMatInv (g : G) : moduleMat b d g * moduleMatInv b d g = 1 := by
  ext i l
  rw [Matrix.mul_apply]
  simp only [moduleMatInv, Matrix.of_apply, ← mul_assoc]
  rw [← Finset.sum_mul, ← theta_mul_moduleMat hb, mul_inv_cancel, moduleMat_one hb]
  by_cases h : i = l
  · rw [h, Matrix.one_apply_eq, mul_one, Units.mul_inv]
  · rw [Matrix.one_apply_ne h, mul_zero, zero_mul]

/-- The *exchange isomorphism* `X ⊗ U ≅ U ⊗ X` in `Vec_G^ω` of the dual space `X` of a module over
the twisted quantum double `D^ω(G)` with an object `U`. The module has a basis `b` of vectors of
degrees `d`, and `X` has the dual basis with the same degrees. A function `f` on the module is
exchanged with a vector `u` of degree `x` by `f ⊗ u ↦ u ⊗ (m ↦ f (x m))`.

See more: naidu-nikshych-lagrangian-subcategories-braided p.2 -/
def moduleExchange (U : VecG k ω) :
    VecG.Obj.of k ω ι d ⊗ U ≅ U ⊗ VecG.Obj.of k ω ι d :=
  exchangeIso (X := VecG.Obj.of k ω ι d) (fun _ _ _ => moduleMat_eq_zero hb)
    (fun _ _ _ => moduleMatInv_eq_zero hb) (moduleMat_mul_moduleMatInv hb) U

/-- The *half-braiding of a module* over the twisted quantum double `D^ω(G)`. It makes the dual
space of the module an object of the Drinfeld centre of `Vec_G^ω`. The module has a basis `b` of
vectors of degrees `d`, and its dual space has the dual basis with the same degrees; functions on
the module are exchanged with vectors of degree `x` by means of the action of `x`.

See more: naidu-nikshych-lagrangian-subcategories-braided p.2
Convention: the dual space, and not the module itself, is an object of the centre of `Vec_G^ω`, because of the formulas of `TwistedQuantumDouble.Rep`, by which the associator of modules carries `ω⁻¹`; the dual of this object is the one that the braided equivalence `centerRepFunctor` sends to the module. -/
def moduleHalfBraiding : HalfBraiding (VecG.Obj.of k ω ι d) :=
  halfBraidingOfExchange (fun _ _ _ => moduleMat_eq_zero hb)
    (fun _ _ _ => moduleMatInv_eq_zero hb) (moduleMat_mul_moduleMatInv hb)
    (mul_of_theta (fun _ _ _ => moduleMat_eq_zero hb) (theta_mul_moduleMat hb))

end Published.TwistedDouble
