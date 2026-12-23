/-
Linking forms of integral matrices, discriminant forms of lattices and their Gauss sums.
-/
import Canon.Algebra.QuadraticForm.GaussSum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Quotient.Bilinear

/-!
# Linking forms and discriminant forms

A symmetric integral matrix `M` with non-zero determinant has the finite cokernel `ℤⁿ / M ℤⁿ`, on
which it defines the linking form `(a, b) ↦ aᵀ M⁻¹ b` with values in `ℚ/ℤ`.  If `M` is the linking
matrix of a framed link then this is the linking form of the first homology group of the
three-manifold given by surgery on the link.  A quadratic function on a rational vector space that
is integral on a lattice `L` descends in the same way to a quadratic function on the quotient
`L* / L` of the dual lattice: the discriminant form of `L`.

Gauss sums add up the numbers `exp (2πi x)`, where `x ∈ ℚ/ℤ` is a value of such a form.

## Main definitions

* `Published2.DiscriminantForm.linkingForm`: the linking form of a symmetric integral matrix.
* `Published2.DiscriminantForm.linkingWeight`: the numbers `exp (2πi yᵀ M⁻¹ y)`.
* `Published2.DiscriminantForm.dualLattice`: the dual lattice of a lattice.
* `Published2.DiscriminantForm.discriminantForm`: the discriminant form of a lattice.
* `Published2.DiscriminantForm.gaussSum`: the Gauss sum of the discriminant form.
-/

namespace Published2.DiscriminantForm

open Matrix

/-- The complex number `exp (2πi x)` of a class `x` in `ℚ/ℤ`. -/
noncomputable def exp (x : AddCircle (1 : ℚ)) : ℂ :=
  AddCircle.toCircle (T := 1) (QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℚ))
    (AddSubgroup.zmultiples (1 : ℝ)) (Rat.castHom ℝ).toAddMonoidHom
    (AddSubgroup.zmultiples_le_of_mem (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩)) x)

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The bilinear form `(a, b) ↦ aᵀ M⁻¹ b` on integral vectors, with values in `ℚ/ℤ`. -/
noncomputable def inverseForm (M : Matrix n n ℤ) :
    (n → ℤ) →ₗ[ℤ] (n → ℤ) →ₗ[ℤ] AddCircle (1 : ℚ) :=
  LinearMap.mk₂ ℤ
    (fun a b => (((Int.cast ∘ a) ⬝ᵥ (M.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ (Int.cast ∘ b) : ℚ) :
      AddCircle (1 : ℚ)))
    (fun a a' b => by
      rw [← AddCircle.coe_add, ← add_dotProduct]
      congr 2
      funext i
      simp)
    (fun c a b => by
      rw [← AddCircle.coe_zsmul, ← smul_dotProduct]
      congr 2
      funext i
      simp)
    (fun a b b' => by
      rw [← AddCircle.coe_add, ← dotProduct_add, ← mulVec_add]
      congr 3
      funext i
      simp)
    (fun c a b => by
      rw [← AddCircle.coe_zsmul, ← dotProduct_smul, ← mulVec_smul]
      congr 3
      funext i
      simp)

theorem inverseForm_apply (M : Matrix n n ℤ) (a b : n → ℤ) :
    inverseForm M a b =
      (((Int.cast ∘ a) ⬝ᵥ (M.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ (Int.cast ∘ b) : ℚ) :
        AddCircle (1 : ℚ)) := rfl

/-- The form of a symmetric matrix is symmetric. -/
theorem inverseForm_comm {M : Matrix n n ℤ} (hM : M.IsSymm) (a b : n → ℤ) :
    inverseForm M a b = inverseForm M b a := by
  have h : ((M.map (Int.cast : ℤ → ℚ))⁻¹)ᵀ = (M.map (Int.cast : ℤ → ℚ))⁻¹ := by
    rw [transpose_nonsing_inv, ← transpose_map, hM.eq]
  rw [inverseForm_apply, inverseForm_apply, dotProduct_comm, dotProduct_mulVec, ← h,
    vecMul_transpose, h]

/-- The form of a matrix with non-zero determinant vanishes when the second vector is in the image
of the matrix. -/
theorem inverseForm_mulVec {M : Matrix n n ℤ} (hdet : M.det ≠ 0) (a b : n → ℤ) :
    inverseForm M a (M *ᵥ b) = 0 := by
  have hM : IsUnit (M.map (Int.cast : ℤ → ℚ)).det := by
    rw [show (M.map (Int.cast : ℤ → ℚ)).det = (M.det : ℚ) from
      (RingHom.map_det (Int.castRingHom ℚ) M).symm, isUnit_iff_ne_zero]
    exact Int.cast_ne_zero.2 hdet
  have h : (Int.cast ∘ (M *ᵥ b) : n → ℚ) = M.map (Int.cast : ℤ → ℚ) *ᵥ (Int.cast ∘ b) :=
    funext (RingHom.map_mulVec (Int.castRingHom ℚ) M b)
  have h' : (Int.cast ∘ a : n → ℚ) ⬝ᵥ (Int.cast ∘ b) = ((a ⬝ᵥ b : ℤ) : ℚ) :=
    (RingHom.map_dotProduct (Int.castRingHom ℚ) a b).symm
  rw [inverseForm_apply, h, mulVec_mulVec, nonsing_inv_mul _ hM, one_mulVec, h',
    AddCircle.coe_eq_zero_iff]
  exact ⟨a ⬝ᵥ b, by simp⟩

/-- The linking form of a symmetric integral matrix `M` with non-zero determinant: the bilinear
form on the cokernel `ℤⁿ / M ℤⁿ` with values in `ℚ/ℤ` that is `aᵀ M⁻¹ b` modulo `ℤ` on the classes
of `a` and `b`.

See more: gppv-bps-spectra-3 p.41
Convention: `M` is any symmetric integral matrix with non-zero determinant, the source's case being the linking matrix of a plumbing tree whose manifold is a rational homology sphere. -/
noncomputable def linkingForm (M : Matrix n n ℤ) (hM : M.IsSymm) (hdet : M.det ≠ 0) :
    ((n → ℤ) ⧸ LinearMap.range M.mulVecLin) →ₗ[ℤ]
      ((n → ℤ) ⧸ LinearMap.range M.mulVecLin) →ₗ[ℤ] AddCircle (1 : ℚ) :=
  (inverseForm M).liftQ₂ _ _
    (by
      rintro _ ⟨a, rfl⟩
      exact LinearMap.ext fun b => (inverseForm_comm hM _ b).trans (inverseForm_mulVec hdet b a))
    (by
      rintro _ ⟨b, rfl⟩
      exact LinearMap.ext fun a => inverseForm_mulVec hdet a b)

/-- The exponential of the linking form of a symmetric integral matrix `M` with non-zero
determinant: the complex number `exp (2πi yᵀ M⁻¹ y)` of a class `y` in the discriminant group
`ℤⁿ / M ℤⁿ`.

See more: fsv-bicategories-boundary-conditions p.24
Convention: the lattice is `ℤⁿ` with the bilinear form `K` of matrix `M`; linear forms on it are integral vectors `y`, and `K (y, y)` is `yᵀ M⁻¹ y`, the form transported to the dual space by `K` itself; the form need not be even. -/
noncomputable def linkingWeight (M : Matrix n n ℤ) (hM : M.IsSymm) (hdet : M.det ≠ 0)
    (y : (n → ℤ) ⧸ LinearMap.range M.mulVecLin) : ℂ :=
  exp (linkingForm M hM hdet y y)

end Matrix

section Lattice

variable {V : Type*} [AddCommGroup V]

theorem polar_add_left (q : QuadraticFunction V ℚ) (x y z : V) :
    QuadraticMap.polar q (x + y) z = QuadraticMap.polar q x z + QuadraticMap.polar q y z :=
  q.polar_add_left x y z

/-- The dual lattice `L*` of a lattice `L` for a rational quadratic function `q`: the vectors `x`
such that `B (x, y) = q (x + y) - q x - q y` is an integer for every `y` in `L`.

See more: hopkins-singer-quadratic-functions p.70
Convention: `q` is a quadratic function on any abelian group `V` and `L` any subgroup, the source's case being a lattice in a rational vector space of finite dimension. -/
def dualLattice (q : QuadraticFunction V ℚ) (L : AddSubgroup V) : AddSubgroup V where
  carrier := {x | ∀ y ∈ L, ∃ m : ℤ, QuadraticMap.polar q x y = m}
  zero_mem' y _ := ⟨0, by
    have h := polar_add_left q 0 0 y
    rw [add_zero] at h
    rw [Int.cast_zero]
    exact left_eq_add.1 h⟩
  add_mem' {x x'} hx hx' y hy := by
    obtain ⟨m, hm⟩ := hx y hy
    obtain ⟨m', hm'⟩ := hx' y hy
    exact ⟨m + m', by rw [polar_add_left, hm, hm', Int.cast_add]⟩
  neg_mem' {x} hx y hy := by
    obtain ⟨m, hm⟩ := hx y hy
    have h := polar_add_left q (-x) x y
    have h0 := polar_add_left q 0 0 y
    rw [add_zero] at h0
    rw [neg_add_cancel, left_eq_add.1 h0, hm] at h
    exact ⟨-m, by rw [Int.cast_neg]; exact eq_neg_of_add_eq_zero_left h.symm⟩

/-- The discriminant form of a lattice `L` on which the rational quadratic function `q` takes
integral values: the quadratic function on the quotient `L* / L` of the dual lattice with values in
`ℚ/ℤ` that is `q x` modulo `ℤ` on the class of `x`.

See more: hopkins-singer-quadratic-functions p.70
Convention: `q` is a quadratic function on any abelian group `V` and `L` any subgroup on which it is integral, the source's case being a lattice in a rational vector space of finite dimension; the quotient is the one by the subgroup of the elements of `L*` that lie in `L`, which are those of `L`. -/
def discriminantForm (q : QuadraticFunction V ℚ) (L : AddSubgroup V)
    (hL : ∀ x ∈ L, ∃ m : ℤ, q x = m) :
    QuadraticFunction (dualLattice q L ⧸ L.addSubgroupOf (dualLattice q L))
      (AddCircle (1 : ℚ)) where
  toFun := Quotient.lift (fun x => ((q x.1 : ℚ) : AddCircle (1 : ℚ))) fun x x' h => by
    have hl : -x.1 + x'.1 ∈ L :=
      AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.leftRel_apply.1 h)
    obtain ⟨m, hm⟩ := hL _ hl
    obtain ⟨m', hm'⟩ := x.2 _ hl
    rw [QuadraticMap.polar, add_neg_cancel_left, hm] at hm'
    refine (QuotientAddGroup.eq_iff_sub_mem.2 ?_).symm
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨m' + m, by
      rw [zsmul_one, Int.cast_add, ← hm', sub_add_cancel]⟩
  polar_add_left x y z := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact congrArg (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)))
      (q.polar_add_left x.1 y.1 z.1)

/-- The **Gauss sum** of the discriminant form of a lattice `L`: the sum of the numbers
`exp (-2πi q x)` over the classes `x` in `L* / L`, divided by the square root of the number of
classes.

See more: hopkins-singer-quadratic-functions p.70
Convention: `q` is a quadratic function on any abelian group `V` and `L` any subgroup on which it is integral and for which `L* / L` is finite, the source's case being a lattice in a rational vector space of finite dimension. -/
noncomputable def gaussSum (q : QuadraticFunction V ℚ) (L : AddSubgroup V)
    (hL : ∀ x ∈ L, ∃ m : ℤ, q x = m)
    [Fintype (dualLattice q L ⧸ L.addSubgroupOf (dualLattice q L))] : ℂ :=
  (∑ x, exp (-discriminantForm q L hL x)) /
    √(Fintype.card (dualLattice q L ⧸ L.addSubgroupOf (dualLattice q L)))

end Lattice

end Published2.DiscriminantForm
