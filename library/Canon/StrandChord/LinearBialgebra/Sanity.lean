/-
Tests for the bialgebra of linear chord diagrams.
-/
import Canon.StrandChord.LinearBialgebra
import Canon.Lemmas.StrandChord.ColourWeight
import Canon.Lemmas.StrandChord.OneStrand

/-!
# Tests for the bialgebra of linear chord diagrams

Below, `θ` is the line with a single chord, `N` the line with two nested chords and `X` the line
with two crossed chords.

* The product of two diagrams is the concatenation in the order of the factors, the coproduct
  and counit are given on diagrams, and the bialgebra is graded, commutative and cocommutative.
* Values on `θ`, `θ²`, `N` and `X`; the class of `N` equals `θ²` by a four-term relation, while
  `θ²` and `X` are linearly independent over the rationals, so `X - θ²` is a nonzero primitive.
* `θ²` and `X` are not primitive and `θ` is not group-like.
-/

namespace StrandChord.LinearBialgebraSanity

open StrandChord ChordAlgebra Diagram TensorProduct MulOpposite

section General

variable (R : Type*) [CommRing R]

/-- Property. The product follows the line: the end points of the first factor `D` keep their
places, those of the second factor `E` are moved above all of them, and the class of this
diagram is the product of the classes, in that order. -/
theorem op_of_mul_op_of (D E : Diagram (Fin 1)) :
    op (of R (Fin 1) D) * op (of R (Fin 1) E) = op (of R (Fin 1) (E * D)) ∧
      (E * D).chords =
        D.chords ∪ E.chords.image (Sym2.map fun x => (x.1, x.2 + D.count x.1)) :=
  ⟨by rw [← op_mul, ← map_mul], chords_mul E D⟩

/-- Property. The coproduct of a diagram runs over the sets of its chords, each set on the left
and the other chords on the right. -/
theorem comul_op_of (D : Diagram (Fin 1)) :
    (linearChordBialgebra R).comul (op (of R (Fin 1) D)) =
      ∑ J ∈ D.chords.powerset,
        op (of R (Fin 1) (ofRaw J)) ⊗ₜ[R] op (of R (Fin 1) (ofRaw (D.chords \ J))) := by
  show TensorProduct.map _ _ (ChordAlgebra.comul R (Fin 1) (of R (Fin 1) D)) = _
  rw [comul_of, map_sum]
  rfl

/-- Property. The counit is `1` on the diagram with no chord and `0` on all others. -/
theorem counit_op_of (D : Diagram (Fin 1)) :
    (linearChordBialgebra R).counit (op (of R (Fin 1) D)) = if D = 1 then 1 else 0 := by
  show ChordAlgebra.counit R (Fin 1) (of R (Fin 1) D) = _
  rw [counit_of]
  refine if_congr ⟨eq_one_of_degree_eq_zero, fun h => ?_⟩ rfl rfl
  rw [h, degree_one]

/-- Property. The underlying coalgebra is the opposite of the coalgebra of chord diagrams on one
strand. -/
theorem comul_eq_mulOpposite :
    (linearChordBialgebra R).comul =
        Coalgebra.comul (R := R) (A := (ChordAlgebra R (Fin 1))ᵐᵒᵖ) ∧
      (linearChordBialgebra R).counit =
        Coalgebra.counit (R := R) (A := (ChordAlgebra R (Fin 1))ᵐᵒᵖ) :=
  ⟨rfl, rfl⟩

/-- Property. The product does not depend on the order of the factors, and the coproduct is
invariant under exchanging the tensor factors of a diagram. -/
theorem mul_comm_and_comul_comm (x y : (ChordAlgebra R (Fin 1))ᵐᵒᵖ) (D : Diagram (Fin 1)) :
    x * y = y * x ∧
      TensorProduct.comm R (ChordAlgebra R (Fin 1))ᵐᵒᵖ (ChordAlgebra R (Fin 1))ᵐᵒᵖ
          ((linearChordBialgebra R).comul (op (of R (Fin 1) D))) =
        (linearChordBialgebra R).comul (op (of R (Fin 1) D)) := by
  refine ⟨unop_injective (mul_comm_of_unique R y.unop x.unop), ?_⟩
  rw [comul_op_of, map_sum]
  refine Finset.sum_bij' (fun J _ => D.chords \ J) (fun J _ => D.chords \ J)
    (fun J _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun J _ => Finset.mem_powerset.mpr Finset.sdiff_subset) ?_ ?_ ?_
  · intro J hJ; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ)
  · intro J hJ; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ)
  · intro J hJ
    rw [TensorProduct.comm_tmul, Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hJ)]

/-- Property. The classes of the linear diagrams span, and the parts by number of chords form a
direct sum. -/
theorem span_and_isInternal :
    Submodule.span R (Set.range fun D => op (of R (Fin 1) D)) = ⊤ ∧
      DirectSum.IsInternal (degreePart R (Fin 1)) := by
  refine ⟨?_, isInternal_degreePart R (Fin 1)⟩
  rw [show (fun D => op (of R (Fin 1) D)) =
      (opLinearEquiv R).toLinearMap ∘ of R (Fin 1) from rfl, Set.range_comp,
    Submodule.span_image, span_range_of, Submodule.map_top, LinearEquiv.range]

/-- Property. The coproduct respects products and the unit. -/
theorem comul_mul_and_one (x y : (ChordAlgebra R (Fin 1))ᵐᵒᵖ) :
    (linearChordBialgebra R).comul (x * y) =
        (linearChordBialgebra R).comul x * (linearChordBialgebra R).comul y ∧
      (linearChordBialgebra R).comul 1 = 1 := by
  let := linearChordBialgebra R
  exact ⟨Bialgebra.comul_mul x y, Bialgebra.comul_one⟩

/-- Value. `θ` is primitive. -/
theorem comul_theta :
    linearChordBialgebra.comul R (op (of R (Fin 1) (chord 0 0))) =
      op (of R (Fin 1) (chord 0 0)) ⊗ₜ[R] 1 + 1 ⊗ₜ[R] op (of R (Fin 1) (chord 0 0)) := by
  show TensorProduct.map _ _ (ChordAlgebra.comul R (Fin 1) (of R (Fin 1) (chord 0 0))) = _
  rw [comul_of_chord, map_add]
  rfl

/-- Value. The coproduct of `θ²` has the middle term `2 θ ⊗ θ`. -/
theorem comul_theta_sq :
    (linearChordBialgebra R).comul
        (op (of R (Fin 1) (chord 0 0)) * op (of R (Fin 1) (chord 0 0))) =
      (op (of R (Fin 1) (chord 0 0)) * op (of R (Fin 1) (chord 0 0))) ⊗ₜ[R] 1 +
          2 • (op (of R (Fin 1) (chord 0 0)) ⊗ₜ[R] op (of R (Fin 1) (chord 0 0))) +
        1 ⊗ₜ[R] (op (of R (Fin 1) (chord 0 0)) * op (of R (Fin 1) (chord 0 0))) := by
  rw [(comul_mul_and_one R _ _).1,
    show (linearChordBialgebra R).comul (op (of R (Fin 1) (chord 0 0))) = _ from comul_theta R,
    add_mul, mul_add, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, two_nsmul]
  simp only [mul_one, one_mul]
  abel

/-- Value. The four-term relation of the chord of `θ` with a chord from the start of the line
makes the class of `N` equal to `θ²`. -/
theorem op_of_nested :
    op (of R (Fin 1) (ofRaw {s((0, 0), (0, 3)), s((0, 1), (0, 2))})) =
      op (of R (Fin 1) (chord 0 0)) * op (of R (Fin 1) (chord 0 0)) := by
  have h := of_fourTerm R (D := chord (0 : Fin 1) 0) (p := (0, 0)) (q := (0, 1)) (by decide)
    (0, 0)
  rw [show (chord (0 : Fin 1) 0).fourTerm (0, 0) (0, 1) (0, 0) 0 = chord 0 0 * chord 0 0 by
      decide,
    show (chord (0 : Fin 1) 0).fourTerm (0, 0) (0, 1) (0, 0) 1 =
      ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))} by decide,
    show (chord (0 : Fin 1) 0).fourTerm (0, 0) (0, 1) (0, 0) 2 =
      ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))} by decide,
    show (chord (0 : Fin 1) 0).fourTerm (0, 0) (0, 1) (0, 0) 3 =
      ofRaw {s((0, 0), (0, 3)), s((0, 1), (0, 2))} by decide, add_comm, map_mul] at h
  exact congrArg op (add_left_cancel h).symm

end General

/-- The linear form on a tensor square that is `1` on the tensor of any two diagrams. -/
noncomputable def totalWeight :
    (ChordAlgebra ℚ (Fin 1))ᵐᵒᵖ ⊗[ℚ] (ChordAlgebra ℚ (Fin 1))ᵐᵒᵖ →ₗ[ℚ] ℚ :=
  TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂
    ((augmentation ℚ (Fin 1)).toLinearMap ∘ₗ (opLinearEquiv ℚ).symm.toLinearMap)
    ((augmentation ℚ (Fin 1)).toLinearMap ∘ₗ (opLinearEquiv ℚ).symm.toLinearMap))

/-- The weight of a tensor of two diagrams. -/
theorem totalWeight_tmul (D E : Diagram (Fin 1)) :
    totalWeight (op (of ℚ (Fin 1) D) ⊗ₜ[ℚ] op (of ℚ (Fin 1) E)) = 1 := by
  show augmentation ℚ (Fin 1) (of ℚ (Fin 1) D) * augmentation ℚ (Fin 1) (of ℚ (Fin 1) E) = 1
  rw [augmentation_of, augmentation_of, one_mul]

/-- Value. Over the rationals too, `θ` goes to `θ ⊗ 1 + 1 ⊗ θ`, a sum of two terms. -/
theorem comul_theta_rat :
    linearChordBialgebra.comul ℚ (op (of ℚ (Fin 1) (chord 0 0))) =
      op (of ℚ (Fin 1) (chord 0 0)) ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] op (of ℚ (Fin 1) (chord 0 0)) :=
  comul_theta ℚ

/-- Example. The coproduct of `X` has the middle term `2 θ ⊗ θ`, one for each chord. -/
theorem comul_crossing :
    linearChordBialgebra.comul ℚ
        (op (of ℚ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}))) =
      op (of ℚ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))})) ⊗ₜ[ℚ] 1 +
          2 • (op (of ℚ (Fin 1) (chord 0 0)) ⊗ₜ[ℚ] op (of ℚ (Fin 1) (chord 0 0))) +
        1 ⊗ₜ[ℚ] op (of ℚ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))})) := by
  show (linearChordBialgebra ℚ).comul _ = _
  rw [comul_op_of,
    show (ofRaw ({s((0, 0), (0, 2)), s((0, 1), (0, 3))} : Finset (Sym2 (Fin 1 × ℕ)))).chords =
      {s((0, 0), (0, 2)), s((0, 1), (0, 3))} by decide,
    show ({s((0, 0), (0, 2)), s((0, 1), (0, 3))} : Finset (Sym2 (Fin 1 × ℕ))).powerset =
      {∅, {s((0, 0), (0, 2))}, {s((0, 1), (0, 3))},
        {s((0, 0), (0, 2)), s((0, 1), (0, 3))}} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, Finset.sdiff_empty, Finset.sdiff_self,
    show ({s((0, 0), (0, 2)), s((0, 1), (0, 3))} : Finset (Sym2 (Fin 1 × ℕ))) \
      {s((0, 0), (0, 2))} = {s((0, 1), (0, 3))} by decide,
    show ({s((0, 0), (0, 2)), s((0, 1), (0, 3))} : Finset (Sym2 (Fin 1 × ℕ))) \
      {s((0, 1), (0, 3))} = {s((0, 0), (0, 2))} by decide,
    show ofRaw ({s((0, 0), (0, 2))} : Finset (Sym2 (Fin 1 × ℕ))) = chord 0 0 by decide,
    show ofRaw ({s((0, 1), (0, 3))} : Finset (Sym2 (Fin 1 × ℕ))) = chord 0 0 by decide,
    show ofRaw (∅ : Finset (Sym2 (Fin 1 × ℕ))) = 1 from rfl, map_one, op_one, two_nsmul]
  abel

/-- Value. The counit vanishes on `θ` and takes the coefficient `3` of the empty diagram in
`3 + 5 θ`. -/
theorem counit_theta :
    linearChordBialgebra.counit ℚ (op (of ℚ (Fin 1) (chord 0 0))) = 0 ∧
      linearChordBialgebra.counit ℚ
        ((3 : ℚ) • (1 : (ChordAlgebra ℚ (Fin 1))ᵐᵒᵖ) +
          (5 : ℚ) • op (of ℚ (Fin 1) (chord 0 0))) = 3 := by
  have h : linearChordBialgebra.counit ℚ (op (of ℚ (Fin 1) (chord 0 0))) = 0 := by
    show ChordAlgebra.counit ℚ (Fin 1) (of ℚ (Fin 1) (chord 0 0)) = 0
    rw [counit_of, degree_chord, if_neg one_ne_zero]
  refine ⟨h, ?_⟩
  rw [map_add, map_smul, map_smul, h,
    show linearChordBialgebra.counit ℚ 1 = 1 from map_one (ChordAlgebra.counit ℚ (Fin 1))]
  norm_num

/-- Value. With two colours for the arcs of the line, the first and last arc having the first
one, there is `1` colouring compatible with the chords of `X` and there are `4` for `θ²`. -/
theorem colourWeight_values :
    colourWeight (fun _ : Fin 1 => false) (fun _ => false)
        (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}) = 1 ∧
      colourWeight (fun _ : Fin 1 => false) (fun _ => false) (chord 0 0 * chord 0 0) = 4 := by
  constructor
  · rw [colourWeight_eq_of_toFinset _ _ _ [s((0, 0), (0, 2)), s((0, 1), (0, 3))] (by decide)
      (by decide)]
    decide
  · rw [colourWeight_eq_of_toFinset _ _ _ [s((0, 0), (0, 1)), s((0, 2), (0, 3))] (by decide)
      (by decide)]
    decide

/-- Example. `θ²` and `X` are linearly independent over the rationals, as the colour count and
the form that is `1` on every diagram show, and `X - θ²` is primitive. -/
theorem crossing_sub_theta_sq :
    (∀ a b : ℚ, a • (op (of ℚ (Fin 1) (chord 0 0)) * op (of ℚ (Fin 1) (chord 0 0))) +
        b • op (of ℚ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))})) = 0 →
          a = 0 ∧ b = 0) ∧
      (linearChordBialgebra ℚ).comul
          (op (of ℚ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))})) -
            op (of ℚ (Fin 1) (chord 0 0)) * op (of ℚ (Fin 1) (chord 0 0))) =
        (op (of ℚ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))})) -
            op (of ℚ (Fin 1) (chord 0 0)) * op (of ℚ (Fin 1) (chord 0 0))) ⊗ₜ[ℚ] 1 +
          1 ⊗ₜ[ℚ] (op (of ℚ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))})) -
            op (of ℚ (Fin 1) (chord 0 0)) * op (of ℚ (Fin 1) (chord 0 0))) := by
  refine ⟨fun a b h => ?_, ?_⟩
  · have h' := congrArg unop h
    rw [unop_add, unop_smul, unop_smul, unop_mul, unop_op, unop_op, unop_zero, ← map_mul] at h'
    have h1 := congrArg (colourFunctional ℚ (fun _ : Fin 1 => false) (fun _ => false)) h'
    have h2 := congrArg (augmentation ℚ (Fin 1)) h'
    rw [map_add, map_smul, map_smul, colourFunctional_of, colourFunctional_of,
      colourWeight_values.1, colourWeight_values.2, map_zero] at h1
    rw [map_add, map_smul, map_smul, augmentation_of, augmentation_of, map_zero] at h2
    simp only [smul_eq_mul, Int.cast_ofNat, Int.cast_one, mul_one] at h1 h2
    constructor <;> linarith
  · rw [map_sub,
      show (linearChordBialgebra ℚ).comul
        (op (of ℚ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}))) = _
        from comul_crossing,
      comul_theta_sq ℚ, sub_tmul, tmul_sub]
    abel

/-- Non-example. `θ²` and `X` are not primitive: the weight of the coproduct is `4`, that of a
primitive expression `2`. -/
theorem not_primitive :
    linearChordBialgebra.comul ℚ
        (op (of ℚ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))}))) ≠
        op (of ℚ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))})) ⊗ₜ[ℚ] 1 +
          1 ⊗ₜ[ℚ] op (of ℚ (Fin 1) (ofRaw {s((0, 0), (0, 2)), s((0, 1), (0, 3))})) ∧
      (linearChordBialgebra ℚ).comul
          (op (of ℚ (Fin 1) (chord 0 0)) * op (of ℚ (Fin 1) (chord 0 0))) ≠
        (op (of ℚ (Fin 1) (chord 0 0)) * op (of ℚ (Fin 1) (chord 0 0))) ⊗ₜ[ℚ] 1 +
          1 ⊗ₜ[ℚ] (op (of ℚ (Fin 1) (chord 0 0)) * op (of ℚ (Fin 1) (chord 0 0))) := by
  constructor <;> intro h <;> have h1 := congrArg totalWeight h
  · rw [comul_crossing, ← op_one, ← map_one (of ℚ (Fin 1))] at h1
    simp only [map_add, map_nsmul, totalWeight_tmul] at h1
    norm_num at h1
  · rw [comul_theta_sq, ← op_one, ← map_one (of ℚ (Fin 1)), ← op_mul, ← map_mul] at h1
    simp only [map_add, map_nsmul, totalWeight_tmul] at h1
    norm_num at h1

/-- Non-example. `θ` is not group-like. -/
theorem not_groupLike :
    linearChordBialgebra.comul ℚ (op (of ℚ (Fin 1) (chord 0 0))) ≠
      op (of ℚ (Fin 1) (chord 0 0)) ⊗ₜ[ℚ] op (of ℚ (Fin 1) (chord 0 0)) := by
  intro h
  have h1 := congrArg totalWeight h
  rw [comul_theta, ← op_one, ← map_one (of ℚ (Fin 1))] at h1
  simp only [map_add, totalWeight_tmul] at h1
  norm_num at h1

end StrandChord.LinearBialgebraSanity
