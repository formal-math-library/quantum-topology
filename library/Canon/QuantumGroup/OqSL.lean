import Canon.QuantumGroup.QuantumDeterminant
import Canon.Lemmas.QuantumMatrix.Inverse
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The quantized coordinate ring `O_q(SL_n)`

For a commutative ring `R`, a unit `q` of `R` and `n : ℕ`, the Hopf algebra
`QuantumGroup.OqSL R q n` is the quotient of the free `R`-algebra on symbols `x i j`
(`i j : Fin n`, row `i`, column `j`) by the relations of the quantum matrix algebra and by
`det_q = 1`, with the matrix comultiplication `Δ (x i j) = ∑ k, x i k ⊗ₜ x k j`, the counit
`ε (x i j) = δ i j` and the antipode that sends the matrix `x` to its inverse, the matrix of its
quantum cofactors.

## Main definitions

* `QuantumGroup.Rel q X a b`: `a = b` is one of the defining relations, read for a matrix `X`.
* `QuantumGroup.qcofactor q X`: the matrix of the quantum cofactors of `X`.
* `QuantumGroup.OqSL R q n`: the Hopf algebra, on the type `(OqSL R q n).1`, with its generators
  `OqSL.x i j`, and `OqSL.lift`, the algebra homomorphism out of it given by a matrix that
  satisfies the relations.

## Implementation notes

The algebra is built first, as `QuantumGroup.OqSL.Presented R q n`, with its comultiplication, its
counit and its antipode; `OqSL R q n` packs it with its ring structure and its Hopf algebra
structure, so that the algebra itself is `(OqSL R q n).1`, with the instances `OqSL.instRing` and
`OqSL.instHopfAlgebra`. That `Δ` respects the relation `det_q = 1` is the
multiplicativity of the quantum determinant, `QuantumGroup.IsQMatrix.qdet_tmul`. The antipode is
the algebra homomorphism to the opposite algebra given by the matrix of the quantum cofactors:
this matrix is the inverse of the matrix of generators
(`QuantumGroup.IsQMatrix.sum_mul_cofactor`, `QuantumGroup.IsQMatrix.sum_cofactor_mul`) and, read
in the opposite algebra, it satisfies the defining relations
(`QuantumGroup.IsQMatrix.op_inverse`, `QuantumGroup.IsQMatrix.qdet_op_inverse`).
-/

universe u v w

open scoped TensorProduct

namespace QuantumGroup

variable {R : Type u} [CommRing R] {n : ℕ}

section Matrix

variable {B : Type v} [Ring B] [Algebra R B]

/-- The defining relations of `O_q(SL_n)`, read for an `n × n` matrix `X` with entries in an
`R`-algebra: `Rel q X a b` holds when `a = b` is one of the following, with rows `i < j` and
columns `k < l`:
* `X i l * X i k = q • (X i k * X i l)` (two entries of a row);
* `X j k * X i k = q • (X i k * X j k)` (two entries of a column);
* `X i l * X j k = X j k * X i l` (the antidiagonal of a `2 × 2` minor commutes);
* `X i k * X j l = X j l * X i k + (q⁻¹ - q) • (X i l * X j k)` (the diagonal of a minor);
* `qdet q X = 1`. -/
def Rel (q : Rˣ) (X : Fin n → Fin n → B) (a b : B) : Prop :=
  (∃ i k l, k < l ∧ a = X i l * X i k ∧ b = (q : R) • (X i k * X i l)) ∨
  (∃ i j k, i < j ∧ a = X j k * X i k ∧ b = (q : R) • (X i k * X j k)) ∨
  (∃ i j k l, i < j ∧ k < l ∧ a = X i l * X j k ∧ b = X j k * X i l) ∨
  (∃ i j k l, i < j ∧ k < l ∧
    a = X i k * X j l ∧ b = X j l * X i k + ((↑q⁻¹ : R) - q) • (X i l * X j k)) ∨
  (a = qdet q X ∧ b = 1)

/-- An algebra homomorphism carries each defining relation for `X` to the same relation for the
image of `X`. -/
theorem Rel.map {C : Type w} [Ring C] [Algebra R C] (f : B →ₐ[R] C) {q : Rˣ}
    {X : Fin n → Fin n → B} {a b : B} (h : Rel q X a b) :
    Rel q (fun i j => f (X i j)) (f a) (f b) := by
  rcases h with ⟨i, k, l, h, rfl, rfl⟩ | ⟨i, j, k, h, rfl, rfl⟩ | ⟨i, j, k, l, h, h', rfl, rfl⟩ |
    ⟨i, j, k, l, h, h', rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨i, k, l, h, by simp, by simp⟩
  · exact Or.inr (Or.inl ⟨i, j, k, h, by simp, by simp⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, j, k, l, h, h', by simp, by simp⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, k, l, h, h', by simp, by simp⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨map_qdet f q X, map_one f⟩)))

/-- The defining relations of `O_q(SL_n)` hold for `X` exactly when `X` is a quantum matrix of
quantum determinant `1`. -/
theorem rel_iff {q : Rˣ} {X : Fin n → Fin n → B} :
    (∀ ⦃a b : B⦄, Rel q X a b → a = b) ↔ IsQMatrix q X ∧ qdet q X = 1 := by
  constructor
  · intro h
    exact ⟨⟨fun i k l hkl => h (Or.inl ⟨i, k, l, hkl, rfl, rfl⟩),
      fun i j k hij => h (Or.inr (Or.inl ⟨i, j, k, hij, rfl, rfl⟩)),
      fun i j k l hij hkl => h (Or.inr (Or.inr (Or.inl ⟨i, j, k, l, hij, hkl, rfl, rfl⟩))),
      fun i j k l hij hkl =>
        h (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, k, l, hij, hkl, rfl, rfl⟩))))⟩,
      h (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
  · rintro ⟨h, hdet⟩ a b (⟨i, k, l, hkl, rfl, rfl⟩ | ⟨i, j, k, hij, rfl, rfl⟩ |
      ⟨i, j, k, l, hij, hkl, rfl, rfl⟩ | ⟨i, j, k, l, hij, hkl, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h.row i hkl
    · exact h.col hij k
    · exact h.anti hij hkl
    · exact h.diag hij hkl
    · exact hdet

/-- If `X` satisfies the defining relations of `O_q(SL_n)`, then so does its image under an
algebra homomorphism. -/
theorem rel_map {C : Type w} [Ring C] [Algebra R C] {q : Rˣ} {X : Fin n → Fin n → B}
    (f : B →ₐ[R] C) (hX : ∀ ⦃a b : B⦄, Rel q X a b → a = b) ⦃a b : C⦄
    (h : Rel q (fun i j => f (X i j)) a b) : a = b :=
  rel_iff.2 ⟨(rel_iff.1 hX).1.map f, by rw [← map_qdet, (rel_iff.1 hX).2, map_one]⟩ h

/-- A diagonal matrix with commuting entries of product `1` satisfies the defining relations of
`O_q(SL_n)`. -/
theorem rel_diagonal (q : Rˣ) (d : Fin n → B) (hd : ∀ i j, d i * d j = d j * d i)
    (hprod : (List.ofFn d).prod = 1) ⦃a b : B⦄
    (h : Rel q (fun i j => if i = j then d i else 0) a b) : a = b :=
  rel_iff.2 ⟨isQMatrix_diagonal q d hd, (qdet_diagonal q d).trans hprod⟩ h

/-- The identity matrix satisfies the defining relations of `O_q(SL_n)`. -/
theorem rel_one (q : Rˣ) ⦃a b : B⦄
    (h : Rel q (fun i j : Fin n => if i = j then (1 : B) else 0) a b) : a = b :=
  rel_diagonal q (fun _ => 1) (fun _ _ => rfl) (by simp) h

/-- The matrix of the quantum cofactors of an `n × n` matrix `X`: its entry `(i, j)` is
`(-q) ^ (j - i)` times the quantum determinant of `X` without its row `j` and its column `i`. -/
def qcofactor (q : Rˣ) : ∀ {n : ℕ}, (Fin n → Fin n → B) → Fin n → Fin n → B
  | 0, _, i, _ => i.elim0
  | _ + 1, X, i, j => ((-(q : R)) ^ (j : ℕ) * (-(↑q⁻¹ : R)) ^ (i : ℕ)) •
      qdet q fun a b => X (j.succAbove a) (i.succAbove b)

/-- The quantum cofactors of a matrix that satisfies the defining relations of `O_q(SL_n)` form
a right inverse of it. -/
theorem sum_mul_qcofactor {q : Rˣ} : ∀ {n : ℕ} {X : Fin n → Fin n → B},
    (∀ ⦃a b : B⦄, Rel q X a b → a = b) → ∀ i j : Fin n,
      ∑ k, X i k * qcofactor q X k j = if i = j then 1 else 0
  | 0, _, _, i, _ => i.elim0
  | _ + 1, _, hX, i, j => by
    have h := (rel_iff.1 hX).1.sum_mul_cofactor i j
    rwa [(rel_iff.1 hX).2] at h

/-- The quantum cofactors of a matrix that satisfies the defining relations of `O_q(SL_n)` form
a left inverse of it. -/
theorem sum_qcofactor_mul {q : Rˣ} : ∀ {n : ℕ} {X : Fin n → Fin n → B},
    (∀ ⦃a b : B⦄, Rel q X a b → a = b) → ∀ i j : Fin n,
      ∑ k, qcofactor q X i k * X k j = if i = j then 1 else 0
  | 0, _, _, i, _ => i.elim0
  | _ + 1, _, hX, i, j => (rel_iff.1 hX).1.sum_cofactor_mul (rel_iff.1 hX).2 i j

/-- If `X` satisfies the defining relations of `O_q(SL_n)`, then so does the matrix of its
quantum cofactors, read in the opposite algebra. -/
theorem rel_op_qcofactor {q : Rˣ} {X : Fin n → Fin n → B}
    (hX : ∀ ⦃a b : B⦄, Rel q X a b → a = b) ⦃a b : Bᵐᵒᵖ⦄
    (h : Rel q (fun i j => MulOpposite.op (qcofactor q X i j)) a b) : a = b :=
  have hY := (rel_iff.1 hX).1.op_inverse (sum_mul_qcofactor hX) (sum_qcofactor_mul hX)
  rel_iff.2 ⟨hY, hY.qdet_op_inverse (rel_iff.1 hX).2 (sum_qcofactor_mul hX)⟩ h

end Matrix

namespace OqSL

/-- The algebra of `O_q(SL_n)`: the quotient of the free `R`-algebra on the symbols `(i, j)`,
`i j : Fin n`, by the relations `Rel q` read for the matrix of these symbols. -/
def Presented (R : Type u) [CommRing R] (q : Rˣ) (n : ℕ) : Type u :=
  RingQuot (Rel q fun i j : Fin n => FreeAlgebra.ι R (i, j))

namespace Presented

variable {q : Rˣ}

instance instRing : Ring (Presented R q n) :=
  inferInstanceAs (Ring (RingQuot (Rel q fun i j : Fin n => FreeAlgebra.ι R (i, j))))

instance instAlgebra : Algebra R (Presented R q n) :=
  inferInstanceAs (Algebra R (RingQuot (Rel q fun i j : Fin n => FreeAlgebra.ι R (i, j))))

/-- The quotient map from the free algebra on the symbols `(i, j)`. -/
def mk : FreeAlgebra R (Fin n × Fin n) →ₐ[R] Presented R q n :=
  RingQuot.mkAlgHom R _

/-- The class `x i j` of the symbol `(i, j)`: the entry in row `i` and column `j` of the matrix
of generators. -/
def x (i j : Fin n) : Presented R q n :=
  mk (FreeAlgebra.ι R (i, j))

theorem mk_rel {a b : FreeAlgebra R (Fin n × Fin n)}
    (h : Rel q (fun i j : Fin n => FreeAlgebra.ι R (i, j)) a b) :
    (mk a : Presented R q n) = mk b :=
  RingQuot.mkAlgHom_rel R h

theorem rel_x {a b : Presented R q n}
    (h : Rel q (x : Fin n → Fin n → Presented R q n) a b) : a = b := by
  rcases h with ⟨i, k, l, h, rfl, rfl⟩ | ⟨i, j, k, h, rfl, rfl⟩ | ⟨i, j, k, l, h, h', rfl, rfl⟩ |
    ⟨i, j, k, l, h, h', rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [x] using mk_rel (q := q) (Or.inl ⟨i, k, l, h, rfl, rfl⟩)
  · simpa [x] using mk_rel (q := q) (Or.inr (Or.inl ⟨i, j, k, h, rfl, rfl⟩))
  · simpa [x] using mk_rel (q := q) (Or.inr (Or.inr (Or.inl ⟨i, j, k, l, h, h', rfl, rfl⟩)))
  · simpa [x] using
      mk_rel (q := q) (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, k, l, h, h', rfl, rfl⟩))))
  · have h := mk_rel (q := q) (n := n) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    rw [map_qdet, map_one] at h
    exact h

section Lift

variable {B : Type v} [Ring B] [Algebra R B]

theorem lift_aux {X : Fin n → Fin n → B} (hX : ∀ ⦃a b : B⦄, Rel q X a b → a = b)
    ⦃a b : FreeAlgebra R (Fin n × Fin n)⦄
    (h : Rel q (fun i j : Fin n => FreeAlgebra.ι R (i, j)) a b) :
    FreeAlgebra.lift R (fun p : Fin n × Fin n => X p.1 p.2) a =
      FreeAlgebra.lift R (fun p : Fin n × Fin n => X p.1 p.2) b :=
  hX (by simpa using Rel.map (FreeAlgebra.lift R fun p : Fin n × Fin n => X p.1 p.2) h)

/-- The algebra homomorphism out of the presented algebra that sends `x i j` to `X i j`, for a
matrix `X` that satisfies the defining relations. -/
def lift (X : Fin n → Fin n → B) (hX : ∀ ⦃a b : B⦄, Rel q X a b → a = b) :
    Presented R q n →ₐ[R] B :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R fun p : Fin n × Fin n => X p.1 p.2, lift_aux hX⟩

theorem lift_x (X : Fin n → Fin n → B) (hX : ∀ ⦃a b : B⦄, Rel q X a b → a = b) (i j : Fin n) :
    lift X hX (x i j) = X i j := by
  have h := RingQuot.liftAlgHom_mkAlgHom_apply R
    (FreeAlgebra.lift R fun p : Fin n × Fin n => X p.1 p.2) (lift_aux hX) (FreeAlgebra.ι R (i, j))
  rw [FreeAlgebra.lift_ι_apply] at h
  exact h

theorem hom_ext {f g : Presented R q n →ₐ[R] B} (h : ∀ i j, f (x i j) = g (x i j)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext p
  exact h p.1 p.2

end Lift

theorem adjoin_range_x :
    Algebra.adjoin R (Set.range fun p : Fin n × Fin n => (x p.1 p.2 : Presented R q n)) = ⊤ := by
  have h : (Set.range fun p : Fin n × Fin n => (x p.1 p.2 : Presented R q n)) =
      (mk : FreeAlgebra R (Fin n × Fin n) →ₐ[R] Presented R q n) ''
        Set.range (FreeAlgebra.ι R) := by
    rw [← Set.range_comp]
    rfl
  rw [h, Algebra.adjoin_image, FreeAlgebra.adjoin_range_ι, Algebra.map_top, AlgHom.range_eq_top]
  exact RingQuot.mkAlgHom_surjective R _

theorem isQMatrix_x : IsQMatrix q (x : Fin n → Fin n → Presented R q n) :=
  (rel_iff.1 fun _ _ => rel_x).1

theorem qdet_x : qdet q (x : Fin n → Fin n → Presented R q n) = 1 :=
  (rel_iff.1 fun _ _ => rel_x).2

theorem comul_rel ⦃a b : Presented R q n ⊗[R] Presented R q n⦄
    (h : Rel q (fun i j : Fin n =>
      ∑ k, (x i k : Presented R q n) ⊗ₜ[R] (x k j : Presented R q n)) a b) :
    a = b :=
  rel_iff.2 ⟨isQMatrix_x.tmul isQMatrix_x, by
    rw [isQMatrix_x.qdet_tmul, qdet_x]
    rfl⟩ h

/-- The comultiplication: the algebra homomorphism `Δ` into the tensor square with
`Δ (x i j) = ∑ k, x i k ⊗ₜ x k j`, the product of two copies of the matrix of generators. -/
def comul : Presented R q n →ₐ[R] Presented R q n ⊗[R] Presented R q n :=
  lift (fun i j => ∑ k, x i k ⊗ₜ[R] x k j) comul_rel

theorem comul_x (i j : Fin n) :
    comul (x i j : Presented R q n) = ∑ k, x i k ⊗ₜ[R] x k j :=
  lift_x _ _ i j

/-- The counit: the algebra homomorphism `ε` to the ground ring with `ε (x i j) = 1` if `i = j`
and `0` otherwise; it evaluates at the identity matrix. -/
def counit : Presented R q n →ₐ[R] R :=
  lift (fun i j => if i = j then 1 else 0) (rel_one q)

theorem counit_x (i j : Fin n) :
    counit (x i j : Presented R q n) = if i = j then 1 else 0 :=
  lift_x _ _ i j

theorem comul_coassoc :
    (Algebra.TensorProduct.assoc R R R (Presented R q n) (Presented R q n)
        (Presented R q n)).toAlgHom.comp
        ((Algebra.TensorProduct.map comul (AlgHom.id R (Presented R q n))).comp comul) =
      (Algebra.TensorProduct.map (AlgHom.id R (Presented R q n)) comul).comp comul := by
  apply hom_ext
  intro i j
  simp only [AlgHom.comp_apply, comul_x, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  exact Finset.sum_comm

theorem counit_rTensor :
    (Algebra.TensorProduct.map counit (AlgHom.id R (Presented R q n))).comp comul =
      (Algebra.TensorProduct.lid R (Presented R q n)).symm := by
  apply hom_ext
  intro i j
  simp [comul_x, counit_x, TensorProduct.ite_tmul]

theorem counit_lTensor :
    (Algebra.TensorProduct.map (AlgHom.id R (Presented R q n)) counit).comp comul =
      (Algebra.TensorProduct.rid R R (Presented R q n)).symm := by
  apply hom_ext
  intro i j
  simp [comul_x, counit_x, TensorProduct.tmul_ite]

instance instBialgebra : Bialgebra R (Presented R q n) :=
  Bialgebra.ofAlgHom comul counit comul_coassoc counit_rTensor counit_lTensor

/-- The antipode as an algebra homomorphism to the opposite algebra: it sends `x i j` to the
entry `(i, j)` of the matrix of the quantum cofactors of the matrix of generators, which is the
inverse of that matrix. -/
def antipodeAlgHom : Presented R q n →ₐ[R] (Presented R q n)ᵐᵒᵖ :=
  lift (fun i j => MulOpposite.op (qcofactor q x i j)) (rel_op_qcofactor fun _ _ => rel_x)

/-- The antipode: the linear map `S` with `S (a * b) = S b * S a` and
`S (x i j) = qcofactor q x i j`. -/
def antipode : Presented R q n →ₗ[R] Presented R q n :=
  (MulOpposite.opLinearEquiv R).symm.toLinearMap ∘ₗ antipodeAlgHom.toLinearMap

theorem antipode_x (i j : Fin n) :
    antipode (x i j : Presented R q n) = qcofactor q x i j := by
  simp [antipode, antipodeAlgHom, lift_x]

theorem mul_antipode_rTensor_comul (a : Presented R q n) :
    LinearMap.mul' R (Presented R q n) (antipode.rTensor (Presented R q n) (comul a)) =
      algebraMap R (Presented R q n) (counit a) := by
  have h := opMul_eq_algebraMap adjoin_range_x
    ((Algebra.TensorProduct.map antipodeAlgHom (AlgHom.id R (Presented R q n))).comp comul)
    counit (by
      rintro _ ⟨p, rfl⟩
      simp only [AlgHom.comp_apply, comul_x, counit_x, map_sum, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, antipodeAlgHom, lift_x, opMul_tmul, MulOpposite.unop_op,
        sum_qcofactor_mul fun _ _ => rel_x]
      split_ifs <;> simp) a
  have e : ∀ u : Presented R q n ⊗[R] Presented R q n,
      LinearMap.mul' R (Presented R q n) (antipode.rTensor (Presented R q n) u) =
        opMul (Algebra.TensorProduct.map antipodeAlgHom (AlgHom.id R (Presented R q n)) u) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul s t => simp [antipode]
    | add u v hu hv => simp only [map_add, hu, hv]
  exact (e _).trans h

theorem mul_antipode_lTensor_comul (a : Presented R q n) :
    LinearMap.mul' R (Presented R q n) (antipode.lTensor (Presented R q n) (comul a)) =
      algebraMap R (Presented R q n) (counit a) := by
  have h := mulOp_eq_algebraMap adjoin_range_x
    ((Algebra.TensorProduct.map (AlgHom.id R (Presented R q n)) antipodeAlgHom).comp comul)
    counit (by
      rintro _ ⟨p, rfl⟩
      simp only [AlgHom.comp_apply, comul_x, counit_x, map_sum, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, antipodeAlgHom, lift_x, mulOp_tmul, MulOpposite.unop_op,
        sum_mul_qcofactor fun _ _ => rel_x]
      split_ifs <;> simp) a
  have e : ∀ u : Presented R q n ⊗[R] Presented R q n,
      LinearMap.mul' R (Presented R q n) (antipode.lTensor (Presented R q n) u) =
        mulOp (Algebra.TensorProduct.map (AlgHom.id R (Presented R q n)) antipodeAlgHom u) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul s t => simp [antipode]
    | add u v hu hv => simp only [map_add, hu, hv]
  exact (e _).trans h

instance instHopfAlgebra : HopfAlgebra R (Presented R q n) where
  antipode := antipode
  mul_antipode_rTensor_comul := LinearMap.ext mul_antipode_rTensor_comul
  mul_antipode_lTensor_comul := LinearMap.ext mul_antipode_lTensor_comul

end Presented

end OqSL

/-- The quantized coordinate ring `O_q(SL_n)` over a commutative ring `R`, for a unit `q` of `R`:
the Hopf algebra generated by the entries `x i j` of an `n × n` matrix, subject to the relations
below. For a nonzero complex `q` that is not a root of unity it is the source's `Coend(F)`, for the
fibre functor `F` of the category `C_q(SL_n)` of the finite direct sums of the `U_q(sl_n)`-modules
`V_λ`: `QuantumGroup.OqSL.exists_coend_forget`. It is then the Hopf algebra of the matrix
coefficients of these modules, and `x i j` is the coefficient `(i, j)` of the vector representation
(`QuantumGroup.OqSL.exists_bialgEquiv_functionAlgebra`). For `q = 1` it is the coordinate ring of
`SL_n` (`QuantumGroup.OqSL.Sanity.exists_algEquiv_mvPolynomial_quotient`).

See more: egno-tensor-categories p.122 ; costantino-le-stated-skein p.24
Convention: Kassel's and Majid's `ba = q ab`, `ad - q⁻¹ bc = 1`; `OqSL R (q ^ 2) 2` is Costantino–Lê's `O_{q²}(SL(2))` with their relations (54), (55), coproduct, counit and antipode; for general `n`, Faddeev–Reshetikhin–Takhtajan's relations; the other common convention has `q⁻¹` for `q`. 

The relations are those of the quantum matrix algebra, for rows `i < j` and columns `k < l`,

`x i l * x i k = q • x i k * x i l`, `x j k * x i k = q • x i k * x j k`,
`x i l * x j k = x j k * x i l`, `x i k * x j l - x j l * x i k = (q⁻¹ - q) • x i l * x j k`,

and to `det_q x = 1`, with `Δ (x i j) = ∑ k, x i k ⊗ₜ x k j`, `ε (x i j) = δ i j` and the
antipode `S`, which reverses products and sends `x i j` to
`(-q) ^ (j - i) • det_q (x without row j and column i)`. The value is the quotient of the free
algebra on `Fin n × Fin n` by these relations, with its ring and Hopf algebra structures; the
algebra is `(OqSL R q n).1`. For `n = 2` and `a b c d = x 0 0, x 0 1, x 1 0, x 1 1`:
`ba = q ab`, `dc = q cd`, `ca = q ac`, `db = q bd`, `bc = cb`, `ad - da = (q⁻¹ - q) bc`,
`ad - q⁻¹ cb = 1`, `Δ a = a ⊗ a + b ⊗ c`, `Δ b = a ⊗ b + b ⊗ d`, `Δ c = c ⊗ a + d ⊗ c`,
`Δ d = c ⊗ b + d ⊗ d`, `S a = d`, `S d = a`, `S b = -q b`, `S c = -q⁻¹ c`. -/
def OqSL (R : Type u) [CommRing R] (q : Rˣ) (n : ℕ) :
    (A : Type u) × (_ : Ring A) × HopfAlgebra R A :=
  ⟨OqSL.Presented R q n, OqSL.Presented.instRing, OqSL.Presented.instHopfAlgebra⟩

namespace OqSL

variable {q : Rˣ}

instance instRing : Ring (OqSL R q n).1 :=
  (OqSL R q n).2.1

instance instHopfAlgebra : HopfAlgebra R (OqSL R q n).1 :=
  (OqSL R q n).2.2

/-- The generator `x i j` of `O_q(SL_n)`: the entry in row `i` and column `j` of the matrix. -/
def x (i j : Fin n) : (OqSL R q n).1 :=
  Presented.x i j

/-- The generators of `O_q(SL_n)` satisfy every defining relation. -/
theorem rel_x {a b : (OqSL R q n).1} (h : Rel q (x : Fin n → Fin n → (OqSL R q n).1) a b) :
    a = b :=
  Presented.rel_x h

/-- The generators of `O_q(SL_n)` form a quantum matrix. -/
theorem isQMatrix_x : IsQMatrix q (x : Fin n → Fin n → (OqSL R q n).1) :=
  (rel_iff.1 fun _ _ => rel_x).1

/-- The quantum determinant of the matrix of generators of `O_q(SL_n)` is `1`. -/
theorem qdet_x : qdet q (x : Fin n → Fin n → (OqSL R q n).1) = 1 :=
  (rel_iff.1 fun _ _ => rel_x).2

section Lift

variable {B : Type v} [Ring B] [Algebra R B]

/-- The universal property of the algebra `O_q(SL_n)`: a matrix `X` with entries in an
`R`-algebra `B` that satisfies the defining relations gives the algebra homomorphism
`O_q(SL_n) → B` that sends the generator `x i j` to `X i j`. -/
def lift (X : Fin n → Fin n → B) (hX : ∀ ⦃a b : B⦄, Rel q X a b → a = b) :
    (OqSL R q n).1 →ₐ[R] B :=
  Presented.lift X hX

@[simp]
theorem lift_x (X : Fin n → Fin n → B) (hX : ∀ ⦃a b : B⦄, Rel q X a b → a = b) (i j : Fin n) :
    lift X hX (x i j) = X i j :=
  Presented.lift_x X hX i j

/-- Two algebra homomorphisms out of `O_q(SL_n)` that agree on the generators are equal. -/
@[ext]
theorem hom_ext {f g : (OqSL R q n).1 →ₐ[R] B} (h : ∀ i j, f (x i j) = g (x i j)) : f = g :=
  Presented.hom_ext h

end Lift

/-- The generators `x i j` generate `O_q(SL_n)` as an algebra. -/
theorem adjoin_range_x :
    Algebra.adjoin R (Set.range fun p : Fin n × Fin n => (x p.1 p.2 : (OqSL R q n).1)) = ⊤ :=
  Presented.adjoin_range_x

/-- The comultiplication of `O_q(SL_n)` on the generators: `Δ (x i j) = ∑ k, x i k ⊗ₜ x k j`. -/
theorem coalgebra_comul_x (i j : Fin n) :
    Coalgebra.comul (R := R) (x i j : (OqSL R q n).1) = ∑ k, x i k ⊗ₜ[R] x k j :=
  Presented.comul_x i j

/-- The counit of `O_q(SL_n)` on the generators: `ε (x i j) = δ i j`. -/
theorem coalgebra_counit_x (i j : Fin n) :
    Coalgebra.counit (R := R) (x i j : (OqSL R q n).1) = if i = j then 1 else 0 :=
  Presented.counit_x i j

/-- The antipode of `O_q(SL_n)` on the generators: `S (x i j)` is the entry `(i, j)` of the matrix
of the quantum cofactors of the matrix of generators. -/
theorem antipode_x (i j : Fin n) :
    HopfAlgebra.antipode R (x i j : (OqSL R q n).1) = qcofactor q x i j :=
  Presented.antipode_x i j

end OqSL

end QuantumGroup
