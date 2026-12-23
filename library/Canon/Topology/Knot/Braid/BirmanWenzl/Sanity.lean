/-
Tests for the Birman–Wenzl algebra as a quotient of the group algebra of the braid group.
-/
import Canon.Topology.Knot.Braid.BirmanWenzl
import Canon.BMW.Algebra.Sanity
import Canon.Lemmas.BMW.HeckeQuotient
import Canon.Lemmas.BMW.Legacy
import Canon.Lemmas.BMW.SmallStrands

/-!
# Tests for the Birman–Wenzl algebra by generators and relations

* The loop value: `δ = (l + l⁻¹) / m - 1`, by its values and by the equation `m (δ + 1) = l + l⁻¹`;
  it is the scalar by which the square of a cup–cap element is a multiple of that element, and no
  other scalar has this property.
* The relations: related elements of the group algebra have the same class; the relations of the
  source hold between the classes `g i` of the crossings and the elements
  `e i = m⁻¹ (g i + (g i)⁻¹) - 1`; the factors `l⁻¹` in `g i * e i = l⁻¹ e i` and `l` in
  `e i * g j * e i = l e i` are forced; a crossing is not related to the identity and a cup–cap
  element is not related to zero.
* The algebra: maps out of it are given by images of the `g i` and `e i` that satisfy the
  relations, and in one way only; it is the algebra `BMWAlgebraB` of the library of theorems; it
  is free of rank `1 · 3 · 5 ⋯ (2 n - 1)`, so of rank `1`, `1`, `3` and `15` on none, one, two and
  three strands; on two strands `1`, `g 0` and `e 0` are a basis, and `e 0` is neither zero nor
  invertible; on three strands it is not commutative; the quotient by the two-sided ideal that
  the `e i` generate is the Hecke algebra with the quadratic relation `T ^ 2 = m T - 1`.
-/

noncomputable section

open BraidGroup

namespace BirmanWenzlAlgebra

namespace Sanity

variable {R : Type*} [CommRing R] {l m : Rˣ} {n : ℕ}

/-! ### The loop value -/

/-- The loop value is `(l + l⁻¹) / m - 1`, with the division cleared: `m (δ + 1) = l + l⁻¹`. -/
theorem mul_delta_add_one (l m : Rˣ) :
    (m : R) * (BirmanWenzl.delta l m + 1) = (l : R) + ((l⁻¹ : Rˣ) : R) := by
  rw [BirmanWenzl.delta, sub_add_cancel, mul_comm, mul_assoc, Units.inv_mul, mul_one]

/-- The loop value does not change when `l` is replaced by its inverse. -/
theorem delta_inv (l m : Rˣ) : BirmanWenzl.delta l⁻¹ m = BirmanWenzl.delta l m := by
  rw [BirmanWenzl.delta, BirmanWenzl.delta, inv_inv, add_comm]

/-- At `l = 1`, `m = 1` the loop value is `(1 + 1) / 1 - 1 = 1`. -/
theorem delta_one_one : BirmanWenzl.delta (1 : ℚˣ) 1 = 1 := by
  norm_num [BirmanWenzl.delta]

/-- At `l = 1`, `m = 2` the loop value is `(1 + 1) / 2 - 1 = 0`. -/
theorem delta_one_two : BirmanWenzl.delta (1 : ℚˣ) (Units.mk0 2 two_ne_zero) = 0 := by
  norm_num [BirmanWenzl.delta]

/-- At `l = 2`, `m = 1` the loop value is `(2 + 1 / 2) / 1 - 1 = 3 / 2`. -/
theorem delta_two_one : BirmanWenzl.delta (Units.mk0 (2 : ℚ) two_ne_zero) 1 = 3 / 2 := by
  norm_num [BirmanWenzl.delta]

/-! ### The relations -/

/-- Related elements of the group algebra of the braid group have the same class in the
algebra. -/
theorem mk_eq_mk_of_rel {a b : MonoidAlgebra R (BraidGroup n)} (h : BirmanWenzl.Rel l m n a b) :
    (mk a : BirmanWenzlAlgebra R l m n) = mk b :=
  RingQuot.mkAlgHom_rel R h

/-- The class of the crossing `σ i` is invertible: the class of the inverse crossing is its
inverse on both sides. -/
theorem g_mul_inv_eq_one (i : Fin (n - 1)) :
    (g i : BirmanWenzlAlgebra R l m n) * mk (MonoidAlgebra.of R (BraidGroup n) (sigma i)⁻¹) = 1 ∧
      mk (MonoidAlgebra.of R (BraidGroup n) (sigma i)⁻¹) * (g i : BirmanWenzlAlgebra R l m n) = 1 :=
  ⟨g_mul_mk_inv i, mk_inv_mul_g i⟩

/-- The cup–cap element is `m⁻¹ (g i + (g i)⁻¹) - 1`; in other words `g i + (g i)⁻¹ = m (1 + e i)`,
Kauffman's skein relation; the inverse of `g i` is the class of the inverse crossing. -/
theorem g_add_inv_eq (i : Fin (n - 1)) :
    (g i : BirmanWenzlAlgebra R l m n) + mk (MonoidAlgebra.of R (BraidGroup n) (sigma i)⁻¹) =
      (m : R) • (1 + e i) :=
  skein i

/-- `g i * e i = l⁻¹ e i`. -/
theorem g_mul_e_eq (i : Fin (n - 1)) :
    (g i : BirmanWenzlAlgebra R l m n) * e i = ((l⁻¹ : Rˣ) : R) • e i :=
  g_mul_e i

/-- `e i * g i = l⁻¹ e i`. -/
theorem e_mul_g_eq (i : Fin (n - 1)) :
    (e i : BirmanWenzlAlgebra R l m n) * g i = ((l⁻¹ : Rˣ) : R) • e i :=
  e_mul_g i

/-- `e i * e i = δ e i`, with `δ` the loop value. -/
theorem e_mul_e_eq (i : Fin (n - 1)) :
    (e i : BirmanWenzlAlgebra R l m n) * e i = BirmanWenzl.delta l m • e i := by
  have h := mk_eq_mk_of_rel (BirmanWenzl.Rel.cap_mul_cap (l := l) (m := m) (n := n) i)
  rwa [map_mul, map_smul] at h

/-- `e i * g j * e i = l e i` for neighbours `i`, `j`. -/
theorem e_mul_g_mul_e_eq (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    (e i : BirmanWenzlAlgebra R l m n) * g j * e i = (l : R) • e i :=
  e_g_e i j h

/-- `e i * (g j)⁻¹ * e i = l⁻¹ e i` for neighbours `i`, `j`, the inverse of `g j` being the class
of the inverse crossing. -/
theorem e_mul_g_inv_mul_e_eq (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    (e i : BirmanWenzlAlgebra R l m n) * mk (MonoidAlgebra.of R (BraidGroup n) (sigma j)⁻¹) *
        e i = ((l⁻¹ : Rˣ) : R) • e i := by
  have h' := mk_eq_mk_of_rel
    (BirmanWenzl.Rel.cap_sigmaInv_cap (l := l) (m := m) (n := n) i j (by omega))
  rwa [map_mul, map_mul, map_smul] at h'

/-- `e i * e j * e i = e i` for neighbours `i`, `j`. -/
theorem e_mul_e_mul_e_eq (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    (e i : BirmanWenzlAlgebra R l m n) * e j * e i = e i :=
  e_e_e i j h

/-- `g j * g i * e j = e i * e j = e i * g j * g i` for neighbours `i`, `j`. -/
theorem g_mul_g_mul_e_eq (i j : Fin (n - 1)) (h : j.val = i.val + 1 ∨ i.val = j.val + 1) :
    (g j : BirmanWenzlAlgebra R l m n) * g i * e j = e i * e j ∧
      (e i : BirmanWenzlAlgebra R l m n) * g j * g i = e i * e j :=
  ⟨g_g_e j i (by omega), e_g_g i j h⟩

/-- The loop value is forced by the other relations: on two strands, if the square of the
cup–cap element is a multiple `c e 0` of it, then `c = δ`. -/
theorem eq_delta_of_e_mul_e {c : R}
    (h : (e 0 : BirmanWenzlAlgebra R l m 2) * e 0 = c • e 0) : c = BirmanWenzl.delta l m := by
  have hB := congrArg (BMWAlgebraB.legacyEquiv R l m 2) h
  rw [map_mul, map_smul, BMWAlgebraB.legacyEquiv_e, BMWAlgebraB.e_mul_e] at hB
  have h0 := BMWAlgebraB.eq_zero_of_add_smul_g_add_smul_e l m (c₀ := 0) (c₁ := 0)
    (c₂ := BMWAlgebraB.delta l m - c) (by rw [zero_smul, zero_smul, zero_add, zero_add, sub_smul,
      hB, sub_self])
  exact (sub_eq_zero.1 h0.2.2).symm

/-- The factor `l⁻¹` is forced: on two strands, if `g 0 * e 0` is a multiple `c e 0` of the
cup–cap element, then `c = l⁻¹`, and not `l`. -/
theorem eq_inv_of_g_mul_e {c : R}
    (h : (g 0 : BirmanWenzlAlgebra R l m 2) * e 0 = c • e 0) : c = ((l⁻¹ : Rˣ) : R) := by
  have hB := congrArg (BMWAlgebraB.legacyEquiv R l m 2) h
  rw [map_mul, map_smul, BMWAlgebraB.legacyEquiv_e, BMWAlgebraB.legacyEquiv_g,
    BMWAlgebraB.g_mul_e] at hB
  have h0 := BMWAlgebraB.eq_zero_of_add_smul_g_add_smul_e l m (c₀ := 0) (c₁ := 0)
    (c₂ := ((l⁻¹ : Rˣ) : R) - c) (by rw [zero_smul, zero_smul, zero_add, zero_add, sub_smul,
      hB, sub_self])
  exact (sub_eq_zero.1 h0.2.2).symm

/-! ### The algebra -/

/-- The algebra is the algebra `BMWAlgebraB` of the library of theorems, presented by letters
`g i`, `(g i)⁻¹`, `e i`: an isomorphism of algebras matches the two families of generators. -/
theorem exists_algEquiv_bmwAlgebraB (l m : Rˣ) (n : ℕ) :
    ∃ φ : BirmanWenzlAlgebra R l m n ≃ₐ[R] BMWAlgebraB R l m n,
      (∀ i, φ (g i) = (BMWAlgebraB.g l m i : BMWAlgebraB R l m n)) ∧
        ∀ i, φ (e i) = BMWAlgebraB.e l m i :=
  ⟨BMWAlgebraB.legacyEquiv R l m n, BMWAlgebraB.legacyEquiv_g l m, BMWAlgebraB.legacyEquiv_e l m⟩

/-- Two maps of algebras out of the algebra are equal as soon as they agree on the elements
`g i` and `e i`. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra R A]
    {φ ψ : BirmanWenzlAlgebra R l m n →ₐ[R] A} (hg : ∀ i, φ (g i) = ψ (g i))
    (he : ∀ i, φ (e i) = ψ (e i)) : φ = ψ := by
  have h : φ.comp (BMWAlgebraB.legacyEquiv R l m n).symm.toAlgHom =
      ψ.comp (BMWAlgebraB.legacyEquiv R l m n).symm.toAlgHom :=
    BMWAlgebraB.algHom_ext l m
      (fun i => by
        show φ ((BMWAlgebraB.legacyEquiv R l m n).symm
            (BMWAlgebraB.g l m i : BMWAlgebraB R l m n)) =
          ψ ((BMWAlgebraB.legacyEquiv R l m n).symm (BMWAlgebraB.g l m i : BMWAlgebraB R l m n))
        rw [BMWAlgebraB.legacyEquiv_symm_g]
        exact hg i)
      (fun i => by
        show φ ((BMWAlgebraB.legacyEquiv R l m n).symm (BMWAlgebraB.e l m i)) =
          ψ ((BMWAlgebraB.legacyEquiv R l m n).symm (BMWAlgebraB.e l m i))
        rw [BMWAlgebraB.legacyEquiv_symm_e]
        exact he i)
  refine DFunLike.ext _ _ fun x => ?_
  have hx : φ ((BMWAlgebraB.legacyEquiv R l m n).symm (BMWAlgebraB.legacyEquiv R l m n x)) =
      ψ ((BMWAlgebraB.legacyEquiv R l m n).symm (BMWAlgebraB.legacyEquiv R l m n x)) :=
    DFunLike.congr_fun h (BMWAlgebraB.legacyEquiv R l m n x)
  rwa [AlgEquiv.symm_apply_apply] at hx

/-- The algebra is a free module over the ring of coefficients. -/
theorem free (l m : Rˣ) (n : ℕ) : Module.Free R (BirmanWenzlAlgebra R l m n) :=
  haveI := BMWAlgebraB.free l m n
  Module.Free.of_equiv (BMWAlgebraB.legacyEquiv R l m n).symm.toLinearEquiv

/-- The algebra on `n` strands has rank `1 · 3 · 5 ⋯ (2 n - 1)`. -/
theorem finrank_eq [Nontrivial R] (l m : Rˣ) (n : ℕ) :
    Module.finrank R (BirmanWenzlAlgebra R l m n) = Nat.doubleFactorial (2 * n - 1) := by
  rw [(BMWAlgebraB.legacyEquiv R l m n).toLinearEquiv.finrank_eq, BMWAlgebraB.finrank_eq]

/-- On no strand the algebra has rank `1`. -/
theorem finrank_zero [Nontrivial R] (l m : Rˣ) :
    Module.finrank R (BirmanWenzlAlgebra R l m 0) = 1 := by
  rw [finrank_eq]
  rfl

/-- On one strand the algebra has rank `1`: it is the ring of coefficients. -/
theorem finrank_one [Nontrivial R] (l m : Rˣ) :
    Module.finrank R (BirmanWenzlAlgebra R l m 1) = 1 := by
  rw [finrank_eq]
  rfl

/-- On two strands the algebra has rank `3`. -/
theorem finrank_two [Nontrivial R] (l m : Rˣ) :
    Module.finrank R (BirmanWenzlAlgebra R l m 2) = 3 := by
  rw [finrank_eq]
  rfl

/-- On three strands the algebra has rank `15`. -/
theorem finrank_three [Nontrivial R] (l m : Rˣ) :
    Module.finrank R (BirmanWenzlAlgebra R l m 3) = 15 := by
  rw [finrank_eq]
  rfl

/-- On two strands the elements `1`, `g 0` and `e 0` are linearly independent. -/
theorem linearIndependent_one_g_e (l m : Rˣ) :
    LinearIndependent R ![(1 : BirmanWenzlAlgebra R l m 2), g 0, e 0] := by
  have h := (BMWAlgebraB.linearIndependent_one_g_e l m).map'
    (BMWAlgebraB.legacyEquiv R l m 2).symm.toLinearMap
    (LinearMap.ker_eq_bot.2 (BMWAlgebraB.legacyEquiv R l m 2).symm.injective)
  have hv : ⇑(BMWAlgebraB.legacyEquiv R l m 2).symm.toLinearMap ∘
      ![(1 : BMWAlgebraB R l m 2), (BMWAlgebraB.g (n := 2) l m 0 : BMWAlgebraB R l m 2),
        BMWAlgebraB.e l m 0] = ![(1 : BirmanWenzlAlgebra R l m 2), g 0, e 0] := by
    funext i
    fin_cases i
    · exact map_one (BMWAlgebraB.legacyEquiv R l m 2).symm
    · exact BMWAlgebraB.legacyEquiv_symm_g l m 0
    · exact BMWAlgebraB.legacyEquiv_symm_e l m 0
  rw [hv] at h
  exact h

/-- On two strands a combination `c₀ + c₁ g 0 + c₂ e 0` vanishes only if its coefficients do. -/
theorem eq_zero_of_add_smul_g_add_smul_e {c₀ c₁ c₂ : R}
    (h : c₀ • (1 : BirmanWenzlAlgebra R l m 2) + c₁ • g 0 + c₂ • e 0 = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
  have h3 := Fintype.linearIndependent_iff.1 (linearIndependent_one_g_e l m) ![c₀, c₁, c₂]
    (by simpa [Fin.sum_univ_three] using h)
  exact ⟨h3 0, h3 1, h3 2⟩

/-- Over a ring that is not zero the cup–cap element on two strands is not zero. -/
theorem e_ne_zero [Nontrivial R] (l m : Rˣ) : (e 0 : BirmanWenzlAlgebra R l m 2) ≠ 0 := fun h =>
  one_ne_zero (eq_zero_of_add_smul_g_add_smul_e (l := l) (m := m) (c₀ := 0) (c₁ := 0) (c₂ := 1)
    (by rw [h, zero_smul, zero_smul, smul_zero, add_zero, add_zero])).2.2

/-- Over the rational numbers, at `l = 2` and `m = 1`, the cup–cap element on two strands is not
zero. -/
theorem e_ne_zero_rat :
    (e 0 : BirmanWenzlAlgebra ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 1 2) ≠ 0 :=
  e_ne_zero _ _

/-- Over the rational numbers, at `l = 2` and `m = 1`, the first cup–cap element on three strands
is not zero. -/
theorem e_ne_zero_three_rat :
    (e 0 : BirmanWenzlAlgebra ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 1 3) ≠ 0 := fun h => by
  have hB := congrArg (BMWAlgebraB.legacyEquiv ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 1 3) h
  rw [BMWAlgebraB.legacyEquiv_e, map_zero] at hB
  exact BMWAlgebraB.AlgebraSanity.e_ne_zero _ _ rfl rfl 0 hB

/-- The factor `l` between two cup–cap elements is forced as well: over the rational numbers, at
`l = 2` and `m = 1` on three strands, if `e 0 * g 1 * e 0` is a multiple `c e 0` of the cup–cap
element, then `c = 2`, and not `1 / 2`. -/
theorem eq_two_of_e_mul_g_mul_e {c : ℚ}
    (h : (e 0 : BirmanWenzlAlgebra ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 1 3) * g 1 * e 0 =
      c • e 0) : c = 2 := by
  have h2 := e_mul_g_mul_e_eq (l := Units.mk0 (2 : ℚ) two_ne_zero) (m := 1) (n := 3) 0 1
    (Or.inl rfl)
  rw [h, Units.val_mk0] at h2
  have h3 : (c - 2) • (e 0 : BirmanWenzlAlgebra ℚ (Units.mk0 (2 : ℚ) two_ne_zero) 1 3) = 0 := by
    linear_combination (norm := module) h2
  rcases smul_eq_zero.1 h3 with h4 | h4
  · exact sub_eq_zero.1 h4
  · exact absurd h4 e_ne_zero_three_rat

/-- Over a ring that is not zero the cup–cap element on two strands is not invertible. -/
theorem not_isUnit_e [Nontrivial R] (l m : Rˣ) : ¬IsUnit (e 0 : BirmanWenzlAlgebra R l m 2) := by
  intro h
  have hB := h.map (BMWAlgebraB.legacyEquiv R l m 2)
  rw [BMWAlgebraB.legacyEquiv_e] at hB
  exact BMWAlgebraB.not_isUnit_e_two l m hB

/-- Over a ring that is not zero the algebra on three strands is not commutative: the two
crossings do not commute. -/
theorem g_zero_mul_g_one_ne [Nontrivial R] (l m : Rˣ) :
    (g 0 : BirmanWenzlAlgebra R l m 3) * g 1 ≠ g 1 * g 0 := by
  intro h
  have hB := congrArg (BMWAlgebraB.legacyEquiv R l m 3) h
  rw [map_mul, map_mul, BMWAlgebraB.legacyEquiv_g, BMWAlgebraB.legacyEquiv_g] at hB
  exact BMWAlgebraB.g_zero_mul_g_one_ne l m hB

/-- The quotient of the algebra by the cup–cap elements is the Hecke algebra with the quadratic
relation `T ^ 2 = m T - 1`: a surjective map of algebras sends `g i` to `T i` and `e i` to
zero. -/
theorem exists_surjective_heckeAlgebraB (l m : Rˣ) (n : ℕ) :
    ∃ φ : BirmanWenzlAlgebra R l m n →ₐ[R] HeckeAlgebraB R (m : R) (-1) n,
      Function.Surjective φ ∧ (∀ i, φ (g i) = HeckeAlgebraB.T (m : R) (-1) i) ∧
        ∀ i, φ (e i) = 0 := by
  refine ⟨(BMWAlgebraB.toHecke l m n).comp (BMWAlgebraB.legacyEquiv R l m n).toAlgHom,
    (BMWAlgebraB.toHecke_surjective l m).comp (BMWAlgebraB.legacyEquiv R l m n).surjective,
    fun i => ?_, fun i => ?_⟩
  · show BMWAlgebraB.toHecke l m n (BMWAlgebraB.legacyEquiv R l m n (g i)) = _
    rw [BMWAlgebraB.legacyEquiv_g, BMWAlgebraB.toHecke_g]
  · show BMWAlgebraB.toHecke l m n (BMWAlgebraB.legacyEquiv R l m n (e i)) = _
    rw [BMWAlgebraB.legacyEquiv_e, BMWAlgebraB.toHecke_e]

/-- A map of algebras to the Hecke algebra with the quadratic relation `T ^ 2 = m T - 1` that
sends every `g i` to `T i` has for its kernel the two-sided ideal generated by the elements
`e i`: the quotient of the algebra by that ideal is this Hecke algebra. -/
theorem ker_eq_span_range_e
    (φ : BirmanWenzlAlgebra R l m n →ₐ[R] HeckeAlgebraB R (m : R) (-1) n)
    (hφ : ∀ i, φ (g i) = HeckeAlgebraB.T (m : R) (-1) i) :
    TwoSidedIdeal.ker φ =
      TwoSidedIdeal.span (Set.range (e : Fin (n - 1) → BirmanWenzlAlgebra R l m n)) := by
  have hsymm : ∀ y : BMWAlgebraB R l m n,
      φ ((BMWAlgebraB.legacyEquiv R l m n).symm y) = BMWAlgebraB.toHecke l m n y := by
    intro y
    induction y using BMWAlgebraB.induction_g with
    | algebraMap r => rw [AlgEquiv.commutes, AlgHom.commutes, AlgHom.commutes]
    | g k => rw [BMWAlgebraB.legacyEquiv_symm_g, hφ, BMWAlgebraB.toHecke_g]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
    | mul a b ha hb => rw [map_mul, map_mul, ha, hb, map_mul]
  have hφ' : ∀ t, φ t = BMWAlgebraB.toHecke l m n (BMWAlgebraB.legacyEquiv R l m n t) := by
    intro t
    rw [← hsymm, AlgEquiv.symm_apply_apply]
  refine le_antisymm (fun t ht => ?_) (TwoSidedIdeal.span_le.2 ?_)
  · have h0 : BMWAlgebraB.toHecke l m n (BMWAlgebraB.legacyEquiv R l m n t) = 0 := by
      rw [← hφ']
      exact (TwoSidedIdeal.mem_ker φ).1 ht
    have key : ∀ w ∈ Submodule.span R {s | ∃ (x y : BMWAlgebraB R l m n) (i : Fin (n - 1)),
        s = x * BMWAlgebraB.e l m i * y},
        (BMWAlgebraB.legacyEquiv R l m n).symm w ∈
          TwoSidedIdeal.span (Set.range (e : Fin (n - 1) → BirmanWenzlAlgebra R l m n)) := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨x, y, i, rfl⟩ := hw
        rw [map_mul, map_mul, BMWAlgebraB.legacyEquiv_symm_e]
        exact TwoSidedIdeal.mul_mem_right _ _ _
          (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span ⟨i, rfl⟩))
      | zero => rw [map_zero]; exact zero_mem _
      | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
      | smul r u _ hu =>
        rw [map_smul, Algebra.smul_def]
        exact TwoSidedIdeal.mul_mem_left _ _ _ hu
    have h1 := key _ ((BMWAlgebraB.toHecke_eq_zero_iff l m _).1 h0)
    rwa [AlgEquiv.symm_apply_apply] at h1
  · rintro _ ⟨i, rfl⟩
    refine (TwoSidedIdeal.mem_ker φ).2 ?_
    rw [hφ', BMWAlgebraB.legacyEquiv_e, BMWAlgebraB.toHecke_e]

/-! ### What the relations do not identify -/

/-- Over a ring that is not zero the crossing on two strands is not related to the identity. -/
theorem not_rel_sigma_one [Nontrivial R] (l m : Rˣ) :
    ¬BirmanWenzl.Rel l m 2 (MonoidAlgebra.of R (BraidGroup 2) (sigma 0)) 1 := fun h => by
  have h1 : (g 0 : BirmanWenzlAlgebra R l m 2) = 1 := by
    rw [g_eq_mk, mk_eq_mk_of_rel h, map_one]
  exact one_ne_zero (eq_zero_of_add_smul_g_add_smul_e (l := l) (m := m) (c₀ := 1) (c₁ := -1)
    (c₂ := 0) (by rw [h1]; module)).1

/-- Over a ring that is not zero the cup–cap element of the group algebra on two strands is not
related to zero. -/
theorem not_rel_cap_zero [Nontrivial R] (l m : Rˣ) :
    ¬BirmanWenzl.Rel l m 2 (BirmanWenzl.cap m (0 : Fin (2 - 1))) 0 := fun h =>
  e_ne_zero l m ((mk_eq_mk_of_rel h).trans (map_zero _))

end Sanity

end BirmanWenzlAlgebra

end
