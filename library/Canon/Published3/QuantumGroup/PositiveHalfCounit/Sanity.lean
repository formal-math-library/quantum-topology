/-
Tests of the counit of the positive half of a quantum group.
-/
import Canon.Published3.QuantumGroup.PositiveHalfCounit
import Canon.Published3.QuantumGroup.LusztigCounit
import Canon.Lemmas.Links3.QuantumGroup.PositiveHalf
import Canon.Lemmas.QuantumGroup.LusztigSerre

/-!
# The counit of the positive half, tested

The counit is the only algebra map to the ground field that kills the generators.  It is the
restriction of the counit of the quantum group to either half, and over `ℚ(q)` it is the counit of
Lusztig's algebra `f`.  Its kernel consists of the sums `∑ θ_i y_i`.  With one index there are other
algebra maps to the ground field.
-/

namespace Published3.QuantumGroup.PositiveHalfCounitSanity

open _root_.QuantumGroup

variable {k : Type*} [Field k] {q : kˣ} {I : Type*} {C : CartanDatum I}

/-- Value: the counit kills the generators. -/
theorem counit_theta (i : I) : PositiveHalf.counit k q C (PositiveHalf.theta k q C i) = 0 :=
  PositiveHalf.lift_theta ..

/-- Uniqueness: an algebra map to the ground field that kills the generators is the counit. -/
theorem eq_counit {ε : PositiveHalf k q C →ₐ[k] k}
    (hε : ∀ i, ε (PositiveHalf.theta k q C i) = 0) : ε = PositiveHalf.counit k q C :=
  PositiveHalf.hom_ext fun i => (hε i).trans (counit_theta i).symm

/-- Link: the counit of the quantum group restricts to the counit of the half along `θ_i ↦ E_i`. -/
theorem counit_comp_lift_E {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ) :
    (Uq.counit k q R).comp (PositiveHalf.lift k q C (Uq.E k q R) fun _ _ => Uq.qSerre_E) =
      PositiveHalf.counit k q C :=
  eq_counit fun i => by rw [AlgHom.comp_apply, PositiveHalf.lift_theta, Uq.counit_E]

/-- Link: the counit of the quantum group restricts to the counit of the half along `θ_i ↦ F_i`. -/
theorem counit_comp_lift_F {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ) :
    (Uq.counit k q R).comp (PositiveHalf.lift k q C (Uq.F k q R) fun _ _ => Uq.qSerre_F) =
      PositiveHalf.counit k q C :=
  eq_counit fun i => by rw [AlgHom.comp_apply, PositiveHalf.lift_theta, Uq.counit_F]

/-- Link: over `ℚ(q)` the counit of Lusztig's algebra `f` pulls back to the counit of the half. -/
theorem lusztigCounit_comp_lift :
    (lusztigCounit C).comp (PositiveHalf.lift _ (genericParameter ℚ) C (LusztigAlgebraB.theta C)
        fun _ _ => LusztigAlgebraB.qSerre_theta C) =
      PositiveHalf.counit (RatFunc ℚ) (genericParameter ℚ) C :=
  eq_counit fun i => by
    rw [AlgHom.comp_apply, PositiveHalf.lift_theta]
    exact LusztigAlgebraB.counit_theta C i

/-- Property: the kernel of the counit is spanned by the products `θ_i y`. -/
theorem ker_counit : LinearMap.ker (PositiveHalf.counit k q C).toLinearMap =
    Submodule.span k {x | ∃ i y, PositiveHalf.theta k q C i * y = x} := by
  set S := Submodule.span k {x | ∃ i y, PositiveHalf.theta k q C i * y = x}
  have hmul : ∀ x ∈ S, ∀ y, x * y ∈ S := fun x hx y => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, z, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, z * y, (mul_assoc _ _ _).symm⟩
    | zero => rw [zero_mul]; exact S.zero_mem
    | add x x' _ _ hx hx' => rw [add_mul]; exact S.add_mem hx hx'
    | smul c x _ hx => rw [smul_mul_assoc]; exact S.smul_mem c hx
  have h : ∀ x, x - algebraMap k _ (PositiveHalf.counit k q C x) ∈ S := fun x => by
    have hx : x ∈ Algebra.adjoin k (Set.range (PositiveHalf.theta k q C)) := by
      rw [PositiveHalf.adjoin_range_theta]
      trivial
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [counit_theta, map_zero, sub_zero]
      exact Submodule.subset_span ⟨i, 1, mul_one _⟩
    | algebraMap r =>
      rw [AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
      exact S.zero_mem
    | add x y _ _ hx hy =>
      rw [map_add, map_add, add_sub_add_comm]
      exact S.add_mem hx hy
    | mul x y _ _ hx hy =>
      have e : x * y - algebraMap k _ (PositiveHalf.counit k q C (x * y)) =
          (x - algebraMap k _ (PositiveHalf.counit k q C x)) * y +
            PositiveHalf.counit k q C x • (y - algebraMap k _ (PositiveHalf.counit k q C y)) := by
        rw [map_mul, map_mul, Algebra.smul_def]
        noncomm_ring
      rw [e]
      exact S.add_mem (hmul _ hx y) (S.smul_mem _ hy)
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
  · have h' := h x
    rwa [show PositiveHalf.counit k q C x = 0 from hx, map_zero, sub_zero] at h'
  · rintro _ ⟨i, y, rfl⟩
    change PositiveHalf.counit k q C (PositiveHalf.theta k q C i * y) = 0
    rw [map_mul, counit_theta, zero_mul]

/-- Non-example: with one index, the counit is not the only algebra map to the ground field. -/
theorem exists_ne_counit [Unique I] : ∃ ε : PositiveHalf k q C →ₐ[k] k,
    ε (PositiveHalf.theta k q C default) = 1 ∧ ε ≠ PositiveHalf.counit k q C := by
  have h := PositiveHalf.lift_theta k q C (fun _ => (1 : k))
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) default
  refine ⟨_, h, fun h' => ?_⟩
  rw [h', counit_theta] at h
  exact zero_ne_one h

end Published3.QuantumGroup.PositiveHalfCounitSanity
