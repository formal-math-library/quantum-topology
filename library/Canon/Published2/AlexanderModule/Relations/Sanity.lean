import Canon.Lemmas.Alexander.FoxCalculus
import Canon.Published2.AlexanderModule.Relations
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tests of the relations of the Alexander module
-/

namespace Published2.AlexanderModule.RelationsSanity

section General

variable {α ι A : Type*} [DecidableEq α] [CommGroup A] (χ : FreeGroup α →* A)
  (r : ι → FreeGroup α)

/-- The free group on the generators has no relations. -/
theorem relations_of_isEmpty [IsEmpty ι] : relations χ r = ⊥ := by
  rw [relations, Set.range_eq_empty, Submodule.span_empty]

/-- The quotient has the universal property of the Alexander module: the linear map that takes on
the generators the values of a crossed homomorphism `D` kills the relations exactly when `D` kills
the relators. -/
theorem relations_le_ker_iff [Fintype α] {N : Type*} [AddCommGroup N] [Module (MonoidAlgebra ℤ A) N]
    (D : FreeGroup α → N) (hD : ∀ u v, D (u * v) = D u + MonoidAlgebra.of ℤ A (χ u) • D v) :
    relations χ r ≤ LinearMap.ker (Fintype.linearCombination (MonoidAlgebra ℤ A) fun j =>
      D (FreeGroup.of j)) ↔ ∀ i, D (r i) = 0 := by
  have h1 : D 1 = 0 := by
    have h := hD 1 1
    rw [mul_one, map_one, map_one, one_smul] at h
    exact left_eq_add.1 h
  have key : ∀ w, Fintype.linearCombination (MonoidAlgebra ℤ A) (fun j => D (FreeGroup.of j))
      (Alexander.foxRow χ w) = D w := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 => rw [Alexander.foxRow_one, map_zero, h1]
    | of a => rw [Alexander.foxRow_of, Fintype.linearCombination_apply_single, one_smul]
    | inv_of a ha =>
      have h := hD (FreeGroup.of a)⁻¹ (FreeGroup.of a)
      rw [inv_mul_cancel, h1] at h
      rw [Alexander.foxRow_inv, map_neg, map_smul, ha]
      exact (eq_neg_of_add_eq_zero_left h.symm).symm
    | mul u v hu hv => rw [Alexander.foxRow_mul, map_add, map_smul, hu, hv, hD]
  rw [relations, Submodule.span_le, Set.range_subset_iff]
  exact forall_congr' fun i => by rw [SetLike.mem_coe, LinearMap.mem_ker, key]

/-- The linear map `x_j ↦ χ x_j - 1`, whose kernel modulo the relations is the Alexander invariant,
kills the relations exactly when `χ` is defined on the presented group. -/
theorem relations_le_ker_sub_one_iff [Fintype α] :
    relations χ r ≤ LinearMap.ker (Fintype.linearCombination (MonoidAlgebra ℤ A) fun j =>
      MonoidAlgebra.of ℤ A (χ (FreeGroup.of j)) - 1) ↔ ∀ i, χ (r i) = 1 := by
  rw [relations_le_ker_iff χ r (fun w => MonoidAlgebra.of ℤ A (χ w) - 1) fun u v => by
    rw [smul_eq_mul, mul_sub, map_mul, map_mul, mul_one, sub_add_sub_cancel']]
  refine forall_congr' fun i => ?_
  rw [sub_eq_zero, ← map_one (MonoidAlgebra.of ℤ A)]
  exact MonoidAlgebra.of_injective.eq_iff

/-- The relations are the row space of the library's Alexander matrix, for the abelianisation of the
presented group. -/
theorem relations_eq_range_vecMulLinear [Fintype ι] :
    relations (Abelianization.of.comp (PresentedGroup.mk (Set.range r))) r =
      LinearMap.range (Alexander.matrix r).vecMulLinear := by
  rw [range_vecMulLinear]
  rfl

end General

section Trefoil

/-- The relator `x y x y⁻¹ x⁻¹ y⁻¹` of the group of the trefoil. -/
abbrev trefoil : Unit → FreeGroup (Fin 2) := fun _ =>
  FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
    (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹

/-- The homomorphism that sends both generators to the generator `t` of the infinite cyclic
group. -/
abbrev toInt : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift fun _ => Multiplicative.ofAdd 1

/-- The row of the trefoil relator is `(1 - t + t²) (x - y)`. -/
theorem foxRow_trefoil (t : MonoidAlgebra ℤ (Multiplicative ℤ))
    (ht : t = MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd 1)) :
    Alexander.foxRow toInt (trefoil ()) = (1 - t + t ^ 2) • ![1, -1] := by
  have hx : ∀ i, MonoidAlgebra.of ℤ (Multiplicative ℤ) (toInt (FreeGroup.of i)) = t := fun i => by
    rw [ht, FreeGroup.lift_apply_of]
  have key : ∀ u v, toInt u = toInt v →
      Alexander.foxRow toInt (u * v⁻¹) = Alexander.foxRow toInt u - Alexander.foxRow toInt v := by
    intro u v h
    rw [Alexander.foxRow_mul, Alexander.foxRow_inv, smul_neg, smul_smul, ← map_mul, h, ← map_mul,
      mul_inv_cancel, map_one, map_one, one_smul, sub_eq_add_neg]
  rw [trefoil, key _ _ (by simp only [map_mul, FreeGroup.lift_apply_of])]
  simp only [Alexander.foxRow_mul, Alexander.foxRow_of, map_mul, hx]
  ext1 i
  fin_cases i <;> simp <;> ring

/-- The Alexander module of the trefoil has one relation, `(1 - t + t²) (x - y) = 0`. -/
theorem mem_relations_trefoil (t : MonoidAlgebra ℤ (Multiplicative ℤ))
    (ht : t = MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd 1))
    (v : Fin 2 → MonoidAlgebra ℤ (Multiplicative ℤ)) :
    v ∈ relations toInt trefoil ↔ ∃ c, v = (c * (1 - t + t ^ 2)) • ![1, -1] := by
  rw [relations, show (fun i => Alexander.foxRow toInt (trefoil i)) = fun _ => _ from
    funext fun _ => foxRow_trefoil t ht, Set.range_const, Submodule.mem_span_singleton]
  exact exists_congr fun c => by rw [smul_smul, eq_comm]

/-- The difference of the two generators is not a relation for the trefoil, so its Alexander module
is not that of the unknot. -/
theorem notMem_relations_trefoil : ![1, -1] ∉ relations toInt trefoil := by
  intro h
  obtain ⟨c, hc⟩ := (mem_relations_trefoil _ rfl _).1 h
  obtain ⟨φ, hφ⟩ : ∃ φ : MonoidAlgebra ℤ (Multiplicative ℤ) →ₐ[ℤ] ZMod 3,
      φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd 1)) = -1 :=
    ⟨MonoidAlgebra.lift ℤ (ZMod 3) _ ((Units.coeHom (ZMod 3)).comp (zpowersHom _ (-1))), by
      rw [MonoidAlgebra.lift_of]
      simp⟩
  have h0 := congrArg φ (congrFun hc 0)
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_mul, map_add, map_sub, map_pow, hφ,
    Matrix.cons_val_zero, map_one, show (1 - -1 + (-1) ^ 2 : ZMod 3) = 0 by decide, mul_zero,
    zero_mul] at h0
  exact one_ne_zero h0

end Trefoil

/-- The infinite cyclic group presented by `x² y`, with `x` sent to `t` and `y` to `t⁻²`: the
relation is `(1 + t) x + t² y = 0`. -/
theorem mem_relations_cyclic :
    ![1 + MonoidAlgebra.single (Multiplicative.ofAdd 1) 1,
      MonoidAlgebra.single (Multiplicative.ofAdd 2) 1] ∈
        relations (FreeGroup.lift ![Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (-2)])
          fun _ : Unit => FreeGroup.of 0 * FreeGroup.of 0 * FreeGroup.of 1 := by
  refine Submodule.subset_span ⟨(), funext fun j => ?_⟩
  simp only [Alexander.foxRow_mul, Alexander.foxRow_of, map_mul, FreeGroup.lift_apply_of]
  fin_cases j
  · simp [MonoidAlgebra.of_apply]
  · simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]
    rfl

end Published2.AlexanderModule.RelationsSanity
