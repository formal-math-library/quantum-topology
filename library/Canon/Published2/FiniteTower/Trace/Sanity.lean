import Canon.Lemmas.Links2.FiniteTower.Matrices
import Canon.Published2.FiniteTower.Trace

/-!
# Tests for the trace on the union of a tower

* It is the only linear functional with the given restrictions, and it is faithful.
* On the union of the algebras of `k ^ n × k ^ n` matrices it is the only tracial state, and takes
  the value `k ^ (-n)` at a minimal projection of the algebra `n`.
-/

namespace Published2.FiniteTower.TraceSanity

open scoped ComplexOrder

variable (T : FiniteTower)

/-- The restriction to an algebra of the tower is its trace, and no other functional has these
restrictions. -/
theorem eq_unionTrace_iff (f : T.Union →ₗ[ℂ] ℂ) :
    f = T.unionTrace.toLinearMap ↔ ∀ n a, f (T.toUnion n a) = T.tr n a := by
  refine ⟨fun h n a => by rw [h]; rfl, fun h => LinearMap.ext fun x => ?_⟩
  obtain ⟨n, a, rfl⟩ := exists_toUnion x
  exact h n a

/-- The trace on the union is faithful. -/
theorem eq_zero_of_unionTrace {x : T.Union} (h : T.unionTrace (star x * x) = 0) : x = 0 := by
  obtain ⟨n, a, rfl⟩ := exists_toUnion x
  by_contra ha
  refine ((T.isFaithfulTracialState n).2.2.2 a fun h => ha (by rw [h, map_zero])).ne' ?_
  rw [← map_star, ← map_mul] at h
  exact h

/-- The union of the algebras of `k ^ n × k ^ n` matrices has only one tracial state. -/
theorem eq_unionTrace_matrices (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (σ : TracialState (matrices ι).Union) :
    σ.toLinearMap = (matrices ι).unionTrace.toLinearMap := by
  refine (eq_unionTrace_iff _ _).2 fun n a => ?_
  let f : (matrices ι).Level n →ₗ[ℂ] ℂ :=
    σ.toLinearMap ∘ₗ ((matrices ι).toUnion n).toAlgHom.toLinearMap
  have h := eq_tr_matrices ι (f := f) (fun a b => by simpa [f] using σ.map_mul_comm _ _) a
  simpa [f, σ.map_one] using h

/-- The value at a diagonal matrix unit of the algebra `n` is `k ^ (-n)`. -/
theorem unionTrace_single (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (n : ℕ)
    (w : Fin n → ι) :
    (matrices ι).unionTrace ((matrices ι).toUnion n (Matrix.single w w (1 : ℂ))) =
      ((Fintype.card ι : ℂ) ^ n)⁻¹ := by
  refine (MatrixTower.tr_apply ι n _).trans ?_
  simp

end Published2.FiniteTower.TraceSanity
