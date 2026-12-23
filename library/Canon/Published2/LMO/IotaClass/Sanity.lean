import Canon.Lemmas.LMO.PairClosure
import Canon.Lemmas.LMO.UnknotSeries
import Canon.Lemmas.LMO.UnknotUnit
import Canon.LMO.IotaCompleted
import Canon.Published2.LMO.IotaClass

/-!
# Tests for the class `[ι_n(z)]` of a formal series of chord diagrams

* It is `ι_n` followed by the projection: on a series with finitely many terms it is the class of
  `ι_n` of their sum, and on every series it is the class of the terms of degree at most `n` of the
  image under `ι_n` on the completions.
* The invariants `Ω_n` of Le, Murakami and Ohtsuki are formed from these classes.
* Values: the modified Kontsevich integral of the unknot with framing `f` goes to
  `-f + (f² + 2)/48 θ` for `n = 1`, and to a unit for every `n` when `f` is not zero.
* What fails: for `n ≥ 1` a series without terms of at least `nk` chords goes to zero, so the
  diagram without chords does not go to the empty graph; and terms with more than `n(k + 1)` chords
  have no influence, so the map is not injective.
-/

noncomputable section

namespace Published2.LMO.IotaClassSanity

open Jacobi _root_.LMO

open scoped Manifold

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-! ### The map `ι_n` followed by the projection -/

/-- A term with fewer than `nk` chords goes to zero under `ι_n`. -/
theorem iota_term_eq_zero {n k d : ℕ} (z : ChordDiagram.Space.Completed R k) (hd : d < n * k) :
    iota R n k (z.term d) = 0 :=
  iota_eq_zero_of_mem_degree_lt R _ n k hd (z d).2

/-- A term with more than `n(k + 1)` chords goes to graphs of degree greater than `n`. -/
theorem mk_iota_term_eq_zero {n k d : ℕ} (z : ChordDiagram.Space.Completed R k)
    (hd : n * (k + 1) < d) : Space.Truncated.mk R n (iota R n k (z.term d)) = 0 := by
  refine Space.Truncated.mk_eq_zero_of_mem R ?_ (iota_mem_trivalentPart R _ n k (z d).2)
  have h1 : n * (k + 1) = n * k + n := Nat.mul_succ n k
  have h2 : 2 * n * k = 2 * (n * k) := Nat.mul_assoc 2 n k
  omega

/-- On a series with finitely many terms, which stands for the combination of chord diagrams that
is their sum, the value is the class of `ι_n` of this combination. -/
theorem iotaClass_of_finite (n k N : ℕ) (z : ChordDiagram.Space.Completed R k)
    (hz : ∀ d, N ≤ d → z.term d = 0) :
    iotaClass R n k z = Space.Truncated.mk R n (iota R n k (∑ d ∈ Finset.range N, z.term d)) := by
  have key (M : ℕ) (hM : n * (k + 1) + 1 ≤ M) : iotaClass R n k z =
      Space.Truncated.mk R n (iota R n k (∑ d ∈ Finset.range M, z.term d)) := by
    rw [← Finset.sum_range_add_sum_Ico _ hM, map_add, map_add, map_sum, map_sum (iota R n k)
      _ (Finset.Ico _ _), map_sum (Space.Truncated.mk R n) _ (Finset.Ico _ _), Finset.sum_eq_zero
      (s := Finset.Ico _ _), add_zero]
    · rfl
    · exact fun d hd => mk_iota_term_eq_zero R z (Nat.lt_of_succ_le (Finset.mem_Ico.mp hd).1)
  rw [key (max N (n * (k + 1) + 1)) (le_max_right _ _),
    ← Finset.sum_range_add_sum_Ico _ (le_max_left N (n * (k + 1) + 1)),
    Finset.sum_eq_zero (s := Finset.Ico _ _) fun d hd => hz d (Finset.mem_Ico.mp hd).1, add_zero]

/-- On every series with complex coefficients the value is the class of the sum of the terms of
degree at most `n` of the image under the map `ι_n` on the completions. -/
theorem iotaClass_eq_mk_iotaCompleted (n k : ℕ) (z : ChordDiagram.Space.Completed ℂ k) :
    iotaClass ℂ n k z = Space.Truncated.mk ℂ n (∑ e ∈ Finset.range (n + 1),
      GradedCompletion.component (Space.degreePart ℂ) e (iotaCompleted n k z)) := by
  have h (e : ℕ) : GradedCompletion.component (Space.degreePart ℂ) e (iotaCompleted n k z) =
      iota ℂ n k (z.term (n * k + e)) :=
    PowerSeries.coeff_mk e fun e => iota ℂ n k (z (n * k + e))
  change Space.Truncated.mk ℂ n (∑ d ∈ Finset.range (n * (k + 1) + 1), iota ℂ n k (z.term d)) = _
  rw [Finset.sum_congr rfl fun e _ => h e, show n * (k + 1) + 1 = n * k + (n + 1) by ring,
    Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range (n * k)) fun d hd =>
      iota_term_eq_zero ℂ z (Finset.mem_range.mp hd), zero_add]

/-! ### The invariants `Ω_n` -/

/-- The element `Ω_n(L)` of a framed link `L` with `k` components is formed from the classes of the
modified Kontsevich integrals of `L` and of the unknots with framings `1` and `-1`. -/
theorem omega_eq (n k : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    omega n L =
      Ring.inverse (iotaClass ℂ n 1 (modifiedIntegral (omega.unknot 1))) ^
          ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia *
        Ring.inverse (iotaClass ℂ n 1 (modifiedIntegral (omega.unknot (-1)))) ^
          ((L.toSphere.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia *
        iotaClass ℂ n k (modifiedIntegral L) :=
  rfl

/-! ### Values -/

/-- For `n = 1` the modified Kontsevich integral of the unknot with framing `f` goes to `-f` times
the empty graph plus `(f² + 2)/48` times the theta graph. -/
theorem iotaClass_one_unknot (f : ℤ) :
    iotaClass ℂ 1 1 (modifiedIntegral (omega.unknot f)) = Space.Truncated.mk ℂ 1
      ((-(f : ℂ)) • 1 + (((f : ℂ) ^ 2 + 2) / 48) • Diagram.theta.cls ℂ) :=
  _root_.LMO.iotaClass_one_unknot f

/-- For every `n` the modified Kontsevich integral of the unknot with a framing that is not zero
goes to a unit. -/
theorem isUnit_iotaClass_unknot (n : ℕ) {f : ℤ} (hf : f ≠ 0) :
    IsUnit (iotaClass ℂ n 1 (modifiedIntegral (omega.unknot f))) :=
  _root_.LMO.isUnit_iotaClass_unknot n hf

/-! ### What fails -/

/-- A series on `k` circles whose terms all have fewer than `nk` chords goes to zero. -/
theorem iotaClass_eq_zero_of_few_chords (n k : ℕ) (z : ChordDiagram.Space.Completed R k)
    (hz : ∀ d, n * k ≤ d → z.term d = 0) : iotaClass R n k z = 0 := by
  rw [iotaClass_of_finite R n k (n * k) z hz, map_sum, Finset.sum_eq_zero fun d hd =>
    iota_term_eq_zero R z (Finset.mem_range.mp hd), map_zero]

/-- A series on `k` circles whose terms all have more than `n(k + 1)` chords goes to zero. -/
theorem iotaClass_eq_zero_of_many_chords (n k : ℕ) (z : ChordDiagram.Space.Completed R k)
    (hz : ∀ d, d ≤ n * (k + 1) → z.term d = 0) : iotaClass R n k z = 0 := by
  change Space.Truncated.mk R n (∑ d ∈ Finset.range (n * (k + 1) + 1), iota R n k (z.term d)) = 0
  rw [Finset.sum_eq_zero fun d hd => by rw [hz d (Nat.le_of_lt_succ (Finset.mem_range.mp hd)),
    map_zero], map_zero]

end Published2.LMO.IotaClassSanity

end
