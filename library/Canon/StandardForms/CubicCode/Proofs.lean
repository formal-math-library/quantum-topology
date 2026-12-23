import Canon.Lemmas.StandardForms.CubicCode.Logical
import Canon.StandardForms.CubicCode.Proofs.Corners
import Canon.StandardForms.CubicCode.Statements

/-!
# Haah's cubic code on the infinite lattice: proof

The commutation of the generators and their behaviour under translations come from the lemmas of
the finite torus and of the excitations on `ℤ³`; point and line operators are excluded by
reading commutation as the vanishing of two syndromes.
-/

namespace StandardForms

namespace CubicCode

open Quantum Quantum.CubicCode

-- The statement takes the operations of `ZMod 2` from its commutative ring, not from its field.
attribute [local instance 2000] CommSemiring.toSemiring CommRing.toCommSemiring CommRing.toRing
  ZMod.commRing

/-- A translation carries each generator to the one at the moved site. -/
theorem mapDomain_generator (v w : Fin 3 → ℤ) :
    (generator (Sum.inl v)).mapDomain (Prod.map (· + w) id) = generator (Sum.inl (v + w)) ∧
      (generator (Sum.inr v)).mapDomain (Prod.map (· + w) id) = generator (Sum.inr (v + w)) := by
  have hinj : Function.Injective (Prod.map (· + w) id : Qubit ℤ → Qubit ℤ) :=
    (add_left_injective w).prodMap Function.injective_id
  constructor <;> ext q <;> obtain ⟨u, j⟩ := q <;>
    rw [show ((u, j) : Qubit ℤ) = Prod.map (· + w) id (u - w, j) by simp,
      Finsupp.mapDomain_apply hinj]
  all_goals simp [generator, ← xPattern_translate v w, ← zPattern_translate v w]

/-- **Haah's cubic code is a commuting translation-invariant stabilizer code on `ℤ³`.**

Route: direct; the page asserts its Conditions 2 to 4 for Code 1 and proves none of them here.
Commutation of the generators is `Quantum.CubicCode.pauliForm_generator_generator`; the corners
and translations are those of the proof on the torus (`xPattern_ne_zero_subset`,
`xPattern_translate` and the same for `zPattern`), with the corner products evaluated
(`sum_corners_inl`, `sum_corners_inr`); commutation with a generator is a syndrome
(`sum_generator_inl`, `sum_generator_inr`), which two well-chosen cubes show to be non-zero for
a point and a finite check of the corners of one cube for each direction of period one
(`eq_zero_of_site`, `eq_zero_of_line`). -/
theorem isCubicCode_proved :
    (∀ s t, pauliForm (generator s) (generator t) = 0) ∧
    (∀ v w : Fin 3 → ℤ,
      (generator (Sum.inl v)).mapDomain (Prod.map (· + w) id) = generator (Sum.inl (v + w)) ∧
      (generator (Sum.inr v)).mapDomain (Prod.map (· + w) id) = generator (Sum.inr (v + w))) ∧
    (∀ w : Fin 3 → ℤ,
      (AddSubgroup.closure (Set.range generator)).map
          (Finsupp.mapDomain.addMonoidHom (Prod.map (· + w) id)) =
        AddSubgroup.closure (Set.range generator)) ∧
    (∀ v : Fin 3 → ℤ,
      (∀ q ∈ (generator (Sum.inl v)).support,
        ∃ a : Fin 3 → Fin 2, q.1 = v + fun i => ((a i : ℕ) : ℤ)) ∧
      (∀ j : Fin 2,
        ∑ a : Fin 3 → Fin 2, generator (Sum.inl v) (v + fun i => ((a i : ℕ) : ℤ), j) = 0) ∧
      (∀ q ∈ (generator (Sum.inr v)).support,
        ∃ a : Fin 3 → Fin 2, q.1 = v - fun i => ((a i : ℕ) : ℤ)) ∧
      ∀ j : Fin 2,
        ∑ a : Fin 3 → Fin 2, generator (Sum.inr v) (v - fun i => ((a i : ℕ) : ℤ), j) = 0) ∧
    (∀ (l : PauliVector (Qubit ℤ)) (p : Fin 3 → ℤ),
      (∀ q, q.1 ≠ p → l q = 0) → CommutesWithStabilizer l → l = 0) ∧
    ∀ d ∈ ([![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
        ![1, 1, 0], ![1, -1, 0], ![1, 0, 1], ![1, 0, -1], ![0, 1, 1], ![0, 1, -1],
        ![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1]] : List (Fin 3 → ℤ)),
      ∀ (l : PauliVector (Qubit ℤ)) (p : Fin 3 → ℤ),
        (∀ q, (∀ t : ℤ, q.1 ≠ p + t • d) → l q = 0) →
        (∀ q, l (q.1 + d, q.2) = l q) →
        CommutesWithStabilizer l → l = 0 := by
  refine ⟨pauliForm_generator_generator, mapDomain_generator, fun w => ?_,
    fun v => ⟨?_, sum_corners_inl v, ?_, sum_corners_inr v⟩,
    fun l p hp h => eq_zero_of_site (fun q hq => by_contra fun hne => hq (hp q hne)) h,
    fun d hd l p hl hinv h => ?_⟩
  · rw [AddMonoidHom.map_closure, ← Set.range_comp]
    refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨t | t, rfl⟩
      exacts [⟨Sum.inl (t + w), ((mapDomain_generator t w).1).symm⟩,
        ⟨Sum.inr (t + w), ((mapDomain_generator t w).2).symm⟩]
    · rintro ⟨t | t, rfl⟩
      exacts [⟨Sum.inl (t - w), by simpa using (mapDomain_generator (t - w) w).1⟩,
        ⟨Sum.inr (t - w), by simpa using (mapDomain_generator (t - w) w).2⟩]
  · exact fun q hq => xPattern_ne_zero_subset v q fun h0 => by simp [generator, h0] at hq
  · exact fun q hq => zPattern_ne_zero_subset v q fun h0 => by simp [generator, h0] at hq
  · have hb : ∀ d ∈ ([![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
        ![1, 1, 0], ![1, -1, 0], ![1, 0, 1], ![1, 0, -1], ![0, 1, 1], ![0, 1, -1],
        ![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1]] : List (Fin 3 → ℤ)),
        (∀ i, |d i| ≤ 1) ∧ d ≠ 0 := by decide +kernel
    refine eq_zero_of_line (c := p) (hb d hd).1 (hb d hd).2 (fun q hq => ?_)
      (fun u j => hinv (u, j)) h
    by_contra hne
    exact hq (hl q fun t ht => hne ⟨t, ht⟩)

end CubicCode

end StandardForms
