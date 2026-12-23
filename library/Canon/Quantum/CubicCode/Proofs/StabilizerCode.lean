import Canon.Lemmas.CubicCode.Commute
import Canon.Lemmas.Quantum.CSSCodeDimension
import Canon.Lemmas.Quantum.StringSupport
import Canon.Quantum.CubicCode.Statements
import Mathlib.Tactic.FinCases

/-!
# Haah's cubic code is a commuting translation-invariant stabilizer code: proof
-/

namespace Quantum

namespace CubicCode

section Pattern

variable {R : Type*}

/-- A non-zero bit in a sum of single qubits of one label belongs to one of the listed sites. -/
theorem exists_offset_of_sum_single_ne_zero [Ring R] (l : List (Fin 3 → R)) (v p : Fin 3 → R)
    (i j : Fin 2)
    (h : (l.map fun o => Finsupp.single ((v + o, i) : Qubit R) (1 : ZMod 2)).sum (p, j) ≠ 0) :
    ∃ o ∈ l, p = v + o := by
  induction l with
  | nil => simp at h
  | cons o l ih =>
    rw [List.map_cons, List.sum_cons, Finsupp.add_apply] at h
    by_cases ho : p = v + o
    · exact ⟨o, List.mem_cons_self, ho⟩
    · rw [Finsupp.single_eq_of_ne (fun he => ho (congrArg Prod.fst he)), zero_add] at h
      obtain ⟨o', ho', hp⟩ := ih h
      exact ⟨o', List.mem_cons_of_mem _ ho', hp⟩

/-- The qubits of the `X`-type generator at `v` lie at the corners `v + a`, `a ∈ {0, 1}³`. -/
theorem xPattern_ne_zero_subset [Ring R] (v : Fin 3 → R) (q : Qubit R) (h : xPattern v q ≠ 0) :
    ∃ a : Fin 3 → Fin 2, q.1 = v + fun i => ((a i : ℕ) : R) := by
  obtain ⟨p, k⟩ := q
  rw [xPattern, Finsupp.finsetSum_apply] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨o, ho, hp⟩ := exists_offset_of_sum_single_ne_zero _ v p j k hj
  have key : ∃ a : Fin 3 → Fin 2, o = fun i => ((a i : ℕ) : R) := by
    fin_cases j <;> simp [xOffsets] at ho <;>
      rcases ho with rfl | rfl | rfl | rfl
    all_goals first
      | (refine ⟨![0, 0, 0], ?_⟩; funext i; fin_cases i <;> simp; done)
      | (refine ⟨![1, 0, 0], ?_⟩; funext i; fin_cases i <;> simp; done)
      | (refine ⟨![0, 1, 0], ?_⟩; funext i; fin_cases i <;> simp; done)
      | (refine ⟨![0, 0, 1], ?_⟩; funext i; fin_cases i <;> simp; done)
      | (refine ⟨![1, 1, 0], ?_⟩; funext i; fin_cases i <;> simp; done)
      | (refine ⟨![0, 1, 1], ?_⟩; funext i; fin_cases i <;> simp; done)
      | (refine ⟨![1, 0, 1], ?_⟩; funext i; fin_cases i <;> simp)
  obtain ⟨a, rfl⟩ := key
  exact ⟨a, hp⟩

/-- The qubits of the `Z`-type generator at `v` lie at the corners `v - a`, `a ∈ {0, 1}³`. -/
theorem zPattern_ne_zero_subset [Ring R] (v : Fin 3 → R) (q : Qubit R) (h : zPattern v q ≠ 0) :
    ∃ a : Fin 3 → Fin 2, q.1 = v - fun i => ((a i : ℕ) : R) := by
  obtain ⟨p, k⟩ := q
  rw [zPattern, Finsupp.finsetSum_apply] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨o, ho, hp⟩ := exists_offset_of_sum_single_ne_zero _ v p j k hj
  have key : ∃ a : Fin 3 → Fin 2, o = -fun i => ((a i : ℕ) : R) := by
    fin_cases j <;> simp [zOffsets] at ho <;>
      rcases ho with rfl | rfl | rfl | rfl
    all_goals first
      | (refine ⟨![0, 0, 0], ?_⟩; funext i; fin_cases i <;> simp; done)
      | (refine ⟨![1, 0, 0], ?_⟩; funext i; fin_cases i <;> simp; done)
      | (refine ⟨![0, 1, 0], ?_⟩; funext i; fin_cases i <;> simp; done)
      | (refine ⟨![0, 0, 1], ?_⟩; funext i; fin_cases i <;> simp; done)
      | (refine ⟨![1, 1, 0], ?_⟩; funext i; fin_cases i <;> simp; done)
      | (refine ⟨![0, 1, 1], ?_⟩; funext i; fin_cases i <;> simp; done)
      | (refine ⟨![1, 0, 1], ?_⟩; funext i; fin_cases i <;> simp)
  obtain ⟨a, rfl⟩ := key
  exact ⟨a, by rw [sub_eq_add_neg]; exact hp⟩

/-- The `X`-type and the `Z`-type patterns overlap evenly. -/
theorem xPattern_dotProduct_zPattern [CommRing R] [Fintype R] [DecidableEq R]
    (v u : Fin 3 → R) : (⇑(xPattern v) : Qubit R → ZMod 2) ⬝ᵥ ⇑(zPattern u) = 0 := by
  have h := _root_.CubicCode.sum_single_dotProduct_offsets_eq_zero
    ([0, Pi.single 0 1 + Pi.single 1 1, Pi.single 1 1 + Pi.single 2 1,
      Pi.single 2 1 + Pi.single 0 1] : List (Fin 3 → R))
    [0, Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] u v
  simpa [xPattern, zPattern, xOffsets, zOffsets, Fin.sum_univ_two, Finsupp.single_eq_pi_single,
    sub_eq_add_neg, neg_add, add_assoc, -neg_add_rev] using h

/-- Moving a sum of single qubits of one label by `w`. -/
theorem sum_single_translate [Ring R] (l : List (Fin 3 → R)) (v w p : Fin 3 → R) (i j : Fin 2) :
    (l.map fun o => Finsupp.single ((v + o, i) : Qubit R) (1 : ZMod 2)).sum (p - w, j) =
      (l.map fun o => Finsupp.single ((v + w + o, i) : Qubit R) (1 : ZMod 2)).sum (p, j) := by
  classical
  induction l with
  | nil => simp
  | cons o l ih =>
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, ih]
    congr 1
    rw [Finsupp.single_apply, Finsupp.single_apply]
    refine if_congr ?_ rfl rfl
    simp only [Prod.mk.injEq]
    rw [eq_sub_iff_add_eq, add_right_comm]

/-- The `X`-type pattern moved by `w` is the pattern at the moved site. -/
theorem xPattern_translate [Ring R] (v w : Fin 3 → R) (q : Qubit R) :
    xPattern v (q.1 - w, q.2) = xPattern (v + w) q := by
  simp only [xPattern, Finsupp.finsetSum_apply, sum_single_translate]

/-- The `Z`-type pattern moved by `w` is the pattern at the moved site. -/
theorem zPattern_translate [Ring R] (v w : Fin 3 → R) (q : Qubit R) :
    zPattern v (q.1 - w, q.2) = zPattern (v + w) q := by
  simp only [zPattern, Finsupp.finsetSum_apply, sum_single_translate]

end Pattern

/-- The code space of the stabilizer group of the cubic code is the common fixed space of the cube
terms. -/
theorem stabilizerCodeSpace_stabilizerGroup (L : ℕ) [NeZero L] :
    stabilizerCodeSpace (stabilizerGroup L) = codeSpace L := by
  ext ψ
  simp only [stabilizerCodeSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff, one_smul]
  refine ⟨fun h => ⟨fun v => ?_, fun v => ?_⟩, fun hψ s hs => ?_⟩
  · exact h ⟨xTerm L v, _root_.CubicCode.pauliXString_mem_unitary _⟩
      (Subgroup.subset_closure (Or.inl ⟨v, rfl⟩))
  · exact h ⟨zTerm L v, _root_.CubicCode.pauliZString_mem_unitary _⟩
      (Subgroup.subset_closure (Or.inr ⟨v, rfl⟩))
  · refine _root_.CubicCode.apply_eq_self_of_mem_closure (ψ := ψ) ?_ hs
    rintro a (⟨v, ha⟩ | ⟨v, ha⟩) <;> rw [ha]
    exacts [hψ.1 v, hψ.2 v]

/-- **Haah's cubic code is a commuting translation-invariant stabilizer code.** The strings of the
two patterns commute because the patterns overlap evenly, and the indicator of the span of the
`X`-type patterns is a non-zero vector fixed by all of them, hence by the group that they
generate.

Route: direct. The source turns the commutation of the generators at every relative position into
linear equations on the commutation relations of the corner operators, and finds this code among
their solutions by an exhaustive search; neither is used. Here the overlaps are paired by
exchanging the two offset lists (`CubicCode.sum_single_dotProduct_offsets_eq_zero`). That the code
space is not zero, and so `-I` not in the group, is shown by an explicit vector that all the cube
terms fix (`Quantum.exists_ne_zero_forall_string_eq_self`); the source takes it for granted. -/
theorem isStabilizerCode_proved (L : ℕ) [NeZero L] :
    (∀ v : Fin 3 → ZMod L,
      support (L := fun _ : Qubit (ZMod L) => ZMod 2) (xTerm L v) ⊆
        {q | ∃ a : Fin 3 → Fin 2, q.1 = v + fun i => ((a i : ℕ) : ZMod L)} ∧
      support (L := fun _ : Qubit (ZMod L) => ZMod 2) (zTerm L v) ⊆
        {q | ∃ a : Fin 3 → Fin 2, q.1 = v - fun i => ((a i : ℕ) : ZMod L)}) ∧
    (∀ v w : Fin 3 → ZMod L,
      relabel (Equiv.prodCongr (Equiv.addRight w) (Equiv.refl (Fin 2))) (xTerm L v) =
        xTerm L (v + w) ∧
      relabel (Equiv.prodCongr (Equiv.addRight w) (Equiv.refl (Fin 2))) (zTerm L v) =
        zTerm L (v + w)) ∧
    (∀ u v : Fin 3 → ZMod L, Commute (xTerm L u) (xTerm L v) ∧
      Commute (zTerm L u) (zTerm L v) ∧ Commute (xTerm L u) (zTerm L v)) ∧
    IsStabilizerGroup (stabilizerGroup L) ∧
    stabilizerCodeSpace (stabilizerGroup L) = codeSpace L ∧
    codeSpace L ≠ ⊥ := by
  have hcomm : ∀ u v : Fin 3 → ZMod L, Commute (xTerm L u) (xTerm L v) ∧
      Commute (zTerm L u) (zTerm L v) ∧ Commute (xTerm L u) (zTerm L v) := fun u v =>
    ⟨commute_pauliXString _ _, commute_pauliZString _ _,
      commute_pauliXString_pauliZString (xPattern_dotProduct_zPattern u v)⟩
  obtain ⟨ψ₀, hψ₀, hx₀, hz₀⟩ := exists_ne_zero_forall_string_eq_self
    (fun v : Fin 3 → ZMod L => ⇑(xPattern v)) (fun v => ⇑(zPattern v))
    xPattern_dotProduct_zPattern
  refine ⟨fun v => ⟨?_, ?_⟩, fun v w => ⟨?_, ?_⟩, hcomm, ⟨?_, fun s hs t ht => ?_, ?_⟩, ?_, ?_⟩
  · exact fun q hq => xPattern_ne_zero_subset v q (support_pauliXString_subset _ hq)
  · exact fun q hq => zPattern_ne_zero_subset v q (support_pauliZString_subset _ hq)
  · rw [xTerm, xTerm, relabel_pauliXString]
    congr 1
    funext q
    rw [← xPattern_translate v w q]
    simp [sub_eq_add_neg, Prod.map]
  · rw [zTerm, zTerm, relabel_pauliZString]
    congr 1
    funext q
    rw [← zPattern_translate v w q]
    simp [sub_eq_add_neg, Prod.map]
  · rw [stabilizerGroup, Subgroup.closure_le]
    rintro u (⟨v, h⟩ | ⟨v, h⟩)
    · exact ⟨0, ⇑(xPattern v), 0, by rw [h, xTerm, pauliZString_zero, pow_zero, mul_one, one_smul]⟩
    · exact ⟨0, 0, ⇑(zPattern v), by rw [h, zTerm, pauliXString_zero, pow_zero, one_mul, one_smul]⟩
  · refine _root_.CubicCode.commute_of_mem_closure ?_ hs ht
    rintro a (⟨u, ha⟩ | ⟨u, ha⟩) b (⟨v, hb⟩ | ⟨v, hb⟩) <;>
      refine Subtype.ext ?_ <;> simp only [Submonoid.coe_mul] <;> rw [ha, hb]
    · exact (hcomm u v).1
    · exact (hcomm u v).2.2
    · exact (hcomm v u).2.2.symm
    · exact (hcomm u v).2.1
  · refine _root_.CubicCode.neg_one_notMem_closure_of_fixed hψ₀ ?_
    rintro a (⟨v, ha⟩ | ⟨v, ha⟩) <;> rw [ha]
    exacts [hx₀ v, hz₀ v]
  · exact stabilizerCodeSpace_stabilizerGroup L
  · exact (Submodule.ne_bot_iff _).2 ⟨ψ₀, ⟨hx₀, hz₀⟩, hψ₀⟩

end CubicCode

end Quantum
