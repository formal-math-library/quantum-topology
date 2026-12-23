import Canon.RepresentationTheory.QuantumGroup.PBW


noncomputable section

namespace RootPairing

variable {ι R M N : Type*} [Field R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N}

def InvariantForm.rootLengthConstant (B : P.InvariantForm) (i : ι) : R :=
  B.form (P.root i) (P.root i) / 2

namespace InvariantForm

variable (B : P.InvariantForm)

theorem two_mul_rootLengthConstant [NeZero (2 : R)] (i : ι) :
    2 * B.rootLengthConstant i = B.form (P.root i) (P.root i) := by
  rw [rootLengthConstant, mul_div_cancel₀ _ two_ne_zero]

theorem rootLengthConstant_ne_zero [NeZero (2 : R)] (i : ι) : B.rootLengthConstant i ≠ 0 :=
  div_ne_zero (B.ne_zero i) two_ne_zero

theorem form_root_root_eq_pairing_mul_rootLengthConstant [NeZero (2 : R)] (i j : ι) :
    B.form (P.root i) (P.root j) = P.pairing i j * B.rootLengthConstant j := by
  have h := B.two_mul_apply_root_root i j
  rw [rootLengthConstant, mul_div_assoc']
  rw [eq_div_iff two_ne_zero, mul_comm, ← h]

theorem rootLengthConstant_reflectionPerm (i j : ι) :
    B.rootLengthConstant (P.reflectionPerm i j) = B.rootLengthConstant j := by
  rw [rootLengthConstant, rootLengthConstant, root_reflectionPerm,
    apply_reflection_reflection]

theorem rootLengthConstant_mem_of_shortest_eq_two [LinearOrder R] [IsStrictOrderedRing R] [Finite ι]
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] {B : P.InvariantForm}
    (hB : ∀ i, (∀ j, B.form (P.root i) (P.root i) ≤ B.form (P.root j) (P.root j)) →
      B.form (P.root i) (P.root i) = 2)
    (i : ι) :
    B.rootLengthConstant i ∈ ({1, 2, 3} : Set R) := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨k, hk⟩ := Finite.exists_min fun j => B.form (P.root j) (P.root j)
  have hk2 : B.form (P.root k) (P.root k) = 2 := hB k hk
  have hki := hk i
  rw [hk2] at hki
  rcases B.apply_eq_or i k with h | h | h | h | h <;> rw [hk2] at h
  · left
    rw [rootLengthConstant, h]
    norm_num
  · right; left
    rw [rootLengthConstant, h]
    norm_num
  · right; right
    rw [rootLengthConstant, h]
    norm_num
  · exfalso
    linarith
  · exfalso
    linarith

end InvariantForm

end RootPairing
