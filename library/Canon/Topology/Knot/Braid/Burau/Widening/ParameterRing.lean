import Canon.Topology.Knot.Braid.Burau


namespace BraidGroup

theorem lkbWidth_two_not_isUnit : ¬ IsUnit (2 : ℤ) := by
  rw [Int.isUnit_iff]
  omega

theorem lkbGenerator_int_two_one_apply :
    lkbGenerator (n := 2) (2 : ℤ) 1 ⟨0, by omega⟩ (lkbBasis ℤ 0 1) = (4 : ℤ) • lkbBasis ℤ 0 1 := by
  rw [lkbBasis, dif_pos (show 0 < 1 ∧ 1 < 2 from ⟨by omega, by omega⟩), lkbGenerator,
    Finsupp.linearCombination_single, one_smul]
  simp [lkbImage, lkbBasis]

theorem lkbGenerator_int_two_one_not_isUnit :
    ¬ IsUnit (lkbGenerator (n := 2) (2 : ℤ) 1 ⟨0, by omega⟩) := by
  intro h
  obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.1 h
  let p : LKBIndex 2 := ⟨(0, 1), by decide⟩
  have hp : ∀ a : LKBIndex 2, a = p := by
    rintro ⟨⟨i, j⟩, hij⟩
    fin_cases i <;> fin_cases j <;> first | rfl | simp at hij
  have key : lkbGenerator (n := 2) (2 : ℤ) 1 ⟨0, by omega⟩ (Finsupp.single p 1) =
      (4 : ℤ) • Finsupp.single p 1 := by
    have h4 := lkbGenerator_int_two_one_apply
    rw [lkbBasis, dif_pos (show 0 < 1 ∧ 1 < 2 from ⟨by omega, by omega⟩)] at h4
    exact h4
  have hf : ∀ y : LKBIndex 2 →₀ ℤ,
      lkbGenerator (n := 2) (2 : ℤ) 1 ⟨0, by omega⟩ y = (4 : ℤ) • y := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, smul_add]
    | single a b => rw [hp a, ← Finsupp.smul_single_one, map_smul, key, smul_comm]
  have h1 := congrArg (fun F : Module.End ℤ (LKBIndex 2 →₀ ℤ) => F (Finsupp.single p 1) p) hg
  simp only [Module.End.mul_apply, hf, Finsupp.smul_apply, smul_eq_mul, Module.End.one_apply,
    Finsupp.single_eq_same] at h1
  omega

noncomputable def lkbZero : LawrenceKrammerBigelowRep 0 where
  rep := 1
  rep_sigma k := absurd k.isLt (by omega)

theorem lkbZero_excluded : ¬ (1 ≤ 0) ∧ IsEmpty (LKBIndex 0) :=
  ⟨by omega, ⟨fun p => p.1.1.elim0⟩⟩

theorem lkRing_q_t_isUnit :
    IsUnit (MonoidAlgebra.of ℤ LKMonomial LKMonomial.q) ∧
      IsUnit (MonoidAlgebra.of ℤ LKMonomial LKMonomial.t) :=
  ⟨(Group.isUnit _).map _, (Group.isUnit _).map _⟩

end BraidGroup
