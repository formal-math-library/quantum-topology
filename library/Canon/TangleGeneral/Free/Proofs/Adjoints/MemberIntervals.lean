import Canon.TangleGeneral.Free.Proofs.Adjoints.ChangeMember

/-!
# Moving the intervals of a member

A member is in the component of the same points and labels cut by intervals inside its own with
the same box.  So a member whose outer intervals are wide bands is in the component of the same
member cut by the bands of normal cells.

## Main results

* `TangleGeneral.Free.exists_setIntervals`: intervals moved inside the old ones.
* `TangleGeneral.Free.exists_band`: **wide members are cut by the bands.**
-/

open CategoryTheory Simplicial Opposite Set HigherBord Canon.Bordism
open TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Labels (labelModel union_subset_timesInside)
open scoped unitInterval

attribute [local instance] Canon.TopologicalSimplex.uniqueZero

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Free

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K : Fin (k + n) → ℕ} {μ : TangMember π K}

/-- A member alone is a constant family over any parameters. -/
theorem isTangFamily_const {P : Type} [TopologicalSpace P] (hμ : IsMember μ) :
    IsTangFamily fun _ : P ↦ μ :=
  hμ.comp (ContinuousMap.const P default)

/-- The end of a family over the interval is a member in the component of its start. -/
theorem exists_π₀_mk_eq_of_family {v : I → TangMember π K} (hv : IsTangFamily v) (hμ : IsMember μ)
    (h₀ : v 0 = μ) :
    ∃ hτ : IsMember (v 1),
      SSet.π₀.mk (vertex (v 1) hτ) = SSet.π₀.mk (vertex μ hμ) := by
  subst h₀
  have h₁ : IsMember (v 1) := hv.comp (ContinuousMap.const _ 1)
  exact ⟨h₁, (π₀_mk_vertex_eq hv hμ h₁).symm⟩

/-- The ends of the intervals of a member are increasing and those of each interval are apart. -/
theorem intervals_of_isMember (hμ : IsMember μ) (i : Fin (k + n)) :
    Monotone (μ.base.lo i) ∧ Monotone (μ.base.hi i) ∧ ∀ j, μ.base.lo i j < μ.base.hi i j := by
  obtain ⟨F, hF⟩ := hμ.isMemberFamily
  have e : F.member default = μ.base := congrFun hF default
  rw [← e]
  exact ⟨F.grid.monotone_lo i default, F.grid.monotone_hi i default,
    fun j ↦ F.grid.lo_lt_hi i j default⟩

/-- A member is joined to the same points and labels cut by intervals inside its own, with the
same box. -/
theorem exists_setIntervals (hμ : IsMember μ) {lo hi : ∀ i, Fin (K i + 1) → ℝ}
    (hlo : ∀ i, Monotone (lo i)) (hhi : ∀ i, Monotone (hi i)) (hlt : ∀ i j, lo i j < hi i j)
    (hle : ∀ i j, μ.base.lo i j ≤ lo i j ∧ hi i j ≤ μ.base.hi i j)
    (hbox : ∀ i, lo i 0 = μ.base.lo i 0 ∧ hi i (Fin.last _) = μ.base.hi i (Fin.last _)) :
    ∃ hτ : IsMember (⟨⟨lo, hi, μ.base.part⟩, μ.label⟩ : TangMember π K),
      SSet.π₀.mk (vertex _ hτ) = SSet.π₀.mk (vertex μ hμ) := by
  have hold := intervals_of_isMember hμ
  have hc : IsTangFamily fun _ : I ↦ μ := isTangFamily_const hμ
  let lo' : I → ∀ i, Fin (K i + 1) → ℝ := fun u i j ↦ μ.base.lo i j + u * (lo i j - μ.base.lo i j)
  let hi' : I → ∀ i, Fin (K i + 1) → ℝ := fun u i j ↦ μ.base.hi i j + u * (hi i j - μ.base.hi i j)
  let J : ParamGrid K I :=
    { lo := fun i j ↦ ⟨fun u ↦ lo' u i j, by fun_prop⟩
      hi := fun i j ↦ ⟨fun u ↦ hi' u i j, by fun_prop⟩
      lo_lt_hi := fun i j u ↦ by
        show lo' u i j < hi' u i j
        simp only [lo', hi']
        rcases u.2.2.eq_or_lt with h | h
        · rw [h]
          linarith [hlt i j]
        · nlinarith [mul_nonneg u.2.1 (sub_pos.2 (hlt i j)).le,
            mul_pos (sub_pos.2 h) (sub_pos.2 ((hold i).2.2 j))]
      monotone_lo := fun i u a b hab ↦ by
        show lo' u i a ≤ lo' u i b
        nlinarith [u.2.1, u.2.2, (hold i).1 hab, hlo i hab]
      monotone_hi := fun i u a b hab ↦ by
        show hi' u i a ≤ hi' u i b
        nlinarith [u.2.1, u.2.2, (hold i).2.1 hab, hhi i hab] }
  have hsub : ∀ u i j, μ.base.lo i j ≤ lo' u i j ∧ hi' u i j ≤ μ.base.hi i j := fun u i j ↦
    ⟨le_add_of_nonneg_right (mul_nonneg u.2.1 (sub_nonneg.2 (hle i j).1)),
      add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos u.2.1 (sub_nonpos.2 (hle i j).2))⟩
  have hends : ∀ u i, lo' u i 0 = μ.base.lo i 0 ∧
      hi' u i (Fin.last _) = μ.base.hi i (Fin.last _) := fun u i ↦ by
    simp [lo', hi', hbox i]
  have hfam := isMemberFamily_regridMember hc.isMemberFamily J
    (fun i u ↦ ⟨(hends u i).1.ge, (hends u i).2.le⟩) fun u β e he _ i j hj ↦ by
      obtain ⟨F, hF⟩ := hc.isMemberFamily
      obtain ⟨N, hN⟩ := F.isFamily β
      have e' : F.member u = μ.base := congrFun hF u
      rw [← e'] at he ⊢
      refine hN.submersive (e, u) he i j ⟨?_, ?_⟩
      · exact le_of_eq_of_le (congrFun (congrFun (congrArg FamilyMember.lo e') i) j)
          ((hsub u i j).1.trans hj.1)
      · exact (hj.2.trans (hsub u i j).2).trans_eq
          (congrFun (congrFun (congrArg FamilyMember.hi e') i) j).symm
  have hin : μ.base.union ⊆ timesInside μ.base.lo μ.base.hi :=
    union_subset_timesInside hμ.isMemberFamily default
  have hreg : ∀ u, regridMember (lo' u) (hi' u) μ.base = ⟨lo' u, hi' u, μ.base.part⟩ := fun u ↦
    FamilyMember.ext rfl rfl <| funext fun β ↦ inter_eq_left.2 fun e he i ↦ by
      rw [(hends u i).1, (hends u i).2]
      exact hin (mem_iUnion_of_mem β he) i
  have hb : IsMemberFamily n fun u ↦ regridMember (lo' u) (hi' u) μ.base := hfam
  simp only [hreg] at hb
  have hv := hc.congr_part hb fun _ ↦ rfl
  obtain ⟨hτ, h⟩ := exists_π₀_mk_eq_of_family hv hμ (by simp [lo', hi'])
  have e : (⟨⟨lo' 1, hi' 1, μ.base.part⟩, μ.label⟩ : TangMember π K) =
      ⟨⟨lo, hi, μ.base.part⟩, μ.label⟩ := by
    simp [lo', hi']
  refine ⟨e ▸ hτ, Eq.trans ?_ h⟩
  congr 1
  exact Subtype.ext (funext fun _ ↦ e.symm)

/-- **A wide member is in the component of the same member cut by the bands.** -/
theorem exists_band {q : ℝ} (hq : 1 / 3 < q) (hK : ∀ i, K i ≤ 1) (hμ : IsMember μ)
    (hw : IsWideMember q μ) :
    ∃ (τ : TangMember π K) (hτ : IsMember τ),
      SSet.π₀.mk (vertex τ hτ) = SSet.π₀.mk (vertex μ hμ) ∧
      τ.base.part = μ.base.part ∧ τ.label = μ.label ∧
      (∀ i j, τ.base.lo i j = if j = 0 then 0 else 3 / 4) ∧
      ∀ i j, τ.base.hi i j = if j = 0 ∧ K i ≠ 0 then 1 / 4 else 1 := by
  have hj : ∀ i (j : Fin (K i + 1)), j ≠ 0 → K i ≠ 0 ∧ j = Fin.last _ := fun i j h ↦ by
    have h' : (j : ℕ) ≠ 0 := fun e ↦ h (Fin.ext e)
    exact ⟨fun e ↦ by omega, Fin.ext (by simp only [Fin.val_last]; have := hK i; omega)⟩
  refine Exists.elim (exists_setIntervals hμ (lo := fun i j ↦ if j = 0 then 0 else 3 / 4)
    (hi := fun i j ↦ if j = 0 ∧ K i ≠ 0 then 1 / 4 else 1) ?_ ?_ ?_ ?_ ?_)
    fun hτ h ↦ ⟨_, hτ, h, rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · intro i a b hab
    dsimp only
    split_ifs with ha hb hb <;> norm_num
    exact ha (le_antisymm (hab.trans_eq hb) (Fin.zero_le _))
  · intro i a b hab
    dsimp only
    split_ifs with ha hb hb <;> norm_num
    exact ha ⟨le_antisymm (hab.trans_eq hb.1) (Fin.zero_le _), hb.2⟩
  · intro i j
    split_ifs <;> norm_num
    tauto
  · intro i j
    by_cases h : j = 0
    · subst h
      refine ⟨by simp [hw.lo_zero i], ?_⟩
      split_ifs with h'
      · linarith [hw.le_hi_zero i]
      · have e : (0 : Fin (K i + 1)) = Fin.last _ := Fin.ext (by simp at h'; simp [h'])
        rw [e, hw.hi_last i]
    · obtain ⟨-, rfl⟩ := hj i j h
      rw [if_neg h, if_neg fun h' ↦ h h'.1]
      exact ⟨by linarith [hw.lo_last_le i], (hw.hi_last i).ge⟩
  · intro i
    refine ⟨by simp [hw.lo_zero i], ?_⟩
    rw [if_neg fun h ↦ h.2 (by simpa [Fin.ext_iff] using h.1), hw.hi_last i]

end TangleGeneral.Free
