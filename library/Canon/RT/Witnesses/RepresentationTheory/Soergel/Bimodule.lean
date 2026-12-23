import Canon.RepresentationTheory.Soergel.Bimodule
import Canon.RepresentationTheory.Soergel.Bimodule.Sanity


open Module

noncomputable section

namespace RT.Witnesses.RepresentationTheory.Soergel.Bimodule

def cartanA2 : Matrix (Fin 2) (Fin 2) ℚ := !![2, -1; -1, 2]

def rootA2 (t : Fin 2) : Dual ℚ (Fin 2 →₀ ℚ) :=
  Finsupp.linearCombination ℚ fun r ↦ cartanA2 r t

def reflA2 (s : Fin 2) : End ℚ (Fin 2 →₀ ℚ) :=
  preReflection (Finsupp.single s 1) (rootA2 s)

theorem rootA2_single (s t : Fin 2) :
    rootA2 t (Finsupp.single s 1) = if s = t then 2 else -1 := by
  fin_cases s <;> fin_cases t <;> simp [rootA2, cartanA2]

theorem reflA2_cube (s t : Fin 2) (hst : s ≠ t) : (reflA2 s * reflA2 t) ^ 3 = 1 := by
  apply Finsupp.lhom_ext
  intro a b
  fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | skip
  all_goals
    fin_cases a <;>
      simp [reflA2, pow_succ, preReflection_apply, rootA2, cartanA2] <;>
      ext i <;> fin_cases i <;> simp <;> ring

theorem A2_apply_of_ne {s t : Fin 2} (hst : s ≠ t) : (CoxeterMatrix.A 2) s t = 3 := by
  fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | rfl

theorem preRefl_mul_self {x : Fin 2 →₀ ℚ} {f : Dual ℚ (Fin 2 →₀ ℚ)} (hf : f x = 2) :
    preReflection x f * preReflection x f = 1 :=
  LinearMap.ext fun v ↦ involutive_preReflection hf v

def realA2 : (CoxeterMatrix.A 2).Realization ℚ (Fin 2 →₀ ℚ) where
  coroot s := Finsupp.single s 1
  root := rootA2
  root_coroot s := by rw [rootA2_single, if_pos rfl]
  isLiftable s t := by
    by_cases hst : s = t
    · subst hst
      rw [CoxeterMatrix.diagonal, pow_one]
      exact preRefl_mul_self (x := Finsupp.single s 1) (f := rootA2 s)
        (by rw [rootA2_single, if_pos rfl])
    · rw [A2_apply_of_ne hst]
      exact reflA2_cube s t hst
  twoColorQuantum_eq_zero s t hst _ := by
    rw [rootA2_single, rootA2_single, if_neg hst, if_neg (Ne.symm hst), neg_neg,
      A2_apply_of_ne hst]
    simp [CoxeterMatrix.Realization.twoColorQuantum]

def hexA2 : CoxeterMatrix.Realization.StandardGraph realA2 :=
  CoxeterMatrix.Realization.vertexGraph 0 1 (by decide)
    (by rw [A2_apply_of_ne (by decide)]; decide)

theorem card_dart_hexA2 : Nat.card hexA2.Dart = 12 := by
  change Nat.card (Bool × ZMod (2 * (CoxeterMatrix.A 2) 0 1)) = 12
  rw [A2_apply_of_ne (by decide)]
  simp [Nat.card_eq_fintype_card]

theorem hexA2_interior : hexA2.degree = 0 ∧
    ∃ d, d ∉ hexA2.bottom ++ hexA2.top := by
  refine ⟨rfl, ?_⟩
  have : NeZero (2 * (CoxeterMatrix.A 2) 0 1) := ⟨by rw [A2_apply_of_ne (by decide)]; decide⟩
  refine ⟨((false, 0) : Bool × ZMod (2 * (CoxeterMatrix.A 2) 0 1)), fun h ↦ ?_⟩
  have h' : ((false, 0) : Bool × ZMod (2 * (CoxeterMatrix.A 2) 0 1)) ∈
      CoxeterMatrix.Realization.vertexBoundary _ := by
    rcases List.mem_append.1 h with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop (List.mem_reverse.1 h)
  obtain ⟨_, _, he⟩ := List.mem_map.1 h'
  exact Bool.noConfusion (congrArg Prod.fst he)

end RT.Witnesses.RepresentationTheory.Soergel.Bimodule

end
