import Canon.RepresentationTheory.FiniteReductive.TypeD.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod

open Multiplicative Matrix ChevalleyGroup
open scoped MatrixGroups

noncomputable section

namespace RT.Witnesses.RepresentationTheory.FiniteReductive.TypeD.Basic

variable {F : Type*} [Field F]

/-- `x_{e_1}(t) = [[1, t], [0, 1]]` in `SL_2(F)`. -/
def upper : Multiplicative F →* SL(2, F) where
  toFun t := ⟨!![1, toAdd t; 0, 1], by simp [det_fin_two]⟩
  map_one' := SpecialLinearGroup.ext _ _ fun i j => by
    fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := Subtype.ext <| by
    change !![1, toAdd (s * t); 0, 1] = !![1, toAdd s; 0, 1] * !![1, toAdd t; 0, 1]
    simp [add_comm]

/-- `x_{-e_1}(t) = [[1, 0], [t, 1]]` in `SL_2(F)`. -/
def lower : Multiplicative F →* SL(2, F) where
  toFun t := ⟨!![1, 0; toAdd t, 1], by simp [det_fin_two]⟩
  map_one' := SpecialLinearGroup.ext _ _ fun i j => by
    fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := Subtype.ext <| by
    change !![1, 0; toAdd (s * t), 1] = !![1, 0; toAdd s, 1] * !![1, 0; toAdd t, 1]
    simp

theorem upper_coe (t : Multiplicative F) :
    ((upper t : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = !![1, toAdd t; 0, 1] := rfl

theorem lower_coe (t : Multiplicative F) :
    ((lower t : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) = !![1, 0; toAdd t, 1] := rfl

/-- The root elements of `B_{1,sc}(F) = SL_2(F)`: `x_{e_1}` upper, `x_{-e_1}` lower, `1` off
`Φ̄`. -/
def rootElt (α : Fin 1 → ℤ) : Multiplicative F →* SL(2, F) :=
  if α = unitVec 1 0 then upper else if α = -unitVec 1 0 then lower else 1

theorem unitVec_ne_neg : unitVec 1 0 ≠ -unitVec 1 0 := by
  intro h
  have := congrFun h 0
  simp [unitVec] at this

theorem rootElt_pos : rootElt (F := F) (unitVec 1 0) = upper := if_pos rfl

theorem rootElt_neg : rootElt (F := F) (-unitVec 1 0) = lower := by
  rw [rootElt, if_neg unitVec_ne_neg.symm, if_pos rfl]

/-- `Φ̄ = {±e_1}` in rank one (`Φ = ∅`). -/
theorem mem_rootsB_one {α : Fin 1 → ℤ} : α ∈ rootsB 1 ↔ α = unitVec 1 0 ∨ α = -unitVec 1 0 := by
  constructor
  · rintro (⟨i, j, hi, hj, hij, -⟩ | ⟨i, hi, h⟩)
    · omega
    · obtain rfl : i = 0 := by omega
      exact h
  · intro h
    exact Or.inr ⟨0, one_pos, h⟩

theorem rootElt_of_not_mem {α : Fin 1 → ℤ} (hα : α ∉ rootsB 1) : rootElt (F := F) α = 1 := by
  rw [mem_rootsB_one, not_or] at hα
  rw [rootElt, if_neg hα.1, if_neg hα.2]

theorem not_mem_rootsB_one {v : Fin 1 → ℤ} (h1 : v 0 ≠ 1) (h2 : v 0 ≠ -1) : v ∉ rootsB 1 := by
  rw [mem_rootsB_one]
  rintro (rfl | rfl) <;> simp [unitVec] at h1 h2

/-- The diagonal torus element `diag(t, t⁻¹)`. -/
def diagSL (t : Fˣ) : SL(2, F) := ⟨!![(t : F), 0; 0, ((t⁻¹ : Fˣ) : F)], by simp [det_fin_two]⟩

theorem diagSL_mul (t u : Fˣ) : diagSL (t * u) = diagSL t * diagSL u := Subtype.ext <| by
  change !![((t * u : Fˣ) : F), 0; 0, (((t * u)⁻¹ : Fˣ) : F)] =
    !![(t : F), 0; 0, ((t⁻¹ : Fˣ) : F)] * !![(u : F), 0; 0, ((u⁻¹ : Fˣ) : F)]
  simp [mul_comm]

theorem weylElt_pos_coe (t : Fˣ) :
    ((weylElt rootElt (unitVec 1 0) t : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
      !![0, (t : F); -((t⁻¹ : Fˣ) : F), 0] := by
  rw [weylElt, rootElt_pos, rootElt_neg, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
  simp only [upper_coe, lower_coe, toAdd_ofAdd, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem weylElt_neg_coe (t : Fˣ) :
    ((weylElt rootElt (-unitVec 1 0) t : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
      !![0, -((t⁻¹ : Fˣ) : F); (t : F), 0] := by
  rw [weylElt, neg_neg, rootElt_pos, rootElt_neg, SpecialLinearGroup.coe_mul,
    SpecialLinearGroup.coe_mul]
  simp only [upper_coe, lower_coe, toAdd_ofAdd, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem torusElt_pos (t : Fˣ) : torusElt rootElt (unitVec 1 0) t = diagSL (F := F) t := by
  rw [torusElt, mul_inv_eq_iff_eq_mul]
  refine SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [SpecialLinearGroup.coe_mul, weylElt_pos_coe, weylElt_pos_coe]
  fin_cases i <;> fin_cases j <;> simp [diagSL]

theorem torusElt_neg (t : Fˣ) : torusElt rootElt (-unitVec 1 0) t = diagSL (F := F) t⁻¹ := by
  rw [torusElt, mul_inv_eq_iff_eq_mul]
  refine SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [SpecialLinearGroup.coe_mul, weylElt_neg_coe, weylElt_neg_coe]
  fin_cases i <;> fin_cases j <;> simp [diagSL]

/-- Every `A ∈ SL_2(F)` with `c = A₁₀ ≠ 0` is `x_{e_1}((a-1)/c) x_{-e_1}(c) x_{e_1}((d-1)/c)`. -/
theorem eq_upper_lower_upper (A : SL(2, F)) (hc : A.1 1 0 ≠ 0) :
    A = upper (ofAdd ((A.1 0 0 - 1) / A.1 1 0)) *
      lower (ofAdd (A.1 1 0)) *
      upper (ofAdd ((A.1 1 1 - 1) / A.1 1 0)) := by
  have hdet := A.det_coe
  rw [det_fin_two] at hdet
  refine Subtype.ext ?_
  change A.1 = _ * _ * _
  conv_lhs => rw [Matrix.eta_fin_two A.1]
  simp only [upper_coe, lower_coe, toAdd_ofAdd, mul_fin_two]
  generalize A.1 0 0 = a at hdet hc ⊢
  generalize A.1 0 1 = b at hdet hc ⊢
  generalize A.1 1 0 = c at hdet hc ⊢
  generalize A.1 1 1 = d at hdet hc ⊢
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;>
    first | ring1 | linear_combination -hdet

theorem closure_rootElt_eq_top :
    Subgroup.closure (⋃ α ∈ rootsB 1, Set.range (rootElt (F := F) α)) = ⊤ := by
  set H := Subgroup.closure (⋃ α ∈ rootsB 1, Set.range (rootElt (F := F) α))
  have hu : ∀ s, upper s ∈ H := fun s => Subgroup.subset_closure
    (Set.mem_iUnion₂.mpr ⟨_, mem_rootsB_one.mpr (Or.inl rfl), s, by rw [rootElt_pos]⟩)
  have hl : ∀ s, lower s ∈ H := fun s => Subgroup.subset_closure
    (Set.mem_iUnion₂.mpr ⟨_, mem_rootsB_one.mpr (Or.inr rfl), s, by rw [rootElt_neg]⟩)
  have hmem : ∀ A : SL(2, F), A.1 1 0 ≠ 0 → A ∈ H := fun A hc => by
    rw [eq_upper_lower_upper A hc]
    exact H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _)
  refine eq_top_iff.mpr fun A _ => ?_
  by_cases hc : A.1 1 0 = 0
  · have hdet := A.det_coe
    rw [det_fin_two, hc, mul_zero, sub_zero] at hdet
    have ha : A.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    have hB : ((lower (ofAdd (1 : F)) * A : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0 := by
      rw [SpecialLinearGroup.coe_mul, lower_coe, Matrix.mul_apply, Fin.sum_univ_two]
      simpa [hc] using ha
    have := H.mul_mem (hl (ofAdd (-1))) (hmem _ hB)
    rwa [← mul_assoc, ← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one,
      one_mul] at this
  · exact hmem A hc

/-- `B_{1,sc}(F) = Spin_3(F) ≅ SL_2(F)` with its Chevalley system: `x_{±e_1}` the upper/lower
unitriangular matrices, `n_{e_1}(t) = [[0, t], [-t⁻¹, 0]]`, `h_{e_1}(t) = diag(t, t⁻¹)`.
See more: cabanes-spath-mckay, §2.E, p. 15 (`Ḡ = B_{l,sc}(F)` at `l = 1`).
Catalogue: rt-con-simple-simply-connected-group-b-l-sc-chevalley-generators. -/
def systemSL2 (F : Type*) [Field F] : System F (rootsB 1) (simpleRootB 1) SL(2, F) where
  x := rootElt
  x_eq_one _ hα := rootElt_of_not_mem hα
  x_injective α hα := by
    rcases mem_rootsB_one.mp hα with rfl | rfl
    · rw [rootElt_pos]
      intro s t h
      have := congrArg (fun A : SL(2, F) => A 0 1) h
      simpa [upper_coe] using this
    · rw [rootElt_neg]
      intro s t h
      have := congrArg (fun A : SL(2, F) => A 1 0) h
      simpa [lower_coe] using this
  closure_eq_top := closure_rootElt_eq_top
  commutator α hα β hβ hαβ := by
    have hβα : β = α := by
      rcases mem_rootsB_one.mp hα with rfl | rfl <;> rcases mem_rootsB_one.mp hβ with rfl | rfl
      · rfl
      · exact absurd (add_neg_cancel _) hαβ
      · exact absurd (neg_add_cancel _) hαβ
      · rfl
    subst hβα
    have h0 : β 0 = 1 ∨ β 0 = -1 := by
      rcases mem_rootsB_one.mp hβ with rfl | rfl <;> simp [unitVec]
    have hn : ∀ v : Fin 1 → ℤ, (v 0 = 2 * β 0 ∨ v 0 = 3 * β 0) → rootElt (F := F) v = 1 :=
      fun v hv => rootElt_of_not_mem (not_mem_rootsB_one (by omega) (by omega))
    refine ⟨1, 1, 1, fun t u => ?_⟩
    rw [hn (β + β) (Or.inl (by simp; ring)), hn (2 • β + β) (Or.inr (by simp; ring)),
      hn (β + 2 • β) (Or.inr (by simp; ring))]
    simp only [MonoidHom.one_apply, mul_one]
    rw [commutatorElement_eq_one_iff_mul_comm, ← (rootElt β).map_mul, ← (rootElt β).map_mul,
      mul_comm]
  weyl_conj α hα t u := by
    rw [mul_inv_eq_iff_eq_mul]
    refine SpecialLinearGroup.ext _ _ fun i j => ?_
    rcases mem_rootsB_one.mp hα with rfl | rfl
    · rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, weylElt_pos_coe, rootElt_pos,
        rootElt_neg, upper_coe, lower_coe]
      fin_cases i <;> fin_cases j <;> simp
      all_goals field_simp
    · rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, weylElt_neg_coe, neg_neg,
        rootElt_pos, rootElt_neg, upper_coe, lower_coe]
      fin_cases i <;> fin_cases j <;> simp
      all_goals field_simp
  torusElt_mul α hα t u := by
    rcases mem_rootsB_one.mp hα with rfl | rfl
    · simp only [torusElt_pos, diagSL_mul]
    · simp only [torusElt_neg, mul_inv, diagSL_mul]
  simplyConnected t ht := by
    have h : torusElt rootElt (unitVec 1 0) (t 0) = (1 : SL(2, F)) := by
      simpa [List.ofFn_succ, simpleRootB] using ht
    rw [torusElt_pos] at h
    have h00 := congrArg (fun A : SL(2, F) => A 0 0) h
    simp [diagSL] at h00
    funext i
    rw [Subsingleton.elim i 0, Pi.one_apply]
    exact h00

/-- The standard Frobenius `F_p : SL_2(F) → SL_2(F)`, `(a_ij) ↦ (a_ij^p)`, for `F` of exponential
characteristic `p > 1`: `x_α(t) ↦ x_α(t^p)`.
See more: cabanes-spath-mckay, Definition 3.17, p. 25.
Catalogue: rt-def-groups-type-d-rank-3-d-k-sc. -/
def standardFrobeniusSL2 (F : Type*) [Field F] (p : ℕ) [ExpChar F p] (hp : 1 < p) :
    (systemSL2 F).StandardFrobenius p where
  toHom := SpecialLinearGroup.map (frobenius F p)
  one_lt := hp
  map_x α t := by
    have hp : p ≠ 0 := (expChar_pos F p).ne'
    change SpecialLinearGroup.map (frobenius F p) (rootElt α (ofAdd t)) = rootElt α (ofAdd (t ^ p))
    by_cases h1 : α = unitVec 1 0
    · subst h1
      rw [rootElt_pos]
      refine SpecialLinearGroup.ext _ _ fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [upper_coe, frobenius_def, hp]
    by_cases h2 : α = -unitVec 1 0
    · subst h2
      rw [rootElt_neg]
      refine SpecialLinearGroup.ext _ _ fun i j => ?_
      fin_cases i <;> fin_cases j <;> simp [lower_coe, frobenius_def, hp]
    · rw [rootElt, if_neg h1, if_neg h2]
      simp

/-- `B_{1,sc}(F̄_3) = SL_2(F̄_3)`, the source's `Ḡ` at `l = 1` over `F = F̄_p`, `p = 3`.
See more: cabanes-spath-mckay, §2.E, p. 15.
Catalogue: rt-con-simple-simply-connected-group-b-l-sc-chevalley-generators. -/
def systemSL2AlgClosureZModThree :
    System (AlgebraicClosure (ZMod 3)) (rootsB 1) (simpleRootB 1)
      SL(2, AlgebraicClosure (ZMod 3)) :=
  systemSL2 _

/-- The standard Frobenius `F_3` of `SL_2(F̄_3)`: `x_α(t) ↦ x_α(t^3)`.
See more: cabanes-spath-mckay, Definition 3.17, p. 25.
Catalogue: rt-def-groups-type-d-rank-3-d-k-sc. -/
def standardFrobeniusSL2AlgClosureZModThree :
    systemSL2AlgClosureZModThree.StandardFrobenius 3 :=
  standardFrobeniusSL2 _ 3 (by norm_num)

end RT.Witnesses.RepresentationTheory.FiniteReductive.TypeD.Basic
