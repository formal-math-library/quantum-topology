import Canon.Other.Proofs.Lemmas.Subfactor.Index
import Canon.Other.Proofs.Subfactor.SubgroupSubfactor

/-!
# The index of a group subfactor

For ICC groups `H ≤ G` the translations by representatives of the cosets form a module basis of
`L²(L(G))` over `L(H)`, so the index is the number of cosets.

## Main results

* `Canon.GroupAlgebra.index_subgroupSubfactor`
-/

open scoped InnerProductSpace ENNReal
open Canon.FiniteVonNeumannAlgebra

universe u

namespace Canon.GroupAlgebra

variable {G : Type u} [Group G]

/-- The left translation by an element, in `L(G)`. -/
noncomputable def translation (g : G) : (groupVonNeumannAlgebra G).toStarSubalgebra :=
  ⟨leftRegular G g, leftRegular_mem g⟩

@[simp]
theorem translation_mul (g h : G) : translation (g * h) = translation g * translation h :=
  Subtype.ext (map_mul (leftRegular G) g h)

theorem star_translation (g : G) : star (translation g) = translation g⁻¹ :=
  Subtype.ext (star_leftRegular g)

theorem tr_translation_mul (a : (groupVonNeumannAlgebra G).toStarSubalgebra) (g : G)
    [DecidableEq G] : tr (a * translation g) = (a : Op G) (delta 1) g⁻¹ := by
  have h : tr (a * translation g) =
      ⟪delta (1 : G), ((a : Op G) * leftRegular G g) (delta 1)⟫_ℂ := by
    obtain rfl : ‹DecidableEq G› = Classical.decEq G := Subsingleton.elim _ _
    rfl
  rw [h]
  simp [leftRegular_single, lp.inner_single_left]
  rw [apply_single a.2]
  simp

variable [IsICC G] [Nontrivial G] (H : Subgroup G) [IsICC H] [Nontrivial H]

theorem translation_mem {h : G} (hh : h ∈ H) : translation h ∈ subgroupSubfactor H :=
  mem_subgroupSubalgebra_iff.2 fun _ hz =>
    (((StarSubalgebra.mem_centralizer_iff ℂ).1 hz _ ⟨h, hh, rfl⟩).1).symm

/-- The conditional expectation kills the translations from outside the subgroup. -/
theorem condExp_translation_of_notMem {g : G} (hg : g ∉ H) :
    (subgroupSubfactor H).condExp (translation g) = 0 := by
  classical
  refine (subgroupSubfactor H).condExp_eq_of_trace_mul fun y => ?_
  rw [tr_translation_mul, apply_single_one_eq_zero_of_notMem y.2
    (fun h => hg (by simpa using H.inv_mem h))]
  simp

theorem condExp_translation_of_mem {g : G} (hg : g ∈ H) :
    ((subgroupSubfactor H).condExp (translation g) :
      (groupVonNeumannAlgebra G).toStarSubalgebra) = translation g :=
  congrArg Subtype.val ((subgroupSubfactor H).condExp_coe ⟨_, translation_mem H hg⟩)

omit [IsICC G] [Nontrivial G] in
theorem eq_zero_of_inner_translation {η : L2 (groupVonNeumannAlgebra G).toStarSubalgebra}
    (h : ∀ g, ⟪toL2 (translation g), η⟫_ℂ = 0) : η = 0 := by
  classical
  let V₀ : (groupVonNeumannAlgebra G).toStarSubalgebra →ₗ[ℂ] Space G :=
    { toFun := fun a => (a : Op G) (delta 1)
      map_add' := fun a b => rfl
      map_smul' := fun c a => rfl }
  have hnorm : ∀ a, ‖V₀ a‖ = ‖toL2 a‖ := fun a => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toL2_sq,
      groupVonNeumannAlgebra.re_tr_star_mul_self]
    rfl
  let V := V₀.extendOfNorm (toL2 (M := (groupVonNeumannAlgebra G).toStarSubalgebra))
  have hV : ∀ a, V (toL2 a) = V₀ a := fun a =>
    LinearMap.extendOfNorm_eq denseRange_toL2 ⟨1, fun x => by rw [one_mul, hnorm]⟩ a
  have hVn : ∀ ξ, ‖V ξ‖ = ‖ξ‖ := congrFun (denseRange_toL2.equalizer
    (g := fun ξ : L2 (groupVonNeumannAlgebra G).toStarSubalgebra => ‖V ξ‖) (h := fun ξ => ‖ξ‖)
    (by fun_prop) (by fun_prop) (funext fun a => by simp [hV, hnorm]))
  have hinner : ∀ ξ ζ, ⟪V ξ, V ζ⟫_ℂ = ⟪ξ, ζ⟫_ℂ := fun ξ ζ => by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
      (ContinuousLinearMap.norm_map_iff_adjoint_comp_self V).1 hVn]
    rfl
  rw [← norm_eq_zero, ← hVn, norm_eq_zero]
  refine lp.ext (funext fun g => ?_)
  have h1 := h g
  rw [← hinner, hV] at h1
  simpa [V₀, translation, leftRegular_single, lp.inner_single_left] using h1

/-- `[L(G) : L(H)] = [G : H]`. -/
theorem index_subgroupSubfactor :
    (subgroupSubfactor H).index = (ENat.card (G ⧸ H) : ℝ≥0∞) := by
  classical
  set N := subgroupSubfactor H
  have hb : IsModuleBasis N.leftAction
      fun q : G ⧸ H => N.vectorMap (translation q.out⁻¹) := by
    refine isModuleBasis_of_dense (fun q => N.vectorMap_comp_leftMul _)
      (S := (Submodule.span ℂ (Set.range fun k : G => toL2 (translation k)) : Set _)) ?_ ?_
    · rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
        Submodule.eq_bot_iff]
      intro η hη
      exact eq_zero_of_inner_translation fun k => hη _ (Submodule.subset_span ⟨k, rfl⟩)
    · intro η hη
      induction hη using Submodule.span_induction with
      | zero => simp
      | add x y _ _ hx hy => simpa using hx.add hy
      | smul c x _ hx => simpa using hx.const_smul c
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        simp only [Subfactor.adjoint_vectorMap_toL2, Subfactor.vectorMap_toL2, star_translation,
          inv_inv, ← translation_mul]
        have hsingle : ∀ q : G ⧸ H, q ≠ ((k⁻¹ : G) : G ⧸ H) →
            toL2 ((N.condExp (translation (k * q.out)) :
              (groupVonNeumannAlgebra G).toStarSubalgebra) * translation q.out⁻¹) = 0 := by
          intro q hq
          rw [condExp_translation_of_notMem]
          · simp
          · intro hmem
            refine hq (Eq.symm ?_)
            conv_rhs => rw [← QuotientGroup.out_eq' q]
            rw [QuotientGroup.eq]
            simpa using hmem
        convert hasSum_single ((k⁻¹ : G) : G ⧸ H) hsingle
        rw [condExp_translation_of_mem, ← translation_mul]
        · simp
        · have := QuotientGroup.mk_out_eq_mul H k⁻¹
          obtain ⟨h, hh⟩ := this
          rw [hh]
          simp
  rw [Subfactor.index, moduleDim_eq_tsum hb]
  have : ∀ q : G ⧸ H, ENNReal.ofReal (‖N.vectorMap (translation q.out⁻¹) (toL2 1)‖ ^ 2) = 1 :=
    fun q => by
      rw [Subfactor.vectorMap_toL2, OneMemClass.coe_one, one_mul, norm_toL2_sq,
        star_translation, ← translation_mul, inv_inv, mul_inv_cancel,
        show (translation (1 : G)) = 1 from Subtype.ext (map_one (leftRegular G)), tr_one]
      simp
  simp only [this]
  simp [ENNReal.tsum_one]

/-- A subgroup of finite index `n` gives index `n`. -/
theorem index_subgroupSubfactor_of_index_ne_zero (h : H.index ≠ 0) :
    (subgroupSubfactor H).index = H.index := by
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero h
  rw [index_subgroupSubfactor, ENat.card_eq_coe_natCard]
  rfl

end Canon.GroupAlgebra
