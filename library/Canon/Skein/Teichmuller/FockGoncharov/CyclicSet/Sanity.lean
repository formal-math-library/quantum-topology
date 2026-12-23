import Canon.Skein.Teichmuller.FockGoncharov.CyclicSet
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Circular.ZMod
import Mathlib.Topology.Algebra.Order.Archimedean

noncomputable section

open Set OnePoint
open scoped MatrixGroups

namespace CyclicSetSanity

/-- Prove `sbtw x y z` for explicit points of `P¹(ℝ)` or of a subset of it. -/
macro "sbtw_norm" : tactic => `(tactic| (
    show (_ : WithTop ℝ) < _ ∧ (_ : WithTop ℝ) < _ ∨
      (_ : WithTop ℝ) < _ ∧ (_ : WithTop ℝ) < _ ∨ (_ : WithTop ℝ) < _ ∧ (_ : WithTop ℝ) < _;
    simp only [OnePoint.elim_some, OnePoint.elim_infty, WithTop.coe_lt_coe,
      WithTop.coe_lt_top, not_top_lt] <;> norm_num))

/-- Prove `¬sbtw x y z` for explicit points of `P¹(ℝ)` or of a subset of it. -/
macro "not_sbtw_norm" : tactic => `(tactic| (
    show ¬((_ : WithTop ℝ) < _ ∧ (_ : WithTop ℝ) < _ ∨
      (_ : WithTop ℝ) < _ ∧ (_ : WithTop ℝ) < _ ∨ (_ : WithTop ℝ) < _ ∧ (_ : WithTop ℝ) < _);
    simp only [OnePoint.elim_some, OnePoint.elim_infty, WithTop.coe_lt_coe,
      WithTop.coe_lt_top, not_top_lt] <;> norm_num))

/-- The marked points `0, 1, ∞` of the ideal triangle. -/
def triPts : Set (OnePoint ℝ) := {((0 : ℝ) : OnePoint ℝ), ((1 : ℝ) : OnePoint ℝ), ∞}

theorem zero_mem_triPts : ((0 : ℝ) : OnePoint ℝ) ∈ triPts := by simp [triPts]
theorem one_mem_triPts : ((1 : ℝ) : OnePoint ℝ) ∈ triPts := by simp [triPts]
theorem infty_mem_triPts : (∞ : OnePoint ℝ) ∈ triPts := by simp [triPts]

/-- Pulling back along `n ↦ -n` reverses the order of `ℤ`: `1` lies between `2` and `0`. -/
theorem sbtw_lift_neg : @sbtw ℤ (CircularOrder.lift (fun n : ℤ => -n) neg_injective).toSBtw 2 1 0 :=
  Or.inl ⟨by norm_num, by norm_num⟩

/-- …and `1` does not lie between `0` and `2` in the pulled-back order. -/
theorem not_sbtw_lift_neg :
    ¬@sbtw ℤ (CircularOrder.lift (fun n : ℤ => -n) neg_injective).toSBtw 0 1 2 := by
  rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩) <;> norm_num at h

/-- The subset `{0, 1, ∞}` of the oriented circle `P¹(ℝ)` is ordered `0 → 1 → ∞`. -/
theorem sbtw_triPts :
    sbtw (⟨_, zero_mem_triPts⟩ : triPts) ⟨_, one_mem_triPts⟩ ⟨_, infty_mem_triPts⟩ := by
  sbtw_norm

/-- …and not `1 → 0 → ∞`. -/
theorem not_sbtw_triPts :
    ¬sbtw (⟨_, one_mem_triPts⟩ : triPts) ⟨_, zero_mem_triPts⟩ ⟨_, infty_mem_triPts⟩ := by
  not_sbtw_norm

/-- Orientation of `∂ℍ`: going in the positive direction from `0` one meets `1` before `∞`. -/
theorem sbtw_zero_one_infty : sbtw ((0 : ℝ) : OnePoint ℝ) ((1 : ℝ) : OnePoint ℝ) ∞ := by
  sbtw_norm

/-- Non-instance: `0` is not between `1` and `∞`. -/
theorem not_sbtw_one_zero_infty : ¬sbtw ((1 : ℝ) : OnePoint ℝ) ((0 : ℝ) : OnePoint ℝ) ∞ := by
  not_sbtw_norm

/-- The cyclic order of `P¹(ℚ)` is the one induced from `P¹(ℝ)`. -/
theorem btw_map_ratCast (x y z : OnePoint ℚ) :
    btw x y z ↔ btw (x.map ((↑) : ℚ → ℝ)) (y.map ((↑) : ℚ → ℝ)) (z.map ((↑) : ℚ → ℝ)) := by
  show (_ : WithTop ℚ) ≤ _ ∧ (_ : WithTop ℚ) ≤ _ ∨ (_ : WithTop ℚ) ≤ _ ∧ (_ : WithTop ℚ) ≤ _ ∨
      (_ : WithTop ℚ) ≤ _ ∧ (_ : WithTop ℚ) ≤ _ ↔
      (_ : WithTop ℝ) ≤ _ ∧ (_ : WithTop ℝ) ≤ _ ∨ (_ : WithTop ℝ) ≤ _ ∧ (_ : WithTop ℝ) ≤ _ ∨
      (_ : WithTop ℝ) ≤ _ ∧ (_ : WithTop ℝ) ≤ _
  induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
    induction z using OnePoint.rec <;> simp

/-- The identification `P¹(ℚ) = F∞` sends `q` to the cusp `q`. -/
theorem equivCusps_apply (x : OnePoint ℚ) :
    (OnePoint.equivCusps 𝒮ℒ x : OnePoint ℝ) = x.map ((↑) : ℚ → ℝ) := rfl

/-- The identification `P¹(ℚ) = F∞` is an isomorphism of cyclic sets. -/
theorem btw_equivCusps (x y z : OnePoint ℚ) :
    btw x y z ↔
      btw (OnePoint.equivCusps 𝒮ℒ x) (OnePoint.equivCusps 𝒮ℒ y) (OnePoint.equivCusps 𝒮ℒ z) :=
  btw_map_ratCast x y z

theorem ratCast_mem_cusps (q : ℚ) : ((q : ℝ) : OnePoint ℝ) ∈ cuspsSubMulAction 𝒮ℒ :=
  isCusp_SL2Z_iff.2 ⟨(q : OnePoint ℚ), rfl⟩

theorem infty_mem_cusps : (∞ : OnePoint ℝ) ∈ cuspsSubMulAction 𝒮ℒ :=
  isCusp_SL2Z_iff.2 ⟨∞, rfl⟩

/-- In the Farey set of the modular surface, `0 → 1 → ∞` is positively ordered. -/
theorem sbtw_cusps_zero_one_infty :
    sbtw (⟨_, ratCast_mem_cusps 0⟩ : cuspsSubMulAction 𝒮ℒ) ⟨_, ratCast_mem_cusps 1⟩
      ⟨_, infty_mem_cusps⟩ := by
  sbtw_norm

/-- Degenerate case: the trivial group has no parabolic elements, so its Farey set is empty. -/
theorem isEmpty_cusps_bot : IsEmpty (cuspsSubMulAction (⊥ : Subgroup (GL (Fin 2) ℝ))) :=
  ⟨fun ⟨c, hc⟩ => by
    obtain ⟨g, hg, hp, -⟩ := hc
    rw [Subgroup.mem_bot] at hg
    subst hg
    exact hp.1 ⟨1, by simp⟩⟩

/-- Degenerate case: the trivial group has no parabolic or hyperbolic elements. -/
theorem extendedFareySet_bot :
    ((⊥ : Subgroup (GL (Fin 2) ℝ)).extendedFareySet : Set (OnePoint ℝ)) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun c hc => ?_
  rcases hc with ⟨g, hg, hp, -⟩ | ⟨g, hg, -, hh, -⟩ <;> rw [Subgroup.mem_bot] at hg <;> subst hg
  · exact hp.1 ⟨1, by simp⟩
  · norm_num [Matrix.GeneralLinearGroup.IsHyperbolic, Matrix.IsHyperbolic, Matrix.discr_fin_two]
      at hh

/-- The hyperbolic element `[[3, 4], [2, 3]]` of `SL(2, ℤ)`, fixing `±√2`. -/
def hypSL : SL(2, ℤ) := ⟨!![3, 4; 2, 3], by norm_num [Matrix.det_fin_two_of]⟩

/-- `√2`, an endpoint of the axis of `[[3, 4], [2, 3]]`, lies in `G∞` of the modular surface. -/
theorem sqrtTwo_mem_extendedFareySet :
    ((√2 : ℝ) : OnePoint ℝ) ∈ Subgroup.extendedFareySet 𝒮ℒ := by
  have hM : ((Matrix.SpecialLinearGroup.mapGL ℝ hypSL : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = !![3, 4; 2, 3] := by
    rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    change (!![3, 4; 2, 3] : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ ℝ) = _
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.map_apply]
  refine Or.inr ⟨Matrix.SpecialLinearGroup.mapGL ℝ hypSL, ⟨hypSL, rfl⟩, ?_, ?_, ?_⟩
  · rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
      Matrix.SpecialLinearGroup.det_coe]
    exact one_pos
  · show 0 < Matrix.discr _
    rw [hM]
    norm_num [Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  · refine Matrix.GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff.1 ?_
    norm_num [Matrix.GeneralLinearGroup.fixpointPolynomial, hM, Real.sq_sqrt]

/-- The reflection `diag(1, -1)`, acting on `∂ℍ` by `x ↦ -x`: orientation-reversing (`det = -1`),
of positive discriminant, fixing `0` and `∞`. -/
def refl : GL (Fin 2) ℝ :=
  ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- The group generated by `diag(1, -1)` is `{1, diag(1, -1)}`. -/
theorem zpowers_refl_subset : (Subgroup.zpowers refl : Set (GL (Fin 2) ℝ)) ⊆ {1, refl} := by
  have h : refl * refl = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [refl]
  rintro _ ⟨n, rfl⟩
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · left; simp [zpow_mul, sq, h]
  · right; simp [zpow_add, zpow_mul, sq, h]

/-- Degenerate case: the two-element group `{1, diag(1, -1)}` has no parabolic and no
orientation-preserving hyperbolic element, so its `G∞` is empty; in particular `0`, fixed by the
reflection (of positive discriminant), is not in it. -/
theorem extendedFareySet_zpowers_refl :
    ((Subgroup.zpowers refl).extendedFareySet : Set (OnePoint ℝ)) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun c hc => ?_
  rcases hc with ⟨g, hg, hp, -⟩ | ⟨g, hg, hd, hh, -⟩ <;>
    rcases zpowers_refl_subset hg with rfl | rfl
  · exact hp.1 ⟨1, by simp⟩
  · norm_num [Matrix.GeneralLinearGroup.IsParabolic, Matrix.IsParabolic, Matrix.discr_fin_two,
      Matrix.trace_fin_two, Matrix.det_fin_two, refl] at hp
  · norm_num [Matrix.GeneralLinearGroup.IsHyperbolic, Matrix.IsHyperbolic, Matrix.discr_fin_two]
      at hh
  · norm_num [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, refl] at hd

/-- Degenerate case: the trivial group has empty limit set. -/
theorem limitSet_bot : (⊥ : Subgroup (GL (Fin 2) ℝ)).limitSet = ∅ := by
  rw [Subgroup.limitSet, extendedFareySet_bot, closure_empty]

/-- Degenerate case: the finite group `{1, diag(1, -1)}` has empty limit set; the fixed points of
its reflection are not limit points. -/
theorem limitSet_zpowers_refl : (Subgroup.zpowers refl).limitSet = ∅ := by
  rw [Subgroup.limitSet, extendedFareySet_zpowers_refl, closure_empty]

/-- The limit set of `SL(2, ℤ)` is the whole absolute `P¹(ℝ)`. -/
theorem limitSet_SL2Z : Subgroup.limitSet 𝒮ℒ = univ := by
  have hd : DenseRange (fun q : ℚ => ((q : ℝ) : OnePoint ℝ)) :=
    OnePoint.denseRange_coe.comp Rat.denseRange_cast OnePoint.continuous_coe
  refine eq_univ_of_univ_subset (hd.closure_range.symm.subset.trans (closure_mono ?_))
  rintro _ ⟨q, rfl⟩
  exact Or.inl (isCusp_SL2Z_iff.2 ⟨(q : OnePoint ℚ), rfl⟩)

/-- The disc with marked points `0, 1, ∞`: the side `(0, 1)` is a boundary interval. -/
theorem zero_one_mem_markedFareySet_bot :
    (((0 : ℝ) : OnePoint ℝ), ((1 : ℝ) : OnePoint ℝ)) ∈
      (⊥ : Subgroup (GL (Fin 2) ℝ)).markedFareySet triPts := by
  simp only [Subgroup.markedFareySet, limitSet_bot, Set.empty_union, Set.mem_ofPred_eq]
  refine ⟨zero_mem_triPts, one_mem_triPts, by simp, ?_⟩
  intro x hx
  simp only [triPts, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> not_sbtw_norm

/-- `(0, ∞)` is not a boundary interval of the triangle: `1` lies between. -/
theorem zero_infty_not_mem_markedFareySet_bot :
    (((0 : ℝ) : OnePoint ℝ), ∞) ∉ (⊥ : Subgroup (GL (Fin 2) ℝ)).markedFareySet triPts := by
  intro h
  simp only [Subgroup.markedFareySet, limitSet_bot, Set.empty_union, Set.mem_ofPred_eq] at h
  exact h.2.2.2 _ one_mem_triPts (by sbtw_norm)

/-- Orientation: `(1, 0)` is not a boundary interval; the positive arc from `1` to `0` meets `∞`. -/
theorem one_zero_not_mem_markedFareySet_bot :
    (((1 : ℝ) : OnePoint ℝ), ((0 : ℝ) : OnePoint ℝ)) ∉
      (⊥ : Subgroup (GL (Fin 2) ℝ)).markedFareySet triPts := by
  intro h
  simp only [Subgroup.markedFareySet, limitSet_bot, Set.empty_union, Set.mem_ofPred_eq] at h
  exact h.2.2.2 _ infty_mem_triPts (by sbtw_norm)

/-- Limit points separate marked points: for `SL(2, ℤ)`, `(0, 1)` is not a gap of `Λ ∪ {0, 1}`. -/
theorem zero_one_not_mem_markedFareySet_SL2Z :
    (((0 : ℝ) : OnePoint ℝ), ((1 : ℝ) : OnePoint ℝ)) ∉
      Subgroup.markedFareySet 𝒮ℒ {((0 : ℝ) : OnePoint ℝ), ((1 : ℝ) : OnePoint ℝ)} := by
  intro h
  simp only [Subgroup.markedFareySet, limitSet_SL2Z, Set.univ_union, Set.mem_ofPred_eq] at h
  exact h.2.2.2 ((1 / 2 : ℝ) : OnePoint ℝ) (Set.mem_univ _) (by sbtw_norm)

/-- The disc with marked points `0, 1, ∞` has exactly three boundary intervals, `(0, 1)`,
`(1, ∞)` and `(∞, 0)`, each read in the positive direction. -/
theorem markedFareySet_bot_triPts :
    (⊥ : Subgroup (GL (Fin 2) ℝ)).markedFareySet triPts =
      {(((0 : ℝ) : OnePoint ℝ), ((1 : ℝ) : OnePoint ℝ)), (((1 : ℝ) : OnePoint ℝ), ∞),
        (∞, ((0 : ℝ) : OnePoint ℝ))} := by
  ext ⟨a, b⟩
  simp only [Subgroup.markedFareySet, limitSet_bot, Set.empty_union, Set.mem_ofPred_eq,
    Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, triPts]
  constructor
  · rintro ⟨ha, hb, hab, h⟩
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl ⟨rfl, rfl⟩
    · exact (h _ (Or.inr (Or.inl rfl)) (by sbtw_norm)).elim
    · exact (h _ (Or.inr (Or.inr rfl)) (by sbtw_norm)).elim
    · exact absurd rfl hab
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact (h _ (Or.inl rfl) (by sbtw_norm)).elim
    · exact absurd rfl hab
  · have h01 : ((0 : ℝ) : OnePoint ℝ) ≠ ((1 : ℝ) : OnePoint ℝ) := fun h =>
      zero_ne_one (OnePoint.coe_injective h)
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl), h01, by rintro x (rfl | rfl | rfl) <;> not_sbtw_norm⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), OnePoint.coe_ne_infty _,
        by rintro x (rfl | rfl | rfl) <;> not_sbtw_norm⟩
    · exact ⟨Or.inr (Or.inr rfl), Or.inl rfl, OnePoint.infty_ne_coe _,
        by rintro x (rfl | rfl | rfl) <;> not_sbtw_norm⟩

/-- Edge of the domain: a disc with one marked point (`Γ = ⊥`, `M = {c}`) has no boundary
interval. -/
theorem markedFareySet_bot_singleton (c : OnePoint ℝ) :
    (⊥ : Subgroup (GL (Fin 2) ℝ)).markedFareySet {c} = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun p hp => ?_
  simp only [Subgroup.markedFareySet, limitSet_bot, Set.empty_union, Set.mem_ofPred_eq,
    Set.mem_singleton_iff] at hp
  exact hp.2.2.1 (hp.1.trans hp.2.1.symm)

/-- For every arithmetic `𝒢`, the identification `P¹(ℚ) = F∞` of `OnePoint.equivCusps 𝒢`
preserves and reflects `btw`. -/
theorem btw_equivCusps_arith (𝒢 : Subgroup (GL (Fin 2) ℝ)) [𝒢.IsArithmetic]
    (x y z : OnePoint ℚ) :
    btw (OnePoint.equivCusps 𝒢 x) (OnePoint.equivCusps 𝒢 y) (OnePoint.equivCusps 𝒢 z) ↔
      btw x y z :=
  (btw_map_ratCast x y z).symm

/-- For every arithmetic `𝒢`, the identification `P¹(ℚ) = F∞` of `OnePoint.equivCusps 𝒢`
preserves and reflects `sbtw`: it is an isomorphism of cyclic sets. -/
theorem sbtw_equivCusps_arith (𝒢 : Subgroup (GL (Fin 2) ℝ)) [𝒢.IsArithmetic]
    (x y z : OnePoint ℚ) :
    sbtw (OnePoint.equivCusps 𝒢 x) (OnePoint.equivCusps 𝒢 y) (OnePoint.equivCusps 𝒢 z) ↔
      sbtw x y z := by
  simp only [sbtw_iff_btw_not_btw, btw_equivCusps_arith]

/-- The identification `P¹(ℚ) = F∞` of `OnePoint.equivCusps 𝒢` is equivariant for the rational
elements of `𝒢`: a `g ∈ GL(2, ℚ)` whose image in `GL(2, ℝ)` lies in `𝒢` acts on both sides by the
same Möbius transformation. -/
theorem equivCusps_smul (𝒢 : Subgroup (GL (Fin 2) ℝ)) [𝒢.IsArithmetic] (g : GL (Fin 2) ℚ)
    (hg : g.map (Rat.castHom ℝ) ∈ 𝒢) (x : OnePoint ℚ) :
    OnePoint.equivCusps 𝒢 (g • x) = (⟨_, hg⟩ : 𝒢) • OnePoint.equivCusps 𝒢 x :=
  Subtype.ext (OnePoint.map_smul (Rat.castHom ℝ) g x)

/-- Inside the source's domain: `Γ(2)`, torsion-free in `PSL(2, ℤ)`, uniformises the thrice
punctured sphere; in its Farey set the cusps `0 → 1 → ∞` are positively ordered
(orientation: the library's choice; FG print only an orientation of P¹(ℝ)). -/
theorem sbtw_equivCusps_Gamma2 :
    sbtw (OnePoint.equivCusps ((CongruenceSubgroup.Gamma 2 : Subgroup SL(2, ℤ)) :
        Subgroup (GL (Fin 2) ℝ)) ((0 : ℚ) : OnePoint ℚ))
      (OnePoint.equivCusps ((CongruenceSubgroup.Gamma 2 : Subgroup SL(2, ℤ)) :
        Subgroup (GL (Fin 2) ℝ)) ((1 : ℚ) : OnePoint ℚ))
      (OnePoint.equivCusps ((CongruenceSubgroup.Gamma 2 : Subgroup SL(2, ℤ)) :
        Subgroup (GL (Fin 2) ℝ)) ∞) := by
  rw [sbtw_equivCusps_arith]
  show (_ : WithTop ℚ) < _ ∧ (_ : WithTop ℚ) < _ ∨
    (_ : WithTop ℚ) < _ ∧ (_ : WithTop ℚ) < _ ∨ (_ : WithTop ℚ) < _ ∧ (_ : WithTop ℚ) < _
  simp only [OnePoint.elim_some, OnePoint.elim_infty, WithTop.coe_lt_coe,
    WithTop.coe_lt_top, not_top_lt]
  norm_num

end CyclicSetSanity
