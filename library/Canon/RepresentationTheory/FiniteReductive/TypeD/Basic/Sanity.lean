import Canon.RepresentationTheory.FiniteReductive.TypeD.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod

open Multiplicative

namespace ChevalleyGroup.Sanity

open ChevalleyGroup

/-- `e_1` is a root of `B_4` but not of `D_4` (a short root).
Catalogue: rt-con-root-systems-type-d-b. -/
theorem unitVec_mem_rootsB_not_mem_rootsD : unitVec 4 0 ∈ rootsB 4 ∧ unitVec 4 0 ∉ rootsD 4 := by
  refine ⟨Or.inr ⟨0, by norm_num, Or.inl rfl⟩, ?_⟩
  rintro ⟨i, j, hi, hj, hij, a, b, ha, hb, hv⟩
  have h1 := congrFun hv ⟨i, hi⟩
  have h2 := congrFun hv ⟨j, hj⟩
  clear hv
  simp only [unitVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
  split_ifs at h1 h2 <;> omega

/-- `2e_1` is not a root of `B_4` (roots are `±e_i ± e_j` with `i ≠ j`, or `±e_i`).
Catalogue: rt-con-root-systems-type-d-b. -/
theorem two_smul_unitVec_not_mem_rootsB : (2 : ℤ) • unitVec 4 0 ∉ rootsB 4 := by
  rintro (⟨i, j, hi, hj, hij, a, b, ha, hb, hv⟩ | ⟨i, hi, hv | hv⟩)
  · have h1 := congrFun hv ⟨i, hi⟩
    have h2 := congrFun hv ⟨j, hj⟩
    clear hv
    simp only [unitVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    split_ifs at h1 h2 <;> omega
  · have h := congrFun hv ⟨0, by norm_num⟩
    simp only [unitVec, Pi.smul_apply, smul_eq_mul] at h
    split_ifs at h <;> omega
  · have h := congrFun hv ⟨0, by norm_num⟩
    simp only [unitVec, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at h
    split_ifs at h <;> omega

/-- The Cartan data of `Δ` for `D_4`: `α_1 ⊥ α_2`, both joined to `α_3`, `α_1` of squared length 2.
Catalogue: rt-con-root-systems-type-d-b. -/
theorem simpleRootD_four_dotProduct :
    simpleRootD 4 0 ⬝ᵥ simpleRootD 4 1 = 0 ∧ simpleRootD 4 0 ⬝ᵥ simpleRootD 4 2 = -1 ∧
      simpleRootD 4 1 ⬝ᵥ simpleRootD 4 2 = -1 ∧ simpleRootD 4 0 ⬝ᵥ simpleRootD 4 0 = 2 := by
  decide

/-- The Cartan data of `Δ̄` for `B_4`: `ᾱ_1` short (squared length 1), joined to `ᾱ_2` (long).
Catalogue: rt-con-root-systems-type-d-b. -/
theorem simpleRootB_four_dotProduct :
    simpleRootB 4 0 ⬝ᵥ simpleRootB 4 1 = -1 ∧ simpleRootB 4 0 ⬝ᵥ simpleRootB 4 0 = 1 ∧
      simpleRootB 4 1 ⬝ᵥ simpleRootB 4 1 = 2 := by
  decide

/-- Degenerate rank `l = 1`: `Φ = ∅`, so `α_1 = e_1 + e_2 = e_1` (as `e_2 = 0`) is not a root.
Catalogue: rt-con-root-systems-type-d-b. -/
theorem rootsD_one : rootsD 1 = ∅ ∧ simpleRootD 1 0 ∉ rootsD 1 := by
  have h : rootsD 1 = ∅ := by
    ext v
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, j, hi, hj, hij, -⟩
    omega
  refine ⟨h, ?_⟩
  rw [h]
  simp

/-- The coordinates `v_1, v_2, v_3` of a root `v` of `B_4` lie in `{-1, 0, 1}`, one of them `0`. -/
theorem rootsB_four_coord {v : Fin 4 → ℤ} (hv : v ∈ rootsB 4) :
    (v 0 = 0 ∨ v 1 = 0 ∨ v 2 = 0) ∧ (-1 ≤ v 0 ∧ v 0 ≤ 1) ∧ (-1 ≤ v 1 ∧ v 1 ≤ 1) ∧
      (-1 ≤ v 2 ∧ v 2 ≤ 1) := by
  rcases hv with ⟨i, j, hi, hj, hij, a, b, ha, hb, rfl⟩ | ⟨i, hi, rfl | rfl⟩
  · simp only [unitVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Fin.val_zero,
      Fin.val_one, Fin.val_two]
    split_ifs <;> omega
  · simp only [unitVec, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    split_ifs <;> omega
  · simp only [unitVec, Pi.neg_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    split_ifs <;> omega

variable {F : Type*} [Field F] {G : Type*} [Group G]

/-- No Chevalley system with a root lives on the trivial group.
Catalogue: rt-con-simple-simply-connected-group-b-l-sc-chevalley-generators. -/
theorem isEmpty_system_of_subsingleton {l : ℕ} {Φ : Set (Fin l → ℤ)} {Δ : Fin l → Fin l → ℤ}
    [Subsingleton G] {α : Fin l → ℤ} (hα : α ∈ Φ) : IsEmpty (System F Φ Δ G) :=
  ⟨fun S => (zero_ne_one : (0 : F) ≠ 1)
    (ofAdd.injective (S.x_injective α hα (Subsingleton.elim _ _)))⟩

/-- `h_α(1) = 1`.
Catalogue: rt-con-simple-simply-connected-group-b-l-sc-chevalley-generators. -/
theorem torusElt_one {l : ℕ} (x : (Fin l → ℤ) → Multiplicative F →* G) (α : Fin l → ℤ) :
    torusElt x α 1 = 1 :=
  mul_inv_cancel _

/-- In rank one the coroot `h_α : F^× → G` is injective (`SL_2`, not `PGL_2`).
Catalogue: rt-con-simple-simply-connected-group-b-l-sc-chevalley-generators. -/
theorem torusElt_injective_rankOne {Φ : Set (Fin 1 → ℤ)} {Δ : Fin 1 → Fin 1 → ℤ}
    (S : System F Φ Δ G) (t : Fˣ) (h : torusElt S.x (Δ 0) t = 1) : t = 1 := by
  have := S.simplyConnected (fun _ => t) (by simp [List.ofFn_succ, h])
  simpa using congrFun this 0

/-- Every `h_α(t)` lies in `N̄`.
Catalogue: rt-con-simple-simply-connected-group-b-l-sc-chevalley-generators. -/
theorem torusElt_mem_weylNormalizer {l : ℕ} {Φ : Set (Fin l → ℤ)} {Δ : Fin l → Fin l → ℤ}
    (S : System F Φ Δ G) {α : Fin l → ℤ} (hα : α ∈ Φ) (t : Fˣ) :
    torusElt S.x α t ∈ S.weylNormalizer :=
  Subgroup.mem_inf.mpr
    ⟨Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_iUnion₂.mpr ⟨α, hα, t, rfl⟩))
      (Subgroup.inv_mem _ (Subgroup.subset_closure (Set.mem_iUnion₂.mpr ⟨α, hα, 1, rfl⟩))),
    Subgroup.le_normalizer (Subgroup.subset_closure (Set.mem_iUnion₂.mpr ⟨α, hα, t, rfl⟩))⟩

/-- `ρ̄ : N̄ → W̄` kills the torus: `ρ̄(h_α(t)) = 1`.
Catalogue: rt-con-simple-simply-connected-group-b-l-sc-chevalley-generators. -/
theorem weylProj_torusElt {l : ℕ} {Φ : Set (Fin l → ℤ)} {Δ : Fin l → Fin l → ℤ}
    (S : System F Φ Δ G) {α : Fin l → ℤ} (hα : α ∈ Φ) (t : Fˣ) :
    (QuotientGroup.mk' _ ⟨torusElt S.x α t, torusElt_mem_weylNormalizer S hα t⟩ : S.WeylGroup) =
      1 := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  exact Subgroup.subset_closure (Set.mem_iUnion₂.mpr ⟨α, hα, t, rfl⟩)

/-- `-α_1 = -e_1 - e_2` is a root of `D_4`.
Catalogue: rt-con-root-systems-type-d-b. -/
theorem neg_simpleRoot_mem_rootsD : -(unitVec 4 0 + unitVec 4 1) ∈ rootsD 4 :=
  ⟨0, 1, by norm_num, by norm_num, by norm_num, -1, -1, Or.inr rfl, Or.inr rfl, by
    rw [neg_one_smul, neg_one_smul, neg_add]⟩

/-- The negative root subgroup `X_{-α_1}` lies in `G = D_{4,sc}(F)`.
Catalogue: rt-con-type-d-l-subgroup-g-b-l-sc-related-notation-h-i-n-1. -/
theorem x_neg_mem_typeDSubgroup (S : System F (rootsB 4) (simpleRootB 4) G) (t : F) :
    S.x (-(unitVec 4 0 + unitVec 4 1)) (ofAdd t) ∈ S.typeDSubgroup :=
  Subgroup.subset_closure (Set.mem_iUnion₂.mpr ⟨_, neg_simpleRoot_mem_rootsD, ofAdd t, rfl⟩)

/-- `h_∅(ζ) = 1`.
Catalogue: rt-con-type-d-l-subgroup-g-b-l-sc-related-notation-h-i-n-1. -/
theorem torusEltOn_empty (S : System F (rootsB 4) (simpleRootB 4) G) (ζ : Fˣ) :
    S.torusEltOn ∅ ζ = 1 := by
  simp [System.torusEltOn]

/-- `h_{{3}}(ζ) = h_{e_3}(ζ)`.
Catalogue: rt-con-type-d-l-subgroup-g-b-l-sc-related-notation-h-i-n-1. -/
theorem torusEltOn_singleton (S : System F (rootsB 4) (simpleRootB 4) G) (ζ : Fˣ) :
    S.torusEltOn {2} ζ = torusElt S.x (unitVec 4 ((2 : Fin 4) : ℕ)) ζ := by
  rw [System.torusEltOn,
    show ((List.finRange 4).filter fun i => i ∈ ({2} : Finset (Fin 4))) = [2] from by decide]
  simp

/-- `n°_1 x_{e_1}(u) n°_1⁻¹ = x_{-e_1}(u)` (as `-ϖ⁻² = 1`; at `n_{e_1}(1)` it is `x_{-e_1}(-u)`).
Catalogue: rt-con-type-d-l-subgroup-g-b-l-sc-related-notation-h-i-n-1. -/
theorem graphWeylElt_conj {l : ℕ} (hl : 0 < l) (S : System F (rootsB l) (simpleRootB l) G)
    (ϖ : {ϖ : Fˣ // (ϖ : F) ^ 2 = -1}) (u : F) :
    S.graphWeylElt ϖ * S.x (unitVec l 0) (ofAdd u) * (S.graphWeylElt ϖ)⁻¹ =
      S.x (-unitVec l 0) (ofAdd u) := by
  rw [System.graphWeylElt, S.weyl_conj _ (Or.inr ⟨0, hl, Or.inl rfl⟩), Units.val_inv_eq_inv_val,
    inv_pow, ϖ.2]
  simp

/-- Degenerate rank `l = 1`: `Φ = ∅`, so `G = ⟨X_α | α ∈ Φ⟩ = 1` inside `Ḡ = B_{1,sc}(F)`.
Catalogue: rt-con-type-d-l-subgroup-g-b-l-sc-related-notation-h-i-n-1. -/
theorem typeDSubgroup_eq_bot_one (S : System F (rootsB 1) (simpleRootB 1) G) :
    S.typeDSubgroup = ⊥ := by
  rw [System.typeDSubgroup, rootsD_one.1]
  simp

/-- `R_{{1}} = ∅`: no root of `D_4` is supported on one coordinate.
Catalogue: rt-not-adjoint-quotient-orthogonal-quotient-so-subsystem-subgroups-. -/
theorem rootsOn_rootsD_singleton : rootsOn (rootsD 4) {0} = ∅ := by
  ext v
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨i, j, hi, hj, hij, a, b, ha, hb, rfl⟩, hs⟩
  by_cases hi0 : i = 0
  · have h2 := hs ⟨j, hj⟩ (by simp only [Set.mem_singleton_iff]; omega)
    simp only [unitVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
    split_ifs at h2 <;> omega
  · have h1 := hs ⟨i, hi⟩ (by simp only [Set.mem_singleton_iff]; omega)
    simp only [unitVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    split_ifs at h1 <;> omega

/-- `e_1 ∈ R̄_{{1}}`.
Catalogue: rt-not-adjoint-quotient-orthogonal-quotient-so-subsystem-subgroups-. -/
theorem unitVec_mem_rootsOn {l : ℕ} (hl : 0 < l) {I : Set ℕ} (h0 : 0 ∈ I) :
    unitVec l 0 ∈ rootsOn (rootsB l) I ∧ -unitVec l 0 ∈ rootsOn (rootsB l) I :=
  ⟨⟨Or.inr ⟨0, hl, Or.inl rfl⟩, fun j hj => if_neg fun h : (j : ℕ) = 0 => hj (h ▸ h0)⟩,
    ⟨Or.inr ⟨0, hl, Or.inr rfl⟩, fun j hj => by
      simp only [Pi.neg_apply, unitVec]
      rw [if_neg fun h : (j : ℕ) = 0 => hj (h ▸ h0), neg_zero]⟩⟩

/-- `h_{e_1}(ζ) ∈ T_I` whenever `1 ∈ I`: `T_{{1}}` is the torus `h_{e_1}(F^×)`, not trivial.
Catalogue: rt-not-adjoint-quotient-orthogonal-quotient-so-subsystem-subgroups-. -/
theorem torusElt_mem_torusOn {l : ℕ} (hl : 0 < l) (S : System F (rootsB l) (simpleRootB l) G)
    {I : Set ℕ} (h0 : 0 ∈ I) (ζ : Fˣ) : torusElt S.x (unitVec l 0) ζ ∈ S.torusOn I := by
  obtain ⟨hB, hB'⟩ := unitVec_mem_rootsOn hl h0
  have mem : ∀ β ∈ rootsOn (rootsB l) I, ∀ s : F,
      S.x β (ofAdd s) ∈ Subgroup.closure (⋃ α ∈ rootsOn (rootsB l) I, Set.range (S.x α)) :=
    fun β hβ s => Subgroup.subset_closure (Set.mem_iUnion₂.mpr ⟨β, hβ, ofAdd s, rfl⟩)
  rw [System.torusOn, Subgroup.mem_inf]
  refine ⟨Subgroup.subset_closure (Set.mem_iUnion₂.mpr ⟨_, hB.1, ζ, rfl⟩), ?_⟩
  unfold torusElt weylElt
  exact mul_mem (mul_mem (mul_mem (mem _ hB _) (mem _ hB' _)) (mem _ hB _))
    (inv_mem (mul_mem (mul_mem (mem _ hB _) (mem _ hB' _)) (mem _ hB _)))

/-- Conditional: `π_SO(h_0) = 1` for `h_0 = h_{e_1}(-1)`, assuming `h_0 ∈ G` (as `g`), which is
not proved here. The hypothesis is unsatisfiable at the model `systemSL2` (`l = 1`: `G = ⊥`, while
`h_0 = -1 ≠ 1` off characteristic 2), so this only checks the kernel's generator.
Catalogue: rt-not-adjoint-quotient-orthogonal-quotient-so-subsystem-subgroups-. -/
theorem orthogonalQuotient_eq_one (S : System F (rootsB 4) (simpleRootB 4) G)
    (g : S.typeDSubgroup) (hg : (g : G) = torusElt S.x (unitVec 4 0) (-1)) :
    S.orthogonalQuotient g = 1 := by
  rw [System.orthogonalQuotient, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf, hg]
  exact Subgroup.subset_normalClosure (Set.mem_singleton _)

/-- `ker π = Z(G)`.
Catalogue: rt-not-adjoint-quotient-orthogonal-quotient-so-subsystem-subgroups-. -/
theorem adjointQuotient_eq_one_iff (S : System F (rootsB 4) (simpleRootB 4) G)
    (g : S.typeDSubgroup) : S.adjointQuotient g = 1 ↔ g ∈ Subgroup.center S.typeDSubgroup := by
  rw [System.adjointQuotient, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

/-- `h_0 = h_{e_1}(-1) ≠ 1` when `-1 ≠ 1` in `F` (`simplyConnected` at `t = (-1, 1, …, 1)`): the
kernel `⟨h_0⟩` of `π_SO` is not trivial away from characteristic 2.
Catalogue: rt-not-adjoint-quotient-orthogonal-quotient-so-subsystem-subgroups-. -/
theorem torusElt_unitVec_neg_one_ne_one {l : ℕ} (hl : 0 < l)
    (S : System F (rootsB l) (simpleRootB l) G) (h2 : (-1 : F) ≠ 1) :
    torusElt S.x (unitVec l 0) (-1) ≠ 1 := by
  intro h
  have key := S.simplyConnected (fun i => if (i : ℕ) = 0 then -1 else 1) (by
    refine List.prod_eq_one fun g hg => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
    by_cases hi : (i : ℕ) = 0
    · have hs : simpleRootB l i = unitVec l 0 := by simp [simpleRootB, hi]
      simp only [hi, if_true, hs]
      exact h
    · simp only [hi, if_false]
      exact mul_inv_cancel _)
  have := congrArg (fun u : Fˣ => (u : F)) (congrFun key ⟨0, hl⟩)
  simp at this
  exact h2 this

/-- Degenerate case (`p = 2`, `-1 = 1`): `h_0 = h_{e_1}(1) = 1`, so `π_SO` is injective.
Catalogue: rt-not-adjoint-quotient-orthogonal-quotient-so-subsystem-subgroups-. -/
theorem orthogonalQuotient_injective_of_neg_one_eq_one {l : ℕ}
    (S : System F (rootsB l) (simpleRootB l) G) (h2 : (-1 : Fˣ) = 1) :
    Function.Injective S.orthogonalQuotient := by
  rw [← MonoidHom.ker_eq_bot_iff, System.orthogonalQuotient, QuotientGroup.ker_mk', h2]
  have : torusElt S.x (unitVec l 0) 1 = 1 := mul_inv_cancel _
  rw [this, show Subgroup.normalClosure ({1} : Set G) = ⊥ from
    eq_bot_iff.mpr (Subgroup.normalClosure_le_normal (by simp))]
  exact Subgroup.bot_subgroupOf _

/-- Degenerate rank `l = 1` (`Φ = ∅`, `G = 1`): `H` is trivial, `π(g) = 1` for every `g`.
Catalogue: rt-not-adjoint-quotient-orthogonal-quotient-so-subsystem-subgroups-. -/
theorem adjointQuotient_eq_one_rankOne (S : System F (rootsB 1) (simpleRootB 1) G)
    (g : S.typeDSubgroup) : S.adjointQuotient g = 1 := by
  obtain ⟨g, hmem⟩ := g
  have h1 : g = 1 := by
    rw [typeDSubgroup_eq_bot_one] at hmem
    exact hmem
  subst h1
  exact map_one _

/-- `π` is trivial iff `G` is commutative.
Catalogue: rt-not-adjoint-quotient-orthogonal-quotient-so-subsystem-subgroups-. -/
theorem forall_adjointQuotient_eq_one_iff {l : ℕ} (S : System F (rootsB l) (simpleRootB l) G) :
    (∀ g, S.adjointQuotient g = 1) ↔ ∀ a b : S.typeDSubgroup, a * b = b * a := by
  simp only [System.adjointQuotient, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    Subgroup.mem_center_iff]
  exact ⟨fun h a b => h b a, fun h b a => h a b⟩

/-- `D_{1,sc}(F) = G_1 ∋ h_{e_1}(ζ)`: in rank one it is the torus `T_1`, not trivial.
Catalogue: rt-def-groups-type-d-rank-3-d-k-sc. -/
theorem torusElt_mem_levelSubgroup_one (S : System F (rootsB 4) (simpleRootB 4) G) (ζ : Fˣ) :
    torusElt S.x (unitVec 4 0) ζ ∈ S.levelSubgroup {i | i < 1} := by
  rw [System.levelSubgroup]
  exact Subgroup.mem_sup_left (torusElt_mem_torusOn (by norm_num) S (by norm_num) ζ)

/-- `e_1 + e_2 ∈ R_{[2]}`.
Catalogue: rt-def-groups-type-d-rank-3-d-k-sc. -/
theorem simpleRoot_mem_rootsOn_two : unitVec 4 0 + unitVec 4 1 ∈ rootsOn (rootsD 4) {i | i < 2} :=
  ⟨⟨0, 1, by norm_num, by norm_num, by norm_num, 1, 1, Or.inl rfl, Or.inl rfl, by
    rw [one_smul, one_smul]⟩, fun j hj => by
    simp only [Set.mem_ofPred_eq, not_lt] at hj
    have h0 : (j : ℕ) ≠ 0 := by omega
    have h1 : (j : ℕ) ≠ 1 := by omega
    simp [unitVec, h0, h1]⟩

/-- For `ε = 1` (`F = F_q`), `x_{α_1}(t) ∈ D^1_{2,sc}(q)` for every `t` with `t^q = t`.
Catalogue: rt-def-groups-type-d-rank-3-d-k-sc. -/
theorem x_mem_smallRankFinite (S : System F (rootsB 4) (simpleRootB 4) G) {q : ℕ}
    (φ : S.StandardFrobenius q) (ϖ : {ϖ : Fˣ // (ϖ : F) ^ 2 = -1}) (t : F) (ht : t ^ q = t) :
    S.x (unitVec 4 0 + unitVec 4 1) (ofAdd t) ∈ S.smallRankFinite 2 φ ϖ 1 := by
  rw [System.smallRankFinite, System.levelSubgroup, Subgroup.mem_inf]
  refine ⟨Subgroup.mem_sup_right (Subgroup.subset_closure
    (Set.mem_iUnion₂.mpr ⟨_, simpleRoot_mem_rootsOn_two, ofAdd t, rfl⟩)), ?_⟩
  show (MonoidHom.id G) _ = (if (1 : ℤˣ) = 1 then φ.toHom else _) _
  rw [if_pos rfl, φ.map_x, ht, MonoidHom.id_apply]

/-- No standard Frobenius at `q = 1` (the identity, whose fixed points are all of `G_k`).
Catalogue: rt-def-groups-type-d-rank-3-d-k-sc. -/
theorem isEmpty_standardFrobenius_one {l : ℕ} (S : System F (rootsB l) (simpleRootB l) G) :
    IsEmpty (S.StandardFrobenius 1) :=
  ⟨fun φ => lt_irrefl 1 φ.one_lt⟩

/-- For `ε = -1` (`γF_q`, `γ` conjugation by `n°_1`), `x_{e_2+e_3}(t) ∈ D^{-1}_{3,sc}(q)` whenever
`t^q = t`: `n°_1` commutes with `X_{e_2+e_3}` (`s_{e_1}` fixes `e_2 + e_3`).
Catalogue: rt-def-groups-type-d-rank-3-d-k-sc. -/
theorem x_mem_smallRankFinite_neg_one (S : System F (rootsB 4) (simpleRootB 4) G) {q : ℕ}
    (φ : S.StandardFrobenius q) (ϖ : {ϖ : Fˣ // (ϖ : F) ^ 2 = -1}) (t : F) (ht : t ^ q = t) :
    S.x (unitVec 4 1 + unitVec 4 2) (ofAdd t) ∈ S.smallRankFinite 3 φ ϖ (-1) := by
  have hR : unitVec 4 1 + unitVec 4 2 ∈ rootsOn (rootsD 4) {i | i < 3} :=
    ⟨⟨1, 2, by norm_num, by norm_num, by norm_num, 1, 1, Or.inl rfl, Or.inl rfl, by
      rw [one_smul, one_smul]⟩, fun j hj => by
      simp only [Set.mem_ofPred_eq, not_lt] at hj
      have h1 : (j : ℕ) ≠ 1 := by omega
      have h2 : (j : ℕ) ≠ 2 := by omega
      simp [unitVec, h1, h2]⟩
  have key : ∀ α, (α = unitVec 4 0 ∨ α = -unitVec 4 0) → ∀ s u : F,
      Commute (S.x α (ofAdd s)) (S.x (unitVec 4 1 + unitVec 4 2) (ofAdd u)) := by
    intro α hα s u
    have hαB : α ∈ rootsB 4 := Or.inr ⟨0, by norm_num, hα⟩
    have hn : ∀ v, v ∉ rootsB 4 → ∀ w, S.x v w = 1 := fun v hv w => by
      rw [S.x_eq_one v hv]
      rfl
    have hne : α + (unitVec 4 1 + unitVec 4 2) ≠ 0 := fun h => by
      have := congrFun h 1
      rcases hα with rfl | rfl <;> simp [unitVec] at this
    obtain ⟨c₁, c₂, c₃, hc⟩ := S.commutator α hαB _ (Or.inl hR.1) hne
    have h := hc s u
    rw [hn (α + _) ?_, hn (2 • α + _) ?_, hn (α + 2 • _) ?_, one_mul, one_mul] at h
    · exact commutatorElement_eq_one_iff_mul_comm.mp h
    all_goals
      intro hv
      have := rootsB_four_coord hv
      rcases hα with rfl | rfl <;> simp [unitVec] at this
  have hγ : Commute (S.graphWeylElt ϖ) (S.x (unitVec 4 1 + unitVec 4 2) (ofAdd t)) := by
    rw [System.graphWeylElt, weylElt]
    exact ((key _ (Or.inl rfl) _ _).mul_left (key _ (Or.inr rfl) _ _)).mul_left
      (key _ (Or.inl rfl) _ _)
  rw [System.smallRankFinite, System.levelSubgroup, Subgroup.mem_inf]
  refine ⟨Subgroup.mem_sup_right (Subgroup.subset_closure
    (Set.mem_iUnion₂.mpr ⟨_, hR, ofAdd t, rfl⟩)), ?_⟩
  show (MonoidHom.id G) _ = (if (-1 : ℤˣ) = 1 then φ.toHom else _) _
  rw [if_neg (by decide), MonoidHom.comp_apply, φ.map_x, ht, MonoidHom.id_apply,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hγ.eq, mul_inv_cancel_right]

/-- For `l = 5`, `l_1 = 1`: `X_{e_2+e_3} ≤ G_2` (`J_2 = {2, …, 5}`).
Catalogue: rt-not-subgroups-g1-g2-t1-t2-g-d-l-sc. -/
theorem x_mem_blockSubgroup_two (S : System F (rootsB 5) (simpleRootB 5) G) (t : F) :
    S.x (unitVec 5 1 + unitVec 5 2) (ofAdd t) ∈ S.blockSubgroup 1 1 := by
  have hR : unitVec 5 1 + unitVec 5 2 ∈ rootsOn (rootsD 5) {j | 1 ≤ j} :=
    ⟨⟨1, 2, by decide, by decide, by decide, 1, 1, Or.inl rfl, Or.inl rfl, by
      rw [one_smul, one_smul]⟩, fun j hj => by
      simp only [Set.mem_ofPred_eq, not_le] at hj
      have h1 : (j : ℕ) ≠ 1 := by omega
      have h2 : (j : ℕ) ≠ 2 := by omega
      simp [unitVec, h1, h2]⟩
  rw [System.blockSubgroup, if_neg (by decide), System.levelSubgroup]
  exact Subgroup.mem_sup_right
    (Subgroup.subset_closure (Set.mem_iUnion₂.mpr ⟨_, hR, ofAdd t, rfl⟩))

/-- For `l = 5`, `l_1 = 1`: `G_1 = T_1 ∋ h_{e_1}(ζ)`.
Catalogue: rt-not-subgroups-g1-g2-t1-t2-g-d-l-sc. -/
theorem torusElt_mem_blockSubgroup_one (S : System F (rootsB 5) (simpleRootB 5) G) (ζ : Fˣ) :
    torusElt S.x (unitVec 5 0) ζ ∈ S.blockSubgroup 1 0 := by
  rw [System.blockSubgroup, if_pos rfl, System.levelSubgroup]
  exact Subgroup.mem_sup_left (torusElt_mem_torusOn (by norm_num) S (by norm_num) ζ)

end ChevalleyGroup.Sanity

namespace ChevalleyGroup.Sanity

open Matrix
open scoped MatrixGroups

noncomputable section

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
def systemSL2ClosureZMod3 :
    System (AlgebraicClosure (ZMod 3)) (rootsB 1) (simpleRootB 1)
      SL(2, AlgebraicClosure (ZMod 3)) :=
  systemSL2 _

/-- The standard Frobenius `F_3` of `SL_2(F̄_3)`: `x_α(t) ↦ x_α(t^3)` (fixed points `SL_2(3)`).
See more: cabanes-spath-mckay, Definition 3.17, p. 25.
Catalogue: rt-def-groups-type-d-rank-3-d-k-sc. -/
def frobeniusSL2ClosureZMod3 :
    systemSL2ClosureZMod3.StandardFrobenius 3 :=
  standardFrobeniusSL2 _ 3 (by norm_num)

end

end ChevalleyGroup.Sanity
