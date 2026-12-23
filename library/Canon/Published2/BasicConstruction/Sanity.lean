import Canon.Lemmas.Links2.GNS.BasicConstruction
import Canon.Lemmas.Links3.Subfactor.TracialBasicConstruction
import Canon.Published2.BasicConstruction
import Canon.Published2.GNS.Trace.Sanity
import Canon.Subfactor.JonesTower

/-!
# Tests for the Jones basic construction
-/

namespace Published2.BasicConstructionTest

open scoped InnerProductSpace
open TracialState AdmissibleFunctional

universe u

section General

variable {A : Type u} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (τ : TracialState A)
  (N : StarSubalgebra ℂ A)

/-- The restriction of a tracial state to a subalgebra. -/
noncomputable def restrict : TracialState N where
  toLinearMap := τ.toLinearMap ∘ₗ N.subtype.toLinearMap
  nonneg n := τ.nonneg n
  bounded n := (τ.bounded n).imp fun _ h m => h m
  map_one := τ.map_one
  map_mul_comm n m := τ.map_mul_comm n m

/-- The closed subspace of a subalgebra is the Hilbert space of the restricted trace. -/
theorem exists_isometry : ∃ V : (restrict τ N).L2 →ₗᵢ[ℂ] τ.L2,
    (∀ n, V ((restrict τ N).toL2 n) = τ.toL2 n) ∧ V.toLinearMap.range = τ.l2Subspace N := by
  have hn : ∀ n : N, ‖τ.toL2 n‖ = ‖(restrict τ N).toL2 n‖ := fun n => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj, norm_toL2_sq,
      norm_toL2_sq]
    rfl
  let V := (τ.toL2 ∘ₗ N.subtype.toLinearMap).extendOfNorm (restrict τ N).toL2
  have hV : ∀ n, V ((restrict τ N).toL2 n) = τ.toL2 n :=
    LinearMap.extendOfNorm_eq (restrict τ N).denseRange_toL2 ⟨1, fun n => by simpa using (hn n).le⟩
  have hV' : ∀ x, ‖V x‖ = ‖x‖ := fun x =>
    (restrict τ N).denseRange_toL2.induction_on x (isClosed_eq (by fun_prop) (by fun_prop))
      fun n => by rw [hV, hn]
  let W : (restrict τ N).L2 →ₗᵢ[ℂ] τ.L2 := ⟨V.toLinearMap, hV'⟩
  refine ⟨W, hV, le_antisymm ?_ fun x hx => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (restrict τ N).denseRange_toL2.induction_on x
      (τ.isClosed_l2Subspace.preimage W.continuous)
      fun n => (hV n).symm ▸ τ.toL2_mem_l2Subspace n.2
  · exact τ.l2Subspace_induction W.isometry.isClosedEmbedding.isClosed_range
      (fun n hn => ⟨(restrict τ N).toL2 ⟨n, hn⟩, hV ⟨n, hn⟩⟩) hx

/-- The Jones projection is the orthogonal projection onto this subspace. -/
theorem isStarProjection : IsStarProjection (τ.jonesProjection N) ∧
    Set.range (τ.jonesProjection N) = τ.l2Subspace N :=
  ⟨isStarProjection_starProjection,
    congrArg SetLike.coe (Submodule.range_starProjection (τ.l2Subspace N))⟩

/-- The Jones projection is one in the sense of the Jones tower. -/
theorem isJonesProjection (tr : (τ.L2 →L[ℂ] τ.L2) →ₗ[ℂ] ℂ) (h : ∀ a, tr (τ.leftMul a) = τ a) :
    Subfactor.IsJonesProjection (N.map τ.leftMul) τ.leftMul.range (τ.jonesProjection N) tr := by
  have hd : {ξ | ∃ x : StarAlgebra.adjoin ℂ
      ((τ.leftMul.range : Set (τ.L2 →L[ℂ] τ.L2)) ∪ {τ.jonesProjection N}),
      x.1 (τ.toL2 1) = ξ ∧ x.1 ∈ N.map τ.leftMul} = τ.toL2 '' N := by
    ext ξ
    constructor
    · rintro ⟨⟨_, _⟩, rfl, n, hn, rfl⟩
      exact ⟨n, hn, by simp⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨⟨τ.leftMul n, StarAlgebra.subset_adjoin _ _ (.inl ⟨n, rfl⟩)⟩, by simp, n, hn, rfl⟩
  refine ⟨τ.L2, _, _, inferInstance, StarSubalgebra.subtype _, τ.toL2 1, Subtype.val_injective,
    ?_, ?_, ⟨τ.jonesProjection N, StarAlgebra.subset_adjoin _ _ (.inr rfl)⟩,
    (isStarProjection τ N).1, rfl, ?_⟩
  · rintro ⟨_, _⟩ ⟨a, rfl⟩
    simpa using (h a).symm
  · refine τ.denseRange_toL2.mono ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨τ.leftMul a, StarAlgebra.subset_adjoin _ _ (.inl ⟨a, rfl⟩)⟩, by simp, a, rfl⟩
  · exact (isStarProjection τ N).2.trans (congrArg closure hd.symm)

/-! ### The conditional expectation -/

section Expectation

variable {τ N} {E : A → A} (hE : ∀ a, E a ∈ N) (hτ : ∀ a, ∀ n ∈ N, τ (E a * n) = τ (a * n))

include hE hτ

/-- On the algebra the Jones projection is the conditional expectation. -/
theorem jonesProjection_toL2_expectation (a : A) :
    τ.jonesProjection N (τ.toL2 a) = τ.toL2 (E a) := by
  refine τ.jonesProjection_eq (τ.toL2_mem_l2Subspace (hE a)) fun n hn => ?_
  have h := hτ a (star n) (star_mem hn)
  rw [← inner_conj_symm, inner_sub_right, inner_toL2, inner_toL2, τ.map_mul_comm (star n) a,
    τ.map_mul_comm (star n) (E a), h, sub_self, map_zero]

/-- The Jones projection `e` implements the conditional expectation: `e x e = E x e`. -/
theorem jonesProjection_mul_mul (x : A) :
    τ.jonesProjection N * τ.leftMul x * τ.jonesProjection N =
      τ.leftMul (E x) * τ.jonesProjection N := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  refine τ.l2Subspace_induction (p := fun η => τ.jonesProjection N (τ.leftMul x η) =
    τ.leftMul (E x) η) (isClosed_eq (by fun_prop) (by fun_prop)) (fun n hn => ?_)
    (Submodule.starProjection_apply_mem (τ.l2Subspace N) ξ)
  have h := DFunLike.congr_fun (τ.jonesProjection_rightMul hn) (τ.toL2 x)
  rwa [mul_apply_eq_comp, mul_apply_eq_comp, rightMul_toL2,
    jonesProjection_toL2_expectation hE hτ x, rightMul_toL2, ← leftMul_toL2, ← leftMul_toL2] at h

/-- For a faithful trace the subalgebra consists of the elements that commute with the Jones
projection. -/
theorem mem_iff_comm (hf : ∀ a, τ (star a * a) = 0 → a = 0) (a : A) :
    a ∈ N ↔ τ.jonesProjection N * τ.leftMul a = τ.leftMul a * τ.jonesProjection N := by
  refine ⟨τ.jonesProjection_leftMul, fun h => ?_⟩
  have h₁ := DFunLike.congr_fun h (τ.toL2 1)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, τ.jonesProjection_toL2 (one_mem N), leftMul_toL2,
    mul_one, jonesProjection_toL2_expectation hE hτ] at h₁
  exact (GNSTest.injective_of_faithful τ hf).1 h₁ ▸ hE a

end Expectation

/-! ### The basic construction -/

/-- The basic construction is the smallest von Neumann algebra that contains the algebra and the
Jones projection. -/
theorem isGeneratedBy : (τ.basicConstruction N).IsGeneratedBy
    (Set.range τ.leftMul ∪ {τ.jonesProjection N}) :=
  VonNeumannAlgebra.isGeneratedBy_generated _

/-- The basic construction is `J N' J`. -/
theorem mem_iff_conjugation (T : τ.L2 →L[ℂ] τ.L2) : T ∈ τ.basicConstruction N ↔
    ∃ S : τ.L2 →L[ℂ] τ.L2, (∀ n ∈ N, τ.leftMul n * S = S * τ.leftMul n) ∧
      ∀ ξ, T ξ = τ.conjugation (S (τ.conjugation ξ)) := by
  rw [mem_basicConstruction_iff]
  constructor
  · intro hT
    let J : τ.L2 →SL[starRingEnd ℂ] τ.L2 := τ.conjugation.toContinuousLinearEquiv
    have hS : ∀ ξ, J.comp (T.comp J) ξ = τ.conjugation (T (τ.conjugation ξ)) := fun ξ => rfl
    refine ⟨J.comp (T.comp J), fun n hn => ContinuousLinearMap.ext fun ξ => ?_, fun ξ => ?_⟩
    · have h := congrArg τ.conjugation (DFunLike.congr_fun (hT _ (star_mem hn)) (τ.conjugation ξ))
      rwa [mul_apply_eq_comp, mul_apply_eq_comp, ← conjugation_leftMul_conjugation,
        ← conjugation_leftMul_conjugation, conjugation_conjugation, conjugation_conjugation] at h
    · rw [hS, conjugation_conjugation, conjugation_conjugation]
  · rintro ⟨S, hS, hT⟩ n hn
    refine ContinuousLinearMap.ext fun ξ => ?_
    have h := congrArg τ.conjugation (DFunLike.congr_fun (hS _ (star_mem hn)) (τ.conjugation ξ))
    rw [mul_apply_eq_comp, mul_apply_eq_comp] at h
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ← star_star n, ← conjugation_leftMul_conjugation,
      ← conjugation_leftMul_conjugation, hT, hT, conjugation_conjugation, conjugation_conjugation,
      h]

/-- The basic construction of the whole algebra adds nothing. -/
theorem basicConstruction_top : τ.jonesProjection ⊤ = 1 ∧
    τ.basicConstruction ⊤ = τ.leftMul.generatedVonNeumannAlgebra := by
  have h : τ.jonesProjection ⊤ = 1 := τ.ext_toL2 fun a => τ.jonesProjection_toL2 trivial
  refine ⟨h, le_antisymm (VonNeumannAlgebra.generated_le ?_) ?_⟩
  · rw [generatedVonNeumannAlgebra_eq, h]
    rintro _ (⟨a, rfl⟩ | rfl)
    · exact VonNeumannAlgebra.mem_bicommutant_of_mem (A := τ.leftMul.range) ⟨a, rfl⟩
    · exact one_mem _
  · rw [generatedVonNeumannAlgebra_eq]
    refine VonNeumannAlgebra.bicommutant_le ?_
    rintro _ ⟨a, rfl⟩
    exact VonNeumannAlgebra.subset_generated _ (.inl ⟨a, rfl⟩)

/-- The Jones projection of the scalars is the projection onto the line of the unit. -/
theorem jonesProjection_bot (ξ : τ.L2) :
    τ.jonesProjection ⊥ ξ = ⟪τ.toL2 1, ξ⟫_ℂ • τ.toL2 1 := by
  refine τ.jonesProjection_eq (Submodule.smul_mem _ _ (τ.toL2_mem_l2Subspace (one_mem _)))
    fun n hn => ?_
  obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.1 hn
  have h₁ : ⟪τ.toL2 1, τ.toL2 1⟫_ℂ = 1 := by rw [inner_toL2, star_one, one_mul, τ.map_one]
  rw [Algebra.algebraMap_eq_smul_one, map_smul, inner_smul_right,
    inner_sub_left, inner_smul_left, h₁, inner_conj_symm, mul_one, sub_self, mul_zero]

/-- The basic construction of the scalars consists of all bounded operators. -/
theorem mem_basicConstruction_bot (T : τ.L2 →L[ℂ] τ.L2) : T ∈ τ.basicConstruction ⊥ := by
  refine τ.mem_basicConstruction_iff.2 fun n hn => ?_
  obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.1 hn
  simp [Algebra.algebraMap_eq_smul_one]

/-- For factors of type II₁ it is the basic construction of the subfactor. -/
theorem isBasicConstruction
    (hN : (VonNeumannAlgebra.generated (τ.leftMul '' N)).IsIIOneFactor)
    (hM : (VonNeumannAlgebra.generated (Set.range τ.leftMul)).IsIIOneFactor) :
    Published.Subfactor.IsBasicConstruction (.generated (τ.leftMul '' N))
      (.generated (Set.range τ.leftMul)) (τ.basicConstruction N) (τ.jonesProjection N) :=
  τ.isBasicConstruction N hN hM

end General

/-! ### Group von Neumann algebras -/

section Group

open GroupVonNeumann TraceGNSTest

variable {G : Type*} [Group G] (Λ : Subgroup G)

/-- The von Neumann algebra of a subgroup, in that of the group. -/
noncomputable def subgroupVN : StarSubalgebra ℂ (groupVN (⊤ : Subgroup G)).toStarSubalgebra :=
  (groupVN Λ).toStarSubalgebra.comap (groupVN (⊤ : Subgroup G)).toStarSubalgebra.subtype

/-- The Jones projection of the algebra of a subgroup fixes the elements of the subgroup and kills
the other elements of the group. -/
theorem jonesProjection_translation (g : G) [Decidable (g ∈ Λ)] :
    (groupState G).jonesProjection (subgroupVN Λ) ((groupState G).toL2 (translation g)) =
      if g ∈ Λ then (groupState G).toL2 (translation g) else 0 := by
  split_ifs with hg
  · exact (groupState G).jonesProjection_toL2 (leftRegular_mem_groupVN hg)
  · refine (groupState G).jonesProjection_eq (zero_mem _) fun n hn => ?_
    rw [sub_zero]
    refine (TraceGNSTest.inner_toL2 (isTrace_groupVN (⊤ : Subgroup G)) (translation g) n).trans ?_
    calc groupTrace (star (leftRegular G g) * n.1)
        = n.1 (delta 1) g := by
          rw [star_leftRegular, groupTrace_eq, mul_apply_eq_comp, leftRegular_apply, inv_inv,
            mul_one]
      _ = 0 := apply_delta_one_eq_zero_of_notMem hn hg

end Group

end Published2.BasicConstructionTest
