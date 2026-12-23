import Canon.Other.Proofs.Lemmas.Manifold.Cup.FormProperties

/-!
# The part of chains and classes over a clopen set

A chain falls apart along a clopen set, compatibly with the boundary, so a first cohomology class
has a part over a clopen set: the class that agrees with it there and is zero on the rest.
-/

noncomputable section

open Set

namespace Canon

variable {X : Type} [TopologicalSpace X] {n : ℕ}

open scoped Classical in
/-- The part of a chain in a set: the simplices whose last vertex lies there. -/
def chainPart (U : Set X) (n : ℕ) : singularChains X n →+ singularChains X n :=
  evalChain fun σ ↦ if σ (simplexVertex (Fin.last n)) ∈ U then σ.toChain else 0

theorem range_subset_or_of_isClopen {U : Set X} (hU : IsClopen U) (σ : SingularSimplex X n) :
    range σ ⊆ U ∨ range σ ⊆ Uᶜ :=
  (isPreconnected_range σ.continuous).subset_or_subset hU.isOpen hU.compl.isOpen
    disjoint_compl_right (by simp)

theorem chainPart_mem_chainsWithin {U : Set X} (hU : IsClopen U) (c : singularChains X n) :
    chainPart U n c ∈ chainsWithin U n := by
  refine chainsOf_le (H := (chainsWithin U n).comap (chainPart U n)) (fun σ _ ↦ ?_)
    (show c ∈ chainsOf fun _ : SingularSimplex X n ↦ True by
      rw [chainsOf_true]; exact AddSubgroup.mem_top c)
  rw [AddSubgroup.mem_comap, chainPart, evalChain_toChain]
  split_ifs with h
  · exact toChain_mem_chainsOf ((range_subset_or_of_isClopen hU σ).resolve_right
      fun h' ↦ h' ⟨_, rfl⟩ h)
  · exact zero_mem _

theorem sub_chainPart_mem_chainsWithin {U : Set X} (hU : IsClopen U) (c : singularChains X n) :
    c - chainPart U n c ∈ chainsWithin Uᶜ n := by
  refine chainsOf_le (H := (chainsWithin Uᶜ n).comap (AddMonoidHom.id _ - chainPart U n))
    (fun σ _ ↦ ?_) (show c ∈ chainsOf fun _ : SingularSimplex X n ↦ True by
      rw [chainsOf_true]; exact AddSubgroup.mem_top c)
  rw [AddSubgroup.mem_comap, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, chainPart,
    evalChain_toChain]
  split_ifs with h
  · rw [sub_self]; exact zero_mem _
  · rw [sub_zero]
    exact toChain_mem_chainsOf ((range_subset_or_of_isClopen hU σ).resolve_left
      fun h' ↦ h (h' ⟨_, rfl⟩))

/-- Taking the part in a clopen set commutes with the boundary. -/
theorem singularBoundary_chainPart {U : Set X} (hU : IsClopen U) (c : singularChains X (n + 1)) :
    singularBoundary X n (chainPart U (n + 1) c) = chainPart U n (singularBoundary X n c) := by
  classical
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := (singularBoundary X n).comp (chainPart U (n + 1)))
    (g := (chainPart U n).comp (singularBoundary X n)) fun σ ↦ ?_) c
  simp only [AddMonoidHom.comp_apply, chainPart, evalChain_toChain, singularBoundary_toChain,
    map_sum, map_zsmul]
  have hmem : ∀ (i : Fin (n + 2)), (σ.face i (simplexVertex (Fin.last n)) ∈ U ↔
      σ (simplexVertex (Fin.last (n + 1))) ∈ U) := fun i ↦ by
    have hr : σ.face i (simplexVertex (Fin.last n)) ∈ range σ := ⟨_, rfl⟩
    rcases range_subset_or_of_isClopen hU σ with h | h
    · exact iff_of_true (h hr) (h ⟨_, rfl⟩)
    · exact iff_of_false (h hr) (h ⟨_, rfl⟩)
  simp only [hmem]
  split_ifs with h <;> simp [singularBoundary_toChain, zsmul_zero]

theorem evalChain_chainPart {A : Type} [AddCommGroup A] (U : Set X)
    (a : SingularSimplex X n → A) (c : singularChains X n) :
    evalChain a (chainPart U n c) =
      evalChain (fun σ ↦ open scoped Classical in
        if σ (simplexVertex (Fin.last n)) ∈ U then a σ else 0) c := by
  classical
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := (evalChain a).comp (chainPart U n)) fun σ ↦ ?_) c
  simp only [AddMonoidHom.comp_apply, chainPart, evalChain_toChain]
  split_ifs with h <;> simp

/-- Taking parts commutes with a map. -/
theorem pushChain_chainPart {Y : Type} [TopologicalSpace Y] (f : C(Y, X)) (U : Set X)
    (c : singularChains Y n) :
    pushChain f n (chainPart (f ⁻¹' U) n c) = chainPart U n (pushChain f n c) := by
  classical
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := (pushChain f n).comp (chainPart (f ⁻¹' U) n))
    (g := (chainPart U n).comp (pushChain f n)) fun σ ↦ ?_) c
  simp only [AddMonoidHom.comp_apply, chainPart, evalChain_toChain, pushChain_toChain,
    mem_preimage, ContinuousMap.comp_apply]
  split_ifs with h <;> simp

theorem chainPart_add_chainPart_compl (U : Set X) (c : singularChains X n) :
    chainPart U n c + chainPart Uᶜ n c = c := by
  classical
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := chainPart U n + chainPart Uᶜ n) (g := AddMonoidHom.id _) fun σ ↦ ?_) c
  simp only [AddMonoidHom.add_apply, chainPart, evalChain_toChain, mem_compl_iff,
    AddMonoidHom.id_apply]
  split_ifs <;> simp

section Classes

variable {U : Set X} (hU : IsClopen U)

/-- The part of a cycle over a clopen set, a cycle. -/
def cyclePart : singularCycles X 0 →+ singularCycles X 0 :=
  ((chainPart U 1).comp (singularCycles X 0).subtype).codRestrict _ fun z ↦ by
    show singularBoundary X 0 (chainPart U 1 z.1) = 0
    rw [singularBoundary_chainPart hU, show singularBoundary X 0 z.1 = 0 from z.2, map_zero]

/-- The part of a homology class over a clopen set. -/
def homologyPart : singularHomology 1 X →+ singularHomology 1 X :=
  (cycleClass X 0).liftOfSurjective cycleClass_surjective
    ⟨(cycleClass X 0).comp (cyclePart hU), fun z hz ↦ by
      obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff z).1 hz
      refine (cycleClass_eq_zero_iff _).2 ⟨chainPart U 2 w, ?_⟩
      rw [singularBoundary_chainPart hU, hw]
      rfl⟩

theorem homologyPart_cycleClass (z : singularCycles X 0) :
    homologyPart hU (cycleClass X 0 z) = cycleClass X 0 (cyclePart hU z) :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ z

/-- The part of a class over a clopen set. -/
def clopenPart : RealFirstCohomology X →ₗ[ℝ] RealFirstCohomology X where
  toFun u := u.comp (homologyPart hU)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem clopenPart_cycleClass (u : RealFirstCohomology X) (z : singularCycles X 0) :
    clopenPart hU u (cycleClass X 0 z) = u (cycleClass X 0 (cyclePart hU z)) :=
  congrArg u (homologyPart_cycleClass hU z)

/-- Parts pull back to parts. -/
theorem map_clopenPart {Y : Type} [TopologicalSpace Y] (f : C(Y, X)) (u : RealFirstCohomology X) :
    RealFirstCohomology.map f (clopenPart hU u) =
      clopenPart (hU.preimage f.continuous) (RealFirstCohomology.map f u) := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := cycleClass_surjective x
  have hcyc : ∀ z : singularCycles Y 0, pushChain f 1 z.1 ∈ singularCycles X 0 := fun z ↦ by
    show singularBoundary X 0 _ = 0
    rw [← pushChain_singularBoundary, show singularBoundary Y 0 z.1 = 0 from z.2, map_zero]
  show clopenPart hU u (singularHomologyMap 1 f (cycleClass Y 0 z)) = _
  rw [singularHomologyMap_cycleClass f z (hcyc z), clopenPart_cycleClass, clopenPart_cycleClass]
  show _ = u (singularHomologyMap 1 f _)
  rw [singularHomologyMap_cycleClass f _ (hcyc _)]
  exact congrArg u (congrArg (cycleClass X 0) (Subtype.ext (pushChain_chainPart f U z.1).symm))

theorem clopenPart_add_clopenPart_compl (u : RealFirstCohomology X) :
    clopenPart hU u + clopenPart hU.compl u = u := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := cycleClass_surjective x
  rw [AddMonoidHom.add_apply, clopenPart_cycleClass, clopenPart_cycleClass, ← map_add, ← map_add]
  exact congrArg u (congrArg (cycleClass X 0) (Subtype.ext (chainPart_add_chainPart_compl U z.1)))

/-- The part over a set of the part over another is the part over their intersection. -/
theorem clopenPart_clopenPart {U' : Set X} (hU' : IsClopen U') (u : RealFirstCohomology X) :
    clopenPart hU (clopenPart hU' u) = clopenPart (hU.inter hU') u := by
  classical
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := cycleClass_surjective x
  rw [clopenPart_cycleClass, clopenPart_cycleClass, clopenPart_cycleClass]
  refine congrArg u (congrArg (cycleClass X 0) (Subtype.ext (DFunLike.congr_fun
    (singularChains_addHom_ext (f := (chainPart U' 1).comp (chainPart U 1))
      (g := chainPart (U ∩ U') 1) fun σ ↦ ?_) z.1)))
  simp only [AddMonoidHom.comp_apply, chainPart, evalChain_toChain, mem_inter_iff]
  split_ifs <;> simp_all

/-- A class that vanishes on a clopen set has no part there. -/
theorem clopenPart_eq_zero {u : RealFirstCohomology X}
    (h : RealFirstCohomology.map (subtypeInclusion U) u = 0) : clopenPart hU u = 0 := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := cycleClass_surjective x
  rw [clopenPart_cycleClass]
  have hp := pushChain_chainRestriction (chainPart_mem_chainsWithin hU z.1)
  have hc : chainRestriction U 1 (chainPart U 1 z.1) ∈ singularCycles U 0 := by
    show singularBoundary U 0 _ = 0
    refine pushChain_subtypeInclusion_injective _ ?_
    rw [pushChain_singularBoundary, hp, map_zero]
    exact (cyclePart hU z).2
  have e : cycleClass X 0 (cyclePart hU z) =
      singularHomologyMap 1 (subtypeInclusion U) (cycleClass U 0 ⟨_, hc⟩) := by
    rw [singularHomologyMap_cycleClass _ _ (hp.symm ▸ (cyclePart hU z).2)]
    exact congrArg (cycleClass X 0) (Subtype.ext hp.symm)
  rw [e]
  exact DFunLike.congr_fun h _

/-- The part of a class vanishes outside the set. -/
theorem map_compl_clopenPart (u : RealFirstCohomology X) :
    RealFirstCohomology.map (subtypeInclusion Uᶜ) (clopenPart hU u) = 0 := by
  rw [map_clopenPart]
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨z, rfl⟩ := cycleClass_surjective x
  rw [clopenPart_cycleClass]
  have hz : cyclePart (hU.preimage (subtypeInclusion Uᶜ).continuous) z = 0 := by
    refine Subtype.ext (DFunLike.congr_fun (singularChains_addHom_ext
      (f := chainPart (subtypeInclusion Uᶜ ⁻¹' U) 1) (g := 0) fun σ ↦ ?_) z.1)
    rw [chainPart, evalChain_toChain,
      if_neg (show σ (simplexVertex (Fin.last 1)) ∉ subtypeInclusion Uᶜ ⁻¹' U from
        fun h ↦ (σ (simplexVertex (Fin.last 1))).2 h),
      AddMonoidHom.zero_apply]
  rw [hz, map_zero, map_zero]
  rfl

end Classes

end Canon

end
