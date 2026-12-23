import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalChains
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Sphere

/-!
# Euclidean space modulo the chains missing a compact set

Above the dimension every cycle modulo the chains missing a compact set is null, and in the
dimension it is null as soon as it is so at every point of the set.
-/

noncomputable section

open Metric Set Module

namespace Canon

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem continuous_inv_norm_sub {x : E} {S : Set E} (hS : x ∉ S) :
    Continuous fun y : S ↦ ‖(y : E) - x‖⁻¹ :=
  Continuous.inv₀ (by fun_prop) fun y ↦
    norm_ne_zero_iff.2 (sub_ne_zero.2 fun h : (y : E) = x ↦ hS (h ▸ y.2))

/-- Moving away from `x` by `R` along the rays from `x`. -/
def pushOutward (x : E) (R : ℝ) : C(↥({x}ᶜ : Set E), E) where
  toFun y := (y : E) + (R / ‖(y : E) - x‖) • ((y : E) - x)
  continuous_toFun := by
    have := continuous_inv_norm_sub (x := x) (S := {x}ᶜ) (fun h ↦ h rfl)
    simp only [div_eq_mul_inv]
    fun_prop

theorem dist_pushOutward (x : E) {R : ℝ} (hR : 0 ≤ R) (y : ↥({x}ᶜ : Set E)) :
    dist (pushOutward x R y) x = dist (y : E) x + R := by
  have h : (pushOutward x R y) - x = (1 + R / ‖(y : E) - x‖) • ((y : E) - x) := by
    show ((y : E) + (R / ‖(y : E) - x‖) • ((y : E) - x)) - x = _
    rw [add_smul, one_smul]
    abel
  have hy : 0 < ‖(y : E) - x‖ := norm_pos_iff.2 (sub_ne_zero.2 y.2)
  rw [dist_eq_norm, dist_eq_norm, h, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  field_simp

/-- Moving outwards along a ray from a point of a convex set cannot lead into it. -/
theorem notMem_of_convex {K : Set E} (hK : Convex ℝ K) {x y : E} (hx : x ∈ K) (hy : y ∉ K) {a : ℝ}
    (ha : 0 ≤ a) : y + a • (y - x) ∉ K := fun h ↦ by
  refine hy ?_
  have : y = (1 - (1 + a)⁻¹) • x + (1 + a)⁻¹ • (y + a • (y - x)) := by
    have ha' : (1 + a) ≠ 0 := by positivity
    match_scalars <;> field_simp <;> ring
  rw [this]
  have h1 : (1 + a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  exact hK hx h (sub_nonneg.2 h1) (by positivity) (sub_add_cancel 1 _)

/-- The unit sphere about `x`, inside the space without `x`. -/
def puncturedSphereMap (x : E) : C(sphere (0 : E) 1, ↥({x}ᶜ : Set E)) :=
  ⟨fun u ↦ ⟨x + u, by simp [ne_zero_of_mem_unit_sphere u]⟩, by fun_prop⟩

/-- The reduced homology of the punctured space comes from the sphere about the point. -/
theorem surjective_reducedMap_puncturedSphereMap (x : E) (i : ℕ) :
    Function.Surjective (reducedMap (puncturedSphereMap x) i) := fun a ↦ by
  let f : C(↥({x}ᶜ : Set E), sphere (0 : E) 1) := (unitSphereRetraction E).comp
    ⟨fun y ↦ ⟨(y : E) - x, sub_ne_zero.2 y.2⟩,
      (continuous_subtype_val.sub continuous_const).subtype_mk _⟩
  have hgf : ((puncturedSphereMap x).comp f).Homotopic (ContinuousMap.id _) := by
    refine ⟨{ toFun := fun p ↦ ⟨x + ((1 - (p.1 : ℝ)) * ‖(p.2 : E) - x‖⁻¹ + p.1) • ((p.2 : E) - x),
        ?_⟩
              continuous_toFun := ?_
              map_zero_left := fun y ↦ Subtype.ext (by simp [f, puncturedSphereMap])
              map_one_left := fun y ↦ Subtype.ext (by simp) }⟩
    · have hy : 0 < ‖(p.2 : E) - x‖ := norm_pos_iff.2 (sub_ne_zero.2 p.2.2)
      have : 0 < (1 - (p.1 : ℝ)) * ‖(p.2 : E) - x‖⁻¹ + p.1 := by
        rcases p.1.2.1.eq_or_lt with h | h
        · rw [← h]; simp [hy]
        · have := sub_nonneg.2 p.1.2.2
          positivity
      simpa [this.ne'] using sub_ne_zero.2 p.2.2
    · have := continuous_inv_norm_sub (x := x) (S := {x}ᶜ) (fun h ↦ h rfl)
      have h2 := this.comp (continuous_snd (X := unitInterval))
      simp only [Function.comp_def] at h2
      exact Continuous.subtype_mk (by fun_prop) _
  exact ⟨reducedMap f i a, by
    rw [← reducedMap_comp, reducedMap_eq_of_homotopic hgf, reducedMap_id]⟩

variable [FiniteDimensional ℝ E]

/-- Outside the degree of the sphere about `x`, cycles of the space without `x` bound. -/
theorem exists_boundary_eq_of_punctured {x : E} {i : ℕ} (hE : finrank ℝ E ≠ 0)
    (hi : i + 1 ≠ finrank ℝ E) {y : singularChains E i} (hy : y ∈ chainsWithin {x}ᶜ i)
    (hc : y ∈ reducedCycles E i) :
    ∃ v ∈ chainsWithin ({x}ᶜ : Set E) (i + 1), singularBoundary E i v = y := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hE
  obtain ⟨y', rfl⟩ := exists_pushChain_eq hy
  have hy' : y' ∈ reducedCycles ↥({x}ᶜ : Set E) i := mem_reducedCycles_of_pushChain hc
  have := (reducedHomology_sphere m E hm).2 i (by omega)
  have := (surjective_reducedMap_puncturedSphereMap x i).subsingleton
  obtain ⟨w, hw⟩ := reducedClass_eq_zero.1
    (Subsingleton.elim (reducedClass (⟨y', hy'⟩ : reducedCycles _ i)) 0)
  exact ⟨pushChain (subtypeInclusion _) (i + 1) w, pushChain_mem _ (fun z ↦ z.2) _,
    by rw [← pushChain_singularBoundary, hw]⟩

omit [FiniteDimensional ℝ E] in
/-- A cycle of positive degree of a vector space bounds. -/
theorem exists_boundary_eq_of_cycle {i : ℕ} {z : singularChains E (i + 1)}
    (hz : singularBoundary E i z = 0) : ∃ a, singularBoundary E (i + 1) a = z := by
  have := subsingleton_reducedHomology_of_contractible (X := E) (n := i + 1)
  exact reducedClass_eq_zero.1 (Subsingleton.elim (reducedClass (⟨z, hz⟩ : reducedCycles E _)) 0)

/-- Above the dimension a cycle modulo the chains missing a point is null. -/
theorem isNullAway_singleton_of_lt {x : E} {i : ℕ} (hE : finrank ℝ E ≠ 0) (hi : finrank ℝ E < i)
    {z : singularChains E i} (hz : IsCycleAway {x} z) : IsNullAway {x} z := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hi)
  obtain ⟨v, hv, hvz⟩ := exists_boundary_eq_of_punctured hE (by omega)
    (isCycleAway_succ.1 hz) (singularBoundary_mem_reducedCycles z)
  obtain ⟨a, ha⟩ := exists_boundary_eq_of_cycle (z := z - v) (by rw [map_sub, hvz, sub_self])
  refine ⟨a, ?_⟩
  rw [ha, sub_sub_cancel]
  exact hv

omit [FiniteDimensional ℝ E] in
/-- For a compact convex set, being null at one of its points is being null at all of it. -/
theorem IsNullAway.of_singleton {K : Set E} (hK : Convex ℝ K) (hKc : IsCompact K) {x : E}
    (hx : x ∈ K) {i : ℕ} {z : singularChains E (i + 1)} (hz : IsCycleAway K z)
    (h : IsNullAway {x} z) : IsNullAway K z := by
  obtain ⟨R, hR, hKR⟩ := hKc.isBounded.subset_closedBall_lt 0 x
  obtain ⟨a, ha⟩ := h
  obtain ⟨v', hv'⟩ := exists_pushChain_eq ha
  have hout : ∀ y, pushOutward x R y ∈ Kᶜ := fun y hy ↦ by
    have := mem_closedBall.1 (hKR hy)
    rw [dist_pushOutward x hR.le] at this
    have hpos : 0 < dist (y : E) x := dist_pos.2 y.2
    linarith
  let r : C(↥({x}ᶜ : Set E), ↥(Kᶜ)) := ⟨fun y ↦ ⟨pushOutward x R y, hout y⟩,
    (pushOutward x R).continuous.subtype_mk _⟩
  let j : C(↥(Kᶜ), ↥({x}ᶜ : Set E)) := ⟨fun y ↦ ⟨y, fun h ↦ y.2 (h.symm ▸ hx)⟩,
    continuous_subtype_val.subtype_mk _⟩
  have hrj : (r.comp j).Homotopic (ContinuousMap.id _) := by
    refine ⟨{ toFun := fun p ↦ ⟨(p.2 : E) + ((1 - (p.1 : ℝ)) * (R / ‖(p.2 : E) - x‖)) •
        ((p.2 : E) - x), notMem_of_convex hK hx p.2.2 (by
          have := sub_nonneg.2 p.1.2.2
          positivity)⟩
              continuous_toFun := ?_
              map_zero_left := fun y ↦ Subtype.ext (by simp [r, j, pushOutward])
              map_one_left := fun y ↦ Subtype.ext (by simp) }⟩
    have := continuous_inv_norm_sub (x := x) (S := Kᶜ) (fun h ↦ h hx)
    have h2 := this.comp (continuous_snd (X := unitInterval))
    simp only [Function.comp_def] at h2
    simp only [div_eq_mul_inv]
    exact Continuous.subtype_mk (by fun_prop) _
  obtain ⟨y', hy'⟩ := exists_pushChain_eq (isCycleAway_succ.1 hz)
  have hyc : y' ∈ reducedCycles ↥(Kᶜ) i :=
    mem_reducedCycles_of_pushChain (by rw [hy']; exact singularBoundary_mem_reducedCycles z)
  have hjy : singularBoundary _ i v' = Canon.pushChain j i y' := by
    refine pushChain_subtypeInclusion_injective _ ?_
    rw [pushChain_singularBoundary, hv', map_sub, singularBoundary_boundary, sub_zero,
      ← pushChain_comp]
    exact hy'.symm
  have h0 : reducedClass (reducedCyclesMap (r.comp j) i ⟨y', hyc⟩) =
      reducedClass (⟨y', hyc⟩ : reducedCycles _ i) := by
    rw [← reducedMap_reducedClass, reducedMap_eq_of_homotopic hrj, reducedMap_id]
  rw [← sub_eq_zero, ← map_sub, reducedClass_eq_zero] at h0
  obtain ⟨w, hw⟩ := h0
  have hw' : singularBoundary _ i w = singularBoundary _ i (Canon.pushChain r (i + 1) v') - y' := by
    rw [hw, ← pushChain_singularBoundary, hjy, ← pushChain_comp]
    rfl
  have hu : singularBoundary E i (Canon.pushChain (subtypeInclusion _) (i + 1)
      (Canon.pushChain r (i + 1) v' - w)) = singularBoundary E i z := by
    rw [← pushChain_singularBoundary, map_sub, hw', sub_sub_cancel, hy']
  obtain ⟨b, hb⟩ := exists_boundary_eq_of_cycle
    (z := z - Canon.pushChain (subtypeInclusion _) (i + 1) (Canon.pushChain r (i + 1) v' - w))
    (by rw [map_sub, hu, sub_self])
  refine ⟨b, ?_⟩
  rw [hb, sub_sub_cancel]
  exact pushChain_mem _ (fun y ↦ y.2) _

/-- Compact convex sets are exact from the dimension on. -/
theorem isTopExact_of_convex (hE : finrank ℝ E ≠ 0) {K : Set E} (hK : Convex ℝ K)
    (hKc : IsCompact K) : IsTopExact (finrank ℝ E) K := by
  intro i z hi hz hloc
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact isNullAway_empty z
  have h : IsNullAway {x} z := by
    rcases hi.eq_or_lt with h | h
    · exact hloc h.symm x hx
    · exact isNullAway_singleton_of_lt hE h (hz.mono (singleton_subset_iff.2 hx))
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  exact h.of_singleton hK hKc hx hz

/-- Compact sets are exact from the dimension on. -/
theorem isTopExact_of_isCompact (hE : finrank ℝ E ≠ 0) {A : Set E} (hA : IsCompact A) :
    IsTopExact (finrank ℝ E) A := by
  intro i z hi hz hloc
  have hnear : ∀ x ∈ A, ∃ r > 0, IsCycleAway (closedBall x r) z ∧
      (i = finrank ℝ E → ∀ y ∈ closedBall x r, IsNullAway {y} z) := by
    intro x hx
    obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    obtain ⟨C, hC, hCA, hzC⟩ := exists_isCompact_chainsWithin (isCycleAway_succ.1 hz)
    obtain ⟨D, hD, hDx, hzD⟩ : ∃ D, IsCompact D ∧ x ∉ D ∧ (i' + 1 = finrank ℝ E →
        ∃ a, z - singularBoundary E (i' + 1) a ∈ chainsWithin D (i' + 1)) := by
      by_cases h : i' + 1 = finrank ℝ E
      · obtain ⟨a, ha⟩ := hloc h x hx
        obtain ⟨D, hD, hDx, hzD⟩ := exists_isCompact_chainsWithin ha
        exact ⟨D, hD, fun hx' ↦ hDx hx' rfl, fun _ ↦ ⟨a, hzD⟩⟩
      · exact ⟨∅, isCompact_empty, notMem_empty _, fun e ↦ absurd e h⟩
    obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1
      ((hC.union hD).isClosed.isOpen_compl.mem_nhds
        (show x ∈ (C ∪ D)ᶜ from fun h ↦ h.elim (fun h ↦ hCA h hx) hDx))
    refine ⟨r, hr, chainsWithin_mono (fun y hy hy' ↦ hball hy' (Or.inl hy)) hzC, fun e y hy ↦ ?_⟩
    obtain ⟨a, ha⟩ := hzD e
    exact ⟨a, chainsWithin_mono (fun w hw (e : w = y) ↦ hball hy (Or.inr (e ▸ hw))) ha⟩
  choose! r hr hcyc hnull using hnear
  obtain ⟨t, htA, htcov⟩ := hA.elim_nhds_subcover (fun x ↦ closedBall x (r x))
    fun x hx ↦ closedBall_mem_nhds x (hr x hx)
  have hex := isTopExact_biUnion (n := finrank ℝ E) (𝒦 := {K : Set E | IsCompact K ∧ Convex ℝ K})
    (fun K hK ↦ hK.1.isClosed) (fun K hK L hL ↦ ⟨hK.1.inter hL.1, hK.2.inter hL.2⟩)
    (fun K hK ↦ isTopExact_of_convex hE hK.2 hK.1)
    (t.toList.map fun x ↦ closedBall x (r x)) (by
      simp only [List.mem_map]
      rintro _ ⟨x, -, rfl⟩
      exact ⟨isCompact_closedBall x _, convex_closedBall x _⟩)
  refine (hex i z hi ?_ fun e y hy ↦ ?_).mono (fun y hy ↦ ?_)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    rw [isCycleAway_succ, compl_iUnion₂]
    suffices ∀ l : List E, (∀ x ∈ l, x ∈ A) →
        singularBoundary E i z ∈ chainsWithin (⋂ x ∈ l, (closedBall x (r x))ᶜ) i by
      refine chainsWithin_mono (fun y hy ↦ ?_) (this t.toList fun x hx ↦
        htA x (Finset.mem_toList.1 hx))
      simp only [mem_iInter, List.mem_map, forall_exists_index, and_imp] at hy ⊢
      rintro _ x hx rfl
      exact hy x hx
    intro l hl
    induction l with
    | nil => simp [chainsWithin_univ]
    | cons x l ih =>
      refine chainsWithin_mono ?_ (mem_chainsWithin_inter
        (hcyc x (hl x List.mem_cons_self)) (ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)))
      intro y hy
      simp only [mem_iInter, List.mem_cons]
      rintro x' (rfl | hx')
      · exact hy.1
      · exact mem_iInter₂.1 hy.2 x' hx'
  · simp only [mem_iUnion, List.mem_map] at hy
    obtain ⟨_, ⟨x, hx, rfl⟩, hy⟩ := hy
    exact hnull x (htA x (Finset.mem_toList.1 hx)) e y hy
  · obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (htcov hy)
    exact mem_iUnion₂.2 ⟨_, List.mem_map.2 ⟨x, Finset.mem_toList.2 hx, rfl⟩, hxy⟩

end Canon

end
