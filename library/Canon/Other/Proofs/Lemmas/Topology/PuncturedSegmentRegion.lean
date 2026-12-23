import Canon.Other.Proofs.Lemmas.Topology.PuncturedStarRegion

/-!
# Punctured regions about segments

A segment lies in the interior of a compact part, pictured as a point, of a region in any given
neighbourhood of it: a ball stretched along the segment. So finitely many disjoint segments in
embedded charts have disjoint such regions away from any closed set that misses them.

## Main results

* `Canon.exists_isPuncturedRegion_segment`;
* `Canon.exists_isPuncturedRegion_segment_images`.
-/

noncomputable section

open Set Metric Topology
open scoped RealInnerProductSpace

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A segment lies in the interior of the compact part of a punctured region in any neighbourhood
of it. -/
theorem exists_isPuncturedRegion_segment (a b : E) {O : Set E} (hO : IsOpen O)
    (hab : segment ℝ a b ⊆ O) :
    ∃ R K : Set E, IsPuncturedRegion R K ∧ R ⊆ O ∧ segment ℝ a b ⊆ interior K := by
  have hc : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)
  obtain ⟨ρ, hρ, hρO⟩ := hc.exists_thickening_subset_open hO hab
  set v := (2 : ℝ)⁻¹ • (b - a)
  set c := a + v
  set u := ‖v‖⁻¹ • v
  have hu : ‖u‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_norm]; exact inv_mul_le_one
  have hvu : ‖v‖ • u = v := by
    rcases eq_or_ne v 0 with h | h
    · simp [u, h]
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]
  have huu : ⟪u, u⟫ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  set ε := ρ / 4
  have hε : 0 < ε := by positivity
  set α := ‖v‖ + ε
  -- the stretch
  let L : E →ₗ[ℝ] E :=
    { toFun := fun x => ε • x + ((α - ε) * ⟪u, x⟫) • u
      map_add' := fun x y => by simp only [inner_add_right]; module
      map_smul' := fun r x => by simp only [inner_smul_right, RingHom.id_apply]; module }
  have hL : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun x hx => ?_
    have h2 : ⟪u, L x⟫ = 0 := by rw [hx, inner_zero_right]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, inner_add_right, inner_smul_right, huu] at h2
    have hpos : 0 < ε + (α - ε) * ‖u‖ ^ 2 :=
      add_pos_of_pos_of_nonneg hε (mul_nonneg (by simp [α]) (sq_nonneg _))
    have h3 : ⟪u, x⟫ = 0 := by
      refine (mul_eq_zero.1 (?_ : (ε + (α - ε) * ‖u‖ ^ 2) * ⟪u, x⟫ = 0)).resolve_left hpos.ne'
      linarith
    simpa [L, h3, hε.ne'] using hx
  let e : E ≃L[ℝ] E := (LinearEquiv.ofInjectiveEndo L hL).toContinuousLinearEquiv
  let Φ : E ≃ₜ E := e.toHomeomorph.trans (Homeomorph.addLeft c)
  have hΦ : ∀ x, Φ x = c + (ε • x + ((α - ε) * ⟪u, x⟫) • u) := fun x => rfl
  have hlin : ∀ t ∈ Icc (-1 : ℝ) 1, c + t • v ∈ segment ℝ a b := fun t ht => by
    rw [segment_eq_image']
    refine ⟨(1 + t) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    show a + ((1 + t) / 2) • (b - a) = a + (2 : ℝ)⁻¹ • (b - a) + t • (2 : ℝ)⁻¹ • (b - a)
    module
  obtain ⟨η, hη, hηv, hη'⟩ : ∃ η > 0, η * (‖v‖ + 1) ≤ ε ∧ η ≤ 1 :=
    ⟨min 1 (ε / (‖v‖ + 1)), by positivity,
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _), min_le_left _ _⟩
  refine ⟨Φ '' ball 0 (1 + η), Φ '' closedBall 0 1,
    (isPuncturedRegion_ball 0 one_pos (by linarith)).image Φ.isOpenEmbedding, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff] at hx
    refine hρO (mem_thickening_iff.2 ?_)
    set r := max (-1) (min 1 ⟪u, x⟫)
    refine ⟨c + r • v, hlin r ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, ?_⟩
    have hip : |⟪u, x⟫| ≤ 1 + η := (abs_real_inner_le_norm u x).trans <|
      (mul_le_of_le_one_left (norm_nonneg _) hu).trans hx.le
    have hr : |⟪u, x⟫ - r| ≤ η := by
      obtain ⟨h1, h2⟩ := abs_le.1 hip
      rw [abs_le]
      simp only [r]
      rcases le_total 1 ⟪u, x⟫ with h | h
      · rw [min_eq_left h, max_eq_right (by norm_num)]; constructor <;> linarith
      · rcases le_total (-1) ⟪u, x⟫ with h' | h'
        · rw [min_eq_right h, max_eq_right h', sub_self]; constructor <;> linarith
        · rw [min_eq_right h, max_eq_left h']; constructor <;> linarith
    rw [dist_eq_norm, hΦ]
    have e : c + (ε • x + ((α - ε) * ⟪u, x⟫) • u) - (c + r • v) =
        ε • x + (⟪u, x⟫ - r) • v := by
      rw [show α - ε = ‖v‖ by simp [α], mul_comm, mul_smul, hvu]; module
    rw [e]
    calc ‖ε • x + (⟪u, x⟫ - r) • v‖ ≤ ε * ‖x‖ + |⟪u, x⟫ - r| * ‖v‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hε.le, Real.norm_eq_abs]
      _ ≤ ε * (1 + η) + η * ‖v‖ := by gcongr
      _ < ρ := by
          have hη2 : η * ‖v‖ ≤ ε := (mul_le_mul_of_nonneg_left (by simp) hη.le).trans hηv
          have : ε * η ≤ ε := mul_le_of_le_one_right hε.le hη'
          have : 4 * ε = ρ := by simp only [ε]; ring
          linarith
  · rw [← Φ.image_interior, interior_closedBall _ one_ne_zero]
    rintro _ hy
    rw [segment_eq_image'] at hy
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hy
    refine ⟨((2 * t - 1) * ‖v‖ / α) • u, mem_ball_zero_iff.2 ?_, ?_⟩
    · have hα : 0 < α := by positivity
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_norm, abs_of_pos hα]
      refine lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) hu) ((div_lt_one hα).2 ?_)
      refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ?_) (lt_add_of_pos_right _ hε)
      rw [abs_le]; constructor <;> linarith
    · rw [hΦ, inner_smul_right, huu]
      rcases eq_or_ne v 0 with h | h
      · have hba : b - a = 0 := by simpa [v] using h
        simp [c, h, u, hba]
      · rw [show ‖u‖ = 1 by simp [u, norm_smul, h], smul_smul, ← add_smul]
        have e : ε * ((2 * t - 1) * ‖v‖ / α) + (α - ε) * ((2 * t - 1) * ‖v‖ / α * 1 ^ 2) =
            (2 * t - 1) * ‖v‖ := by
          have : α ≠ 0 := by positivity
          field_simp
          ring
        rw [e, mul_smul, hvu]
        show a + (2 : ℝ)⁻¹ • (b - a) + (2 * t - 1) • (2 : ℝ)⁻¹ • (b - a) = a + t • (b - a)
        module

/-- Finitely many disjoint segments in embedded charts have disjoint punctured regions away from
a closed set that misses them, with the segments in the interiors of the compact parts. -/
theorem exists_isPuncturedRegion_segment_images {X : Type*} [TopologicalSpace X] [T2Space X]
    {ι : Type*} [Finite ι] {e : ι → E → X} (he : ∀ j, IsOpenEmbedding (e j)) (a b : ι → E)
    (hdis : Pairwise fun i j => Disjoint (e i '' segment ℝ (a i) (b i))
      (e j '' segment ℝ (a j) (b j)))
    {C : Set X} (hC : IsClosed C) (hCs : ∀ j, Disjoint C (e j '' segment ℝ (a j) (b j))) :
    ∃ R K : ι → Set X, (∀ j, IsPuncturedRegion (R j) (K j) ∧ Disjoint (R j) C ∧
      e j '' segment ℝ (a j) (b j) ⊆ interior (K j)) ∧
      Pairwise fun i j => Disjoint (R i) (R j) := by
  classical
  set s := fun j => e j '' segment ℝ (a j) (b j)
  have hs : ∀ j, IsCompact (s j) := fun j => IsCompact.image (by
    rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)) (he j).continuous
  choose U V hU hV hsU hsV hUV using fun (p : {p : ι × ι // p.1 ≠ p.2}) =>
    SeparatedNhds.of_isCompact_isCompact (hs p.1.1) (hs p.1.2) (hdis p.2)
  let O : ι → Set X := fun j => Cᶜ ∩
    ((⋂ p : {p : {p : ι × ι // p.1 ≠ p.2} // p.1.1 = j}, U p.1) ∩
      ⋂ p : {p : {p : ι × ι // p.1 ≠ p.2} // p.1.2 = j}, V p.1)
  have hO : ∀ j, IsOpen (O j) := fun j => hC.isOpen_compl.inter
    ((isOpen_iInter_of_finite
        fun p : {p : {p : ι × ι // p.1 ≠ p.2} // p.1.1 = j} => hU p.1).inter
      (isOpen_iInter_of_finite fun p : {p : {p : ι × ι // p.1 ≠ p.2} // p.1.2 = j} => hV p.1))
  have hsO : ∀ j, s j ⊆ O j := fun j x hx => ⟨fun h => Set.disjoint_left.1 (hCs j) h hx,
    mem_iInter.2 fun ⟨p, hp⟩ => hsU p (show x ∈ s p.1.1 from hp.symm ▸ hx),
    mem_iInter.2 fun ⟨p, hp⟩ => hsV p (show x ∈ s p.1.2 from hp.symm ▸ hx)⟩
  choose R K hRK hRO hKi using fun j => exists_isPuncturedRegion_segment (a j) (b j)
    ((hO j).preimage (he j).continuous) fun x hx => hsO j (mem_image_of_mem _ hx)
  refine ⟨fun j => e j '' R j, fun j => e j '' K j, fun j => ⟨(hRK j).image (he j), ?_, ?_⟩,
    fun i j hij => Set.disjoint_left.2 ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ h
    exact (hRO j hx).1 h
  · exact (image_mono (hKi j)).trans ((he j).isOpenMap.image_interior_subset _)
  · rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have h1 := mem_iInter.1 (hRO i hx).2.1 ⟨⟨(i, j), hij⟩, rfl⟩
    have h2 := mem_iInter.1 (hRO j hy).2.2 ⟨⟨(i, j), hij⟩, rfl⟩
    rw [hxy] at h2
    exact Set.disjoint_left.1 (hUV ⟨(i, j), hij⟩) h1 h2

end Canon

end
