import Canon.Skein.Surface.DehnThurston
import Canon.Lemmas.Skein.DehnThurstonGenusTwo
import Canon.Lemmas.Skein.GenusTwoWaist

/-!
# Tests for the pants curves `P_j`, the large pairs of pants `C_j` and triangular diagrams

`ParametrizedPantsDecomposition.pantsCurve` is the core `S¹ × {0}` of the collar `A_j`, and
`ParametrizedPantsDecomposition.largePants` is a shrunken pair of pants together with the adjacent
halves of its three collars. The general facts are proved for every parametrized pants
decomposition. The values are computed on a closed surface of genus two, the double
`DehnThurston.GenusTwo.genusTwo` of a planar pair of pants: its three pants curves are the three
seam circles, and its two large pairs of pants are the two sheets.

`ParametrizedPantsDecomposition.IsTriangularDiagram` is the source's notion when the boundary
components of each pair of pants lie on three curves, and it counts two boundary components on one
curve as different. On the genus-two surface the waist is triangular and the section over the
imaginary axis is not.
-/

namespace DehnThurston.SurfaceSanity

open Set Topology
open scoped Manifold

section Generic

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {B : Finset F} (P : ParametrizedPantsDecomposition I F B)

/-- Each collar chart is injective on the closed annulus `S¹ × [-1, 1]`. -/
theorem annulus_injOn (i : Fin (P.d + P.s)) :
    InjOn (P.annulus i) (univ ×ˢ Icc (-1 : ℝ) 1) :=
  Set.injOn_iff_injective.mpr (P.isEmbedding_annulus i).injective

/-- The core height `0` lies in `[-1, 1]`. -/
theorem zero_mem_Icc : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

/-- The two side heights `±1` lie in `[-1, 1]`. -/
theorem sign_mem_Icc (ε : Bool) : (if ε then (1 : ℝ) else -1) ∈ Icc (-1 : ℝ) 1 := by
  cases ε <;> norm_num

/-- A point of a collar other than on its two sides is in no shrunken pair of pants: the pants
meet the collars only along their boundary circles, which are sides `S¹ × {±1}`. -/
theorem annulus_notMem_pantsPiece (i : Fin (P.d + P.s)) (z : Circle) {h : ℝ}
    (hh : h ∈ Ioo (-1 : ℝ) 1) (c : P.Pants) : P.annulus i (z, h) ∉ P.pantsPiece c := by
  intro hx
  have h1 : P.annulus i (z, h) ∈ P.chart c '' DehnThurston.pants ∩
      ⋃ i, P.annulus i '' univ ×ˢ Icc (-1) 1 :=
    ⟨hx, mem_iUnion.2 ⟨i, (z, h), ⟨mem_univ _, Ioo_subset_Icc_self hh⟩, rfl⟩⟩
  rw [P.inter_annulus] at h1
  obtain ⟨y, hy, e⟩ := h1
  obtain ⟨k, θ, rfl⟩ := DehnThurston.GenusTwo.exists_pantsCircle_of_mem_frontier hy
  rw [P.chart_boundary] at e
  by_cases hi : (P.leg c k).1 = i
  · rw [hi] at e
    have := congrArg Prod.snd (annulus_injOn P i ⟨mem_univ _, sign_mem_Icc _⟩
      ⟨mem_univ _, Ioo_subset_Icc_self hh⟩ e)
    simp only at this
    obtain ⟨h2, h3⟩ := hh
    split_ifs at this <;> linarith
  · exact Set.disjoint_left.1 (P.disjoint_annulus hi)
      ⟨_, ⟨mem_univ _, sign_mem_Icc _⟩, rfl⟩
      ⟨(z, h), ⟨mem_univ _, Ioo_subset_Icc_self hh⟩, e.symm⟩

/-- `P_j` lies in its collar `A_j`. -/
theorem pantsCurve_subset_annularNbhd (i : Fin (P.d + P.s)) :
    P.pantsCurve i ⊆ P.annularNbhd i :=
  image_mono (prod_mono_right (singleton_subset_iff.2 zero_mem_Icc))

/-- `P_j` is a simple closed curve: the image of an embedding of the circle. -/
theorem exists_isEmbedding_pantsCurve (i : Fin (P.d + P.s)) :
    ∃ γ : Circle → F, IsEmbedding γ ∧ range γ = P.pantsCurve i := by
  refine ⟨fun z ↦ P.annulus i (z, 0), ?_, ?_⟩
  · exact (P.isEmbedding_annulus i).comp ((isEmbedding_prodMkLeft (0 : ℝ)).codRestrict
      (univ ×ˢ Icc (-1 : ℝ) 1) fun _ ↦ ⟨mem_univ _, zero_mem_Icc⟩)
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(z, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    · rintro ⟨⟨z, h⟩, ⟨-, hz⟩, rfl⟩
      exact ⟨z, by rw [show h = 0 from hz]⟩

/-- The pants curves are pairwise disjoint. -/
theorem pairwise_disjoint_pantsCurve :
    Pairwise fun i j ↦ Disjoint (P.pantsCurve i) (P.pantsCurve j) := fun _ _ hij ↦
  (P.disjoint_annulus hij).mono (pantsCurve_subset_annularNbhd P _)
    (pantsCurve_subset_annularNbhd P _)

/-- A pants curve is interior to the surface: it misses `∂F`. -/
theorem disjoint_pantsCurve_boundary (i : Fin (P.d + P.s)) :
    Disjoint (P.pantsCurve i) (I.boundary F) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨⟨z, h⟩, ⟨-, hz⟩, rfl⟩ hb
  have h0 : h = 0 := hz
  subst h0
  have h1 : P.annulus i (z, 0) ∈ P.annulus i '' univ ×ˢ Icc (-1) 1 ∩ I.boundary F :=
    ⟨⟨_, ⟨mem_univ _, zero_mem_Icc⟩, rfl⟩, hb⟩
  rw [P.inter_boundary] at h1
  obtain ⟨⟨w, h'⟩, ⟨-, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩, e⟩ := h1 <;>
    · have := congrArg Prod.snd (annulus_injOn P i ⟨mem_univ _, by norm_num⟩
        ⟨mem_univ _, zero_mem_Icc⟩ e)
      norm_num at this

/-- A pants curve misses every shrunken pair of pants: it is the core of a collar, and the
shrunken pants are the pieces left when the collars are removed. -/
theorem disjoint_pantsCurve_pantsPiece (i : Fin (P.d + P.s)) (c : P.Pants) :
    Disjoint (P.pantsCurve i) (P.pantsPiece c) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨⟨z, h⟩, ⟨-, hz⟩, rfl⟩
  have h0 : h = 0 := hz
  subst h0
  exact annulus_notMem_pantsPiece P i z ⟨by norm_num, by norm_num⟩ c

/-- The large pair of pants `C_c` contains the shrunken pair of pants `Q_c`. -/
theorem pantsPiece_subset_largePants (c : P.Pants) : P.pantsPiece c ⊆ P.largePants c :=
  subset_union_left

/-- The large pair of pants `C_c` contains its three pants curves (its boundary). -/
theorem pantsCurve_subset_largePants (c : P.Pants) (k : Fin 3) :
    P.pantsCurve (P.leg c k).1 ⊆ P.largePants c := by
  refine subset_union_of_subset_right (subset_iUnion_of_subset k (image_mono ?_)) _
  refine prod_mono_right (singleton_subset_iff.2 ?_)
  split_ifs <;> norm_num

/-- The large pair of pants lies in the shrunken one together with its three collars. -/
theorem largePants_subset (c : P.Pants) :
    P.largePants c ⊆ P.pantsPiece c ∪ ⋃ k, P.annularNbhd (P.leg c k).1 := by
  refine union_subset_union_right _ (iUnion_mono fun k ↦ image_mono (prod_mono_right ?_))
  split_ifs
  · exact Icc_subset_Icc (by norm_num) le_rfl
  · exact Icc_subset_Icc le_rfl (by norm_num)

/-- The half of the collar between the curve `P_j` and the side on which `C_c` lies is in `C_c`. -/
theorem annulus_mem_largePants (c : P.Pants) (k : Fin 3) (z : Circle) {h : ℝ}
    (hh : h ∈ if (P.leg c k).2 then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 0) :
    P.annulus (P.leg c k).1 (z, h) ∈ P.largePants c :=
  Or.inr (mem_iUnion.2 ⟨k, (z, h), ⟨mem_univ _, hh⟩, rfl⟩)

/-- The other half of the collar, beyond the curve `P_j`, is outside `C_c` (when `C_c` does not
come back to the collar from the other side): the large pants stop at the pants curve. -/
theorem annulus_notMem_largePants (c : P.Pants) (k : Fin 3)
    (hk : ∀ k', P.leg c k' ≠ ((P.leg c k).1, !(P.leg c k).2)) (z : Circle) {h : ℝ}
    (hh : h ∈ if (P.leg c k).2 then Ico (-1 : ℝ) 0 else Ioc (0 : ℝ) 1) :
    P.annulus (P.leg c k).1 (z, h) ∉ P.largePants c := by
  have hI : h ∈ Icc (-1 : ℝ) 1 := by
    split_ifs at hh
    · exact ⟨hh.1, by linarith [hh.2]⟩
    · exact ⟨by linarith [hh.1], hh.2⟩
  rintro (hx | hx)
  · have h1 : P.annulus (P.leg c k).1 (z, h) ∈ P.chart c '' DehnThurston.pants ∩
        ⋃ i, P.annulus i '' univ ×ˢ Icc (-1) 1 :=
      ⟨hx, mem_iUnion.2 ⟨_, (z, h), ⟨mem_univ _, hI⟩, rfl⟩⟩
    rw [P.inter_annulus] at h1
    obtain ⟨y, hy, e⟩ := h1
    obtain ⟨k', θ, rfl⟩ := DehnThurston.GenusTwo.exists_pantsCircle_of_mem_frontier hy
    rw [P.chart_boundary] at e
    by_cases hi : (P.leg c k').1 = (P.leg c k).1
    · rw [hi] at e
      have e2 := congrArg Prod.snd (annulus_injOn P _ ⟨mem_univ _, sign_mem_Icc _⟩
        ⟨mem_univ _, hI⟩ e)
      simp only at e2
      refine hk k' (Prod.ext hi ?_)
      cases h3 : (P.leg c k).2 <;> cases h4 : (P.leg c k').2 <;>
        simp only [h3, h4, if_true, if_false, Bool.false_eq_true, mem_Ico, mem_Ioc,
          Bool.not_true, Bool.not_false] at hh e2 ⊢ <;> linarith [hh.1, hh.2]
    · exact Set.disjoint_left.1 (P.disjoint_annulus hi)
        ⟨_, ⟨mem_univ _, sign_mem_Icc _⟩, rfl⟩ ⟨(z, h), ⟨mem_univ _, hI⟩, e.symm⟩
  · obtain ⟨k', ⟨w, h'⟩, ⟨-, hw⟩, e⟩ := mem_iUnion.1 hx
    have hI' : h' ∈ Icc (-1 : ℝ) 1 := by
      have hw' : h' ∈ if (P.leg c k').2 then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 0 := hw
      split_ifs at hw'
      · exact ⟨by linarith [hw'.1], hw'.2⟩
      · exact ⟨hw'.1, by linarith [hw'.2]⟩
    by_cases hi : (P.leg c k').1 = (P.leg c k).1
    · rw [hi] at e
      have e2 := congrArg Prod.snd (annulus_injOn P _ ⟨mem_univ _, hI'⟩ ⟨mem_univ _, hI⟩ e)
      simp only at e2
      subst e2
      have hw' : h' ∈ if (P.leg c k').2 then Icc (0 : ℝ) 1 else Icc (-1 : ℝ) 0 := hw
      refine hk k' (Prod.ext hi ?_)
      cases h3 : (P.leg c k).2 <;> cases h4 : (P.leg c k').2 <;>
        simp only [h3, h4, if_true, if_false, Bool.false_eq_true, mem_Ico, mem_Ioc, mem_Icc,
          Bool.not_true, Bool.not_false] at hh hw' ⊢ <;> linarith [hh.1, hh.2, hw'.1, hw'.2]
    · exact Set.disjoint_left.1 (P.disjoint_annulus hi)
        ⟨_, ⟨mem_univ _, hI'⟩, rfl⟩ ⟨(z, h), ⟨mem_univ _, hI⟩, e.symm⟩

/-- The large pairs of pants cover the surface when every side of every collar bounds a pair of
pants, as on a closed surface. -/
theorem iUnion_largePants (hP : ∀ i ε, ∃ c k, P.leg c k = (i, ε)) :
    ⋃ c, P.largePants c = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  have hx : x ∈ (⋃ i, P.annulus i '' univ ×ˢ Icc (-1) 1) ∪
      ⋃ p, P.chart p '' DehnThurston.pants := P.cover ▸ mem_univ x
  rcases hx with hx | hx
  · obtain ⟨i, ⟨z, h⟩, ⟨-, hh⟩, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨c, k, e⟩ := hP i (decide (0 ≤ h))
    have e1 : (P.leg c k).1 = i := by rw [e]
    have e2 : (P.leg c k).2 = decide (0 ≤ h) := by rw [e]
    refine mem_iUnion.2 ⟨c, ?_⟩
    rw [← e1]
    refine annulus_mem_largePants P c k z ?_
    rw [e2]
    by_cases h0 : 0 ≤ h
    · simpa [h0] using hh.2
    · simpa [h0] using ⟨hh.1, (not_le.1 h0).le⟩
  · obtain ⟨p, hp⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨p, pantsPiece_subset_largePants P p hp⟩

/-- The large pair of pants `C_c` is strictly larger than the shrunken pair of pants `Q_c`: the
point of the pants curve on the base interval of a collar of `c` is in `C_c` and not in `Q_c`. -/
theorem pantsPiece_ssubset_largePants (c : P.Pants) : P.pantsPiece c ⊂ P.largePants c := by
  refine ⟨pantsPiece_subset_largePants P c, fun h ↦ ?_⟩
  have h1 : P.annulus (P.leg c 0).1 (1, 0) ∈ P.largePants c :=
    pantsCurve_subset_largePants P c 0 ⟨(1, 0), ⟨mem_univ _, rfl⟩, rfl⟩
  exact annulus_notMem_pantsPiece P _ 1 ⟨by norm_num, by norm_num⟩ c (h h1)

/-- Each half of a collar is closed. -/
theorem isClosed_legCollar (c : P.Pants) (k : Fin 3) : IsClosed (P.legCollar c k) := by
  have := P.isConnectedSurface.2.1
  have h : (if (P.leg c k).2 then Icc (0 : ℝ) 1 else Icc (-1) 0) ⊆ Icc (-1) 1 := by
    split_ifs
    exacts [Icc_subset_Icc (by norm_num) le_rfl, Icc_subset_Icc le_rfl (by norm_num)]
  have hc : IsCompact ((univ : Set Circle) ×ˢ
      (if (P.leg c k).2 then Icc (0 : ℝ) 1 else Icc (-1) 0)) :=
    isCompact_univ.prod (by split_ifs <;> exact isCompact_Icc)
  exact (hc.image_of_continuousOn ((continuousOn_iff_continuous_domRestrict.2
    (P.isEmbedding_annulus _).continuous).mono (prod_mono_right h))).isClosed

/-- What an arc in a pair of pants has in common with the piece off the pants curves is the arc
without its ends. -/
theorem sep_range_eq {c : P.Pants} {k l : Fin 3} {γ : C(unitInterval, F)}
    (hγ : P.IsPantsArc c k l γ) :
    {y ∈ range γ ∩ P.largePants c | ∀ j, y ∉ P.pantsCurve (P.leg c j).1} = γ '' Ioo 0 1 := by
  ext y
  constructor
  · rintro ⟨⟨⟨t, rfl⟩, -⟩, h⟩
    refine ⟨t, ⟨unitInterval.pos_iff_ne_zero.2 ?_, unitInterval.lt_one_iff_ne_one.2 ?_⟩, rfl⟩
    · rintro rfl
      exact h k hγ.2.2.1.1
    · rintro rfl
      exact h l hγ.2.2.2.1
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨mem_range_self t, (hγ.2.1 t ht).1⟩, (hγ.2.1 t ht).2⟩

/-- **Two boundary components on one curve** count as different: on a surface with one pair of
pants, such as the torus with a hole, a taut curve that runs once from one boundary component of the
pants to another is triangular, also when both lie on one pants curve. -/
theorem isTriangularDiagram_range {c : P.Pants} (hc : ∀ c', c' = c) {k l : Fin 3} (hkl : k ≠ l)
    {γ : C(unitInterval, F)} (hγ : P.IsPantsArc c k l γ)
    (ht : ∀ i, IsTautPair (range γ) (P.pantsCurve i)) : P.IsTriangularDiagram (range γ) := by
  refine ⟨ht, fun c' x hx => ?_⟩
  obtain rfl := hc c'
  refine ⟨k, l, γ, hkl, hγ, hx.1, subset_rfl, fun t ht => ?_⟩
  rw [sep_range_eq P hγ]
  exact ((isPreconnected_Ioo.image γ γ.continuous.continuousOn).connectedComponentIn
    ⟨t, ht, rfl⟩).symm

/-- **The definition of the source**, which assumes that the boundary components of each pair of
pants lie on three pants curves: a taut diagram is triangular if every component of its part in a
pair of pants is an arc that joins two of the curves. -/
theorem isTriangularDiagram_of_component (hP : ∀ c, Function.Injective fun k => (P.leg c k).1)
    {Y : Set F} (ht : ∀ i, IsTautPair Y (P.pantsCurve i))
    (h : ∀ c, ∀ x ∈ Y ∩ P.largePants c, ∃ (k l : Fin 3) (γ : C(unitInterval, F)), k ≠ l ∧
      IsEmbedding γ ∧ γ 0 ∈ P.pantsCurve (P.leg c k).1 ∧ γ 1 ∈ P.pantsCurve (P.leg c l).1 ∧
      (∀ t ∈ Ioo (0 : unitInterval) 1, ∀ j, γ t ∉ P.pantsCurve (P.leg c j).1) ∧
      range γ = connectedComponentIn (Y ∩ P.largePants c) x) : P.IsTriangularDiagram Y := by
  refine ⟨ht, fun c x hx => ?_⟩
  obtain ⟨k, l, γ, hkl, hγ, h₀, h₁, hoff, hr⟩ := h c x hx
  have hsub : range γ ⊆ Y ∩ P.largePants c := hr ▸ connectedComponentIn_subset _ _
  -- near a pants curve the piece is one half of its collar
  have hnear {k : Fin 3} {y : F} (hy : y ∈ P.pantsCurve (P.leg c k).1) :
      ∀ᶠ z in 𝓝 y, z ∈ P.largePants c → z ∈ P.legCollar c k := by
    have := P.isConnectedSurface.2.1
    have hcl : IsClosed (P.pantsPiece c ∪ ⋃ j : {j : Fin 3 // j ≠ k}, P.legCollar c j) :=
      (DehnThurston.GenusTwo.isCompact_pants.image_of_continuousOn
        (continuousOn_iff_continuous_domRestrict.2
          (P.isEmbedding_chart c).continuous)).isClosed.union
        (isClosed_iUnion_of_finite fun j => isClosed_legCollar P c j)
    have hy' : y ∉ P.pantsPiece c ∪ ⋃ j : {j : Fin 3 // j ≠ k}, P.legCollar c j := by
      rintro (hy' | hy')
      · exact disjoint_left.1 (disjoint_pantsCurve_pantsPiece P _ c) hy hy'
      · obtain ⟨⟨j, hj⟩, hy'⟩ := mem_iUnion.1 hy'
        refine disjoint_left.1 (P.disjoint_annulus fun e => hj (hP c e))
          (image_mono (prod_mono_right ?_) hy') (pantsCurve_subset_annularNbhd P _ hy)
        split_ifs
        exacts [Icc_subset_Icc (by norm_num) le_rfl, Icc_subset_Icc le_rfl (by norm_num)]
    filter_upwards [hcl.isOpen_compl.mem_nhds hy'] with z hz hzc
    rcases hzc with hzc | hzc
    · exact (hz (.inl hzc)).elim
    · obtain ⟨j, hzc⟩ := mem_iUnion.1 hzc
      by_cases hj : j = k
      · exact hj ▸ hzc
      · exact (hz (.inr (mem_iUnion.2 ⟨⟨j, hj⟩, hzc⟩))).elim
  have harc : P.IsPantsArc c k l γ := by
    refine ⟨hγ.injective.injOn, fun t ht => ⟨(hsub (mem_range_self t)).2, hoff t ht⟩, ⟨h₀, ?_⟩,
      h₁, ?_⟩
    · exact (((γ.continuous.tendsto 0).eventually (hnear h₀)).filter_mono nhdsWithin_le_nhds).mono
        fun t ht => ht (hsub (mem_range_self t)).2
    · exact (((γ.continuous.tendsto 1).eventually (hnear h₁)).filter_mono nhdsWithin_le_nhds).mono
        fun t ht => ht (hsub (mem_range_self t)).2
  refine ⟨k, l, γ, hkl, harc, hr ▸ mem_connectedComponentIn hx, fun y hy => (hsub hy).1,
    fun t ht => subset_antisymm ?_ fun y hy => ?_⟩
  · refine (isPreconnected_Ioo.image γ γ.continuous.continuousOn).subset_connectedComponentIn
      ⟨t, ht, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨hsub (mem_range_self s), hoff s hs⟩
  · have hy' := (connectedComponentIn_subset _ _ hy)
    have : y ∈ range γ := by
      rw [hr, connectedComponentIn_eq (hr ▸ mem_range_self t)]
      exact connectedComponentIn_mono _ (sep_subset _ _) hy
    rw [← sep_range_eq P harc]
    exact ⟨⟨this, hy'.1.2⟩, hy'.2⟩

/-- **A diagram off the pants curves** is not triangular, so a triangular diagram has no component
parallel to a pants curve. -/
theorem not_isTriangularDiagram_of_disjoint {c : P.Pants} {Y : Set F}
    (hY : (Y ∩ P.largePants c).Nonempty) (h : ∀ i, Disjoint Y (P.pantsCurve i)) :
    ¬ P.IsTriangularDiagram Y := fun hT => by
  obtain ⟨x, hx⟩ := hY
  obtain ⟨k, l, γ, -, hγ, -, hr, -⟩ := hT.2 c x hx
  exact disjoint_left.1 (h _) (hr (mem_range_self 0)) hγ.2.2.1.1

end Generic

section GenusTwo

open DehnThurston.GenusTwo

/-- The double of the planar pair of pants is a closed surface, compact and without boundary,
and its pants decomposition has no boundary curve, `3 = 3 · 2 - 3` pants curves and
`2 = 2 · 2 - 2` pairs of pants, as for genus `g = 2`. -/
theorem genusTwo_closed :
    CompactSpace Surface ∧ (𝓘(ℝ, ℂ)).boundary Surface = ∅ ∧ genusTwo.d = 0 ∧
      genusTwo.d + genusTwo.s = 3 * 2 - 3 ∧ Nat.card genusTwo.Pants = 2 * 2 - 2 := by
  refine ⟨inferInstance, boundary_eq_empty, rfl, rfl, ?_⟩
  show Nat.card Bool = 2
  simp

/-- On the double, the three pants curves are the three seam circles `|x| = 9/2`,
`|x + 2| = 3/4` and `|x - 2| = 3/4` along which the two sheets are glued. -/
theorem pantsCurve_genusTwo :
    genusTwo.pantsCurve (0 : Fin 3) = {p : Surface | ‖p.1.1 - 0‖ = 9 / 2} ∧
    genusTwo.pantsCurve (1 : Fin 3) = {p : Surface | ‖p.1.1 - -2‖ = 3 / 4} ∧
    genusTwo.pantsCurve (2 : Fin 3) = {p : Surface | ‖p.1.1 - 2‖ = 3 / 4} := by
  have h0 : ((1 : Circle), (0 : ℝ)) ∈ (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨mem_univ _, zero_mem_Icc⟩
  refine ⟨?_, ?_, ?_⟩
  · ext p
    constructor
    · rintro ⟨⟨z, h⟩, ⟨-, hz⟩, rfl⟩
      have hh : h = 0 := hz
      subst hh
      show ‖(toS (annulusMap 0 (z, 0))).1.1 - 0‖ = 9 / 2
      rw [toS_val (annulusMap_mem 0 ⟨mem_univ _, zero_mem_Icc⟩)]
      show ‖collarMap 0 (z, |(0 : ℝ)|) - 0‖ = 9 / 2
      rw [abs_zero, norm_collarMap_zero z 0 (by norm_num)]
      norm_num
    · intro hx
      have hs := (snd_eq_zero_iff p).2 (Or.inl hx)
      obtain ⟨⟨x, s⟩, hp⟩ := p
      have hx' : ‖x - 0‖ = 9 / 2 := hx
      have hs' : s = 0 := hs
      subst hs'
      obtain ⟨⟨w, h⟩, ⟨-, hh⟩, e⟩ := collarMap_zero_surj x (by rw [hx']; norm_num)
        (by rw [hx']; norm_num)
      have hn := norm_collarMap_zero w h hh.2
      rw [e, hx'] at hn
      have hh0 : h = 0 := by linarith
      subst hh0
      refine ⟨(w, 0), ⟨mem_univ _, rfl⟩, ?_⟩
      show toS (collarMap 0 (w, |(0 : ℝ)|), halfWidth 0 * 0) = _
      rw [abs_zero, e, mul_zero]
      exact toS_of_mem hp
  · ext p
    constructor
    · rintro ⟨⟨z, h⟩, ⟨-, hz⟩, rfl⟩
      have hh : h = 0 := hz
      subst hh
      show ‖(toS (annulusMap 1 (z, 0))).1.1 - -2‖ = 3 / 4
      rw [toS_val (annulusMap_mem 1 ⟨mem_univ _, zero_mem_Icc⟩)]
      show ‖collarMap 1 (z, |(0 : ℝ)|) - -2‖ = 3 / 4
      rw [abs_zero, norm_collarMap_one z 0 (by norm_num)]
      norm_num
    · intro hx
      have hs := (snd_eq_zero_iff p).2 (Or.inr (Or.inl hx))
      obtain ⟨⟨x, s⟩, hp⟩ := p
      have hx' : ‖x - -2‖ = 3 / 4 := hx
      have hs' : s = 0 := hs
      subst hs'
      obtain ⟨⟨w, h⟩, ⟨-, hh⟩, e⟩ := collarMap_one_surj x (by rw [hx']; norm_num)
        (by rw [hx']; norm_num)
      have hn := norm_collarMap_one w h hh.1
      rw [e, hx'] at hn
      have hh0 : h = 0 := by linarith
      subst hh0
      refine ⟨(w, 0), ⟨mem_univ _, rfl⟩, ?_⟩
      show toS (collarMap 1 (w, |(0 : ℝ)|), halfWidth 1 * 0) = _
      rw [abs_zero, e, mul_zero]
      exact toS_of_mem hp
  · ext p
    constructor
    · rintro ⟨⟨z, h⟩, ⟨-, hz⟩, rfl⟩
      have hh : h = 0 := hz
      subst hh
      show ‖(toS (annulusMap 2 (z, 0))).1.1 - 2‖ = 3 / 4
      rw [toS_val (annulusMap_mem 2 ⟨mem_univ _, zero_mem_Icc⟩)]
      show ‖collarMap 2 (z, |(0 : ℝ)|) - 2‖ = 3 / 4
      rw [abs_zero, norm_collarMap_two z 0 (by norm_num)]
      norm_num
    · intro hx
      have hs := (snd_eq_zero_iff p).2 (Or.inr (Or.inr hx))
      obtain ⟨⟨x, s⟩, hp⟩ := p
      have hx' : ‖x - 2‖ = 3 / 4 := hx
      have hs' : s = 0 := hs
      subst hs'
      obtain ⟨⟨w, h⟩, ⟨-, hh⟩, e⟩ := collarMap_two_surj x (by rw [hx']; norm_num)
        (by rw [hx']; norm_num)
      have hn := norm_collarMap_two w h hh.1
      rw [e, hx'] at hn
      have hh0 : h = 0 := by linarith
      subst hh0
      refine ⟨(w, 0), ⟨mem_univ _, rfl⟩, ?_⟩
      show toS (collarMap 2 (w, |(0 : ℝ)|), halfWidth 2 * 0) = _
      rw [abs_zero, e, mul_zero]
      exact toS_of_mem hp

/-- On the double, the pants curves together are the seam `s = 0` of the two sheets. -/
theorem iUnion_pantsCurve_genusTwo :
    ⋃ i, genusTwo.pantsCurve i = {p : Surface | p.1.2 = 0} := by
  obtain ⟨c0, c1, c2⟩ := pantsCurve_genusTwo
  ext p
  constructor
  · intro hp
    obtain ⟨i, ⟨z, h⟩, ⟨-, hz⟩, rfl⟩ := mem_iUnion.1 hp
    have hh : h = 0 := hz
    subst hh
    show (toS (annulusMap i (z, 0))).1.2 = 0
    rw [toS_val (annulusMap_mem i ⟨mem_univ _, zero_mem_Icc⟩)]
    exact mul_zero _
  · intro hp
    rcases (snd_eq_zero_iff p).1 hp with h | h | h
    · exact mem_iUnion.2 ⟨(0 : Fin 3), by rw [c0]; exact h⟩
    · exact mem_iUnion.2 ⟨(1 : Fin 3), by rw [c1]; exact h⟩
    · exact mem_iUnion.2 ⟨(2 : Fin 3), by rw [c2]; exact h⟩

/-- On the double, the two large pairs of pants are the two sheets `s ≥ 0` and `s ≤ 0`: the
closed pieces into which the three pants curves cut the surface. -/
theorem largePants_genusTwo :
    genusTwo.largePants false = {p : Surface | 0 ≤ p.1.2} ∧
    genusTwo.largePants true = {p : Surface | p.1.2 ≤ 0} := by
  refine ⟨?_, ?_⟩
  · ext p
    constructor
    · rintro (⟨z, hz, rfl⟩ | hx)
      · show 0 ≤ (toS (sheet false z)).1.2
        rw [toS_val (sheet_mem_of_pants false hz)]
        show 0 ≤ depth z
        linarith [quarter_le_depth hz]
      · obtain ⟨k, ⟨w, h⟩, ⟨-, hh⟩, rfl⟩ := mem_iUnion.1 hx
        have hh' : h ∈ Icc (0 : ℝ) 1 := hh
        show 0 ≤ (toS (annulusMap k (w, h))).1.2
        rw [toS_val (annulusMap_mem k ⟨mem_univ _, ⟨by linarith [hh'.1], hh'.2⟩⟩)]
        exact mul_nonneg (halfWidth_pos k).le hh'.1
    · intro hp
      have hp' : 0 ≤ p.1.2 := hp
      rcases surface_cases p with ⟨i, w, hh, e⟩ | ⟨hP, h1, -⟩
      · refine Or.inr (mem_iUnion.2 ⟨i, (w, p.1.2 / halfWidth i), ⟨mem_univ _, ?_⟩, e.symm⟩)
        show p.1.2 / halfWidth i ∈ Icc (0 : ℝ) 1
        exact ⟨div_nonneg hp' (halfWidth_pos i).le, hh.2⟩
      · exact Or.inl ⟨p.1.1, hP, (h1 hp').symm⟩
  · ext p
    constructor
    · rintro (⟨z, hz, rfl⟩ | hx)
      · show (toS (sheet true z)).1.2 ≤ 0
        rw [toS_val (sheet_mem_of_pants true hz)]
        show -depth z ≤ 0
        linarith [quarter_le_depth hz]
      · obtain ⟨k, ⟨w, h⟩, ⟨-, hh⟩, rfl⟩ := mem_iUnion.1 hx
        have hh' : h ∈ Icc (-1 : ℝ) 0 := hh
        show (toS (annulusMap (mirrorIndex k) (w, h))).1.2 ≤ 0
        rw [toS_val (annulusMap_mem (mirrorIndex k)
          ⟨mem_univ _, ⟨hh'.1, by linarith [hh'.2]⟩⟩)]
        exact mul_nonpos_of_nonneg_of_nonpos (halfWidth_pos _).le hh'.2
    · intro hp
      have hp' : p.1.2 ≤ 0 := hp
      rcases surface_cases p with ⟨i, w, hh, e⟩ | ⟨hP, -, h2⟩
      · refine Or.inr (mem_iUnion.2 ⟨mirrorIndex i, (w, p.1.2 / halfWidth i),
          ⟨mem_univ _, ?_⟩, ?_⟩)
        · show p.1.2 / halfWidth i ∈ Icc (-1 : ℝ) 0
          exact ⟨hh.1, div_nonpos_of_nonpos_of_nonneg hp' (halfWidth_pos i).le⟩
        · show toS (annulusMap (mirrorIndex (mirrorIndex i)) (w, p.1.2 / halfWidth i)) = p
          rw [mirrorIndex_mirrorIndex]
          exact e.symm
      · exact Or.inl ⟨-starRingEnd ℂ p.1.1, mirror_mem_pants hP, (h2 hp').symm⟩

/-- The two large pairs of pants of the double meet exactly along the three pants curves. -/
theorem largePants_inter_genusTwo :
    genusTwo.largePants false ∩ genusTwo.largePants true = ⋃ i, genusTwo.pantsCurve i := by
  rw [largePants_genusTwo.1, largePants_genusTwo.2, iUnion_pantsCurve_genusTwo]
  ext p
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : 0 ≤ p.1.2 := h1
    have h2' : p.1.2 ≤ 0 := h2
    exact le_antisymm h2' h1'
  · intro h
    have h' : p.1.2 = 0 := h
    exact ⟨h'.ge, h'.le⟩

/-- Off the pants curves, the large pair of pants `s ≥ 0` of the double is the open sheet
`s > 0`, a complementary piece of the pants curves; and this piece is a pair of pants: the
projection is a homeomorphism of it onto the open disc `|x| < 9/2` with the two closed discs
`|x ± 2| ≤ 3/4` removed. -/
theorem largePants_diff_genusTwo :
    genusTwo.largePants false \ ⋃ i, genusTwo.pantsCurve i = {p : Surface | 0 < p.1.2} ∧
      ∃ e : OpenPartialHomeomorph Surface ℂ, e.source = {p : Surface | 0 < p.1.2} ∧
        e.target = {x : ℂ | ‖x - 0‖ < 9 / 2 ∧ 3 / 4 < ‖x - -2‖ ∧ 3 / 4 < ‖x - 2‖} ∧
        ∀ p, e p = p.1.1 := by
  refine ⟨?_, sheetChart 1 (Or.inl rfl), ?_, ?_, fun _ ↦ rfl⟩
  · rw [largePants_genusTwo.1, iUnion_pantsCurve_genusTwo]
    ext p
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : 0 ≤ p.1.2 := h1
      have h2' : ¬ p.1.2 = 0 := h2
      exact lt_of_le_of_ne h1' (Ne.symm h2')
    · intro h
      have h' : 0 < p.1.2 := h
      exact ⟨h'.le, h'.ne'⟩
  · ext p
    show 0 < 1 * p.1.2 ↔ 0 < p.1.2
    rw [one_mul]
  · ext x
    exact depth_pos_iff x

/-- The large pairs of pants of the double cover it. -/
theorem iUnion_largePants_genusTwo : ⋃ c, genusTwo.largePants c = univ := by
  refine iUnion_largePants genusTwo fun i ε ↦ ?_
  cases ε
  · exact ⟨true, mirrorIndex i, Prod.ext (mirrorIndex_mirrorIndex i) rfl⟩
  · exact ⟨false, i, rfl⟩

/-- The point `(9/2, 0)` of the outer seam is on the pants curve `P₀`; the points `(4, 1/2)` and
`(4, -1/2)` on the two sides of its collar are not: the pants curve is the core of the collar. -/
theorem pantsCurve_genusTwo_points :
    toS (9 / 2, 0) ∈ genusTwo.pantsCurve (0 : Fin 3) ∧
    toS (4, 1 / 2) ∉ genusTwo.pantsCurve (0 : Fin 3) ∧
    toS (4, -1 / 2) ∉ genusTwo.pantsCurve (0 : Fin 3) := by
  have h1 : ((9 / 2 : ℂ), (0 : ℝ)) ∈ carrier := by
    show |(0 : ℝ)| = depth (9 / 2)
    norm_num [depth]
  have h2 : ((4 : ℂ), (1 / 2 : ℝ)) ∈ carrier := by
    show |(1 / 2 : ℝ)| = depth 4
    norm_num [depth]
  have h3 : ((4 : ℂ), (-1 / 2 : ℝ)) ∈ carrier := by
    show |(-1 / 2 : ℝ)| = depth 4
    norm_num [depth, abs_of_neg]
  rw [pantsCurve_genusTwo.1]
  refine ⟨?_, ?_, ?_⟩
  · show ‖(toS (9 / 2, 0)).1.1 - 0‖ = 9 / 2
    rw [toS_val h1]
    norm_num
  · show ¬ ‖(toS (4, 1 / 2)).1.1 - 0‖ = 9 / 2
    rw [toS_val h2]
    norm_num
  · show ¬ ‖(toS (4, -1 / 2)).1.1 - 0‖ = 9 / 2
    rw [toS_val h3]
    norm_num

/-- The point `(0, 5/4)` over the centre of the upper sheet is in the large pair of pants of
that sheet, and so is the point `(9/2, 0)` of the pants curve `P₀`; the point `(4, -1/2)` on the
far side of the collar of `P₀`, on the lower sheet, is not, and `(0, -5/4)` is in the other large
pair of pants. -/
theorem largePants_genusTwo_points :
    toS (0, 5 / 4) ∈ genusTwo.largePants false ∧
    toS (9 / 2, 0) ∈ genusTwo.largePants false ∧
    toS (4, -1 / 2) ∉ genusTwo.largePants false ∧
    toS (0, -5 / 4) ∈ genusTwo.largePants true := by
  have h0 : ((0 : ℂ), (5 / 4 : ℝ)) ∈ carrier := base_mem
  have h1 : ((9 / 2 : ℂ), (0 : ℝ)) ∈ carrier := by
    show |(0 : ℝ)| = depth (9 / 2)
    norm_num [depth]
  have h3 : ((4 : ℂ), (-1 / 2 : ℝ)) ∈ carrier := by
    show |(-1 / 2 : ℝ)| = depth 4
    norm_num [depth, abs_of_neg]
  have h4 : ((0 : ℂ), (-5 / 4 : ℝ)) ∈ carrier := by
    show |(-5 / 4 : ℝ)| = depth 0
    norm_num [depth, abs_of_neg]
  rw [largePants_genusTwo.1, largePants_genusTwo.2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 0 ≤ (toS (0, 5 / 4)).1.2
    rw [toS_val h0]
    norm_num
  · show 0 ≤ (toS (9 / 2, 0)).1.2
    rw [toS_val h1]
  · show ¬ 0 ≤ (toS (4, -1 / 2)).1.2
    rw [toS_val h3]
    norm_num
  · show (toS (0, -5 / 4)).1.2 ≤ 0
    rw [toS_val h4]
    norm_num

/-- **The waist is triangular**: the closed curve that runs from one hole to the other on one sheet
of the double, and back on the other sheet. -/
theorem isTriangularDiagram_waist : genusTwo.IsTriangularDiagram waist := by
  obtain ⟨c0, c1, c2⟩ := pantsCurve_genusTwo
  have hseam {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
      IsTautPair waist {p : Surface | ‖p.1.1 - (2 * ε : ℝ)‖ = 3 / 4} := by
    have h := encard_waist_inter_le_one hε
    refine ⟨finite_of_encard_le_coe h, le_antisymm (h.trans ?_)
      (Surface.geometricIntersection_le_encard_inter_self _ _)⟩
    exact (one_le_geometricIntersection_waist hε).trans_eq (Surface.geometricIntersection_comm _ _)
  have hpiece {η : ℝ} (hη : η = 1 ∨ η = -1) {x : Surface} (hx : x ∈ waist ∩ {p | 0 ≤ η * p.1.2}) :
      ∃ γ : C(unitInterval, Surface), IsEmbedding γ ∧ γ 0 ∈ genusTwo.pantsCurve (1 : Fin 3) ∧
        γ 1 ∈ genusTwo.pantsCurve (2 : Fin 3) ∧
        (∀ t ∈ Ioo (0 : unitInterval) 1, ∀ i, γ t ∉ genusTwo.pantsCurve i) ∧
        range γ = connectedComponentIn (waist ∩ {p | 0 ≤ η * p.1.2}) x := by
    obtain ⟨γ, h1, h2, h3, h4, h5⟩ := exists_waistArc hη
    refine ⟨γ, h1, c1 ▸ h3, c2 ▸ h4, fun t ht i h => h5 t ht ?_, ?_⟩
    · exact (iUnion_pantsCurve_genusTwo ▸ mem_iUnion.2 ⟨i, h⟩ : γ t ∈ {p : Surface | p.1.2 = 0})
    · rw [← h2] at hx ⊢
      exact ((isPreconnected_range γ.continuous).connectedComponentIn hx).symm
  refine isTriangularDiagram_of_component genusTwo (fun c => ?_) (fun i => ?_) fun c x hx => ?_
  · cases c
    · exact fun _ _ h => h
    · exact (show Function.LeftInverse mirrorIndex mirrorIndex from
        mirrorIndex_mirrorIndex).injective
  · change Fin 3 at i
    fin_cases i
    · have h : waist ∩ genusTwo.pantsCurve (0 : Fin 3) = ∅ := by
        rw [c0]
        refine eq_empty_of_forall_notMem fun p ⟨⟨h1, h2⟩, h3⟩ => ?_
        have h4 := Complex.norm_le_abs_re_add_abs_im p.1.1
        rw [h1, abs_zero, add_zero, ← sub_zero p.1.1, show ‖p.1.1 - 0‖ = 9 / 2 from h3] at h4
        rw [sub_zero] at h4
        linarith
      refine ⟨h ▸ finite_empty, le_antisymm ?_
        (Surface.geometricIntersection_le_encard_inter_self _ _)⟩
      exact (congrArg encard h).trans_le (encard_empty.trans_le zero_le)
    · have := hseam (ε := -1) (.inr rfl)
      rwa [show ((2 * -1 : ℝ) : ℂ) = -2 by norm_num, ← c1] at this
    · have := hseam (ε := 1) (.inl rfl)
      rwa [show ((2 * 1 : ℝ) : ℂ) = 2 by norm_num, ← c2] at this
  · cases c
    · have e : genusTwo.largePants false = {p : Surface | 0 ≤ (1 : ℝ) * p.1.2} := by
        simpa only [one_mul] using largePants_genusTwo.1
      rw [e] at hx ⊢
      obtain ⟨γ, h1, h2, h3, h4, h5⟩ := hpiece (.inl rfl) hx
      exact ⟨1, 2, γ, by decide, h1, h2, h3, fun t ht j => h4 t ht _, h5⟩
    · have e : genusTwo.largePants true = {p : Surface | 0 ≤ (-1 : ℝ) * p.1.2} := by
        simpa only [neg_one_mul, neg_nonneg] using largePants_genusTwo.2
      rw [e] at hx ⊢
      obtain ⟨γ, h1, h2, h3, h4, h5⟩ := hpiece (.inr rfl) hx
      exact ⟨2, 1, γ, by decide, h1, h2, h3, fun t ht j => h4 t ht _, h5⟩

/-- **The section** of the double over the imaginary axis is not triangular: its arcs on the sheets
run from the outer seam to the outer seam. -/
theorem not_isTriangularDiagram_section :
    ¬ genusTwo.IsTriangularDiagram {p : Surface | p.1.1.re = 0} := fun h => by
  obtain ⟨-, c1, c2⟩ := pantsCurve_genusTwo
  have hmem : toS (0, 5 / 4) ∈ {p : Surface | p.1.1.re = 0} := by
    show (toS (0, 5 / 4)).1.1.re = 0
    rw [toS_val base_mem]
    rfl
  obtain ⟨k, l, γ, hkl, hγ, -, hr, -⟩ := h.2 false _ ⟨hmem, largePants_genusTwo_points.1⟩
  have h0 (j : Fin 3) (p : Surface) (hp : p ∈ range γ) (hj : p ∈ genusTwo.pantsCurve j) :
      j = 0 := by
    have hre : p.1.1.re = 0 := hr hp
    fin_cases j
    · rfl
    · have h1 := (Complex.abs_re_le_norm (p.1.1 - -2)).trans_eq (c1 ▸ hj : p ∈ {p : Surface | _})
      simp [hre] at h1
      norm_num at h1
    · have h1 := (Complex.abs_re_le_norm (p.1.1 - 2)).trans_eq (c2 ▸ hj : p ∈ {p : Surface | _})
      simp [hre] at h1
      norm_num at h1
  exact hkl ((h0 k _ (mem_range_self 0) hγ.2.2.1.1).trans
    (h0 l _ (mem_range_self 1) hγ.2.2.2.1).symm)

end GenusTwo

end DehnThurston.SurfaceSanity
