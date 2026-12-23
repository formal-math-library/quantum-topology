import Canon.StableMappingClass.PositiveBoundary.Proofs.DiscChoices

/-!
# Centres of discs in general position

A centre of a disc is a point moving in a chart of a family over a compact set of parameters.
Centres are chosen one chart after another: near each parameter some point of the chart avoids the
finitely many earlier centres and the finitely many regular levels there, as the members have no
isolated points and regular levels are nowhere dense.  So finitely many centres lie in given open
sets with connected upper parts, pairwise different wherever both are valid and off the levels.

## Main definitions

* `StableMappingClass.PositiveBoundary.DiscCentre d S`

## Main results

* `StableMappingClass.PositiveBoundary.IsProperFamily.exists_avoiding`
* `StableMappingClass.PositiveBoundary.IsProperFamily.exists_centres`
-/

open Set Filter Canon.Bordism CobordismProgram
open scoped Topology

noncomputable section

namespace StableMappingClass.PositiveBoundary

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Type}
  [TopologicalSpace P] {d : ℕ} {S : Set (E × P)} {τ : E →L[ℝ] ℝ}

/-- A chart of a family and a point of its plane, valid over a compact set of parameters around a
compact set where it is needed. -/
structure DiscCentre (d : ℕ) (S : Set (E × P)) where
  /-- The chart. -/
  chart : OpenPartialHomeomorph (E × P) (E × P)
  /-- The plane onto which the chart straightens the members. -/
  plane : Submodule ℝ E
  finrank_plane : Module.finrank ℝ plane = d
  chart_snd : ∀ q ∈ chart.source, (chart q).2 = q.2
  isSmooth_chart : IsSmoothAlongFibres (fun q => (chart q).1) chart.source
  isSmooth_symm : IsSmoothAlongFibres (fun q => (chart.symm q).1) chart.target
  mem_iff : ∀ q ∈ chart.source, (q ∈ S ↔ (chart q).1 ∈ plane)
  /-- The centre in the plane. -/
  centre : E
  centre_mem : centre ∈ plane
  /-- The parameters at which the centre is valid. -/
  valid : Set P
  /-- The parameters at which the centre is needed. -/
  needed : Set P
  isCompact_valid : IsCompact valid
  isCompact_needed : IsCompact needed
  needed_subset : needed ⊆ interior valid
  mem_target : ∀ s ∈ valid, (centre, s) ∈ chart.target

namespace DiscCentre

variable (Z : DiscCentre d S) {s : P} {y : E}

/-- The point of the member at the coordinates `y` of the plane. -/
def pointAt (y : E) (s : P) : E := (Z.chart.symm (y, s)).1

/-- The centre in the member. -/
def point (s : P) : E := Z.pointAt Z.centre s

omit [FiniteDimensional ℝ E] in
/-- The inverse chart keeps the parameter. -/
theorem symm_eq (hy : (y, s) ∈ Z.chart.target) : Z.chart.symm (y, s) = (Z.pointAt y s, s) :=
  Prod.ext rfl (by
    have h := Z.chart_snd _ (Z.chart.map_target hy)
    rw [Z.chart.right_inv hy] at h
    exact h.symm)

omit [FiniteDimensional ℝ E] in
/-- The points of the plane give points of the member, in the domain of the chart. -/
theorem pointAt_mem (hy : (y, s) ∈ Z.chart.target) :
    (Z.pointAt y s, s) ∈ Z.chart.source ∧ Z.chart (Z.pointAt y s, s) = (y, s) ∧
      (y ∈ Z.plane → (Z.pointAt y s, s) ∈ S) := by
  have h := Z.symm_eq hy
  have hs : (Z.pointAt y s, s) ∈ Z.chart.source := h ▸ Z.chart.map_target hy
  have he : Z.chart (Z.pointAt y s, s) = (y, s) := by rw [← h, Z.chart.right_inv hy]
  exact ⟨hs, he, fun hL => (Z.mem_iff _ hs).2 (by rw [he]; exact hL)⟩

omit [FiniteDimensional ℝ E] in
/-- The points depend continuously on the coordinates and the parameter. -/
theorem continuousOn_pointAt :
    ContinuousOn (fun q : E × P => Z.pointAt q.1 q.2) Z.chart.target :=
  continuous_fst.comp_continuousOn Z.chart.continuousOn_symm

omit [FiniteDimensional ℝ E] in
/-- The centre moves continuously over the valid parameters. -/
theorem continuousOn_point : ContinuousOn Z.point Z.valid :=
  Z.continuousOn_pointAt.comp (Continuous.prodMk_right Z.centre).continuousOn Z.mem_target

end DiscCentre

/-- A compact set of parameters is covered by finitely many compact sets, each around a point and
inside the interior of one that avoids the closed set of that point. -/
theorem exists_cover_avoiding [CompactSpace P] [T2Space P] {C : Set P} (hC : IsCompact C)
    {bad : P → Set P} (hbad : ∀ s ∈ C, IsClosed (bad s)) (hgood : ∀ s ∈ C, s ∉ bad s) :
    ∃ (N N' : P → Set P) (t : Finset P), (∀ s, IsCompact (N s)) ∧ (∀ s, IsCompact (N' s)) ∧
      (∀ s, N s ⊆ interior (N' s)) ∧ (∀ s ∈ t, s ∈ C) ∧ C ⊆ ⋃ s ∈ t, N s ∧
        ∀ s ∈ C, Disjoint (N' s) (bad s) := by
  have hnb : ∀ s, ∃ N N' : Set P, IsCompact N ∧ IsCompact N' ∧ N ⊆ interior N' ∧
      (s ∈ C → N ∈ 𝓝 s ∧ Disjoint N' (bad s)) := fun s => by
    by_cases hs : s ∈ C
    swap
    · exact ⟨∅, ∅, isCompact_empty, isCompact_empty, empty_subset _, fun h => absurd h hs⟩
    obtain ⟨N', hN', hN's, hN'c⟩ := local_compact_nhds ((hbad s hs).isOpen_compl.mem_nhds
      (hgood s hs))
    obtain ⟨N, hN, hNs, hNc⟩ := local_compact_nhds (interior_mem_nhds.2 hN')
    exact ⟨N, N', hNc, hN'c, hNs, fun _ => ⟨hN, disjoint_left.2 fun x hx => hN's hx⟩⟩
  choose N N' hNc hN'c hNN' hN using hnb
  obtain ⟨t, htC, ht⟩ := hC.elim_nhds_subcover N fun s hs => (hN s hs).1
  exact ⟨N, N', t, hNc, hN'c, hNN', htC, ht, fun s hs => (hN s hs).2⟩

namespace IsProperFamily

variable (h : IsProperFamily d S τ)
include h

/-- An open set meeting a member meets it off a point. -/
theorem exists_ne_of_mem (hd : 1 ≤ d) {s : P} {G : Set E} (hG : IsOpen G) {e : E} (he : e ∈ G)
    (heS : (e, s) ∈ S) : ∃ e' ∈ G, (e', s) ∈ S ∧ e' ≠ e := by
  obtain ⟨Φ, L, hp, hL, hsnd, -, -, hmem⟩ := h.isSubmanifold _ heS
  obtain ⟨u, huL, hu⟩ : ∃ u ∈ L, u ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot fun hbot => by
    rw [hbot, finrank_bot] at hL
    omega
  set y := (Φ (e, s)).1
  have hys : Φ (e, s) = (y, s) := Prod.ext rfl (hsnd _ hp)
  have hc : Continuous fun t : ℝ => (y + t • u, s) := by fun_prop
  have ht : Tendsto (fun t : ℝ => (y + t • u, s)) (𝓝 0) (𝓝 (Φ (e, s))) := by
    rw [hys]
    exact hc.tendsto' 0 _ (by simp)
  have hev : ∀ᶠ t : ℝ in 𝓝 0, (y + t • u, s) ∈ Φ.target ∧ (Φ.symm (y + t • u, s)).1 ∈ G := by
    refine (ht.eventually (Φ.open_target.mem_nhds (Φ.map_source hp))).and ?_
    have hs : Tendsto Φ.symm (𝓝 (Φ (e, s))) (𝓝 (e, s)) := by
      have := (Φ.symm.continuousAt (Φ.map_source hp)).tendsto
      rwa [Φ.left_inv hp] at this
    exact ((continuous_fst.tendsto _).comp (hs.comp ht)).eventually (hG.mem_nhds he)
  obtain ⟨t, ⟨htT, htG⟩, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  have h2 : (Φ.symm (y + t • u, s)).2 = s := by
    have h' := hsnd _ (Φ.map_target htT)
    rw [Φ.right_inv htT] at h'
    exact h'.symm
  refine ⟨_, htG, ?_, fun heq => ?_⟩
  · rw [show ((Φ.symm (y + t • u, s)).1, s) = Φ.symm (y + t • u, s) from Prod.ext rfl h2.symm,
      hmem _ (Φ.map_target htT), Φ.right_inv htT]
    exact L.add_mem ((hmem _ hp).1 heS) (L.smul_mem t huL)
  · have h' : Φ (e, s) = (y + t • u, s) := by
      rw [← Φ.right_inv htT]
      exact congrArg Φ (Prod.ext heq.symm h2.symm)
    have : y + t • u = y := (congrArg Prod.fst (h'.symm.trans hys) :)
    rw [add_eq_left, smul_eq_zero] at this
    exact this.elim ht0 hu

/-- An open set meeting a member meets it off finitely many points and regular levels. -/
theorem exists_avoiding (hd : 1 ≤ d) {s : P} (F : Finset E) (Lv : Finset ℝ)
    (hreg : ∀ a ∈ Lv, IsRegularHeight S τ s a) {G : Set E} (hG : IsOpen G) {e : E} (he : e ∈ G)
    (heS : (e, s) ∈ S) : ∃ e' ∈ G, (e', s) ∈ S ∧ e' ∉ F ∧ τ e' ∉ Lv := by
  classical
  induction F using Finset.induction generalizing G e with
  | empty =>
    induction Lv using Finset.induction generalizing G e with
    | empty => exact ⟨e, he, heS, Finset.notMem_empty _, Finset.notMem_empty _⟩
    | insert a Lv _ ih =>
      have hne : ∃ x ∈ G, (x, s) ∈ S ∧ τ x ≠ a := by
        by_cases hea : τ e = a
        · obtain ⟨W, -, hWG, N, hN, hl⟩ := exists_local_superlevel h.isSubmanifold heS hea.ge
            (Or.inr (hreg a (Finset.mem_insert_self a Lv) e heS hea)) (hG.mem_nhds he)
          obtain ⟨x, hx, hxS, hlt⟩ := (hl _ (mem_of_mem_nhds hN)).1
          exact ⟨x, hWG hx, hxS, (ne_of_lt hlt).symm⟩
        · exact ⟨e, he, heS, hea⟩
      obtain ⟨x, hxG, hxS, hxa⟩ := hne
      obtain ⟨e', ⟨he'G, he'a⟩, he'S, -, he'⟩ :=
          ih (fun b hb => hreg b (Finset.mem_insert_of_mem hb))
        (hG.inter (isOpen_ne_fun τ.continuous continuous_const)) ⟨hxG, hxa⟩ hxS
      refine ⟨e', he'G, he'S, Finset.notMem_empty _, fun hm => ?_⟩
      rcases Finset.mem_insert.1 hm with h₁ | h₁
      · exact he'a h₁
      · exact he' h₁
  | insert p F _ ih =>
    have hne : ∃ x ∈ G, (x, s) ∈ S ∧ x ≠ p := by
      by_cases hep : e = p
      · exact hep ▸ h.exists_ne_of_mem hd hG he heS
      · exact ⟨e, he, heS, hep⟩
    obtain ⟨x, hxG, hxS, hxp⟩ := hne
    obtain ⟨e', ⟨he'G, he'p⟩, he'S, he', he'L⟩ :=
      ih (hG.inter isOpen_compl_singleton) ⟨hxG, hxp⟩ hxS
    refine ⟨e', he'G, he'S, fun hm => ?_, he'L⟩
    rcases Finset.mem_insert.1 hm with h₁ | h₁
    · exact he'p h₁
    · exact he' h₁

variable [CompactSpace P] [T2Space P] {κ : Type} [Fintype κ] {w : κ → ℝ} {K : κ → Set P}

omit h in
/-- Finitely many centres, pairwise different where both are valid, and off the levels. -/
def IsGeneric (τ : E →L[ℝ] ℝ) (w : κ → ℝ) (K : κ → Set P) {ι : Type}
    (Z : ι → DiscCentre d S) : Prop :=
  (∀ x y, x ≠ y → ∀ s ∈ (Z x).valid ∩ (Z y).valid, (Z x).point s ≠ (Z y).point s) ∧
    ∀ x k, ∀ s ∈ (Z x).valid ∩ K k, τ ((Z x).point s) ≠ w k

omit [CompactSpace P] [T2Space P] in
/-- In an open set of coordinates some point of the plane of a chart gives a point of the member
off finitely many points and regular levels. -/
theorem exists_coordinate_avoiding (hd : 1 ≤ d) (Q : DiscCentre d S) {B : Set E} (hB : IsOpen B)
    (hc : Q.centre ∈ B) {s : P} (hs : s ∈ Q.valid) (F : Finset E) (Lv : Finset ℝ)
    (hreg : ∀ a ∈ Lv, IsRegularHeight S τ s a) :
    ∃ c ∈ B, c ∈ Q.plane ∧ Q.pointAt c s ∉ F ∧ τ (Q.pointAt c s) ∉ Lv := by
  let G : Set E := {e | (e, s) ∈ Q.chart.source ∧ (Q.chart (e, s)).1 ∈ B}
  have hG : IsOpen G :=
      ((continuous_fst.comp_continuousOn Q.chart.continuousOn).isOpen_inter_preimage
    Q.chart.open_source hB).preimage (Continuous.prodMk_left s)
  obtain ⟨hsrc, hval, hS⟩ := Q.pointAt_mem (Q.mem_target s hs)
  obtain ⟨e, ⟨hes, heB⟩, heS, heF, heL⟩ := h.exists_avoiding hd (s := s) F Lv hreg hG
    (e := Q.pointAt Q.centre s) ⟨hsrc, by rw [hval]; exact hc⟩ (hS Q.centre_mem)
  have hpe : Q.pointAt (Q.chart (e, s)).1 s = e := by
    rw [DiscCentre.pointAt, show ((Q.chart (e, s)).1, s) = Q.chart (e, s) from
      Prod.ext rfl (Q.chart_snd _ hes).symm, Q.chart.left_inv hes]
  exact ⟨(Q.chart (e, s)).1, heB, (Q.mem_iff _ hes).1 heS, hpe.symm ▸ heF, hpe.symm ▸ heL⟩

/-- **One more chart.**  Generic centres extend by centres in an open set of the plane of a chart
over the parameters at which the chart is needed. -/
theorem exists_extend (hd : 1 ≤ d) (hK : ∀ k, IsCompact (K k))
    (hreg : ∀ k, ∀ s ∈ K k, IsRegularHeight S τ s (w k)) {ι : Type} [Fintype ι]
    {Z : ι → DiscCentre d S} (hZ : IsGeneric τ w K Z) (Q : DiscCentre d S) {B : Set E}
    (hB : IsOpen B) (hc : Q.centre ∈ B) (hBt : B ×ˢ Q.valid ⊆ Q.chart.target) :
    ∃ (ι' : Type) (_ : Fintype ι') (Z' : ι ⊕ ι' → DiscCentre d S), IsGeneric τ w K Z' ∧
      (∀ x, Z' (Sum.inl x) = Z x) ∧
      ∀ s ∈ Q.needed, ∃ x, s ∈ (Z' x).needed ∧ ∃ c ∈ B, c ∈ Q.plane ∧
        (Z' x).point s = Q.pointAt c s := by
  classical
  -- the parameters at which a point of the plane is bad
  let bad : E → Set P := fun c =>
    (⋃ x, {s ∈ Q.valid ∩ (Z x).valid | Q.pointAt c s = (Z x).point s}) ∪
      ⋃ k, {s ∈ Q.valid ∩ K k | τ (Q.pointAt c s) = w k}
  have hcont : ∀ c ∈ B, ContinuousOn (Q.pointAt c) Q.valid := fun c hc =>
    Q.continuousOn_pointAt.comp (Continuous.prodMk_right c).continuousOn fun s hs => hBt ⟨hc, hs⟩
  have hbadc : ∀ c ∈ B, IsClosed (bad c) := fun c hc => by
    refine (isClosed_iUnion_of_finite fun x => ?_).union (isClosed_iUnion_of_finite fun k => ?_)
    · exact (Q.isCompact_valid.isClosed.inter (Z x).isCompact_valid.isClosed).isClosed_eq
        ((hcont c hc).mono inter_subset_left) ((Z x).continuousOn_point.mono inter_subset_right)
    · exact (Q.isCompact_valid.isClosed.inter (hK k).isClosed).isClosed_eq
        (τ.continuous.comp_continuousOn ((hcont c hc).mono inter_subset_left)) continuousOn_const
  have hex : ∀ s, ∃ c ∈ B, c ∈ Q.plane ∧ (s ∈ Q.valid → s ∉ bad c) := fun s => by
    by_cases hs : s ∈ Q.valid
    swap
    · exact ⟨Q.centre, hc, Q.centre_mem, fun h => absurd h hs⟩
    obtain ⟨c, hcB, hcL, hcF, hcLv⟩ := h.exists_coordinate_avoiding hd Q hB hc hs
      ((Finset.univ.filter fun x => s ∈ (Z x).valid).image fun x => (Z x).point s)
      ((Finset.univ.filter fun k => s ∈ K k).image w) fun a ha => by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ha
        exact hreg k s (Finset.mem_filter.1 hk).2
    refine ⟨c, hcB, hcL, fun _ hbad => ?_⟩
    simp only [bad, mem_union, mem_iUnion] at hbad
    rcases hbad with ⟨x, hx, heq⟩ | ⟨k, hk, heq⟩
    · exact hcF (Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx.2⟩, heq.symm⟩)
    · exact hcLv (Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk.2⟩, heq.symm⟩)
  choose c hcB hcL hcgood using hex
  obtain ⟨N, N', t, hNc, hN'c, hNN', htQ, ht, hN⟩ := exists_cover_avoiding (bad := fun s =>
    bad (c s)) Q.isCompact_needed (fun s _ => hbadc _ (hcB s))
    fun s hs => hcgood s (interior_subset (Q.needed_subset hs))
  let cs : Finset E := t.image c
  have hmk : ∀ c₀ : cs, c₀.1 ∈ B ∧ c₀.1 ∈ Q.plane := fun c₀ => by
    obtain ⟨s, -, hs⟩ := Finset.mem_image.1 c₀.2
    exact hs ▸ ⟨hcB s, hcL s⟩
  let mk : cs → DiscCentre d S := fun c₀ =>
    { Q with
      centre := c₀.1
      centre_mem := (hmk c₀).2
      valid := Q.valid ∩ ⋃ s ∈ t.filter (fun s => c s = c₀.1), N' s
      needed := Q.needed ∩ ⋃ s ∈ t.filter (fun s => c s = c₀.1), N s
      isCompact_valid := Q.isCompact_valid.inter_right
        ((Finset.finite_toSet _).isClosed_biUnion fun s _ => (hN'c s).isClosed)
      isCompact_needed := Q.isCompact_needed.inter_right
        ((Finset.finite_toSet _).isClosed_biUnion fun s _ => (hNc s).isClosed)
      needed_subset := by
        rw [interior_inter]
        refine inter_subset_inter Q.needed_subset (iUnion₂_subset fun s hs => (hNN' s).trans ?_)
        exact interior_mono (subset_biUnion_of_mem (u := N') hs)
      mem_target := fun s hs => hBt ⟨(hmk c₀).1, hs.1⟩ }
  have hgood : ∀ c₀ : cs, ∀ s ∈ (mk c₀).valid, s ∉ bad c₀.1 := fun c₀ s hs hb => by
    obtain ⟨s₀, hs₀, hsN⟩ := mem_iUnion₂.1 hs.2
    obtain ⟨hs₀t, he⟩ := Finset.mem_filter.1 hs₀
    exact disjoint_left.1 (hN s₀ (htQ s₀ hs₀t)) hsN (he ▸ hb)
  refine ⟨cs, inferInstance, Sum.elim Z mk, ⟨?_, ?_⟩, fun x => rfl, fun s hs => ?_⟩
  · rintro (x | x) (y | y) hne s hs heq
    · exact hZ.1 x y (fun hxy => hne (congrArg _ hxy)) s hs heq
    · exact hgood y s hs.2 (Or.inl (mem_iUnion.2 ⟨x, ⟨hs.2.1, hs.1⟩, heq.symm⟩))
    · exact hgood x s hs.1 (Or.inl (mem_iUnion.2 ⟨y, ⟨hs.1.1, hs.2⟩, heq⟩))
    · refine hne (congrArg _ (Subtype.ext ?_))
      have hx := (Q.pointAt_mem (hBt (show (x.1, s) ∈ B ×ˢ Q.valid from ⟨(hmk x).1, hs.1.1⟩))).2.1
      have hy := (Q.pointAt_mem (hBt (show (y.1, s) ∈ B ×ˢ Q.valid from ⟨(hmk y).1, hs.2.1⟩))).2.1
      change Q.pointAt x.1 s = Q.pointAt y.1 s at heq
      rw [heq, hy] at hx
      exact (congrArg Prod.fst hx).symm
  · rintro (x | x) k s hs heq
    · exact hZ.2 x k s hs heq
    · exact hgood x s hs.1 (Or.inr (mem_iUnion.2 ⟨k, ⟨hs.1.1, hs.2⟩, heq⟩))
  · obtain ⟨s₀, hs₀, hsN⟩ := mem_iUnion₂.1 (ht hs)
    exact ⟨Sum.inr ⟨c s₀, Finset.mem_image_of_mem c hs₀⟩,
      ⟨hs, mem_iUnion₂.2 ⟨s₀, Finset.mem_filter.2 ⟨hs₀, rfl⟩, hsN⟩⟩,
      c s₀, hcB s₀, hcL s₀, rfl⟩

/-- Near a parameter and inside an open set meeting the member, a chart with an open set of
coordinates of points in the open set. -/
theorem exists_chart_in {s₀ : P} {G : Set E} (hG : IsOpen G) {e : E} (he : e ∈ G)
    (heS : (e, s₀) ∈ S) : ∃ (Q : DiscCentre d S) (B : Set E), IsOpen B ∧ Q.centre ∈ B ∧
      B ×ˢ Q.valid ⊆ Q.chart.target ∧ Q.needed ∈ 𝓝 s₀ ∧
        ∀ s ∈ Q.valid, ∀ c ∈ B, Q.pointAt c s ∈ G := by
  obtain ⟨Φ, L, hp, hL, hsnd, hs, hs', hmem⟩ := h.isSubmanifold _ heS
  set y := (Φ (e, s₀)).1
  have hy : Φ (e, s₀) = (y, s₀) := Prod.ext rfl (hsnd _ hp)
  have hev : ∀ᶠ q : E × P in 𝓝 (y, s₀), q ∈ Φ.target ∧ (Φ.symm q).1 ∈ G := by
    have ht : Φ.target ∈ 𝓝 (y, s₀) := Φ.open_target.mem_nhds (hy ▸ Φ.map_source hp)
    refine Filter.Eventually.and ht ?_
    refine ((continuous_fst.comp_continuousOn Φ.continuousOn_symm).continuousAt
        ht).preimage_mem_nhds
      (hG.mem_nhds ?_)
    show (Φ.symm (y, s₀)).1 ∈ G
    rw [← hy, Φ.left_inv hp]
    exact he
  obtain ⟨B, hB, N, hN, hBN⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨V, hV, hVN, hVc⟩ := local_compact_nhds hN
  obtain ⟨C, hC, hCV, hCc⟩ := local_compact_nhds (interior_mem_nhds.2 hV)
  have hyB : y ∈ interior B := mem_interior_iff_mem_nhds.2 hB
  refine ⟨⟨Φ, L, hL, hsnd, hs, hs', hmem, y, (hmem _ hp).1 heS, V, C, hVc, hCc, hCV,
      fun s hs => (hBN (show (y, s) ∈ B ×ˢ N from ⟨interior_subset hyB, hVN hs⟩)).1⟩,
    interior B, isOpen_interior, hyB, fun q hq => (hBN ⟨interior_subset hq.1, hVN hq.2⟩).1, hC,
    fun s hs c hc => ?_⟩
  exact (hBN (show (c, s) ∈ B ×ˢ N from ⟨interior_subset hc, hVN hs⟩)).2

/-- **Generic centres in all anchors.**  Finitely many generic centres lie, wherever needed, above
the level in the open sets of the anchors, and every anchor has one at each of its parameters. -/
theorem exists_centres (hd : 1 ≤ d) (hK : ∀ k, IsCompact (K k))
    (hreg : ∀ k, ∀ s ∈ K k, IsRegularHeight S τ s (w k)) {α : Type} [Fintype α] {lev : α → κ}
    {C : α → Set P} {W : α → Set E} (hC : ∀ a, IsCompact (C a)) (hW : ∀ a, IsOpen (W a))
    (hpt : ∀ a, ∀ s ∈ C a, ∃ e ∈ W a, (e, s) ∈ S ∧ w (lev a) < τ e) :
    ∃ (ι : Type) (_ : Fintype ι) (Z : ι → DiscCentre d S), IsGeneric τ w K Z ∧
      ∀ a, ∀ s ∈ C a, ∃ x, s ∈ (Z x).needed ∧ (Z x).point s ∈ W a ∧
        w (lev a) < τ ((Z x).point s) := by
  classical
  let G : α → Set E := fun a => W a ∩ {e | w (lev a) < τ e}
  have hG : ∀ a, IsOpen (G a) := fun a => (hW a).inter (isOpen_lt continuous_const τ.continuous)
  have hch : ∀ a, ∀ s : C a, ∃ (Q : DiscCentre d S) (B : Set E), IsOpen B ∧ Q.centre ∈ B ∧
      B ×ˢ Q.valid ⊆ Q.chart.target ∧ Q.needed ∈ 𝓝 s.1 ∧
        ∀ s' ∈ Q.valid, ∀ c ∈ B, Q.pointAt c s' ∈ G a := fun a s => by
    obtain ⟨e, heW, heS, hew⟩ := hpt a s.1 s.2
    exact h.exists_chart_in (hG a) ⟨heW, hew⟩ heS
  choose Q B hB hcB hBt hQn hQG using hch
  have hsub : ∀ a, ∃ F : Finset (C a), C a ⊆ ⋃ s ∈ F, (Q a s).needed := fun a => by
    obtain ⟨F, hF⟩ := (hC a).elim_finite_subcover (fun s : C a => interior (Q a s).needed)
      (fun _ => isOpen_interior)
      fun s hs => mem_iUnion.2 ⟨⟨s, hs⟩, mem_interior_iff_mem_nhds.2 (hQn a ⟨s, hs⟩)⟩
    exact ⟨F, hF.trans (iUnion₂_mono fun s _ => interior_subset)⟩
  choose F hF using hsub
  suffices ∀ T : Finset (Σ a, C a), ∃ (ι : Type) (_ : Fintype ι) (Z : ι → DiscCentre d S),
      IsGeneric τ w K Z ∧ ∀ p ∈ T, ∀ s ∈ (Q p.1 p.2).needed,
        ∃ x, s ∈ (Z x).needed ∧ (Z x).point s ∈ G p.1 by
    obtain ⟨ι, hι, Z, hZ, hcov⟩ := this (Finset.univ.sigma F)
    refine ⟨ι, hι, Z, hZ, fun a s hs => ?_⟩
    obtain ⟨s₀, hs₀, hsn⟩ := mem_iUnion₂.1 (hF a hs)
    obtain ⟨x, hx, hxW, hxw⟩ :=
      hcov ⟨a, s₀⟩ (Finset.mem_sigma.2 ⟨Finset.mem_univ _, hs₀⟩) s hsn
    exact ⟨x, hx, hxW, hxw⟩
  intro T
  induction T using Finset.induction with
  | empty => exact ⟨Empty, inferInstance, Empty.elim,
      ⟨fun x => x.elim, fun x => x.elim⟩, fun p hp => absurd hp (Finset.notMem_empty p)⟩
  | insert p T _ ih =>
    obtain ⟨ι, hι, Z, hZ, hcov⟩ := ih
    obtain ⟨ι', hι', Z', hZ', hold, hnew⟩ :=
      h.exists_extend hd hK hreg hZ (Q p.1 p.2) (hB p.1 p.2) (hcB p.1 p.2) (hBt p.1 p.2)
    refine ⟨ι ⊕ ι', inferInstance, Z', hZ', fun p' hp' s hs => ?_⟩
    rcases Finset.mem_insert.1 hp' with rfl | hp'
    · obtain ⟨x, hx, c, hcB', -, heq⟩ := hnew s hs
      exact ⟨x, hx, heq ▸ hQG p'.1 p'.2 s (interior_subset ((Q p'.1 p'.2).needed_subset hs)) c hcB'⟩
    · obtain ⟨x, hx, hxG⟩ := hcov p' hp' s hs
      exact ⟨Sum.inl x, by rw [hold]; exact hx, by rw [hold]; exact hxG⟩

end IsProperFamily

end StableMappingClass.PositiveBoundary
