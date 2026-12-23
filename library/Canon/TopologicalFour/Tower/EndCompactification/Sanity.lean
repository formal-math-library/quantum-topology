/-
Tests of ends and the end-point compactification.
-/
import Canon.TopologicalFour.Tower.EndCompactification
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests of the end-point compactification

* The space is an open dense subspace, the compactification is Hausdorff and, for a connected
  locally connected locally compact Hausdorff space, compact.
* A compact space has no ends; the line has exactly two, the limits at `+∞` and at `-∞`.
-/

namespace TopologicalFour.EndCompactificationSanity

open TopologicalSpace EndCompactification Set Filter Topology

universe u

variable {X : Type u} [TopologicalSpace X]

/-- Two chosen components for one compact set are equal or disjoint. -/
theorem eq_or_disjoint (K : Compacts X) {C D : Set X}
    (hC : ∃ x ∉ (K : Set X), C = connectedComponentIn (K : Set X)ᶜ x)
    (hD : ∃ x ∉ (K : Set X), D = connectedComponentIn (K : Set X)ᶜ x) : C = D ∨ Disjoint C D := by
  obtain ⟨x, -, rfl⟩ := hC
  obtain ⟨y, -, rfl⟩ := hD
  refine or_iff_not_imp_right.2 fun h => ?_
  obtain ⟨z, hzx, hzy⟩ := not_disjoint_iff.1 h
  rw [connectedComponentIn_eq hzx, connectedComponentIn_eq hzy]

/-- An end chooses a component of the complement. -/
theorem exists_component (e : SpaceEnd X) (K : Compacts X) :
    ∃ x ∉ (K : Set X), e.component K = connectedComponentIn (K : Set X)ᶜ x :=
  e.2.1 K

/-- The chosen components decrease. -/
theorem component_mono (e : SpaceEnd X) {K L : Compacts X} (h : K ≤ L) :
    e.component L ⊆ e.component K :=
  e.2.2 h

/-- A chosen component misses its compact set. -/
theorem end_subset_compl (e : SpaceEnd X) (K : Compacts X) : e.component K ⊆ (K : Set X)ᶜ := by
  obtain ⟨x, -, h⟩ := (exists_component e) K
  rw [h]; exact connectedComponentIn_subset _ _

/-- A chosen component is not empty. -/
theorem end_nonempty (e : SpaceEnd X) (K : Compacts X) : (e.component K).Nonempty := by
  obtain ⟨x, hx, h⟩ := (exists_component e) K
  exact ⟨x, h ▸ mem_connectedComponentIn hx⟩

/-- The basic sets are open. -/
theorem isOpen_endNhd (e : SpaceEnd X) (K : Compacts X) : IsOpen (endNhd K (e.component K)) :=
  GenerateOpen.basic _ (Or.inr ⟨K, e, rfl⟩)

/-- Open sets of the space are open in the compactification. -/
theorem isOpen_image_of {U : Set X} (hU : IsOpen U) :
    IsOpen (of '' U : Set (EndCompactification X)) :=
  GenerateOpen.basic _ (Or.inl ⟨U, hU, rfl⟩)

/-- An end lies in its own neighbourhoods. -/
theorem ofEnd_mem_endNhd (e : SpaceEnd X) (K : Compacts X) : ofEnd e ∈ endNhd K (e.component K) :=
  Or.inr ⟨e, rfl, rfl⟩

/-- The inclusion of the space is injective. -/
theorem of_injective : Function.Injective (of : X → EndCompactification X) :=
  Sum.inl_injective

/-- **The space is an open subspace.** -/
theorem isOpenEmbedding_of [T2Space X] [LocallyConnectedSpace X] :
    IsOpenEmbedding (of : X → EndCompactification X) := by
  refine .of_continuous_injective_isOpenMap ?_ Sum.inl_injective fun U => isOpen_image_of
  refine continuous_generateFrom_iff.2 ?_
  rintro W (⟨U, hU, rfl⟩ | ⟨K, e, rfl⟩)
  · rwa [preimage_image_eq _ of_injective]
  · have h : of ⁻¹' endNhd K (e.component K) = e.component K := by
      ext x
      refine ⟨?_, fun hx => Or.inl ⟨x, hx, rfl⟩⟩
      rintro (⟨y, hy, hxy⟩ | ⟨e', -, hxy⟩)
      · exact of_injective hxy ▸ hy
      · exact Sum.inr_ne_inl hxy |>.elim
    obtain ⟨x, -, hx⟩ := (exists_component e) K
    rw [h, hx]
    exact K.isCompact.isClosed.isOpen_compl.connectedComponentIn

/-- **Every end is a limit of points of the space.** -/
theorem mem_closure_range_of (e : SpaceEnd X) :
    (ofEnd e : EndCompactification X) ∈ closure (range of) := by
  have hbasic : ∀ W : Set (EndCompactification X), IsOpen W → ofEnd e ∈ W →
      ∃ K : Compacts X, endNhd K (e.component K) ⊆ W := by
    intro W hW
    induction hW with
    | basic W hW =>
      rintro he
      rcases hW with ⟨U, -, rfl⟩ | ⟨K, e', rfl⟩
      · obtain ⟨x, -, hx⟩ := he
        exact absurd hx (by simp [of, ofEnd])
      · refine ⟨K, le_of_eq ?_⟩
        rcases he with ⟨x, -, hx⟩ | ⟨e'', he'', hx⟩
        · exact absurd hx (by simp [of, ofEnd])
        · obtain rfl := Sum.inr_injective hx
          exact congrArg (endNhd K) he''
    | univ => exact fun _ => ⟨⊥, subset_univ _⟩
    | inter U V _ _ hU hV =>
      rintro ⟨h1, h2⟩
      obtain ⟨K, hK⟩ := hU h1
      obtain ⟨L, hL⟩ := hV h2
      have key : ∀ M, M ≤ K ⊔ L → endNhd (K ⊔ L) (e.component (K ⊔ L)) ⊆ endNhd M (e.component M) := by
        rintro M hM _ (⟨x, hx, rfl⟩ | ⟨e', he', rfl⟩)
        · exact Or.inl ⟨x, component_mono e hM hx, rfl⟩
        · refine Or.inr ⟨e', ?_, rfl⟩
          obtain ⟨x, hx⟩ := end_nonempty e (K ⊔ L)
          refine ((eq_or_disjoint M ((exists_component e') M) ((exists_component e) M)).resolve_right ?_)
          exact not_disjoint_iff.2 ⟨x, component_mono e' hM (he'.symm ▸ hx), component_mono e hM hx⟩
      exact ⟨K ⊔ L, subset_inter ((key K le_sup_left).trans hK) ((key L le_sup_right).trans hL)⟩
    | sUnion S _ ih =>
      rintro ⟨U, hU, he⟩
      obtain ⟨K, hK⟩ := ih U hU he
      exact ⟨K, hK.trans (subset_sUnion_of_mem hU)⟩
  refine mem_closure_iff.2 fun W hW he => ?_
  obtain ⟨K, hK⟩ := hbasic W hW he
  obtain ⟨x, hx⟩ := end_nonempty e K
  exact ⟨of x, hK (Or.inl ⟨x, hx, rfl⟩), x, rfl⟩

/-- **The space is dense.** -/
theorem denseRange_of : DenseRange (of : X → EndCompactification X) := by
  rintro (x | e)
  · exact subset_closure ⟨x, rfl⟩
  · exact mem_closure_range_of e

/-- **The compactification is Hausdorff.** -/
theorem t2Space [T2Space X] [LocallyCompactSpace X] : T2Space (EndCompactification X) := by
  have hxe : ∀ (x : X) (e : SpaceEnd X), ∃ U V : Set (EndCompactification X), IsOpen U ∧
      IsOpen V ∧ of x ∈ U ∧ ofEnd e ∈ V ∧ Disjoint U V := by
    intro x e
    obtain ⟨L, hL, hxL⟩ := exists_compact_mem_nhds x
    refine ⟨_, _, isOpen_image_of isOpen_interior, isOpen_endNhd e ⟨L, hL⟩,
      ⟨x, mem_interior_iff_mem_nhds.2 hxL, rfl⟩, ofEnd_mem_endNhd e _, ?_⟩
    rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ (⟨z, hz, h⟩ | ⟨e', -, h⟩)
    · exact end_subset_compl e ⟨L, hL⟩ hz (Sum.inl_injective h ▸ interior_subset hy)
    · exact absurd h (by simp [of, ofEnd])
  constructor
  rintro (x | e) (y | e') h
  · obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := t2_separation fun e => h (congrArg Sum.inl e)
    exact ⟨_, _, isOpen_image_of hU, isOpen_image_of hV, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩,
      (disjoint_image_iff Sum.inl_injective).2 hd⟩
  · exact hxe x e'
  · obtain ⟨U, V, hU, hV, hx, he, hd⟩ := hxe y e
    exact ⟨V, U, hV, hU, he, hx, hd.symm⟩
  · have hne : e ≠ e' := fun he => h (congrArg Sum.inr he)
    obtain ⟨K, hK⟩ : ∃ K, e.component K ≠ e'.component K := not_forall.1 fun hall => hne (Subtype.ext (funext hall))
    refine ⟨_, _, isOpen_endNhd e K, isOpen_endNhd e' K, ofEnd_mem_endNhd e K,
      ofEnd_mem_endNhd e' K, ?_⟩
    have hd := (eq_or_disjoint K ((exists_component e) K) ((exists_component e') K)).resolve_left hK
    rw [disjoint_left]
    rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) (⟨b, hb, hab⟩ | ⟨b, hb, hab⟩)
    · exact disjoint_left.1 hd ha (Sum.inl_injective hab ▸ hb)
    · exact absurd hab (by simp [of, ofEnd])
    · exact absurd hab (by simp [of, ofEnd])
    · exact hK (ha.symm.trans ((congrArg (fun v : SpaceEnd X => v.component K)
        (Sum.inr_injective hab)).symm.trans hb))

/-- The components of the complement of a compact set not covered by a compact neighbourhood of
it are finitely many. -/
theorem finite_components [T2Space X] [LocallyConnectedSpace X] [PreconnectedSpace X]
    {K L : Compacts X} (hKL : (K : Set X) ⊆ interior L) (hK : (K : Set X).Nonempty) :
    {C : Set X | ∃ x ∉ (L : Set X), C = connectedComponentIn (K : Set X)ᶜ x}.Finite := by
  have hA : IsCompact ((L : Set X) \ interior L) := L.isCompact.diff isOpen_interior
  have hcov : (L : Set X) \ interior L ⊆ ⋃ x : X, connectedComponentIn (K : Set X)ᶜ x :=
    fun x hx => mem_iUnion.2 ⟨x, mem_connectedComponentIn fun hxK => hx.2 (hKL hxK)⟩
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover _
    (fun x => K.isCompact.isClosed.isOpen_compl.connectedComponentIn) hcov
  refine (t.finite_toSet.image fun x => connectedComponentIn (K : Set X)ᶜ x).subset ?_
  rintro C ⟨x, hxL, rfl⟩
  by_cases hmeet : ∃ y ∈ (L : Set X) \ interior L, y ∈ connectedComponentIn (K : Set X)ᶜ x
  · obtain ⟨y, hy, hyx⟩ := hmeet
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
    exact ⟨z, hz, (connectedComponentIn_eq hyz).trans (connectedComponentIn_eq hyx).symm⟩
  · exfalso
    push Not at hmeet
    have hmem : x ∈ connectedComponentIn (K : Set X)ᶜ x :=
      mem_connectedComponentIn fun hxK => hxL (interior_subset (hKL hxK))
    have hsub : connectedComponentIn (K : Set X)ᶜ x ⊆ (L : Set X)ᶜ := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
        L.isCompact.isClosed.isOpen_compl isOpen_interior
        (disjoint_left.2 fun z hz hz' => hz (interior_subset hz')) (fun z hz => ?_) ⟨x, hmem, hxL⟩
      by_cases hzL : z ∈ (L : Set X)
      · exact Or.inr (by_contra fun hzi => hmeet z ⟨hzL, hzi⟩ hz)
      · exact Or.inl hzL
    have hopen : IsOpen (connectedComponentIn (K : Set X)ᶜ x) :=
      K.isCompact.isClosed.isOpen_compl.connectedComponentIn
    have hclosed : IsClosed (connectedComponentIn (K : Set X)ᶜ x) := by
      refine isClosed_of_closure_subset fun z hz => ?_
      have hzL : z ∉ interior (L : Set X) := fun hzi => by
        obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz _ isOpen_interior hzi
        exact hsub hw' (interior_subset hw)
      have hzK : z ∉ (K : Set X) := fun h => hzL (hKL h)
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz _
        (K.isCompact.isClosed.isOpen_compl.connectedComponentIn (x := z))
        (mem_connectedComponentIn hzK)
      rw [connectedComponentIn_eq hw', ← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn hzK
    obtain ⟨k, hk⟩ := hK
    have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨x, hmem⟩
    exact hsub (huniv.symm ▸ mem_univ k) (interior_subset (hKL hk))

/-- **Compactness.**  The end-point compactification of a connected, locally connected, locally
compact Hausdorff space is compact. -/
theorem compactSpace [T2Space X] [LocallyConnectedSpace X] [LocallyCompactSpace X]
    [ConnectedSpace X] : CompactSpace (EndCompactification X) := by
  obtain ⟨p⟩ : Nonempty X := inferInstance
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun f _ => ?_⟩
  by_cases hfL : ∃ L : Compacts X, of '' (L : Set X) ∈ f
  · obtain ⟨L, hL⟩ := hfL
    obtain ⟨z, hz, hle⟩ := (L.isCompact.image isOpenEmbedding_of.continuous).ultrafilter_le_nhds f
      (le_principal_iff.2 hL)
    exact ⟨z, mem_univ z, hle⟩
  push Not at hfL
  -- the component chosen by the ultrafilter for each compact set
  have hchoice : ∀ K : Compacts X, ∃ C, (∃ x ∉ (K : Set X),
      C = connectedComponentIn (K : Set X)ᶜ x) ∧ endNhd K C ∈ f := by
    intro K
    obtain ⟨L, hL, hKL⟩ := exists_compact_superset (K.isCompact.union isCompact_singleton (t := {p}))
    let K' : Compacts X := K ⊔ ⟨{p}, isCompact_singleton⟩
    have hK'L : (K' : Set X) ⊆ interior ((⟨L, hL⟩ : Compacts X) : Set X) := hKL
    let S := {C : Set X | ∃ x ∉ L, C = connectedComponentIn (K' : Set X)ᶜ x}
    have hS : S.Finite := finite_components (L := ⟨L, hL⟩) hK'L ⟨p, Or.inr rfl⟩
    have hcover : (of '' L)ᶜ ⊆ ⋃ C ∈ S, endNhd K' C := by
      rintro (x | e) hx
      · have hxL : x ∉ L := fun h => hx ⟨x, h, rfl⟩
        exact mem_biUnion ⟨x, hxL, rfl⟩
          (Or.inl ⟨x, mem_connectedComponentIn fun h => hxL (interior_subset (hKL h)), rfl⟩)
      · obtain ⟨y, hy⟩ := end_nonempty e ⟨L, hL⟩
        have hle : K' ≤ ⟨L, hL⟩ := fun z hz => interior_subset (hKL hz)
        obtain ⟨z, -, hzC⟩ := (exists_component e) K'
        refine mem_biUnion (x := e.component K') ⟨y, end_subset_compl e ⟨L, hL⟩ hy, ?_⟩
          (Or.inr ⟨e, rfl, rfl⟩)
        rw [hzC]
        exact connectedComponentIn_eq (hzC ▸ component_mono e hle hy)
    have hmem : (⋃ C ∈ S, endNhd K' C) ∈ f :=
      mem_of_superset (Ultrafilter.compl_mem_iff_notMem.2 (hfL ⟨L, hL⟩)) hcover
    obtain ⟨C, ⟨x, hxL, rfl⟩, hC⟩ := (Ultrafilter.finite_biUnion_mem_iff hS).1 hmem
    have hxK : x ∉ (K' : Set X) := fun h => hxL (interior_subset (hKL h))
    refine ⟨_, ⟨x, fun h => hxK (Or.inl h), rfl⟩, mem_of_superset hC ?_⟩
    rintro _ (⟨y, hy, rfl⟩ | ⟨e, he, rfl⟩)
    · exact Or.inl ⟨y, connectedComponentIn_mono x (compl_subset_compl.2 subset_union_left) hy, rfl⟩
    · refine Or.inr ⟨e, ?_, rfl⟩
      obtain ⟨y, hy⟩ := end_nonempty e K'
      refine (eq_or_disjoint K ((exists_component e) K) ⟨x, fun h => hxK (Or.inl h), rfl⟩).resolve_right ?_
      exact not_disjoint_iff.2 ⟨y, component_mono e le_sup_left hy,
        connectedComponentIn_mono x (compl_subset_compl.2 subset_union_left) (he ▸ hy)⟩
  choose c hc hcf using hchoice
  have hmono : ∀ ⦃K M : Compacts X⦄, K ≤ M → c M ⊆ c K := by
    intro K M hKM
    obtain ⟨x, hx, hxe⟩ := hc M
    obtain ⟨y, -, hy⟩ := hc K
    obtain ⟨z, hzM, hzK⟩ := f.nonempty_of_mem (inter_mem (hcf M) (hcf K))
    suffices h : ∃ w, w ∈ c M ∧ w ∈ c K by
      obtain ⟨w, hwM, hwK⟩ := h
      rw [hxe] at hwM ⊢
      rw [hy] at hwK ⊢
      rw [connectedComponentIn_eq hwM, connectedComponentIn_eq hwK]
      exact connectedComponentIn_mono w (compl_subset_compl.2 hKM)
    rcases hzM with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · rcases hzK with ⟨b, hb, hab⟩ | ⟨b, -, hab⟩
      · exact ⟨a, ha, Sum.inl_injective hab ▸ hb⟩
      · exact absurd hab (by simp [of, ofEnd])
    · rcases hzK with ⟨b, -, hab⟩ | ⟨b, hb, hab⟩
      · exact absurd hab (by simp [of, ofEnd])
      · obtain rfl := Sum.inr_injective hab
        obtain ⟨w, hw⟩ := end_nonempty b M
        exact ⟨w, ha ▸ hw, hb ▸ component_mono b hKM hw⟩
  let e : SpaceEnd X := ⟨c, hc, hmono⟩
  refine ⟨ofEnd e, mem_univ _, le_of_le_of_eq ?_ nhds_generateFrom.symm⟩
  refine le_iInf₂ fun W ⟨heW, hW⟩ => le_principal_iff.2 ?_
  rcases hW with ⟨U, -, rfl⟩ | ⟨K, e', rfl⟩
  · obtain ⟨x, -, hx⟩ := heW
    exact absurd hx (by simp [of, ofEnd])
  · rcases heW with ⟨x, -, hx⟩ | ⟨e'', he'', hx⟩
    · exact absurd hx (by simp [of, ofEnd])
    · obtain rfl := Sum.inr_injective hx
      exact he'' ▸ hcf K

/-- A chosen component has no compact closure. -/
theorem not_isCompact_closure (e : SpaceEnd X) (K : Compacts X) : ¬ IsCompact (closure (e.component K)) := by
  intro h
  obtain ⟨x, hx⟩ := end_nonempty e (K ⊔ ⟨closure (e.component K), h⟩)
  exact end_subset_compl e _ hx (Or.inr (subset_closure (component_mono e le_sup_left hx)))

/-- **Non-example.**  A compact space has no ends. -/
theorem isEmpty_spaceEnd_of_compactSpace [CompactSpace X] : IsEmpty (SpaceEnd X) :=
  ⟨fun e => by
    obtain ⟨x, hx, -⟩ := (exists_component e) ⟨univ, isCompact_univ⟩
    exact hx (mem_univ x)⟩

/-- A compact set of the line lies in a bounded interval. -/
theorem exists_bound (K : Compacts ℝ) : ∃ a : ℝ, ∀ x ∈ (K : Set ℝ), -a < x ∧ x < a := by
  obtain ⟨a, ha⟩ := K.isCompact.bddAbove
  obtain ⟨b, hb⟩ := K.isCompact.bddBelow
  exact ⟨max (a + 1) (-b + 1), fun x hx => ⟨by linarith [hb hx, le_max_right (a + 1) (-b + 1)],
    by linarith [ha hx, le_max_left (a + 1) (-b + 1)]⟩⟩

/-- **Example.**  The line has exactly two ends: one chooses for every compact set the component
that contains the large numbers, the other the one that contains the small numbers. -/
theorem spaceEnd_real :
    ∃ eTop eBot : SpaceEnd ℝ, eTop ≠ eBot ∧ (∀ K, ∃ a, Ioi a ⊆ eTop.component K) ∧ (∀ K, ∃ a, Iio a ⊆ eBot.component K) ∧
      ∀ e, e = eTop ∨ e = eBot := by
  choose b hb using exists_bound
  have hp : ∀ K : Compacts ℝ, Ici (b K) ⊆ connectedComponentIn (K : Set ℝ)ᶜ (b K) := fun K =>
    isPreconnected_Ici.subset_connectedComponentIn self_mem_Ici
      fun x hx h => (lt_irrefl x) ((hb K x h).2.trans_le hx)
  have hm : ∀ K : Compacts ℝ, Iic (-b K) ⊆ connectedComponentIn (K : Set ℝ)ᶜ (-b K) := fun K =>
    isPreconnected_Iic.subset_connectedComponentIn self_mem_Iic
      fun x hx h => (lt_irrefl x) (lt_of_le_of_lt hx (hb K x h).1)
  let ep : SpaceEnd ℝ := ⟨fun K => connectedComponentIn (K : Set ℝ)ᶜ (b K),
    fun K => ⟨b K, fun h => lt_irrefl _ (hb K _ h).2, rfl⟩, fun K L hKL => by
      have h1 := hp L (le_max_right (b K) (b L))
      have h2 := hp K (le_max_left (b K) (b L))
      change connectedComponentIn _ _ ⊆ connectedComponentIn _ _
      rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2]
      exact connectedComponentIn_mono _ (compl_subset_compl.2 hKL)⟩
  let em : SpaceEnd ℝ := ⟨fun K => connectedComponentIn (K : Set ℝ)ᶜ (-b K),
    fun K => ⟨-b K, fun h => lt_irrefl _ (hb K _ h).1, rfl⟩, fun K L hKL => by
      have h1 := hm L (min_le_right (-b K) (-b L))
      have h2 := hm K (min_le_left (-b K) (-b L))
      change connectedComponentIn _ _ ⊆ connectedComponentIn _ _
      rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2]
      exact connectedComponentIn_mono _ (compl_subset_compl.2 hKL)⟩
  refine ⟨ep, em, fun h => ?_, fun K => ⟨b K, Ioi_subset_Ici_self.trans (hp K)⟩,
    fun K => ⟨-b K, Iio_subset_Iic_self.trans (hm K)⟩, fun e => ?_⟩
  · have h0 := congrArg (fun v : SpaceEnd ℝ => v.component ⟨{0}, isCompact_singleton⟩) h
    let K₀ : Compacts ℝ := ⟨{0}, isCompact_singleton⟩
    have hb0 := hb K₀ 0 rfl
    have h1 : (0 : ℝ) ∈ connectedComponentIn (K₀ : Set ℝ)ᶜ (b K₀) := by
      refine (isPreconnected_connectedComponentIn.Icc_subset ?_ (hp K₀ self_mem_Ici))
        ⟨hb0.1.le, hb0.2.le⟩
      change -b K₀ ∈ ep.component K₀
      rw [show ep.component K₀ = em.component K₀ from h0]
      exact hm K₀ self_mem_Iic
    exact connectedComponentIn_subset _ _ h1 rfl
  · have key : ∀ K, e.component K = ep.component K ∨ e.component K = em.component K := by
      intro K
      obtain ⟨y, hy⟩ := end_nonempty e (K ⊔ ⟨Icc (-b K) (b K), isCompact_Icc⟩)
      have hy' := end_subset_compl e _ hy
      have hyK : y ∈ e.component K := component_mono e le_sup_left hy
      obtain ⟨x, -, hx⟩ := (exists_component e) K
      rw [hx] at hyK ⊢
      rcases lt_or_ge (b K) y with h | h
      · exact Or.inl ((connectedComponentIn_eq hyK).trans (connectedComponentIn_eq (hp K h.le)).symm)
      · refine Or.inr ((connectedComponentIn_eq hyK).trans (connectedComponentIn_eq (hm K ?_)).symm)
        by_contra h'
        exact hy' (Or.inr ⟨(not_le.1 h').le, h⟩)
    by_contra hne
    push Not at hne
    obtain ⟨K, hK⟩ : ∃ K, e.component K ≠ ep.component K :=
      not_forall.1 fun hall => hne.1 (Subtype.ext (funext hall))
    obtain ⟨L, hL⟩ : ∃ L, e.component L ≠ em.component L :=
      not_forall.1 fun hall => hne.2 (Subtype.ext (funext hall))
    rcases key (K ⊔ L) with h | h
    · obtain ⟨y, hy⟩ := end_nonempty e (K ⊔ L)
      refine hK ((eq_or_disjoint K ((exists_component e) K) ((exists_component ep) K)).resolve_right (not_disjoint_iff.2
        ⟨y, component_mono e le_sup_left hy, component_mono ep le_sup_left (h ▸ hy)⟩))
    · obtain ⟨y, hy⟩ := end_nonempty e (K ⊔ L)
      refine hL ((eq_or_disjoint L ((exists_component e) L) ((exists_component em) L)).resolve_right (not_disjoint_iff.2
        ⟨y, component_mono e le_sup_right hy, component_mono em le_sup_right (h ▸ hy)⟩))

/-- **Value.**  In the compactification of the line the large numbers tend to an end and the
small numbers tend to another one. -/
theorem tendsto_real :
    ∃ eTop eBot : SpaceEnd ℝ, eTop ≠ eBot ∧
      Tendsto (of : ℝ → EndCompactification ℝ) atTop (𝓝 (ofEnd eTop)) ∧
      Tendsto (of : ℝ → EndCompactification ℝ) atBot (𝓝 (ofEnd eBot)) := by
  obtain ⟨eTop, eBot, hne, hTop, hBot, -⟩ := spaceEnd_real
  refine ⟨eTop, eBot, hne, tendsto_nhds_generateFrom_iff.2 ?_,
    tendsto_nhds_generateFrom_iff.2 ?_⟩
  all_goals
    rintro W (⟨U, -, rfl⟩ | ⟨K, e, rfl⟩) hW
    · obtain ⟨x, -, hx⟩ := hW
      exact Sum.inl_ne_inr hx |>.elim
    rcases hW with ⟨x, -, hx⟩ | ⟨e', he', hx⟩
    · exact Sum.inl_ne_inr hx |>.elim
    obtain rfl := Sum.inr_injective hx
  · obtain ⟨a, ha⟩ := hTop K
    exact mem_of_superset (Ioi_mem_atTop a) fun x hx => Or.inl ⟨x, he' ▸ ha hx, rfl⟩
  · obtain ⟨a, ha⟩ := hBot K
    exact mem_of_superset (Iio_mem_atBot a) fun x hx => Or.inl ⟨x, he' ▸ ha hx, rfl⟩

end TopologicalFour.EndCompactificationSanity
