import Canon.Other.Proofs.Lemmas.Topology.SectionCovering

/-!
# Adjoining cores to a local homeomorphism

A local homeomorphism `f : Y → Z` with sections over punctured tubes `T a \ A a` extends to the
space in which the cores `A a` are adjoined. If balls of one radius lift at all its points, the
extension is a covering of a simply connected base, hence a homeomorphism: `f` is an open
embedding with the union of the cores as the complement of its range.

## Main results

* `Canon.IsEndFamily.isOpenEmbedding`, `Canon.IsEndFamily.range_eq`,
  `Canon.IsEndFamily.core_eq_of_mem_tube`: the conclusions about `f` and the cores.
-/

open Set Topology

namespace Canon

variable {Y Z α : Type*}

/-- Sections of `f` over punctured tubes whose shrunken images are closed and disjoint, so that
the cores can be adjoined to the source as a Hausdorff space. -/
structure IsEndFamily [TopologicalSpace Y] [TopologicalSpace Z] (f : Y → Z) (T A D : α → Set Z)
  (s : α → Z → Y) :
    Prop where
  isOpen_tube : ∀ a, IsOpen (T a)
  isOpen_punctured : ∀ a, IsOpen (T a \ A a)
  core_subset : ∀ a, A a ⊆ T a
  core_subset_closure : ∀ a, A a ⊆ closure (T a \ A a)
  continuousOn_section : ∀ a, ContinuousOn (s a) (T a \ A a)
  map_section : ∀ a, ∀ z ∈ T a \ A a, f (s a z) = z
  core_subset_interior : ∀ a, A a ⊆ interior (D a)
  isClosed_image : ∀ a, IsClosed (s a '' (D a ∩ (T a \ A a)))
  disjoint_image : ∀ a b, a ≠ b →
    Disjoint (s a '' (D a ∩ (T a \ A a))) (s b '' (D b ∩ (T b \ A b)))

namespace IsEndFamily

/-- The source with the cores adjoined. -/
def Completion (Y : Type*) (A : α → Set Z) : Type _ := Y ⊕ Σ a, A a

variable {f : Y → Z} {T A D : α → Set Z} {s : α → Z → Y}

/-- A point of the source in the completion. -/
def ofSource {A : α → Set Z} (y : Y) : Completion Y A := Sum.inl y

/-- A point of a core in the completion. -/
def ofCore {A : α → Set Z} (a : α) (z : Z) (hz : z ∈ A a) : Completion Y A := Sum.inr ⟨a, z, hz⟩

/-- The source injects into the completion. -/
theorem ofSource_injective {A : α → Set Z} :
    Function.Injective (ofSource : Y → Completion Y A) := Sum.inl_injective

/-- Points of the source are not points of cores. -/
theorem ofSource_ne_ofCore {A : α → Set Z} (y : Y) (a : α) (z : Z) (hz : z ∈ A a) :
    (ofSource y : Completion Y A) ≠ ofCore a z hz := Sum.inl_ne_inr

/-- Core points are equal when their indices and their points are. -/
theorem ofCore_eq_iff {A : α → Set Z} {a b : α} {z w : Z} {hz : z ∈ A a} {hw : w ∈ A b} :
    (ofCore a z hz : Completion Y A) = ofCore b w hw ↔ a = b ∧ z = w := by
  refine ⟨fun e => ?_, fun ⟨h₁, h₂⟩ => by subst h₁ h₂; rfl⟩
  have e := Sum.inr.inj e
  exact ⟨congrArg Sigma.fst e, congrArg (fun p : Σ a, A a => p.2.1) e⟩

/-- The map on the completion which extends `f` by the inclusions of the cores. -/
def extend (f : Y → Z) (A : α → Set Z) : Completion Y A → Z := Sum.elim f fun p => p.2.1

open Classical in
/-- The chart of the completion at a tube. -/
noncomputable def chart (A : α → Set Z) (s : α → Z → Y) (a : α) (z : Z) : Completion Y A :=
  if h : z ∈ A a then ofCore a z h else ofSource (s a z)

/-- The chart of a tube on its core. -/
theorem chart_of_mem {a : α} {z : Z} (hz : z ∈ A a) :
    chart A s a z = ofCore a z hz := dif_pos hz

/-- The chart of a tube off its core. -/
theorem chart_of_notMem {a : α} {z : Z} (hz : z ∉ A a) :
    chart A s a z = ofSource (s a z) := dif_neg hz

/-- Every point of the completion is in the source or in a core. -/
theorem exists_eq_ofSource_or_ofCore (p : Completion Y A) :
    (∃ y, p = ofSource y) ∨ ∃ (a : α) (z : Z) (hz : z ∈ A a), p = ofCore a z hz :=
  match p with
  | .inl y => .inl ⟨y, rfl⟩
  | .inr ⟨a, z, hz⟩ => .inr ⟨a, z, hz, rfl⟩

variable [TopologicalSpace Y] [TopologicalSpace Z]

/-- The finest topology for which the inclusion and the charts of the tubes are continuous. -/
@[implicit_reducible]
noncomputable def topologicalSpace (T A : α → Set Z) (s : α → Z → Y) :
    TopologicalSpace (Completion Y A) :=
  TopologicalSpace.coinduced ofSource ‹_› ⊔
    ⨆ a, TopologicalSpace.coinduced (fun z : T a => chart A s a z) inferInstance

variable (h : IsEndFamily f T A D s)

include h

/-- The charts are sections of the extended map. -/
theorem extend_chart {a : α} {z : Z} (hz : z ∈ T a) : extend f A (chart A s a z) = z := by
  by_cases hA : z ∈ A a
  · rw [chart_of_mem hA]; rfl
  · rw [chart_of_notMem hA]; exact h.map_section a z ⟨hz, hA⟩

omit h in
/-- A set is open when its traces on the source and in every chart are. -/
theorem isOpen_iff {U : Set (Completion Y A)} :
    IsOpen[topologicalSpace T A s] U ↔ IsOpen (ofSource ⁻¹' U : Set Y) ∧
      ∀ a, IsOpen ((fun z : T a => chart A s a z) ⁻¹' U) :=
  and_congr Iff.rfl (isOpen_iSup_iff.trans Iff.rfl)

/-- The punctured tube lifts openly to `Y`. -/
theorem isOpen_image_section (hf : IsLocalHomeomorph f) {a : α} {W : Set Z} (hW : IsOpen W) :
    IsOpen (s a '' (W ∩ (T a \ A a))) := by
  have he : IsOpenEmbedding ((T a \ A a).domRestrict (s a)) := hf.isOpenEmbedding_of_comp
    (by rw [show f ∘ (T a \ A a).domRestrict (s a) = Subtype.val from
          funext fun v => h.map_section a v.1 v.2]
        exact (h.isOpen_punctured a).isOpenEmbedding_subtypeVal)
    (h.continuousOn_section a).domRestrict
  convert he.isOpenMap _ (hW.preimage continuous_subtype_val) using 1
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hw.2⟩, hw.1, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨w.1, ⟨hw, w.2⟩, rfl⟩

/-- The inclusion of `Y` takes open sets to open sets. -/
theorem isOpen_image_inl {W : Set Y} (hW : IsOpen W) :
    IsOpen[topologicalSpace T A s] (ofSource '' W : Set (Completion Y A)) := by
  refine isOpen_iff.2 ⟨by rwa [preimage_image_eq _ ofSource_injective], fun a => ?_⟩
  convert ((h.continuousOn_section a).isOpen_inter_preimage (h.isOpen_punctured a) hW).preimage
    (continuous_subtype_val (p := (· ∈ T a))) using 1
  ext ⟨z, hz⟩
  by_cases hA : z ∈ A a
  · simp [chart_of_mem hA, hA]
    exact fun y _ => ofSource_ne_ofCore y a z hA
  · simp [chart_of_notMem hA, hA, ofSource_injective.eq_iff]

/-- A chart takes open subsets of its tube to open sets. -/
theorem isOpen_image_chart (hf : IsLocalHomeomorph f) {a : α} {W : Set Z} (hW : IsOpen W)
    (hWT : W ⊆ T a) : IsOpen[topologicalSpace T A s] (chart A s a '' W) := by
  refine isOpen_iff.2 ⟨?_, fun b => ?_⟩
  · convert h.isOpen_image_section hf (a := a) hW using 1
    ext y
    constructor
    · rintro ⟨z, hz, e⟩
      by_cases hA : z ∈ A a
      · rw [chart_of_mem hA] at e; exact (ofSource_ne_ofCore _ _ _ _ e.symm).elim
      · rw [chart_of_notMem hA] at e
        exact ⟨z, ⟨hz, hWT hz, hA⟩, ofSource_injective e⟩
    · rintro ⟨z, ⟨hz, -, hA⟩, rfl⟩
      exact ⟨z, hz, chart_of_notMem hA⟩
  · rcases eq_or_ne a b with rfl | hne
    · convert hW.preimage (continuous_subtype_val (p := (· ∈ T a))) using 1
      ext ⟨z, hz⟩
      exact ⟨fun ⟨w, hw, e⟩ => by
          have := congrArg (extend f A) e
          rw [h.extend_chart (hWT hw), h.extend_chart hz] at this
          exact show z ∈ W from this ▸ hw,
        fun hw => ⟨z, hw, rfl⟩⟩
    · convert ((h.continuousOn_section b).isOpen_inter_preimage (h.isOpen_punctured b)
        (h.isOpen_image_section hf (a := a) hW)).preimage
          (continuous_subtype_val (p := (· ∈ T b))) using 1
      ext ⟨z, hz⟩
      constructor
      · rintro ⟨w, hw, e⟩
        change chart A s a w = chart A s b z at e
        by_cases hA : w ∈ A a <;> by_cases hB : z ∈ A b
        · rw [chart_of_mem hA, chart_of_mem hB] at e
          exact absurd ((ofCore_eq_iff.1 e).1) hne
        · rw [chart_of_mem hA,
            chart_of_notMem hB] at e; exact (ofSource_ne_ofCore _ _ _ _ e.symm).elim
        · rw [chart_of_notMem hA, chart_of_mem hB] at e; exact (ofSource_ne_ofCore _ _ _ _ e).elim
        · rw [chart_of_notMem hA, chart_of_notMem hB] at e
          exact ⟨⟨hz, hB⟩, w, ⟨hw, hWT hw, hA⟩, ofSource_injective e⟩
      · rintro ⟨⟨-, hB⟩, w, ⟨hw, -, hA⟩, e⟩
        refine ⟨w, hw, ?_⟩
        show chart A s a w = chart A s b z
        rw [chart_of_notMem hA, chart_of_notMem hB, e]

/-- The extended map is continuous. -/
theorem continuous_extend (hf : IsLocalHomeomorph f) :
    @Continuous _ _ (topologicalSpace T A s) _ (extend f A) := by
  let := topologicalSpace T A s
  refine continuous_def.2 fun U hU => isOpen_iff.2 ⟨hU.preimage hf.continuous, fun a => ?_⟩
  convert hU.preimage (continuous_subtype_val (p := (· ∈ T a))) using 1
  ext ⟨z, hz⟩
  simp [h.extend_chart hz]

/-- The extended map is a local homeomorphism. -/
theorem isLocalHomeomorph_extend (hf : IsLocalHomeomorph f) :
    @IsLocalHomeomorph _ _ (topologicalSpace T A s) _ (extend f A) := by
  let := topologicalSpace T A s
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x => ?_
  suffices H : ∃ W : Set (Completion Y A), IsOpen W ∧ x ∈ W ∧ InjOn (extend f A) W ∧
      ∀ O ⊆ W, IsOpen O → IsOpen (extend f A '' O) by
    obtain ⟨W, hW, hxW, hinj, hopen⟩ := H
    refine ⟨W, hW.mem_nhds hxW, IsOpenEmbedding.of_continuous_injective_isOpenMap
      ((h.continuous_extend hf).comp continuous_subtype_val) hinj.injective fun O hO => ?_⟩
    rw [show W.domRestrict (extend f A) '' O = extend f A '' (Subtype.val '' O) by
      ext; simp]
    exact hopen _ (Subtype.coe_image_subset W O) (hW.isOpenMap_subtype_val _ hO)
  rcases exists_eq_ofSource_or_ofCore x with ⟨y, rfl⟩ | ⟨a, z, hz, rfl⟩
  · obtain ⟨e, hy, rfl⟩ := hf y
    refine ⟨ofSource '' e.source, h.isOpen_image_inl e.open_source, ⟨y, hy, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
      exact congrArg ofSource (e.injOn hu hv huv)
    · intro O hOW hO
      convert e.isOpen_image_of_subset_source (isOpen_iff.1 hO).1 (fun u hu => ?_) using 1
      · ext w
        constructor
        · rintro ⟨p, hp, rfl⟩
          obtain ⟨u, -, rfl⟩ := hOW hp
          exact ⟨u, hp, rfl⟩
        · rintro ⟨u, hu, rfl⟩; exact ⟨_, hu, rfl⟩
      · obtain ⟨u', hu', hu''⟩ := hOW hu
        exact ofSource_injective hu'' ▸ hu'
  · refine ⟨chart A s a '' T a, h.isOpen_image_chart hf (h.isOpen_tube a) subset_rfl,
      ⟨z, h.core_subset a hz, chart_of_mem hz⟩, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
      rw [h.extend_chart hu, h.extend_chart hv] at huv
      rw [huv]
    · intro O hOW hO
      convert (h.isOpen_tube a).isOpenMap_subtype_val _ ((isOpen_iff.1 hO).2 a) using 1
      ext w
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨u, hu, rfl⟩ := hOW hp
        rw [h.extend_chart hu]
        exact ⟨⟨u, hu⟩, hp, rfl⟩
      · rintro ⟨⟨u, hu⟩, hp, rfl⟩
        exact ⟨_, hp, h.extend_chart hu⟩

/-- The completion is Hausdorff. -/
theorem t2Space_completion [T2Space Y] [T2Space Z] (hf : IsLocalHomeomorph f) :
    @T2Space (Completion Y A) (topologicalSpace T A s) := by
  let := topologicalSpace T A s
  have hcont := h.continuous_extend hf
  have hcore : ∀ (a : α) (z : Z) (hz : z ∈ A a), ∀ y : Y,
      ∃ U V : Set (Completion Y A), IsOpen U ∧ IsOpen V ∧ (ofCore a z hz) ∈ U ∧
        (ofSource y) ∈ V ∧ Disjoint U V := by
    intro a z hz y
    by_cases hy : f y = z
    · refine ⟨chart A s a '' (interior (D a) ∩ T a), ofSource '' (s a '' (D a ∩ (T a \ A a)))ᶜ,
        h.isOpen_image_chart hf (isOpen_interior.inter (h.isOpen_tube a)) inter_subset_right,
        h.isOpen_image_inl (h.isClosed_image a).isOpen_compl,
        ⟨z, ⟨h.core_subset_interior a hz, h.core_subset a hz⟩, chart_of_mem hz⟩,
        ⟨y, fun ⟨w, hw, e⟩ => hw.2.2 (by rw [← h.map_section a w hw.2, e, hy]; exact hz), rfl⟩,
        disjoint_left.2 ?_⟩
      rintro _ ⟨w, hw, rfl⟩ ⟨u, hu, e⟩
      by_cases hA : w ∈ A a
      · rw [chart_of_mem hA] at e; exact (ofSource_ne_ofCore _ _ _ _ e).elim
      · rw [chart_of_notMem hA] at e
        exact hu ⟨w, ⟨interior_subset hw.1, hw.2, hA⟩, (ofSource_injective e).symm⟩
    · obtain ⟨u, v, hu, hv, hzu, hyv, huv⟩ := t2_separation (Ne.symm hy)
      exact ⟨_, _, hu.preimage hcont, hv.preimage hcont, hzu, hyv, huv.preimage _⟩
  constructor
  intro p q hpq
  rcases exists_eq_ofSource_or_ofCore p with ⟨y, rfl⟩ | ⟨a, z, hz, rfl⟩ <;>
    rcases exists_eq_ofSource_or_ofCore q with ⟨y', rfl⟩ | ⟨b, z', hz', rfl⟩
  · obtain ⟨u, v, hu, hv, hyu, hyv, huv⟩ := t2_separation (x := y) (y := y')
      (fun e => hpq (congrArg ofSource e))
    exact ⟨_, _, h.isOpen_image_inl hu, h.isOpen_image_inl hv, ⟨y, hyu, rfl⟩, ⟨y', hyv, rfl⟩,
      (disjoint_image_iff ofSource_injective).2 huv⟩
  · obtain ⟨U, V, hU, hV, hzU, hyV, hUV⟩ := hcore b z' hz' y
    exact ⟨V, U, hV, hU, hyV, hzU, hUV.symm⟩
  · exact hcore a z hz y'
  · by_cases hzz : z = z'
    · subst hzz
      have hab : a ≠ b := by rintro rfl; exact hpq rfl
      refine ⟨chart A s a '' (interior (D a) ∩ T a), chart A s b '' (interior (D b) ∩ T b),
        h.isOpen_image_chart hf (isOpen_interior.inter (h.isOpen_tube a)) inter_subset_right,
        h.isOpen_image_chart hf (isOpen_interior.inter (h.isOpen_tube b)) inter_subset_right,
        ⟨z, ⟨h.core_subset_interior a hz, h.core_subset a hz⟩, chart_of_mem hz⟩,
        ⟨z, ⟨h.core_subset_interior b hz', h.core_subset b hz'⟩, chart_of_mem hz'⟩,
        disjoint_left.2 ?_⟩
      rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
      by_cases hA : w ∈ A a <;> by_cases hB : w' ∈ A b
      · rw [chart_of_mem hA, chart_of_mem hB] at e
        exact hab ((ofCore_eq_iff.1 e).1).symm
      · rw [chart_of_mem hA, chart_of_notMem hB] at e; exact (ofSource_ne_ofCore _ _ _ _ e).elim
      · rw [chart_of_notMem hA,
          chart_of_mem hB] at e; exact (ofSource_ne_ofCore _ _ _ _ e.symm).elim
      · rw [chart_of_notMem hA, chart_of_notMem hB] at e
        exact disjoint_left.1 (h.disjoint_image a b hab)
          ⟨w, ⟨interior_subset hw.1, hw.2, hA⟩, rfl⟩
          ⟨w', ⟨interior_subset hw'.1, hw'.2, hB⟩, ofSource_injective e⟩
    · obtain ⟨u, v, hu, hv, hzu, hzv, huv⟩ := t2_separation hzz
      exact ⟨_, _, hu.preimage hcont, hv.preimage hcont, hzu, hzv, huv.preimage _⟩

/-- The completion of a connected source is connected. -/
theorem connectedSpace_completion [ConnectedSpace Y] :
    @ConnectedSpace (Completion Y A) (topologicalSpace T A s) := by
  let := topologicalSpace T A s
  have hinl : Continuous (ofSource : Y → Completion Y A) :=
    ⟨fun U hU => (isOpen_iff.1 hU).1⟩
  refine connectedSpace_iff_univ.2 ?_
  refine (isConnected_range hinl).subset_closure (subset_univ _) fun p _ => ?_
  rcases exists_eq_ofSource_or_ofCore p with ⟨y, rfl⟩ | ⟨a, z, hz, rfl⟩
  · exact subset_closure ⟨y, rfl⟩
  refine mem_closure_iff.2 fun O hO hzO => ?_
  obtain ⟨W, hW, hWO⟩ := isOpen_induced_iff.1 ((isOpen_iff.1 hO).2 a)
  have hzW : (⟨z, h.core_subset a hz⟩ : T a) ∈ Subtype.val ⁻¹' W := by
    rw [hWO, mem_preimage, chart_of_mem hz]; exact hzO
  obtain ⟨w, hwW, hwT, hwA⟩ := mem_closure_iff.1 (h.core_subset_closure a hz) W hW hzW
  have hw : (⟨w, hwT⟩ : T a) ∈ (fun z : T a => chart A s a z) ⁻¹' O := hWO ▸ hwW
  rw [mem_preimage, chart_of_notMem hwA] at hw
  exact ⟨_, hw, s a w, rfl⟩

end IsEndFamily

namespace IsEndFamily

variable {f : Y → Z} {T A D : α → Set Z} {s : α → Z → Y}

section Covering

variable [TopologicalSpace Y] [MetricSpace Z] [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z]
  [ConnectedSpace Y] [T2Space Y]

/-- With liftable balls of one radius at every point, the extension to the completion is
bijective. -/
theorem bijective_extend (h : IsEndFamily f T A D s) (hf : IsLocalHomeomorph f) {r : ℝ}
    (hr : 0 < r)
    (hball : ∀ y, (∃ W : Set Y, IsOpen W ∧ y ∈ W ∧ InjOn f W ∧ Metric.ball (f y) r ⊆ f '' W) ∨
      ∃ a, ∃ z ∈ T a \ A a, y = s a z ∧ Metric.ball z r ⊆ T a)
    (hcore : ∀ a, ∀ z ∈ A a, Metric.ball z r ⊆ T a) : Function.Bijective (extend f A) := by
  let := topologicalSpace T A s
  have := h.t2Space_completion hf
  have := h.connectedSpace_completion
  have hinj : ∀ {a : α} {z : Z}, Metric.ball z r ⊆ T a →
      ∃ W : Set (Completion Y A), IsOpen W ∧ chart A s a z ∈ W ∧ InjOn (extend f A) W ∧
        Metric.ball z r ⊆ extend f A '' W := by
    intro a z hz
    refine ⟨chart A s a '' Metric.ball z r, h.isOpen_image_chart hf Metric.isOpen_ball hz,
      ⟨z, Metric.mem_ball_self hr, rfl⟩, ?_, fun w hw => ⟨_, ⟨w, hw, rfl⟩, h.extend_chart (hz hw)⟩⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
    rw [h.extend_chart (hz hu), h.extend_chart (hz hv)] at huv
    rw [huv]
  refine ((h.isLocalHomeomorph_extend hf).isCoveringMap_of_ball_subset_image
    (T2Space.isSeparatedMap _) hr fun p => ?_).bijective_of_simplyConnected
  rcases exists_eq_ofSource_or_ofCore p with ⟨y, rfl⟩ | ⟨a, z, hz, rfl⟩
  · rcases hball y with ⟨W, hW, hyW, hWinj, hWb⟩ | ⟨a, z, hz, rfl, hzb⟩
    · refine ⟨ofSource '' W, h.isOpen_image_inl hW, ⟨y, hyW, rfl⟩, ?_, ?_⟩
      · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
        exact congrArg ofSource (hWinj hu hv huv)
      · intro w hw
        obtain ⟨u, hu, rfl⟩ := hWb hw
        exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    · have := hinj hzb
      rw [chart_of_notMem hz.2] at this
      rwa [show extend f A (ofSource (s a z) : Completion Y A) = z from h.map_section a z hz]
  · have := hinj (hcore a z hz)
    rwa [chart_of_mem hz] at this

end Covering

/-- If the extension is bijective, the range of `f` is the complement of the cores. -/
theorem range_eq (hb : Function.Bijective (extend f A)) : range f = (⋃ a, A a)ᶜ := by
  ext z
  simp only [mem_compl_iff, mem_iUnion, not_exists]
  refine ⟨?_, fun hz => ?_⟩
  · rintro ⟨y, rfl⟩ a hy
    exact absurd (hb.1 (show extend f A (ofSource y) = extend f A (ofCore a _ hy) from rfl))
      (ofSource_ne_ofCore _ _ _ _)
  · obtain ⟨p, e⟩ := hb.2 z
    rcases exists_eq_ofSource_or_ofCore p with ⟨y, rfl⟩ | ⟨a, w, hw, rfl⟩
    · exact ⟨y, e⟩
    · exact absurd (show z ∈ A a from e ▸ hw) (hz a)

variable [TopologicalSpace Y] [TopologicalSpace Z]

/-- If the extension is bijective, `f` is an open embedding. -/
theorem isOpenEmbedding (hf : IsLocalHomeomorph f) (hb : Function.Bijective (extend f A)) :
    IsOpenEmbedding f :=
  hf.isOpenEmbedding_of_injective fun y y' e => ofSource_injective
    (hb.1 (show extend f A (ofSource y) = extend f A (ofSource y') from e))

/-- If the extension is bijective, a tube meets only its own core. -/
theorem core_eq_of_mem_tube (h : IsEndFamily f T A D s) (hb : Function.Bijective (extend f A))
    {a b : α} {z : Z} (hT : z ∈ T a) (hA : z ∈ A b) : a = b := by
  by_cases hz : z ∈ A a
  · exact (ofCore_eq_iff.1 (hb.1
      (show extend f A (ofCore a z hz) = extend f A (ofCore b z hA) from rfl))).1
  · have hr : z ∈ range f := ⟨s a z, h.map_section a z ⟨hT, hz⟩⟩
    rw [range_eq hb] at hr
    exact absurd (mem_iUnion.2 ⟨b, hA⟩) hr

end IsEndFamily

end Canon
