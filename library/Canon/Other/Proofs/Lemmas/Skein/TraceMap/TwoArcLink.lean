import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.LinkComponents
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Circuit

/-!
# Links that cross a region in two arcs

A homomorphism out of the fundamental group and a function on its range that is invariant under
conjugation and inversion give a link the product of the values at its components; the negated
trace is an instance. If inside a region the link consists of two arcs whose images come from a
simply connected space, the outer arcs join their four ends in one of three ways, and the value is
the expression of that way times the value of the components outside the region.
-/

noncomputable section

open Set Function
open scoped MatrixGroups Manifold ContDiff

namespace Canon.Skein

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The underlying curve of a component as a continuous map. -/
def curveMap (L : FramedLink I M) (i : Fin L.numComponents) : C(ℝ, M) :=
  ⟨L.curve i, L.continuous_curve i⟩

lemma isCircuit_curveMap (L : FramedLink I M) (i : Fin L.numComponents) :
    IsCircuit (curveMap L i) :=
  ⟨L.periodic_curve i, fun s t h => (L.isFramedLinkBand.injective i i s t h).2⟩

lemma isClosed_image [T2Space M] (L : FramedLink I M) : IsClosed L.image := by
  rw [L.image_eq_iUnion]
  exact isClosed_iUnion_of_finite L.isClosed_range_curve

/-- A connected subset of a link lies in one component. -/
lemma exists_component [T2Space M] (L : FramedLink I M) {S : Set M} (hne : S.Nonempty)
    (hS : IsPreconnected S) (h : S ⊆ L.image) : ∃ i, S ⊆ range (L.curve i) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, t, rfl⟩ : ∃ i t, L.curve i t = x := FramedLink.mem_image.1 (h hx)
  exact ⟨i, L.connectedComponentIn_image i t ▸ hS.subset_connectedComponentIn hx h⟩

variable [PathConnectedSpace M] {x₀ : M} {G V : Type*} [Group G] [CommMonoid V]

section
variable (ρ : FundamentalGroup M x₀ →* G) (τ : G → V)

/-- The product over the components of a link of the values at them. -/
def linkValue (L : FramedLink I M) : V := ∏ i, loopValue ρ τ (curveMap L i)

open Classical in
/-- The factor of `linkValue` that comes from the components inside a given set. -/
def partValue (P : Set M) (L : FramedLink I M) : V :=
  ∏ i with range (L.curve i) ⊆ P, loopValue ρ τ (curveMap L i)

end

section
variable {R : Type*} [CommRing R] (ρ : FundamentalGroup M x₀ →* SL(2, R))

/-- The product over the components of a link of the negated traces. -/
def linkTrace (L : FramedLink I M) : R := ∏ i, -loopTrace ρ (curveMap L i)

open Classical in
/-- The factor of `linkTrace` that comes from the components inside a given set. -/
def partTrace (P : Set M) (L : FramedLink I M) : R :=
  ∏ i with range (L.curve i) ⊆ P, -loopTrace ρ (curveMap L i)

lemma isLoopInvariant_neg_slTrace : IsLoopInvariant fun A : SL(2, R) => -slTrace A :=
  isLoopInvariant_slTrace.comp _

lemma linkValue_neg_slTrace (L : FramedLink I M) :
    linkValue ρ (fun A => -slTrace A) L = linkTrace ρ L := rfl

lemma partValue_neg_slTrace (P : Set M) (L : FramedLink I M) :
    partValue ρ (fun A => -slTrace A) P L = partTrace ρ P L := rfl

end

variable [T2Space M] {ρ : FundamentalGroup M x₀ →* G} {τ : G → V}

omit [CommMonoid V] in
lemma range_eq_and_loopValue_eq (hτ : IsLoopInvariant τ) {L L' : FramedLink I M}
    {i : Fin L.numComponents}
    {j : Fin L'.numComponents} (h : range (L.curve i) ⊆ range (L'.curve j)) :
    range (L.curve i) = range (L'.curve j) ∧
      loopValue ρ τ (curveMap L i) = loopValue ρ τ (curveMap L' j) := by
  obtain ⟨u, d, hu, husm, hd, hshift⟩ := L.exists_reparam i j h
  have hd' : d = 1 ∨ d = -1 := hd.imp And.left And.left
  have h1 : u 1 = u 0 + d := by simpa using hshift 0
  refine ⟨h.antisymm ?_, ?_⟩
  · rw [← (L'.periodic_curve j).image_Icc one_pos (min (u 0) (u 1))]
    rintro _ ⟨w, hw, rfl⟩
    have hw' : w ∈ uIcc (u 0) (u 1) := by
      refine ⟨hw.1, hw.2.trans ?_⟩
      rcases hd' with rfl | rfl <;> rw [h1]
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; linarith
    obtain ⟨v, -, rfl⟩ := intermediate_value_uIcc husm.continuous.continuousOn hw'
    exact ⟨v, (hu v).symm⟩
  · have e : (curveMap L' j).comp ⟨u, husm.continuous⟩ = curveMap L i := ContinuousMap.ext hu
    rw [← e]
    exact hτ.loopValue_comp (isCircuit_curveMap L' j).periodic _
      (hd'.imp (fun h => by simp [h1, h]) fun h => by simp [h1, h, sub_eq_add_neg])

omit [CommMonoid V] in
/-- A component inside a set is a component of every link containing that set. -/
lemma exists_range_eq (hτ : IsLoopInvariant τ) {P : Set M} {L L' : FramedLink I M}
    (h' : P ⊆ L'.image)
    {i : Fin L.numComponents} (hi : range (L.curve i) ⊆ P) :
    ∃ j, range (L'.curve j) = range (L.curve i) ∧
      loopValue ρ τ (curveMap L' j) = loopValue ρ τ (curveMap L i) := by
  obtain ⟨j, hj⟩ := exists_component L' (range_nonempty _)
    (isConnected_range (L.continuous_curve i)).isPreconnected (hi.trans h')
  exact ⟨j, ((range_eq_and_loopValue_eq hτ hj).imp Eq.symm Eq.symm)⟩

/-- The factor inside a set is the same for all links containing it. -/
lemma partValue_eq (hτ : IsLoopInvariant τ) {P : Set M} {L L' : FramedLink I M}
    (h : P ⊆ L.image) (h' : P ⊆ L'.image) :
    partValue ρ τ P L = partValue ρ τ P L' := by
  classical
  have inj : ∀ (A : FramedLink I M) i j, range (A.curve i) = range (A.curve j) → i = j :=
    fun A i j e => by
      obtain ⟨t, ht⟩ := e ▸ mem_range_self (f := A.curve i) 0
      exact (A.isFramedLinkBand.injective i j 0 t ht.symm).1
  refine Finset.prod_bij (fun i hi => (exists_range_eq (ρ := ρ) hτ h'
    (Finset.mem_filter.1 hi).2).choose) (fun i hi => ?_) (fun i hi k hk e => ?_) (fun j hj => ?_)
    fun i hi => ?_
  all_goals have spec := fun i hi =>
    (exists_range_eq (ρ := ρ) hτ (L := L) h' (i := i) hi).choose_spec
  · simpa [(spec i (Finset.mem_filter.1 hi).2).1] using (Finset.mem_filter.1 hi).2
  · refine inj L i k ?_
    rw [← (spec i (Finset.mem_filter.1 hi).2).1, ← (spec k (Finset.mem_filter.1 hk).2).1, e]
  · obtain ⟨i, hi, -⟩ := exists_range_eq (ρ := ρ) hτ h (Finset.mem_filter.1 hj).2
    have hi' : range (L.curve i) ⊆ P := hi ▸ (Finset.mem_filter.1 hj).2
    exact ⟨i, by simpa using hi', inj L' _ _ ((spec i hi').1.trans hi)⟩
  · rw [(spec i (Finset.mem_filter.1 hi).2).2]

/-- The trace factor inside a set is the same for all links containing it. -/
lemma partTrace_eq {R : Type*} [CommRing R] {ρ : FundamentalGroup M x₀ →* SL(2, R)} {P : Set M}
    {L L' : FramedLink I M} (h : P ⊆ L.image) (h' : P ⊆ L'.image) :
    partTrace ρ P L = partTrace ρ P L' :=
  partValue_eq isLoopInvariant_neg_slTrace h h'

omit [IsManifold I ∞ M] [ChartedSpace H M] [CommMonoid V] in
/-- A circuit can be started and directed along an arc on it. -/
lemma IsCircuit.exists_oriented (hτ : IsLoopInvariant τ) {c₀ : C(ℝ, M)} (hc₀ : IsCircuit c₀)
    (δ : C(ℝ, M)) (hδ : InjOn δ (Icc 0 1)) (hsub : δ '' Icc 0 1 ⊆ range c₀) :
    ∃ (c : C(ℝ, M)) (t : ℝ), IsCircuit c ∧ range c = range c₀ ∧
      loopValue ρ τ c = loopValue ρ τ c₀ ∧ t ∈ Ioo (0 : ℝ) 1 ∧ c 0 = δ 0 ∧ c t = δ 1 ∧
      c '' Icc 0 t = δ '' Icc 0 1 ∧ transport ρ c 0 t = transport ρ δ 0 1 ∧
      ∃ a, c₀ a = c 0 ∧ (transport ρ c₀ a (a + 1) = transport ρ c 0 1 ∨
        transport ρ c₀ a (a + 1) = (transport ρ c 0 1)⁻¹) := by
  obtain ⟨a, ha⟩ := hsub ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨θ, hθ0, hθ, himg, hne, hlo, hhi⟩ := hc₀.exists_lift_arc δ hδ hsub ha
  obtain ⟨d, hd, ht⟩ : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ 0 < d * (θ 1 - a) ∧ d * (θ 1 - a) < 1 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨-1, .inr rfl, by linarith, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith, by linarith⟩
  have hd2 : d * d = 1 := by rcases hd with rfl | rfl <;> norm_num
  have hat : a + d * (d * (θ 1 - a)) = θ 1 := by rw [← mul_assoc, hd2]; ring
  refine ⟨c₀.comp ⟨fun u => a + d * u, by fun_prop⟩, d * (θ 1 - a), hc₀.comp_affine a d hd,
    IsCircuit.range_comp_affine c₀ a d hd,
    hτ.loopValue_comp hc₀.periodic _
      (hd.imp (by rintro rfl; simp) (by rintro rfl; simp [sub_eq_add_neg])),
    ht, by simp [ha], by simp [hat, hθ 1 ⟨zero_le_one, le_rfl⟩], ?_, ?_, a, by simp, ?_⟩
  · have hu : (fun u => a + d * u) '' Icc 0 (d * (θ 1 - a)) = θ '' Icc 0 1 := by
      rw [himg, ← segment_eq_Icc ht.1.le, ← segment_eq_uIcc, segment_eq_image', segment_eq_image',
        image_image]
      refine image_congr fun w _ => ?_
      simp only [sub_zero, zero_add, smul_eq_mul]
      linear_combination w * (θ 1 - a) * hd2
    rw [← image_congr hθ, ← image_image c₀ θ, ← hu, image_image]
    rfl
  · rw [transport_comp, transport_eq_of_eqOn c₀ δ θ fun u hu => (hθ u hu).symm, hθ0]
    simp [hat]
  · rw [transport_comp, ContinuousMap.coe_mk]
    rcases hd with rfl | rfl
    · exact .inl (by simp)
    · refine .inr ?_
      rw [show a + -1 * 1 = a - 1 by ring, mul_zero, add_zero, transport_inv,
        ← transport_add_one (ρ := ρ) hc₀.periodic (a - 1) a, sub_add_cancel]

omit [IsManifold I ∞ M] [ChartedSpace H M] in
/-- An arc on a circuit missing the first one lies in the rest of the period. -/
lemma IsCircuit.exists_second {c : C(ℝ, M)} (hc : IsCircuit c) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (δ : C(ℝ, M)) (hδ : InjOn δ (Icc 0 1)) (hsub : δ '' Icc 0 1 ⊆ range c)
    (hdisj : Disjoint (c '' Icc 0 t) (δ '' Icc 0 1)) :
    ∃ m n, m ≠ n ∧ uIcc m n ⊆ Ioo t 1 ∧ c m = δ 0 ∧ c n = δ 1 ∧
      c '' uIcc m n = δ '' Icc 0 1 ∧ transport ρ c m n = transport ρ δ 0 1 := by
  obtain ⟨a₀, ha₀⟩ := hsub ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  obtain ⟨a, ⟨h0, h1⟩, ha⟩ := hc.periodic.exists_mem_Ico₀ one_pos a₀
  rw [ha₀] at ha
  obtain ⟨θ, hθ0, hθ, himg, hne, -⟩ := hc.exists_lift_arc δ hδ hsub ha.symm
  have himg' : c '' uIcc a (θ 1) = δ '' Icc 0 1 := by
    rw [← himg, image_image]; exact image_congr hθ
  have hnot : ∀ w ∈ Icc 0 t, w ∉ uIcc a (θ 1) := fun w hw hw' =>
    hdisj.notMem_of_mem_left (mem_image_of_mem c hw) (himg' ▸ mem_image_of_mem c hw')
  have hnot1 : (1 : ℝ) ∉ uIcc a (θ 1) := fun hw' =>
    hdisj.notMem_of_mem_left (mem_image_of_mem c (⟨le_rfl, ht.1.le⟩ : (0 : ℝ) ∈ Icc 0 t))
      (himg' ▸ ⟨1, hw', by simpa using hc.periodic 0⟩)
  have hat : t < a := not_le.1 fun h => hnot a ⟨h0, h⟩ left_mem_uIcc
  refine ⟨a, θ 1, hne.symm, fun w hw => ⟨?_, ?_⟩, ha.symm, hθ 1 ⟨zero_le_one, le_rfl⟩, himg', ?_⟩
  · by_contra hwt
    exact hnot t ⟨ht.1.le, le_rfl⟩ (uIcc_subset_uIcc left_mem_uIcc hw
      (Icc_subset_uIcc' ⟨not_lt.1 hwt, hat.le⟩))
  · by_contra hw1
    exact hnot1 (uIcc_subset_uIcc left_mem_uIcc hw (Icc_subset_uIcc ⟨h1.le, not_lt.1 hw1⟩))
  · rw [transport_eq_of_eqOn c δ θ fun u hu => (hθ u hu).symm, hθ0]

variable {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]

/-- A link is a fixed closed set together with two arcs in a region disjoint from it, given by
paths `α` from `a` to `b` and `β` from `c` to `d` in the space `X`. -/
structure IsTwoArcLink (φ : C(X, M)) (U P : Set M) (L : FramedLink I M) (a b c d : X)
    (α β : C(ℝ, X)) : Prop where
  source_left : α 0 = a
  target_left : α 1 = b
  source_right : β 0 = c
  target_right : β 1 = d
  image_eq : L.image = P ∪ (φ.comp α '' Ioo 0 1 ∪ φ.comp β '' Ioo 0 1)
  injOn_left : InjOn (φ.comp α) (Icc 0 1)
  injOn_right : InjOn (φ.comp β) (Icc 0 1)
  disjoint : Disjoint (φ.comp α '' Icc 0 1) (φ.comp β '' Icc 0 1)
  mapsTo_left : MapsTo (φ.comp α) (Ioo 0 1) U
  mapsTo_right : MapsTo (φ.comp β) (Ioo 0 1) U
  ends_notMem : φ '' {a, b, c, d} ⊆ Uᶜ
  disjoint_outside : Disjoint P U
  isClosed : IsClosed P

variable {φ : C(X, M)} {U P : Set M} {L : FramedLink I M} {a b c d : X} {α β : C(ℝ, X)}

namespace IsTwoArcLink

omit [PathConnectedSpace M] [T2Space M] [SimplyConnectedSpace X] in
lemma swap (h : IsTwoArcLink φ U P L a b c d α β) : IsTwoArcLink φ U P L c d a b β α where
  source_left := h.source_right
  target_left := h.target_right
  source_right := h.source_left
  target_right := h.target_left
  image_eq := by rw [h.image_eq, union_comm (φ.comp α '' _)]
  injOn_left := h.injOn_right
  injOn_right := h.injOn_left
  disjoint := h.disjoint.symm
  mapsTo_left := h.mapsTo_right
  mapsTo_right := h.mapsTo_left
  ends_notMem := fun _ ⟨x, hx, e⟩ => h.ends_notMem ⟨x, by
    simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢; tauto, e⟩
  disjoint_outside := h.disjoint_outside
  isClosed := h.isClosed

omit [PathConnectedSpace M] [SimplyConnectedSpace X] in
lemma image_left_subset (h : IsTwoArcLink φ U P L a b c d α β) :
    φ.comp α '' Icc 0 1 ⊆ L.image := by
  rw [← closure_Ioo (zero_ne_one (α := ℝ))]
  exact (image_closure_subset_closure_image (φ.comp α).continuous).trans
    (closure_minimal (fun x hx => h.image_eq ▸ .inr (.inl hx)) (isClosed_image L))

omit [PathConnectedSpace M] [T2Space M] [SimplyConnectedSpace X] in
lemma notMem_outside (h : IsTwoArcLink φ U P L a b c d α β) {x : M} (hx : x ∈ U) : x ∉ P :=
  fun hxP => h.disjoint_outside.notMem_of_mem_left hxP hx

omit [PathConnectedSpace M] [T2Space M] [SimplyConnectedSpace X] in
lemma mem_outside_of_end (h : IsTwoArcLink φ U P L a b c d α β) {x : M}
    (hx : x ∈ φ '' {a, b, c, d}) (hxL : x ∈ L.image) : x ∈ P := by
  rw [h.image_eq] at hxL
  rcases hxL with hm | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · exact hm
  · exact absurd (h.mapsTo_left hu) (h.ends_notMem hx)
  · exact absurd (h.mapsTo_right hu) (h.ends_notMem hx)

omit [PathConnectedSpace M] [T2Space M] [SimplyConnectedSpace X] in
lemma mem_arcs (h : IsTwoArcLink φ U P L a b c d α β) {x : M} (hx : x ∈ L.image) (hxP : x ∉ P) :
    x ∈ φ.comp α '' Icc 0 1 ∪ φ.comp β '' Icc 0 1 := by
  rw [h.image_eq] at hx
  exact (hx.resolve_left hxP).imp (image_mono Ioo_subset_Icc_self ·)
    (image_mono Ioo_subset_Icc_self ·)

omit [CommMonoid V] in
/-- The component through the first arc, started at its beginning. -/
lemma exists_cut (hτ : IsLoopInvariant τ) (h : IsTwoArcLink φ U P L a b c d α β)
    {i : Fin L.numComponents}
    (hi : φ.comp α '' Icc 0 1 ⊆ range (L.curve i)) :
    ∃ (γ : C(ℝ, M)) (t : ℝ), IsCircuit γ ∧ range γ = range (L.curve i) ∧
      loopValue ρ τ γ = loopValue ρ τ (curveMap L i) ∧ t ∈ Ioo (0 : ℝ) 1 ∧
      γ 1 = φ a ∧ γ t = φ b ∧ transport ρ γ 0 t = transport ρ φ a b ∧
      (∃ s, L.curve i s = φ a ∧ (transport ρ (curveMap L i) s (s + 1) = transport ρ γ 0 1 ∨
        transport ρ (curveMap L i) s (s + 1) = (transport ρ γ 0 1)⁻¹)) ∧
      γ '' Icc 0 t = φ.comp α '' Icc 0 1 ∧
      (∀ u ∈ Icc t 1, ∀ v ∈ Icc t 1, γ u = γ v → u = v) ∧
      (∀ u ∈ Icc t 1, γ u ∈ φ.comp α '' Icc 0 1 → u = t ∨ u = 1) ∧
      ∀ x ∈ P, (x ∈ P ∩ ⋃ k ∈ {k | k ≠ i}, range (L.curve k)) ∨ ∃ u ∈ Icc t 1, γ u = x := by
  obtain ⟨γ, t, hγ, hrange, htr, ht, hγ0, hγt, hγα, hTα, s, hs, hTs⟩ :=
    IsCircuit.exists_oriented (ρ := ρ) hτ (isCircuit_curveMap L i) (φ.comp α) h.injOn_left hi
  rw [transport_comp, h.source_left, h.target_left] at hTα
  simp only [ContinuousMap.comp_apply, h.source_left, h.target_left] at hγ0 hγt
  have hγ1 : γ 1 = φ a := by simpa [hγ0] using hγ.periodic 0
  refine ⟨γ, t, hγ, hrange, htr, ht, hγ1, hγt, hTα, ⟨s, hs.trans hγ0, hTs⟩, hγα,
    fun u hu v hv e => hγ.eq_of_mem_Ico
    (a := t) ⟨hu.1, by linarith [hu.2, ht.1]⟩ ⟨hv.1, by linarith [hv.2, ht.1]⟩ e,
    fun u hu hm => ?_, fun x hx => ?_⟩
  · obtain ⟨w, hw, e⟩ := hγα.symm ▸ hm
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · exact .inr rfl
    · have : w = u := hγ.eq_of_mem_Ico (a := 0) ⟨hw.1, by linarith [hw.2, ht.2]⟩
        ⟨ht.1.le.trans hu.1, by linarith⟩ e
      exact .inl (le_antisymm (this ▸ hw.2) hu.1)
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (L.image_eq_iUnion ▸ (h.image_eq ▸ .inl hx : x ∈ L.image))
    rcases eq_or_ne k i with rfl | hki
    · obtain ⟨u, rfl⟩ := (show x ∈ range γ from hrange ▸ hk)
      obtain ⟨v, ⟨hv0, hv1⟩, hv⟩ := hγ.periodic.exists_mem_Ico₀ one_pos u
      rw [hv] at hx ⊢
      refine .inr ?_
      rcases le_or_gt t v with htv | hvt
      · exact ⟨v, ⟨htv, hv1.le⟩, rfl⟩
      obtain ⟨w, hw, e⟩ := hγα ▸ mem_image_of_mem γ (⟨hv0, hvt.le⟩ : v ∈ Icc 0 t)
      rw [ContinuousMap.comp_apply] at e
      rcases eq_or_lt_of_le hw.1 with rfl | hw0
      · exact ⟨1, ⟨ht.2.le, le_rfl⟩, hγ1.trans (h.source_left ▸ e)⟩
      rcases eq_or_lt_of_le hw.2 with rfl | hw1
      · exact ⟨t, ⟨le_rfl, ht.2.le⟩, hγt.trans (h.target_left ▸ e)⟩
      exact absurd (e ▸ hx) (h.notMem_outside (h.mapsTo_left ⟨hw0, hw1⟩))
    · exact .inl ⟨hx, mem_iUnion₂.2 ⟨k, hki, hk⟩⟩

omit [PathConnectedSpace M] [T2Space M] in
lemma disjoint_rest {i : Fin L.numComponents} {γ : C(ℝ, M)} (hγ : range γ = range (L.curve i))
    (s : Set ℝ) : Disjoint (γ '' s) (P ∩ ⋃ k ∈ {k | k ≠ i}, range (L.curve k)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, -, rfl⟩ ⟨-, hu⟩
  obtain ⟨k, hk, hmem⟩ := mem_iUnion₂.1 hu
  exact (L.disjoint_range_curve hk).notMem_of_mem_left hmem (hγ ▸ mem_range_self u)

omit [CommMonoid V] in
/-- An arc alone on its component is closed up by one outer arc. -/
lemma exists_outer_of_disjoint (hτ : IsLoopInvariant τ) (h : IsTwoArcLink φ U P L a b c d α β)
    {i : Fin L.numComponents}
    (hi : φ.comp α '' Icc 0 1 ⊆ range (L.curve i))
    (hj : Disjoint (φ.comp β '' Icc 0 1) (range (L.curve i))) :
    ∃ Y, IsOuterArc P (φ '' {a, b, c, d}) (φ a) (φ b) Y ∧
      loopValue ρ τ (curveMap L i) = τ (transport ρ φ b a * transport ρ Y 0 1) ∧
      ∃ s, L.curve i s = φ a ∧
        (transport ρ (curveMap L i) s (s + 1) = transport ρ φ a b * (transport ρ Y 0 1)⁻¹ ∨
          transport ρ (curveMap L i) s (s + 1) =
            (transport ρ φ a b * (transport ρ Y 0 1)⁻¹)⁻¹) := by
  obtain ⟨γ, t, hγ, hrange, htr, ht, hγ1, hγt, hTα, ⟨s, hs, hTs⟩, -, hinj, hαt, hcover⟩ :=
    exists_cut (ρ := ρ) hτ h hi
  have hseg : uIcc (1 : ℝ) t = Icc t 1 := uIcc_of_ge ht.2.le
  refine ⟨γ.comp ⟨fun w => 1 + w * (t - 1), by fun_prop⟩, ?_, ?_, s, hs, ?_⟩
  · rw [← hγ1, ← hγt]
    refine hγ.isOuterArc ht.2.ne' ?_ ?_ (fun x hx => ?_) (h.isClosed.inter
      ((Set.toFinite _).isClosed_biUnion fun k _ => L.isClosed_range_curve k))
      (disjoint_rest hrange _) ?_
    · rw [max_eq_left ht.2.le, min_eq_right ht.2.le]; linarith [ht.1]
    · rw [hseg]
      rintro _ ⟨u, hu, rfl⟩
      by_contra hP'
      have hmem : γ u ∈ L.image := by
        rw [L.image_eq_iUnion]; exact mem_iUnion.2 ⟨i, hrange ▸ mem_range_self u⟩
      rcases h.mem_arcs hmem hP' with hm | hm
      · rcases hαt u hu hm with rfl | rfl
        · exact hP' (h.mem_outside_of_end (hγt ▸ mem_image_of_mem φ (by simp)) hmem)
        · exact hP' (h.mem_outside_of_end (hγ1 ▸ mem_image_of_mem φ (by simp)) hmem)
      · exact hj.notMem_of_mem_left hm (hrange ▸ mem_range_self u)
    · exact (hcover x hx).symm.imp (fun ⟨u, hu, e⟩ => e ▸ hseg ▸ mem_image_of_mem γ hu) id
    · rw [hseg]
      rintro _ ⟨⟨x, hx, e⟩, u, -, rfl⟩
      have hno : ∀ w ∈ Icc (0 : ℝ) 1, φ (β w) ≠ γ u := fun w hw e' =>
        hj.notMem_of_mem_left ⟨w, hw, rfl⟩ (hrange ▸ ⟨u, e'.symm⟩)
      simp only [mem_insert_iff, mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · exact .inl (hγ1 ▸ e.symm)
      · exact .inr (hγt ▸ e.symm)
      · exact absurd e (h.source_right ▸ hno 0 ⟨le_rfl, zero_le_one⟩)
      · exact absurd e (h.target_right ▸ hno 1 ⟨zero_le_one, le_rfl⟩)
  · have : transport ρ (γ.comp ⟨fun w => 1 + w * (t - 1), by fun_prop⟩) 0 1 =
        transport ρ γ 1 t := by simp [transport_comp]
    rw [this, ← transport_inv φ a b, ← hTα, ← transport_inv γ t 1, ← mul_inv_rev, hτ.inv,
      hτ.mul_comm, transport_mul, ← htr]
    rfl
  · have : transport ρ (γ.comp ⟨fun w => 1 + w * (t - 1), by fun_prop⟩) 0 1 =
        transport ρ γ 1 t := by simp [transport_comp]
    rw [this, transport_inv, ← hTα, transport_mul]
    exact hTs

/-- The outer arcs join the four ends in one of three ways, and each gives the value of the
link. -/
theorem cases_value (hτ : IsLoopInvariant τ) (h : IsTwoArcLink φ U P L a b c d α β) :
    (∃ Y Z, IsOuterArc P (φ '' {a, b, c, d}) (φ a) (φ b) Y ∧
        IsOuterArc P (φ '' {a, b, c, d}) (φ c) (φ d) Z ∧
        linkValue ρ τ L = partValue ρ τ P L *
          (τ (transport ρ φ b a * transport ρ Y 0 1) *
            τ (transport ρ φ d c * transport ρ Z 0 1))) ∨
    (∃ Y Z, IsOuterArc P (φ '' {a, b, c, d}) (φ b) (φ c) Y ∧
        IsOuterArc P (φ '' {a, b, c, d}) (φ d) (φ a) Z ∧
        linkValue ρ τ L = partValue ρ τ P L * τ (transport ρ φ a b * transport ρ Y 0 1 *
          transport ρ φ c d * transport ρ Z 0 1)) ∨
    ∃ Y Z, IsOuterArc P (φ '' {a, b, c, d}) (φ b) (φ d) Y ∧
        IsOuterArc P (φ '' {a, b, c, d}) (φ c) (φ a) Z ∧
        linkValue ρ τ L = partValue ρ τ P L * τ (transport ρ φ a b * transport ρ Y 0 1 *
          transport ρ φ d c * transport ρ Z 0 1) := by
  classical
  obtain ⟨i, hi⟩ := exists_component L ((nonempty_Icc.2 zero_le_one).image _)
    (isPreconnected_Icc.image _ (φ.comp α).continuous.continuousOn) h.image_left_subset
  obtain ⟨j, hj⟩ := exists_component L ((nonempty_Icc.2 zero_le_one).image _)
    (isPreconnected_Icc.image _ (φ.comp β).continuous.continuousOn) h.swap.image_left_subset
  have hmid : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have honly : ∀ k, k ≠ i → k ≠ j → range (L.curve k) ⊆ P := fun k hki hkj x hx => by
    by_contra hxP
    rcases h.mem_arcs (L.image_eq_iUnion ▸ mem_iUnion.2 ⟨k, hx⟩) hxP with hm | hm
    · exact (L.disjoint_range_curve hki).notMem_of_mem_left hx (hi hm)
    · exact (L.disjoint_range_curve hkj).notMem_of_mem_left hx (hj hm)
  have hfilter : ∀ k, ¬range (L.curve k) ⊆ P ↔ k = i ∨ k = j := fun k => by
    refine ⟨fun hk => ?_, fun hk hsub => ?_⟩
    · by_contra hne
      push Not at hne
      exact hk (honly k hne.1 hne.2)
    · rcases hk with rfl | rfl
      · exact h.notMem_outside (h.mapsTo_left hmid) (hsub (hi ⟨_, Ioo_subset_Icc_self hmid, rfl⟩))
      · exact h.notMem_outside (h.mapsTo_right hmid) (hsub (hj ⟨_, Ioo_subset_Icc_self hmid, rfl⟩))
  have hval : linkValue ρ τ L =
      partValue ρ τ P L * ∏ k ∈ {i, j}, loopValue ρ τ (curveMap L k) := by
    rw [linkValue, partValue, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun k => range (L.curve k) ⊆ P)]
    congr 2
    ext k
    simp [hfilter]
  rcases eq_or_ne i j with rfl | hij
  · -- both arcs lie on one component
    obtain ⟨γ, t, hγ, hrange, htr, ht, hγ1, hγt, hTα, -, hγα, hinj, hαt, hcover⟩ :=
      exists_cut (ρ := ρ) hτ h hi
    obtain ⟨m, n, hmn, hmn', hγm, hγn, hγβ, hTβ⟩ := hγ.exists_second (ρ := ρ) ht (φ.comp β)
      h.injOn_right (hrange ▸ hj) (hγα ▸ h.disjoint)
    rw [transport_comp, h.source_right, h.target_right] at hTβ
    simp only [ContinuousMap.comp_apply, h.source_right, h.target_right] at hγm hγn
    have hγimg : ∀ u, γ u ∈ L.image := fun u => by
      rw [L.image_eq_iUnion]; exact mem_iUnion.2 ⟨i, hrange ▸ mem_range_self u⟩
    have htP : γ t ∈ P := h.mem_outside_of_end (hγt ▸ mem_image_of_mem φ (by simp)) (hγimg t)
    have h1P : γ 1 ∈ P := h.mem_outside_of_end (hγ1 ▸ mem_image_of_mem φ (by simp)) (hγimg 1)
    have hT : ∀ u v : ℝ, transport ρ (γ.comp ⟨fun w => u + w * (v - u), by fun_prop⟩) 0 1 =
        transport ρ γ u v := fun u v => by simp [transport_comp]
    have hrest : IsClosed (P ∩ ⋃ k ∈ {k | k ≠ i}, range (L.curve k)) := h.isClosed.inter
      ((Set.toFinite _).isClosed_biUnion fun k _ => L.isClosed_range_curve k)
    have key : ∀ lo hi, t < lo → lo < hi → hi < 1 → γ '' Icc lo hi = φ.comp β '' Icc 0 1 →
        (∀ x, x = φ c ∨ x = φ d ↔ x = γ lo ∨ x = γ hi) →
        IsOuterArc P (φ '' {a, b, c, d}) (γ t) (γ lo)
            (γ.comp ⟨fun w => t + w * (lo - t), by fun_prop⟩) ∧
          IsOuterArc P (φ '' {a, b, c, d}) (γ hi) (γ 1)
            (γ.comp ⟨fun w => hi + w * (1 - hi), by fun_prop⟩) := by
      intro lo hi' htlo hlh hhi hseg hpair
      have hin : ∀ u ∈ Icc lo hi', u ∈ Icc t 1 := fun u hu =>
        ⟨htlo.le.trans hu.1, hu.2.trans hhi.le⟩
      have hβ : ∀ u ∈ Icc t 1, γ u ∈ φ.comp β '' Icc 0 1 → u ∈ Icc lo hi' := fun u hu hm => by
        obtain ⟨w, hw, e⟩ := hseg.symm ▸ hm
        exact hinj w (hin w hw) u hu e ▸ hw
      have hloI : lo ∈ Icc t 1 := hin lo ⟨le_rfl, hlh.le⟩
      have hhiI : hi' ∈ Icc t 1 := hin hi' ⟨hlh.le, le_rfl⟩
      have hpairP : ∀ u, u = lo ∨ u = hi' → γ u ∈ P := fun u hu => h.mem_outside_of_end (by
        rcases (hpair (γ u)).2 (hu.imp (congrArg γ) (congrArg γ)) with e | e <;> rw [e] <;>
          exact mem_image_of_mem φ (by simp)) (hγimg u)
      have hPiff : ∀ u ∈ Icc t 1, γ u ∈ P ↔ u ∈ Icc t lo ∨ u ∈ Icc hi' 1 := fun u hu => by
        refine ⟨fun hP' => ?_, fun hu' => ?_⟩
        · by_contra hne
          push Not at hne
          have hu1 : lo < u := not_le.1 fun hl => hne.1 ⟨hu.1, hl⟩
          have hu2 : u < hi' := not_le.1 fun hl => hne.2 ⟨hl, hu.2⟩
          obtain ⟨w, hw, e⟩ := hseg ▸ mem_image_of_mem γ (⟨hu1.le, hu2.le⟩ : u ∈ Icc lo hi')
          have hnot : ¬(γ u = φ c ∨ γ u = φ d) := fun he => by
            rcases (hpair (γ u)).1 he with he | he
            · exact hu1.ne' (hinj u hu lo hloI he)
            · exact hu2.ne (hinj u hu hi' hhiI he)
          rw [ContinuousMap.comp_apply] at e
          rcases eq_or_lt_of_le hw.1 with rfl | hw0
          · exact hnot (.inl (h.source_right ▸ e.symm))
          rcases eq_or_lt_of_le hw.2 with rfl | hw1
          · exact hnot (.inr (h.target_right ▸ e.symm))
          exact h.notMem_outside (h.mapsTo_right ⟨hw0, hw1⟩) (e ▸ hP')
        · by_contra hP'
          rcases h.mem_arcs (hγimg u) hP' with hm | hm
          · rcases hαt u hu hm with rfl | rfl
            · exact hP' htP
            · exact hP' h1P
          · have hmem := hβ u hu hm
            refine hP' (hpairP u ?_)
            rcases hu' with hu' | hu'
            · exact .inl (le_antisymm hu'.2 hmem.1)
            · exact .inr (le_antisymm hmem.2 hu'.1)
      have hA : uIcc t lo = Icc t lo := uIcc_of_le htlo.le
      have hB : uIcc hi' 1 = Icc hi' 1 := uIcc_of_le hhi.le
      have hseg' : Disjoint (γ '' uIcc t lo) (γ '' uIcc hi' 1) := by
        rw [hA, hB, Set.disjoint_left]
        rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
        have := hinj u ⟨hu.1, by linarith [hu.2]⟩ v ⟨by linarith [hv.1], hv.2⟩ e.symm
        linarith [hu.2, hv.1]
      have hclosed : ∀ u v : ℝ, IsClosed (γ '' uIcc u v) := fun u v =>
        (isCompact_uIcc.image γ.continuous).isClosed
      have hendsIn : ∀ u ∈ Icc t 1, γ u ∈ φ '' {a, b, c, d} →
          u = t ∨ u = 1 ∨ u = lo ∨ u = hi' := by
        rintro u hu ⟨x, hx, e⟩
        simp only [mem_insert_iff, mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact .inr (.inl (hinj u hu 1 ⟨ht.2.le, le_rfl⟩ (e.symm.trans hγ1.symm)))
        · exact .inl (hinj u hu t ⟨le_rfl, ht.2.le⟩ (e.symm.trans hγt.symm))
        · rcases (hpair _).1 (.inl e.symm) with he | he
          · exact .inr (.inr (.inl (hinj u hu lo hloI he)))
          · exact .inr (.inr (.inr (hinj u hu hi' hhiI he)))
        · rcases (hpair _).1 (.inr e.symm) with he | he
          · exact .inr (.inr (.inl (hinj u hu lo hloI he)))
          · exact .inr (.inr (.inr (hinj u hu hi' hhiI he)))
      constructor
      · refine hγ.isOuterArc (Z := (P ∩ ⋃ k ∈ {k | k ≠ i}, range (L.curve k)) ∪ γ '' uIcc hi' 1)
          htlo.ne ?_ ?_ ?_
          (hrest.union (hclosed _ _)) ((disjoint_rest hrange _).union_right hseg') ?_
        · rw [max_eq_right htlo.le, min_eq_left htlo.le]; linarith [ht.1]
        · rw [hA]; rintro _ ⟨u, hu, rfl⟩
          exact (hPiff u ⟨hu.1, by linarith [hu.2]⟩).2 (.inl hu)
        · intro x hx
          rcases hcover x hx with hr | ⟨u, hu, rfl⟩
          · exact .inr (.inl hr)
          rcases (hPiff u hu).1 hx with hr | hr
          · exact .inl (hA ▸ mem_image_of_mem γ hr)
          · exact .inr (.inr (hB ▸ mem_image_of_mem γ hr))
        · rw [hA]; rintro _ ⟨hx, u, hu, rfl⟩
          rcases hendsIn u ⟨hu.1, by linarith [hu.2]⟩ hx with rfl | rfl | rfl | rfl
          · exact .inl rfl
          · linarith [hu.2]
          · exact .inr rfl
          · linarith [hu.2]
      · refine hγ.isOuterArc (Z := (P ∩ ⋃ k ∈ {k | k ≠ i}, range (L.curve k)) ∪ γ '' uIcc t lo)
          hhi.ne ?_ ?_ ?_
          (hrest.union (hclosed _ _)) ((disjoint_rest hrange _).union_right hseg'.symm) ?_
        · rw [max_eq_right hhi.le, min_eq_left hhi.le]; linarith [ht.1]
        · rw [hB]; rintro _ ⟨u, hu, rfl⟩
          exact (hPiff u ⟨by linarith [hu.1], hu.2⟩).2 (.inr hu)
        · intro x hx
          rcases hcover x hx with hr | ⟨u, hu, rfl⟩
          · exact .inr (.inl hr)
          rcases (hPiff u hu).1 hx with hr | hr
          · exact .inr (.inr (hA ▸ mem_image_of_mem γ hr))
          · exact .inl (hB ▸ mem_image_of_mem γ hr)
        · rw [hB]; rintro _ ⟨hx, u, hu, rfl⟩
          rcases hendsIn u ⟨by linarith [hu.1], hu.2⟩ hx with rfl | rfl | rfl | rfl
          · linarith [hu.1]
          · exact .inr rfl
          · linarith [hu.1]
          · exact .inl rfl
    have hval' : linkValue ρ τ L = partValue ρ τ P L * τ (transport ρ γ 0 1) := by
      rw [hval, Finset.pair_eq_singleton, Finset.prod_singleton, ← htr]
      rfl
    have hm' := hmn' left_mem_uIcc
    have hn' := hmn' right_mem_uIcc
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · obtain ⟨hY, hZ⟩ := key m n hm'.1 hlt hn'.2 (uIcc_of_le hlt.le ▸ hγβ)
        fun x => by rw [hγm, hγn]
      rw [hγt, hγm] at hY
      rw [hγn, hγ1] at hZ
      refine .inr (.inl ⟨_, _, hY, hZ, ?_⟩)
      rw [hval', hT, hT, ← hTα, ← hTβ]
      simp only [transport_mul]
    · obtain ⟨hY, hZ⟩ := key n m hn'.1 hgt hm'.2 (uIcc_of_ge hgt.le ▸ hγβ)
        fun x => by rw [hγm, hγn, or_comm]
      rw [hγt, hγn] at hY
      rw [hγm, hγ1] at hZ
      refine .inr (.inr ⟨_, _, hY, hZ, ?_⟩)
      rw [hval', hT, hT, ← transport_inv φ c d, ← hTα, ← hTβ, transport_inv γ m n]
      simp only [transport_mul]
  · -- the arcs lie on two components
    have hd := L.disjoint_range_curve hij
    obtain ⟨Y, hY, htY, -⟩ := exists_outer_of_disjoint (ρ := ρ) hτ h hi (hd.symm.mono_left hj)
    obtain ⟨Z, hZ, htZ, -⟩ := exists_outer_of_disjoint (ρ := ρ) hτ h.swap hj (hd.mono_left hi)
    have hset : ({c, d, a, b} : Set X) = {a, b, c, d} := by
      ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    rw [hset] at hZ
    exact .inl ⟨Y, Z, hY, hZ, by rw [hval, Finset.prod_pair hij, htY, htZ]⟩

/-- The three ways for the negated traces. -/
theorem cases {R : Type*} [CommRing R] {ρ : FundamentalGroup M x₀ →* SL(2, R)}
    (h : IsTwoArcLink φ U P L a b c d α β) :
    (∃ Y Z, IsOuterArc P (φ '' {a, b, c, d}) (φ a) (φ b) Y ∧
        IsOuterArc P (φ '' {a, b, c, d}) (φ c) (φ d) Z ∧
        linkTrace ρ L = partTrace ρ P L *
          (slTrace (transport ρ φ b a * transport ρ Y 0 1) *
            slTrace (transport ρ φ d c * transport ρ Z 0 1))) ∨
    (∃ Y Z, IsOuterArc P (φ '' {a, b, c, d}) (φ b) (φ c) Y ∧
        IsOuterArc P (φ '' {a, b, c, d}) (φ d) (φ a) Z ∧
        linkTrace ρ L = partTrace ρ P L * -slTrace (transport ρ φ a b * transport ρ Y 0 1 *
          transport ρ φ c d * transport ρ Z 0 1)) ∨
    ∃ Y Z, IsOuterArc P (φ '' {a, b, c, d}) (φ b) (φ d) Y ∧
        IsOuterArc P (φ '' {a, b, c, d}) (φ c) (φ a) Z ∧
        linkTrace ρ L = partTrace ρ P L * -slTrace (transport ρ φ a b * transport ρ Y 0 1 *
          transport ρ φ d c * transport ρ Z 0 1) := by
  simpa only [neg_mul_neg, linkValue_neg_slTrace, partValue_neg_slTrace] using
    cases_value (ρ := ρ) isLoopInvariant_neg_slTrace h

end IsTwoArcLink

end Canon.Skein
