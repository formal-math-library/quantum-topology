import Canon.CobordismProgram.Submanifolds.Proofs.Pullback

/-!
# Members made of several sheets over a member

Let a linear map `R` fix the points of the members of a family.  A finite collection of sheets,
each a map into the kernel of `R` smooth along fibres on an open domain, moves the points in the
domains to the sums with their images.  When the sheets are disjoint and escape at the ends of
their domains, the result is a family, with the values carried by the derivatives of the moves.

## Main definitions

* `StableMappingClass.PositiveBoundary.sheetsMember`: the member made of sheets over a member.
* `StableMappingClass.PositiveBoundary.IsSheets`: disjoint escaping sheets over a family.

## Main results

* `StableMappingClass.PositiveBoundary.IsSheets.isFamily`
-/

open Set Filter Canon.Bordism CobordismProgram.Submanifolds
open scoped Topology ContDiff

noncomputable section

namespace StableMappingClass.PositiveBoundary

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : FieldKind E} {ι : Type*}

open Classical in
/-- The member made of the sheets `φ i` on the domains `U i` over a member. -/
def sheetsMember (R : E →L[ℝ] E) (φ : ι → E → E) (U : ι → Set E) (μ : Member D) : Member D :=
  fun p => if h : ∃ i, R p ∈ U i ∧ p = R p + φ i (R p) then
    (μ (R p)).map (D.map (ContinuousLinearMap.id ℝ E + (fderiv ℝ (φ h.choose) (R p)).comp R))
  else none

variable {R : E →L[ℝ] E} {φ : ι → E → E} {U : ι → Set E} {μ : Member D} {p : E}

/-- The points of a member made of sheets. -/
theorem mem_carrier_sheetsMember : p ∈ carrier (sheetsMember R φ U μ) ↔
    R p ∈ carrier μ ∧ ∃ i, R p ∈ U i ∧ p = R p + φ i (R p) := by
  by_cases h : ∃ i, R p ∈ U i ∧ p = R p + φ i (R p)
  · simp [carrier, sheetsMember, h]
  · simp [carrier, sheetsMember, h]

/-- The value of a member made of sheets, on the only sheet through a point. -/
theorem sheetsMember_apply {i : ι} (hi : R p ∈ U i) (hp : p = R p + φ i (R p))
    (huniq : R p ∈ carrier μ → ∀ j, R p ∈ U j → φ j (R p) = φ i (R p) → j = i) :
    sheetsMember R φ U μ p =
      (μ (R p)).map (D.map (ContinuousLinearMap.id ℝ E + (fderiv ℝ (φ i) (R p)).comp R)) := by
  have h : ∃ j, R p ∈ U j ∧ p = R p + φ j (R p) := ⟨i, hi, hp⟩
  rw [sheetsMember, dif_pos h]
  by_cases hμ : R p ∈ carrier μ
  · rw [huniq hμ _ h.choose_spec.1 (add_left_cancel (h.choose_spec.2.symm.trans hp))]
  · rw [eq_none_of_notMem hμ]
    rfl

variable {P : Type*} [TopologicalSpace P]

/-- The sheets over a family, disjoint and escaping at the ends of their domains. -/
structure IsSheets (v : P → Member D) (R : E →L[ℝ] E) (φ : ι → E × P → E)
    (U : ι → Set (E × P)) : Prop where
  /-- The linear map fixes the members. -/
  map_eq_self : ∀ s, ∀ e ∈ carrier (v s), R e = e
  /-- The domains are open. -/
  isOpen : ∀ i, IsOpen (U i)
  /-- The sheets are smooth along fibres. -/
  isSmooth : ∀ i, IsSmoothAlongFibres (φ i) (U i)
  /-- The sheets move along the kernel. -/
  map_eq_zero : ∀ i, ∀ q ∈ U i, R (φ i q) = 0
  /-- At the ends of their domains the sheets escape. -/
  escape : ∀ i, ∀ q ∈ familyGraph v, q ∉ U i →
    Tendsto (fun q' => ‖φ i q'‖) (𝓝[familyGraph v ∩ U i] q) atTop
  /-- Different sheets are disjoint over the members. -/
  disjoint : ∀ i j, ∀ q ∈ familyGraph v, q ∈ U i → q ∈ U j → φ i q = φ j q → i = j

/-- The family of members made of sheets over a family. -/
abbrev sheetsFamily (v : P → Member D) (R : E →L[ℝ] E) (φ : ι → E × P → E)
    (U : ι → Set (E × P)) (s : P) : Member D :=
  sheetsMember R (fun i e => φ i (e, s)) (fun i => {e | (e, s) ∈ U i}) (v s)

variable [FiniteDimensional ℝ E] {d : ℕ} [Finite ι] {v : P → Member D}
  {ψ : ι → E × P → E} {V : ι → Set (E × P)}

/-- The graph of one sheet. -/
def sheetGraph (v : P → Member D) (R : E →L[ℝ] E) (ψ : ι → E × P → E) (V : ι → Set (E × P))
    (i : ι) : Set (E × P) :=
  {q | (R q.1, q.2) ∈ familyGraph v ∩ V i ∧ q.1 = R q.1 + ψ i (R q.1, q.2)}

omit [TopologicalSpace P] [FiniteDimensional ℝ E] [Finite ι] in
/-- The graph of the members made of sheets is the union of those of the sheets. -/
theorem familyGraph_sheetsFamily :
    familyGraph (sheetsFamily v R ψ V) = ⋃ i, sheetGraph v R ψ V i := by
  ext q
  rw [mem_iUnion]
  exact mem_carrier_sheetsMember.trans
    ⟨fun ⟨h, i, hi, he⟩ => ⟨i, ⟨h, hi⟩, he⟩, fun ⟨i, ⟨h, hi⟩, he⟩ => ⟨h, i, hi, he⟩⟩

namespace IsSheets

variable (h : IsSheets v R ψ V) (hv : IsFamily D d univ v)
include h hv

omit [Finite ι] in
/-- The graph of each sheet is closed. -/
theorem isClosed_sheetGraph (i : ι) : IsClosed (sheetGraph v R ψ V i) := by
  have hR : Continuous fun q : E × P => (R q.1, q.2) :=
    (R.continuous.comp continuous_fst).prodMk continuous_snd
  refine isClosed_of_closure_subset fun q hq => ?_
  have hmem : (R q.1, q.2) ∈ familyGraph v :=
    hv.isClosed _ (map_mem_closure (f := fun x : E × P => (R x.1, x.2)) hR hq
      fun x (hx : x ∈ sheetGraph v R ψ V i) => hx.1.1) trivial
  have : (𝓝[sheetGraph v R ψ V i] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hq
  have hto : Tendsto (fun x : E × P => (R x.1, x.2)) (𝓝[sheetGraph v R ψ V i] q)
      (𝓝[familyGraph v ∩ V i] (R q.1, q.2)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hR.tendsto q).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun x hx => hx.1⟩
  have hdiff : Tendsto (fun x : E × P => x.1 - R x.1) (𝓝[sheetGraph v R ψ V i] q)
      (𝓝 (q.1 - R q.1)) :=
    ((continuous_fst.sub (R.continuous.comp continuous_fst)).tendsto q).mono_left
      nhdsWithin_le_nhds
  have heq : ∀ᶠ x in 𝓝[sheetGraph v R ψ V i] q, x.1 - R x.1 = ψ i (R x.1, x.2) :=
    eventually_nhdsWithin_of_forall fun x hx => sub_eq_iff_eq_add'.2 hx.2
  by_cases hqV : (R q.1, q.2) ∈ V i
  · refine ⟨⟨hmem, hqV⟩, sub_eq_iff_eq_add'.1 (tendsto_nhds_unique hdiff ?_)⟩
    refine Tendsto.congr' (EventuallyEq.symm heq) ?_
    exact (((h.isSmooth i).continuousOn.continuousAt ((h.isOpen i).mem_nhds hqV)).tendsto).comp
      (hto.mono_right nhdsWithin_le_nhds)
  · exact absurd (((h.escape i _ hmem hqV).comp hto).congr'
      (heq.mono fun x hx => show ‖ψ i (R x.1, x.2)‖ = ‖x.1 - R x.1‖ by rw [hx]))
        (not_tendsto_atTop_of_tendsto_nhds hdiff.norm)

omit hv [FiniteDimensional ℝ E] [Finite ι] in
/-- A point lies on one sheet only. -/
theorem eq_of_mem_sheetGraph {i j : ι} {q : E × P} (hi : q ∈ sheetGraph v R ψ V i)
    (hj : q ∈ sheetGraph v R ψ V j) : i = j :=
  h.disjoint i j _ hi.1.1 hi.1.2 hj.1.2 (add_left_cancel (hi.2.symm.trans hj.2))

omit hv [FiniteDimensional ℝ E] [Finite ι] in
/-- Where a sheet is defined, taking its move back is smooth along fibres, with inverse derivative
that of the move. -/
theorem moveBack_spec (i : ι) {W : Set (E × P)} (hW : IsOpen W)
    (hWV : ∀ q ∈ W, (R q.1, q.2) ∈ V i) :
    IsSmoothAlongFibres (fun q : E × P => q.1 - ψ i (R q.1, q.2)) W ∧ ∀ q ∈ W,
      Function.Bijective (fibreDeriv (fun q : E × P => q.1 - ψ i (R q.1, q.2)) q) ∧
        (fibreDeriv (fun q : E × P => q.1 - ψ i (R q.1, q.2)) q).inverse =
          ContinuousLinearMap.id ℝ E + (fibreDeriv (ψ i) (R q.1, q.2)).comp R := by
  set g : E × P → E := fun q => q.1 - ψ i (R q.1, q.2)
  have hsm : IsSmoothAlongFibres (fun q : E × P => ψ i (R q.1, q.2)) W :=
    (h.isSmooth i).comp ((IsSmoothAlongFibres.of_contDiff R.contDiff).mono fun _ _ => trivial)
      hW (h.isOpen i) hWV
  have hg : IsSmoothAlongFibres g W := by
    have h' := ((IsSmoothAlongFibres.of_contDiff (P := P) (g := fun e : E => e)
      contDiff_id).mono (V := W) fun _ _ => trivial).add
        (hsm.comp_left (-ContinuousLinearMap.id ℝ E))
    refine h'.congr hW fun q _ => ?_
    simp [g, sub_eq_add_neg]
  refine ⟨hg, fun q hq => ?_⟩
  set L : E →L[ℝ] E := (fibreDeriv (ψ i) (R q.1, q.2)).comp R
  have hd : fibreDeriv g q = ContinuousLinearMap.id ℝ E - L := by
    refine HasFDerivAt.fderiv ?_
    exact (hasFDerivAt_id q.1).sub
      (HasFDerivAt.comp (g := fun e => ψ i (e, q.2)) q.1 ((h.isSmooth i).hasFDerivAt (hWV q hq))
        R.hasFDerivAt)
  have hRd : R.comp (fibreDeriv (ψ i) (R q.1, q.2)) = 0 := by
    refine ((R.hasFDerivAt.comp (R q.1) ((h.isSmooth i).hasFDerivAt (hWV q hq))).unique
      ((hasFDerivAt_const (0 : E) (R q.1)).congr_of_eventuallyEq ?_))
    filter_upwards [((h.isOpen i).preimage (Continuous.prodMk_left q.2)).mem_nhds (hWV q hq)]
      with x hx
    exact h.map_eq_zero i (x, q.2) hx
  have hLL : ∀ x, L (L x) = 0 := fun x => by
    have hz : R (fibreDeriv (ψ i) (R q.1, q.2) (R x)) = 0 :=
      congrFun (congrArg DFunLike.coe hRd) (R x)
    simp [L, hz]
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.id ℝ E - L) (ContinuousLinearMap.id ℝ E + L)
    (fun x => by simp [hLL]) (fun x => by simp [hLL])
  rw [hd, show ContinuousLinearMap.id ℝ E - L = (e : E →L[ℝ] E) from rfl,
    ContinuousLinearMap.inverse_equiv]
  exact ⟨e.bijective, rfl⟩

/-- **Members made of sheets form a family.** -/
theorem isFamily : IsFamily D d univ (sheetsFamily v R ψ V) := by
  classical
  have hR : Continuous fun q : E × P => (R q.1, q.2) :=
    (R.continuous.comp continuous_fst).prodMk continuous_snd
  have hclosed := h.isClosed_sheetGraph hv
  refine IsFamily.of_isFamilyOn (fun _ => subset_univ _) fun e _ s => ?_
  by_cases hes : ∃ i, (e, s) ∈ sheetGraph v R ψ V i
  swap
  · have hopen : IsOpen (⋃ i, sheetGraph v R ψ V i)ᶜ :=
      (isClosed_iUnion_of_finite hclosed).isOpen_compl
    refine ⟨(⋃ i, sheetGraph v R ψ V i)ᶜ, hopen, by simpa using hes, ?_⟩
    refine ((IsFamily.empty (D := D) (d := d) (U := univ) (P := P)).isFamilyOn
      hopen fun _ _ => ⟨trivial, trivial⟩).congr hopen subset_rfl fun q hq => ?_
    exact eq_none_of_notMem fun hmem =>
      hq (familyGraph_sheetsFamily (v := v) ▸
          (show q ∈ familyGraph (sheetsFamily v R ψ V) from hmem))
  obtain ⟨i, hi⟩ := hes
  set W : Set (E × P) :=
    (fun q : E × P => (R q.1, q.2)) ⁻¹' V i ∩ (⋃ j ∈ ({i}ᶜ : Set ι), sheetGraph v R ψ V j)ᶜ
  have hW : IsOpen W := ((h.isOpen i).preimage hR).inter
    ((toFinite _).isClosed_biUnion fun j _ => hclosed j).isOpen_compl
  refine ⟨W, hW, ⟨hi.1.2, ?_⟩, ?_⟩
  · simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun j hj hej => hj (h.eq_of_mem_sheetGraph hej hi)
  -- on this open set it is the pullback along the inverse of the move
  set g : E × P → E := fun q => q.1 - ψ i (R q.1, q.2)
  obtain ⟨hg, hgd⟩ : IsSmoothAlongFibres g W ∧ ∀ q ∈ W, Function.Bijective (fibreDeriv g q) ∧
      (fibreDeriv g q).inverse =
        ContinuousLinearMap.id ℝ E + (fibreDeriv (ψ i) (R q.1, q.2)).comp R :=
    h.moveBack_spec i hW fun q hq => hq.1
  refine (hv.isFamilyOn isOpen_univ fun _ _ => ⟨trivial, trivial⟩).pullback isOpen_univ hW
    continuous_id hg (fun q hq => (hgd q hq).1) (mapsTo_univ _ _) fun q hq => ?_
  rw [pullValue, (hgd q hq).2]
  by_cases hpt : R q.1 ∈ carrier (v q.2) ∧ q.1 = R q.1 + ψ i (R q.1, q.2)
  · have hgq : g q = R q.1 := sub_eq_iff_eq_add.2 hpt.2
    rw [id, hgq]
    refine (sheetsMember_apply (φ := fun j e => ψ j (e, q.2)) (i := i) hq.1 hpt.2
      fun hc j hj hji => h.disjoint j i (R q.1, q.2) hc hj hq.1 hji).trans ?_
    rfl
  · have h₁ : q.1 ∉ carrier (sheetsFamily v R ψ V q.2) := fun hmem => by
      obtain ⟨hc, j, hj, hje⟩ := mem_carrier_sheetsMember.1 hmem
      by_cases hji : j = i
      · exact hpt ⟨hc, hji ▸ hje⟩
      · exact hq.2 (mem_biUnion (show j ∈ ({i}ᶜ : Set ι) from hji)
          (show q ∈ sheetGraph v R ψ V j from ⟨⟨hc, hj⟩, hje⟩))
    have h₂ : g q ∉ carrier (v q.2) := fun hmem => hpt <| by
      have hRg : R (g q) = R q.1 := by simp [g, h.map_eq_zero i _ hq.1]
      have hgR : g q = R q.1 := (h.map_eq_self q.2 _ hmem).symm.trans hRg
      exact ⟨hgR ▸ hmem, eq_add_of_sub_eq hgR⟩
    rw [eq_none_of_notMem h₁, id, eq_none_of_notMem h₂]
    rfl

end IsSheets

end StableMappingClass.PositiveBoundary
