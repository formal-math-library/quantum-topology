import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedDiffeomorph
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.EmptyParts
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.Beside

/-!
# A test followed by a state

A cobordism into the empty surface followed by one out of it is the two side by side. Its collars
are adapted when the incoming one of the first and the outgoing one of the second are.

## Main definitions

* `Canon.DecoratedCobordism.sumThroughEmpty`

## Main results

* `Canon.DecoratedCobordism.isComposite_sumThroughEmpty`
* `Canon.DecoratedCobordism.exists_class_sumThroughEmpty`
* `Canon.DecoratedCobordism.HasAdaptedCollar.sumThroughEmpty`,
  `Canon.DecoratedCobordism.HasAdaptedInCollar.sumThroughEmpty`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r}

instance : IsEmpty (DecoratedSurface.empty r).surface.carrier :=
  inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)

/-- A cobordism into the empty surface and one out of it side by side, from the source of the
first to the target of the second. -/
@[reducible]
def sumThroughEmpty (M : DecoratedCobordism S (empty r)) (N : DecoratedCobordism (empty r) T) :
    DecoratedCobordism S T :=
  ((M.disjointSum N).relabelIn (Relabelling.sumEmpty S (empty r)).symm).relabel
    (Relabelling.ofEmptyLeft (empty r) T).symm

variable (M : DecoratedCobordism S (empty r)) (N : DecoratedCobordism (empty r) T)

/-- The base points are those of the two parts. -/
lemma sumThroughEmpty_basePoints : (M.sumThroughEmpty N).basePoints = M.sumBase N :=
  (postcomp_basePoints _ (Relabelling.ofEmptyLeft (empty r) T).symm).trans
    (precomp_basePoints (M.disjointSum N).bordism (Relabelling.sumEmpty S (empty r)).symm)

/-- The two side by side are the first followed by the second. -/
theorem isComposite_sumThroughEmpty : IsComposite M N (M.sumThroughEmpty N) := by
  refine ⟨M, N, _, isDiffeomorphic_refl _, isDiffeomorphic_refl _, isDiffeomorphic_refl _, ?_,
    Sum.inl, Sum.inr,
    ⟨ContMDiff.inl, Sum.inl_injective, fun x ↦ ?_,
      M.bordism.orientation.isOrientationPreserving_inl N.bordism.orientation⟩,
    ⟨ContMDiff.inr, Sum.inr_injective, fun x ↦ ?_,
      M.bordism.orientation.isOrientationPreserving_inr N.bordism.orientation⟩,
    range_inl_union_range_inr, ?_, isEmptyElim, fun _ ↦ rfl, fun _ ↦ rfl,
    M.graph.image_disjointSum N.graph, M.graph.couponsAlong_disjointSum N.graph,
    M.graph.strandsAlong_disjointSum N.graph,
    RelativeCohomologyOne.map (ContinuousMap.id _) (fun p hp ↦ ?_) (M.sumThroughEmpty N).omega,
    ⟨M.complementInl N, fun p hp ↦ ?_, fun _ ↦ rfl, ?_⟩,
    ⟨M.complementInr N, fun p hp ↦ ?_, fun _ ↦ rfl, ?_⟩, ?_⟩
  · show M.weight + N.weight = _
    rw [Subsingleton.elim (M.bordism.pushLagrangian S.lagrangian) (empty r).lagrangian,
      maslovIndex_self (ClosedOrientedManifold.cupForm_isAlt _), sub_zero]
  · show Injective (differential (collarModel 2) (collarModel 2)
      (Sum.inl : M.Carrier → M.Carrier ⊕ N.Carrier) x)
    erw [differential_inl]
    exact injective_id
  · show Injective (differential (collarModel 2) (collarModel 2)
      (Sum.inr : N.Carrier → M.Carrier ⊕ N.Carrier) x)
    erw [differential_inr]
    exact injective_id
  · refine (range_inl_inter_range_inr (α := M.Carrier) (β := N.Carrier)).trans ?_
    rw [show M.bordism.outBoundary = ∅ from range_eq_empty _]
    exact (image_empty _).symm
  · rcases hp with hp | ⟨_, ⟨x, -, -⟩, -⟩
    exacts [hp, isEmptyElim x]
  · exact Or.inl ((M.sumThroughEmpty_basePoints N).superset ((M.inl_mem_sumBase N).2 hp))
  · refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans
      ((RelativeCohomologyOne.map_map _ _ _ _ _).trans
        ((RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_))
    exact M.map_complementInl_sumClass N
  · exact Or.inl ((M.sumThroughEmpty_basePoints N).superset ((M.inr_mem_sumBase N).2 hp))
  · refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans
      ((RelativeCohomologyOne.map_map _ _ _ _ _).trans
        ((RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_))
    exact M.map_complementInr_sumClass N
  · exact (RelativeCohomologyOne.map_map _ _ _ _ _).trans (RelativeCohomologyOne.map_id _)

/-- Comparisons with the class of a cobordism off a set in each of the two give one off the two
sets in the two side by side. -/
theorem exists_class_sumThroughEmpty {C : DecoratedCobordism S T} {e₁ : M.Carrier → C.Carrier}
    {e₂ : N.Carrier → C.Carrier} {K₁ : Set M.Carrier} {K₂ : Set N.Carrier}
    {K : Set (M.Carrier ⊕ N.Carrier)} (hK : K = Sum.inl '' K₁ ∪ Sum.inr '' K₂)
    (h₁ : ∃ (f : C(↥(M.graph.image ∪ K₁)ᶜ, C.Complement))
      (hf : MapsTo f (Subtype.val ⁻¹' M.basePoints) (Subtype.val ⁻¹' C.basePoints))
      (j : C(↥(M.graph.image ∪ K₁)ᶜ, M.Complement))
      (hj : MapsTo j (Subtype.val ⁻¹' M.basePoints) (Subtype.val ⁻¹' M.basePoints)),
      (∀ p, (f p : C.Carrier) = e₁ p.1) ∧ (∀ p, (j p : M.Carrier) = p.1) ∧
        RelativeCohomologyOne.map f hf C.omega = RelativeCohomologyOne.map j hj M.omega)
    (h₂ : ∃ (f : C(↥(N.graph.image ∪ K₂)ᶜ, C.Complement))
      (hf : MapsTo f (Subtype.val ⁻¹' N.basePoints) (Subtype.val ⁻¹' C.basePoints))
      (j : C(↥(N.graph.image ∪ K₂)ᶜ, N.Complement))
      (hj : MapsTo j (Subtype.val ⁻¹' N.basePoints) (Subtype.val ⁻¹' N.basePoints)),
      (∀ p, (f p : C.Carrier) = e₂ p.1) ∧ (∀ p, (j p : N.Carrier) = p.1) ∧
        RelativeCohomologyOne.map f hf C.omega = RelativeCohomologyOne.map j hj N.omega) :
    ∃ (f : C(↥((M.sumThroughEmpty N).graph.image ∪ K)ᶜ, C.Complement))
      (hf : MapsTo f (Subtype.val ⁻¹' (M.sumThroughEmpty N).basePoints)
        (Subtype.val ⁻¹' C.basePoints))
      (j : C(↥((M.sumThroughEmpty N).graph.image ∪ K)ᶜ, (M.sumThroughEmpty N).Complement))
      (hj : MapsTo j (Subtype.val ⁻¹' (M.sumThroughEmpty N).basePoints)
        (Subtype.val ⁻¹' (M.sumThroughEmpty N).basePoints)),
      (∀ p, (f p : C.Carrier) = Sum.elim e₁ e₂ p.1) ∧
        (∀ p, (j p : (M.sumThroughEmpty N).Carrier) = p.1) ∧
        RelativeCohomologyOne.map f hf C.omega =
          RelativeCohomologyOne.map j hj (M.sumThroughEmpty N).omega := by
  subst hK
  obtain ⟨f₁, hf₁, j₁, hj₁, hfe₁, hje₁, hω₁⟩ := h₁
  obtain ⟨f₂, hf₂, j₂, hj₂, hfe₂, hje₂, hω₂⟩ := h₂
  let G : Set (M.Carrier ⊕ N.Carrier) :=
    ((M.sumGraph N).image ∪ (Sum.inl '' K₁ ∪ Sum.inr '' K₂))ᶜ
  have himg : ∀ p, p ∈ G ↔ Sum.elim (· ∈ (M.graph.image ∪ K₁)ᶜ) (· ∈ (N.graph.image ∪ K₂)ᶜ) p :=
    fun p ↦ by
      show p ∈ ((M.graph.disjointSum N.graph).image ∪ _)ᶜ ↔ _
      rw [M.graph.image_disjointSum]
      rcases p with y | q <;> simp
  let i₁ : C(↥(M.graph.image ∪ K₁)ᶜ, ↥G) :=
    ⟨fun y ↦ ⟨Sum.inl y.1, (himg _).2 y.2⟩,
      (continuous_inl.comp continuous_subtype_val).subtype_mk _⟩
  let i₂ : C(↥(N.graph.image ∪ K₂)ᶜ, ↥G) :=
    ⟨fun y ↦ ⟨Sum.inr y.1, (himg _).2 y.2⟩,
      (continuous_inr.comp continuous_subtype_val).subtype_mk _⟩
  let split : ↥G → ↥(M.graph.image ∪ K₁)ᶜ ⊕ ↥(N.graph.image ∪ K₂)ᶜ := fun p ↦
    match p with
    | ⟨Sum.inl y, hy⟩ => Sum.inl ⟨y, (himg _).1 hy⟩
    | ⟨Sum.inr q, hq⟩ => Sum.inr ⟨q, (himg _).1 hq⟩
  have hsplit : Continuous split := continuous_def.2 fun U hU ↦ by
    obtain ⟨V, hV, hV₁⟩ := isOpen_induced_iff.1 (isOpen_sum_iff.1 hU).1
    obtain ⟨V', hV', hV₂⟩ := isOpen_induced_iff.1 (isOpen_sum_iff.1 hU).2
    refine isOpen_induced_iff.2 ⟨Sum.inl '' V ∪ Sum.inr '' V',
      (isOpenMap_inl V hV).union (isOpenMap_inr V' hV'), Set.ext ?_⟩
    rintro ⟨y | q, h⟩
    · refine Iff.trans ?_ (Set.ext_iff.1 hV₁ ⟨y, (himg _).1 h⟩)
      simp
    · refine Iff.trans ?_ (Set.ext_iff.1 hV₂ ⟨q, (himg _).1 h⟩)
      simp
  let F : C(↥G, C.Complement) :=
    ⟨fun p ↦ Sum.elim f₁ f₂ (split p), (f₁.continuous.sumElim f₂.continuous).comp hsplit⟩
  let J : C(↥G, ↥(M.sumGraph N).imageᶜ) :=
    ⟨fun p ↦ ⟨p.1, fun hp ↦ p.2 (Or.inl hp)⟩, continuous_subtype_val.subtype_mk _⟩
  have hbase : ∀ {p : M.Carrier ⊕ N.Carrier},
      p ∈ (M.sumThroughEmpty N).basePoints ↔ p ∈ M.sumBase N :=
    fun {p} ↦ Set.ext_iff.1 (M.sumThroughEmpty_basePoints N) p
  have hF : MapsTo F (Subtype.val ⁻¹' (M.sumThroughEmpty N).basePoints)
      (Subtype.val ⁻¹' C.basePoints) := by
    rintro ⟨y | q, hp⟩ hb
    · exact hf₁ ((M.inl_mem_sumBase N).1 (hbase.1 hb))
    · exact hf₂ ((M.inr_mem_sumBase N).1 (hbase.1 hb))
  refine ⟨F, hF, J, fun _ hb ↦ hb, ?_, fun _ ↦ rfl, ?_⟩
  · rintro ⟨y | q, hp⟩
    exacts [hfe₁ _, hfe₂ _]
  refine RelativeCohomologyOne.eq_of_restrict_parts
    i₁ (s := Subtype.val ⁻¹' M.basePoints) (fun y hy ↦ hbase.2 ((M.inl_mem_sumBase N).2 hy))
    i₂ (t := Subtype.val ⁻¹' N.basePoints) (fun q hq ↦ hbase.2 ((M.inr_mem_sumBase N).2 hq))
    ⟨split, hsplit⟩ ?_ ?_ ?_ ?_
  · rintro ⟨y | q, hp⟩ hb
    exacts [(M.inl_mem_sumBase N).1 (hbase.1 hb), (M.inr_mem_sumBase N).1 (hbase.1 hb)]
  · rintro ⟨y | q, hp⟩ <;> rfl
  · refine ((RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_).trans
      (RelativeCohomologyOne.map_map _ _ _ _ _).symm
    refine ((RelativeCohomologyOne.map_congr (g := f₁) rfl _ _ _).trans hω₁).trans ?_
    refine ((congrArg _ (M.map_complementInl_sumClass N)).symm.trans
      (RelativeCohomologyOne.map_map j₁ hj₁ (M.complementInl N) _ _)).trans ?_
    refine Eq.trans ?_ (RelativeCohomologyOne.map_map _ _ _ _ _).symm
    refine Eq.trans ?_ (RelativeCohomologyOne.map_map _ _ _ _ _).symm
    exact RelativeCohomologyOne.map_congr (ContinuousMap.ext fun q ↦
      Subtype.ext (congrArg Sum.inl (hje₁ q))) _ _ _
  · refine ((RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_).trans
      (RelativeCohomologyOne.map_map _ _ _ _ _).symm
    refine ((RelativeCohomologyOne.map_congr (g := f₂) rfl _ _ _).trans hω₂).trans ?_
    refine ((congrArg _ (M.map_complementInr_sumClass N)).symm.trans
      (RelativeCohomologyOne.map_map j₂ hj₂ (M.complementInr N) _ _)).trans ?_
    refine Eq.trans ?_ (RelativeCohomologyOne.map_map _ _ _ _ _).symm
    refine Eq.trans ?_ (RelativeCohomologyOne.map_map _ _ _ _ _).symm
    exact RelativeCohomologyOne.map_congr (ContinuousMap.ext fun q ↦
      Subtype.ext (congrArg Sum.inr (hje₂ q))) _ _ _

variable {M N}

/-- A collar of an empty surface is adapted. -/
lemma hasAdaptedCollar_of_empty (M : DecoratedCobordism S (empty r)) : M.HasAdaptedCollar :=
  ⟨⟨M.bordism.isOpenEmbedding_outCollar, M.bordism.isLocalDiffeomorph_outCollar,
    M.bordism.isOrientationReversing_outCollar, fun _ ↦ rfl, subset_rfl, fun j ↦ j.elim0,
    fun _ _ _ ⟨q, _⟩ ↦ isEmptyElim q.1, fun _ _ ⟨q, _⟩ ↦ isEmptyElim q.1,
    fun _ _ _ ⟨q, _⟩ ↦ isEmptyElim q.1⟩, fun _ _ _ j ↦ j.elim0⟩

/-- A collar of an empty surface is adapted. -/
lemma hasAdaptedInCollar_of_empty (N : DecoratedCobordism (empty r) T) : N.HasAdaptedInCollar :=
  ⟨⟨N.bordism.reverse.isOpenEmbedding_outCollar, N.bordism.reverse.isLocalDiffeomorph_outCollar,
    N.bordism.reverse.isOrientationReversing_outCollar, fun _ ↦ rfl, subset_rfl, fun j ↦ j.elim0,
    fun _ _ _ ⟨q, _⟩ ↦ isEmptyElim q.1, fun _ _ ⟨q, _⟩ ↦ isEmptyElim q.1,
    fun _ _ _ ⟨q, _⟩ ↦ isEmptyElim q.1⟩, fun _ _ _ j ↦ j.elim0⟩

/-- The outgoing collar of the two is that of the second. -/
theorem HasAdaptedCollar.sumThroughEmpty (h : N.HasAdaptedCollar) :
    (M.sumThroughEmpty N).HasAdaptedCollar :=
  (((hasAdaptedCollar_of_empty M).disjointSum h).relabelIn _).relabel _

/-- The incoming collar of the two is that of the first. -/
theorem HasAdaptedInCollar.sumThroughEmpty (h : M.HasAdaptedInCollar) :
    (M.sumThroughEmpty N).HasAdaptedInCollar :=
  ((h.disjointSum (hasAdaptedInCollar_of_empty N)).relabelIn _).relabel _

end Canon.DecoratedCobordism

end
