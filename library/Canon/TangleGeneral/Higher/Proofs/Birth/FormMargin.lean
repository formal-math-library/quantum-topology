import Canon.CobordismGeneral.Generation.Proofs.Forms.BirthWindow
import Canon.CobordismLow.Structured.Proofs.Generic.Thinning
import Canon.CobordismLow.Structured.Proofs.Tower.Open
import Canon.TangleGeneral.Excision.Proofs.Margins.Base
import Canon.TangleGeneral.FramedFunctions.Proofs.MarkReading
import Canon.TangleGeneral.Higher.Proofs.Birth.Form
import Canon.TangleGeneral.Higher.Proofs.Birth.WalledBridge
import Canon.TangleGeneral.Higher.Proofs.Classes.Frames

/-!
# Margins of the form of a birth

A continuous family of marked members over a simplex is a family of bordisms with orthonormal
frames.  A chart of the form of a birth at one parameter extends to the parameters nearby, and as
the orthonormal frames of a point are the images of one of them under a compact group, an open
condition on the data along its axis stays there.  So the form has box margins.  The extended
chart is smooth along the fibres only.

## Main results

* `TangleGeneral.Higher.exists_markedRealisation`: the family of bordisms and its marks.
* `TangleGeneral.Higher.exists_isOpen_framedAxisData`: the data along the axis nearby.
* `TangleGeneral.Higher.hasBoxMargin_labelModel_hasBirthForm`, `hasBoxMargin_hasBirthForm`: the
  margins, for all members and for the members of a class.
-/

open CategoryTheory Simplicial Set Filter Canon Canon.Bordism HigherBord CobordismLow
  CobordismGeneral
open CobordismGeneral.Generation (Coord IsBirthChart axisJet
  continuousOn_axisJet_comp axisJet_hessian continuous_deriv_deriv_axisRestriction)
open CobordismGeneral.Sites (IsPatchOf coordinateFrame)
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (value)
open TangleGeneral.Continuous
open TangleGeneral.Excision (timesInside isOpen_timesInside)
open TangleGeneral.Labels (PathSpace)
open HigherTangle (basePlane)
open scoped ContDiff Topology Matrix

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K : Fin (k + (n + 1)) → ℕ} {b : SimplexCategory}

/-- **A family of marked members as a family of bordisms**, with the marks at its points. -/
theorem exists_markedRealisation (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    {v : Canon.TopologicalSimplex b.len → TangMember (markProj π (Mark k n)) K}
    (hv : IsTangFamily v) :
    ∃ (σ : StructuredFamily (fieldStructure (labelType (n + 1))) 1
        (fun i ↦ K (Fin.natAdd k i)) b) (w : σ.family.total → Mark k n),
      (∀ s, fibre σ.family.total s = prependTimesEquiv k (n + 1) '' (v s).base.part 0) ∧
        Continuous w ∧ (∀ q, IsOrthoFrame (w q).2.1 (value σ q).1) ∧
          (∀ (q : σ.family.total) e, q.1.1 = prependTimesEquiv k (n + 1) e →
            ∀ z, (v q.1.2).label e = some z → w q = z.1.1.2) ∧
          ∀ q, (value σ q).2 = readLabels (w q) (value σ q).1 := by
  obtain ⟨F, hF⟩ := hv.isMemberFamily
  obtain ⟨wl, hwl, hwlv⟩ := hv.exists_label
  have hmem : ∀ {p}, p ∈ totalSet F.member → p ∈ totalSet fun s ↦ (v s).base := fun {p} hp ↦
    hF ▸ hp
  let L : totalSet F.member → PathSpace (markProj π (Mark k n)) := fun p ↦ wl ⟨p.1, hmem p.2⟩
  have hL : Continuous L := hwl.comp (continuous_subtype_val.subtype_mk _)
  have hend : ∀ p, ((L p).1.2 1).toSubmodule = basePlane 0 k (n + 1) := fun p ↦ by
    rw [(L p).2]
    exact hπ _
  have hadm : ∀ p : totalSet F.member, IsPlanePath
      (Submodule.span ℝ (tangentConeAt ℝ (F.member p.1.2).union p.1.1)) (L p).1.2 := fun p ↦ by
    have h := (hwlv ⟨p.1, hmem p.2⟩).2
    rw [congrFun hF]
    exact h
  have h0 : ∀ (p : totalSet F.member), ∀ u ∈
      Submodule.span ℝ (tangentConeAt ℝ (F.member p.1.2).union p.1.1), u.1 = 0 :=
    fun p u hu ↦ fst_eq_zero_of_mem_span_tangentConeAt
      (fun e he ↦ hv.fst_eq_zero p.1.2 e (by rwa [congrFun hF] at he)) hu
  obtain ⟨σ, hσ, hval⟩ := exists_markedStructured F (w := fun p ↦ (L p).1.1.2)
    (continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp hL)))
    (v := fun p ↦ FramedFunctions.pathFrame (L p).1.2)
    (FramedFunctions.continuous_pathFrame.comp
      (continuous_snd.comp (continuous_subtype_val.comp hL)))
    (fun p ↦ FramedFunctions.isFrameIn_pathFrame (hend p) (hadm p) (h0 p))
    (fun p ↦ FramedFunctions.frameSpan_pathFrame (hend p) (hadm p) (h0 p))
  have hfib : ∀ s, fibre σ.family.total s =
      prependTimesEquiv k (n + 1) '' (v s).base.part 0 := fun s ↦ by
    rw [hσ, fibre_total_walledOf, congrFun hF]
    exact congrArg _ (iUnion_eq_const fun β ↦ by rw [Subsingleton.elim β 0])
  have hold : ∀ q : σ.family.total,
      (((prependTimesEquiv k (n + 1)).symm q.1.1, q.1.2) : _ × _) ∈ totalSet F.member := fun q ↦ by
    obtain ⟨e, he, heq⟩ := (hfib q.1.2).le (q.2 : q.1.1 ∈ fibre σ.family.total q.1.2)
    show (prependTimesEquiv k (n + 1)).symm q.1.1 ∈ (F.member q.1.2).union
    rw [← heq, ContinuousLinearEquiv.symm_apply_apply, congrFun hF]
    exact mem_iUnion.2 ⟨0, he⟩
  let old : σ.family.total → totalSet F.member := fun q ↦ ⟨_, hold q⟩
  refine ⟨σ, fun q ↦ (L (old q)).1.1.2, hfib, ?_, fun q ↦ ?_, fun q e he z hz ↦ ?_,
    fun q ↦ (hval q (old q) (Prod.ext (by simp [old]) rfl)).2⟩
  · exact (continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp hL))).comp
      (by fun_prop)
  · exact (hval q (old q) (Prod.ext (by simp [old]) rfl)).1
  · have h := (hwlv ⟨(old q).1, hmem (old q).2⟩).1
    have he' : (old q).1.1 = e := by
      show (prependTimesEquiv k (n + 1)).symm q.1.1 = e
      rw [he, ContinuousLinearEquiv.symm_apply_apply]
    rw [he'] at h
    exact congrArg (·.1.1.2) (Option.some_injective _ (h.symm.trans hz))

variable {N : ℕ} {p : Fin (n + 1)} {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}

/-- A combination of an orthonormal frame by an orthogonal matrix is orthonormal. -/
theorem IsOrthoFrame.combination {g : InnerProduct (k + (n + 1))}
    {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)} (hf : IsOrthoFrame g f)
    {O : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hO : O * Oᵀ = 1) :
    IsOrthoFrame g fun i ↦ ∑ j, O i j • f j := by
  refine ⟨fun i j hj ↦ by simp [Prod.fst_sum, Finset.sum_apply, hf.eq_zero _ j hj], fun i j ↦ ?_⟩
  have h : ∀ b, weightedDot g (coordVector (f b)) (∑ c, O j c • coordVector (k := k) (f c)) =
      O j b := fun b ↦ by
    rw [weightedDot_comm, weightedDot_sum_left]
    simp [hf.weightedDot_eq]
  simpa [coordVector_sum, weightedDot_sum_left, h, Matrix.mul_apply, Matrix.one_apply] using
    congrFun (congrFun hO i) j

/-- The orthogonal matrices form a compact set. -/
theorem isCompact_setOf_mul_transpose_eq_one (m : ℕ) :
    IsCompact ((fun O : Matrix (Fin m) (Fin m) ℝ ↦ O * Oᵀ) ⁻¹' {1}) := by
  have hbox : IsCompact (univ.pi fun _ : Fin m ↦ univ.pi fun _ : Fin m ↦ Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset
    (isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const)
    fun (O : Matrix (Fin m) (Fin m) ℝ) hO i _ j _ ↦ abs_le.1 ?_
  have h : ∑ a, O i a * O i a = 1 := by
    have hO' : (O * Oᵀ) i i = 1 := by rw [show O * Oᵀ = 1 from hO, Matrix.one_apply_eq]
    simpa [Matrix.mul_apply] using hO'
  refine abs_le_one_iff_mul_self_le_one.2 (h ▸ ?_)
  exact Finset.single_le_sum (f := fun a ↦ O i a * O i a) (fun a _ ↦ mul_self_nonneg _)
    (Finset.mem_univ j)

variable {σ : StructuredFamily (fieldStructure (labelType (n + 1))) 1
    (fun i ↦ K (Fin.natAdd k i)) b} {W : Set (Point (n + 1) b.len)}
  {dom : Set (Coord (n + 1) × Canon.TopologicalSimplex b.len)}
  {φ : Coord (n + 1) × Canon.TopologicalSimplex b.len → (Fin N → ℝ) × Coord (n + 1)}
  {F : Coord (n + 1) × Canon.TopologicalSimplex b.len → ℝ}
  {v : Canon.TopologicalSimplex b.len → TangMember (markProj π (Mark k n)) K}
  {w : σ.family.total → Mark k n}

/-- **An open condition on the data along the axis holds nearby**: it passes from a compact set of
points of a chart to an open set around it. -/
theorem exists_isOpen_framedAxisData (hφ : IsPatchOf σ.family.total W dom φ)
    (hF : IsSmoothAlongFibres F univ) (hQ : IsOpenCondition Q)
    (hfib : ∀ s, fibre σ.family.total s = prependTimesEquiv k (n + 1) '' (v s).base.part 0)
    (hw : Continuous w) (hortho : ∀ q, IsOrthoFrame (w q).2.1 (value σ q).1)
    (hlabel : ∀ (q : σ.family.total) e, q.1.1 = prependTimesEquiv k (n + 1) e →
      ∀ z, (v q.1.2).label e = some z → w q = z.1.1.2)
    (hexists : ∀ s, ∀ e ∈ (v s).base.part 0, ∃ z, (v s).label e = some z)
    {C : Set (Coord (n + 1) × Canon.TopologicalSimplex b.len)} (hC : IsCompact C)
    (hCdom : C ⊆ dom) (h : HasFramedAxisData p Q v C φ F) :
    ∃ O, IsOpen O ∧ C ⊆ O ∧ HasFramedAxisData p Q v (dom ∩ O) φ F := by
  set pt : dom → σ.family.total := fun q ↦
    ⟨inclPoint N (φ q.1, q.1.2), (hφ.mem_inter q.2).2⟩
  let g₂ : Coord (n + 1) × Canon.TopologicalSimplex b.len → ℝ := fun q ↦
    deriv (deriv (axisRestriction (fun y ↦ F (y, q.2)) p)) (q.1 p)
  let M : dom × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ × ℝ → Fin (n + 1) → Coord (n + 1) :=
    fun z a ↦ ∑ c, z.2.1 a c • coordinateFrame σ φ z.1.1 c
  let f : dom × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ × ℝ →
      Fin (n + 1) → Canon.Bordism.Ambient (n + 1) :=
    fun z a ↦ inclLinear (n + 1) N (fibreDeriv φ z.1.1 (M z a))
  let J : dom × Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ × ℝ →
      CriticalJet (n + 1) (FramedLabel (k + n) n) := fun z ↦
    axisJet (fun y ↦ F (y, z.1.1.2)) p (z.1.1.1 p)
      ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Coord (n + 1))).comp (fibreDeriv φ z.1.1)) (M z)
      (slopeLabels (w (pt z.1)) (f z)) (z.2.2 * g₂ z.1.1)
  have hsymm : ∀ z u y, (J z).1 u y = (J z).1 y u := fun z u y ↦ by
    have hs : ContDiff ℝ 2 fun y ↦ F (y, z.1.1.2) :=
      (contDiff_iff_contDiffAt.2 fun y ↦ hF.1 (y, z.1.1.2) trivial).of_le
        (WithTop.coe_le_coe.2 le_top)
    rw [axisJet_hessian, axisJet_hessian, (hs.contDiffAt.isSymmSndFDerivAt (by simp)).eq]
    ring
  have hframe : ∀ q (hq : q ∈ dom) i,
      inclLinear (n + 1) N (fibreDeriv φ q (coordinateFrame σ φ q i)) =
        (value σ (pt ⟨q, hq⟩)).1 i := fun q hq i ↦ hφ.fibreDeriv_frame hq i
  have hpush : ∀ z, f z = fun a ↦ ∑ c, z.2.1 a c • (value σ (pt z.1)).1 c := fun z ↦
    funext fun a ↦ by simp only [f, M, map_sum, map_smul, hframe _ z.1.2]
  -- continuity of the jets
  have hD : Continuous fun q : dom ↦ fibreDeriv φ q.1 :=
    continuousOn_iff_continuous_domRestrict.1 (hφ.smooth.fibreDeriv hφ.isOpen).continuousOn
  have hM₀ : Continuous fun q : dom ↦ coordinateFrame σ φ q.1 :=
    continuousOn_iff_continuous_domRestrict.1 hφ.continuousOn_frame
  have hM : Continuous M := continuous_pi fun a ↦ continuous_finsetSum _ fun c _ ↦
    (continuous_snd.fst.matrix_elem a c).smul
      ((continuous_apply c).comp (hM₀.comp continuous_fst))
  have hf : Continuous f := continuous_pi fun a ↦ (inclLinear (n + 1) N).continuous.comp
    ((hD.comp continuous_fst).clm_apply ((continuous_apply a).comp hM))
  have hwpt : Continuous fun q : dom ↦ w (pt q) := hw.comp <| Continuous.subtype_mk
    ((continuous_inclPoint N).comp
      ((continuousOn_iff_continuous_domRestrict.1 hφ.smooth.continuousOn).prodMk
        continuous_subtype_val.snd)) _
  have hlab : Continuous fun z ↦ slopeLabels (w (pt z.1)) (f z) :=
    continuous_slopeLabels.comp ((hwpt.comp continuous_fst).prodMk hf)
  have hg₂ : Continuous g₂ := continuous_deriv_deriv_axisRestriction hF
  have hJ : Continuous fun z ↦ (⟨J z, hsymm z⟩ : SymmetricJet (n + 1) (FramedLabel (k + n) n)) :=
    Continuous.subtype_mk (continuousOn_univ.1 (continuousOn_axisJet_comp hF
      (continuous_subtype_val.comp continuous_fst).continuousOn
      (continuousOn_const.clm_comp (hD.comp continuous_fst).continuousOn) hM.continuousOn
      hlab.continuousOn
      (continuous_snd.snd.mul (hg₂.comp
        (continuous_subtype_val.comp continuous_fst))).continuousOn)) _
  let Ω := Prod.map Subtype.val id '' {z | Q (ofJet (J z))}
  have hΩ : IsOpen Ω :=
    (hφ.isOpen.isOpenMap_subtype_val.prodMap IsOpenMap.id) _ (hQ.isOpen.preimage hJ)
  let offAxis : Set (Coord (n + 1) × Canon.TopologicalSimplex b.len) :=
    {q | q.1 ≠ Pi.single p (q.1 p)}
  have hoff : IsOpen offAxis := isOpen_ne_fun continuous_fst
    ((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).comp
      ((continuous_apply p).comp continuous_fst))
  let S : Set (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ × ℝ) :=
    ((fun O ↦ O * Oᵀ) ⁻¹' {1}) ×ˢ Icc (0 : ℝ) 1
  have hS : IsCompact S := (isCompact_setOf_mul_transpose_eq_one _).prod isCompact_Icc
  -- the data on the compact set
  have hx : C ×ˢ S ⊆ Prod.fst ⁻¹' offAxis ∪ Ω := by
    rintro ⟨⟨y, x⟩, O, r⟩ ⟨hy, hO, hr⟩
    by_cases hax : y = Pi.single p (y p)
    swap
    · exact Or.inl hax
    refine Or.inr ⟨(⟨(y, x), hCdom hy⟩, O, r), ?_, rfl⟩
    obtain ⟨e, he, hee⟩ := (hfib x).le
      (show (inclPoint N (φ (y, x), x)).1 ∈ fibre σ.family.total x from
        (hφ.mem_inter (hCdom hy)).2)
    obtain ⟨z, hz⟩ := hexists x e he
    have hwz := hlabel (pt ⟨(y, x), hCdom hy⟩) e hee.symm z hz
    have hfe : IsOrthoFrame z.1.1.2.2.1 (f (⟨(y, x), hCdom hy⟩, O, r)) := by
      rw [← hwz, hpush]
      exact (hortho _).combination hO
    have := h (y, x) hy hax e he hee.symm z hz _ hfe (r * g₂ (y, x)) <| by
      rw [← segment_eq_uIcc, segment_eq_image]
      exact ⟨r, hr, by simp [g₂]⟩
    show Q (ofJet (J _))
    simp only [J, hwz]
    exact this
  obtain ⟨O₀, S₀, hO₀, -, hCO, hSS₀, hsub⟩ :=
    generalized_tube_lemma hC hS ((hoff.preimage continuous_fst).union hΩ) hx
  refine ⟨O₀, hO₀, hCO, ?_⟩
  rintro ⟨y, s'⟩ ⟨hq, hy⟩ hax e he hee z hz M' hM' c hc
  rw [← segment_eq_uIcc, segment_eq_image] at hc
  obtain ⟨r, hr, hrc⟩ := hc
  -- the frame is one of the combinations
  set q₀ : dom := ⟨(y, s'), hq⟩
  have hwz := hlabel (pt q₀) e hee z hz
  have hne : LinearIndependent ℝ (coordinateFrame σ φ (y, s')) := by
    refine LinearIndependent.of_comp
      ((inclLinear (n + 1) N).toLinearMap.comp (fibreDeriv φ (y, s')).toLinearMap) ?_
    rw [show ⇑((inclLinear (n + 1) N).toLinearMap.comp (fibreDeriv φ (y, s')).toLinearMap) ∘
      coordinateFrame σ φ (y, s') = (value σ (pt q₀)).1 from funext (hframe _ hq)]
    exact (hortho _).linearIndependent
  obtain ⟨O, hO, hMO⟩ := (hortho (pt q₀)).exists_orthogonal (hwz ▸ hM') fun a ↦ by
    obtain ⟨u, hu⟩ := (bijective_frameMap hne).2 (M' a)
    rw [← hu, frameMap_apply]
    simp only [map_sum, map_smul, hframe _ hq]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  obtain ⟨⟨q₁, O', r'⟩, hQ', hq₁⟩ := (hsub (a := ((y, s'), O, r))
    ⟨hy, hSS₀ ⟨hO, hr⟩⟩).resolve_left fun hne ↦ hne hax
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hq₁
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
  obtain rfl : q₁ = q₀ := Subtype.ext h₁
  have hMM : M (q₀, O', r') = M' := funext fun a ↦
    hφ.injective_fibreDeriv (y, s') hq (Function.LeftInverse.injective projLinear_inclLinear
      ((congrFun (hpush (q₀, O', r')) a).trans (congrFun hMO a).symm))
  have hc' : r' * g₂ (y, s') = c := by simpa [g₂] using hrc
  have hQ'' : Q (ofJet (J (q₀, O', r'))) := hQ'
  simp only [J, f, hMM, hwz] at hQ''
  rw [← hc']
  exact hQ''

/-- **Margins of the form of a birth**, for an open condition. -/
theorem hasBoxMargin_labelModel_hasBirthForm
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1)) (hQ : IsOpenCondition Q) :
    (Labels.labelModel (markProj π (Mark k n))).HasBoxMargin fun μ ↦ HasBirthForm p Q μ := by
  intro K K' l v x C hC hCv lo hi hP hCin
  let T := prependTimesEquiv k (n + 1)
  have hv : IsTangFamily v.1 := v.2
  obtain ⟨σ, w, hfib, hw, hortho, hlabel, -⟩ :=
    exists_markedRealisation (b := SimplexCategory.mk l) hπ hv
  have hexists : ∀ s, ∀ e ∈ (v.1 s).base.part 0, ∃ z, (v.1 s).label e = some z := fun s e he ↦ by
    obtain ⟨wl, -, hwl⟩ := hv.exists_label
    exact ⟨_, (hwl ⟨(e, s), mem_iUnion.2 ⟨0, he⟩⟩).1⟩
  obtain ⟨k₀, σ₀, W₀, N₀, dom, φ₀, F₀, sh₀, -, heq₀, hc₀, hd₀⟩ := hP
  -- the window at the parameter, and the chart on it
  have hwin : Tower.IsWindowAt σ x (Tower.Scale.one 0) 0 (atParam σ x) := by
    refine ⟨fun q ↦ ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩, fun q hq ↦ rfl,
      fun i hi ↦ absurd hi i.1.not_lt_zero⟩
    · obtain ⟨β, hβ⟩ := mem_iUnion.1 hq
      exact ⟨((atParam σ x).family.isBordismFamily β).mem_box q hβ, mem_iUnion.2 ⟨β, hβ⟩⟩
    · obtain ⟨β, hβ⟩ := mem_iUnion.1 hq.2
      exact mem_iUnion.2 ⟨β, hβ⟩
  let Wb : Set (Point (n + 1) 0) := (fun z ↦ T.symm z.1) ⁻¹' timesInside lo hi
  have hfibx : ∀ z : Point (n + 1) 0, z ∈ (atParam σ x).family.total ↔
      z.1 ∈ T '' (v.1 x).base.part 0 := fun z ↦ by
    rw [← hfib x]
    exact Set.ext_iff.1
      (DimensionOne.fibre_total_pullFamily (ContinuousMap.const _ x) σ.family z.2) z.1
  have hpart : W₀ ∩ σ₀.family.total = Wb ∩ (atParam σ x).family.total := by
    rw [heq₀]
    ext z
    simp only [mem_inter_iff, mem_preimage, hfibx, Wb]
    constructor
    · rintro ⟨e, ⟨he, hbox⟩, hze⟩
      exact ⟨by rwa [← hze, T.symm_apply_apply], e, he, hze⟩
    · rintro ⟨hbox, e, he, hze⟩
      exact ⟨e, ⟨he, by rwa [← hze, T.symm_apply_apply] at hbox⟩, hze⟩
  have hchart : IsBirthChart p (fun _ ↦ True) (atParam σ x) Wb dom φ₀ F₀ sh₀ :=
    { hc₀ with
      isPatch := { hc₀.isPatch with image_eq := hc₀.isPatch.image_eq.trans hpart }
      data := fun _ _ _ _ _ _ _ _ _ ↦ trivial }
  let pt : Canon.TopologicalSimplex 0 := stdSimplex.vertex 0
  let inc : Canon.Bordism.Ambient (k + (n + 1)) × Canon.TopologicalSimplex l → Point (n + 1) l :=
    fun q ↦ (T q.1, q.2)
  have hinc : Continuous inc := (T.continuous.comp continuous_fst).prodMk continuous_snd
  obtain ⟨N, W₁, B, φ, F, sh, Cx, h', hFx, hCx, hCxB, hKC, htimes⟩ :=
    hchart.exists_chart_near hwin pt
      ((hC.inter_right (isClosed_singleton.preimage continuous_snd : IsClosed
        (Prod.snd ⁻¹' ({x} : Set (Canon.TopologicalSimplex l))))).image hinc) <| by
      rintro _ ⟨q, ⟨hq, hqx⟩, rfl⟩
      refine ⟨hqx, ?_, (hfibx _).2 ⟨q.1, ?_, rfl⟩⟩
      · show T.symm (T q.1) ∈ timesInside lo hi
        rw [T.symm_apply_apply]
        exact hCin q hq hqx
      · have := hCv q hq
        rwa [show q.2 = x from hqx] at this
  have hφ := h'.isPatch
  have hB := hφ.isOpen
  -- the data at the parameter
  have hdata : HasFramedAxisData p Q v.1 (Cx ×ˢ {x}) φ F := by
    rintro ⟨y, s⟩ ⟨hy₀, rfl : s = x⟩ hax e he hee z hz M hM c hc
    have hq : (y, s) ∈ B := hCxB y hy₀
    obtain ⟨hy, hpush⟩ := htimes y hq
    have hd : ∀ u, inclLinear (n + 1) N (fibreDeriv φ (y, s) u) =
        inclLinear (n + 1) N₀ (fibreDeriv φ₀ (y, pt) u) :=
      Generation.inclLinear_congr_of_hasFDerivAt (hφ.smooth.hasFDerivAt (q := (y, s)) hq)
        (hc₀.isPatch.smooth.hasFDerivAt (q := (y, pt)) hy)
        (eventually_of_mem ((hB.preimage (Continuous.prodMk_left s)).mem_nhds hq)
          fun e he ↦ (htimes e he).2)
    have hA : (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Coord (n + 1))).comp
        (fibreDeriv φ (y, s)) = (ContinuousLinearMap.snd ℝ (Fin N₀ → ℝ) (Coord (n + 1))).comp
          (fibreDeriv φ₀ (y, pt)) :=
      ContinuousLinearMap.ext fun u ↦ (congrArg Prod.snd (hd u) :)
    have hfun : (fun y ↦ F (y, s)) = fun y ↦ F₀ (y, pt) := funext hFx
    have hpe : (inclPoint N₀ (φ₀ (y, pt), pt)).1 = T e := by
      simp only [inclPoint_eq, ← hpush]
      simpa only [inclPoint_eq] using hee
    obtain ⟨e', ⟨he', hbox⟩, hee'⟩ := heq₀.le (hc₀.isPatch.mem_inter hy)
    obtain rfl : e' = e := T.injective (hee'.trans hpe)
    simp only [hd] at hM
    have := hd₀ (y, pt) hy hax e' ⟨he', hbox⟩ hpe z
      ((Labels.label_regridLabels_of_mem _ hbox).trans hz) M hM c (by simpa [hfun] using hc)
    simpa only [hfun, hA, hd] using this
  obtain ⟨O, hO, hCO, hOdata⟩ := exists_isOpen_framedAxisData hφ h'.smooth hQ hfib hw hortho
    hlabel hexists (hCx.prod isCompact_singleton) (fun q ⟨hy, hqx⟩ ↦ by
      rw [show q = (q.1, x) from Prod.ext rfl hqx]
      exact hCxB _ hy) hdata
  set D := B ∩ O
  obtain ⟨W', hW', hWD⟩ := hφ.exists_isPatchOf_subset (D := D) inter_subset_left (hB.inter hO)
  have hD : IsBirthChart p (fun _ ↦ True) σ W' D φ F sh :=
    { h' with
      isPatch := hWD
      last := fun q hq ↦ h'.last q hq.1
      row := fun q hq ↦ h'.row q hq.1
      data := fun _ _ _ _ _ _ _ _ _ ↦ trivial }
  have hnear : ∀ᶠ s in 𝓝 x, ∀ q ∈ C, q.2 = s → inc q ∈ W' :=
    Tower.eventually_forall_fibre continuous_snd hC (Q := fun q ↦ inc q ∈ W') fun q hq hqx ↦ by
      obtain ⟨e, he, hee⟩ := hKC (inc q) (mem_image_of_mem _ ⟨hq, hqx⟩)
      have := (hWD.image_eq.subset (mem_image_of_mem _
        (show (e, x) ∈ D from ⟨hCxB e he, hCO ⟨he, rfl⟩⟩))).1
      rw [show inclPoint N (φ (e, x), x) = inc q from hee] at this
      exact ((hinc.tendsto q).eventually (hW'.mem_nhds this)).mono fun _ h _ ↦ h
  filter_upwards [hnear] with s hs K'' lo' hi' hsub
  -- the chart at a parameter nearby
  let u : C(Canon.TopologicalSimplex 0, Canon.TopologicalSimplex l) := ContinuousMap.const _ s
  refine hasBirthForm_regrid_of_isBirthChart (hW'.preimage (by fun_prop))
    (hD.piece (Stage.isPiece_pullField 0 σ u))
    (fun q hq hax e he hee z hz M hM c hc ↦ ?_) (fun z hz ↦ ?_) lo' hi' fun e he hbox t ↦ ?_
  · have hqD : (q.1, s) ∈ D := hq.1
    refine hOdata (q.1, s) hqD hax e he ?_ z hz M hM c hc
    simpa [inclPoint_eq, u] using hee
  · obtain ⟨e, he, hze⟩ := (hfib s).le
      ((DimensionOne.fibre_total_pullFamily u σ.family z.2).le hz.2)
    exact ⟨e, he, hze⟩
  · exact ⟨hs _ (hsub e he hbox) rfl, (DimensionOne.fibre_total_pullFamily u σ.family t).ge
      ((hfib s).ge (mem_image_of_mem _ he))⟩

variable {G : MarkCondition k (n + 1) (Mark k n)}

/-- The margins among the members of a class. -/
theorem hasBoxMargin_hasBirthForm (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    (hQ : IsOpenCondition Q) :
    (markedCutModel G π).HasBoxMargin fun μ ↦ HasBirthForm p Q μ :=
  fun {_ _ _} v ↦ hasBoxMargin_labelModel_hasBirthForm hπ hQ ⟨v.1, v.2.1⟩

end TangleGeneral.Higher
