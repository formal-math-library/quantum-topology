import Canon.TangleGeneral.Higher.Proofs.Birth.SmoothDataNear
import Canon.TangleGeneral.Higher.Proofs.Birth.SmoothMember
import Canon.TangleGeneral.Higher.Proofs.Birth.StepClass
import Canon.TangleGeneral.Labels.Proofs.LabelMargin

/-!
# Smooth birth charts near the centred box of a formed tangle

Where the member of a smooth marked tangle at a parameter has the form of a birth near the centred
box, the tangle has near the parameter one aligned birth chart, smooth in coordinates and
parameters together, whose part holds every point of the nearby members in a smaller closed box,
whose height at the parameter is that of the chart of the form, and whose data along the axis lie
in the condition.

## Main definitions

* `TangleGeneral.Higher.closedTrimBox I c`: the closed boxes of the trimmed intervals.
* `TangleGeneral.Higher.pointMark σ z`: the mark at a point of a marked tangle.

## Main results

* `TangleGeneral.Higher.isCompact_inter_closedTrimBox`: properness over these boxes.
* `TangleGeneral.Higher.HasFramedAxisData.hasAxisDataAt`: the data in the positions.
* `TangleGeneral.Higher.exists_isBirthChart_of_hasBirthFormNear`: the charts with the data.
-/

open CategoryTheory Set Filter Canon Canon.Bordism HigherBord HigherTangle CobordismGeneral
open CobordismGeneral.Generation (Coord)
open TangleGeneral.Excision
open TangleGeneral.Labels (LabelledSimplex pathStart labelModel union_eq_part
    label_regridLabels_of_mem)
open TangleGeneral.Continuous
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l d : ℕ} {K : Fin d → ℕ}

/-- The positions and parameters in the closed boxes from the first to the last of the intervals
shrunk by a factor. -/
def closedTrimBox (I : ∀ i, IntSimplex (K i) l) (c : ℝ) : Set ((Fin d → ℝ) × ExtSimplex l) :=
  {z | ∀ i, z.1 i ∈ Icc (trimLo c (fun i j ↦ (I i).a j z.2) (fun i j ↦ (I i).b j z.2) i 0)
    (trimHi c (fun i j ↦ (I i).a j z.2) (fun i j ↦ (I i).b j z.2) i (Fin.last (K i)))}

/-- **Properness**: the points of a family in the closed trimmed boxes over a compact set of
parameters form a compact set. -/
theorem isCompact_inter_closedTrimBox {r m : ℕ} (σ : PBordSimplex r m d K l) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {O : Set (ExtSimplex l)} (hO : IsCompact O) :
    IsCompact (σ.M ∩ Prod.snd ⁻¹' (closedTrimBox σ.I c ∩ univ ×ˢ O)) := by
  let lo : Fin d → ExtSimplex l → ℝ := fun i s ↦
    trimLo c (fun i j ↦ (σ.I i).a j s) (fun i j ↦ (σ.I i).b j s) i 0
  let hi : Fin d → ExtSimplex l → ℝ := fun i s ↦
    trimHi c (fun i j ↦ (σ.I i).a j s) (fun i j ↦ (σ.I i).b j s) i (Fin.last (K i))
  have ha : ∀ i j, Continuous fun s ↦ (σ.I i).a j s :=
    fun i j ↦ ExtSimplex.IsSmooth.continuous ((σ.I i).smooth_a j)
  have hb : ∀ i j, Continuous fun s ↦ (σ.I i).b j s :=
    fun i j ↦ ExtSimplex.IsSmooth.continuous ((σ.I i).smooth_b j)
  have hlo : Continuous fun s i ↦ lo i s :=
    continuous_pi fun i ↦ ((ha i 0).const_mul _).add ((hb i 0).const_mul _)
  have hhi : Continuous fun s i ↦ hi i s :=
    continuous_pi fun i ↦ ((ha i _).const_mul _).add ((hb i _).const_mul _)
  refine σ.proper _ (fun z ⟨hz, _⟩ i ↦ ?_) ?_
  · have h₀ := (σ.I i).lt 0 z.2
    have h₁ := (σ.I i).lt (Fin.last (K i)) z.2
    have := hz i
    simp only [trimLo, trimHi, mem_Icc] at this
    constructor <;> nlinarith [this.1, this.2, hc.1, hc.2]
  · choose A hA using fun i ↦ (hO.image ((continuous_apply i).comp hlo)).bddBelow
    choose B hB using fun i ↦ (hO.image ((continuous_apply i).comp hhi)).bddAbove
    refine ((isCompact_Icc (a := A) (b := B)).prod hO).of_isClosed_subset ?_ fun z hz ↦
      ⟨⟨fun i ↦ (hA i ⟨_, hz.2.2, rfl⟩).trans (hz.1 i).1,
        fun i ↦ (hz.1 i).2.trans (hB i ⟨_, hz.2.2, rfl⟩)⟩, hz.2.2⟩
    have : IsClosed (closedTrimBox σ.I c) := by
      simp only [closedTrimBox, mem_Icc, ofPred_forall]
      exact isClosed_iInter fun i ↦ (isClosed_le ((continuous_apply i).comp
        (hlo.comp continuous_snd)) ((continuous_apply i).comp continuous_fst)).inter
          (isClosed_le ((continuous_apply i).comp continuous_fst)
            ((continuous_apply i).comp (hhi.comp continuous_snd)))
    exact this.inter (isClosed_univ.prod hO.isClosed)

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K : Fin (k + (n + 1)) → ℕ} {p : Fin (n + 1)}
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}

/-- The mark at a point of a marked tangle. -/
def pointMark (σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) K l)
    (z : σ.toPBordSimplex.M) : Mark k n :=
  (σ.label ⟨(euclid 0 (k + (n + 1)) (z.1.1, z.1.2.1), z.1.2.2),
    euclid_mem_fibre z.2⟩).1.1.2

/-- The mark varies continuously. -/
theorem continuous_pointMark
    (σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) K l) :
    Continuous (pointMark σ) :=
  continuous_snd.comp (continuous_fst.comp (continuous_subtype_val.comp (σ.label.continuous.comp
    ((((euclid 0 (k + (n + 1))).continuous.comp (continuous_subtype_val.fst.prodMk
      continuous_subtype_val.snd.fst)).prodMk continuous_subtype_val.snd.snd).subtype_mk
        fun z ↦ euclid_mem_fibre z.2))))

/-- **The data in the positions**: where the values of a chart of the form are points without
further coordinates of the member, its data are those of the chart of positions. -/
theorem HasFramedAxisData.hasAxisDataAt {N : ℕ}
    {dom : Set (Coord (n + 1) × Canon.TopologicalSimplex (SimplexCategory.mk 0).len)}
    {φ : Coord (n + 1) × Canon.TopologicalSimplex (SimplexCategory.mk 0).len →
      (Fin N → ℝ) × Coord (n + 1)}
    {F : Coord (n + 1) × Canon.TopologicalSimplex (SimplexCategory.mk 0).len → ℝ}
    {μ : TangMember (markProj π (Mark k n)) K}
    (hdata : HasFramedAxisData (a := SimplexCategory.mk 0) p Q (fun _ ↦ μ) dom φ F)
    (hmem : ∀ q ∈ dom, (inclPoint N (φ q, q.2)).1 ∈ prependTimesEquiv k (n + 1) '' μ.base.part 0)
    (h₀ : ∀ e ∈ μ.base.part 0, e.1 = 0) (hdom : IsOpen dom)
    (hφ : IsSmoothAlongFibres φ dom) {x : Coord (n + 1)} (hx : formArg x ∈ dom)
    (hax : x = Pi.single p (x p)) {z} (w : Fin 1 → ℝ)
    (hz : μ.label ((0 : ℕ → ℝ), formPosition k φ (x, w)) = some z) :
    HasAxisDataAt p Q z.1.1.2 (sheetVelocity (formPosition k φ) (x, w))
      (fun u ↦ F (formArg u)) (x p) := by
  let T := prependTimesEquiv k (n + 1)
  let L : (Fin N → ℝ) × Coord (n + 1) →L[ℝ] Canon.Bordism.Ambient (k + (n + 1)) :=
    (T.symm : Canon.Bordism.Ambient (n + 1) →L[ℝ] Canon.Bordism.Ambient (k + (n + 1))).comp
      (inclLinear (n + 1) N)
  have hpt : ∀ u, formArg u ∈ dom →
      L (φ (formArg u)) ∈ μ.base.part 0 ∧ (L (φ (formArg u))).1 = 0 := fun u hu ↦ by
    obtain ⟨e, he, hee⟩ := hmem _ hu
    simp only [inclPoint_eq] at hee
    obtain rfl : L (φ (formArg u)) = e := (congrArg T.symm hee.symm).trans (T.symm_apply_apply e)
    exact ⟨he, h₀ _ he⟩
  have hD : IsOpen {u : Coord (n + 1) | formArg u ∈ dom} :=
    hdom.preimage (Continuous.prodMk_left _)
  have hd : HasFDerivAt (fun u ↦ φ (formArg u)) (fibreDeriv φ (formArg x)) x :=
    hφ.hasFDerivAt (q := formArg x) hx
  let L₂ := (ContinuousLinearMap.snd ℝ (ℕ → ℝ) (Fin (k + (n + 1)) → ℝ)).comp L
  have hV : sheetVelocity (formPosition k φ) (x, w) = L₂.comp (fibreDeriv φ (formArg x)) := by
    have h₂ := L₂.hasFDerivAt.comp x hd
    have h₃ : HasFDerivAt (formPosition k φ) ((L₂.comp (fibreDeriv φ (formArg x))).comp
        (ContinuousLinearMap.fst ℝ _ _)) (x, w) :=
      HasFDerivAt.comp (g := fun u ↦ L₂ (φ (formArg u))) (f := Prod.fst) (x, w) h₂ hasFDerivAt_fst
    rw [sheetVelocity, h₃.fderiv]
    ext v
    simp
  have hframe : ∀ M, velocityFrame (k := k) (L₂.comp (fibreDeriv φ (formArg x))) M =
      fun i ↦ inclLinear (n + 1) N (fibreDeriv φ (formArg x) (M i)) := fun M ↦ funext fun i ↦ by
    set v := fibreDeriv φ (formArg x) (M i)
    have h1 : (L v).1 = 0 := funext fun j ↦ by
      let Lj : (Fin N → ℝ) × Coord (n + 1) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) j).comp
          ((ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin (k + (n + 1)) → ℝ)).comp L)
      exact DFunLike.congr_fun ((Lj.hasFDerivAt.comp x hd).unique
        ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
          (eventually_of_mem (hD.mem_nhds hx) fun u hu ↦ congrFun (hpt u hu).2 j))) (M i)
    show T ((0 : ℕ → ℝ), (L v).2) = _
    rw [show ((0 : ℕ → ℝ), (L v).2) = L v from Prod.ext h1.symm rfl]
    exact T.apply_symm_apply _
  have htimes : velocityTimes (k := k) (L₂.comp (fibreDeriv φ (formArg x))) =
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Coord (n + 1))).comp (fibreDeriv φ (formArg x)) := by
    refine ContinuousLinearMap.ext fun v ↦ funext fun i ↦ ?_
    have := congrArg (fun y ↦ y.2 i) (T.apply_symm_apply
      (inclLinear (n + 1) N (fibreDeriv φ (formArg x) v)))
    exact this
  rw [hV]
  intro M hM c hc
  rw [hframe] at hM ⊢
  rw [htimes]
  obtain ⟨he, he₀⟩ := hpt x hx
  refine hdata (formArg x) hx hax _ he ?_ z ?_ M hM c hc
  · simp only [inclPoint_eq]
    exact (T.apply_symm_apply _).symm
  · rwa [show L (φ (formArg x)) = ((0 : ℕ → ℝ), formPosition k φ (x, w)) from Prod.ext he₀ rfl]

/-- **Smooth birth charts near the centred box**: the chart of the form of the trimmed member at
the parameter extends to the nearby parameters, over every closed box inside it, with its data
along the whole axis for an open condition. -/
theorem exists_isBirthChart_of_hasBirthFormNear
    (σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) K l) {s₀ : ExtSimplex l}
    (hQ : IsOpenCondition Q) (h : HasBirthFormNear p Q (simplexMembers σ s₀)) :
    ∃ c ∈ Ioc (0 : ℝ) 1, ∃ (N : ℕ)
      (dom : Set (Coord (n + 1) × Canon.TopologicalSimplex (SimplexCategory.mk 0).len))
      (φ : Coord (n + 1) × Canon.TopologicalSimplex (SimplexCategory.mk 0).len →
        (Fin N → ℝ) × Coord (n + 1))
      (F₀ : Coord (n + 1) × Canon.TopologicalSimplex (SimplexCategory.mk 0).len → ℝ),
      HasFramedAxisData (a := SimplexCategory.mk 0) p Q
        (fun _ ↦ (labelModel (markProj π (Mark k n))).trimMember c (simplexMembers σ s₀))
        dom φ F₀ ∧
      ∀ c' ∈ Ioo (0 : ℝ) c, ∃ (O : Set (Fin (l + 1) → ℝ))
        (V : Set ((Fin (k + (n + 1)) → ℝ) × (Fin (l + 1) → ℝ)))
        (dom' : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)))
        (φ' : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
        (F : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
        (sh : ℝ × (Fin (l + 1) → ℝ) → Fin (n + 1) → ℝ),
        IsOpen O ∧ s₀.1 ∈ O ∧ IsOpen V ∧
        IsBirthChart p (σ.toPBordSimplex.M ∩ {y | (y.2.1, y.2.2.1) ∈ V}) dom' φ' F sh ∧
        (∀ u, F (u, s₀.1) = F₀ (formArg u)) ∧
        (∀ x (s : ExtSimplex l), (x, s.1) ∈ dom' → x = Pi.single p (x p) →
          ∀ z : σ.toPBordSimplex.M, z.1 = ((0 : Fin 0 → ℝ), φ' (x, s.1), s) →
            HasAxisDataAt p Q (pointMark σ z) (sheetVelocity φ' (x, s.1))
              (fun u ↦ F (u, s.1)) (x p)) ∧
        ∀ y ∈ σ.toPBordSimplex.M, y.2.2.1 ∈ O → y.2 ∈ closedTrimBox σ.toPBordSimplex.I c' →
          (y.2.1, y.2.2.1) ∈ V := by
  obtain ⟨-, c, hc, hf⟩ := h
  set μ := simplexMembers σ s₀
  set lo : ∀ i, Fin (K i + 1) → ℝ := fun i j ↦ (σ.toPBordSimplex.I i).a j s₀
  set hi : ∀ i, Fin (K i + 1) → ℝ := fun i j ↦ (σ.toPBordSimplex.I i).b j s₀
  let W₀ : Set (Fin (k + (n + 1)) → ℝ) :=
    {y | ∀ i, y i ∈ Ioo (trimLo c lo hi i 0) (trimHi c lo hi i (Fin.last _))}
  have hW₀ : IsOpen W₀ := by
    simp only [W₀, ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (continuous_apply i)
  have hpart : ∀ e, e ∈ ((labelModel (markProj π (Mark k n))).trimMember c μ).base.part 0 ↔
      e.1 = 0 ∧ ((0 : Fin 0 → ℝ), e.2, s₀) ∈ σ.toPBordSimplex.M ∧ e.2 ∈ W₀ := fun e ↦ by
      show e ∈ μ.base.part 0 ∩ timesInside (trimLo c μ.base.lo μ.base.hi)
        (trimHi c μ.base.lo μ.base.hi) ↔ _
      rw [mem_inter_iff, ← union_eq_part,
        show e ∈ μ.base.union ↔ _ from mem_union_stableTuple, and_assoc]
      refine and_congr_right fun _ ↦ and_congr ?_ Iff.rfl
      rw [show ((0 : Fin 0 → ℝ), e.2, s₀) =
        ((fun i ↦ toEuclid (k + (n + 1)) e (Sum.inl i),
          fun j ↦ toEuclid (k + (n + 1)) e (Sum.inr j), s₀) : Total 0 (k + (n + 1)) l) from
        Prod.ext (Subsingleton.elim _ _) rfl]
      exact Iff.rfl
  obtain ⟨N, dom, φ, F₀, sh₀, hdata, hdom, hφ, hmem, hchart⟩ :=
    exists_isBirthChart_of_hasBirthForm hf hpart
  refine ⟨c, hc, N, dom, φ, F₀, hdata, fun c' hc' ↦ ?_⟩
  have := ExtSimplex.isLocallyCompactSpace l
  obtain ⟨O₁, hO₁, hO₁s⟩ := exists_compact_mem_nhds s₀
  have hbox : ∀ y, (y, s₀) ∈ closedTrimBox σ.toPBordSimplex.I c' → y ∈ W₀ := fun y hy i ↦ by
    have h₀ := (σ.toPBordSimplex.I i).lt 0 s₀
    have h₁ := (σ.toPBordSimplex.I i).lt (Fin.last (K i)) s₀
    have := hy i
    simp only [trimLo, trimHi, mem_Icc] at this
    simp only [trimLo, trimHi, mem_Ioo, lo, hi]
    constructor <;> nlinarith [this.1, this.2, hc'.2]
  set S := closedTrimBox σ.toPBordSimplex.I c'
  have hT := isCompact_inter_closedTrimBox σ.toPBordSimplex ⟨hc'.1, hc'.2.trans_le hc.2⟩ hO₁
  let C : Set (Fin (k + (n + 1)) → ℝ) := (fun y ↦ y.2.1) ''
    ((σ.toPBordSimplex.M ∩ Prod.snd ⁻¹' (S ∩ univ ×ˢ O₁)) ∩ {y | y.2.2 = s₀})
  have hC : ∀ y ∈ C, ((0 : Fin 0 → ℝ), y, s₀) ∈ σ.toPBordSimplex.M ∧ (y, s₀) ∈ S := by
    rintro _ ⟨⟨e, y, s⟩, ⟨⟨hy, hyS, -⟩, rfl : s = s₀⟩, rfl⟩
    obtain rfl : e = 0 := Subsingleton.elim _ _
    exact ⟨hy, hyS⟩
  obtain ⟨V, dom', φ', F, sh, hV, hCV, -, hch, hFx, hdat⟩ := exists_isBirthChart_near_data
    σ.toPBordSimplex hW₀ hchart
    ((hT.inter_right (isClosed_eq continuous_snd.snd continuous_const)).image continuous_snd.fst)
    (fun y hy ↦ hbox y (hC y hy).2) (fun y hy ↦ (hC y hy).1) (continuous_pointMark σ) hQ
    fun x hx hax z hz ↦ by
      set o : Fin 1 → ℝ := (ExtSimplex.vertex 0 : ExtSimplex 0).1
      let e : Canon.Bordism.Ambient (k + (n + 1)) := ((0 : ℕ → ℝ), formPosition k φ (x, o))
      have he : e ∈ ((labelModel (markProj π (Mark k n))).trimMember c μ).base.part 0 :=
        (hpart e).2 ⟨rfl, ((hchart.mem_iff _ (ExtSimplex.vertex 0)).2 ⟨x, hx, rfl⟩)⟩
      refine hdata.hasAxisDataAt hmem (fun e he ↦ ((hpart e).1 he).1) hdom hφ hx hax o
        (z := σ.label ⟨(euclid 0 (k + (n + 1)) (z.1.1, z.1.2.1), z.1.2.2), euclid_mem_fibre z.2⟩)
        ((label_regridLabels_of_mem μ he.2).trans
          ((label_simplexMembers_of_mem σ (union_eq_part μ.base ▸ he.1)).trans
            (congrArg some (σ.label_congr (Prod.ext (PiLp.ext fun j ↦ ?_)
              (congrArg (fun y ↦ y.2.2) hz).symm)))))
      cases j with
      | inl j => exact j.elim0
      | inr j => exact (congrArg (fun y ↦ y.2.1 j) hz).symm
  obtain ⟨O, hO, hsO, hcov⟩ := exists_isOpen_covering σ.toPBordSimplex hO₁s hT hV fun y hy hyS ↦
    hCV y ⟨_, ⟨⟨hy, hyS, trivial, mem_of_mem_nhds hO₁s⟩, rfl⟩, rfl⟩
  exact ⟨O, V, dom', φ', F, sh, hO, hsO, hV, hch, hFx, hdat, hcov⟩

end TangleGeneral.Higher
