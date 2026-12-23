import Canon.TangleGeneral.Higher.Proofs.Birth.MarkStage

/-!
# The marks at the centres and smooth ones near them

The marks of a family at the points of the fold over continuous centres move continuously and
commute with maps of vertices.  Where their data are in an open condition they go straight to
natural smooth marks with data in it, so around zero an open natural set of second derivatives is
allowed on the way.

## Main definitions

* `TangleGeneral.Higher.foldCentreMark`: the marks at the centres.
* `TangleGeneral.Higher.centreSmoothMark`: **the smooth marks near them.**

## Main results

* `TangleGeneral.Higher.value_label_foldCentre`: the centre mark in charts of members.
* `TangleGeneral.Higher.mem_segmentValueSet_centre`: **zero is allowed on the way.**
* `TangleGeneral.Higher.centreSmoothMark_map`, `isSmooth_centreSmoothMark`: natural and smooth.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {p : Fin (n + 1)} {K : Fin (k + (n + 1)) → ℕ} {X : Type}
  [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}

/-- The point of the fold over a centre is a point of the family. -/
theorem euclid_foldPoint_mem {ζ : ExtSimplex l → ℝ}
    (hmem : ∀ s, ζ s ∈ foldSet σ.toPBordSimplex s) (s : ExtSimplex l) :
    euclid 0 _ ((0 : Fin 0 → ℝ), foldPoint σ.toPBordSimplex (ζ s, s)) ∈ fibre σ.M s :=
  euclid_mem_fibre (x := ((0 : Fin 0 → ℝ), foldPoint σ.toPBordSimplex (ζ s, s), s))
    (foldPoint_mem (hmem s)).1

variable (hn : 1 ≤ n) (hc : HasMemberCharts σ.toPBordSimplex p) {ζ : ExtSimplex l → ℝ}
  (hζ : Continuous ζ) (hmem : ∀ s, ζ s ∈ foldSet σ.toPBordSimplex s)

/-- **The marks at the centres.** -/
def foldCentreMark : C(ExtSimplex l, Mark k n) where
  toFun s := (σ.label ⟨(euclid 0 _ ((0 : Fin 0 → ℝ), foldPoint σ.toPBordSimplex (ζ s, s)), s),
    euclid_foldPoint_mem hmem s⟩).1.1.2
  continuous_toFun := by
    refine ((continuous_subtype_val.comp σ.label.continuous).fst.snd).comp
      (Continuous.subtype_mk ((((euclid 0 _).continuous).comp
        (continuous_const.prodMk ?_)).prodMk continuous_id) _)
    exact continuous_iff_continuousAt.2 fun s ↦
      ContinuousAt.comp (g := foldPoint σ.toPBordSimplex) (f := fun t ↦ (ζ t, t))
        (hc.continuousAt_foldPoint hn (hmem s)) (hζ.prodMk continuous_id).continuousAt

/-- The marks commute with maps of vertices. -/
theorem foldCentreMark_spatial (f : Fin (m + 1) → Fin (l + 1))
    {σ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K m}
    (hσ : σ' = σ.spatial f) (hc' : HasMemberCharts σ'.toPBordSimplex p)
    {ζ' : ExtSimplex m → ℝ} (hζ' : Continuous ζ')
    (hmem' : ∀ s, ζ' s ∈ foldSet σ'.toPBordSimplex s) {s : ExtSimplex m}
    (he : ζ' s = ζ (ExtSimplex.map f s)) :
    foldCentreMark hn hc' hζ' hmem' s = foldCentreMark hn hc hζ hmem (ExtSimplex.map f s) := by
  subst hσ
  refine congrArg (fun w : Labels.PathSpace (markProj π (Mark k n)) ↦ w.1.1.2)
    (σ.label_congr (Prod.ext ?_ rfl))
  show euclid 0 _ ((0 : Fin 0 → ℝ), foldPoint (σ.toPBordSimplex.spatial f) (ζ' s, s)) = _
  rw [foldPoint_map (σ := σ.toPBordSimplex) (σ' := σ.toPBordSimplex.spatial f) rfl, he]

/-- **In a chart of a member the value at the centre is the centre mark.** -/
theorem value_label_foldCentre {s : ExtSimplex l} {D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
    {ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
    {G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
    (g : IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg)
    (hX : (Pi.single p (ζ s), pointParam) ∈ D) {z : Labels.PathSpace (markProj π (Mark k n))}
    (hz : (simplexMembers σ s).label ((0 : ℕ → ℝ), ψ (Pi.single p (ζ s), pointParam)) = some z) :
    z.1.1.2 = foldCentreMark hn hc hζ hmem s := by
  obtain ⟨V, dom, φ, F, sh, -, hch, hx, he, -, -⟩ := exists_chart_near_single
    (σ := σ.toPBordSimplex) (W₀ := univ) isOpen_univ (by simpa using g) hX
  have hpt : foldPoint σ.toPBordSimplex (ζ s, s) = ψ (Pi.single p (ζ s), pointParam) :=
    ((hch.foldPoint_single hn hc inter_subset_left hx).2.1).trans he
  have hmem₀ : ((0 : ℕ → ℝ), ψ (Pi.single p (ζ s), pointParam)) ∈
      (simplexMembers σ s).base.union :=
    (mem_union_simplexMembers_iff σ).2 ⟨rfl, hpt ▸ (foldPoint_mem (hmem s)).1⟩
  rw [Continuous.label_simplexMembers_of_mem σ hmem₀, Option.some.injEq] at hz
  rw [← hz]
  refine congrArg (fun w : Labels.PathSpace (markProj π (Mark k n)) ↦ w.1.1.2)
    (σ.label_congr (Prod.ext ?_ rfl))
  show toEuclid _ _ = euclid 0 _ ((0 : Fin 0 → ℝ), foldPoint σ.toPBordSimplex (ζ s, s))
  rw [hpt]
  refine PiLp.ext fun i ↦ ?_
  rcases i with i | i
  · exact i.elim0
  · rfl

section Smooth

variable {S : SSet.{0}} {d : Fin (k + (n + 1)) → ℕ}
  (fam : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, S.obj L → LabelledSimplex (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n))) d L.unop.len)
  (hfam : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : S.obj L),
    fam (S.map f x) = (fam x).spatial f.unop.toOrderHom)
  (hcharts : ∀ ⦃L⦄ (x : S.obj L), HasMemberCharts (fam x).toPBordSimplex p)
  (centre : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, S.obj L → C(ExtSimplex L.unop.len, ℝ))
  (hcentre : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : S.obj L)
    (s : ExtSimplex L'.unop.len),
    centre (S.map f x) s = centre x (ExtSimplex.map f.unop.toOrderHom s))
  (hfold : ∀ ⦃L⦄ (x : S.obj L) s, centre x s ∈ foldSet (fam x).toPBordSimplex s)
  {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop} (hQ : IsOpenCondition Q)
  (hdata : ∀ ⦃L⦄ (x : S.obj L) s, (((s, centre x s), 0),
    foldCentreMark hn (hcharts x) (centre x).continuous (hfold x) s) ∈
      markValueSet p Q (fam x).toPBordSimplex)

/-- The marks allowed at the centres. -/
def centreAllowed ⦃L : SimplexCategoryᵒᵖ⦄ (x : S.obj L) :
    Set (ExtSimplex L.unop.len × Mark k n) :=
  {q | (((q.1, centre x q.1), 0), q.2) ∈ markValueSet p Q (fam x).toPBordSimplex}

include hfam hcentre in
/-- They are natural. -/
theorem mem_centreAllowed_map ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : S.obj L)
    (s : ExtSimplex L'.unop.len) (v : Mark k n) :
    (s, v) ∈ centreAllowed fam centre (p := p) (Q := Q) (S.map f x) ↔
      (ExtSimplex.map f.unop.toOrderHom s, v) ∈ centreAllowed fam centre (p := p) (Q := Q) x := by
  show _ ∈ markValueSet _ _ _ ↔ _ ∈ markValueSet _ _ _
  rw [mem_markValueSet_preimage_iff (σ := (fam x).toPBordSimplex) f.unop.toOrderHom
    (by rw [hfam]; rfl), hcentre]

/-- **The smooth marks near the centre marks.** -/
def centreSmoothMark ⦃L : SimplexCategoryᵒᵖ⦄ (x : S.obj L) :
    C(ExtSimplex L.unop.len, Mark k n) :=
  smoothMarkMap (fun _ x ↦ foldCentreMark hn (hcharts x) (centre x).continuous (hfold x))
    (fun _ _ f x s ↦ foldCentreMark_spatial hn (hcharts x) _ _ _ (hfam f x) _ _ _ (hcentre f x s))
    (centreAllowed fam centre (p := p) (Q := Q))
    (fun _ x ↦ (isOpen_markValueSet hQ).preimage
      (((continuous_fst.prodMk ((centre x).continuous.comp continuous_fst)).prodMk
        continuous_const).prodMk continuous_snd))
    (mem_centreAllowed_map fam hfam centre hcentre) hdata x

/-- They are natural. -/
theorem centreSmoothMark_map ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : S.obj L)
    (s : ExtSimplex L'.unop.len) :
    centreSmoothMark hn fam hfam hcharts centre hcentre hfold hQ hdata (S.map f x) s =
      centreSmoothMark hn fam hfam hcharts centre hcentre hfold hQ hdata x
        (ExtSimplex.map f.unop.toOrderHom s) :=
  smoothMark_map _ _ _ _ _ _ x f s

/-- They are smooth: covectors, product and weights. -/
theorem isSmooth_centreSmoothMark {L : SimplexCategoryᵒᵖ} (x : S.obj L) :
    let b := centreSmoothMark hn fam hfam hcharts centre hcentre hfold hQ hdata x
    (∀ a c, ExtSimplex.IsSmooth fun s ↦ (b s).1 a c) ∧
      (∀ a c, ExtSimplex.IsSmooth fun s ↦ (b s).2.1.1 a c) ∧
        ∀ a, ExtSimplex.IsSmooth fun s ↦ (b s).2.2 a :=
  exists_contDiff_smoothMark _ _ _ _ _ _ x

/-- **Zero is allowed on the way** from the centre marks to the smooth ones. -/
theorem mem_segmentValueSet_centre {L : SimplexCategoryᵒᵖ} (x : S.obj L)
    (s : ExtSimplex L.unop.len) :
    (s, 0) ∈ segmentValueSet p Q (fam x).toPBordSimplex (centre x)
      (foldCentreMark hn (hcharts x) (centre x).continuous (hfold x))
      (centreSmoothMark hn fam hfam hcharts centre hcentre hfold hQ hdata x) :=
  mem_segmentValueSet_zero fun t ↦ lineMark_smoothMark_mem
    (fun _ x ↦ foldCentreMark hn (hcharts x) (centre x).continuous (hfold x)) _
    (centreAllowed fam centre (p := p) (Q := Q)) _ _ hdata x s t

/-- **The allowed second derivatives on the way are natural.** -/
theorem mem_segmentValueSet_centre_map ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : S.obj L)
    (s : ExtSimplex L'.unop.len) (c : ℝ) :
    (s, c) ∈ segmentValueSet p Q (fam (S.map f x)).toPBordSimplex (centre (S.map f x))
        (foldCentreMark hn (hcharts (S.map f x)) (centre (S.map f x)).continuous
          (hfold (S.map f x)))
        (centreSmoothMark hn fam hfam hcharts centre hcentre hfold hQ hdata (S.map f x)) ↔
      (ExtSimplex.map f.unop.toOrderHom s, c) ∈
        segmentValueSet p Q (fam x).toPBordSimplex (centre x)
          (foldCentreMark hn (hcharts x) (centre x).continuous (hfold x))
          (centreSmoothMark hn fam hfam hcharts centre hcentre hfold hQ hdata x) :=
  mem_segmentValueSet_preimage_iff f.unop.toOrderHom (by rw [hfam]; rfl) (hcentre f x s)
    (foldCentreMark_spatial hn (hcharts x) _ _ _ (hfam f x) _ _ _ (hcentre f x s))
    (centreSmoothMark_map hn fam hfam hcharts centre hcentre hfold hQ hdata f x s)

end Smooth

end TangleGeneral.Higher

end
