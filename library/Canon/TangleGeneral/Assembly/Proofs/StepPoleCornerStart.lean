import Canon.TangleGeneral.Assembly.Proofs.StepCutMembers
import Canon.TangleGeneral.Assembly.Proofs.StepPoleAlong
import Canon.TangleGeneral.Assembly.Proofs.StepPoleCornerMove
import Canon.TangleGeneral.Assembly.Proofs.StepPoleStart
import Canon.TangleGeneral.Higher.Proofs.Pairs.CutProduct

/-!
# The start of the move of the boundary of the corner at a pole

Over a round frame the middle level of the bowls with the middle cut on the boundary of the corner
is the round sphere of squared diameter two over their intervals.  This is the start of the
homotopy of members on the cube over the boundary of the corner.

## Main results

* `TangleGeneral.Values.cutMove_zero_cutBandMembers`: **the start at a pole of the cut members.**
* `TangleGeneral.Values.cutMove_zero`: **it starts at members on the diagonal given by cut caps.**
* `TangleGeneral.Values.cutFace_zero_eq_cutProduct`: **the start is the cut cap at a round vertex.**
* `TangleGeneral.Values.sliceBord_regularCut`: **the middle level at a round frame.**
* `TangleGeneral.Values.cutFace_zero_direction`: **its labels are the directions of the cut caps.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open HigherCat hiding cellIndex
open TangleGeneral.Labels
open TangleGeneral.Higher (CapFrames startDir smoothFrameSet framesOf toSimplex_val frameDir
  rowFrameSet shearedFrames regularCut regularCut_top cutIntervals cutBowlFamily Member Sheet
  cut_mem_corner cut_values)
open TangleGeneral.Slices (spanMiddle sliceBord atTime atTime_spanMiddle_mem_boxFamily)
open CobordismGeneral.Generation (cubePairIndex cubeFaces)
open CobordismLow.Local (cornerBoundary)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Values

variable {c m : ℕ} {S : SSet.{0}}
  (ι : S ⟶ (rowFrameSet (c + 1) (m + 1) (0 : Fin (m + 2)) : SSet.{0})) {L : SimplexCategoryᵒᵖ}
  (x : S.obj L) {f : CapFrames (c + 1) (m + 1)}
  {e : EuclideanSpace ℝ (Fin (m + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 2))}
  (hx : ∀ s : ExtSimplex L.unop.len,
    frameDir ((ι ≫ shearedFrames (0 : Fin (m + 2))).app L x).1 s.1 = startDir f)
  (he : IsRoundStart f e) {d : (Fin (c + 1 + (m + 1 + 1)) → SimplexCategory)ᵒᵖ}
  (z : ((shape (cubeFaces (c + 1 + m) cornerBoundary)).toDiagram.obj d).obj L)

/-- A face over both intervals of the time misses the sphere. -/
theorem cutRound_eq_empty_of_both {g : d.unop ⟶ cubePairIndex (c + 1 + m)}
    (hg : labelledFace g.op ∈ cubeFaces (c + 1 + m) cornerBoundary) {l : ℕ}
    (θ : Fin (l + 1) → ℝ)
    (h₀ : ((g (Fin.last (c + 1 + m + 1))).toOrderHom 0 : ℕ) = 0)
    (h₁ : ((g (Fin.last (c + 1 + m + 1))).toOrderHom (Fin.last _) : ℕ) ≠ 0) :
    ((cutRoundSimplex (isCutRound_cutWindows c m θ)).reindex (cutSelect g)).M = ∅ := by
  let ax : Fin (c + 1 + (m + 1)) := ⟨c + 1 + m, by omega⟩
  obtain ⟨h, hne⟩ := cut_single hg (i := ax.castSucc) (i' := Fin.last (c + 1 + m + 1)) rfl rfl
    h₀ h₁
  exact reindex_cutRoundSimplex_M_eq_empty _ _ ax h
    (cutWindows_miss θ _ _ fun hh ↦ hne hh.2)

include hx he in
/-- **The middle level at a round frame is the round sphere over the intervals with the middle
cut.** -/
theorem sliceBord_regularCut :
    sliceBord (((regularCut ι).app d).app L (z, x)).1.toPBordSimplex
        (((regularCut ι).app d).app L (z, x)).2 =
      (cutFace (d := d) z.1.unop fun _ : Fin (L.unop.len + 1) ↦ 0).toPBordSimplex := by
  let σ := (((regularCut ι).app d).app L (z, x)).1
  let g : d.unop ⟶ cubePairIndex (c + 1 + m) := z.1.unop
  let t : Fin (c + 1 + m + 2) := Fin.last (c + 1 + m + 1)
  let μ := spanMiddle (σ.I (Fin.last (c + 1 + (m + 1))))
  have hI : ∀ i : Fin (c + 1 + (m + 1)), σ.I i.castSucc =
      (cutWindows (c + 1 + m) (fun _ : Fin (L.unop.len + 1) ↦ (0 : ℝ)) i.castSucc).reindex
        (cutSelect g i) := fun i ↦ by
    rw [cutWindows_zero]
    rfl
  have htop : ∀ y, atTime μ y ∈ σ.M → ∀ q, ((g t).toOrderHom q : ℕ) = 1 :=
    fun y hy q ↦ regularCut_top ι (z, x) ⟨_, hy⟩ q
  have hμ : (∀ q, ((g t).toOrderHom q : ℕ) = 1) → ∀ s, μ s = 2 := fun hq s ↦ by
    show ((cutIntervals (c + 1 + m) L.unop.len t).a ((g t).toOrderHom 0) s +
      (cutIntervals (c + 1 + m) L.unop.len t).b ((g t).toOrderHom (Fin.last _)) s) / 2 = 2
    simp [cutIntervals, hq, t]
    norm_num
  by_cases h : ((g t).toOrderHom (Fin.last _) : ℕ) = 0
  · rw [cutFace_of_eq_zero g _ h]
    exact PBordSimplex.ext (funext hI) (Set.eq_empty_of_forall_notMem fun y hy ↦
      zero_ne_one (h.symm.trans (htop y hy _)))
  rw [cutFace_of_ne_zero g _ h]
  refine PBordSimplex.ext (funext hI) (Set.ext fun y ↦ ?_)
  have hbox₀ : ((y.2 ∈ boxFamily fun i : Fin (c + 1 + (m + 1)) ↦ σ.I i.castSucc) ↔
      y.2 ∈ boxFamily fun i : Fin (c + 1 + (m + 1)) ↦ (cutWindows (c + 1 + m)
        (fun _ : Fin (L.unop.len + 1) ↦ (0 : ℝ)) i.castSucc).reindex (cutSelect g i)) := by
    rw [funext hI]
  have hmem : atTime μ y ∈ σ.M ↔ (y.2 ∈ boxFamily fun i : Fin (c + 1 + (m + 1)) ↦ σ.I i.castSucc) ∧
      ∃ τ, y.2.1 = startDir f τ ∧ μ y.2.2 = 4 * ∑ i, startDir f τ i ^ 2 := by
    have hb := atTime_spanMiddle_mem_boxFamily (d := c + 1 + (m + 1)) (x := y) σ.I
    constructor
    · intro hm
      obtain ⟨hbox, τ, hτ⟩ := (Sheet.mem_carrier_iff _).1 hm
      refine ⟨hb.1 hbox, τ, funext fun i ↦ ?_, ?_⟩
      · have h' := congrFun hτ i.castSucc
        rw [Member.sheet_path_castSucc] at h'
        rw [← hx y.2.2]
        exact (Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ i).symm.trans h'
      · have h' := congrFun hτ (Fin.last (c + 1 + (m + 1)))
        rw [Member.sheet_path_last] at h'
        rw [← hx y.2.2]
        exact (Fin.snoc_last (α := fun _ ↦ ℝ) _ _).symm.trans h'
    · rintro ⟨hbox, τ, hτ, hh⟩
      refine (Sheet.mem_carrier_iff _).2 ⟨hb.2 hbox, τ, funext fun i ↦ ?_⟩
      induction i using Fin.lastCases with
      | last =>
        refine Eq.trans ?_ (Member.sheet_path_last _ _).symm
        refine (Fin.snoc_last (α := fun _ ↦ ℝ) _ _).trans (hh.trans ?_)
        rw [← hx y.2.2]
        rfl
      | cast i =>
        refine Eq.trans ?_ (Member.sheet_path_castSucc _ _ i).symm
        refine (Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ i).trans ((congrFun hτ i).trans ?_)
        rw [← hx y.2.2]
        rfl
  refine (show y ∈ (sliceBord σ.toPBordSimplex _).M ↔ _ from hmem).trans ?_
  have hr : poleDiameter (fun _ : Fin (L.unop.len + 1) ↦ (0 : ℝ)) y.2.2.1 = 2 := by
    simp [poleDiameter, poleStage, Real.smoothTransition.zero]
  change _ ↔ IsZero (fun i : Fin (c + 1 + (m + 1)) ↦ cutWindows (c + 1 + m)
    (fun _ : Fin (L.unop.len + 1) ↦ (0 : ℝ)) i.castSucc)
      (roundEqn c (poleDiameter fun _ ↦ 0)) y.2 ∧ _
  constructor
  · rintro ⟨hb, τ, hτ, hh⟩
    have h2 := hμ (htop y (hmem.2 ⟨hb, τ, hτ, hh⟩)) y.2.2
    obtain ⟨h₀, h₁⟩ := (exists_startDir_iff he y.2.1).1 ⟨τ, hτ, hh.symm.trans h2⟩
    exact ⟨⟨h₀, by rw [roundEqn_eq, hr]; linarith,
      boxFamily_reindex_subset _ _ (hbox₀.1 hb)⟩, hbox₀.1 hb⟩
  · rintro ⟨⟨h₀, h₁, hw⟩, hb⟩
    have hq : ∀ q, ((g t).toOrderHom q : ℕ) = 1 := by
      have hle : ∀ q, ((g t).toOrderHom q : ℕ) ≤ 1 := fun q ↦
        (cut_values (cut_mem_corner (g := g) z.2) t q).1 (by simp [t])
      intro q
      refine le_antisymm (hle q) (Nat.one_le_iff_ne_zero.2 fun hq ↦ ?_)
      refine Set.eq_empty_iff_forall_notMem.1 (cutRound_eq_empty_of_both z.2
        (fun _ : Fin (L.unop.len + 1) ↦ (0 : ℝ)) (Nat.le_zero.1 ((Fin.le_def.1
          ((g t).toOrderHom.monotone (Fin.zero_le q))).trans hq.le)) h) y ?_
      exact ⟨⟨h₀, h₁, hw⟩, hb⟩
    rw [roundEqn_eq, hr] at h₁
    obtain ⟨τ, hτ, hsq⟩ := (exists_startDir_iff he y.2.1).2 ⟨h₀, by linarith⟩
    exact ⟨hbox₀.2 hb, τ, hτ, (hμ hq _).trans hsq.symm⟩

/-- At the start the label of a point is its direction. -/
theorem cutFace_zero_label (g : d.unop ⟶ cubePairIndex (c + 1 + m)) {l : ℕ}
    (q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (c + 1 + (m + 1))) × ExtSimplex l)
    (hq : q.1 ∈ fibre (cutFace g fun _ : Fin (l + 1) ↦ 0).M q.2)
    (h : (Real.sqrt 2)⁻¹ • sphereDirection (c := c) (m := m + 1) q.1 ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :
    (cutFace g fun _ : Fin (l + 1) ↦ 0).label ⟨q, hq⟩ =
      sphereLabel c (m + 1) ⟨_, h⟩ := by
  by_cases hne : ((g (Fin.last (c + 1 + m + 1))).toOrderHom (Fin.last _) : ℕ) = 0
  · rw [cutFace_of_eq_zero g _ hne] at hq
    exact hq.elim
  have e := cutFace_of_ne_zero g (fun _ : Fin (l + 1) ↦ (0 : ℝ)) hne
  have hr : ((cutRoundSimplex (isCutRound_cutWindows c m fun _ : Fin (l + 1) ↦ (0 : ℝ))).reindex
      (cutSelect g)).label ⟨q, e ▸ hq⟩ = sphereLabel c (m + 1) ⟨_, h⟩ := by
    refine congrArg (sphereLabel c (m + 1)) (Subtype.ext ?_)
    change (Real.sqrt (poleDiameter _ q.2.1))⁻¹ • sphereDirection q.1 = _
    simp [poleDiameter, poleStage, Real.smoothTransition.zero]
  exact (label_eq_of_eq e q hq (e ▸ hq)).trans hr

/-- Frames read at the points of a simplex over a vertex are those of the vertex. -/
theorem frameDir_vertexSimplex (t : (smoothFrameSet (c + 1) (m + 1) : SSet.{0}) _⦋0⦌)
    (L : SimplexCategoryᵒᵖ) (s : ExtSimplex L.unop.len) :
    frameDir (Glued.vertexSimplex t L).1 s.1 = startDir (poleFrame t) :=
  (congrArg (fun u ↦ startDir (framesOf (Glued.vertexSimplex t L) u)) (toSimplex_val s)).trans
    (congrArg (fun u ↦ startDir (framesOf t u))
      (Subsingleton.elim (ExtSimplex.map _ s) (extPoint 0)))

include he in
/-- **The label of a point of the round sphere is the direction of the cut cap, carried to the round
one.** -/
theorem cutFace_zero_direction
    (hf : ∀ s : ExtSimplex L.unop.len, framesOf (Higher.cutFrames ι (z, x)) s = f)
    (q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (c + 1 + (m + 1))) × ExtSimplex L.unop.len)
    (hq : q.1 ∈ fibre (cutFace (d := d) z.1.unop fun _ : Fin (L.unop.len + 1) ↦ 0).M q.2)
    (hq' : q.1 ∈ fibre (sliceBord (Higher.cutFace ι (z, x)).toPBordSimplex
      (Higher.isRegular_cutFace ι (z, x))).M q.2) :
    (cutFace (d := d) z.1.unop fun _ : Fin (L.unop.len + 1) ↦ 0).label ⟨q, hq⟩ =
      sphereLabel c (m + 1) (roundMap e
        (Higher.capDirection (Higher.isRegular_topFace (Higher.cutFrames ι (z, x)))
          Higher.exists_topSelection (Higher.cutInTop ι (z, x) ⟨q, hq'⟩)).2) := by
  let g₀ : (op (poleCell c m)).unop ⟶ poleCell c m :=
    fun i ↦ SimplexCategory.Hom.mk (Higher.topSelection (c + 1) (m + 1) i)
  have h := roundMap_capDirection (d := op (poleCell c m)) (Higher.cutFrames ι (z, x)) hf he g₀
    (Higher.isRegular_topFace _) Higher.exists_topSelection (Higher.cutInTop ι (z, x) ⟨q, hq'⟩)
  exact (cutFace_zero_label z.1.unop q hq
    (h ▸ (roundMap e _).2)).trans (congrArg (sphereLabel c (m + 1)) (Subtype.ext h.symm))

omit x hx z in
/-- A simplex at a vertex is the image of that of degree zero. -/
theorem map_vertexSimplex_of_eq {t : (smoothFrameSet (c + 1) (m + 1) : SSet.{0}) _⦋0⦌}
    {x' : (smoothFrameSet (c + 1) (m + 1) : SSet.{0}).obj L}
    (h : x' = Glued.vertexSimplex t L) :
    (smoothFrameSet (c + 1) (m + 1) : SSet.{0}).map (L.unop.const ⦋0⦌ 0).op
      (Glued.vertexSimplex t (op ⦋0⦌)) = x' :=
  (Glued.vertexSimplex_map t _).trans h.symm

variable {r : S _⦋0⦌} {t : (smoothFrameSet (c + 1) (m + 1) : SSet.{0}) _⦋0⦌}
  (ht : (ι ≫ shearedFrames (0 : Fin (m + 2))).app (op ⦋0⦌) r = t)
  (he' : IsRoundStart (poleFrame t) e)

include ht he' in
/-- **At a round vertex the start is the middle level of the cut cap**, read through the comparison
of the spheres. -/
theorem cutFace_zero_eq_cutProduct :
    cutFace (d := d) z.1.unop (fun _ : Fin (L.unop.len + 1) ↦ 0) =
      ((poleComparison he').app ((Slices.forgetTime (c + 1) (m + 1)).obj d)).app L
        ((((Labelled.map (a' := pathStart (extSlicePlanes (smoothFrameSet (c + 1) (m + 1)).ι
              Higher.capBandPlanes t))
            (pathMap ContinuousMap.snd fun w ↦
              (extBandPlanes_vertexSimplex (smoothFrameSet (c + 1) (m + 1)).ι Higher.capBandPlanes
                t ⦋0⦌ w).symm) fun _ ↦ rfl).app ((Slices.forgetTime (c + 1) (m + 1)).obj d)).app L
          (((Labelled.map (a' := pathStart (extBandPlanes (smoothFrameSet (c + 1) (m + 1)).ι
              Higher.capBandPlanes (Glued.vertexSimplex t (op ⦋0⦌))))
            (pathMap (extBandAffine (Higher.CapSphere (m + 1)) (L.unop.const ⦋0⦌ 0))
              fun w ↦ extBandPlanes_affine (smoothFrameSet (c + 1) (m + 1)).ι Higher.capBandPlanes
                (L.unop.const ⦋0⦌ 0).op (map_vertexSimplex_of_eq
                  (Glued.app_vertexSimplex r ht L)) w) fun _ ↦ rfl).app
              ((Slices.forgetTime (c + 1) (m + 1)).obj d)).app L
            (Higher.cutProduct ι (z, Glued.vertexSimplex r L))))) := by
  let x₀ : S.obj L := Glued.vertexSimplex r L
  have hv : Higher.cutFrames ι (z, x₀) = Glued.vertexSimplex t L := Glued.app_vertexSimplex r ht L
  have hd : ∀ s : ExtSimplex L.unop.len,
      frameDir ((ι ≫ shearedFrames (0 : Fin (m + 2))).app L x₀).1 s.1 = startDir (poleFrame t) :=
    fun s ↦ by rw [show (ι ≫ shearedFrames (0 : Fin (m + 2))).app L x₀ = _ from hv]
               exact frameDir_vertexSimplex t L s
  have hf : ∀ s : ExtSimplex L.unop.len, framesOf (Higher.cutFrames ι (z, x₀)) s = poleFrame t :=
    fun s ↦ by rw [hv]
               exact congrArg (framesOf t) (Subsingleton.elim (ExtSimplex.map _ s) (extPoint 0))
  refine LabelledSimplex.ext_label (sliceBord_regularCut ι x₀ hd he' z).symm fun q hq hq' ↦ ?_
  refine (cutFace_zero_direction ι x₀ he' z hf q hq hq').trans ?_
  refine Subtype.ext (Prod.ext rfl (congrArg (ContinuousMap.const unitInterval) ?_))
  refine (spherePlane_roundMap he' _).trans ?_
  exact congrArg (fun u ↦ Higher.capBandPlanes (u, (Higher.capDirection
    (Higher.isRegular_topFace (Higher.cutFrames ι (z, x₀))) Higher.exists_topSelection
      (Higher.cutInTop ι (z, x₀) ⟨q, hq'⟩)).2)) (hf _).symm

omit x hx z in
/-- Two operators ending at the point of degree zero act on the band as one. -/
theorem timedBandLabels_map_zero {k n : ℕ} {T : SSet.{0}} {P B : Type} [TopologicalSpace P]
    [TopologicalSpace B] (q : T ⟶ ContinuousMap.yonedaPresheaf extSimplexTop P)
    (π : C(P × B, Descent.Planes 0 k n)) {l : SimplexCategoryᵒᵖ} {y : T.obj l}
    {y' : T _⦋0⦌} {t₀ : T _⦋0⦌} (f : Glued.element y ⟶ Glued.element y')
    (g : Glued.element y' ⟶ Glued.element t₀)
    {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
    (u : (((timedBandLabels q π).obj (Glued.element y)).obj d).obj l)
    (h : T.map (l.unop.const ⦋0⦌ 0).op t₀ = y) :
    (((timedBandLabels q π).map g).app d).app l ((((timedBandLabels q π).map f).app d).app l u) =
      (((timedBandLabels q π).map (Glued.elementMap (l.unop.const ⦋0⦌ 0).op h)).app d).app l u := by
  rw [show Glued.elementMap (l.unop.const ⦋0⦌ 0).op h = f ≫ g from
    Quiver.Hom.unop_inj (Subtype.ext (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    ((timedBandLabels q π).map_comp f g) d) l) u).symm

omit x hx z in
include he' in
/-- **The homotopy starts at members on the diagonal given by the cut caps**, read at a round
vertex through the comparison of the spheres. -/
theorem cutMove_zero
    (cv : ∀ (K : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ),
      (((cube (c + 1 + m)).obj (shape cornerBoundary).toDiagram).obj K).obj l → ∀ y : S.obj l,
        ((((CategoryOfElements.map (ι ≫ shearedFrames (0 : Fin (m + 2)))).op ⋙
          timedBandLabels (k := c + 1) (n := m + 1) (smoothFrameSet (c + 1) (m + 1)).ι
            Higher.capBandPlanes).obj (Glued.element y)).obj K).obj l)
    (hL : ∀ K {l l' : SimplexCategoryᵒᵖ} (a : l ⟶ l')
        (w : (((cube (c + 1 + m)).obj (shape cornerBoundary).toDiagram).obj K).obj l)
        (y : S.obj l),
      ((((CategoryOfElements.map (ι ≫ shearedFrames (0 : Fin (m + 2)))).op ⋙
          timedBandLabels (k := c + 1) (n := m + 1) (smoothFrameSet (c + 1) (m + 1)).ι
            Higher.capBandPlanes).obj (Glued.element y)).obj K).map a (cv K l w y) =
        ((((CategoryOfElements.map (ι ≫ shearedFrames (0 : Fin (m + 2)))).op ⋙
          timedBandLabels (k := c + 1) (n := m + 1) (smoothFrameSet (c + 1) (m + 1)).ι
            Higher.capBandPlanes).map (Glued.elementMap a rfl)).app K).app l'
          (cv K l' ((((cube (c + 1 + m)).obj (shape cornerBoundary).toDiagram).obj K).map a w)
            (S.map a y)))
    (hK : ∀ {K K'} (a : K ⟶ K') l
        (w : (((cube (c + 1 + m)).obj (shape cornerBoundary).toDiagram).obj K).obj l)
        (y : S.obj l),
      ((((CategoryOfElements.map (ι ≫ shearedFrames (0 : Fin (m + 2)))).op ⋙
          timedBandLabels (k := c + 1) (n := m + 1) (smoothFrameSet (c + 1) (m + 1)).ι
            Higher.capBandPlanes).obj (Glued.element y)).map a).app l (cv K l w y) =
        cv K' l ((((cube (c + 1 + m)).obj (shape cornerBoundary).toDiagram).map a).app l w) y)
    (hc : ∀ K l w y, (cv K l w y).1 = Higher.cutProduct ι (cornerFace c m w, y))
    (d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ) :
    SSet.ι₀ ≫ (cutMove c m).app d =
      (poleMemberAlong (smoothFrameSet (c + 1) (m + 1)).ι Higher.capBandPlanes
          (Glued.diagonalMembers _ cv hL hK) r ht ≫
        Functor.whiskerLeft (Slices.forgetTime (c + 1) (m + 1)) (poleComparison he')).app d := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_
  rw [comp_whiskerLeft_app]
  let θ : op ⦋0⦌ ⟶ l := (SSet.stdSimplex.objEquiv
    ((SSet.const (X := ((cube (c + 1 + m)).obj (shape cornerBoundary).toDiagram).obj d)
      (SSet.stdSimplex.obj₀Equiv.symm 0)).app l w : (Δ[0] : SSet.{0}).obj l)).op
  refine Eq.trans ((congrArg (cutFace (d := d) (cornerFace c m w).1.unop)
    (funext fun _ ↦ Nat.cast_zero)).trans
      (cutFace_zero_eq_cutProduct ι (cornerFace c m w) ht he')) ?_
  refine congrArg (((poleComparison he').app _).app l) ?_
  have hθ : S.map θ (Glued.vertexSimplex r (op ⦋0⦌)) = Glued.vertexSimplex r l :=
    Glued.vertexSimplex_map r θ
  refine congrArg ((((Labelled.map (pathMap ContinuousMap.snd fun w ↦
    (extBandPlanes_vertexSimplex (smoothFrameSet (c + 1) (m + 1)).ι Higher.capBandPlanes t ⦋0⦌
      w).symm) fun _ ↦ rfl)).app _).app l) ?_
  refine Eq.trans ?_ (congrArg (fun u ↦ (((((timedBandLabels (k := c + 1) (n := m + 1)
    (smoothFrameSet (c + 1) (m + 1)).ι Higher.capBandPlanes).map
      (Glued.vertexLabelMap r ht (op ⦋0⦌))).app d).app l u)).1)
    (Glued.diagonalValue_eq _ cv w θ hθ)).symm
  have hy := hc d l w (Glued.vertexSimplex r l)
  refine Eq.trans ?_ (congrArg Prod.fst (timedBandLabels_map_zero (smoothFrameSet (c + 1)
    (m + 1)).ι Higher.capBandPlanes _ _ (cv d l w (Glued.vertexSimplex r l))
      (map_vertexSimplex_of_eq (Glued.app_vertexSimplex r ht l)))).symm
  exact congrArg ((((Labelled.map (pathMap (extBandAffine (Higher.CapSphere (m + 1))
    (l.unop.const ⦋0⦌ 0)) _) _)).app _).app l) hy.symm

omit x hx z in
include he' in
/-- **The homotopy starts at the pole of the members with the middle cut**, read through the
comparison of the spheres. -/
theorem cutMove_zero_cutBandMembers (d : (Fin (c + 1 + m + 2) → SimplexCategory)ᵒᵖ) :
    SSet.ι₀ ≫ (cutMove c m).app d =
      (poleMemberAlong (smoothFrameSet (c + 1) (m + 1)).ι Higher.capBandPlanes
          (Higher.cutBandMembers ι) r ht ≫
        Functor.whiskerLeft (Slices.forgetTime (c + 1) (m + 1)) (poleComparison he')).app d :=
  cutMove_zero ι ht he' _ _ _ (fun _ _ _ _ ↦ rfl) d

end TangleGeneral.Values

end
