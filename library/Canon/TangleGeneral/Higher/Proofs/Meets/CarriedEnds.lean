import Canon.TangleGeneral.Higher.Proofs.Classes.FrameGenerators
import Canon.TangleGeneral.Higher.Proofs.Meets.LinearImage
import Canon.TangleGeneral.Higher.Proofs.Meets.OldPath
import Canon.TangleGeneral.Higher.Proofs.Meets.SqueezePath
import Canon.TangleGeneral.Higher.Proofs.Meets.SqueezedPoints
import Canon.TangleGeneral.Higher.Proofs.Pairs.AxisPoints
import Canon.TangleGeneral.Higher.Proofs.Pairs.BirthCells

/-!
# The ends of carried models

When at each parameter the points of a member are the images of those of another by an invertible
linear map keeping the last time, and the two have the same horizontal points in the boxes, the
first meets a class of data with some marks exactly when the second meets it with the marks carried
back, and every mark is carried from one.  So what holds of a flat birth member with any marks
holds of a member over squeezed planes with the same height: the moved models of the step of births
have the ends of the flat ones, with any marks.

## Main results

* `TangleGeneral.Higher.Member.movingValue_mem_classCondition_iff_of_linearImage`: **classes of
  linear images, both ways.**
* `TangleGeneral.Higher.Member.IsFlatBirth.mem_linearImage`, `not_mem_linearImage`: **what holds of
  a flat birth with any marks holds of its moved member.**
* `TangleGeneral.Higher.Member.IsFlatBirth.not_mem_of_concave`: a concave point in the box is new.
* `TangleGeneral.Higher.not_mem_linearImage_upperLeft`, `not_mem_linearImage_bend_start`,
  `linearImage_bend_mem_finish`, `not_mem_linearImage_bend_middle`: **the ends of moved models.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherBord HigherTangle
open CobordismGeneral
open CobordismGeneral.Generation (cubeIndex cubePairIndex cubeRegion cubeCell_le)
open HigherCat (extSimplexTop)
open TangleGeneral.Continuous (markedSub markedTangles movingMark movingValue)
open TangleGeneral.Generation (pathEnds pairIntervals contDiff_edgeTime)
open TangleGeneral.Labels (baseMap ofTang)
open TangleGeneral.Values (shape shapeMap corepToRepresentable)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

namespace Member

/-- Marks carried by a continuous family of invertible maps come from continuous marks. -/
theorem exists_mark_carried {l : ℕ}
    {B : ExtSimplex l → (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    (hB : Continuous B) (hu : ∀ s, IsUnit (B s)) (v' : C(ExtSimplex l, Mark k n)) :
    ∃ v : C(ExtSimplex l, Mark k n),
      ∀ s, v' s = (markTwistAction k n).act (timesEuclid (B s)) (v s) := by
  have hinv : Continuous fun s ↦ Ring.inverse (B s) := continuous_iff_continuousAt.2 fun s ↦ by
    refine ContinuousAt.comp (g := Ring.inverse) (f := B) ?_ hB.continuousAt
    rw [← (hu s).unit_spec]
    exact NormedRing.inverse_continuousAt _
  have hu' : ∀ s, IsUnit (timesEuclid (Ring.inverse (B s))) := fun s ↦
    isUnit_timesEuclid (isUnit_ringInverse.2 (hu s))
  refine ⟨⟨fun s ↦ (markTwistAction k n).act (timesEuclid (Ring.inverse (B s))) (v' s),
    (markTwistAction k n).continuous_act
      (continuous_const.clm_comp (hinv.clm_comp continuous_const)) hu' v'.continuous⟩, fun s ↦ ?_⟩
  show v' s = (markTwistAction k n).act _ ((markTwistAction k n).act _ (v' s))
  rw [(markTwistAction k n).act_act _ _ (hu' s) (isUnit_timesEuclid (hu s)), timesEuclid_mul,
    Ring.mul_inverse_cancel _ (hu s), timesEuclid_one, (markTwistAction k n).act_one]

variable {d d' : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {M M' : Member k n L.unop.len} {I : ∀ i, IntSimplex (d.unop i).len L.unop.len}
  {J : ∀ i, IntSimplex (d'.unop i).len L.unop.len}
  (hI : M.sheet.IsPlaced I) (hJ : M'.sheet.IsPlaced J)
  {B : ExtSimplex L.unop.len → (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  (hu : ∀ s, IsUnit (B s))
  (hlast : ∀ s y, B s y (Fin.natAdd k (Fin.last n)) = y (Fin.natAdd k (Fin.last n)))
  (hpath : ∀ τ (s : ExtSimplex L.unop.len),
    M'.sheet.path (τ, s.1) = B s (M.sheet.path (τ, s.1)))
  (hheight : M'.height = M.height)
  (hbox : ∀ τ (s : ExtSimplex L.unop.len), M.slope (τ, s.1) = 0 →
    ((M'.sheet.path (τ, s.1), s) ∈ boxFamily J ↔ (M.sheet.path (τ, s.1), s) ∈ boxFamily I))

include hu hlast hpath hheight hbox

/-- **Classes of linear images, both ways**, for the marks carried. -/
theorem movingValue_mem_classCondition_iff_of_linearImage
    {Q : CriticalData (n + 1) → Prop} {hQ : IsScaleInvariant Q}
    (v v' : C(ExtSimplex L.unop.len, Mark k n))
    (hv : ∀ s, v' s = (markTwistAction k n).act (timesEuclid (B s)) (v s)) :
    (markedSub (classCondition k Q hQ) (baseMap 0 k (n + 1))).Mem (K := d') (l := L)
        (movingValue v' (((ofTang 0 k (n + 1)).app d').app L (M'.sheet.tangle hJ))) ↔
      (markedSub (classCondition k Q hQ) (baseMap 0 k (n + 1))).Mem (K := d) (l := L)
        (movingValue v (((ofTang 0 k (n + 1)).app d).app L (M.sheet.tangle hI))) := by
  have hs : ∀ q, M'.slope q = M.slope q := fun q ↦ by rw [Member.slope, Member.slope, hheight]
  have hback : ∀ s y, Ring.inverse (B s) (B s y) = y := fun s y ↦
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu s)) y
  have hforth : ∀ s y, B s (Ring.inverse (B s) y) = y := fun s y ↦
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hu s)) y
  constructor
  · refine tangle_movingMark_mem_classCondition_of_linearImage (M := M') (M' := M) hJ hI
      (B := fun s ↦ Ring.inverse (B s)) (fun s ↦ isUnit_ringInverse.2 (hu s))
      (fun τ s ↦ by rw [hpath, hback])
      (fun τ s h ↦ (em (M.slope (τ, s.1) = 0)).imp (fun h0 ↦ (hbox τ s h0).2 h) id)
      (fun s y ↦ ?_) v' v fun s ↦ ?_
    · conv_rhs => rw [← hforth s y, hlast]
    · rw [hv, (markTwistAction k n).act_act _ _ (isUnit_timesEuclid (hu s))
        (isUnit_timesEuclid (isUnit_ringInverse.2 (hu s))),
        timesEuclid_mul, Ring.inverse_mul_cancel _ (hu s), timesEuclid_one,
        (markTwistAction k n).act_one]
  · exact tangle_movingMark_mem_classCondition_of_linearImage hI hJ hu hpath
      (fun τ s h ↦ (em (M.slope (τ, s.1) = 0)).imp (fun h0 ↦ (hbox τ s h0).1 h)
        fun h0 ↦ by rwa [hs]) hlast v v' hv

end Member

/-! ### Flat births and their moved members -/

namespace Member.IsFlatBirth

variable {d : (Fin (k + (n + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {M : Member k (n + 1) L.unop.len} {p : Fin (n + 2)}
  {μ : ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ} {I : ∀ i, IntSimplex (d.unop i).len L.unop.len}

/-- **A concave critical point in the box keeps a tangle outside** a class within the step after
the index of the axis, with any marks. -/
theorem not_mem_of_concave (h : M.IsFlatBirth p μ) (hμ : ContDiff ℝ ∞ μ)
    (hI : M.sheet.IsPlaced I) (g : C(ExtSimplex L.unop.len, Mark k (n + 1)))
    {Q : CriticalData (n + 2) → Prop} {hQ : IsScaleInvariant Q}
    (hQp : ∀ J, Q J → J.IsInFiltration ((p : ℕ) + 1)) {s : ExtSimplex L.unop.len} {X : ℝ}
    (hd : deriv (fun t ↦ μ (t, s.1)) X = 0) (hd' : deriv (deriv fun t ↦ μ (t, s.1)) X < 0)
    (hbox : (axisPoint (k + n) X (μ (X, s.1)), s) ∈ boxFamily I) :
    ¬ (markedSub (classCondition k Q hQ) (baseMap 0 k (n + 2))).Mem (K := d) (l := L)
      (movingValue g (((ofTang 0 k (n + 2)).app d).app L (M.sheet.tangle hI))) := by
  intro hmem
  rw [← unmarked_newMarking (G₀ := classCondition k Q hQ)
    (isGoodOffHorizontal_classCondition _ _)] at hmem
  exact hmem (axisPoint (k + n) X (μ (X, s.1))) s
    ⟨(h.isPoint_horizontal_iff hμ hI (g s)).2 ⟨X, hd, rfl, hbox⟩,
      h.isBadAt_of_concave hμ hI g hQp hd hd' hbox⟩

variable {A : (Fin (L.unop.len + 1) → ℝ) × ℝ → (Fin (k + (n + 1)) → ℝ) →L[ℝ]
    (Fin (k + (n + 1)) → ℝ)}
  {u : (Fin (L.unop.len + 1) → ℝ) → ℝ} {hIu : ∀ y, u y ∈ Icc (0 : ℝ) 1}
  {hA : ContDiff ℝ ∞ A} {hu : ∀ w, IsUnit (A w)} {h₀ : ∀ y, A (y, 0) = 1} {hc : ContDiff ℝ ∞ u}
  (hM : M.IsFlatBirth p μ) (hμ : ContDiff ℝ ∞ μ)
  (hsq : (M.linearImage A hIu hA hu h₀ hc).IsSqueezedBirth p μ fun s ↦ M.dir s.1)
  (hP : IsPairPlaced (j := k + n) I μ) (hI : (M.linearImage A hIu hA hu h₀ hc).sheet.IsPlaced I)
  {Q : CriticalData (n + 2) → Prop} {hQ : IsScaleInvariant Q}
  (g : C(ExtSimplex L.unop.len, Mark k (n + 1)))

include hM hμ hsq hP

/-- **The moved member is in a class exactly when the flat one is**, the marks carried back. -/
theorem exists_movingValue_mem_linearImage_iff :
    ∃ v : C(ExtSimplex L.unop.len, Mark k (n + 1)),
      (markedSub (classCondition k Q hQ) (baseMap 0 k (n + 2))).Mem (K := d) (l := L)
          (movingValue g (((ofTang 0 k (n + 2)).app d).app L
            ((M.linearImage A hIu hA hu h₀ hc).sheet.tangle hI))) ↔
        (markedSub (classCondition k Q hQ) (baseMap 0 k (n + 2))).Mem (K := d) (l := L)
          (movingValue v (((ofTang 0 k (n + 2)).app d).app L
            (M.sheet.tangle (hM.isPlaced_sheet hμ hP)))) := by
  have hB : Continuous fun s : ExtSimplex L.unop.len ↦ horizontalLift (A (s.1, u s.1)) :=
    (continuous_const.clm_comp ((hA.continuous.comp (continuous_subtype_val.prodMk
      (hc.continuous.comp continuous_subtype_val))).clm_comp continuous_const)).add continuous_const
  obtain ⟨v, hv⟩ := Member.exists_mark_carried hB (fun s ↦ isUnit_horizontalLift (hu _)) g
  exact ⟨v, Member.movingValue_mem_classCondition_iff_of_linearImage (hM.isPlaced_sheet hμ hP) hI
    (fun s ↦ isUnit_horizontalLift (hu _))
    (fun s y ↦ by rw [Fin.natAdd_last, horizontalLift_last])
    (fun τ s ↦ M.path_linearImage A hIu hA hu h₀ hc τ s.1) rfl
    (fun τ s h0 ↦ hsq.mem_boxFamily_iff hM hμ hP h0) v g hv⟩

/-- **A class of the flat member with any marks holds of the moved one.** -/
theorem mem_linearImage
    (h : ∀ v : C(ExtSimplex L.unop.len, Mark k (n + 1)),
      (markedSub (classCondition k Q hQ) (baseMap 0 k (n + 2))).Mem (K := d) (l := L)
        (movingValue v (((ofTang 0 k (n + 2)).app d).app L
          (M.sheet.tangle (hM.isPlaced_sheet hμ hP))))) :
    (markedSub (classCondition k Q hQ) (baseMap 0 k (n + 2))).Mem (K := d) (l := L)
      (movingValue g (((ofTang 0 k (n + 2)).app d).app L
        ((M.linearImage A hIu hA hu h₀ hc).sheet.tangle hI))) :=
  let ⟨v, e⟩ := hM.exists_movingValue_mem_linearImage_iff hμ hsq hP hI g
  e.2 (h v)

/-- **A class which the flat member meets with no marks is met by no moved one.** -/
theorem not_mem_linearImage
    (h : ∀ v : C(ExtSimplex L.unop.len, Mark k (n + 1)),
      ¬ (markedSub (classCondition k Q hQ) (baseMap 0 k (n + 2))).Mem (K := d) (l := L)
        (movingValue v (((ofTang 0 k (n + 2)).app d).app L
          (M.sheet.tangle (hM.isPlaced_sheet hμ hP))))) :
    ¬ (markedSub (classCondition k Q hQ) (baseMap 0 k (n + 2))).Mem (K := d) (l := L)
      (movingValue g (((ofTang 0 k (n + 2)).app d).app L
        ((M.linearImage A hIu hA hu h₀ hc).sheet.tangle hI))) :=
  let ⟨v, e⟩ := hM.exists_movingValue_mem_linearImage_iff hμ hsq hP hI g
  fun hm ↦ h v (e.1 hm)

end Member.IsFlatBirth

/-! ### The ends of the moved models -/

variable {m : ℕ} {p : Fin (m + 2)} {S : SSet.{0}}

section Upper

variable {E : MemberFamily k (m + 1) S}
  (hE : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L),
    (E.member z).IsFlatBirth p (pairAxisProfile true fun _ ↦ 0))
  {A : ∀ {L : SimplexCategoryᵒᵖ}, S.obj L → (Fin (L.unop.len + 1) → ℝ) × ℝ →
    (Fin (k + (m + 1)) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ)}
  {hA : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), ContDiff ℝ ∞ (A z)}
  {hu : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) w, IsUnit (A z w)}
  {h₀ : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) y, A z (y, 0) = 1}
  {hAmap : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : S.obj L)
    (s : ExtSimplex L'.unop.len) (t : ℝ),
    A (S.map φ z) (s.1, t) = A z ((ExtSimplex.map φ.unop.toOrderHom s).1, t)}
  {u : ∀ {L : SimplexCategoryᵒᵖ}, S.obj L → (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {hIu : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) y, u z y ∈ Icc (0 : ℝ) 1}
  {hc : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), ContDiff ℝ ∞ (u z)}
  {humap : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : S.obj L)
    (s : ExtSimplex L'.unop.len), u (S.map φ z) s.1 = u z (ExtSimplex.map φ.unop.toOrderHom s).1}
  (hP : (E.linearImage A hA hu h₀ hAmap u hIu hc humap).IsPlacedOver
    (pairIntervals (𝟙 (cubePairIndex (k + m))))
    ((shape (cubeRegion (k + m))).ι ≫ corepToRepresentable _))
  (g : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (m + 1)))

include hE

/-- **The upper left box of moved configurations is new**, with any marks. -/
theorem not_mem_linearImage_upperLeft {L : SimplexCategoryᵒᵖ} (z : S.obj L)
    (hsq : ((E.linearImage A hA hu h₀ hAmap u hIu hc humap).member z).IsSqueezedBirth p
      (pairAxisProfile true fun _ ↦ 0) fun s ↦ (E.member z).dir s.1) :
    ¬ (markedPart k (m + 1) ((p : ℕ) + 1)).Mem
      (((Functor.whiskerRight (upperLeftCell (k + m) ≫ shapeMap (cubeCell_le (k + m)))
          (tensorRight S) ≫ movingMark (k := k) (n := m + 2)
            ((E.linearImage A hA hu h₀ hAmap u hIu hc humap).toTang (fun _ _ ↦ rfl) hP) g).app
            (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _), z)) := by
  let x := ((upperLeftCell (k + m) ≫ shapeMap (cubeCell_le (k + m))).app
    (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _))
  have hplaced := isPairPlaced_pairIntervals (l := L.unop.len) x.1.unop x.2
  refine (hE z).not_mem_linearImage (A := A z) (u := u z) (hIu := hIu z) (hA := hA z)
    (hu := hu z) (h₀ := h₀ z) (hc := hc z) (contDiff_pairAxisProfile true contDiff_const) hsq
    hplaced (hP x z) (g.app L z) fun v ↦ ?_
  let s : ExtSimplex L.unop.len := ⟨Pi.single 0 1, by simp⟩
  obtain ⟨hd, hd', he, -⟩ := pairAxisProfile_concave s.1
  refine (hE z).not_mem_of_concave (contDiff_pairAxisProfile true contDiff_const) _ v
    (fun _ hJ ↦ hJ) hd hd' ?_
  rw [he]
  exact axisPoint_mem_upperLeft (k + m) s

end Upper

section Bend

variable {E : MemberFamily k (m + 1) (S ⊗ Δ[1] : SSet.{0})} {c : Bool}
  (hE : ∀ {L : SimplexCategoryᵒᵖ} (y : (S ⊗ Δ[1] : SSet.{0}).obj L),
    (E.member y).IsFlatBirth p (pairAxisProfile c (bendTime y)))
  {A : ∀ {L : SimplexCategoryᵒᵖ}, (S ⊗ Δ[1] : SSet.{0}).obj L →
    (Fin (L.unop.len + 1) → ℝ) × ℝ → (Fin (k + (m + 1)) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ)}
  {hA : ∀ {L : SimplexCategoryᵒᵖ} (z : (S ⊗ Δ[1] : SSet.{0}).obj L), ContDiff ℝ ∞ (A z)}
  {hu : ∀ {L : SimplexCategoryᵒᵖ} (z : (S ⊗ Δ[1] : SSet.{0}).obj L) w, IsUnit (A z w)}
  {h₀ : ∀ {L : SimplexCategoryᵒᵖ} (z : (S ⊗ Δ[1] : SSet.{0}).obj L) y, A z (y, 0) = 1}
  {hAmap : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : (S ⊗ Δ[1] : SSet.{0}).obj L)
    (s : ExtSimplex L'.unop.len) (t : ℝ),
    A ((S ⊗ Δ[1] : SSet.{0}).map φ z) (s.1, t) =
      A z ((ExtSimplex.map φ.unop.toOrderHom s).1, t)}
  {u : ∀ {L : SimplexCategoryᵒᵖ}, (S ⊗ Δ[1] : SSet.{0}).obj L →
    (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {hIu : ∀ {L : SimplexCategoryᵒᵖ} (z : (S ⊗ Δ[1] : SSet.{0}).obj L) y, u z y ∈ Icc (0 : ℝ) 1}
  {hc : ∀ {L : SimplexCategoryᵒᵖ} (z : (S ⊗ Δ[1] : SSet.{0}).obj L), ContDiff ℝ ∞ (u z)}
  {humap : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : (S ⊗ Δ[1] : SSet.{0}).obj L)
    (s : ExtSimplex L'.unop.len),
    u ((S ⊗ Δ[1] : SSet.{0}).map φ z) s.1 = u z (ExtSimplex.map φ.unop.toOrderHom s).1}
  (hP : (E.linearImage A hA hu h₀ hAmap u hIu hc humap).IsPlacedOver
    (fun l ↦ longIntervals (k + m) l)
    (𝟙 (HigherCat.representable.{0} (cubeIndex (k + m + 2)))))
  (g : (S ⊗ Δ[1] : SSet.{0}) ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (m + 1)))

variable {L : SimplexCategoryᵒᵖ} (y : (S ⊗ Δ[1] : SSet.{0}).obj L)
  (hsq : ((E.linearImage A hA hu h₀ hAmap u hIu hc humap).member y).IsSqueezedBirth p
    (pairAxisProfile c (bendTime y)) fun s ↦ (E.member y).dir s.1)

/-- The value of a moved long box over the whole box. -/
theorem movingMark_linearImage_bend_app :
    ((movingMark (k := k) (n := m + 2) ((E.linearImage A hA hu h₀ hAmap u hIu hc humap).toTang
        (fun f i ↦ longIntervals_spatial f i) hP) g).app
          (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _), y) =
      movingValue (g.app L y) (((ofTang 0 k (m + 2)).app (op (cubeIndex (k + m + 2)))).app L
        (((E.member y).linearImage (A y) (hIu y) (hA y) (hu y) (h₀ y) (hc y)).sheet.tangle
          (hP (ULift.up (𝟙 _)) y))) :=
  rfl

include hE hsq

/-- **A moved long box starts outside the earlier step**, with any marks. -/
theorem not_mem_linearImage_bend_start (hy : ∀ j, SSet.stdSimplex.asOrderHom y.2 j = 0) :
    ¬ (markedPart k (m + 1) ((p : ℕ) + 1)).Mem
      (((movingMark (k := k) (n := m + 2) ((E.linearImage A hA hu h₀ hAmap u hIu hc humap).toTang
        (fun f i ↦ longIntervals_spatial f i) hP) g).app
          (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _), y)) := by
  let z : ((HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙
      tensorRight (S ⊗ Δ[1])).obj (op (cubeIndex (k + m + 2)))).obj L := (ULift.up (𝟙 _), y)
  rw [movingMark_linearImage_bend_app]
  exact (hE y).not_mem_linearImage (contDiff_pairAxisProfile c (contDiff_edgeTime _ _)) hsq
    (isPairPlaced_longIntervals _ c (bendTime_mem y)) (hP z.1 y) (g.app L y) fun v ↦
      not_mem_bend_start E hE y hy v _ _ fun _ h ↦ h

/-- **It ends in the earlier step**, with any marks. -/
theorem linearImage_bend_mem_finish (hy : ∀ j, SSet.stdSimplex.asOrderHom y.2 j = 1) :
    (markedPart k (m + 1) ((p : ℕ) + 1)).Mem
      (((movingMark (k := k) (n := m + 2) ((E.linearImage A hA hu h₀ hAmap u hIu hc humap).toTang
        (fun f i ↦ longIntervals_spatial f i) hP) g).app
          (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _), y)) := by
  let z : ((HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙
      tensorRight (S ⊗ Δ[1])).obj (op (cubeIndex (k + m + 2)))).obj L := (ULift.up (𝟙 _), y)
  rw [movingMark_linearImage_bend_app]
  exact (hE y).mem_linearImage (contDiff_pairAxisProfile c (contDiff_edgeTime _ _)) hsq
    (isPairPlaced_longIntervals _ c (bendTime_mem y)) (hP z.1 y) (g.app L y) fun v ↦
      bend_mem_of_finish E hE z hy v _ _

/-- **Over neither end it is in the middle**, with any marks. -/
theorem not_mem_linearImage_bend_middle (hy : y ∉ (pathEnds S).obj L) :
    ¬ (markedSub (middleCondition k (m + 1) ((p : ℕ) + 1)) (baseMap 0 k (m + 2))).Mem
      (((movingMark (k := k) (n := m + 2) ((E.linearImage A hA hu h₀ hAmap u hIu hc humap).toTang
        (fun f i ↦ longIntervals_spatial f i) hP) g).app
          (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _), y)) := by
  let z : ((HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙
      tensorRight (S ⊗ Δ[1])).obj (op (cubeIndex (k + m + 2)))).obj L := (ULift.up (𝟙 _), y)
  rw [movingMark_linearImage_bend_app]
  exact (hE y).not_mem_linearImage (contDiff_pairAxisProfile c (contDiff_edgeTime _ _)) hsq
    (isPairPlaced_longIntervals _ c (bendTime_mem y)) (hP z.1 y) (g.app L y) fun v ↦
      not_mem_bend_middle E hE y hy v _ _ fun _ h ↦ h

end Bend

end TangleGeneral.Higher
