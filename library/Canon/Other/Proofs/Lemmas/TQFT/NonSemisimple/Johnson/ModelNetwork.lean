import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.Graph
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.WordValue
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.ModelColours
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.ModelValue

/-!
# The weight of the model of a bounding pair

With the colours and coupons of the network the value of the model graph with a Kirby coloured
circle round the strands of the sphere is, for a fixed colouring of its own circles, a factor that
depends only on the degree of that circle times a number that does not. For any degrees without
integers some colouring of the own circles makes that number not zero.

## Main definitions

* `Canon.JohnsonModel.pointsWord`: slices on the points, between the lower coupons and their maxima.

## Main results

* `Canon.JohnsonModel.exists_modelWeight`
-/

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

open SlicedTangle UnrolledWeightModule RenormalizedInvariant ModifiedTraceConstruction

universe u v

variable {l : Layout} {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Slices on the points, put between the legs of the holes and the mirror. -/
def pointsWord (C : Colouring l κ) (w : List (Slice κ Coupon)) : List (Slice κ Coupon) :=
  w.map (Slice.whisker · (C.pointRow 0) (Colouring.mirrorEnds C.lowerEnds))

lemma rowEnds_lowerEnds (C : Colouring l κ) :
    Colouring.rowEnds C.lowerEnds =
      C.pointRow 0 ++ (List.ofFn C.point ++ Colouring.mirrorEnds C.lowerEnds) := by
  conv_lhs => rw [Colouring.rowEnds]
  conv_lhs => arg 1; rw [C.lowerEnds_eq, Colouring.pointRow, List.take_of_length_le (by simp)]
  rw [C.pointRow_zero, List.append_assoc]

lemma isPath_pointsWord (C : Colouring l κ) {w : List (Slice κ Coupon)}
    {v : List (TangleEnd κ)} (hv : List.ofFn C.point = v) (hw : IsPath v w v) :
    IsPath (Colouring.rowEnds C.lowerEnds) (pointsWord C w) (Colouring.rowEnds C.lowerEnds) := by
  rw [rowEnds_lowerEnds, hv]
  exact hw.whisker _ _

variable {r : ℕ} [r.AtLeastTwo]

/-- One value for each diagram. -/
lemma isProjectiveRenormalizedValue_unique {d : ClosedRibbonGraphDiagram (UnrolledWeightModule r)}
    {x y : ℂ} (hx : IsProjectiveRenormalizedValue r d x)
    (hy : IsProjectiveRenormalizedValue r d y) : x = y :=
  isLevelValue_unique isModifiedTrace_typicalTrace
    (isLevelValue_of_isProjectiveRenormalizedValue hx)
    (isLevelValue_of_isProjectiveRenormalizedValue hy)

/-- The value of a closed diagram split at a line with a projective colour. -/
lemma isProjectiveRenormalizedValue_comp {s : List (TangleEnd (UnrolledWeightModule r))}
    {e : TangleEnd (UnrolledWeightModule r)} (he : e ∈ s) (hP : Projective e.1)
    (b : WeightDiagram [] s) (t : WeightDiagram s []) :
    IsProjectiveRenormalizedValue r (b.comp t)
      (typicalTrace r _ (endsObject_mem_ideal he hP)
        (t.eval id couponColour ≫ b.eval id couponColour)) := by
  classical
  obtain ⟨value, hv, hx⟩ := isExtendedRenormalizedValue_line he hP
    (fun _ : Fin 0 → UnrolledWeightModule r => b) (fun _ : Fin 0 → UnrolledWeightModule r => t)
    Fin.elim0 Fin.elim0
  rw [colourSum_const, colourSum_const] at hx
  have hmem : ∀ c : Fin (0 + 0) → UnrolledWeightModule r, c ∈ Fintype.piFinset fun i =>
      (Fin.append (Fin.elim0 : Fin 0 → UnrolledWeightModule r →₀ ℂ) Fin.elim0 i).support :=
    fun c => Fintype.mem_piFinset.2 fun i => i.elim0
  rw [Finset.sum_eq_single (fun i => i.elim0)
    (fun c _ hc => absurd (funext fun i => i.elim0) hc)
    (fun h => absurd (hmem _) h), show (∏ i : Fin (0 + 0), _) = (1 : ℂ) from Fin.prod_univ_zero _,
    one_mul] at hx
  rw [hx]
  exact hv _ (hmem _)

/-- **The weight of the model.** There are a degree of the sphere and a phase that does not vanish
so that, for colours `a` of the pair and `j` of the loops and each shift of the second edge, there
are coupons for which, whatever the degrees of the own circles, some colours of these give the
value of the model with the circle on the points as the phase times a number that is not zero. -/
theorem exists_modelWeight (hr : 3 ≤ r) {P : List (TangleEnd (UnrolledWeightModule r))}
    (hP : ∀ e ∈ P, ¬ Limits.IsZero e.1)
    (hP0 : weightDegree (r := r) 0 (endsObject id P)) :
    ∃ (k : ℤ) (phase : ℂ → ℂ), (∀ α : ℂ, (∀ n : ℤ, α ≠ n) → phase α ≠ 0) ∧
      ∀ {g p : ℕ}, 0 < p → ∀ (hp : p + 1 < g) {a : ℂ}, (∀ t : ℚ, a ≠ t) →
      ∀ {j : Fin g → ℂ}, (∀ i, ∀ n : ℤ, j i ≠ n) → ∀ s : ℤ, |s| ≤ 1 →
        ∀ {n : ℕ} (pts : Fin n → TangleEnd (UnrolledWeightModule r))
        (hpts : List.ofFn pts = P ++ gradingEnds r k),
        let C := fun c => networkColouring ⟨g, p, n, by omega⟩ a s j pts c
        ∃ B : ∀ c, Boxes (C c) (CouponColour (UnrolledWeightModule r)),
          ∀ β : Fin g → ℂ, (∀ i, ∀ n : ℤ, β i ≠ n) →
            ∃ c : Fin g → UnrolledWeightModule r,
              (∀ i, c i ∈ (kirbyColour r (β i)).support) ∧
              ∃ weight : ℂ, weight ≠ 0 ∧
                ∀ (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))), L.numComponents = 1 →
                ∀ (hd : Disjoint L.image (graph (C c) (B c)).1.image),
                (∀ u : Fin L.numComponents → UnrolledWeightModule r, ∀ i,
                  ∃ G' : SpaceRibbonGraph r,
                    (SpaceRibbonGraph.withLoops (graph (C c) (B c)) L u hd).IsIsotopic G' ∧
                    Skein.IsDrawing (Skein.RibbonPicture.ofGraph G'.1)
                      (⟨word (C c) (B c) (pointsWord (C c)
                          ((encircling true (gradingEnds r k) (u i)).whiskerLeft P :
                            WeightDiagram _ _).slices),
                        isPath_word (C c) (B c) (isPath_pointsWord (C c) hpts
                          ((encircling true (gradingEnds r k) (u i)).whiskerLeft P :
                            WeightDiagram _ _).isPath)⟩ :
                        ClosedRibbonGraphDiagram (UnrolledWeightModule r))) →
                ∀ α : ℂ, (∀ n : ℤ, α ≠ n) →
                  SpaceRibbonGraph.valueWithLoops (graph (C c) (B c)) L
                    (fun _ => kirbyColour r α) = phase α * weight := by
  classical
  obtain ⟨k, Q, hQ, hs⟩ := exists_network_value hr hP hP0
  choose φ hφ0 hφ using hQ
  refine ⟨k, fun α => if h : ∀ n : ℤ, α ≠ n then φ α h else 0, fun α h => by
    simpa [dif_pos h] using hφ0 α h, fun {g p} hp0 hp {a} ha {j} hj s hs1 n pts hpts => ?_⟩
  let l₀ : Layout := ⟨g, p, 0, by omega⟩
  have hne₀ : (holes l₀ 0 p).map j ≠ [] := fun h => by
    simpa [l₀, length_holes (show p ≤ l₀.genus by simp [l₀]; omega), hp0.ne'] using
      congrArg List.length h
  have hne₁ : (holes l₀ (p + 1) g).map j ≠ [] := fun h => by
    have := congrArg List.length h
    simp [l₀, length_holes (show g ≤ l₀.genus by simp [l₀])] at this
    omega
  obtain ⟨j₀, J, hJ⟩ := List.exists_cons_of_ne_nil hne₀
  obtain ⟨j₁, J', hJ'⟩ := List.exists_cons_of_ne_nil hne₁
  have hJi : ∀ x ∈ j₀ :: J, ∀ n : ℤ, x ≠ n := fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 (hJ ▸ hx)
    exact hj i
  have hJi' : ∀ x ∈ j₁ :: J', ∀ n : ℤ, x ≠ n := fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 (hJ' ▸ hx)
    exact hj i
  intro C
  set V' := highestWeightModule r (-(a + 2 * (s : ℂ)))
  set V := highestWeightModule r a
  obtain ⟨B₀, B₀', A₀, A₀', hval⟩ := hs ha hJi hJi' s hs1
  let c₀ : Fin g → UnrolledWeightModule r := fun _ => V
  have hlow : (C c₀).lowerEnds =
      (V', true) :: (V, true) :: (loopEnds r (j₀ :: J) ++ (P ++ gradingEnds r k)) := by
    rw [lowerEnds_networkColouring, ← hJ, ← hpts]
    rfl
  have hmiddle : (C c₀).middleEnds = [(V', true), (V, true)] := middleEnds_networkColouring
  have hupper : (C c₀).upperEnds = loopEnds r (j₁ :: J') := by
    rw [upperEnds_networkColouring, ← hJ']
    rfl
  obtain ⟨Bx, hB, hB', hA, hA'⟩ := exists_boxes (C c₀)
    (Coupon := CouponColour (UnrolledWeightModule r)) hlow.symm
    (t := dualEnds (sideEnds r a (j₀ :: J) P k) ++ [(V', false)])
    (by
      rw [hlow, Colouring.mirrorEnds_eq_dualEnds]
      simp [sideEnds, dualEnds, TangleEnd.flip, V])
    hmiddle.symm (m' := [(V, false), (V', false)])
    (by rw [hmiddle, Colouring.mirrorEnds_eq_dualEnds]; rfl)
    hupper.symm (u' := dualEnds (loopEnds r (j₁ :: J')))
    (by rw [hupper, Colouring.mirrorEnds_eq_dualEnds]) B₀ B₀' A₀ A₀'
  refine ⟨fun c => Bx.withCircles c, fun β hβ => ?_⟩
  -- the middle with the coupon
  set M₀ : WeightDiagram (P ++ gradingEnds r k) (P ++ gradingEnds r k) :=
    (ofGenerator (Generator.coupon Q)).whiskerLeft P
  have hmid₀ : IsPath (Colouring.rowEnds (C c₀).lowerEnds) (pointsWord (C c₀) M₀.slices)
      (Colouring.rowEnds (C c₀).lowerEnds) :=
    isPath_pointsWord (C c₀) hpts M₀.isPath
  obtain ⟨w, hw0, hwv⟩ := hval (β ⟨p, by omega⟩)
    (fun i => β ((holes l₀ 0 p)[i.1]'(by
      have := i.2
      simp only [← hJ, List.length_map] at this
      exact this)))
    (fun i => β ((holes l₀ (p + 1) g)[i.1]'(by
      have := i.2
      simp only [← hJ', List.length_map] at this
      exact this)))
    (hβ _) (fun _ => hβ _) (fun _ => hβ _)
  have hword := isExtendedRenormalizedValue_word (C c₀) Bx (V' := V') (V := V)
    (by simp [C, networkColouring, V']) rfl j
    (fun i hi => if_neg hi) hpts (J := j₀ :: J) (J' := j₁ :: J') hJ hJ'
    hB hB' hA hA' M₀ hmid₀ (by
      rw [pointsWord, (C c₀).pointRow_zero, Colouring.mirrorEnds_eq_dualEnds, hlow]
      have e := lowerEnds_networkColouring (l := (⟨g, p, n, by omega⟩ : Layout)) (a := a)
        (s := s) (j := j) (pts := pts) (circle := c₀)
      rw [Colouring.lowerEnds_eq, Colouring.pointRow, List.take_of_length_le (by simp)] at e
      have e' : (C c₀).legPairs (holes ⟨g, p, n, by omega⟩ 0 (p + 1)) =
          (V', true) :: (V, true) :: loopEnds r (j₀ :: J) := by
        refine List.append_cancel_right (bs := List.ofFn pts) ?_
        rw [show (C c₀).point = pts from rfl] at *
        refine e.trans ?_
        rw [← hJ]
        rfl
      rw [e']
      simp [dualEnds, TangleEnd.flip])
    (fun i => kirbyColour r (β i)) hwv
  obtain ⟨value, hvalue, hsum⟩ := hword
  obtain ⟨c, hc, hcv⟩ : ∃ c ∈ Fintype.piFinset fun i => (kirbyColour r (β i)).support,
      value c ≠ 0 := by
    by_contra! h
    exact hw0 (hsum.trans (Finset.sum_eq_zero fun c hc => by rw [h c hc, mul_zero]))
  refine ⟨c, Fintype.mem_piFinset.1 hc, value c, hcv, fun L hL hd hdraw α hα => ?_⟩
  -- the outside of the middle
  set post := Colouring.mirrorEnds (C c).lowerEnds
  set row := (C c).pointRow 0 ++ ((P ++ gradingEnds r k) ++ post)
  have hrow : Colouring.rowEnds (C c).lowerEnds = row := by
    rw [rowEnds_lowerEnds, show List.ofFn (C c).point = _ from hpts]
  set first : List (Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))) :=
    [⟨[], .coupon (Bx.withCircles c).lower, []⟩,
      ⟨(C c).lowerEnds, .coupon (Bx.withCircles c).lowerMirror, []⟩]
  obtain ⟨rest, hrest⟩ : ∃ rest, ∀ mid, word (C c) (Bx.withCircles c) mid =
      first ++ mid ++ rest := ⟨_, fun mid => by simp only [word, List.append_assoc]; rfl⟩
  obtain ⟨t, h1, h2⟩ := isPath_append_iff.1
    (hrest [] ▸ isPath_word (C c) (Bx.withCircles c) (mid := []) rfl)
  obtain rfl : t = row := by
    rw [← hrow]
    simp [first, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, Colouring.rowEnds,
      eq_comm] at h1 ⊢
    exact h1.2
  let b : WeightDiagram [] row := ⟨first, by simpa using h1⟩
  let A : WeightDiagram row [] := ⟨rest, h2⟩
  let Z : WeightDiagram (P ++ gradingEnds r k) (P ++ gradingEnds r k) → WeightDiagram row row :=
    fun M => (M.whiskerRight post).whiskerLeft ((C c).pointRow 0)
  have hZ : ∀ M, ((b.comp (Z M)).comp A).slices =
      word (C c) (Bx.withCircles c) (pointsWord (C c) M.slices) := fun M => by
    rw [hrest]
    simp [b, A, Z, SlicedTangle.comp, SlicedTangle.whiskerLeft, SlicedTangle.whiskerRight,
      pointsWord, post, Slice.whisker, Function.comp_def]
  have he : ((V', true) : TangleEnd (UnrolledWeightModule r)) ∈ row := by
    rw [← hrow, Colouring.rowEnds]
    refine List.mem_append_left _ ?_
    rw [show (C c).lowerEnds = (C c₀).lowerEnds from rfl, hlow]
    exact List.mem_cons_self
  have hproj : Projective ((V', true) : TangleEnd (UnrolledWeightModule r)).1 :=
    projective_highestWeightModule fun m h =>
      ne_intCast_of_irrational ha (-m - 2 * s) (by push_cast; linear_combination -h)
  have hcoupon : value c = typicalTrace r _ (endsObject_mem_ideal he hproj)
      (A.eval id couponColour ≫ b.eval id couponColour ≫ (Z M₀).eval id couponColour) := by
    refine (isProjectiveRenormalizedValue_unique (hvalue c hc) ?_).trans
      (congrArg (fun f => typicalTrace r _ (endsObject_mem_ideal he hproj)
        (A.eval id couponColour ≫ f)) (eval_comp _ _ _ _))
    convert isProjectiveRenormalizedValue_comp he hproj (b.comp (Z M₀)) A using 1
    exact SlicedTangle.ext (hZ M₀).symm
  have key : ∀ N, N = 1 → ∀ (i : Fin N) (Ω : UnrolledWeightModule r →₀ ℂ)
      (T : UnrolledWeightModule r → WeightDiagram row row),
      colourSum (fun _ : Fin N => Ω) (fun d => T (d i)) =
        colourSum (fun _ : Fin 1 => Ω) (fun d => T (d 0)) := by
    rintro _ rfl i Ω T
    rw [Subsingleton.elim i 0]
  let i₀ : Fin L.numComponents := ⟨0, by omega⟩
  simp only [dif_pos hα]
  rw [hcoupon]
  refine SpaceRibbonGraph.valueWithLoops_eq_mul_of_middle _ hd he hproj b A
    (fun u => Z ((encircling true (gradingEnds r k) (u i₀)).whiskerLeft P)) (fun u _ => ?_) ?_
  · obtain ⟨G', hiso, hdr⟩ := hdraw u i₀
    refine ⟨G', hiso, ?_⟩
    convert hdr using 1
    exact SlicedTangle.ext (hZ _)
  · rw [key _ hL i₀ _ fun U => Z ((encircling true (gradingEnds r k) U).whiskerLeft P),
      colourSum_whiskerLeft, colourSum_whiskerRight, colourSum_one, hφ α hα]
    erw [padRight_smul, padLeft_smul]
    refine congrArg _ ?_
    simp only [Z, M₀, eval_whiskerLeft]
    erw [eval_whiskerRight, eval_whiskerLeft]

end Canon.JohnsonModel

end
