import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Loops
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Substitution
import Canon.Other.Proofs.Lemmas.Skein.KinkValue
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.CommonDrawing
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ShowsInCube

/-!
# The content of a cube with loops

A graph in space and coloured loops in the open cube, with a row of ends on the bottom face one of
which is projective, count as one morphism out of the row: in all surroundings the value is that of
any combination of drawings in the cube that evaluates to this morphism.

## Main results

* `Canon.Skein.RibbonTangle.IsCollared.exists_drawing_of_row`: one drawing with the ends of the row
  for all graphs that show the same in the cube.
* `Canon.SpaceRibbonGraph.exists_content`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff

namespace Canon

namespace Skein

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Straightness of a row depends only on the picture in the column. -/
lemma IsStraightRow.of_restrict_eq {P Q : SpacePicture κ Coupon} {s : List (TangleEnd κ)}
    {x : Fin s.length → ℝ} {a b : ℝ} (h : IsStraightRow P s x a b)
    (he : P.restrict (columnBox a b) = Q.restrict (columnBox a b)) : IsStraightRow Q s x a b where
  strictMono := h.strictMono
  abs_lt := h.abs_lt
  coupons := he ▸ h.coupons
  covered j y hy := by
    obtain ⟨d, hd, hdz⟩ := h.covered j y hy
    exact ⟨d, ((congrArg RibbonPicture.ribbons he).subset
      ⟨hd, (show d.framed.proj = _ from hdz).symm ▸ h.mem_columnBox j hy⟩).1, hdz⟩
  straight d hd hp := h.straight d ((congrArg RibbonPicture.ribbons he).symm.subset ⟨hd, hp⟩).1 hp

namespace RibbonTangle

/-- The columns below and above the cube do not meet the open cube. -/
lemma disjoint_columnBox_modelBox {a b : ℝ} (h : b ≤ -1 ∨ 1 ≤ a) :
    Disjoint (columnBox a b) modelBox :=
  disjoint_left.2 fun z hz hz' => by
    have h1 := abs_lt.1 (hz' 1)
    rcases h with h | h <;> linarith [hz.2.2.1, hz.2.2.2, h1.1, h1.2]

/-- Collared graphs that show the same in the cube as one with a straight row below it become,
without change off the open cube, drawings there of one diagram out of the ends of the row. -/
theorem IsCollared.exists_drawing_of_row
    {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space} {δ : ℝ} (hT : IsCollared id T δ)
    {t : List (TangleEnd κ)} {x : Fin t.length → ℝ}
    (hrow : IsStraightRow (RibbonPicture.ofGraph T.1) t x (-(1 + δ)) (-1)) :
    ∃ d : SlicedTangle κ Coupon t [], ∀ S : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space,
      (RibbonPicture.ofGraph S.1).restrict closedBox =
          (RibbonPicture.ofGraph T.1).restrict closedBox →
        ∃ S' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space, S.IsIsotopic S' ∧
          IsDrawing ((RibbonPicture.ofGraph S'.1).restrict closedBox) d ∧
          ∀ U : Set Space, Disjoint U modelBox →
            (RibbonPicture.ofGraph S'.1).restrict U = (RibbonPicture.ofGraph S.1).restrict U := by
  let ι := {S : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space //
    (RibbonPicture.ofGraph S.1).restrict (id '' closedBox) =
      (RibbonPicture.ofGraph T.1).restrict (id '' closedBox)}
  have : Nonempty ι := ⟨⟨T, rfl⟩⟩
  obtain ⟨G, δ', s, d, -, hd, hs, -, hall⟩ :=
    exists_common_drawing (T := fun i : ι => i.1) Skein.Closure.isPositiveEmbedding_identity
      (fun i => hT.of_restrict_eq i.2) fun i j => i.2.trans j.2.symm
  have hid : ∀ P : SpacePicture κ Coupon, P.map id = P := fun P => by
    refine Prod.ext ?_ ?_ <;> simp [RibbonPicture.map, RibbonPicture.ribbons,
      RibbonPicture.coupons, tangentMap_id, RibbonPoint.framed, RibbonPoint.direction,
      RibbonPoint.colour]
  simp only [image_id, hid] at hall
  obtain ⟨T', -, hT', hoff⟩ := hall ⟨T, rfl⟩
  have hst : s = t := by
    have hrow' : IsStraightRow (RibbonPicture.ofGraph T'.1) t x (-(1 + δ)) (-1) :=
      hrow.of_restrict_eq (hoff _ (disjoint_columnBox_modelBox (.inl le_rfl))).symm
    have h := hrow'.hasEnds (y := -1) (U := closedBox)
      ⟨by linarith [hT.pos], le_rfl⟩ fun z hz =>
        ⟨fun h => ⟨h 0, h 2⟩, fun h k => by
          fin_cases k
          exacts [h.1, (congrArg abs hz).trans_le (by norm_num), h.2]⟩
    rw [hT'] at h
    exact hs.unique h
  subst hst
  refine ⟨d, fun S hS => ?_⟩
  obtain ⟨S', hiso, hS', hU⟩ := hall ⟨S, by simpa only [image_id] using hS⟩
  exact ⟨S', hiso, hS' ▸ hd, hU⟩

end RibbonTangle

end Skein

open UnrolledWeightModule Skein Skein.RibbonTangle

namespace SpaceRibbonGraph

variable {r : ℕ} [r.AtLeastTwo]

/-- A graph with loops shows the loops and the graph. -/
lemma ofGraph_withLoops (G : SpaceRibbonGraph r)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (c : Fin L.numComponents → UnrolledWeightModule r) (h : Disjoint L.image G.1.image) :
    RibbonPicture.ofGraph (G.withLoops L c h).1 =
      (RibbonPicture.ofGraph (L.toRibbonGraph c).1).union (RibbonPicture.ofGraph G.1) :=
  RibbonPicture.ofGraph_union _ _ (by rwa [FramedLink.image_toRibbonGraph])

/-- The loops of a link off a region do not show in it. -/
lemma restrict_toRibbonGraph_eq_empty (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (c : Fin L.numComponents → UnrolledWeightModule r) {U : Set (EuclideanSpace ℝ (Fin 3))}
    (h : Disjoint L.image U) :
    (RibbonPicture.ofGraph (Coupon := CouponColour (UnrolledWeightModule r))
      (L.toRibbonGraph c).1).restrict U = (∅, ∅) :=
  RibbonPicture.restrict_eq_empty (by
    rwa [RibbonPicture.points_ofGraph, FramedLink.image_toRibbonGraph])

/-- A graph with loops off a region shows there what the graph shows. -/
lemma restrict_withLoops (G : SpaceRibbonGraph r)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (c : Fin L.numComponents → UnrolledWeightModule r) (h : Disjoint L.image G.1.image)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : Disjoint L.image U) :
    (RibbonPicture.ofGraph (G.withLoops L c h).1).restrict U =
      (RibbonPicture.ofGraph G.1).restrict U := by
  rw [ofGraph_withLoops, RibbonPicture.restrict_union, restrict_toRibbonGraph_eq_empty L c hU]
  exact Prod.ext (empty_union _) (empty_union _)

/-- A point of the graph in a region is one of the part of the picture there. -/
lemma mem_image_of_restrict_eq {G G' : SpaceRibbonGraph r} {U : Set (EuclideanSpace ℝ (Fin 3))}
    (h : (RibbonPicture.ofGraph G.1).restrict U = (RibbonPicture.ofGraph G'.1).restrict U)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ G.1.image) (hU : z ∈ U) : z ∈ G'.1.image := by
  rw [← RibbonPicture.points_ofGraph] at hz ⊢
  have h' := RibbonLevel.mem_points_restrict (U := U) hz hU
  rw [h] at h'
  exact RibbonPicture.points_restrict_subset _ _ h'

/-- Loops in the open cube keep a graph collared. -/
lemma exists_isCollared_withLoops {G : SpaceRibbonGraph r} {δ : ℝ} (hG : IsCollared id G δ)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hL : L.image ⊆ modelBox)
    (c : Fin L.numComponents → UnrolledWeightModule r) (h : Disjoint L.image G.1.image) :
    ∃ δ', δ' ≤ δ ∧ IsCollared id (G.withLoops L c h) δ' := by
  obtain ⟨ε, hε, hεle, hLε⟩ : ∃ ε, 0 < ε ∧ ε ≤ δ ∧ ∀ z ∈ L.image, -1 + ε < z 1 := by
    rcases L.image.eq_empty_or_nonempty with he | hne
    · exact ⟨δ, hG.pos, le_rfl, by simp [he]⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := L.isCompact_image.exists_isMinOn hne
        (f := fun z : EuclideanSpace ℝ (Fin 3) => z 1) (by fun_prop)
      have h1 : -1 < z₀ 1 := (abs_lt.1 (hL hz₀ 1)).1
      refine ⟨min δ ((1 + z₀ 1) / 2), lt_min hG.pos (by linarith), min_le_left _ _,
        fun z hz => ?_⟩
      have := isMinOn_iff.1 hmin z hz
      linarith [min_le_right δ ((1 + z₀ 1) / 2)]
  refine ⟨ε, hεle, isCollared_iff.2 ⟨hε, ?_, ?_⟩⟩ <;>
    rw [ofGraph_withLoops] <;> obtain ⟨-, hrib, hcoup⟩ := isCollared_iff.1 hG
  · rintro d (hd | hd) z hz he
    · have hzL : z ∈ L.image := by
        rw [← FramedLink.image_toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r)) L c,
          ← RibbonPicture.points_ofGraph]
        exact .inl ⟨d, hd, he⟩
      exact ⟨hL hzL 0, hL hzL 2, (abs_lt.1 (hL hzL 1)).2,
        fun hle => absurd hle (hLε z hzL).not_ge⟩
    · obtain ⟨h0, h2, h1, hcol⟩ := hrib d hd z hz he
      exact ⟨h0, h2, h1, fun hle => hcol (hle.trans (by linarith))⟩
  · rintro q (hq | hq) p z hz he
    · have hzL : z ∈ L.image := by
        rw [← FramedLink.image_toRibbonGraph (Coupon := CouponColour (UnrolledWeightModule r)) L c,
          ← RibbonPicture.points_ofGraph]
        exact .inr (mem_iUnion₂.2 ⟨q, hq, p, he⟩)
      exact ⟨hL hzL, hLε z hzL⟩
    · obtain ⟨hb, hh⟩ := hcoup q hq p z hz he
      exact ⟨hb, by linarith⟩

/-- **The content of a cube.** A graph collared along the cube with a row `t` that has a
projective end, and a link with formal colours in the open cube, give a morphism `x` out of the
row: whatever the surroundings, the value with the link is the combination with coefficients `a`
of those of graphs that show instead drawings of diagrams `d` with `∑ a • d = x`. -/
theorem exists_content {t : List (TangleEnd (UnrolledWeightModule r))}
    (hP : ∃ e ∈ t, Projective e.1) {G₀ : SpaceRibbonGraph r} {δ₀ : ℝ}
    (hG₀ : IsCollared id G₀ δ₀) {x₀ : Fin t.length → ℝ}
    (hrow₀ : IsStraightRow (RibbonPicture.ofGraph G₀.1) t x₀ (-(1 + δ₀)) (-1))
    (L₂ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hL₂ : L₂.image ⊆ modelBox)
    (hd₂ : Disjoint L₂.image G₀.1.image)
    (Ω₂ : Fin L₂.numComponents → UnrolledWeightModule r →₀ ℂ) :
    ∃ x : endsObject id t ⟶ endsObject id ([] : List (TangleEnd (UnrolledWeightModule r))),
      ∀ {L L₁ : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
        (e : Fin L.numComponents ≃ Fin L₁.numComponents ⊕ Fin L₂.numComponents),
        (∀ i, L.band i = Sum.elim L₁.band L₂.band (e i)) →
      ∀ (Ω₁ : Fin L₁.numComponents → UnrolledWeightModule r →₀ ℂ) (G : SpaceRibbonGraph r)
        {δ : ℝ}, 0 < δ → Disjoint L₁.image (columnBox (-(1 + δ)) (1 + δ)) →
        Disjoint L₁.image G.1.image →
        (RibbonPicture.ofGraph G.1).restrict closedBox =
          (RibbonPicture.ofGraph G₀.1).restrict closedBox →
      ∀ {xs : Fin t.length → ℝ}
        {xe : Fin ([] : List (TangleEnd (UnrolledWeightModule r))).length → ℝ},
        IsStraightRow (RibbonPicture.ofGraph G.1) t xs (-(1 + δ)) (-1) →
        IsStraightRow (RibbonPicture.ofGraph G.1) [] xe 1 (1 + δ) →
      ∀ {n : ℕ} (G' : Fin n → SpaceRibbonGraph r) (a : Fin n → ℂ)
        (d : Fin n →
          SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t []),
        (∀ i, (RibbonPicture.ofGraph (G' i).1).restrict closedBoxᶜ =
          (RibbonPicture.ofGraph G.1).restrict closedBoxᶜ) →
        (∀ i, IsDrawing ((RibbonPicture.ofGraph (G' i).1).restrict closedBox) (d i)) →
        (∀ i, IsStraightRow (RibbonPicture.ofGraph (G' i).1) t xs (-(1 + δ)) (-1) ∧
          IsStraightRow (RibbonPicture.ofGraph (G' i).1) [] xe 1 (1 + δ)) →
        ∑ i, a i • (d i).eval id (fun _ _ f => f) = x →
        G.valueWithLoops L (fun i => Sum.elim Ω₁ Ω₂ (e i)) =
          ∑ i, a i * (G' i).valueWithLoops L₁ Ω₁ := by
  classical
  have hd : ∀ c : Fin L₂.numComponents → UnrolledWeightModule r,
      ∃ d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t [],
        ∀ S : SpaceRibbonGraph r, (RibbonPicture.ofGraph S.1).restrict closedBox =
            (RibbonPicture.ofGraph (G₀.withLoops L₂ c hd₂).1).restrict closedBox →
          ∃ S' : SpaceRibbonGraph r, S.IsIsotopic S' ∧
            IsDrawing ((RibbonPicture.ofGraph S'.1).restrict closedBox) d ∧
            ∀ U : Set (EuclideanSpace ℝ (Fin 3)), Disjoint U modelBox →
              (RibbonPicture.ofGraph S'.1).restrict U =
                (RibbonPicture.ofGraph S.1).restrict U := fun c => by
    obtain ⟨δ', hle, hcol⟩ := exists_isCollared_withLoops hG₀ L₂ hL₂ c hd₂
    refine hcol.exists_drawing_of_row (x := x₀) ?_
    refine (hrow₀.restrict (U := columnBox (-(1 + δ')) (-1)) (by linarith) le_rfl
      subset_rfl).of_restrict_eq ?_
    rw [restrict_withLoops _ _ _ _
      ((disjoint_columnBox_modelBox (.inl le_rfl)).symm.mono_left hL₂),
      RibbonPicture.restrict_restrict _ subset_rfl]
  choose d₂ hd₂' using hd
  set S := Fintype.piFinset fun i => (Ω₂ i).support
  refine ⟨∑ c ∈ S, (∏ i, Ω₂ i (c i)) • (d₂ c).eval id (fun _ _ f => f), ?_⟩
  intro L L₁ e hb Ω₁ G δ hδ hL₁ hd₁ hGin xs xe hs he n G' a d hout hin hrows hx
  have hL₁box : Disjoint L₁.image closedBox :=
    hL₁.mono_right (closedBox_subset_columnBox hδ.le)
  have hcube : closedBoxᶜ ⊆ modelBoxᶜ := compl_subset_compl.2 modelBox_subset_closedBox
  have h₂ : Disjoint L₂.image G.1.image := disjoint_left.2 fun z hz hz' =>
    hd₂.notMem_of_mem_left hz
      (mem_image_of_restrict_eq hGin hz' (modelBox_subset_closedBox (hL₂ hz)))
  have h' : ∀ i, Disjoint L₁.image (G' i).1.image := fun i => disjoint_left.2 fun z hz hz' =>
    hd₁.notMem_of_mem_left hz
      (mem_image_of_restrict_eq (hout i) hz' (hL₁box.notMem_of_mem_left hz))
  rw [valueWithLoops_eq_sum e hb hd₁ h₂]
  simp only [valueWithLoops, dif_pos (h' _), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  have hd₂₁ : Disjoint L₂.image (G.withLoops L₁ c₁ hd₁).1.image := by
    rw [image_withLoops]
    exact (FramedLink.disjoint_image_parts e hb).union_right h₂
  simp only [dif_pos hd₂₁]
  set T := fun c => (G.withLoops L₁ c₁ hd₁).withLoops L₂ c hd₂₁ with hT
  have hTbox : ∀ c, (RibbonPicture.ofGraph (T c).1).restrict closedBox =
      (RibbonPicture.ofGraph (G₀.withLoops L₂ c hd₂).1).restrict closedBox := fun c => by
    rw [hT, ofGraph_withLoops, ofGraph_withLoops G₀, RibbonPicture.restrict_union,
      RibbonPicture.restrict_union, restrict_withLoops _ _ _ _ hL₁box, hGin]
  choose T' hiso hdraw hU using fun c => hd₂' c (T c) (hTbox c)
  have hoff : ∀ c {U : Set (EuclideanSpace ℝ (Fin 3))}, Disjoint U modelBox →
      (RibbonPicture.ofGraph (T' c).1).restrict U =
        (RibbonPicture.ofGraph (G.withLoops L₁ c₁ hd₁).1).restrict U := fun c U hU' => by
    rw [hU c U hU', hT, restrict_withLoops _ _ _ _ (hU'.symm.mono_left hL₂)]
  have houtG : ∀ i, (RibbonPicture.ofGraph ((G' i).withLoops L₁ c₁ (h' i)).1).restrict closedBoxᶜ =
      (RibbonPicture.ofGraph (G.withLoops L₁ c₁ hd₁).1).restrict closedBoxᶜ := fun i => by
    rw [ofGraph_withLoops, ofGraph_withLoops, RibbonPicture.restrict_union,
      RibbonPicture.restrict_union, hout i]
  have hcol : ∀ a b : ℝ, -(1 + δ) ≤ a → b ≤ 1 + δ → Disjoint L₁.image (columnBox a b) :=
    fun a b ha hb => hL₁.mono_right (columnBox_subset ha hb)
  let σ := S.equivFin
  have key := sum_mul_value_eq_zero_of_substitution
    (Fin.append (fun k => T' (σ.symm k).1) fun i => (G' i).withLoops L₁ c₁ (h' i))
    (Fin.append (fun k => ∏ i, Ω₂ i ((σ.symm k).1 i)) fun i => -a i)
    (Fin.append (fun k => d₂ (σ.symm k).1) d)
    (fun i j => by
      have : ∀ i, (RibbonPicture.ofGraph ((Fin.append (fun k => T' (σ.symm k).1)
            fun i => (G' i).withLoops L₁ c₁ (h' i)) i).1).restrict closedBoxᶜ =
          (RibbonPicture.ofGraph (G.withLoops L₁ c₁ hd₁).1).restrict closedBoxᶜ := fun i => by
        induction i using Fin.addCases with
        | left k =>
          rw [Fin.append_left]
          exact hoff _ (disjoint_compl_left.mono_left hcube)
        | right i => rw [Fin.append_right]; exact houtG i
      exact (this i).trans (this j).symm)
    (fun i => by
      induction i using Fin.addCases with
      | left k => rw [Fin.append_left, Fin.append_left]; exact hdraw _
      | right i =>
        rw [Fin.append_right, Fin.append_right]
        show IsDrawing ((RibbonPicture.ofGraph _).restrict closedBox) (d i)
        rw [restrict_withLoops _ _ _ _ hL₁box]
        exact hin i)
    hδ (x := xs) (x' := xe) (fun i => by
      induction i using Fin.addCases with
      | left k =>
        rw [Fin.append_left]
        exact ⟨hs.of_restrict_eq (by
            rw [hoff _ (disjoint_columnBox_modelBox (.inl le_rfl)),
              restrict_withLoops _ _ _ _ (hcol _ _ le_rfl (by linarith))]),
          he.of_restrict_eq (by
            rw [hoff _ (disjoint_columnBox_modelBox (.inr le_rfl)),
              restrict_withLoops _ _ _ _ (hcol _ _ (by linarith) le_rfl)])⟩
      | right i =>
        rw [Fin.append_right]
        exact ⟨(hrows i).1.of_restrict_eq
            (restrict_withLoops _ _ _ _ (hcol _ _ le_rfl (by linarith))).symm,
          (hrows i).2.of_restrict_eq
            (restrict_withLoops _ _ _ _ (hcol _ _ (by linarith) le_rfl)).symm⟩)
    (by simpa using hP) (by
      simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, neg_smul,
        Finset.sum_neg_distrib, hx]
      rw [σ.symm.sum_comp (fun p => (∏ i, Ω₂ i (p.1 i)) • (d₂ p.1).eval id (fun _ _ f => f)),
        Finset.sum_coe_sort S (fun c => (∏ i, Ω₂ i (c i)) • (d₂ c).eval id (fun _ _ f => f)),
        add_neg_cancel])
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, neg_mul,
    Finset.sum_neg_distrib] at key
  rw [σ.symm.sum_comp (fun p => (∏ i, Ω₂ i (p.1 i)) * (T' p.1).value),
    Finset.sum_coe_sort S (fun c => (∏ i, Ω₂ i (c i)) * (T' c).value), add_neg_eq_zero] at key
  refine Eq.trans (b := (∏ i, Ω₁ i (c₁ i)) * ∑ c ∈ S, (∏ i, Ω₂ i (c i)) * (T' c).value) ?_ ?_
  · exact congrArg _ (Finset.sum_congr rfl fun c _ =>
      congrArg _ (value_eq_value_of_isIsotopic (hiso c)))
  · rw [key]
    exact (Finset.mul_sum Finset.univ _ _).trans (Finset.sum_congr rfl fun i _ => by ring)

end SpaceRibbonGraph

end Canon

end
