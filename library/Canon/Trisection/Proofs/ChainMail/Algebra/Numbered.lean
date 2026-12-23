/-
The pictured link numbers the word of a combinatorial 4-manifold.
-/
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.LevelPicture
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.RowTraced
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.Tubes
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.WordTraced
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.Components
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.WordColours
import Canon.Trisection.Proofs.ChainMail.Algebra.TracedLabels

/-!
# The pictured word with its strands and rings

On the link of a picture of the row of blocks the word, coloured by the component of each
triangle and by that of the meridian of each tetrahedron, is a numbered diagram.  The crossings
of a meridian with its bundle tell which component carries which label.

## Main results

* `HandleCalculus.ChainMail.exists_traced_word`
* `HandleCalculus.ChainMail.exists_isNumberedDiagram_word`
-/

open Set Real
open Canon (Link TangleEnd SlicedTangle OrientedCombinatorialFourManifold groundPoint)
open Canon.SlicedTangle Canon.CraneYetter
open Canon.ChainMail (linePoint pairCrossings ringedPoint meridianPath crossingAngle rowStrands
  meridianHeight sortCrossings meetPoint meetPointBelow legStrand stepStart archHeight)

noncomputable section

namespace HandleCalculus.ChainMail

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {V : Type} [DecidableEq V] [Fintype V] {W : OrientedCombinatorialFourManifold V}
  {B : W.Simplex 4 → BlockArcs}
  {R : IsBlockRow (blockRow W) (capRow W) strandUp (simplexPlace W) B (fingerSide W)} {K : Link}

/-- The crossing labels of the caps of a tetrahedron. -/
theorem crossingLabels_tetrahedronCaps {κ : Type} (ec : W.Simplex 2 → κ) (dc : W.Simplex 3 → κ)
    (τ : W.Simplex 3) :
    (tetrahedronCaps (Coupon := NoCoupon κ) W ec dc τ).slices.filterMap Slice.crossingLabels =
      ((List.finRange 4).reverse.map fun m => (ec (strandTriangle W (τ, true) m), dc τ)) ++
        (List.finRange 4).map fun m => (dc τ, ec (strandTriangle W (τ, true) m)) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := face_eq_triangle τ
  simp [tetrahedronCaps, Canon.ChainMail.meridian, braidWord, passRight, sideEnds, bundle, bundleCaps, Slice.whisker, ofGenerator, Slice.crossingLabels,
    List.finRange_succ, strandTriangle, strandFace, h₀, h₁, h₂, h₃, Canon.SlicedTangle.comp,
    Canon.SlicedTangle.copy, Canon.SlicedTangle.whiskerLeft, Canon.SlicedTangle.whiskerRight]
  rfl

/-- The crossing labels of the caps. -/
theorem crossingLabels_caps {κ : Type} (ec : W.Simplex 2 → κ) (dc : W.Simplex 3 → κ) :
    ∀ ts : List (W.Simplex 3),
      (caps (Coupon := NoCoupon κ) W ec dc ts).slices.filterMap Slice.crossingLabels =
        ts.flatMap fun τ =>
          (tetrahedronCaps (Coupon := NoCoupon κ) W ec dc τ).slices.filterMap Slice.crossingLabels
  | [] => rfl
  | τ :: ts => by
    have h : ∀ (w : List (Slice κ (NoCoupon κ))) l r,
        (w.map (Slice.whisker · l r)).filterMap Slice.crossingLabels =
          w.filterMap Slice.crossingLabels := fun w l r => by
      rw [List.filterMap_map]
      rfl
    simp [caps, SlicedTangle.tensor, h, crossingLabels_caps ec dc ts]

/-- The crossings of a meridian with its bundle below the middle of its disc. -/
theorem take_pairCrossings (τ : W.Simplex 3) :
    (pairCrossings strandPlace (blockRow W) (capRow W) (τ, true)).take 4 =
      (List.finRange 4).reverse.map fun m =>
        (ringedPoint strandPlace (blockRow W) (capRow W) (τ, true) (-crossingAngle strandPlace m) m,
          meridianPath (capRow W) (τ, true) (crossingAngle strandPlace m)) := by
  simp [pairCrossings, braidCrossings, List.finRange_succ]

/-- Two lists related term by term are related part by part, for parts of equal lengths. -/
theorem forall₂_flatMap_of_length {α β γ : Type*} {P : α → β → Prop} {f : γ → List α}
    {g : γ → List β} (hfg : ∀ c, (f c).length = (g c).length) :
    ∀ {l : List γ}, List.Forall₂ P (l.flatMap f) (l.flatMap g) →
      ∀ c ∈ l, List.Forall₂ P (f c) (g c)
  | [], _, c, hc => absurd hc List.not_mem_nil
  | a :: l, h, c, hc => by
    simp only [List.flatMap_cons] at h
    have h₁ := List.forall₂_take (f a).length h
    have h₂ := List.forall₂_drop (f a).length h
    rw [List.take_left, hfg a, List.take_left] at h₁
    rw [List.drop_left, hfg a, List.drop_left] at h₂
    rcases List.mem_cons.1 hc with rfl | hc
    exacts [h₁, forall₂_flatMap_of_length hfg h₂ c hc]

variable (hB : ∀ ξ, HasBlockShadow (isPositive W ξ) (B ξ))
  (hend : ∀ ξ, (B ξ).endAt = arcEnd (isPositive W ξ)) (hK : R.rowArcs.IsRowLink K)
include hB hend hK

/-- **The whole word traced**, its crossings over different points of the plane and all the
double points, those of the meridians last. -/
theorem exists_traced_word {κ : Type} (ec : W.Simplex 2 → κ) (dc : W.Simplex 3 → κ) :
    ∃ X, Traced K (word (Coupon := NoCoupon κ) W ec dc).slices [] []
        (X ++ (Finset.univ : Finset (W.Simplex 3)).toList.flatMap fun τ =>
          pairCrossings strandPlace (blockRow W) (capRow W) (τ, true)) ∧
      ((X ++ (Finset.univ : Finset (W.Simplex 3)).toList.flatMap fun τ =>
          pairCrossings strandPlace (blockRow W) (capRow W) (τ, true)).map
        fun z => groundPoint z.1).Nodup ∧
      ∀ i u, K.IsDoublePoint (i, u) → ∃ z ∈ X ++ (Finset.univ : Finset (W.Simplex 3)).toList.flatMap
          (fun τ => pairCrossings strandPlace (blockRow W) (capRow W) (τ, true)),
        K.curve i u = z.1 ∨ K.curve i u = z.2 := by
  obtain ⟨Xb, hwb, hlow, hXb⟩ := R.exists_traced_blocks ec hB hK hend
  have h : IsPairedRow (blockRow W) (capRow W) := isPairedRow_capRow W
  have hD := isStrandPlacement_strandPlace
  have hfib := Canon.ChainMail.exists_eq_legStrand_of_mid (hK.exists_eq_legStrand h)
  have hsort := Canon.ChainMail.traced_legs hD h.perm h.nodup hfib
    (e := fun a => (ec (strandTriangle W a.1 a.2), strandUp a.2))
    (fun a _ => (RowArcs.IsRowLink.sideForward_strandUp a.1 a.2 ▸
      hK.follows_legStrand a.1 a.2).mono fun u hu => by
        have hr := (Canon.ChainMail.archRadius_mem ((capRow W).idxOf a.1)
          (hD.abs_fst_le a.2)).2
        refine ⟨hu.1, ?_⟩
        simp only [archHeight]
        linarith [hu.2]) (sideEnds_eq ec)
  have hwc := hK.traced_caps ec dc Finset.univ.toList
  obtain ⟨hs₁, hs₂⟩ := Canon.ChainMail.legCrossings_nodup hD h.perm h.nodup
  set xs : List (W.Simplex 3 × Bool) :=
    (Finset.univ : Finset (W.Simplex 3)).toList.map fun τ => (τ, true) with hxs
  obtain ⟨hc₁, hc₂⟩ := Canon.ChainMail.pairCrossings_nodup hD h.perm
    (xs := xs) ((Finset.nodup_toList _).map fun a b e => congrArg Prod.fst e)
    (fun x _ => mem_capRow x)
  have hflat : xs.flatMap (pairCrossings strandPlace (blockRow W) (capRow W)) =
      (Finset.univ : Finset (W.Simplex 3)).toList.flatMap fun τ =>
        pairCrossings strandPlace (blockRow W) (capRow W) (τ, true) := by
    rw [hxs, List.flatMap_map]
  rw [hflat] at hc₁ hc₂
  refine ⟨Xb ++ sortCrossings (blockRow W) (capRow W) (meetPoint strandPlace (blockRow W)
    (capRow W)) (meetPointBelow strandPlace (blockRow W) (capRow W)) 0, ?_, ?_, ?_⟩
  · rw [List.append_assoc]
    exact hwb.append (hsort.append hwc)
  · simp only [List.map_append, List.append_assoc, List.nodup_append]
    refine ⟨hXb.1, ⟨hs₁, hc₁, fun p hp₁ p' hp₂ e => ?_⟩, fun p hp₁ p' hp₂ e => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp₁
      obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hp₂
      have := (hs₂ z hz).2
      rw [e] at this
      linarith [hc₂ z' hz']
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hp₁
      have h₁ := hXb.2 z hz
      rw [e] at h₁
      rcases List.mem_append.1 hp₂ with hm | hm <;> obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hm
      · linarith [(hs₂ z' hz').1]
      · linarith [hc₂ z' hz', Canon.ChainMail.twentyFive_le_stepStart (capRow W).length]
  · intro i u hdp
    have hq : K.curve i u ∈ K.image := mem_iUnion.2 ⟨i, u, rfl⟩
    have hns : ¬K.IsSimplePoint (K.curve i u) := fun h => h i u rfl hdp
    simp only [List.mem_append]
    rcases lt_or_ge (groundPoint (K.curve i u)).2 25 with h25 | h25
    · obtain ⟨z, hz, e⟩ := hlow _ hq h25 hns
      exact ⟨z, .inl (.inl hz), e⟩
    rcases le_total (groundPoint (K.curve i u)).2 (stepStart (capRow W).length) with htop | htop
    · obtain ⟨a, ha, hq'⟩ := hK.exists_eq_legStrand h _ hq h25 htop
      rw [hq'] at hns ⊢
      obtain ⟨z, hz, e⟩ :=
        Canon.ChainMail.exists_mem_legCrossings hD h.perm h.nodup hfib ha ⟨h25, htop⟩ hns
      exact ⟨z, .inl (.inr hz), e⟩
    · obtain ⟨⟨τ, b⟩, -, hx2, z, hz, e⟩ :=
        Canon.ChainMail.exists_mem_pairCrossings hD h.perm (hK.exists_pair h) hq htop hns
      obtain rfl : b = true := by
        cases b
        · exact absurd hx2 (h.odd τ)
        · rfl
      exact ⟨z, .inr (List.mem_flatMap.2 ⟨τ, by simp, hz⟩), e⟩

omit hB hend hK in
/-- A component at a crossing of a bundle with its meridian, named by the tubes of the picture. -/
theorem mem_range_pictured {tube : Fin K.numComponents → ℝ × ℂ → E}
    {ring : W.Simplex 3 → Fin K.numComponents}
    {comp : (W.Simplex 3 × Bool) × Fin 4 → Fin K.numComponents}
    (T : IsPicturedTubes (blockRow W) (capRow W) strandUp (simplexPlace W) B (fingerSide W) K
      tube ring comp) (τ : W.Simplex 3) (m : Fin 4) (θ : ℝ) :
    ringedPoint strandPlace (blockRow W) (capRow W) (τ, true) θ m ∈
        range (K.curve (comp ((τ, true), m))) ∧
      meridianPath (capRow W) (τ, true) θ ∈ range (K.curve (ring τ)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨h₀, h₁⟩ := Canon.ChainMail.meridianHeight_mem (L' := capRow W) θ
    have h25 := Canon.ChainMail.twentyFive_le_stepStart (capRow W).length
    obtain ⟨-, r1⟩ := rowRadius_mem (L' := capRow W) ((τ, true) : W.Simplex 3 × Bool) m
    have hH : archHeight (capRow W) = stepStart (capRow W).length + 16 := rfl
    obtain ⟨b, hb⟩ := T.side_tube (τ, true) m (meridianHeight (capRow W) θ)
      ⟨by linarith, by linarith⟩ 0 (by simp)
    have hr : archHeight (capRow W) - Canon.ChainMail.archRadius ((capRow W).idxOf (τ, true))
        (strandPlace m).1 = archHeight (capRow W) - rowRadius (capRow W) (τ, true) m := rfl
    have e : sideStrand (blockRow W) (capRow W) (τ, true) m (meridianHeight (capRow W) θ) =
        ringedPoint strandPlace (blockRow W) (capRow W) (τ, true) θ m := by
      rw [sideStrand, sideCurve_eq_rowLeg (isPairedRow_capRow W).perm _
        (by simpa using (abs_strandPlace_le_eighth m).1)
        (by simp; linarith), ringedPoint,
        legStrand_eq_rowStrand _ _ (by linarith)]
      simp [rowStrand]
    rw [strandPoint_zero, e, Link.onSolidTorus, T.isOpenTubeFamily.core] at hb
    exact ⟨_, hb⟩
  · have hb := T.ring_tube τ (Circle.exp (2 * π * (θ / (2 * π)))) 0 (by simp)
    have e : ringPoint (capRow W) ((capRow W).idxOf (τ, true)) (θ / (2 * π)) 0 =
        meridianPath (capRow W) (τ, true) θ := by
      rw [ringPoint_zero, meridianPath, mul_div_cancel₀ _ (by positivity)]
    rw [Link.onSolidTorus, T.isOpenTubeFamily.core] at hb
    exact ⟨_, hb.trans e⟩

/-- **The word on the pictured link is numbered** by the component of each triangle and of the
meridian of each tetrahedron, and these number all components. -/
theorem exists_isNumberedDiagram_word {tube : Fin K.numComponents → ℝ × ℂ → E}
    {ring : W.Simplex 3 → Fin K.numComponents}
    {comp : (W.Simplex 3 × Bool) × Fin 4 → Fin K.numComponents}
    (T : IsPicturedTubes (blockRow W) (capRow W) strandUp (simplexPlace W) B (fingerSide W) K
      tube ring comp) {strand : W.Simplex 2 → Fin K.numComponents}
    (hstrand : ∀ τ m, strand (strandTriangle W (τ, true) m) = comp ((τ, true), m))
    (himm : ∀ i t, deriv (K.shadow i) t ≠ 0) :
    ∃ e : W.Simplex 2 ⊕ W.Simplex 3 ≃ Fin K.numComponents,
      e ∘ Sum.inl = strand ∧ e ∘ Sum.inr = ring ∧
        IsNumberedDiagram (F := K.blackboard himm)
          (word W strand ring :
            SlicedTangle (Fin K.numComponents) (NoCoupon (Fin K.numComponents)) [] []) := by
  let e₀ : W.Simplex 2 ⊕ W.Simplex 3 ≃ Fin (Fintype.card (W.Simplex 2 ⊕ W.Simplex 3)) :=
    Fintype.equivFin _
  obtain ⟨X, hT, hnodup, hcover⟩ :=
    exists_traced_word hB hend hK (e₀ ∘ Sum.inl) (e₀ ∘ Sum.inr)
  obtain ⟨σ, hnum, hlab⟩ := exists_isNumberedDiagram_of_traced _ (isComponentLabelled_word W e₀)
    hT himm hnodup hcover (hK.exists_isDoublePoint (isPairedRow_capRow W))
  have key : ∀ τ m, σ (e₀ (.inl (strandTriangle W (τ, true) m))) = comp ((τ, true), m) ∧
      σ (e₀ (.inr τ)) = ring τ := by
    intro τ m
    set ec := e₀ ∘ Sum.inl with hec
    set dc := e₀ ∘ Sum.inr with hdc
    set f : W.Simplex 3 → _ := fun τ =>
      (tetrahedronCaps (Coupon := NoCoupon _) W ec dc τ).slices.filterMap Slice.crossingLabels
      with hf
    set g : W.Simplex 3 → List (E × E) := fun τ =>
      pairCrossings strandPlace (blockRow W) (capRow W) (τ, true) with hg
    have hfg : ∀ τ, (f τ).length = (g τ).length := fun τ => by
      simp [hf, hg, crossingLabels_tetrahedronCaps, pairCrossings, braidCrossings,
        List.finRange_succ]
    have hsplit : (word (Coupon := NoCoupon _) W ec dc).crossingLabels =
        ((blocks (Coupon := NoCoupon _) W ec Finset.univ.toList).slices.filterMap
            Slice.crossingLabels ++
          (Canon.ChainMail.sortBundles (Coupon := NoCoupon _) (sideEnds W ec) (blockRow W)
            (capRow W) (blockRow_perm_capRow W)).slices.filterMap Slice.crossingLabels) ++
          (Finset.univ : Finset (W.Simplex 3)).toList.flatMap f := by
      rw [hf, ← crossingLabels_caps, List.append_assoc, ← List.filterMap_append,
        ← List.filterMap_append]
      rfl
    rw [hsplit] at hlab
    have hlen := hlab.length_eq
    have hflen : ((Finset.univ : Finset (W.Simplex 3)).toList.flatMap f).length =
        ((Finset.univ : Finset (W.Simplex 3)).toList.flatMap g).length := by
      simp [List.length_flatMap, hfg]
    simp only [List.length_append] at hlen
    have hsuf := List.forall₂_drop_append _ _ _ hlab
    rw [List.drop_left' (by simp only [List.length_append]; omega)] at hsuf
    have hτ := forall₂_flatMap_of_length hfg hsuf τ (by simp)
    have h4 := List.forall₂_take 4 hτ
    rw [hf, hg] at h4
    simp only [take_pairCrossings, crossingLabels_tetrahedronCaps] at h4
    rw [List.take_left' (by simp), List.forall₂_map_left_iff, List.forall₂_map_right_iff,
      List.forall₂_same] at h4
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h4 m (by simp)
    obtain ⟨⟨u', hu'⟩, -⟩ := mem_range_pictured T τ m (-crossingAngle strandPlace m)
    obtain ⟨-, ⟨v', hv'⟩⟩ := mem_range_pictured T τ m (crossingAngle strandPlace m)
    exact ⟨(K.eq_imp _ _ _ _ (hu.trans hu'.symm)).1, (K.eq_imp _ _ _ _ (hv.trans hv'.symm)).1⟩
  refine ⟨e₀.trans σ, funext fun F => ?_, funext fun τ => (key τ 0).2, ?_⟩
  · obtain ⟨⟨τ, k⟩, rfl⟩ := exists_face_eq W F
    obtain ⟨m, rfl⟩ : ∃ m, strandFace true m = k := by revert k; decide
    exact (key τ m).1.trans (hstrand τ m).symm
  · have hl : (⇑σ ∘ e₀ ∘ Sum.inl) = strand := funext fun F => by
      obtain ⟨⟨τ, k⟩, rfl⟩ := exists_face_eq W F
      obtain ⟨m, rfl⟩ : ∃ m, strandFace true m = k := by revert k; decide
      exact (key τ m).1.trans (hstrand τ m).symm
    have hr : (⇑σ ∘ e₀ ∘ Sum.inr) = ring := funext fun τ => (key τ 0).2
    rw [colourStrands_word, hl, hr] at hnum
    exact hnum

end HandleCalculus.ChainMail
