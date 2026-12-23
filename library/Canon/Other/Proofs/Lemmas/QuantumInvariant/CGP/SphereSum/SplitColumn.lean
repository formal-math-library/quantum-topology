import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Substitution
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.EncircledCube
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.HeightChange
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SplitDrawing

/-!
# The value across a cut column

A graph that shows in a column two cubes with straight rows outside them and nothing between
draws after a deformation the composite of a diagram onto no ends and one from no ends, with the
same values with loops off the column. The graph of the two cubes stacked in the other order is
valued by the trace of the composite.

## Main results

* `Canon.SpaceRibbonGraph.exists_splitColumn`
-/

noncomputable section

open CategoryTheory Set Function
open scoped Manifold ContDiff

namespace Canon.SpaceRibbonGraph

open UnrolledWeightModule RenormalizedInvariant ModifiedTraceConstruction Skein

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo]

private abbrev pic (G : SpaceRibbonGraph r) :=
  RibbonPicture.ofGraph G.1

private lemma heightShift_heightShift (a b : ℝ) (z : E3) :
    heightShift b (heightShift a z) = heightShift (a + b) z :=
  PiLp.ext fun i => by fin_cases i <;> simp [heightShift, add_assoc]

private lemma heightShift_zero : heightShift 0 = id :=
  funext fun z => PiLp.ext fun i => by fin_cases i <;> simp [heightShift]

private lemma map_shift_shift {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    (P : SpacePicture κ Coupon) (a b : ℝ) :
    ((P.map (heightShift a) : SpacePicture κ Coupon).map (heightShift b) :
      SpacePicture κ Coupon) = P.map (heightShift (a + b)) := by
  have hd : ∀ h : ℝ, MDifferentiable (𝓡 3) (𝓡 3) (heightShift h) := fun h =>
    (contDiff_axisAffine _ _).contMDiff.mdifferentiable (by simp)
  rw [RibbonPicture.map_map P (hd a) (hd b)]
  exact congrArg P.map (funext (heightShift_heightShift a b))

private lemma map_shift_zero {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    (P : SpacePicture κ Coupon) : (P.map (heightShift 0) : SpacePicture κ Coupon) = P := by
  have h := map_heightShift_heightShift P 0
  rwa [map_shift_shift, add_neg_cancel] at h

/-- A graph is isotopic to its translates along the axis of the column. -/
private lemma exists_isIsotopic_shifted (G : SpaceRibbonGraph r) (h : ℝ) :
    ∃ H : SpaceRibbonGraph r, G.IsIsotopic H ∧ pic H = (pic G).map (heightShift h) := by
  obtain ⟨H, hiso, hH⟩ := exists_isIsotopic_heightChange G (g := fun y => y + h) (by fun_prop)
    fun y => by simp
  have e : heightShift h = heightChange fun y => y + h := funext fun z => PiLp.ext fun i => by
    fin_cases i <;> simp [heightChange, heightShift]
  exact ⟨H, hiso, by rw [e]; exact hH⟩

/-- What lies off a translated cube comes from off the cube. -/
private lemma disjoint_preimage_modelBox {U : Set E3} {h k l : ℝ} (hl : k + h = l)
    (hU : Disjoint U (heightShift l '' modelBox)) :
    Disjoint (heightShift h ⁻¹' U) (heightShift k '' modelBox) := by
  refine disjoint_left.2 ?_
  rintro _ hz ⟨w, hw, rfl⟩
  exact disjoint_left.1 hU hz ⟨w, hw, by rw [heightShift_heightShift, hl]⟩

/-- The open cube three units higher lies in the closed one. -/
private lemma image_upper_subset : heightShift 3 '' modelBox ⊆ columnBox 2 4 := by
  rintro _ ⟨w, hw, rfl⟩
  have h0 := hw 0; have h1 := abs_lt.1 (hw 1); have h2 := hw 2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [heightShift] <;> linarith

private lemma image_lower_subset : heightShift 0 '' modelBox ⊆ columnBox (-1) 1 := by
  rw [heightShift_zero, image_id, ← closedBox_eq_columnBox]
  exact RibbonTangle.modelBox_subset_closedBox

/-- Graphs with the rows of a cut column and drawings in its cubes draw the composite after the
squeeze. -/
private lemma exists_squeezed_drawing {t : List (TangleEnd (UnrolledWeightModule r))}
    {x : Fin t.length → ℝ}
    {d₁ : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t []}
    {d₂ : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) [] t}
    {H : SpaceRibbonGraph r} (hlow : IsStraightRow (pic H) t x (-2) (-1))
    (hmid : IsStraightRow (pic H) [] (fun j => j.elim0) 1 2)
    (htop : IsStraightRow (pic H) t x 4 5)
    (h₁ : IsDrawing ((pic H).restrict closedBox) d₁)
    (h₂ : IsDrawing (((pic H).restrict (columnBox 2 4)).map (heightShift (-3))) d₂) :
    ∃ W : SpaceRibbonGraph r, H.IsIsotopic W ∧ pic W = (pic H).map stackSqueeze ∧
      IsDrawing ((pic W).restrict closedBox) (d₁.comp d₂) ∧
      IsStraightRow (pic W) t x (-(1 + 1 / 6)) (-1) ∧
      IsStraightRow (pic W) t x 1 (1 + 1 / 6) := by
  obtain ⟨W, hiso, hW⟩ := exists_isIsotopic_squeezed H
  refine ⟨W, hiso, hW, ?_, ?_, ?_⟩
  · show IsDrawing (RibbonPicture.restrict (pic W) closedBox) _
    rw [show pic W = (pic H).map stackSqueeze from hW]
    exact isDrawing_squeeze_stacked hlow hmid htop h₁ h₂
  · rw [show pic W = (pic H).map stackSqueeze from hW]
    have := (hlow.mono (a' := -2) (b' := -(3 / 2)) le_rfl (by norm_num)).map_vertical
      (k := 1 / 3) (by norm_num) (-(1 / 2))
    convert this using 1 <;> norm_num [stackSqueeze]
  · rw [show pic W = (pic H).map stackSqueeze from hW]
    have := (htop.mono (a' := 9 / 2) (b' := 5) (by norm_num) le_rfl).map_vertical
      (k := 1 / 3) (by norm_num) (-(1 / 2))
    convert this using 1 <;> norm_num [stackSqueeze]

/-- **The cut column.** Let `G` show in the column rows outside two cubes and nothing between
them, and let `T` consist of the contents of the cubes in the other order joined by the row.
Then for some diagrams onto no ends and from no ends a graph equal to `G` off the cubes draws
their composite after the squeeze, with the values of `G` with loops off the column, and `T` is
valued by the trace of the composite. -/
theorem exists_splitColumn {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}
    (hP : ∃ e ∈ t, Projective e.1) (G T : SpaceRibbonGraph r) {η : ℝ} (hη : 0 < η)
    (hlow : IsStraightRow (RibbonPicture.ofGraph G.1) t x (-2) (-1 + η))
    (htop : IsStraightRow (RibbonPicture.ofGraph G.1) t x (4 - η) 5)
    (hmid : ((RibbonPicture.ofGraph G.1).restrict (columnBox 1 2)).points = ∅)
    (hin : ∀ z ∈ (RibbonPicture.ofGraph G.1).points, z ∈ columnBox (-2) 5 →
      |z 0| < 1 ∧ |z 2| < 1)
    (hTrow : IsStraightRow (RibbonPicture.ofGraph T.1) t x (1 - η) (2 + η))
    (hT₁ : (RibbonPicture.ofGraph T.1).restrict (columnBox (-1) 1) =
      ((RibbonPicture.ofGraph G.1).restrict (columnBox 2 4)).map (heightShift (-3)))
    (hT₂ : (RibbonPicture.ofGraph T.1).restrict (columnBox 2 4) =
      ((RibbonPicture.ofGraph G.1).restrict (columnBox (-1) 1)).map (heightShift 3))
    (hTin : ∀ z ∈ (RibbonPicture.ofGraph T.1).points,
      z ∈ columnBox (-1) 4 ∧ -1 < z 1 ∧ z 1 < 4)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hL : Disjoint L.image (columnBox (-2) 5)) :
    ∃ (d₁ : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) t [])
      (d₂ : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) [] t),
      (∃ G' : SpaceRibbonGraph r,
        (∀ U, Disjoint U (heightShift 0 '' modelBox) → Disjoint U (heightShift 3 '' modelBox) →
          (RibbonPicture.ofGraph G'.1).restrict U = (RibbonPicture.ofGraph G.1).restrict U) ∧
        IsDrawing (((RibbonPicture.ofGraph G'.1).map stackSqueeze :
          SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))).restrict
            closedBox) (d₁.comp d₂) ∧
        ∀ Ω, G'.valueWithLoops L Ω = G.valueWithLoops L Ω) ∧
      ∀ ht : rightIdealGeneratedBy (idealGenerator r) (endsObject id t),
        T.value = typicalTrace r (endsObject id t) ht
          (d₁.eval id (fun _ _ g => g) ≫ d₂.eval id fun _ _ g => g) := by
  classical
  set K : Set E3 := columnBox (-(3 / 2)) (9 / 2) with hK
  have hrowmem : ∀ (H : SpaceRibbonGraph r) (U : Set E3),
      (pic H).restrict U = (pic G).restrict U → ∀ z ∈ (pic H).points, z ∈ U →
      z ∈ (pic G).points := fun H U e z hz hm =>
    RibbonPicture.points_restrict_subset _ _ (e ▸ RibbonLevel.mem_points_restrict hz hm)
  have hG12 : ∀ z ∈ (pic G).points, z ∈ columnBox 1 2 → False := fun z hz hm =>
    (hmid.subset (RibbonLevel.mem_points_restrict hz hm)).elim
  have hbox₀ : ∀ z ∈ (pic G).points, z ∈ columnBox (-1) 1 → |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 < 1 :=
    fun z hz hm => ⟨(hin z hz (columnBox_subset (by norm_num) (by norm_num) hm)).1,
      (hin z hz (columnBox_subset (by norm_num) (by norm_num) hm)).2,
      hm.2.2.2.lt_of_ne fun e => hG12 z hz ⟨hm.1, hm.2.1, e.ge, by linarith⟩⟩
  have hbox₃ : ∀ z ∈ (pic G).points, z ∈ columnBox 2 4 → |z 0| < 1 ∧ |z 2| < 1 ∧ 2 < z 1 :=
    fun z hz hm => ⟨(hin z hz (columnBox_subset (by norm_num) (by norm_num) hm)).1,
      (hin z hz (columnBox_subset (by norm_num) (by norm_num) hm)).2,
      hm.2.2.1.lt_of_ne fun e => hG12 z hz ⟨hm.1, hm.2.1, by linarith, e.ge⟩⟩
  -- the graphs: the other order moved down, and `G` with loops
  let D := PLift (Disjoint L.image G.1.image) × (Fin L.numComponents → UnrolledWeightModule r)
  obtain ⟨Td, hTdiso, hTd⟩ := exists_isIsotopic_shifted T (-3)
  let gr₁ : Option (Option D) → SpaceRibbonGraph r := fun i =>
    i.elim Td fun j => j.elim G fun p => G.withLoops L p.2 p.1.down
  have hgG : ∀ j {U : Set E3}, U ⊆ columnBox (-2) 5 →
      (pic (gr₁ (some j))).restrict U = (pic G).restrict U := by
    rintro (_ | ⟨⟨h⟩, c⟩) U hU
    · rfl
    · exact restrict_withLoops G L c h (hL.mono_right hU)
  have hTd₁ : (pic Td).restrict (columnBox (-1) 1) = (pic G).restrict (columnBox (-1) 1) := by
    rw [show pic Td = _ from hTd, RibbonPicture.restrict_map, heightShift_preimage_columnBox,
      show (-1 : ℝ) - -3 = 2 by norm_num, show (1 : ℝ) - -3 = 4 by norm_num,
      show (pic T).restrict (columnBox 2 4) = _ from hT₂, map_shift_shift, add_neg_cancel,
      map_shift_zero]
  have h₁eq : ∀ i, (pic (gr₁ i)).restrict (columnBox (-1) 1) =
      (pic G).restrict (columnBox (-1) 1) := by
    rintro (_ | j)
    · exact hTd₁
    · exact hgG j (columnBox_subset (by norm_num) (by norm_num))
  have hη' : 0 < min η 1 := lt_min hη one_pos
  obtain ⟨d₁, hd₁⟩ := exists_lower_drawing (t := t) (x := x) gr₁ hη'
    (fun i j => (h₁eq i).trans (h₁eq j).symm)
    (by
      rintro (_ | j)
      · have h := (hTrow.mono (a' := 2) (b' := 2 + min η 1) (by linarith [hη.le])
          (by linarith [min_le_left η 1])).map_heightShift (-3)
        rw [show gr₁ none = Td from rfl, show RibbonPicture.ofGraph Td.1 = _ from hTd]
        convert h using 1 <;> ring
      · exact ((hlow.mono (a' := -1) (b' := -1 + min η 1) (by norm_num)
          (by linarith [min_le_left η 1]))).congr
            (hgG j (columnBox_subset (by norm_num) (by linarith [min_le_right η 1]))))
    fun i z hz hm => hbox₀ z (hrowmem _ _ (h₁eq i) z hz hm) hm
  choose T₁ hiso₁ hoff₁ hdraw₁ using hd₁
  -- the upper cube
  obtain ⟨Tu, hTuiso, hTu⟩ := exists_isIsotopic_shifted (T₁ none) 6
  let gr₂ : Option (Option D) → SpaceRibbonGraph r := fun i =>
    i.elim Tu fun j => T₁ (some j)
  have hTu_off : ∀ {U : Set E3}, Disjoint U (heightShift 6 '' modelBox) →
      (pic Tu).restrict U =
        ((pic T).restrict (heightShift 3 ⁻¹' U)).map (heightShift 3) := fun {U} hU => by
    rw [show pic Tu = _ from hTu, RibbonPicture.restrict_map,
      show (RibbonPicture.ofGraph (T₁ none).1).restrict (heightShift 6 ⁻¹' U) = _ from
        hoff₁ none _ (disjoint_preimage_modelBox (by norm_num) hU),
      show RibbonPicture.ofGraph (gr₁ none).1 = _ from hTd, RibbonPicture.restrict_map,
      map_shift_shift, ← preimage_comp,
      show heightShift 6 ∘ heightShift (-3) = heightShift 3 from funext fun z => by
        rw [Function.comp_apply, heightShift_heightShift]; norm_num]
    norm_num
  have h₂eq : ∀ i, (pic (gr₂ i)).restrict (columnBox 2 4) = (pic G).restrict (columnBox 2 4) := by
    rintro (_ | j)
    · rw [show gr₂ none = Tu from rfl, hTu_off (disjoint_image_heightShift_modelBox
        (.inl (by norm_num))), heightShift_preimage_columnBox,
        show (2 : ℝ) - 3 = -1 by norm_num, show (4 : ℝ) - 3 = 1 by norm_num,
        show (pic T).restrict (columnBox (-1) 1) = _ from hT₁, map_shift_shift, neg_add_cancel,
        map_shift_zero]
    · exact (hoff₁ (some j) _ (disjoint_image_heightShift_modelBox (.inr (by norm_num)))).trans
        (hgG j (columnBox_subset (by norm_num) (by norm_num)))
  obtain ⟨d₂, hd₂⟩ := exists_upper_drawing (t := t) (x := x) gr₂ hη'
    (fun i j => (h₂eq i).trans (h₂eq j).symm)
    (by
      rintro (_ | j)
      · have h := (hTrow.mono (a' := 1 - min η 1) (b' := 1) (by linarith [min_le_left η 1])
          (by linarith [hη.le])).map_heightShift 3
        rw [show (1 - min η 1) + 3 = 4 - min η 1 by ring, show (1 : ℝ) + 3 = 4 by norm_num] at h
        refine h.congr ?_
        rw [RibbonPicture.restrict_map]
        exact hTu_off (disjoint_image_heightShift_modelBox (.inl (by norm_num)))
      · refine (htop.mono (a' := 4 - min η 1) (b' := 4) (by linarith [min_le_left η 1])
          (by norm_num)).congr ?_
        exact (hoff₁ (some j) _ (disjoint_image_heightShift_modelBox
          (.inr (by linarith [min_le_right η 1])))).trans
          (hgG j (columnBox_subset (by linarith [min_le_right η 1]) (by norm_num))))
    fun i z hz hm => hbox₃ z (hrowmem _ _ (h₂eq i) z hz hm) hm
  choose T₂ hiso₂ hoff₂ hdraw₂ using hd₂
  refine ⟨d₁, d₂, ⟨T₂ (some none), ?_⟩, ?_⟩
  · -- the values with loops
    have hiso : ∀ j, (gr₁ (some j)).IsIsotopic (T₂ (some j)) := fun j =>
      (hiso₁ (some j)).trans _ _ _ (hiso₂ (some j))
    have hoff : ∀ j {U : Set E3}, Disjoint U (heightShift 0 '' modelBox) →
        Disjoint U (heightShift 3 '' modelBox) →
        (pic (T₂ (some j))).restrict U = (pic (gr₁ (some j))).restrict U := fun j U h₀ h₃ =>
      (hoff₂ (some j) U h₃).trans (hoff₁ (some j) U h₀)
    have hsubK : ∀ {U : Set E3}, U ⊆ columnBox (-1) 1 ∨ U ⊆ columnBox 2 4 → U ⊆ K :=
      fun hU => hU.elim (fun h => h.trans (columnBox_subset (by norm_num) (by norm_num)))
        fun h => h.trans (columnBox_subset (by norm_num) (by norm_num))
    have hKout : ∀ h : ℝ, h = 0 ∨ h = 3 → Disjoint Kᶜ (heightShift h '' modelBox) := by
      rintro h (rfl | rfl)
      · exact disjoint_compl_left.mono_right (hsubK (.inl image_lower_subset))
      · exact disjoint_compl_left.mono_right (hsubK (.inr image_upper_subset))
    have hKeq : ∀ j, (pic (T₂ (some j))).restrict Kᶜ = (pic (gr₁ (some j))).restrict Kᶜ :=
      fun j => hoff j (hKout 0 (.inl rfl)) (hKout 3 (.inr rfl))
    have hcub : ∀ j, IsDrawing ((pic (T₂ (some j))).restrict closedBox) d₁ := fun j => by
      rw [show (pic (T₂ (some j))).restrict closedBox = _ from hoff₂ (some j) closedBox
        (closedBox_eq_columnBox ▸ disjoint_image_heightShift_modelBox (.inl (by norm_num)))]
      exact hdraw₁ (some j)
    have hrows : ∀ j {a b : ℝ}, -2 ≤ a → b ≤ 5 → (b ≤ -1 ∨ (1 ≤ a ∧ b ≤ 2) ∨ 4 ≤ a) →
        (pic (T₂ (some j))).restrict (columnBox a b) = (pic G).restrict (columnBox a b) :=
      fun j a b ha hb hab => (hoff j (disjoint_image_heightShift_modelBox (by
          rcases hab with h | ⟨h, -⟩ | h
          exacts [.inl (by linarith), .inr (by linarith), .inr (by linarith)]))
        (disjoint_image_heightShift_modelBox (by
          rcases hab with h | ⟨-, h⟩ | h
          exacts [.inl (by linarith), .inl (by linarith), .inr (by linarith)]))).trans
        (hgG j (columnBox_subset ha hb))
    have hsq : ∀ (H : SpaceRibbonGraph r) (j : Option D),
        (∀ U ⊆ columnBox (-2) 5, (pic H).restrict U = (pic (T₂ (some j))).restrict U) →
        ∃ W : SpaceRibbonGraph r, H.IsIsotopic W ∧ pic W = (pic H).map stackSqueeze ∧
          IsDrawing ((pic W).restrict closedBox) (d₁.comp d₂) ∧
          IsStraightRow (pic W) t x (-(1 + 1 / 6)) (-1) ∧
          IsStraightRow (pic W) t x 1 (1 + 1 / 6) := by
      intro H j hH
      have hr : ∀ {a b : ℝ}, -2 ≤ a → b ≤ 5 → (b ≤ -1 ∨ (1 ≤ a ∧ b ≤ 2) ∨ 4 ≤ a) →
          (pic H).restrict (columnBox a b) = (pic G).restrict (columnBox a b) :=
        fun ha hb hab => (hH _ (columnBox_subset ha hb)).trans (hrows j ha hb hab)
      refine exists_squeezed_drawing
        ((hlow.mono le_rfl (by linarith)).congr (hr le_rfl (by norm_num) (.inl le_rfl)))
        (isStraightRow_nil ?_)
        ((htop.mono (by linarith) le_rfl).congr (hr (by norm_num) le_rfl (.inr (.inr le_rfl))))
        ?_ ?_
      · rw [hr (by norm_num) (by norm_num) (.inr (.inl ⟨le_rfl, le_rfl⟩))]
        exact hmid
      · rw [hH _ (closedBox_eq_columnBox ▸ columnBox_subset (by norm_num) (by norm_num))]
        exact hcub j
      · rw [hH _ (columnBox_subset (by norm_num) (by norm_num))]
        exact hdraw₂ (some j)
    obtain ⟨W₀, -, hW₀, hW₀d, -⟩ := hsq _ none fun _ _ => rfl
    refine ⟨fun U h₀ h₃ => hoff none h₀ h₃, ?_, fun Ω => ?_⟩
    · exact (show pic W₀ = _ from hW₀) ▸ hW₀d
    have hKL : Disjoint L.image K := hL.mono_right (columnBox_subset (by norm_num) (by norm_num))
    have hiff := disjoint_image_iff_of_restrict_eq hKL ((hKeq none).trans rfl)
    by_cases hd : Disjoint L.image G.1.image
    swap
    · simp [valueWithLoops, hd, mt hiff.1 hd]
    have hd' := hiff.2 hd
    simp only [valueWithLoops, dif_pos hd, dif_pos hd']
    refine Finset.sum_congr rfl fun c _ => congrArg (_ * ·) ?_
    let j : Option D := some (⟨hd⟩, c)
    rw [value_eq_value_of_isIsotopic
      (show (G.withLoops L c hd).IsIsotopic (T₂ (some j)) from hiso j)]
    obtain ⟨W, hWiso, hW, hWd, hWrow⟩ := hsq (T₂ (some j)) j fun _ _ => rfl
    obtain ⟨W', hW'iso, hW', hW'd, hW'row⟩ := hsq (withLoops (T₂ (some none)) L c hd') none
      fun U hU => restrict_withLoops _ L c hd' (hL.mono_right hU)
    rw [value_eq_value_of_isIsotopic hW'iso, value_eq_value_of_isIsotopic hWiso]
    have hz := sum_mul_value_eq_zero_of_substitution ![W', W] ![1, -1]
      (fun _ => d₁.comp d₂) ?_ ?_ (δ := 1 / 6) (by norm_num) (x := x) (x' := x) ?_
      (hP.imp fun e he => ⟨List.mem_append_left _ he.1, he.2⟩) ?_
    · simpa [Fin.sum_univ_two, add_neg_eq_zero] using hz
    · have he : (pic W').restrict closedBoxᶜ = (pic W).restrict closedBoxᶜ := by
        rw [show pic W' = _ from hW', show pic W = _ from hW, RibbonPicture.restrict_map,
          RibbonPicture.restrict_map, closedBox_eq_columnBox, preimage_compl,
          stackSqueeze_preimage_columnBox, show (3 : ℝ) * -1 + 3 / 2 = -(3 / 2) by norm_num,
          show (3 : ℝ) * 1 + 3 / 2 = 9 / 2 by norm_num, ← hK]
        refine congrArg (RibbonPicture.map stackSqueeze) ?_
        rw [show pic (withLoops (T₂ (some none)) L c hd') = _ from ofGraph_withLoops _ L c hd',
          RibbonPicture.restrict_union, hKeq j,
          show pic (gr₁ (some j)) = _ from ofGraph_withLoops G L c hd,
          RibbonPicture.restrict_union]
        exact congrArg _ (hKeq none)
      intro i i'
      fin_cases i <;> fin_cases i'
      exacts [rfl, he, he.symm, rfl]
    · intro i
      fin_cases i
      exacts [hW'd, hWd]
    · intro i
      fin_cases i
      exacts [hW'row, hWrow]
    · simp [Fin.sum_univ_two]
  -- the other order
  intro ht
  obtain ⟨S, hSiso, hS⟩ := exists_isIsotopic_shifted (T₂ none) (-3)
  have hTS : T.IsIsotopic S :=
    (((hTdiso.trans _ _ _ (hiso₁ none)).trans _ _ _ hTuiso).trans _ _ _ (hiso₂ none)).trans
      _ _ _ hSiso
  have hSoff : ∀ {U : Set E3}, Disjoint U (heightShift 0 '' modelBox) →
      Disjoint U (heightShift 3 '' modelBox) → (pic S).restrict U = (pic T).restrict U := by
    intro U h₀ h₃
    rw [show pic S = _ from hS, RibbonPicture.restrict_map,
      show (pic (T₂ none)).restrict (heightShift (-3) ⁻¹' U) = _ from
        hoff₂ none _ (disjoint_preimage_modelBox (by norm_num) h₀),
      show RibbonPicture.ofGraph (gr₂ none).1 = pic Tu from rfl,
      hTu_off (disjoint_preimage_modelBox (by norm_num) h₃), map_shift_shift, ← preimage_comp,
      show heightShift (-3) ∘ heightShift 3 = id from funext fun z => by
        rw [Function.comp_apply, heightShift_heightShift, add_neg_cancel, heightShift_zero]]
    simp [map_shift_zero]
  have hnone : ∀ {a b : ℝ}, b ≤ -1 ∨ 4 ≤ a → ((pic S).restrict (columnBox a b)).points = ∅ := by
    intro a b hab
    rw [hSoff (disjoint_image_heightShift_modelBox (by
        rcases hab with h | h; exacts [.inl (by linarith), .inr (by linarith)]))
      (disjoint_image_heightShift_modelBox (by
        rcases hab with h | h; exacts [.inl (by linarith), .inr (by linarith)]))]
    refine eq_empty_of_forall_notMem fun z hz => ?_
    rcases hz with ⟨d, hd, rfl⟩ | hz
    · obtain ⟨-, h1, h4⟩ := hTin _ (.inl ⟨d, hd.1, rfl⟩)
      rcases hab with h | h <;> linarith [hd.2.2.2.1, hd.2.2.2.2]
    · obtain ⟨q, ⟨hq, p, hp⟩, -⟩ := mem_iUnion₂.1 hz
      obtain ⟨-, h1, h4⟩ := hTin _ (.inr (mem_iUnion₂.2 ⟨q, hq, p, rfl⟩))
      rcases hab with h | h <;> linarith [hp.2.2.1, hp.2.2.2]
  have hS₁ : IsDrawing ((pic S).restrict closedBox) d₂ := by
    rw [show pic S = _ from hS, RibbonPicture.restrict_map, closedBox_eq_columnBox,
      heightShift_preimage_columnBox]
    norm_num
    exact hdraw₂ none
  have hS₂ : IsDrawing (((pic S).restrict (columnBox 2 4)).map (heightShift (-3))) d₁ := by
    rw [show pic S = _ from hS, RibbonPicture.restrict_map, heightShift_preimage_columnBox,
      show (pic (T₂ none)).restrict (columnBox (2 - -3) (4 - -3)) = _ from
        hoff₂ none _ (disjoint_image_heightShift_modelBox (.inr (by norm_num))),
      show RibbonPicture.ofGraph (gr₂ none).1 = _ from hTu, RibbonPicture.restrict_map,
      heightShift_preimage_columnBox, map_shift_shift, map_shift_shift]
    norm_num [map_shift_zero]
    have := hdraw₁ none
    rwa [closedBox_eq_columnBox] at this
  obtain ⟨W, hWiso, hW⟩ := exists_isIsotopic_squeezed S
  have hd : IsDrawing ((pic W).restrict closedBox) (d₂.comp d₁) := by
    rw [show pic W = _ from hW]
    refine isDrawing_squeeze_stacked (y := x) (isStraightRow_nil (hnone (.inl le_rfl))) ?_
      (isStraightRow_nil (hnone (.inr le_rfl))) hS₁ hS₂
    exact (hTrow.mono (by linarith) (by linarith)).congr (hSoff
      (disjoint_image_heightShift_modelBox (.inr (by norm_num)))
      (disjoint_image_heightShift_modelBox (.inl (by norm_num))))
  have hself : (pic W).restrict closedBox = pic W := by
    refine RibbonPicture.restrict_eq_self ?_
    rw [show pic W = _ from hW, RibbonPicture.points_map, image_subset_iff,
      closedBox_eq_columnBox, stackSqueeze_preimage_columnBox]
    refine fun z hz => by_contra fun hm => ?_
    rw [show (3 : ℝ) * -1 + 3 / 2 = -(3 / 2) by norm_num,
      show (3 : ℝ) * 1 + 3 / 2 = 9 / 2 by norm_num] at hm
    have hsub : ∀ {A : Set E3}, A ⊆ columnBox (-1) 1 ∨ A ⊆ columnBox 2 4 → Disjoint Kᶜ A :=
      fun hA => disjoint_compl_left.mono_right (hA.elim
        (fun h => h.trans (columnBox_subset (by norm_num) (by norm_num)))
        fun h => h.trans (columnBox_subset (by norm_num) (by norm_num)))
    have hzT := RibbonLevel.mem_points_restrict hz (show z ∈ Kᶜ from hm)
    rw [hSoff (hsub (.inl image_lower_subset)) (hsub (.inr image_upper_subset))] at hzT
    exact hm (columnBox_subset (by norm_num) (by norm_num)
      (hTin z (RibbonPicture.points_restrict_subset _ _ hzT)).1)
  rw [hself] at hd
  have hstrand : T.HasProjectiveStrand :=
    hasProjectiveStrand_of_isStraightRow (A := 1 - η) (B := 2 + η) (by linarith) hTrow hP
  obtain ⟨e, he⟩ := (hasProjectiveStrand_iff_of_isIsotopic (hTS.trans _ _ _ hWiso)).1 hstrand
  obtain ⟨y, hy, p, hp, hpc⟩ := RibbonLevel.exists_end_of_isDrawing hd e
  obtain ⟨v, hv⟩ := exists_isProjectiveRenormalizedValue (d₂.comp d₁) ⟨y, hy, p, hp, by rwa [hpc]⟩
  rw [HasValue.value_eq ⟨W, _, hTS.trans _ _ _ hWiso, hd, hv⟩]
  refine isLevelValue_unique isModifiedTrace_typicalTrace
    (isLevelValue_of_isProjectiveRenormalizedValue hv)
    ⟨t, d₂.slices, d₁.slices, d₂.isPath, d₁.isPath, ht, rfl, ?_, rfl⟩
  obtain ⟨a, ha, haP⟩ := hP
  exact ⟨a, ha, generated_of_projective a.1⟩

end Canon.SpaceRibbonGraph

end
