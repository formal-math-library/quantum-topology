import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ClosedUp
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StackedCubes
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.TurnedDrawing

/-!
# A column cut between two cubes

Graphs that show one picture in a cube and meet it only in a straight row from below are isotopic
to graphs that draw there one diagram onto no ends, with the rest unchanged; likewise for a row
from above and a diagram from no ends. A column with two such cubes and nothing between them
draws, after the squeeze of the heights, the composite of the two diagrams.

## Main results

* `Canon.Skein.exists_lower_drawing`, `Canon.Skein.exists_upper_drawing`
* `Canon.Skein.isStraightRow_nil`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space)
open RibbonTangle (IsCollared HasEnds levelSet)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space} {t : List (TangleEnd κ)}
  {x : Fin t.length → ℝ}

/-- A graph that meets a cube only in a straight row from below is collared along it. -/
private lemma isCollared_lower {η : ℝ} (hη : 0 < η)
    (hrow : IsStraightRow (RibbonPicture.ofGraph T.1) t x (-1) (-1 + η))
    (hin : ∀ z ∈ (RibbonPicture.ofGraph T.1).points, z ∈ closedBox →
      |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 < 1) :
    IsCollared (axisAffine (fun _ => 1) 0) T η := by
  have hid : ∀ z : Space, axisAffine (fun _ => 1) 0 z = z := fun z => PiLp.ext fun i => by simp
  refine isCollared_axisAffine (fun _ => one_ne_zero) (by norm_num) (by simp) hη
    (fun z hz hm => hin z (hid z ▸ hm) hz) (fun d hd z hz hde hle => ?_)
    fun q hq p z hz hqe => ?_
  · rw [hid] at hde
    have hz' : z ∈ columnBox (-1) (-1 + η) :=
      ⟨hz 0, hz 2, by linarith [(abs_le.1 (hz 1)).1], hle⟩
    obtain ⟨j, -, h2, hleft, hend, -, -⟩ := hrow.straight d hd (hde ▸ hz')
    refine ⟨h2, hleft, fun h0 => ?_⟩
    have := hend.2
    rw [h0] at this
    cases (t.get j).2 <;> simp at this
  · rw [hid] at hqe
    by_contra hle
    exact (hrow.coupons.subset ⟨hq, p, hqe ▸
      (⟨hz 0, hz 2, by linarith [(abs_le.1 (hz 1)).1], not_lt.1 hle⟩ :
        z ∈ columnBox (-1) (-1 + η))⟩).elim

/-- The upper cube seen after a half turn, in the coordinates of space. -/
private lemma heightShift_comp_halfTurnCube :
    heightShift 3 ∘ halfTurnCube = axisAffine ![-1, -1, 1] !₂[0, 3, 0] :=
  funext fun z => PiLp.ext fun i => by fin_cases i <;> simp [heightShift, halfTurnCube]

/-- A graph that meets a cube only in a straight row from above is collared along the turned
cube. -/
private lemma isCollared_upper {η : ℝ} (hη : 0 < η)
    (hrow : IsStraightRow (RibbonPicture.ofGraph T.1) t x (4 - η) 4)
    (hin : ∀ z ∈ (RibbonPicture.ofGraph T.1).points, z ∈ columnBox 2 4 →
      |z 0| < 1 ∧ |z 2| < 1 ∧ 2 < z 1) :
    IsCollared (heightShift 3 ∘ halfTurnCube) T η := by
  rw [heightShift_comp_halfTurnCube]
  set A := axisAffine ![-1, -1, 1] !₂[(0 : ℝ), 3, 0]
  have hA : ∀ z : Space, A z 0 = -z 0 ∧ A z 1 = 3 - z 1 ∧ A z 2 = z 2 := fun z => by
    simp [A]; ring
  refine isCollared_axisAffine (fun k => by fin_cases k <;> simp) (by norm_num) (by simp) hη
    (fun z hz hm => ?_) (fun d hd z hz hde hle => ?_) fun q hq p z hz hqe => ?_
  all_goals obtain ⟨a0, a1, a2⟩ := hA z
  all_goals have h0 : |A z 0| ≤ 1 := by rw [a0, abs_neg]; exact hz 0
  all_goals have h2 : |A z 2| ≤ 1 := by rw [a2]; exact hz 2
  all_goals have h1 := abs_le.1 (hz 1)
  · obtain ⟨b0, b2, b1⟩ := hin _ hm ⟨h0, h2, by linarith, by linarith⟩
    rw [a0, abs_neg] at b0
    exact ⟨b0, a2 ▸ b2, by linarith⟩
  · have hz' : A z ∈ columnBox (4 - η) 4 := ⟨h0, h2, by linarith, by linarith⟩
    obtain ⟨j, -, hp2, hleft, hend, -, -⟩ := hrow.straight d hd (hde ▸ hz')
    refine ⟨hp2, hleft, fun hd0 => ?_⟩
    have := hend.2
    rw [hd0] at this
    cases (t.get j).2 <;> simp at this
  · by_contra hle
    exact (hrow.coupons.subset ⟨hq, p, hqe ▸
      (⟨h0, h2, by linarith [not_lt.1 hle], by linarith⟩ : A z ∈ columnBox (4 - η) 4)⟩).elim

/-- The cube `h` units higher is a column. -/
private lemma image_heightShift_closedBox (h : ℝ) :
    heightShift h '' closedBox = columnBox (h - 1) (h + 1) := by
  rw [image_eq_preimage_of_inverse (g := heightShift (-h))
    (fun z => PiLp.ext fun i => by fin_cases i <;> simp [heightShift])
    (fun z => PiLp.ext fun i => by fin_cases i <;> simp [heightShift]),
    closedBox_eq_columnBox, heightShift_preimage_columnBox]
  congr 1 <;> ring

/-- The open cube `h` units higher is in the closed one. -/
private lemma image_heightShift_modelBox_subset (h : ℝ) :
    heightShift h '' modelBox ⊆ columnBox (h - 1) (h + 1) :=
  (image_mono RibbonTangle.modelBox_subset_closedBox).trans_eq (image_heightShift_closedBox h)

/-- A translation of the heights is a positive embedding. -/
lemma isPositiveEmbedding_heightShift (h : ℝ) :
    IsPositiveEmbedding (standardOrientation 3) (heightShift h) :=
  Closure.isPositiveEmbedding_identity.comp_axisAffine (fun _ => one_pos) _

/-- The picture moved by no height. -/
private lemma map_heightShift_zero (P : SpacePicture κ Coupon) :
    (P.map (heightShift 0) : SpacePicture κ Coupon) = P := by
  rw [show heightShift 0 = id from funext fun z => PiLp.ext fun i => by
    fin_cases i <;> simp [heightShift]]
  refine Prod.ext ?_ ?_ <;> simp [RibbonPicture.map, RibbonPicture.ribbons, RibbonPicture.coupons,
    tangentMap_id, RibbonPoint.framed, RibbonPoint.direction, RibbonPoint.colour]

/-- A cube without the faces misses the columns beyond its top and bottom. -/
lemma disjoint_image_heightShift_modelBox {a b h : ℝ} (hab : b ≤ h - 1 ∨ h + 1 ≤ a) :
    Disjoint (columnBox a b) (heightShift h '' modelBox) :=
  disjoint_left.2 fun z hz ⟨w, hw, e⟩ => by
    have h1 := abs_lt.1 (hw 1)
    have h2 : z 1 = w 1 + h := by rw [← e]; simp [heightShift]
    rcases hab with hab | hab <;> linarith [hz.2.2.1, hz.2.2.2]

/-- A drawn cube meets a row through one of its faces in the ends of the row. -/
private lemma ends_eq {G : RibbonTangle.Tangle κ Coupon} {s : List (TangleEnd κ)} {e h a b : ℝ}
    (hs : HasEnds (RibbonPicture.ofGraph G) (levelSet G e) s) (he : |e| ≤ 1)
    (heq : (RibbonPicture.ofGraph T.1).restrict (heightShift h '' closedBox) =
      (RibbonPicture.ofGraph G).map (heightShift h))
    (hrow : IsStraightRow (RibbonPicture.ofGraph T.1) t x a b) (hmem : e + h ∈ Icc a b) :
    s = t := by
  have h1 := hasEnds_map_axisAffine (fun _ => one_pos) !₂[0, h, 0] hs
  rw [levelSet, ← level_map_axisAffine (c := fun _ => 1) one_ne_zero,
    show (1 : ℝ) * e + (!₂[(0 : ℝ), h, 0] : Space) 1 = e + h by simp] at h1
  change HasEnds (RibbonPicture.map (heightShift h) _) {z ∈ RibbonPicture.ribbonSet
    (RibbonPicture.map (heightShift h) _) | _} s at h1
  rw [← heq, image_heightShift_closedBox] at h1
  refine h1.unique (hrow.hasEnds hmem fun z hz => ⟨fun hm => ⟨hm.1, hm.2.1⟩,
    fun hm => ⟨hm.1, hm.2, ?_⟩⟩)
  rw [hz]
  constructor <;> linarith [abs_le.1 he]

/-- **The lower cube.** Graphs with one picture in the cube, which they meet only in a straight
row from below, are isotopic to graphs, the same off the open cube, that draw there one diagram
onto no ends. -/
theorem exists_lower_drawing {ι : Type*} [Nonempty ι]
    (T : ι → ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))) {η : ℝ}
    (hη : 0 < η)
    (heq : ∀ i j, (RibbonPicture.ofGraph (T i).1).restrict (columnBox (-1) 1) =
      (RibbonPicture.ofGraph (T j).1).restrict (columnBox (-1) 1))
    (hrow : ∀ i, IsStraightRow (RibbonPicture.ofGraph (T i).1) t x (-1) (-1 + η))
    (hin : ∀ i, ∀ z ∈ (RibbonPicture.ofGraph (T i).1).points, z ∈ columnBox (-1) 1 →
      |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 < 1) :
    ∃ d₁ : SlicedTangle κ Coupon t [],
      ∀ i, ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
        (T i).IsIsotopic T' ∧
        (∀ U, Disjoint U (heightShift 0 '' modelBox) →
          (RibbonPicture.ofGraph T'.1).restrict U = (RibbonPicture.ofGraph (T i).1).restrict U) ∧
        IsDrawing ((RibbonPicture.ofGraph T'.1).restrict closedBox) d₁ := by
  have hid : axisAffine (fun _ => 1) (0 : Space) = heightShift 0 := funext fun z =>
    PiLp.ext fun i => by fin_cases i <;> simp [heightShift]
  have himg : heightShift 0 '' closedBox = columnBox (-1) 1 := by
    rw [image_heightShift_closedBox]; norm_num
  obtain ⟨G₁, -, s₁, d₁, -, hd₁, hs₁, -, hT₁⟩ :=
    RibbonTangle.exists_common_drawing (isPositiveEmbedding_heightShift 0) (T := T) (δ := min η 1)
      (fun i => hid ▸ isCollared_lower (lt_min hη one_pos)
        ((hrow i).mono le_rfl (by linarith [min_le_left η 1]))
        fun z hz hb => hin i z hz (closedBox_eq_columnBox ▸ hb))
      fun i j => by rw [himg]; exact heq i j
  choose T₁ hiso hbox hoff using hT₁
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hrow₁ : IsStraightRow (RibbonPicture.ofGraph (T₁ i₀).1) t x (-1) (-1) := by
    refine ((hrow i₀).mono le_rfl (by linarith)).congr ?_
    rw [hoff i₀ _ (disjoint_image_heightShift_modelBox (.inl (by norm_num)))]
  obtain rfl : s₁ = t := ends_eq hs₁ (by norm_num) (hbox i₀) hrow₁ (by norm_num)
  refine ⟨d₁, fun i => ⟨T₁ i, hiso i, hoff i, ?_⟩⟩
  have h := hbox i
  rw [himg, map_heightShift_zero] at h
  rw [closedBox_eq_columnBox, h]
  exact hd₁

/-- **The upper cube.** Graphs with one picture in the cube three units higher, which they meet
only in a straight row from above, are isotopic to graphs, the same off the open cube, that draw
there one diagram from no ends. -/
theorem exists_upper_drawing {ι : Type*} [Nonempty ι]
    (T : ι → ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))) {η : ℝ}
    (hη : 0 < η)
    (heq : ∀ i j, (RibbonPicture.ofGraph (T i).1).restrict (columnBox 2 4) =
      (RibbonPicture.ofGraph (T j).1).restrict (columnBox 2 4))
    (hrow : ∀ i, IsStraightRow (RibbonPicture.ofGraph (T i).1) t x (4 - η) 4)
    (hin : ∀ i, ∀ z ∈ (RibbonPicture.ofGraph (T i).1).points, z ∈ columnBox 2 4 →
      |z 0| < 1 ∧ |z 2| < 1 ∧ 2 < z 1) :
    ∃ d₂ : SlicedTangle κ Coupon [] t,
      ∀ i, ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
        (T i).IsIsotopic T' ∧
        (∀ U, Disjoint U (heightShift 3 '' modelBox) →
          (RibbonPicture.ofGraph T'.1).restrict U = (RibbonPicture.ofGraph (T i).1).restrict U) ∧
        IsDrawing (((RibbonPicture.ofGraph T'.1).restrict (columnBox 2 4)).map
          (heightShift (-3))) d₂ := by
  have himg : heightShift 3 '' closedBox = columnBox 2 4 := by
    rw [image_heightShift_closedBox]; norm_num
  obtain ⟨G₂, -, s₂, d₂, -, hd₂, hs₂, hT₂⟩ :=
    RibbonTangle.exists_common_drawing_above (isPositiveEmbedding_heightShift 3) (T := T)
      (δ := min η 1)
      (fun i => isCollared_upper (lt_min hη one_pos)
        ((hrow i).mono (by linarith [min_le_left η 1]) le_rfl) (hin i))
      fun i j => by rw [himg]; exact heq i j
  choose T₂ hiso hbox hoff using hT₂
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hrow₂ : IsStraightRow (RibbonPicture.ofGraph (T₂ i₀).1) t x 4 4 := by
    refine ((hrow i₀).mono (by linarith) le_rfl).congr ?_
    rw [hoff i₀ _ (disjoint_image_heightShift_modelBox (.inr (by norm_num)))]
  obtain rfl : s₂ = t := ends_eq hs₂ (by norm_num) (hbox i₀) hrow₂ (by norm_num)
  refine ⟨d₂, fun i => ⟨T₂ i, hiso i, hoff i, ?_⟩⟩
  have h := hbox i
  rw [himg] at h
  rw [h, map_heightShift_heightShift]
  exact hd₂

/-- A part of a picture with no points is a straight row of no ends. -/
theorem isStraightRow_nil {P : SpacePicture κ Coupon} {a b : ℝ}
    (h : (P.restrict (columnBox a b)).points = ∅) :
    IsStraightRow P ([] : List (TangleEnd κ)) (fun j => j.elim0) a b := by
  refine ⟨fun j => j.elim0, fun j => j.elim0, ?_, fun j => j.elim0, fun d hd hm => ?_⟩
  · refine eq_empty_of_forall_notMem fun c ⟨hc, p, hp⟩ => ?_
    exact h.subset (.inr (mem_iUnion₂.2 ⟨c, ⟨hc, p, hp⟩, p, rfl⟩))
  · exact (h.subset (.inl ⟨d, ⟨hd, hm⟩, rfl⟩)).elim

end Canon.Skein

end
