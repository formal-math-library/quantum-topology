import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Compact
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.DrawingTurn
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepRescale
import Canon.Other.Proofs.Lemmas.Skein.KinkValue
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.ArcsPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.MovedPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.SlabPictures
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.StackedWord
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.CommonDrawing
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepBottom

/-!
# A slab closed up to a drawing

Graphs that show words of slices in a slab, only strands that cross the two levels in the plane of
the drawing near them, and agree below and above the slab are isotopic to drawings of the words
between a common word from no ends and a common word to no ends.

## Main definitions

* `Canon.Skein.SlabPosition`

## Main results

* `Canon.Skein.exists_closed_up`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open RibbonExamples (Space)
open RibbonTangle (IsCollared HasEnds IsEnd restrict_ribbonSet isCollared_iff levelSet)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- Between the levels `y₀` and `y₁` the picture shows the word `w` with the ends `s` below and
`t` above; within `e` of the slab outside it are only strands transverse to the levels in the
plane of the drawing, and no coupon is below the slab. -/
structure SlabPosition (P : SpacePicture κ Coupon) (w : List (SlicedTangle.Slice κ Coupon))
    (s t : List (TangleEnd κ)) (y₀ y₁ e : ℝ) : Prop where
  pos : 0 < e
  lt : y₀ < y₁
  word : IsWordPicture P w s y₀ y₁
  bottom : HasEnds P {z ∈ P.ribbonSet | z 1 = y₀} s
  top : HasEnds P {z ∈ P.ribbonSet | z 1 = y₁} t
  coupons : ∀ q ∈ P.coupons, ∀ p, q.1 p 1 ∈ Ioo y₀ y₁ ∨ y₁ + e < q.1 p 1
  straight : ∀ d ∈ P.ribbons,
    d.framed.proj 1 ∈ Icc (y₀ - e) y₀ ∪ Icc y₁ (y₁ + e) →
      d.framed.proj 2 = 0 ∧ IsFramedLeft d ∧ coord 1 d.direction ≠ 0

/-- Pictures with one part in a region that contains a level have one list of ends there. -/
lemma hasEnds_level_congr {P Q : SpacePicture κ Coupon} {U : Set Space} {y : ℝ}
    {s : List (TangleEnd κ)} (h : HasEnds P {z ∈ P.ribbonSet | z 1 = y} s)
    (heq : P.restrict U = Q.restrict U) (hP : ∀ z ∈ P.ribbonSet, z 1 = y → z ∈ U)
    (hQ : ∀ z ∈ Q.ribbonSet, z 1 = y → z ∈ U) : HasEnds Q {z ∈ Q.ribbonSet | z 1 = y} s := by
  have hrib : ∀ d : RibbonPoint κ (𝓡 3) Space,
      d ∈ P.ribbons ∧ d.framed.proj ∈ U ↔ d ∈ Q.ribbons ∧ d.framed.proj ∈ U :=
    fun d => Set.ext_iff.1 (congrArg Prod.fst heq) d
  have hset : {z ∈ P.ribbonSet | z 1 = y} = {z ∈ Q.ribbonSet | z 1 = y} := by
    ext z
    constructor <;> rintro ⟨⟨d, hd, rfl⟩, hy⟩
    exacts [⟨⟨d, ((hrib d).1 ⟨hd, hP _ ⟨d, hd, rfl⟩ hy⟩).1, rfl⟩, hy⟩,
      ⟨⟨d, ((hrib d).2 ⟨hd, hQ _ ⟨d, hd, rfl⟩ hy⟩).1, rfl⟩, hy⟩]
  exact hset ▸ h.congr (Q := Q) (hset ▸ fun z hz => hz.1) fun d hd hm =>
    ⟨d, ((hrib d).2 ⟨hd, hQ _ ⟨d, hd, rfl⟩ hm.2⟩).1, rfl, rfl, 1, one_pos, (one_mul _).symm⟩

/-- The points on a level after a scaling by factors with a nonzero middle one. -/
lemma level_map_axisAffine {P : SpacePicture κ Coupon} {c : Fin 3 → ℝ} (hc : c 1 ≠ 0) (b : Space)
    (y : ℝ) : {z ∈ (P.map (axisAffine c b) : SpacePicture κ Coupon).ribbonSet |
        z 1 = c 1 * y + b 1} = axisAffine c b '' {z ∈ P.ribbonSet | z 1 = y} := by
  ext z
  constructor
  · rintro ⟨⟨_, ⟨d, hd, rfl⟩, rfl⟩, hy⟩
    change axisAffine c b d.framed.proj 1 = _ at hy
    exact ⟨_, ⟨⟨d, hd, rfl⟩, by simpa [hc] using hy⟩, rfl⟩
  · rintro ⟨_, ⟨⟨d, hd, rfl⟩, rfl⟩, rfl⟩
    exact ⟨⟨_, ⟨d, hd, rfl⟩, rfl⟩, by simp⟩

/-- A scaling by positive factors carries the ends on a level to ends. -/
lemma hasEnds_map_axisAffine {P : SpacePicture κ Coupon} {c : Fin 3 → ℝ} (hc : ∀ i, 0 < c i)
    (b : Space) {A : Set Space} {s : List (TangleEnd κ)} (h : HasEnds P A s) :
    HasEnds (P.map (axisAffine c b)) (axisAffine c b '' A) s := by
  obtain ⟨l, rfl, hp, hm, hA, he⟩ := h
  refine ⟨l.map fun p => (p.1, axisAffine c b p.2), by simp [Function.comp_def],
    List.pairwise_map.2 (hp.imp fun h => by simp [hc 0, h]), fun z => ?_, ?_,
    fun p hpl d hd e => ?_⟩
  · simp only [mem_image, hm, List.mem_map, List.map_map, comp_apply]
    exact ⟨fun ⟨u, ⟨p, hp, hu⟩, e⟩ => ⟨p, hp, hu ▸ e⟩,
      fun ⟨p, hp, e⟩ => ⟨p.2, ⟨p, hp, rfl⟩, e⟩⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨d, hd, rfl⟩ := hA hu
    exact ⟨_, ⟨d, hd, rfl⟩, rfl⟩
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hpl
    obtain ⟨d, hd, rfl⟩ := hd
    have hinj : Injective (axisAffine c b) := fun u v huv => PiLp.ext fun i => by
      simpa [(hc i).ne'] using congrArg (fun z : Space => z i) huv
    obtain ⟨h1, h2⟩ := he p hp' d hd (hinj e)
    refine ⟨h1, ?_⟩
    show bif p.1.2 then 0 < coord 1 (tangentMap (𝓡 3) (𝓡 3) (axisAffine c b) d.direction)
      else coord 1 (tangentMap (𝓡 3) (𝓡 3) (axisAffine c b) d.direction) < 0
    rw [show coord 1 (tangentMap (𝓡 3) (𝓡 3) (axisAffine c b) d.direction) =
      c 1 * coord 1 d.direction from
      (congrArg (coord 1) (tangentMap_axisAffine c b _ d.direction.2)).trans
        (axisScale_apply c d.direction.2 1)]
    cases hb : p.1.2 <;> simp only [hb, cond_true, cond_false] at h2 ⊢
    exacts [mul_neg_of_pos_of_neg (hc 1) h2, mul_pos (hc 1) h2]

/-- The half turn carries ends to the turned ends. -/
lemma hasEnds_map_halfTurnCube {P : SpacePicture κ Coupon} {A : Set Space}
    {s : List (TangleEnd κ)} (h : HasEnds P A s) :
    HasEnds (P.map halfTurnCube) (halfTurnCube '' A) (turnEnds s) := by
  obtain ⟨l, rfl, hp, hm, hA, he⟩ := h
  refine ⟨(l.map fun p => (p.1.flip, halfTurnCube p.2)).reverse, ?_, ?_, fun z => ?_, ?_,
    fun p hpl d hd e => ?_⟩
  · simp [turnEnds, List.map_reverse, List.map_map, Function.comp_def]
  · rw [List.pairwise_reverse, List.pairwise_map]
    exact hp.imp fun h => by simp [halfTurnCube]; linarith
  · simp only [mem_image, hm, List.mem_map, List.map_reverse, List.mem_reverse, List.map_map,
      comp_apply]
    exact ⟨fun ⟨u, ⟨p, hp, hu⟩, e⟩ => ⟨p, hp, hu ▸ e⟩,
      fun ⟨p, hp, e⟩ => ⟨p.2, ⟨p, hp, rfl⟩, e⟩⟩
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨d, hd, rfl⟩ := hA hu
    exact ⟨_, ⟨d, hd, rfl⟩, rfl⟩
  · obtain ⟨p, hp', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hpl)
    obtain ⟨d, hd, rfl⟩ := hd
    obtain ⟨h1, h2⟩ := he p hp' d hd (LeftInverse.injective halfTurnCube_halfTurnCube e)
    refine ⟨h1, ?_⟩
    show bif !p.1.2 then 0 < coord 1 (tangentMap (𝓡 3) (𝓡 3) halfTurnCube d.direction)
      else coord 1 (tangentMap (𝓡 3) (𝓡 3) halfTurnCube d.direction) < 0
    rw [coord_tangentMap_halfTurnCube]
    cases hb : p.1.2 <;> simp [hb] at h2 ⊢ <;> linarith

/-- A graph that keeps off the sides and the top of an axis parallel box and meets its bottom as a
drawing does is collared along the box. -/
lemma isCollared_axisAffine {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space} {c : Fin 3 → ℝ}
    {b : Space} {δ : ℝ} (hc : ∀ i, c i ≠ 0) (hcc : 0 < c 0 * c 1) (hb : b 2 = 0) (hδ : 0 < δ)
    (hside : ∀ z ∈ closedBox, axisAffine c b z ∈ (RibbonPicture.ofGraph T.1).points →
      |z 0| < 1 ∧ |z 2| < 1 ∧ z 1 < 1)
    (hnear : ∀ d ∈ (RibbonPicture.ofGraph T.1).ribbons, ∀ z ∈ closedBox,
      d.framed.proj = axisAffine c b z → z 1 ≤ -1 + δ →
        d.framed.proj 2 = 0 ∧ IsFramedLeft d ∧ coord 1 d.direction ≠ 0)
    (hcoup : ∀ q ∈ (RibbonPicture.ofGraph T.1).coupons, ∀ p, ∀ z ∈ closedBox,
      q.1 p = axisAffine c b z → -1 + δ < z 1) :
    IsCollared (axisAffine c b) T δ := by
  have hd : ∀ z, (mfderiv (𝓡 3) (𝓡 3) (axisAffine c b) z : Space →L[ℝ] Space) = axisScale c :=
    fun z => by
      rw [mfderiv_eq_fderiv]
      exact ((axisScale c).hasFDerivAt.add_const b).fderiv
  refine isCollared_iff.2 ⟨hδ, fun d hd' z hz he => ?_, fun q hq p z hz he => ?_⟩
  · obtain ⟨h0, h2, h1⟩ := hside z hz (he ▸ .inl ⟨d, hd', rfl⟩)
    refine ⟨h0, h2, h1, fun hle => ?_⟩
    obtain ⟨hz2, ⟨hf2, hcross⟩, hv1⟩ := hnear d hd' z hz he hle
    refine ⟨by simpa [he, hb, hc 2] using hz2, WithLp.toLp 2 fun i => coord i d.direction / c i,
      WithLp.toLp 2 fun i => coord i d.framed / c i, ?_, ?_, by simpa [hc 1] using hv1,
      by simpa [hc 2] using hf2, ?_⟩
    · rw [hd]
      refine PiLp.ext fun i => ?_
      exact ((axisScale_apply c _ i).trans (mul_div_cancel₀ _ (hc i))).symm
    · rw [hd]
      refine PiLp.ext fun i => ?_
      exact ((axisScale_apply c _ i).trans (mul_div_cancel₀ _ (hc i))).symm
    · show 0 < coord 0 d.direction / c 0 * (coord 1 d.framed / c 1) -
        coord 1 d.direction / c 1 * (coord 0 d.framed / c 0)
      have : coord 0 d.direction / c 0 * (coord 1 d.framed / c 1) -
          coord 1 d.direction / c 1 * (coord 0 d.framed / c 0) =
          (coord 0 d.direction * coord 1 d.framed - coord 1 d.direction * coord 0 d.framed) /
            (c 0 * c 1) := by
        field_simp
      rw [this]
      exact div_pos hcross hcc
  · have hlo := hcoup q hq p z hz he
    obtain ⟨h0, h2, h1⟩ := hside z hz (he ▸ .inr (mem_iUnion₂.2 ⟨q, hq, p, rfl⟩))
    refine ⟨fun i => ?_, hlo⟩
    fin_cases i
    exacts [h0, (show |z 1| < 1 from abs_lt.2 ⟨by linarith, h1⟩), h2]

/-- Positive scalings of the axes are reached by a motion of space. -/
lemma exists_moved_axisAffine (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space)
    {c : Fin 3 → ℝ} (hc : ∀ i, 0 < c i) (b : Space) :
    ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space, T.IsIsotopic T' ∧
      RibbonPicture.ofGraph T'.1 = (RibbonPicture.ofGraph T.1).map (axisAffine c b) := by
  set Φ : AmbientIsotopy :=
    { toFun := fun s z => WithLp.toLp 2 fun i => Real.exp (s * Real.log (c i)) * z i + s * b i
      invFun := fun s z => WithLp.toLp 2 fun i => Real.exp (-(s * Real.log (c i))) * (z i - s * b i)
      smooth := contDiff_piLp' 2 fun i => by fun_prop
      smooth_inv := contDiff_piLp' 2 fun i => by fun_prop
      left_inv := fun s z => PiLp.ext fun i => by
        simp [← mul_assoc, ← Real.exp_add]
      right_inv := fun s z => PiLp.ext fun i => by
        simp [← mul_assoc, ← Real.exp_add]
      map_zero := fun z => PiLp.ext fun i => by simp }
  obtain ⟨T', h, heq⟩ := T.exists_moved_ambient Φ
  refine ⟨T', h, heq.trans (congrArg (fun f => RibbonPicture.map f (RibbonPicture.ofGraph T.1)) ?_)⟩
  funext z
  exact PiLp.ext fun i => by simp [Φ, Real.exp_log (hc i)]

/-- The open box between the heights `lo` and `hi` over the square of half width `R`. -/
def openColumn (R lo hi : ℝ) : Set Space := {z | |z 0| < R ∧ |z 2| < R ∧ z 1 ∈ Ioo lo hi}

/-- The closed box between the heights `lo` and `hi` over the square of half width `R`. -/
def slabColumn (R lo hi : ℝ) : Set Space := {z | |z 0| ≤ R ∧ |z 2| ≤ R ∧ z 1 ∈ Icc lo hi}

/-- The box of half width `R` about a point of the middle axis. -/
lemma image_closedBox_eq_slabColumn {R : ℝ} (hR : 0 < R) (m : ℝ) :
    axisAffine (fun _ => R) !₂[0, m, 0] '' closedBox = slabColumn R (m - R) (m + R) := by
  rw [image_axisAffine_closedBox fun _ => hR]
  ext z
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 2, by
      have := abs_le.1 (h 1); simp at this; constructor <;> linarith⟩
  · intro h k
    fin_cases k
    · simpa using h.1
    · exact abs_le.2 (by simp; constructor <;> linarith [h.2.2.1, h.2.2.2])
    · simpa using h.2.1

/-- The open box of half width `R` about a point of the middle axis. -/
lemma image_modelBox_subset_openColumn {R : ℝ} (hR : 0 < R) (m : ℝ) :
    axisAffine (fun _ => R) !₂[0, m, 0] '' modelBox ⊆ openColumn R (m - R) (m + R) := by
  rintro _ ⟨u, hu, rfl⟩
  have := abs_lt.1 (hu 0)
  have := abs_lt.1 (hu 1)
  have := abs_lt.1 (hu 2)
  refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> nlinarith

/-- The points on a level after the half turn. -/
lemma level_map_halfTurnCube {P : SpacePicture κ Coupon} (y : ℝ) :
    {z ∈ (P.map halfTurnCube : SpacePicture κ Coupon).ribbonSet | z 1 = y} =
      halfTurnCube '' {z ∈ P.ribbonSet | z 1 = -y} := by
  ext z
  constructor
  · rintro ⟨⟨_, ⟨d, hd, rfl⟩, rfl⟩, hy⟩
    change halfTurnCube d.framed.proj 1 = y at hy
    exact ⟨_, ⟨⟨d, hd, rfl⟩, by simp [halfTurnCube] at hy ⊢; linarith⟩, rfl⟩
  · rintro ⟨_, ⟨⟨d, hd, rfl⟩, hy⟩, rfl⟩
    exact ⟨⟨_, ⟨d, hd, rfl⟩, rfl⟩, by simp [halfTurnCube] at hy ⊢; linarith⟩

/-- A picture that in a slab is a given one, with all its points over the square. -/
lemma restrict_slab_eq_slabColumn {P : SpacePicture κ Coupon} {R lo hi : ℝ}
    (h : ∀ z ∈ P.points, |z 0| ≤ R ∧ |z 2| ≤ R) :
    P.restrict {z | z 1 ∈ Icc lo hi} = P.restrict (slabColumn R lo hi) :=
  RibbonPicture.restrict_congr _ fun z hz =>
    ⟨fun hy => ⟨(h z hz).1, (h z hz).2, hy⟩, fun hy => hy.2.2⟩

/-- The points of a graph redrawn in a box are its old points or in the box. -/
lemma mem_or_mem_of_restrict_eq {P Q : SpacePicture κ Coupon} {B : Set Space}
    (h : ∀ U, Disjoint U B → Q.restrict U = P.restrict U) {z : Space} (hz : z ∈ Q.points) :
    z ∈ P.points ∨ z ∈ B := by
  refine (em (z ∈ B)).symm.imp_left fun hB => ?_
  have h' := RibbonLevel.mem_points_restrict (U := Bᶜ) hz hB
  rw [h _ disjoint_compl_left] at h'
  exact RibbonPicture.points_restrict_subset _ _ h'

/-- Graphs that agree below a level and are collared along a box on it are isotopic to graphs that
show below it one word from no ends. -/
theorem exists_drawn_below {ι : Type*} [Nonempty ι]
    (T : ι → ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space) {R y δ : ℝ} (hR : 0 < R)
    (hbd : ∀ i, ∀ z ∈ (RibbonPicture.ofGraph (T i).1).points, |z 0| ≤ R ∧ |z 2| ≤ R)
    (hcol : ∀ i, IsCollared (axisAffine (fun _ => R) !₂[0, y - R, 0] ∘ halfTurnCube) (T i) δ)
    (heq : ∀ i j, (RibbonPicture.ofGraph (T i).1).restrict (slabColumn R (y - 2 * R) y) =
      (RibbonPicture.ofGraph (T j).1).restrict (slabColumn R (y - 2 * R) y))
    (hQ : ∀ i, ((RibbonPicture.ofGraph (T i).1).restrict
      (slabColumn R (y - 2 * R) y)).coupons = ∅) :
    ∃ (b : List (SlicedTangle.Slice κ Coupon)) (s : List (TangleEnd κ)),
      SlicedTangle.IsPath [] b s ∧ ∀ i, ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space,
        (T i).IsIsotopic T' ∧
        IsWordPicture (RibbonPicture.ofGraph T'.1) b [] (y - 2 * R) y ∧
        HasEnds (RibbonPicture.ofGraph T'.1)
          {z ∈ (RibbonPicture.ofGraph T'.1).ribbonSet | z 1 = y} s ∧
        (∀ U, Disjoint U (openColumn R (y - 2 * R) y) →
          (RibbonPicture.ofGraph T'.1).restrict U =
            (RibbonPicture.ofGraph (T i).1).restrict U) := by
  set A : Space → Space := axisAffine (fun _ => R) !₂[0, y - R, 0] with hA
  have hA' : IsPositiveEmbedding (standardOrientation 3) A :=
    Closure.isPositiveEmbedding_identity.comp_axisAffine (fun _ => hR) _
  have hturn : halfTurnCube '' closedBox = closedBox ∧ halfTurnCube '' modelBox = modelBox := by
    constructor <;>
      rw [image_eq_preimage_of_inverse halfTurnCube_halfTurnCube halfTurnCube_halfTurnCube] <;>
      ext z <;> simp [closedBox, modelBox, abs_halfTurnCube]
  have hclosed : (A ∘ halfTurnCube) '' closedBox = slabColumn R (y - 2 * R) y := by
    rw [image_comp, hturn.1, hA, image_closedBox_eq_slabColumn hR]
    congr 1 <;> ring
  have hopen : (A ∘ halfTurnCube) '' modelBox ⊆ openColumn R (y - 2 * R) y := by
    rw [image_comp, hturn.2, hA]
    refine (image_modelBox_subset_openColumn hR _).trans ?_
    rw [show y - R - R = y - 2 * R by ring, show y - R + R = y by ring]
  obtain ⟨G, δ', r, d, hG, hd, hr, hnoQ, hT'⟩ :=
    RibbonTangle.exists_common_drawing hA'.comp_halfTurnCube hcol
      (fun i j => by rw [hclosed]; exact heq i j)
  have hGQ := hnoQ fun i => by rw [hclosed]; exact hQ i
  obtain ⟨d', hd'⟩ := hd.exists_map_halfTurnCube hGQ
  refine ⟨d'.slices, turnEnds r, d'.isPath, fun i => ?_⟩
  obtain ⟨T', hiso, hbox, hoff⟩ := hT' i
  have hoff' : ∀ U, Disjoint U (openColumn R (y - 2 * R) y) →
      (RibbonPicture.ofGraph T'.1).restrict U = (RibbonPicture.ofGraph (T i).1).restrict U :=
    fun U hU => hoff U (hU.mono_right hopen)
  have hin : ∀ z ∈ (RibbonPicture.ofGraph T'.1).points, |z 0| ≤ R ∧ |z 2| ≤ R := fun z hz =>
    (mem_or_mem_of_restrict_eq hoff' hz).elim (hbd i z) fun h => ⟨h.1.le, h.2.1.le⟩
  set P₀ : SpacePicture κ Coupon := (RibbonPicture.ofGraph G).map halfTurnCube
  have hslab : (RibbonPicture.ofGraph T'.1).restrict {z | z 1 ∈ Icc (y - 2 * R) y} =
      (P₀.map A : SpacePicture κ Coupon) := by
    rw [restrict_slab_eq_slabColumn hin, ← hclosed, hbox, RibbonPicture.map_map _
      (contDiff_halfTurnCube.contMDiff.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0))
      (hA'.2.1.mdifferentiable (by simp))]
  refine ⟨T', hiso, ?_, ?_, hoff'⟩
  · rw [← isWordPicture_restrict_iff le_rfl le_rfl, hslab, hA]
    convert hd'.2.1.map_axisAffine (fun _ : Fin 3 => hR) !₂[0, y - R, 0] using 1 <;>
        (simp; try ring)
  · have h := hasEnds_map_axisAffine (fun _ => hR) !₂[0, y - R, 0] (hasEnds_map_halfTurnCube hr)
    have hlev : {z ∈ (P₀.map A : SpacePicture κ Coupon).ribbonSet | z 1 = y} =
        A '' (halfTurnCube '' levelSet G (-1)) := by
      have := level_map_axisAffine (P := P₀) (c := fun _ => R) hR.ne' !₂[0, y - R, 0] 1
      simp at this
      rw [hA, this, level_map_halfTurnCube]
      rfl
    rw [← hlev] at h
    refine hasEnds_level_congr h (Q := RibbonPicture.ofGraph T'.1)
      (U := {z | z 1 ∈ Icc (y - 2 * R) y}) ?_
      (fun z _ hz1 => ⟨by linarith, hz1.le⟩) fun z _ hz1 => ⟨by linarith, hz1.le⟩
    rw [← hslab, RibbonPicture.restrict_restrict _ Subset.rfl]

/-- Graphs that agree above a level and are collared along a box on it are isotopic to graphs that
show above it one word to no ends. -/
theorem exists_drawn_above {ι : Type*} [Nonempty ι]
    (T : ι → ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space) {R y δ : ℝ} (hR : 0 < R)
    (hbd : ∀ i, ∀ z ∈ (RibbonPicture.ofGraph (T i).1).points, |z 0| ≤ R ∧ |z 2| ≤ R)
    (hcol : ∀ i, IsCollared (axisAffine (fun _ => R) !₂[0, y + R, 0]) (T i) δ)
    (heq : ∀ i j, (RibbonPicture.ofGraph (T i).1).restrict (slabColumn R y (y + 2 * R)) =
      (RibbonPicture.ofGraph (T j).1).restrict (slabColumn R y (y + 2 * R))) :
    ∃ (a : List (SlicedTangle.Slice κ Coupon)) (t : List (TangleEnd κ)),
      SlicedTangle.IsPath t a [] ∧ ∀ i, ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space,
        (T i).IsIsotopic T' ∧
        IsWordPicture (RibbonPicture.ofGraph T'.1) a t y (y + 2 * R) ∧
        HasEnds (RibbonPicture.ofGraph T'.1)
          {z ∈ (RibbonPicture.ofGraph T'.1).ribbonSet | z 1 = y} t ∧
        (∀ U, Disjoint U (openColumn R y (y + 2 * R)) →
          (RibbonPicture.ofGraph T'.1).restrict U =
            (RibbonPicture.ofGraph (T i).1).restrict U) := by
  set A : Space → Space := axisAffine (fun _ => R) !₂[0, y + R, 0] with hA
  have hA' : IsPositiveEmbedding (standardOrientation 3) A :=
    Closure.isPositiveEmbedding_identity.comp_axisAffine (fun _ => hR) _
  have hclosed : A '' closedBox = slabColumn R y (y + 2 * R) := by
    rw [hA, image_closedBox_eq_slabColumn hR]
    congr 1 <;> ring
  have hopen : A '' modelBox ⊆ openColumn R y (y + 2 * R) := by
    rw [hA]
    refine (image_modelBox_subset_openColumn hR _).trans ?_
    rw [show y + R - R = y by ring, show y + R + R = y + 2 * R by ring]
  obtain ⟨G, δ', r, d, hG, hd, hr, -, hT'⟩ :=
    RibbonTangle.exists_common_drawing hA' hcol (fun i j => by rw [hclosed]; exact heq i j)
  refine ⟨d.slices, r, d.isPath, fun i => ?_⟩
  obtain ⟨T', hiso, hbox, hoff⟩ := hT' i
  have hoff' : ∀ U, Disjoint U (openColumn R y (y + 2 * R)) →
      (RibbonPicture.ofGraph T'.1).restrict U = (RibbonPicture.ofGraph (T i).1).restrict U :=
    fun U hU => hoff U (hU.mono_right hopen)
  have hin : ∀ z ∈ (RibbonPicture.ofGraph T'.1).points, |z 0| ≤ R ∧ |z 2| ≤ R := fun z hz =>
    (mem_or_mem_of_restrict_eq hoff' hz).elim (hbd i z) fun h => ⟨h.1.le, h.2.1.le⟩
  have hslab : (RibbonPicture.ofGraph T'.1).restrict {z | z 1 ∈ Icc y (y + 2 * R)} =
      ((RibbonPicture.ofGraph G).map A : SpacePicture κ Coupon) := by
    rw [restrict_slab_eq_slabColumn hin, ← hclosed, hbox]
  refine ⟨T', hiso, ?_, ?_, hoff'⟩
  · rw [← isWordPicture_restrict_iff le_rfl le_rfl, hslab, hA]
    convert hd.2.1.map_axisAffine (fun _ : Fin 3 => hR) !₂[0, y + R, 0] using 1 <;> (simp; try ring)
  · have h := hasEnds_map_axisAffine (fun _ => hR) !₂[0, y + R, 0] hr
    have hlev : {z ∈ ((RibbonPicture.ofGraph G).map A : SpacePicture κ Coupon).ribbonSet |
        z 1 = y} = A '' levelSet G (-1) := by
      have := level_map_axisAffine (P := RibbonPicture.ofGraph G) (c := fun _ => R) hR.ne'
        !₂[0, y + R, 0] (-1)
      simp at this
      rw [hA, this]
      rfl
    rw [← hlev] at h
    refine hasEnds_level_congr h (Q := RibbonPicture.ofGraph T'.1)
      (U := {z | z 1 ∈ Icc y (y + 2 * R)}) ?_
      (fun z _ hz1 => ⟨hz1.ge, by linarith⟩) fun z _ hz1 => ⟨hz1.ge, by linarith⟩
    rw [← hslab, RibbonPicture.restrict_restrict _ Subset.rfl]

/-- A graph in slab position is collared along the large boxes on its two levels. -/
lemma SlabPosition.isCollared_columns {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space}
    {w : List (SlicedTangle.Slice κ Coupon)} {s t : List (TangleEnd κ)} {y₀ y₁ e R : ℝ}
    (h : SlabPosition (RibbonPicture.ofGraph T.1) w s t y₀ y₁ e) (hR : 0 < R) (h₀ : y₀ < R)
    (h₁ : -R < y₁) (hbd : ∀ z ∈ (RibbonPicture.ofGraph T.1).points, ∀ k, |z k| < R) :
    IsCollared (axisAffine (fun _ => R) !₂[0, y₀ - R, 0] ∘ halfTurnCube) T (e / R) ∧
      IsCollared (axisAffine (fun _ => R) !₂[0, y₁ + R, 0]) T (e / R) := by
  have he := h.pos
  have hδ : 0 < e / R := div_pos he hR
  have heR : e / R * R = e := div_mul_cancel₀ e hR.ne'
  constructor
  · rw [show axisAffine (fun _ => R) !₂[0, y₀ - R, 0] ∘ halfTurnCube =
      axisAffine ![-R, -R, R] !₂[0, y₀ - R, 0] from funext fun z => PiLp.ext fun i => by
        fin_cases i <;> simp [halfTurnCube]]
    refine isCollared_axisAffine (fun k => by fin_cases k <;> simp [hR.ne']) (by simp [hR])
      (by simp) hδ (fun z _ hz => ?_) (fun d hd z hz hde hle => ?_) fun q hq p z hz hqe => ?_
    · have h0 := abs_lt.1 (hbd _ hz 0)
      have h1 := abs_lt.1 (hbd _ hz 1)
      have h2 := abs_lt.1 (hbd _ hz 2)
      simp at h0 h1 h2
      refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩, ?_⟩ <;> nlinarith
    · refine h.straight d hd (.inl ?_)
      have hle0 := (abs_le.1 (hz 1)).1
      rw [hde]
      simp
      constructor <;> nlinarith
    · have hq1 : q.1 p 1 = y₀ - R - R * z 1 := by rw [hqe]; simp; ring
      rcases h.coupons q hq p with h' | h'
      · nlinarith [h'.1, (abs_le.1 (hz 1)).1]
      · nlinarith [(abs_le.1 (hz 1)).1, h.lt]
  · refine isCollared_axisAffine (fun _ => hR.ne') (mul_pos hR hR) (by simp) hδ
      (fun z _ hz => ?_)
      (fun d hd z hz hde hle => ?_) fun q hq p z hz hqe => ?_
    · have h0 := abs_lt.1 (hbd _ hz 0)
      have h1 := abs_lt.1 (hbd _ hz 1)
      have h2 := abs_lt.1 (hbd _ hz 2)
      simp at h0 h1 h2
      refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩, ?_⟩ <;> nlinarith
    · refine h.straight d hd (.inr ?_)
      have hle0 := (abs_le.1 (hz 1)).1
      rw [hde]
      simp
      constructor <;> nlinarith
    · have hq1 : q.1 p 1 = R * z 1 + (y₁ + R) := by rw [hqe]; simp
      rcases h.coupons q hq p with h' | h'
      · nlinarith [h'.2, (abs_le.1 (hz 1)).1]
      · nlinarith

/-- A picture in a slab over a square moved to the cube, where it is a drawing. -/
lemma exists_drawn_in_cube (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space) {R lo hi : ℝ}
    (hR : 0 < R) (hlh : lo < hi)
    (hall : ∀ z ∈ (RibbonPicture.ofGraph T.1).points, z 1 ∈ Icc lo hi ∧ |z 0| ≤ R ∧ |z 2| ≤ R)
    (D : SlicedTangle κ Coupon [] [])
    (hD : IsWordPicture (RibbonPicture.ofGraph T.1) D.slices [] lo hi) :
    ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space, T.IsIsotopic T' ∧
      IsDrawing (RibbonPicture.ofGraph T'.1) D := by
  set c : Fin 3 → ℝ := ![1 / (2 * R), 2 / (hi - lo), 1 / (2 * R)]
  set m : Space := !₂[0, -(lo + hi) / (hi - lo), 0]
  have hba : 0 < hi - lo := by linarith
  have hc : ∀ k, 0 < c k := fun k => by fin_cases k <;> simp [c, hR, hba]
  obtain ⟨T', hiso, heq⟩ := exists_moved_axisAffine T hc m
  refine ⟨T', hiso, ?_⟩
  have hlev : c 1 * lo + m 1 = -1 ∧ c 1 * hi + m 1 = 1 := by
    simp [c, m]
    constructor <;> field_simp <;> ring
  have hdraw := isDrawing_map_axisAffine hc m (D := D) hlev.1 hlev.2 (fun z hz _ => ?_)
    (fun q hq p p' _ => (hall _ (.inr (mem_iUnion₂.2 ⟨q, hq, p', rfl⟩))).1) hD
    (by rw [RibbonPicture.restrict_eq_self (U := {z : Space | z 1 ∈ Icc lo hi})
          fun z hz => (hall z hz).1]
        exact RibbonPicture.isOfArcs_ofGraph _)
  · rw [heq]
    rwa [RibbonPicture.restrict_eq_self] at hdraw
    rw [RibbonPicture.points_map]
    rintro _ ⟨u, hu, rfl⟩
    have h := (hall u hu).1
    have h0 := mul_le_mul_of_nonneg_left h.1 (hc 1).le
    have h1 := mul_le_mul_of_nonneg_left h.2 (hc 1).le
    show axisAffine c m u 1 ∈ Icc (-1 : ℝ) 1
    rw [axisAffine_apply]
    exact ⟨by linarith [hlev.1], by linarith [hlev.2]⟩
  · obtain ⟨-, h0, h2⟩ := hall z hz
    have hlt' : ∀ u : ℝ, |u| ≤ R → |1 / (2 * R) * u| < 1 := fun u hu => by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * R)), div_mul_eq_mul_div, one_mul,
        div_lt_one (by positivity)]
      linarith
    exact ⟨by simpa [c, m] using hlt' _ h0, by simpa [c, m] using hlt' _ h2⟩

/-- Graphs in slab position that agree outside the slab are isotopic to drawings of their words
between one word from no ends and one word to no ends. -/
theorem exists_closed_up {ι : Type*} [Finite ι] [Nonempty ι]
    (T : ι → ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space)
    (w : ι → List (SlicedTangle.Slice κ Coupon)) {s t : List (TangleEnd κ)} {y₀ y₁ e : ℝ}
    (hw : ∀ i, SlicedTangle.IsPath s (w i) t)
    (hP : ∀ i, SlabPosition (RibbonPicture.ofGraph (T i).1) (w i) s t y₀ y₁ e)
    (hout : ∀ i j, (RibbonPicture.ofGraph (T i).1).restrict {z | z 1 ≤ y₀ ∨ y₁ ≤ z 1} =
      (RibbonPicture.ofGraph (T j).1).restrict {z | z 1 ≤ y₀ ∨ y₁ ≤ z 1}) :
    ∃ b a : List (SlicedTangle.Slice κ Coupon), SlicedTangle.IsPath [] b s ∧
      SlicedTangle.IsPath t a [] ∧
      ∀ i, ∃ (T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space)
        (D : SlicedTangle κ Coupon [] []), (T i).IsIsotopic T' ∧
          IsDrawing (RibbonPicture.ofGraph T'.1) D ∧ D.slices = b ++ (w i ++ a) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨he, hlt⟩ := And.intro (hP i₀).pos (hP i₀).lt
  obtain ⟨C, hC⟩ := (isCompact_iUnion fun i => (T i).1.isCompact_image).exists_bound_of_continuousOn
    (f := fun z : Space => z) continuousOn_id
  set R := |C| + |y₀| + |y₁| + 1 with hR
  have hR0 : 0 < R := by positivity
  have hCR : C < R := by
    linarith [le_abs_self C, abs_nonneg y₀, abs_nonneg y₁]
  have h₀ : y₀ < R := by linarith [abs_nonneg C, abs_nonneg y₁, le_abs_self y₀]
  have h₁ : -R < y₁ := by linarith [abs_nonneg C, abs_nonneg y₀, neg_abs_le y₁]
  have hbd : ∀ i, ∀ z ∈ (RibbonPicture.ofGraph (T i).1).points, ∀ k, |z k| < R := fun i z hz k =>
    ((PiLp.norm_apply_le z k).trans (hC z (mem_iUnion.2 ⟨i, by
      rwa [RibbonPicture.points_ofGraph] at hz⟩))).trans_lt hCR
  have hbd' : ∀ i, ∀ z ∈ (RibbonPicture.ofGraph (T i).1).points, |z 0| ≤ R ∧ |z 2| ≤ R :=
    fun i z hz => ⟨(hbd i z hz 0).le, (hbd i z hz 2).le⟩
  have hsubL : slabColumn R (y₀ - 2 * R) y₀ ⊆ {z | z 1 ≤ y₀ ∨ y₁ ≤ z 1} :=
    fun z hz => .inl hz.2.2.2
  have hsubU : slabColumn R y₁ (y₁ + 2 * R) ⊆ {z | z 1 ≤ y₀ ∨ y₁ ≤ z 1} :=
    fun z hz => .inr hz.2.2.1
  obtain ⟨b, s', hb, hT₁⟩ := exists_drawn_below T hR0 hbd'
    (fun i => ((hP i).isCollared_columns hR0 h₀ h₁ (hbd i)).1)
    (fun i j => by
      rw [← RibbonPicture.restrict_restrict _ hsubL, hout i j,
        RibbonPicture.restrict_restrict _ hsubL])
    fun i => eq_empty_iff_forall_notMem.2 fun q ⟨hq, p, hp⟩ => by
      rcases (hP i).coupons q hq p with h | h
      · linarith [hp.2.2.2, h.1]
      · linarith [hp.2.2.2]
  choose T₁ hiso₁ hword₁ hends₁ hoff₁ using hT₁
  have hclear₁ : ∀ {U : Set Space}, (∀ z ∈ U, y₀ ≤ z 1) →
      Disjoint U (openColumn R (y₀ - 2 * R) y₀) := fun hU =>
    disjoint_left.2 fun z hz hz' => (hU z hz).not_gt hz'.2.2.2
  have hsame : ∀ i, (RibbonPicture.ofGraph (T₁ i).1).restrict (slabColumn R y₁ (y₁ + 2 * R)) =
      (RibbonPicture.ofGraph (T i).1).restrict (slabColumn R y₁ (y₁ + 2 * R)) := fun i =>
    hoff₁ i _ (hclear₁ fun z hz => hlt.le.trans hz.2.2.1)
  obtain ⟨a, t', ha, hT₂⟩ := exists_drawn_above T₁ hR0
    (fun i z hz => (mem_or_mem_of_restrict_eq (hoff₁ i) hz).elim (hbd' i z)
      fun h => ⟨h.1.le, h.2.1.le⟩)
    (fun i => ((hP i).isCollared_columns hR0 h₀ h₁ (hbd i)).2.of_restrict_eq (by
      rw [image_closedBox_eq_slabColumn hR0, show y₁ + R - R = y₁ by ring,
        show y₁ + R + R = y₁ + 2 * R by ring]
      exact hsame i))
    fun i j => by
      rw [hsame, hsame, ← RibbonPicture.restrict_restrict _ hsubU, hout i j,
        RibbonPicture.restrict_restrict _ hsubU]
  choose T₂ hiso₂ hword₂ hends₂ hoff₂ using hT₂
  have hclear₂ : ∀ {U : Set Space}, (∀ z ∈ U, z 1 ≤ y₁) →
      Disjoint U (openColumn R y₁ (y₁ + 2 * R)) := fun hU =>
    disjoint_left.2 fun z hz hz' => (hU z hz).not_gt hz'.2.2.1
  set lo := y₀ - 2 * R with hlo
  set hi := y₁ + 2 * R with hhi
  have hlow : ∀ i, (RibbonPicture.ofGraph (T₂ i).1).restrict {z | z 1 ∈ Icc lo y₀} =
      (RibbonPicture.ofGraph (T₁ i).1).restrict {z | z 1 ∈ Icc lo y₀} := fun i =>
    hoff₂ i _ (hclear₂ fun z hz => hz.2.trans hlt.le)
  have hmid : ∀ i, (RibbonPicture.ofGraph (T₂ i).1).restrict {z | z 1 ∈ Icc y₀ y₁} =
      (RibbonPicture.ofGraph (T i).1).restrict {z | z 1 ∈ Icc y₀ y₁} := fun i => by
    rw [hoff₂ i _ (hclear₂ fun z hz => hz.2), hoff₁ i _ (hclear₁ fun z hz => hz.1)]
  have hb₀ : ∀ i, HasEnds (RibbonPicture.ofGraph (T₂ i).1)
      {z ∈ (RibbonPicture.ofGraph (T₂ i).1).ribbonSet | z 1 = y₀} s := fun i =>
    hasEnds_level_congr (hP i).bottom (hmid i).symm
      (fun z _ hz1 => ⟨hz1.ge, by rw [hz1]; exact hlt.le⟩)
      fun z _ hz1 => ⟨hz1.ge, by rw [hz1]; exact hlt.le⟩
  have hb₁ : ∀ i, HasEnds (RibbonPicture.ofGraph (T₂ i).1)
      {z ∈ (RibbonPicture.ofGraph (T₂ i).1).ribbonSet | z 1 = y₁} t := fun i =>
    hasEnds_level_congr (hP i).top (hmid i).symm
      (fun z _ hz1 => ⟨by rw [hz1]; exact hlt.le, hz1.le⟩)
      fun z _ hz1 => ⟨by rw [hz1]; exact hlt.le, hz1.le⟩
  obtain rfl : s' = s := by
    refine (hasEnds_level_congr (hends₁ i₀) (hlow i₀).symm (fun z _ hz1 => ?_)
      fun z _ hz1 => ?_).unique (hb₀ i₀) <;> exact ⟨by linarith, hz1.le⟩
  obtain rfl : t' = t := (hends₂ i₀).unique (hb₁ i₀)
  refine ⟨b, a, hb, ha, fun i => ?_⟩
  have hword : IsWordPicture (RibbonPicture.ofGraph (T₂ i).1) (b ++ (w i ++ a)) [] lo hi := by
    refine IsWordPicture.append ?_ hb (IsWordPicture.append ?_ (hw i) (hword₂ i) ha hlt
      (by linarith) (hb₁ i)) ((hw i).append ha) (by linarith) (by linarith) (hb₀ i)
    · rw [← isWordPicture_restrict_iff le_rfl le_rfl, hlow i,
        isWordPicture_restrict_iff le_rfl le_rfl]
      exact hword₁ i
    · rw [← isWordPicture_restrict_iff le_rfl le_rfl, hmid i,
        isWordPicture_restrict_iff le_rfl le_rfl]
      exact (hP i).word
  have hall : ∀ z ∈ (RibbonPicture.ofGraph (T₂ i).1).points,
      z 1 ∈ Icc lo hi ∧ |z 0| ≤ R ∧ |z 2| ≤ R := fun z hz => by
    rcases mem_or_mem_of_restrict_eq (hoff₂ i) hz with hz | hz
    · rcases mem_or_mem_of_restrict_eq (hoff₁ i) hz with hz | hz
      · have h1 := abs_lt.1 (hbd i z hz 1)
        exact ⟨⟨by linarith, by linarith⟩, hbd' i z hz⟩
      · exact ⟨⟨hz.2.2.1.le, by linarith [hz.2.2.2]⟩, hz.1.le, hz.2.1.le⟩
    · exact ⟨⟨by linarith [hz.2.2.1], hz.2.2.2.le⟩, hz.1.le, hz.2.1.le⟩
  obtain ⟨T₃, hiso₃, hdraw⟩ := exists_drawn_in_cube (T₂ i) hR0 (by linarith) hall
    ⟨_, hb.append ((hw i).append ha)⟩ hword
  exact ⟨T₃, _, .trans _ _ _ (hiso₁ i) (.trans _ _ _ (hiso₂ i) hiso₃), hdraw, rfl⟩

end Canon.Skein

end
