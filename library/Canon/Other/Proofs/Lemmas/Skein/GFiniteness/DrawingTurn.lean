import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.DrawingTrim
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.ScaledCube
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningRows
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepLayoutPicture

/-!
# Drawings after a half turn of the cube

The half turn about the depth axis exchanges the bottom and the top face. It takes a drawing
without coupons of a diagram onto no ends to a drawing of a diagram from no ends: the slices come
in the opposite order, the crossings and extrema are turned, and a row of vertical strands is read
from right to left with its directions reversed.

## Main definitions

* `Canon.Skein.turnEnds`: the ends of a line after the half turn.

## Main statements

* `Canon.Skein.IsPositiveEmbedding.comp_halfTurnCube`: the turned cube is positively embedded.
* `Canon.Skein.IsDrawing.exists_map_halfTurnCube`: drawings after the half turn.
* `Canon.Skein.map_halfTurnCube_rowPicture`: rows after the half turn.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space framedPoint)
open SlicedTangle (Slice Generator IsPath)

universe u v

/-! ### The half turn -/

/-- The half turn scales the coordinates. -/
lemma halfTurnCube_eq : halfTurnCube = axisAffine ![-1, -1, 1] 0 := by
  funext z
  ext i
  fin_cases i <;> simp [halfTurnCube, axisAffine]

/-- The half turn is smooth. -/
lemma contDiff_halfTurnCube : ContDiff ℝ ∞ halfTurnCube := by
  rw [halfTurnCube_eq]
  exact (axisScale _).contDiff.add contDiff_const

/-- The half turn keeps the absolute values of the coordinates. -/
lemma abs_halfTurnCube (z : Space) (i : Fin 3) : |halfTurnCube z i| = |z i| := by
  fin_cases i <;> simp [halfTurnCube]

/-- A coordinate of a turned vector. -/
lemma coord_tangentMap_halfTurnCube (i : Fin 3) (w : TangentBundle (𝓡 3) Space) :
    coord i (tangentMap (𝓡 3) (𝓡 3) halfTurnCube w) = (![-1, -1, 1] : Fin 3 → ℝ) i * coord i w := by
  rw [halfTurnCube_eq]
  exact (congrArg (coord i) (tangentMap_axisAffine _ 0 w.proj w.2)).trans (axisScale_apply _ w.2 i)

section Embedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M}

/-- A positive embedding after the half turn is positive. -/
theorem IsPositiveEmbedding.comp_halfTurnCube {φ : Space → M} (hφ : IsPositiveEmbedding o φ) :
    IsPositiveEmbedding o (φ ∘ halfTurnCube) := by
  have hd : ∀ p, HasFDerivAt halfTurnCube (axisScale ![-1, -1, 1]) p := fun p => by
    rw [halfTurnCube_eq]
    exact (axisScale _).hasFDerivAt.add_const 0
  have hinj : Injective halfTurnCube := LeftInverse.injective halfTurnCube_halfTurnCube
  refine isPositiveEmbedding_of_isOrientationPreserving
    (hφ.2.1.comp contDiff_halfTurnCube.contMDiff) (hφ.1.injective.comp hinj)
    (hφ.isOrientationPreserving.comp (g := φ) (f := halfTurnCube) (fun p => ?_)
      (hφ.2.1.mdifferentiable (by simp))
      (contDiff_halfTurnCube.contMDiff.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)))
  show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
  rw [preservesOrientation_self_iff_det_pos, Skein.Closure.differential_eq_fderiv, (hd p).fderiv]
  exact (det_axisScale _).symm ▸ by simp [Fin.prod_univ_three]

end Embedding

/-! ### Turned pictures -/

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {P : SpacePicture κ Coupon} {a b : ℝ}

/-- The ends of a line after the half turn: from right to left, with reversed directions. -/
def turnEnds (s : List (TangleEnd κ)) : List (TangleEnd κ) := (s.map TangleEnd.flip).reverse

/-- A line turned twice is the line. -/
@[simp] lemma turnEnds_turnEnds (s : List (TangleEnd κ)) : turnEnds (turnEnds s) = s := by
  simp [turnEnds, List.map_reverse, comp_def]

/-- The left part of a turned line comes from the right part. -/
lemma turnEnds_append (s t : List (TangleEnd κ)) :
    turnEnds (s ++ t) = turnEnds t ++ turnEnds s := by
  simp [turnEnds]

/-- The ends of a turned line, from left to right. -/
lemma turnEnds_get (s : List (TangleEnd κ)) (j : Fin (turnEnds s).length) :
    (turnEnds s).get j =
      TangleEnd.flip (s.get (Fin.rev (Fin.cast (by simp [turnEnds]) j))) := by
  unfold turnEnds at j ⊢
  simp only [List.get_eq_getElem, List.getElem_reverse, List.getElem_map, List.length_map]
  congr 2
  simp only [Fin.val_rev, Fin.val_cast]
  omega

/-- Strands after the half turn, numbered in any way. -/
lemma IsStrands.map_halfTurnCube {n m : ℕ} {e : Fin n → TangleEnd κ} {lo hi : Fin n → ℝ}
    {γ : Fin n → ℝ → Space} (h : IsStrands P e lo hi γ) (σ : Fin m ≃ Fin n)
    {e' : Fin m → TangleEnd κ} (he : ∀ j, e' j = TangleEnd.flip (e (σ j))) {lo' hi' : Fin m → ℝ}
    (hlo : ∀ j, lo' j = -hi (σ j)) (hhi : ∀ j, hi' j = -lo (σ j)) :
    IsStrands (P.map halfTurnCube : SpacePicture κ Coupon) e' lo' hi'
      fun j y => halfTurnCube (γ (σ j) (-y)) := by
  obtain ⟨hcont, hheight, hset, hd⟩ := h
  have hI : ∀ j y, y ∈ Icc (lo' j) (hi' j) ↔ -y ∈ Icc (lo (σ j)) (hi (σ j)) := fun j y => by
    rw [hlo, hhi, mem_Icc, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine ⟨fun j => contDiff_halfTurnCube.continuous.comp_continuousOn
      ((hcont (σ j)).comp continuous_neg.continuousOn fun y hy => (hI j y).1 hy),
    fun j y hy => ?_, ?_, ?_⟩
  · simp [halfTurnCube, hheight (σ j) (-y) ((hI j y).1 hy)]
  · have hp : (P.map halfTurnCube : SpacePicture κ Coupon).ribbonSet =
        halfTurnCube '' P.ribbonSet := by
      simp only [RibbonPicture.ribbonSet, RibbonPicture.map, RibbonPicture.ribbons, image_image]
      rfl
    rw [hp, hset, image_iUnion, ← σ.surjective.iUnion_comp]
    refine iUnion_congr fun j => Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨-y, (hI j _).2 (by rwa [neg_neg]), by simp only [neg_neg]⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, ⟨-y, (hI j y).1 hy, rfl⟩, rfl⟩
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨⟨h2, hfr⟩, hi''⟩ := hd r hr
    refine ⟨⟨?_, ?_⟩, fun j y hy he' => ?_⟩
    · show coord 2 (tangentMap (𝓡 3) (𝓡 3) halfTurnCube r.framed) = 0
      rw [coord_tangentMap_halfTurnCube, h2, mul_zero]
    · show 0 < coord 0 (tangentMap (𝓡 3) (𝓡 3) halfTurnCube r.direction) *
          coord 1 (tangentMap (𝓡 3) (𝓡 3) halfTurnCube r.framed) -
        coord 1 (tangentMap (𝓡 3) (𝓡 3) halfTurnCube r.direction) *
          coord 0 (tangentMap (𝓡 3) (𝓡 3) halfTurnCube r.framed)
      simp only [coord_tangentMap_halfTurnCube]
      simpa using hfr
    · have hy' : -y ∈ Ioo (lo (σ j)) (hi (σ j)) := by
        rw [hlo, hhi] at hy
        constructor <;> linarith [hy.1, hy.2]
      have hz : r.framed.proj = γ (σ j) (-y) :=
        LeftInverse.injective halfTurnCube_halfTurnCube he'
      obtain ⟨h1, h3⟩ := hi'' (σ j) (-y) hy' hz
      rw [he]
      refine ⟨h1, ?_⟩
      show bif !(e (σ j)).2 then 0 < coord 1 (tangentMap (𝓡 3) (𝓡 3) halfTurnCube r.direction)
        else coord 1 (tangentMap (𝓡 3) (𝓡 3) halfTurnCube r.direction) < 0
      simp only [coord_tangentMap_halfTurnCube]
      cases hb : (e (σ j)).2 <;> simp only [hb, Bool.not_true, Bool.not_false, cond_true,
        cond_false] at h3 ⊢ <;> simpa using h3

/-- Vertical strands after the half turn. -/
lemma IsVertical.map_halfTurnCube {s : List (TangleEnd κ)} (h : IsVertical P s a b) :
    IsVertical (P.map halfTurnCube : SpacePicture κ Coupon) (turnEnds s) (-b) (-a) := by
  obtain ⟨hQ, γ, hγ, hlt⟩ := h
  have hn : (turnEnds s).length = s.length := by simp [turnEnds]
  refine ⟨image_eq_empty.2 hQ, _, hγ.map_halfTurnCube ((finCongr hn).trans Fin.revPerm)
    (e' := (turnEnds s).get) (fun j => ?_) (fun _ => rfl) (fun _ => rfl),
    fun i j hij y hy => ?_⟩
  · simpa using turnEnds_get s j
  · have hrev : ((finCongr hn).trans Fin.revPerm) j < ((finCongr hn).trans Fin.revPerm) i := by
      simp only [Equiv.trans_apply, Fin.revPerm_apply]
      exact Fin.rev_lt_rev.2 hij
    simpa [halfTurnCube] using
      hlt _ _ hrev (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩

/-- An elementary tangle without coupons after the half turn. -/
lemma IsElementary.exists_map_halfTurnCube {g : Generator κ Coupon} (h : IsElementary P a b g)
    (hQ : P.coupons = ∅) : ∃ g' : Generator κ Coupon,
      g'.src = turnEnds g.tgt ∧ g'.tgt = turnEnds g.src ∧
        IsElementary (P.map halfTurnCube : SpacePicture κ Coupon) (-b) (-a) g' := by
  have hQ' : (P.map halfTurnCube : SpacePicture κ Coupon).coupons = ∅ := image_eq_empty.2 hQ
  have hm' : ∀ {m}, m ∈ Ioo a b → -m ∈ Ioo (-b) (-a) := fun hm =>
    ⟨neg_lt_neg hm.2, neg_lt_neg hm.1⟩
  cases g with
  | crossing x y o =>
    obtain ⟨-, γ, m, hm, hγ, hlo, hhi, heq, hdepth⟩ := h
    refine ⟨.crossing x.flip y.flip o, rfl, rfl, hQ', _, -m, hm' hm,
      hγ.map_halfTurnCube (Equiv.refl _) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) (fun _ => rfl)
        (fun _ => rfl), fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
    · simpa [halfTurnCube] using hhi (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · simpa [halfTurnCube] using hlo (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · simp [halfTurnCube, heq]
    · cases o <;> simpa [halfTurnCube] using hdepth
  | cup x =>
    obtain ⟨-, γ, m, hm, hγ, heq, hlt⟩ := h
    refine ⟨.cap x, ?_, rfl, hQ', _, -m, hm' hm,
      hγ.map_halfTurnCube (Equiv.swap 0 1) (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
        (fun _ => rfl) (fun _ => rfl), by simp [heq], fun t ht => ?_⟩
    · simp [Generator.src, Generator.tgt, turnEnds]
    · simpa [halfTurnCube] using hlt (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  | cap x =>
    obtain ⟨-, γ, m, hm, hγ, heq, hlt⟩ := h
    refine ⟨.cup x, rfl, ?_, hQ', _, -m, hm' hm,
      hγ.map_halfTurnCube (Equiv.swap 0 1) (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
        (fun _ => rfl) (fun _ => rfl), by simp [heq], fun t ht => ?_⟩
    · simp [Generator.src, Generator.tgt, turnEnds]
    · simpa [halfTurnCube] using hlt (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  | coupon box =>
    obtain ⟨_, _, _, _, -, -, -, -, hsing, -⟩ := h
    exact absurd (hQ.symm.trans hsing) (singleton_ne_empty _).symm

/-- A slice without coupons after the half turn. -/
lemma IsSlice.exists_map_halfTurnCube {x : Slice κ Coupon} (h : IsSlice P x a b)
    (hQ : P.coupons = ∅) : ∃ x' : Slice κ Coupon,
      x'.src = turnEnds x.tgt ∧ x'.tgt = turnEnds x.src ∧
        IsSlice (P.map halfTurnCube : SpacePicture κ Coupon) x' (-b) (-a) := by
  obtain ⟨p, q, hp, hq, hpq, hz, hl, hm, hr⟩ := h
  obtain ⟨g', hsrc, htgt, hg⟩ :=
    hm.exists_map_halfTurnCube (RibbonPicture.coupons_restrict hQ _)
  have hI : ∀ {y}, y ∈ Icc (-b) (-a) ↔ -y ∈ Icc a b := fun {y} => by
    simp only [mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine ⟨⟨turnEnds x.right, g', turnEnds x.left⟩, ?_, ?_, fun y => -q (-y), fun y => -p (-y),
    (hq.comp continuous_neg.continuousOn fun y hy => hI.1 hy).neg,
    (hp.comp continuous_neg.continuousOn fun y hy => hI.1 hy).neg,
    fun y hy => neg_lt_neg (hpq _ (hI.1 hy)), fun z hz' hy => ?_, ?_, ?_, ?_⟩
  · simp [Slice.src, Slice.tgt, hsrc, turnEnds_append]
  · simp [Slice.src, Slice.tgt, htgt, turnEnds_append]
  · rw [RibbonPicture.points_map] at hz'
    obtain ⟨w, hw, rfl⟩ := hz'
    have hw1 : w 1 ∈ Icc a b := by simpa [halfTurnCube] using hI.1 hy
    obtain ⟨h1, h2⟩ := hz w hw hw1
    simp only [halfTurnCube]
    exact ⟨by simpa using h2, by simpa using h1⟩
  all_goals rw [RibbonPicture.restrict_map]
  · convert hr.map_halfTurnCube using 3
    ext z
    simp [halfTurnCube, and_comm, le_neg, neg_le, lt_neg]
  · convert hg using 3
    ext z
    simp [halfTurnCube, and_comm, le_neg, neg_le, lt_neg, neg_lt]
  · convert hl.map_halfTurnCube using 3
    ext z
    simp [halfTurnCube, and_comm, le_neg, neg_le, neg_lt]

/-- A word that ends in no ends, turned and put below a word from the turned ends. -/
lemma IsWordPicture.exists_map_halfTurnCube (hQ : P.coupons = ∅) :
    ∀ {w : List (Slice κ Coupon)} {s : List (TangleEnd κ)} {a b B : ℝ}
      {v : List (Slice κ Coupon)} {t : List (TangleEnd κ)},
      IsPath s w [] → IsWordPicture P w s a b → a < b → -a < B → IsPath (turnEnds s) v t →
      IsWordPicture (P.map halfTurnCube) v (turnEnds s) (-a) B →
      ∃ w' : List (Slice κ Coupon), IsPath [] w' t ∧
        IsWordPicture (P.map halfTurnCube) w' [] (-b) B
  | [], s, a, b, B, v, t, hw, h, hab, haB, hv, hV => by
    obtain rfl : s = [] := hw
    refine ⟨v, hv, ?_⟩
    have hQ' : (P.map halfTurnCube : SpacePicture κ Coupon).coupons = ∅ := image_eq_empty.2 hQ
    have hempty : ∀ z ∈ (P.map halfTurnCube : SpacePicture κ Coupon).points,
        z 1 ∉ Icc (-b) (-a) := by
      intro z hz hy
      obtain ⟨-, γ, ⟨-, -, hset, -⟩, -⟩ := h
      rw [RibbonPicture.points_map] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      have hu1 : u 1 ∈ Icc a b := by
        simp [halfTurnCube] at hy
        exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rcases hu with hu | hu
      · have : u ∈ (P.restrict {z | z 1 ∈ Icc a b}).ribbonSet := by
          rw [RibbonTangle.restrict_ribbonSet]
          exact ⟨hu, hu1⟩
        rw [hset] at this
        obtain ⟨i, -⟩ := mem_iUnion.1 this
        exact i.elim0
      · simp [hQ] at hu
    cases v with
    | nil =>
      show IsVertical _ _ _ _
      rw [RibbonPicture.restrict_congr _ (U' := {z | z 1 ∈ Icc (-a) B}) fun z hz => ?_]
      · exact hV.of_nil
      · exact ⟨fun hy => ⟨le_of_not_gt fun h' => hempty z hz ⟨hy.1, h'.le⟩, hy.2⟩,
          fun hy => ⟨(neg_le_neg hab.le).trans hy.1, hy.2⟩⟩
    | cons x v =>
      obtain ⟨c, hc, hx, hV⟩ := hV
      exact ⟨c, ⟨(neg_lt_neg hab).trans hc.1, hc.2⟩,
        hx.extend hQ' hv.1 (neg_le_neg hab.le) hc.1.le hempty, hV⟩
  | x :: w, s, a, b, B, v, t, hw, h, hab, haB, hv, hV => by
    obtain ⟨c, hc, hx, hW⟩ := h
    obtain ⟨x', hsrc, htgt, hx'⟩ := hx.exists_map_halfTurnCube hQ
    obtain rfl : x.src = s := hw.1
    have hstep : IsWordPicture (P.map halfTurnCube) (x' :: v) (turnEnds x.tgt) (-c) B :=
      ⟨-a, ⟨neg_lt_neg hc.1, haB⟩, hx', htgt ▸ hV⟩
    exact IsWordPicture.exists_map_halfTurnCube hQ (v := x' :: v) hw.2 hW hc.2
      ((neg_lt_neg hc.1).trans haB) ⟨hsrc, htgt ▸ hv⟩ hstep

/-- **A drawing without coupons of a diagram onto no ends, after the half turn, is a drawing of a
diagram from no ends.** -/
theorem IsDrawing.exists_map_halfTurnCube {s : List (TangleEnd κ)}
    {d : SlicedTangle κ Coupon s []} (h : IsDrawing P d) (hQ : P.coupons = ∅) :
    ∃ d' : SlicedTangle κ Coupon [] (turnEnds s),
      IsDrawing (P.map halfTurnCube : SpacePicture κ Coupon) d' := by
  have hbox : ∀ z ∈ (P.map halfTurnCube : SpacePicture κ Coupon).points,
      |z 0| < 1 ∧ |z 1| ≤ 1 ∧ |z 2| < 1 := fun z hz => by
    rw [RibbonPicture.points_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    simpa only [abs_halfTurnCube] using h.1 u hu
  obtain ⟨w, hw⟩ := d
  obtain ⟨hPbox, hP, harcs⟩ := h
  have harcs' : (P.map halfTurnCube : SpacePicture κ Coupon).IsOfArcs :=
    harcs.map contDiff_halfTurnCube.contMDiff (LeftInverse.injective halfTurnCube_halfTurnCube)
  change IsWordPicture P w s (-1) 1 at hP
  cases w with
  | nil =>
    obtain rfl : s = [] := hw
    refine ⟨SlicedTangle.id [], hbox, ?_, harcs'⟩
    show IsVertical _ _ _ _
    rw [RibbonPicture.restrict_map]
    have := (show IsVertical _ _ _ _ from hP).map_halfTurnCube
    rw [neg_neg] at this
    convert this using 3
    · ext z
      simp [halfTurnCube, and_comm, le_neg, neg_le]
    · rfl
  | cons x w =>
    obtain ⟨c, hc, hx, hW⟩ := hP
    obtain ⟨m, hm, hbot, hx⟩ := hx.trim hQ
    obtain rfl : x.src = s := hw.1
    have hV : IsWordPicture (P.map halfTurnCube) [] (turnEnds x.src) (-m) 1 := by
      show IsVertical _ _ _ _
      rw [RibbonPicture.restrict_map]
      have := hbot.map_halfTurnCube
      rw [neg_neg] at this
      convert this using 3
      ext z
      simp [halfTurnCube, and_comm, le_neg, neg_le]
    obtain ⟨w', hw', hW'⟩ := IsWordPicture.exists_map_halfTurnCube hQ (w := x :: w)
      (t := turnEnds x.src) (v := []) hw ⟨c, ⟨hm.2, hc.2⟩, hx, hW⟩ (hm.2.trans hc.2)
      (by linarith [hm.1]) rfl hV
    exact ⟨⟨w', hw'⟩, hbox, hW', harcs'⟩

/-- A row of vertical strands after the half turn is the row read from right to left with its
directions reversed. -/
theorem map_halfTurnCube_rowPicture (s : List (TangleEnd κ)) {ν : ℝ} (hν : 0 < ν)
    (x : Fin s.length → ℝ) {x' : Fin (turnEnds s).length → ℝ}
    (hx : ∀ i, x' i = -x (Fin.rev (Fin.cast (by simp [turnEnds]) i))) :
    ((rowPicture s hν x).map halfTurnCube : SpacePicture κ Coupon) =
      rowPicture (turnEnds s) hν x' := by
  have hn : (turnEnds s).length = s.length := by simp [turnEnds]
  set σ : Fin (turnEnds s).length ≃ Fin s.length := (finCongr hn).trans Fin.revPerm
  set S : Fin s.length → StepStrand κ := fun i =>
    StepStrand.vertical (s.get i) hν (x i) (lo := -2) (hi := 2) (by norm_num)
  set S' : Fin (turnEnds s).length → StepStrand κ := fun i =>
    StepStrand.vertical ((turnEnds s).get i) hν (x' i) (lo := -2) (hi := 2) (by norm_num)
  have hend : ∀ i, (turnEnds s).get i = TangleEnd.flip (s.get (σ i)) := fun i => by
    simpa [σ] using turnEnds_get s i
  have hplace : ∀ i, x' i = -x (σ i) := fun i => by simpa [σ] using hx i
  have hup : ∀ i, (S' i).up = !(S (σ i)).up := fun i => congrArg Prod.snd (hend i)
  have hheight : ∀ i t, (S' i).height t = -(S (σ i)).height t := fun i t => by
    have := hup i
    cases h : (S (σ i)).up <;> simp [StepStrand.height, this, h] <;>
      simp [S, S', StepStrand.vertical] <;> ring
  have hdat : ∀ i t (r : ℝ), ((S' i).band t,
      framedPoint ((S' i).point ((S' i).height t))
        (r • (S' i).rate • (S' i).slope ((S' i).height t)), (S' i).colour) =
      (tangentMap (𝓡 3) (𝓡 3) halfTurnCube ((S (σ i)).band t),
        tangentMap (𝓡 3) (𝓡 3) halfTurnCube (framedPoint ((S (σ i)).point ((S (σ i)).height t))
          (r • (S (σ i)).rate • (S (σ i)).slope ((S (σ i)).height t))), (S (σ i)).colour) := by
    intro i t r
    have hpt : (S' i).point ((S' i).height t) =
        halfTurnCube ((S (σ i)).point ((S (σ i)).height t)) := by
      rw [hheight]
      ext k
      fin_cases k <;> simp [S, S', StepStrand.vertical, halfTurnCube, hplace i]
    refine Prod.ext ?_ (Prod.ext ?_ ((congrArg Prod.fst (hend i)).trans rfl))
    · rw [halfTurnCube_eq, StepStrand.band, StepStrand.band, tangentMap_axisAffine,
        ← halfTurnCube_eq, hpt]
      refine congrArg (framedPoint _) ?_
      ext k
      have := hup i
      cases h : (S (σ i)).up <;> fin_cases k <;> simp [StepStrand.framing, this, h] <;>
        simp [S, S', StepStrand.vertical]
    · rw [halfTurnCube_eq, tangentMap_axisAffine, ← halfTurnCube_eq, hpt, map_smul]
      show framedPoint (_ : Space) (r • _) = framedPoint _ (r • _)
      refine congrArg (fun w : Space => framedPoint (halfTurnCube ((S (σ i)).point
        ((S (σ i)).height t))) (r • w)) ?_
      ext k
      have := hup i
      cases h : (S (σ i)).up <;> fin_cases k <;>
        simp [StepStrand.rate, StepStrand.slope, this, h] <;>
        simp [S, S', StepStrand.vertical]
  refine Prod.ext (Set.ext fun d => ?_) ?_
  · simp only [RibbonPicture.map, mem_image]
    refine Iff.trans ⟨?_, ?_⟩ (mem_ribbons_stepPicture S' fun c : Empty => c.elim).symm
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨j, t, ht, r, hr, rfl⟩ := (mem_ribbons_stepPicture S _).1 hd
      obtain ⟨i, rfl⟩ := σ.surjective j
      exact ⟨i, t, ht, r, hr, (hdat i t r).symm⟩
    · rintro ⟨i, t, ht, r, hr, rfl⟩
      exact ⟨_, (mem_ribbons_stepPicture S _).2 ⟨σ i, t, ht, r, hr, rfl⟩, (hdat i t r).symm⟩
  · simp [RibbonPicture.map, RibbonPicture.coupons, rowPicture, stepPicture, range_eq_empty]

end Canon.Skein

end
