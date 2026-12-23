import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.BoundaryFamily
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.CurveReading
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.HalfConfigurations
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ShiftedLower

/-!
# The faces of the source of the halves in two colours

Over turns a strand leaves the point at its centre in its colour.  An extremum leaves its two
ends, a radius from its centre along the direction of the turn and against it, coloured by the
side, over the selections of the time which reach its side.  So the faces of the source of the
halves, times the edge, move in configurations with two colours; their intervals of time move
along the edge.

## Main definitions

* `TangleGeneral.DimensionOne.endsConfiguration`: the ends which a configuration leaves.
* `TangleGeneral.DimensionOne.faceEnds k`: the faces times the edge in two colours.

## Main results

* `TangleGeneral.DimensionOne.mem_endsConfiguration_M`, `endsConfiguration_label`: its points and
  colours.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat HigherBord HigherTangle
open TangleGeneral.DimensionZero
open TangleGeneral.Generation (forgetSign edgeTime)
open TangleGeneral.Labels (LabelledSimplex)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k l m : ℕ} {K K' : Fin (k + 1) → SimplexCategory}

/-- A selection of the time reaches the side of a point, so that the point leaves the end `e`. -/
def EndKeep {a : SimplexCategory} (ψ : a ⟶ ⦋1⦌) (col : HalfColour) (e : Bool) : Prop :=
  col.elim (fun _ ↦ e = true)
    fun up ↦ bif up then ψ.toOrderHom (Fin.last _) = 1 else ψ.toOrderHom 0 = 0

/-- The colour of an end. -/
def endsColour (col : HalfColour) (e : Bool) : Bool :=
  col.elim id fun up ↦ e == up

/-- The place of an end along the direction, in radii. -/
def endFactor (col : HalfColour) (e : Bool) : ℝ :=
  col.elim (fun _ ↦ 0) fun _ ↦ signOf e

/-- An end is within the radius. -/
theorem abs_endFactor_le (col : HalfColour) (e : Bool) : abs (endFactor col e) ≤ 1 := by
  rcases col with b | up <;> cases e <;> simp [endFactor, signOf]

variable {σ : LabelledSimplex (withRadius (halfPlanes k))
    (fun i : Fin (k + 0) ↦ (K i.castSucc).len) l}
  (hm : HasMargins (K := fun i ↦ K i.castSucc) σ.I (toColouredSpread σ))
  (u : Directions k l) (hu : ∀ s, ∑ i, u.curve.toFun s i ^ 2 = 1)

/-- An end of a point. -/
def endPoint (x : HalfPoint σ × Bool) : ExtCurve (k + 0) l where
  toFun s i := x.1.1.toFun s i +
    endFactor (pointColour x.1) x.2 * pointRadius hm x.1 s.1 * u.curve.toFun s i
  smooth := by
    obtain ⟨G, hG, e⟩ := u.curve.smooth
    exact ⟨fun z i ↦ pointCentre x.1 z i +
        endFactor (pointColour x.1) x.2 * pointRadius hm x.1 z * G z i,
      contDiff_pi.2 fun i ↦ (contDiff_pi.1 (contDiff_pointCentre x.1) i).add
        ((contDiff_const.mul (contDiff_pointRadius hm x.1)).mul (contDiff_pi.1 hG i)),
      fun s ↦ funext fun i ↦
        congrArg₂ (· + ·) (congrFun (pointCentre_apply x.1 s) i)
          (congrArg (_ * ·) (congrFun (e s) i))⟩

/-- An end is within the radius of its centre in each coordinate. -/
theorem abs_endPoint_sub_le (x : HalfPoint σ × Bool) (s : ExtSimplex l) (i : Fin (k + 0)) :
    abs ((endPoint hm u x).toFun s i - x.1.1.toFun s i) ≤ pointRadius hm x.1 s.1 := by
  have hr := pointRadius_pos hm x.1 s
  simp only [endPoint, add_sub_cancel_left, abs_mul, abs_of_pos hr]
  calc _ ≤ 1 * pointRadius hm x.1 s.1 * 1 := by
        gcongr
        exacts [abs_endFactor_le _ _, u.abs_le s i]
    _ = _ := by ring

/-- An end stays in the cell of its centre. -/
theorem endPoint_between (x : HalfPoint σ × Bool) (s : ExtSimplex l) (i : Fin (k + 0)) :
    (σ.I i).b (sectionCell ⟨x.1.1, x.1.2⟩ i).castSucc s < (endPoint hm u x).toFun s i ∧
      (endPoint hm u x).toFun s i < (σ.I i).a (sectionCell ⟨x.1.1, x.1.2⟩ i).succ s := by
  set c := sectionCell (σ := underTang (K := fun i ↦ K i.castSucc) σ) ⟨x.1.1, x.1.2⟩ i
  have h₁ := (hm.lt_wall _ (mk_mem_toColouredSpread x.1) s i c.castSucc).2
  have h₂ := (hm.lt_wall _ (mk_mem_toColouredSpread x.1) s i c.succ).1
  have hb : (σ.I i).b c.castSucc s < x.1.1.toFun s i := b_sectionCell_lt ⟨x.1.1, x.1.2⟩ i s
  have ha : x.1.1.toFun s i < (σ.I i).a c.succ s := lt_a_sectionCell ⟨x.1.1, x.1.2⟩ i s
  rw [abs_of_pos (sub_pos.2 hb)] at h₁
  rw [abs_of_neg (sub_neg.2 ha)] at h₂
  have h := abs_le.1 (abs_endPoint_sub_le hm u x s i)
  rw [pointRadius_apply] at h
  constructor <;> linarith

include hu in
/-- Ends which meet are ends of one point. -/
theorem eq_of_endPoint_eq {x y : HalfPoint σ × Bool} {s : ExtSimplex l}
    (h : (endPoint hm u x).toFun s = (endPoint hm u y).toFun s) : x.1 = y.1 := by
  by_contra hne
  have hlt := hm.add_lt _ (mk_mem_toColouredSpread x.1) _ (mk_mem_toColouredSpread y.1)
    (fun e ↦ hne (Subtype.ext (congrArg (fun z ↦ z.2.1) e))) s
  set c := endFactor (pointColour y.1) y.2 * pointRadius hm y.1 s.1 -
    endFactor (pointColour x.1) x.2 * pointRadius hm x.1 s.1
  have e : ∀ i, (x.1.1.toFun s i - y.1.1.toFun s i) ^ 2 = c ^ 2 * u.curve.toFun s i ^ 2 :=
    fun i ↦ by
      have := congrFun h i
      simp only [endPoint] at this
      rw [← mul_pow]
      congr 1
      linear_combination this
  dsimp only at hlt
  have e' : ∑ i : Fin (k + 0), (x.1.1.toFun s i - y.1.1.toFun s i) ^ 2 = c ^ 2 := by
    rw [Finset.sum_congr rfl fun i _ ↦ e i, ← Finset.mul_sum, hu, mul_one]
  erw [e', Real.sqrt_sq_eq_abs] at hlt
  rw [← pointRadius_apply hm, ← pointRadius_apply hm] at hlt
  refine hlt.not_ge ((abs_sub _ _).trans ?_)
  rw [abs_mul, abs_mul, abs_of_pos (pointRadius_pos hm x.1 s),
    abs_of_pos (pointRadius_pos hm y.1 s), add_comm]
  gcongr <;> exact mul_le_of_le_one_left (pointRadius_pos hm _ s).le (abs_endFactor_le _ _)

variable {a : SimplexCategory} (ψ : a ⟶ ⦋1⦌)

include hu in
/-- Two kept ends which meet are one. -/
theorem eq_of_keep {x y : HalfPoint σ × Bool} (hx : EndKeep ψ (pointColour x.1) x.2)
    (hy : EndKeep ψ (pointColour y.1) y.2) {s : ExtSimplex l}
    (h : (endPoint hm u x).toFun s = (endPoint hm u y).toFun s) : x = y := by
  obtain ⟨p, e⟩ := x
  obtain ⟨q, e'⟩ := y
  obtain rfl : p = q := eq_of_endPoint_eq hm u hu h
  refine Prod.ext rfl ?_
  change EndKeep ψ (pointColour p) e at hx
  change EndKeep ψ (pointColour p) e' at hy
  rcases hc : pointColour p with b | up <;> rw [hc] at hx hy
  · exact hx.trans hy.symm
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (u.ne_zero s)
    have h' := congrFun h i
    simp only [endPoint, hc, endFactor, add_right_inj, mul_eq_mul_right_iff] at h'
    have hs := (h'.resolve_right hi).resolve_right (pointRadius_pos hm p s).ne'
    change e = e'
    cases e <;> cases e' <;> first | rfl | norm_num [signOf] at hs

open Classical in
/-- The kept ends with their colours. -/
def endsSpread : ColouredSpread Bool (fun i : Fin (k + 0) ↦ K i.castSucc) l where
  points := (Finset.univ.filter fun x : HalfPoint σ × Bool ↦
    EndKeep ψ (pointColour x.1) x.2).image fun x ↦
      (ContinuousMap.const _ (endsColour (pointColour x.1) x.2), endPoint hm u x,
        sectionCell ⟨x.1.1, x.1.2⟩)
  eq_of_toFun_eq A hA B hB s h := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hB
    rw [eq_of_keep hm u hu ψ (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 hy).2 h]
  lt_of_cell_lt A hA B hB i h s := by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hB
    exact ((endPoint_between hm u x s i).2.trans ((σ.I i).lt _ s)).trans_le
      (((σ.I i).b_mono _ _ (Fin.succ_le_castSucc_iff.2 h) s).trans
        (endPoint_between hm u y s i).1.le)

/-- The curves are kept ends. -/
theorem mem_endsSpread {z : C(ExtSimplex l, Bool) × (ExtCurve (k + 0) l ×
    DeltaN.Cell fun i : Fin (k + 0) ↦ K i.castSucc)}
    (hz : z ∈ (endsSpread hm u hu ψ).points) : ∃ x : HalfPoint σ × Bool,
      EndKeep ψ (pointColour x.1) x.2 ∧
      (ContinuousMap.const _ (endsColour (pointColour x.1) x.2), endPoint hm u x,
        sectionCell ⟨x.1.1, x.1.2⟩) = z := by
  classical
  obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hz
  exact ⟨x, (Finset.mem_filter.1 hx).2, e⟩

/-- Every kept end is a curve. -/
theorem mk_mem_endsSpread {x : HalfPoint σ × Bool} (hx : EndKeep ψ (pointColour x.1) x.2) :
    (ContinuousMap.const _ (endsColour (pointColour x.1) x.2), endPoint hm u x,
      sectionCell ⟨x.1.1, x.1.2⟩) ∈ (endsSpread hm u hu ψ).points := by
  classical
  exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩

/-- **The ends which a configuration leaves.** -/
def endsConfiguration :
    LabelledSimplex (basePlanes k Bool) (fun i : Fin (k + 0) ↦ (K i.castSucc).len) l :=
  ofColouredSpread (basePlanes k Bool) (K := fun i ↦ K i.castSucc) σ.I (endsSpread hm u hu ψ)
    fun b hb i s ↦ by
      obtain ⟨c, hc⟩ := ColouredSpread.mem_uncolour.1 hb
      obtain ⟨x, -, e⟩ := mem_endsSpread hm u hu ψ hc
      obtain ⟨-, rfl⟩ := Prod.ext_iff.1 e
      exact endPoint_between hm u x s i

/-- **Its points are the kept ends.** -/
theorem mem_endsConfiguration_M (z : Total 0 (k + 0) l) :
    z ∈ (endsConfiguration hm u hu ψ).M ↔ ∃ x : HalfPoint σ × Bool,
      EndKeep ψ (pointColour x.1) x.2 ∧ z.2.1 = (endPoint hm u x).toFun z.2.2 := by
  classical
  change (∃ q ∈ ((endsSpread hm u hu ψ).uncolour.points.image Prod.fst), z.2.1 = q.toFun z.2.2) ↔ _
  constructor
  · rintro ⟨q, hq, hz⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨c, hc⟩ := ColouredSpread.mem_uncolour.1 hb
    obtain ⟨x, hx, e⟩ := mem_endsSpread hm u hu ψ hc
    exact ⟨x, hx, hz.trans (congrArg (fun y : C(ExtSimplex l, Bool) × (ExtCurve (k + 0) l ×
      DeltaN.Cell fun i : Fin (k + 0) ↦ K i.castSucc) ↦ y.2.1.toFun z.2.2) e).symm⟩
  · rintro ⟨x, hx, hz⟩
    exact ⟨_, Finset.mem_image.2
      ⟨_, ColouredSpread.mem_uncolour.2 ⟨_, mk_mem_endsSpread hm u hu ψ hx⟩, rfl⟩, hz⟩

/-- **The colour of a kept end.** -/
theorem endsConfiguration_label {x : HalfPoint σ × Bool}
    (hx : EndKeep ψ (pointColour x.1) x.2)
    (q : Labels.points (endsConfiguration hm u hu ψ).M)
    (hq : (fun i ↦ q.1.1 (Sum.inr i)) = (endPoint hm u x).toFun q.1.2) :
    (endsConfiguration hm u hu ψ).label q = endsColour (pointColour x.1) x.2 :=
  curveColour_eq _ _ _ (mk_mem_endsSpread hm u hu ψ hx) q hq

/-- **The ends commute with maps of vertices.** -/
theorem endsConfiguration_spatial (f : Fin (m + 1) → Fin (l + 1))
    (hm' : HasMargins (K := fun i ↦ K i.castSucc) (σ.spatial f).I
      (toColouredSpread (σ.spatial f)))
    (u' : Directions k m) (hu' : ∀ s, ∑ i, u'.curve.toFun s i ^ 2 = 1)
    (huf : u' = u.spatial f) :
    (endsConfiguration hm u hu ψ).spatial f = endsConfiguration hm' u' hu' ψ := by
  subst huf
  have he : ∀ p e, (endPoint hm' (u.spatial f) (pointSpatial f p, e)).toFun =
      ((endPoint hm u (p, e)).spatial f).toFun := fun p e ↦ funext fun s ↦ funext fun i ↦ by
    change _ + endFactor (pointColour (pointSpatial f p)) e *
        pointRadius hm' (pointSpatial f p) s.1 * _ =
      _ + endFactor (pointColour p) e * pointRadius hm p (ExtSimplex.map f s).1 * _
    rw [pointColour_spatial, pointRadius_apply, pointRadius_apply, sectionColour_spatial]
    rfl
  refine LabelledSimplex.ext_label (PBordSimplex.ext rfl (Set.ext fun z ↦ ?_)) fun q hq hq' ↦ ?_
  · change (z.1, z.2.1, ExtSimplex.map f z.2.2) ∈ (endsConfiguration hm u hu ψ).M ↔ _
    rw [mem_endsConfiguration_M, mem_endsConfiguration_M]
    refine ⟨fun ⟨⟨p, e⟩, hx, h⟩ ↦ ⟨(pointSpatial f p, e), ?_, h.trans ?_⟩,
      fun ⟨⟨p', e⟩, hx, h⟩ ↦ ?_⟩
    · rw [pointColour_spatial]
      exact hx
    · exact (congrFun (he p e) z.2.2).symm
    · obtain ⟨p, rfl⟩ := pointSpatial_surjective f p'
      exact ⟨(p, e), by rwa [pointColour_spatial] at hx, h.trans (congrFun (he p e) z.2.2)⟩
  · obtain ⟨⟨p', e⟩, hx, h⟩ := (mem_endsConfiguration_M _ _ _ _ _).1 hq'
    obtain ⟨p, rfl⟩ := pointSpatial_surjective f p'
    have hx' : EndKeep ψ (pointColour p) e := by rwa [pointColour_spatial] at hx
    refine (endsConfiguration_label hm u hu ψ (x := (p, e)) hx' ⟨(q.1, ExtSimplex.map f q.2), hq⟩
      (h.trans (congrFun (he p e) q.2))).trans ?_
    rw [endsConfiguration_label hm' (u.spatial f) hu' ψ (x := (pointSpatial f p, e)) hx ⟨q, hq'⟩ h,
      pointColour_spatial]

/-- **The ends commute with selections** which keep what reaches each side. -/
theorem endsConfiguration_reindex (g : ∀ i : Fin (k + 1), Fin ((K' i).len + 1) →o
      Fin ((K i).len + 1)) {a' : SimplexCategory} (ψ' : a' ⟶ ⦋1⦌)
    (hm' : HasMargins (K := fun i ↦ K' i.castSucc) (selectedPoints g σ).I
      (toColouredSpread (selectedPoints g σ)))
    (hkeep : ∀ (p : HalfPoint σ) e, EndKeep ψ' (pointColour p) e ↔ EndKeep ψ (pointColour p) e) :
    (endsConfiguration hm u hu ψ).reindex (fun i : Fin (k + 0) ↦ g i.castSucc) =
      endsConfiguration hm' u hu ψ' := by
  have hcol : ∀ q : HalfPoint (selectedPoints g σ), pointColour q = pointColour (pointIncl g q) :=
    fun q ↦ rfl
  have he : ∀ q e, (endPoint hm' u (q, e)).toFun = (endPoint hm u (pointIncl g q, e)).toFun :=
    fun q e ↦ funext fun s ↦ funext fun i ↦ by
      change _ + endFactor (pointColour q) e * pointRadius hm' q s.1 * _ =
        _ + endFactor (pointColour (pointIncl g q)) e * pointRadius hm (pointIncl g q) s.1 * _
      rw [hcol, pointRadius_apply, pointRadius_apply]
      rfl
  refine LabelledSimplex.ext_label (PBordSimplex.ext rfl (Set.ext fun z ↦ ?_)) fun q hq hq' ↦ ?_
  · rw [mem_endsConfiguration_M]
    constructor
    · rintro ⟨hz, hbox⟩
      obtain ⟨⟨p, e⟩, hx, h⟩ := (mem_endsConfiguration_M hm u hu ψ z).1 hz
      have hin : p.1.point z.2.2 ∈ (selectedPoints g σ).M := by
        refine ⟨mem_sections.1 p.2 z.2.2, fun i ↦ ?_⟩
        obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_endPoint_sub_le hm u (p, e) z.2.2 i)
        rw [← congrFun h i] at h₁ h₂
        rw [pointRadius_apply] at h₁ h₂
        have hw₁ := (hm.lt_wall _ (mk_mem_toColouredSpread p) z.2.2 i (g i.castSucc 0)).1
        have hw₂ := (hm.lt_wall _ (mk_mem_toColouredSpread p) z.2.2 i
          (g i.castSucc (Fin.last _))).2
        obtain ⟨hb₁, hb₂⟩ := hbox i
        change (σ.I i).a (g i.castSucc 0) z.2.2 < _ at hb₁
        change _ < (σ.I i).b (g i.castSucc (Fin.last _)) z.2.2 at hb₂
        constructor
        · by_contra hn
          change ¬ (σ.I i).a (g i.castSucc 0) z.2.2 < p.1.toFun z.2.2 i at hn
          rw [abs_of_nonpos (sub_nonpos.2 (not_lt.1 hn))] at hw₁
          linarith
        · by_contra hn
          change ¬ p.1.toFun z.2.2 i < (σ.I i).b (g i.castSucc (Fin.last _)) z.2.2 at hn
          rw [abs_of_nonneg (sub_nonneg.2 (not_lt.1 hn))] at hw₂
          linarith
      obtain ⟨c, hc, hcz⟩ := (mem_iff_exists_sections
        (σ := underTang (K := fun i ↦ K' i.castSucc) (selectedPoints g σ))).1 hin
      let q : HalfPoint (selectedPoints g σ) := ⟨c, hc⟩
      have hq : pointIncl g q = p :=
        Subtype.ext (eq_of_meet (pointIncl g q).2 p.2 (s := z.2.2) hcz.symm)
      refine ⟨(q, e), ?_, ?_⟩
      · change EndKeep ψ' (pointColour q) e
        rw [hcol, hq]
        exact (hkeep p e).2 hx
      · rw [he, hq]
        exact h
    · rintro ⟨⟨q, e⟩, hx, h⟩
      refine ⟨(mem_endsConfiguration_M hm u hu ψ z).2 ⟨(pointIncl g q, e),
        (hkeep (pointIncl g q) e).1 hx, h.trans (congrFun (he q e) z.2.2)⟩, ?_⟩
      exact (endsConfiguration hm' u hu ψ').subset_box z
        ((mem_endsConfiguration_M hm' u hu ψ' z).2 ⟨(q, e), hx, h⟩)
  · obtain ⟨⟨p, e⟩, hx, h⟩ := (mem_endsConfiguration_M _ _ _ _ _).1 hq'
    exact (endsConfiguration_label hm u hu ψ (x := (pointIncl g p, e))
      ((hkeep (pointIncl g p) e).1 hx) ⟨q, hq.1⟩ (h.trans (congrFun (he p e) q.2))).trans
      (endsConfiguration_label hm' u hu ψ' (x := (p, e)) hx ⟨q, hq'⟩ h).symm

/-- The selected intervals of time, moved along an edge. -/
def shiftedInterval {L : SimplexCategory} (φ : L ⟶ ⦋1⦌) : IntSimplex a.len L.len where
  a j s := (halfInterval L.len ψ).a j s + 4 * edgeTime L φ s.1
  b j s := (halfInterval L.len ψ).b j s + 4 * edgeTime L φ s.1
  smooth_a j := by
    obtain ⟨G, hG, e⟩ := (halfInterval L.len ψ).smooth_a j
    exact ⟨fun z ↦ G z + 4 * edgeTime L φ z,
      hG.add (contDiff_const.mul (Generation.contDiff_edgeTime L φ)),
      fun s ↦ congrArg (· + _) (e s)⟩
  smooth_b j := by
    obtain ⟨G, hG, e⟩ := (halfInterval L.len ψ).smooth_b j
    exact ⟨fun z ↦ G z + 4 * edgeTime L φ z,
      hG.add (contDiff_const.mul (Generation.contDiff_edgeTime L φ)),
      fun s ↦ congrArg (· + _) (e s)⟩
  lt j s := add_lt_add_left ((halfInterval L.len ψ).lt j s) _
  a_mono i j h s := add_le_add_left ((halfInterval L.len ψ).a_mono i j h s) _
  b_mono i j h s := add_le_add_left ((halfInterval L.len ψ).b_mono i j h s) _

/-- The directions of turns have unit length. -/
theorem sum_turnDirections_sq {L : SimplexCategory} (t : (turns k).obj (op L))
    (s : ExtSimplex L.len) : ∑ i, (turnDirections t).curve.toFun s i ^ 2 = 1 :=
  sum_startVector_sq _

/-- The value of a face. -/
def faceValue {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((halfSource k).obj K).obj L) (w : (Δ[1] : SSet.{0}).obj L) (t : (turns k).obj L) :
    ((timedLabelled (basePlanes k Bool)).obj K).obj L :=
  (endsConfiguration (K := K.unop) z.1.2 (turnDirections t) (sum_turnDirections_sq t) z.2.down,
    shiftedInterval z.2.down (SSet.stdSimplex.objEquiv w))

/-- A face keeps what reaches each side in further selections. -/
theorem endKeep_iff {K : Fin (k + 1) → SimplexCategory} {l : ℕ}
    {σ : LabelledSimplex (withRadius (halfPlanes k))
      (fun i : Fin (k + 0) ↦ (K i.castSucc).len) l}
    {ψ : K (Fin.last k) ⟶ ⦋1⦌} (h : ¬ Function.Surjective ψ.toOrderHom ∨ HasStrandsAlone σ)
    {a' : SimplexCategory} (g : a' ⟶ K (Fin.last k)) (p : HalfPoint σ) (e : Bool) :
    EndKeep (g ≫ ψ) (pointColour p) e ↔ EndKeep ψ (pointColour p) e := by
  rcases hc : pointColour p with b | up
  · rfl
  have hns : ¬ Function.Surjective ψ.toOrderHom := h.resolve_right fun hs ↦ by
    obtain ⟨b, hb⟩ := Sum.isLeft_iff.1 (hs ⟨curvePoint p.1 (ExtSimplex.vertex 0),
      mem_sections.1 p.2 _⟩)
    have : pointColour p = Sum.inl b := hb
    rw [hc] at this
    simp at this
  have hconst : ∀ x, ψ.toOrderHom x = ψ.toOrderHom 0 := fun x ↦ by
    by_contra hne
    refine hns fun y ↦ ?_
    by_cases hy : y = ψ.toOrderHom 0
    exacts [⟨0, hy.symm⟩, ⟨x, by
      have hlen : (⦋1⦌ : SimplexCategory).len = 1 := rfl
      omega⟩]
  have h₀ := hconst (g.toOrderHom 0)
  have h₁ := (hconst (g.toOrderHom (Fin.last _))).trans (hconst (Fin.last _)).symm
  cases up
  · change ψ.toOrderHom (g.toOrderHom 0) = 0 ↔ ψ.toOrderHom 0 = 0
    rw [h₀]
  · change ψ.toOrderHom (g.toOrderHom (Fin.last _)) = 1 ↔ ψ.toOrderHom (Fin.last _) = 1
    rw [h₁]

variable (k) in
/-- **The faces of the source of the halves, times the edge, in two colours.** -/
def faceEnds : ((halfFaces k).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0})) ⋙
    tensorRight (signedTurns k) ⟶
    timedLabelled (basePlanes k Bool) where
  app K :=
    { app := fun L ↦ TypeCat.ofHom fun z ↦
        faceValue z.1.1.1 z.1.2 ((forgetSign 0 k).app L z.2)
      naturality := fun L L' f ↦ by
        ext z : 3
        refine Prod.ext (endsConfiguration_spatial (K := K.unop) _ _ _ _ f.unop.toOrderHom
          _ _ _ (turnDirections_map f.unop ((forgetSign 0 k).app L z.2))).symm ?_
        refine IntSimplex.ext ?_ ?_ <;>
        · funext j s
          exact congrArg (_ + 4 * ·) (Generation.edgeTime_comp f.unop _ s) }
  naturality K K' g := by
    ext L z : 4
    exact Prod.ext (endsConfiguration_reindex (K := K.unop) (K' := K'.unop) _ _ _ _
      (fun i ↦ (g.unop i).toOrderHom) _ _
      fun p e ↦ endKeep_iff (K := K.unop) z.1.1.2 (g.unop (Fin.last k)) p e).symm rfl

end TangleGeneral.DimensionOne
