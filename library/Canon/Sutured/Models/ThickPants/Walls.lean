/-
The part of the thickened pants at the three walls as a product.
-/
import Canon.Lemmas.Surface.Circle
import Canon.Sutured.Models.BallExample
import Canon.Sutured.Models.ThickPants.Manifold

/-!
# The walls of the thickened pants

Where some level is strictly between `0` and `1 / 2` the thickened pants are the product of the
three circles, the interval of levels and the vertical interval `[-1, 1]`, the latter scaled to
the height left by the wall.

## Main definitions

* `Sutured.ThickPants.topLevel`: the largest of the three levels.
* `Sutured.ThickPants.wallHomeo`: the product.
-/

open scoped Manifold ContDiff Topology
open Module Set Filter

noncomputable section

namespace Sutured

namespace ThickPants

open Shell (Space)

/-- The radius of a wall at a level. -/
def wallRadius (i : Fin 3) (l : ℝ) : ℝ := Real.sqrt (base i + rate i * l)

/-- The height left by a wall at a level. -/
def wallHeight (l : ℝ) : ℝ := Real.sqrt (1 - wall l)

/-- The point at the wall `i` of level `l`, direction `z` and vertical share `s`. -/
def wallPoint (i : Fin 3) (l : ℝ) (z : Circle) (s : ℝ) : Space :=
  !₂[centre i + wallRadius i l * (z : ℂ).re, wallRadius i l * (z : ℂ).im, s * wallHeight l]

theorem wallRadius_pos (i : Fin 3) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) : 0 < wallRadius i l :=
  Real.sqrt_pos.2 (base_add_rate_mul_pos i h0 h1)

theorem wallHeight_pos {l : ℝ} (h : l < 1 / 2) : 0 < wallHeight l :=
  Real.sqrt_pos.2 (sub_pos.2 (wall_lt_one h))

theorem sq_re_add_sq_im (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  rw [← Complex.sq_norm_sub_sq_re, Circle.norm_coe]
  ring

theorem level_wallPoint (i : Fin 3) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (z : Circle) (s : ℝ) :
    level i (wallPoint i l z s) = l := by
  have h : distSq i (wallPoint i l z s) = wallRadius i l ^ 2 := by
    simp only [distSq, wallPoint, Matrix.cons_val_zero, Matrix.cons_val_one,
      PiLp.toLp_apply]
    linear_combination wallRadius i l ^ 2 * sq_re_add_sq_im z
  rw [level, h, wallRadius, Real.sq_sqrt (base_add_rate_mul_pos i h0 h1).le,
    add_sub_cancel_left, mul_div_cancel_left₀ _ (rate_ne_zero i)]

theorem total_wallPoint (i : Fin 3) {l : ℝ} (h0 : 0 < l) (h1 : l ≤ 1 / 2) (z : Circle) (s : ℝ) :
    total (wallPoint i l z s) = s ^ 2 * (1 - wall l) + wall l := by
  have hl := level_wallPoint i h0.le (h1.trans (by norm_num)) z s
  have hw : wall l ≤ 1 := wall_half ▸ monotone_wall h1
  rw [total_eq_of_level_pos (hl.symm ▸ h0 : 0 < level i (wallPoint i l z s)), hl]
  simp [wallPoint, mul_pow, wallHeight, Real.sq_sqrt (sub_nonneg.2 hw)]

theorem wallPoint_mem (i : Fin 3) {l : ℝ} (h0 : 0 < l) (h1 : l ≤ 1 / 2) (z : Circle) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : wallPoint i l z s ∈ carrier := by
  rw [mem_carrier_iff, total_wallPoint i h0 h1]
  have hw : wall l ≤ 1 := wall_half ▸ monotone_wall h1
  have hs2 : s ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one s).2 (abs_le.2 hs)
  nlinarith

/-- The largest of the three levels. -/
def topLevel (p : ThickPants) : ℝ :=
  max (max (level 0 p.val) (level 1 p.val)) (level 2 p.val)

theorem continuous_topLevel : Continuous topLevel :=
  (((continuous_level 0).comp continuous_val).max ((continuous_level 1).comp continuous_val)).max
    ((continuous_level 2).comp continuous_val)

theorem level_le_topLevel (p : ThickPants) (i : Fin 3) : level i p.val ≤ topLevel p := by
  fin_cases i
  exacts [(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
    le_max_right _ _]

theorem topLevel_le_iff {p : ThickPants} {t : ℝ} : topLevel p ≤ t ↔ ∀ i, level i p.val ≤ t := by
  refine ⟨fun h i => (level_le_topLevel p i).trans h, fun h => ?_⟩
  exact max_le (max_le (h 0) (h 1)) (h 2)

theorem le_topLevel_iff {p : ThickPants} {t : ℝ} : t ≤ topLevel p ↔ ∃ i, t ≤ level i p.val := by
  refine ⟨fun h => ?_, fun ⟨i, hi⟩ => hi.trans (level_le_topLevel p i)⟩
  simp only [topLevel, le_max_iff] at h
  rcases h with (h | h) | h
  exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

theorem topLevel_eq_of_pos {p : ThickPants} {i : Fin 3} (hi : 0 < level i p.val) :
    topLevel p = level i p.val := by
  refine le_antisymm (topLevel_le_iff.2 fun j => ?_) (level_le_topLevel p i)
  by_cases h : j = i
  · rw [h]
  · exact (level_nonpos_of_ne hi h).trans hi.le

theorem topLevel_le_half (p : ThickPants) : topLevel p ≤ 1 / 2 :=
  topLevel_le_iff.2 (level_le_half p.2)

/-- The wall at which a point is. -/
def index (p : ThickPants) : Fin 3 :=
  if 0 < level 0 p.val then 0 else if 0 < level 1 p.val then 1 else 2

theorem index_eq_of_pos {p : ThickPants} {i : Fin 3} (hi : 0 < level i p.val) : index p = i := by
  have h : ∀ j, 0 < level j p.val → j = i := fun j hj => eq_of_level_pos hj hi
  unfold index
  split_ifs with h0 h1
  · exact h 0 h0
  · exact h 1 h1
  · fin_cases i
    exacts [absurd hi h0, absurd hi h1, rfl]

theorem level_index_pos {p : ThickPants} (h : 0 < topLevel p) : 0 < level (index p) p.val := by
  obtain ⟨i, hi⟩ := le_topLevel_iff.1 (le_refl (topLevel p))
  have hi' : 0 < level i p.val := h.trans_le hi
  rwa [index_eq_of_pos hi']

/-- The part of the thickened pants strictly between the walls and the middle. -/
def wallRegion : Set ThickPants := {p | topLevel p ∈ Ioo (0 : ℝ) (1 / 2)}

/-- The parameters of that part. -/
abbrev WallSpace : Type := Fin 3 × Ioo (0 : ℝ) (1 / 2) × Circle × Icc (-1 : ℝ) 1

/-- The horizontal position seen from the centre of a wall. -/
def fromCentre (i : Fin 3) (x : Space) : ℂ := ⟨x 0 - centre i, x 1⟩

theorem continuous_fromCentre (i : Fin 3) : Continuous (fromCentre i) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).continuous.sub continuous_const).prodMk
      (EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).continuous)

theorem norm_fromCentre (i : Fin 3) (x : Space) : ‖fromCentre i x‖ = Real.sqrt (distSq i x) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  rfl

theorem fromCentre_ne_zero {p : ThickPants} {i : Fin 3} (hi : 0 ≤ level i p.val) :
    fromCentre i p.val ≠ 0 := by
  rw [← norm_pos_iff, norm_fromCentre]
  exact Real.sqrt_pos.2 (distSq_pos p.2 hi)

theorem fromCentre_wallPoint (i : Fin 3) (l : ℝ) (z : Circle) (s : ℝ) :
    fromCentre i (wallPoint i l z s) = (wallRadius i l : ℂ) * z := by
  apply Complex.ext <;> simp [fromCentre, wallPoint]

/-- The point of the thickened pants with given parameters. -/
def ofWall (q : WallSpace) : ThickPants :=
  mk (wallPoint q.1 q.2.1 q.2.2.1 q.2.2.2)
    (wallPoint_mem q.1 q.2.1.2.1 q.2.1.2.2.le q.2.2.1 q.2.2.2.2)

theorem level_ofWall (q : WallSpace) : level q.1 (ofWall q).val = q.2.1 :=
  level_wallPoint q.1 q.2.1.2.1.le (q.2.1.2.2.le.trans (by norm_num)) _ _

theorem index_ofWall (q : WallSpace) : index (ofWall q) = q.1 :=
  index_eq_of_pos ((level_ofWall q).symm ▸ q.2.1.2.1)

theorem topLevel_ofWall (q : WallSpace) : topLevel (ofWall q) = q.2.1 := by
  rw [topLevel_eq_of_pos (i := q.1) ((level_ofWall q).symm ▸ q.2.1.2.1), level_ofWall]

theorem ofWall_mem (q : WallSpace) : ofWall q ∈ wallRegion := by
  show topLevel (ofWall q) ∈ Ioo (0 : ℝ) (1 / 2)
  rw [topLevel_ofWall]
  exact q.2.1.2

theorem continuous_wallPoint (i : Fin 3) :
    Continuous fun q : ℝ × Circle × ℝ => wallPoint i q.1 q.2.1 q.2.2 := by
  have hw : Continuous wall := contDiff_wall.continuous
  unfold wallPoint wallRadius wallHeight
  fun_prop

theorem continuous_ofWall : Continuous ofWall := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_prod_of_discrete_left.2 fun i => ?_
  exact (continuous_wallPoint i).comp ((continuous_subtype_val.comp continuous_fst).prodMk
    ((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))

theorem share_mem {p : ThickPants} (hp : p ∈ wallRegion) :
    p.val 2 / wallHeight (topLevel p) ∈ Icc (-1 : ℝ) 1 := by
  have h := sq_add_wall_le_total (index p) p.val
  rw [← topLevel_eq_of_pos (level_index_pos hp.1)] at h
  have hle : |p.val 2| ≤ wallHeight (topLevel p) := by
    refine Real.abs_le_sqrt ?_
    linarith [mem_carrier_iff.1 p.val_mem]
  rw [mem_Icc, ← abs_le, abs_div, abs_of_pos (wallHeight_pos hp.2),
    div_le_one (wallHeight_pos hp.2)]
  exact hle

/-- The parameters of a point of the region. -/
def toWall (p : wallRegion) : WallSpace :=
  (index p.1, ⟨topLevel p.1, p.2⟩,
    Circle.ofNonzero ⟨fromCentre (index p.1) p.1.val,
      fromCentre_ne_zero (level_index_pos p.2.1).le⟩,
    ⟨_, share_mem p.2⟩)

theorem continuous_index : Continuous fun p : wallRegion => index p.1 := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun p => ?_)
  have h := level_index_pos (p := p.1) p.2.1
  have ho : IsOpen {q : wallRegion | 0 < level (index p.1) q.1.val} :=
    isOpen_lt continuous_const
      ((continuous_level _).comp (continuous_val.comp continuous_subtype_val))
  filter_upwards [ho.mem_nhds h] with q hq using index_eq_of_pos hq

theorem continuous_toWall : Continuous toWall := by
  have hv : Continuous fun p : wallRegion => p.1.val := continuous_val.comp continuous_subtype_val
  have hG : Continuous fun p : wallRegion => topLevel p.1 :=
    continuous_topLevel.comp continuous_subtype_val
  refine continuous_index.prodMk ((hG.subtype_mk _).prodMk (Continuous.prodMk ?_ ?_))
  · refine Circle.ofNonzero.continuous.comp (Continuous.subtype_mk ?_ _)
    exact (continuous_prod_of_discrete_left.2 fun i => continuous_fromCentre i : Continuous
      fun q : Fin 3 × Space => fromCentre q.1 q.2).comp (continuous_index.prodMk hv)
  · refine Continuous.subtype_mk (Continuous.div ?_ ?_ fun p => (wallHeight_pos p.2.2).ne') _
    · exact (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous.comp hv
    · exact (continuous_const.sub (contDiff_wall.continuous.comp hG)).sqrt

theorem ofWall_toWall (p : wallRegion) : ofWall (toWall p) = p.1 := by
  have hpos := level_index_pos (p := p.1) p.2.1
  have hl := topLevel_eq_of_pos hpos
  have hne : ‖fromCentre (index p.1) p.1.val‖ ≠ 0 :=
    norm_ne_zero_iff.2 (fromCentre_ne_zero hpos.le)
  have hr : wallRadius (index p.1) (topLevel p.1) = ‖fromCentre (index p.1) p.1.val‖ := by
    rw [norm_fromCentre, hl, wallRadius, distSq_eq]
  refine ext ?_
  have hmul : (‖fromCentre (index p.1) p.1.val‖ : ℂ) *
      (fromCentre (index p.1) p.1.val / ‖fromCentre (index p.1) p.1.val‖) =
        fromCentre (index p.1) p.1.val := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hne)
  have hre := congrArg Complex.re hmul
  have him := congrArg Complex.im hmul
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hre him
  show wallPoint _ _ _ _ = _
  ext j
  fin_cases j
  · show centre _ + wallRadius _ _ * _ = _
    simp only [toWall, hr]
    exact (congrArg (centre (index p.1) + ·) hre).trans (add_sub_cancel _ _)
  · show wallRadius _ _ * _ = _
    simp only [toWall, hr]
    exact him
  · show p.1.val 2 / wallHeight (topLevel p.1) * wallHeight (topLevel p.1) = _
    exact div_mul_cancel₀ _ (wallHeight_pos p.2.2).ne'

/-- The region at the walls as a product. -/
def wallHomeo : WallSpace ≃ₜ wallRegion where
  toFun q := ⟨ofWall q, ofWall_mem q⟩
  invFun := toWall
  left_inv q := by
    obtain ⟨i, ⟨l, hl⟩, z, ⟨s, hs⟩⟩ := q
    have hi : index (ofWall (i, ⟨l, hl⟩, z, ⟨s, hs⟩)) = i := index_ofWall _
    have ht : topLevel (ofWall (i, ⟨l, hl⟩, z, ⟨s, hs⟩)) = l := topLevel_ofWall _
    simp only [toWall, Prod.mk.injEq, Subtype.mk.injEq]
    refine ⟨hi, Subtype.ext ht, Circle.ext ?_, ?_⟩
    · show fromCentre (index _) _ / ‖fromCentre (index _) _‖ = (z : ℂ)
      rw [hi]
      show fromCentre i (wallPoint i l z s) / ‖fromCentre i (wallPoint i l z s)‖ = _
      rw [fromCentre_wallPoint]
      have hr := wallRadius_pos i hl.1.le (hl.2.le.trans (by norm_num))
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]
    · rw [ht]
      simp [ofWall, wallPoint, (wallHeight_pos hl.2).ne']
  right_inv p := Subtype.ext (ofWall_toWall p)
  continuous_toFun := continuous_ofWall.subtype_mk ofWall_mem
  continuous_invFun := continuous_toWall

theorem wallHomeo_apply (q : WallSpace) : (wallHomeo q : ThickPants) = ofWall q := rfl

end ThickPants

end Sutured
