import Canon.Other.Proofs.Lemmas.Analysis.SimpleZeroRatio
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.SectionStep
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Straightening two sections

Over the open base of a graph region two sections with a prescribed pattern of simple crossings
become, in coordinates whose target is the whole plane, the graphs of a given function and of its
negative; the graphs of functions pull back to sections over the open base.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface.GraphRegion

variable {S : MarkedSurface}

/-- The position in the fibre of a region on the scale of the real line. -/
def height (R : GraphRegion S) (u v : ℝ) : ℝ := Real.log (v - R.lo u) - Real.log (R.hi u - v)

/-- The data of a straightening of the sections `g`, `h` to the graphs of `m` and `-m`. -/
structure Straightening (R : GraphRegion S) (g h m : ℝ → ℝ) where
  /-- The new first coordinate. -/
  base : ℝ → ℝ
  /-- Its inverse. -/
  point : ℝ → ℝ
  /-- The factor of the fibres. -/
  scale : ℝ → ℝ
  isSection : R.IsSection g
  isSection' : R.IsSection h
  contDiff : ContDiff ℝ ∞ m
  contDiffOn_base : ContDiffOn ℝ ∞ base (Ioo R.a R.b)
  contDiff_point : ContDiff ℝ ∞ point
  point_mem : ∀ x, point x ∈ Ioo R.a R.b
  point_base : ∀ u ∈ Ioo R.a R.b, point (base u) = u
  base_point : ∀ x, base (point x) = x
  strictMono_point : StrictMono point
  contDiffOn_scale : ContDiffOn ℝ ∞ scale (Ioo R.a R.b)
  scale_pos : ∀ u ∈ Ioo R.a R.b, 0 < scale u
  scale_mul : ∀ u ∈ Ioo R.a R.b, scale u * (R.height u (g u) - R.height u (h u)) = m (base u)

variable {R : GraphRegion S} {g h m : ℝ → ℝ}

lemma log_sigmoid_sub (t : ℝ) : Real.log (Real.sigmoid t) - Real.log (1 - Real.sigmoid t) = t := by
  rw [← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg,
    Real.log_mul (Real.sigmoid_pos t).ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

lemma height_sigmoid {u : ℝ} (hu : u ∈ Ioc R.a R.b) (t : ℝ) :
    R.height u (R.lo u + R.width u * Real.sigmoid t) = t := by
  have hW := R.width_pos hu
  rw [height, show R.lo u + R.width u * Real.sigmoid t - R.lo u = R.width u * Real.sigmoid t by
      ring,
    show R.hi u - (R.lo u + R.width u * Real.sigmoid t) = R.width u * (1 - Real.sigmoid t) by
      rw [GraphRegion.width]; ring,
    Real.log_mul hW.ne' (Real.sigmoid_pos t).ne',
    Real.log_mul hW.ne' (by linarith [Real.sigmoid_lt_one t]), add_sub_add_left_eq_sub,
    log_sigmoid_sub]

lemma sigmoid_height {u v : ℝ} (hv : v ∈ Ioo (R.lo u) (R.hi u)) :
    R.lo u + R.width u * Real.sigmoid (R.height u v) = v := by
  have h1 : 0 < v - R.lo u := sub_pos.2 hv.1
  have h2 : 0 < R.hi u - v := sub_pos.2 hv.2
  rw [height, Real.sigmoid, neg_sub, Real.exp_sub, Real.exp_log h1, Real.exp_log h2,
    GraphRegion.width]
  field_simp
  ring

lemma lo_add_sigmoid_mem {u : ℝ} (hu : u ∈ Ioc R.a R.b) (t : ℝ) :
    R.lo u + R.width u * Real.sigmoid t ∈ Ioo (R.lo u) (R.hi u) := by
  have hW := R.width_pos hu
  have h1 := mul_pos hW (Real.sigmoid_pos t)
  have h2 := mul_lt_mul_of_pos_left (Real.sigmoid_lt_one t) hW
  rw [GraphRegion.width] at h1 h2 ⊢
  constructor <;> linarith

lemma contDiffOn_height (R : GraphRegion S) :
    ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) => R.height (z 0) (z 1))
      (bandRegion R.a R.b R.lo R.hi) := by
  have hp : ∀ k : Fin 2, ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) => z k)
      (bandRegion R.a R.b R.lo R.hi) := fun k => (contDiff_euclidean.1 contDiff_id k).contDiffOn
  have hm : MapsTo (fun z : EuclideanSpace ℝ (Fin 2) => z 0) (bandRegion R.a R.b R.lo R.hi)
      (Icc R.a R.b) := fun z hz => Ioo_subset_Icc_self hz.1
  exact (((hp 1).sub (R.contDiffOn_lo.comp (hp 0) hm)).log fun z hz => (sub_pos.2 hz.2.1).ne').sub
    (((R.contDiffOn_hi.comp (hp 0) hm).sub (hp 1)).log fun z hz => (sub_pos.2 hz.2.2).ne')

lemma contDiffOn_height_section (R : GraphRegion S) {f : ℝ → ℝ} (hf : R.IsSection f) :
    ContDiffOn ℝ ∞ (fun u => R.height u (f u)) (Ioo R.a R.b) := by
  have := (R.contDiffOn_height).comp
    (contDiffOn_planePoint contDiffOn_id (hf.1.mono Ioo_subset_Icc_self))
    fun u hu => hf.mem_band hu
  exact this

namespace Straightening

variable (E : Straightening R g h m)

/-- The section of the open base that corresponds to the graph of a function. -/
def pullback (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  R.lo u + R.width u *
    Real.sigmoid ((F (E.base u) + m (E.base u)) / (2 * E.scale u) + R.height u (h u))

lemma pullback_mem (F : ℝ → ℝ) {u : ℝ} (hu : u ∈ Ioo R.a R.b) :
    E.pullback F u ∈ Ioo (R.lo u) (R.hi u) :=
  lo_add_sigmoid_mem (Ioo_subset_Ioc_self hu) _

lemma pullback_lt {F G : ℝ → ℝ} {u : ℝ} (hu : u ∈ Ioo R.a R.b) (hlt : F (E.base u) < G (E.base u)) :
    E.pullback F u < E.pullback G u :=
  add_lt_add_right (mul_lt_mul_of_pos_left (Real.sigmoid_lt (add_lt_add_left
    (div_lt_div_of_pos_right (add_lt_add_left hlt _) (mul_pos two_pos (E.scale_pos u hu))) _))
    (R.width_pos (Ioo_subset_Ioc_self hu))) _

lemma pullback_of_eq {F : ℝ → ℝ} {u : ℝ} (hu : u ∈ Ioo R.a R.b) (he : F (E.base u) = m (E.base u)) :
    E.pullback F u = g u := by
  have hs := (E.scale_pos u hu).ne'
  rw [pullback, he, show (m (E.base u) + m (E.base u)) / (2 * E.scale u) =
    R.height u (g u) - R.height u (h u) by rw [← E.scale_mul u hu]; field_simp; ring,
    sub_add_cancel, sigmoid_height (E.isSection.2.1 u (Ioo_subset_Ioc_self hu))]

lemma pullback_of_eq_neg {F : ℝ → ℝ} {u : ℝ} (hu : u ∈ Ioo R.a R.b)
    (he : F (E.base u) = -m (E.base u)) : E.pullback F u = h u := by
  rw [pullback, he, neg_add_cancel, zero_div, zero_add,
    sigmoid_height (E.isSection'.2.1 u (Ioo_subset_Ioc_self hu))]

lemma contDiffOn_pullback {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiffOn ℝ ∞ (E.pullback F) (Ioo R.a R.b) := by
  have hlo := R.contDiffOn_lo.mono (Ioo_subset_Icc_self : Ioo R.a R.b ⊆ Icc R.a R.b)
  have hhi := R.contDiffOn_hi.mono (Ioo_subset_Icc_self : Ioo R.a R.b ⊆ Icc R.a R.b)
  have harg := (((hF.comp_contDiffOn E.contDiffOn_base).add
    (E.contDiff.comp_contDiffOn E.contDiffOn_base)).div (contDiffOn_const.mul E.contDiffOn_scale)
      fun u hu => (mul_pos two_pos (E.scale_pos u hu)).ne').add
    (R.contDiffOn_height_section E.isSection')
  exact hlo.add ((hhi.sub hlo).mul
    ((contDiff_sigmoid.of_le le_top).comp_contDiffOn harg))

/-- The change of coordinates from the band to the plane. -/
def straighten (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planePoint (E.base (z 0))
    (2 * E.scale (z 0) * (R.height (z 0) (z 1) - R.height (z 0) (h (z 0))) - m (E.base (z 0)))

/-- The change of coordinates from the plane to the band. -/
def unstraighten (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planePoint (E.point (w 0)) (E.pullback (fun _ => w 1) (E.point (w 0)))

lemma unstraighten_mem (w : EuclideanSpace ℝ (Fin 2)) :
    E.unstraighten w ∈ bandRegion R.a R.b R.lo R.hi :=
  ⟨by simpa [unstraighten] using E.point_mem (w 0),
    by simpa [unstraighten] using E.pullback_mem (fun _ => w 1) (E.point_mem (w 0))⟩

lemma straighten_unstraighten (w : EuclideanSpace ℝ (Fin 2)) :
    E.straighten (E.unstraighten w) = w := by
  have hu := E.point_mem (w 0)
  have hs := (E.scale_pos _ hu).ne'
  ext k; fin_cases k
  · simp [straighten, unstraighten, E.base_point]
  · simp only [straighten, unstraighten, pullback, planePoint_apply_zero, planePoint_apply_one,
      E.base_point, height_sigmoid (Ioo_subset_Ioc_self hu)]
    show _ = w 1
    simp only [planePoint, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring

lemma unstraighten_straighten {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ bandRegion R.a R.b R.lo R.hi) : E.unstraighten (E.straighten z) = z := by
  have hs := (E.scale_pos _ hz.1).ne'
  ext k; fin_cases k
  · simp [straighten, unstraighten, E.point_base _ hz.1]
  · show (E.unstraighten (E.straighten z)) 1 = z 1
    simp only [straighten, unstraighten, pullback, planePoint_apply_zero, planePoint_apply_one,
      E.point_base _ hz.1]
    conv_rhs => rw [← sigmoid_height (R := R) hz.2]
    congr 3
    field_simp
    ring

lemma contDiff_unstraighten : ContDiff ℝ ∞ E.unstraighten := by
  have hp : ∀ k : Fin 2, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => z k := fun k =>
    contDiff_euclidean.1 contDiff_id k
  have hpt := E.contDiff_point.comp (hp 0)
  have hm : MapsTo (fun z : EuclideanSpace ℝ (Fin 2) => E.point (z 0)) univ (Ioo R.a R.b) :=
    fun z _ => E.point_mem _
  have hlo := (R.contDiffOn_lo.mono Ioo_subset_Icc_self).comp hpt.contDiffOn hm
  have hhi := (R.contDiffOn_hi.mono Ioo_subset_Icc_self).comp hpt.contDiffOn hm
  have hb : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 2) => m (z 0) := E.contDiff.comp (hp 0)
  have harg := (((hp 1).add hb).contDiffOn.div
    (contDiffOn_const.mul (E.contDiffOn_scale.comp hpt.contDiffOn hm))
      fun z _ => (mul_pos two_pos (E.scale_pos _ (E.point_mem _))).ne').add
    ((R.contDiffOn_height_section E.isSection').comp hpt.contDiffOn hm)
  rw [← contDiffOn_univ]
  refine contDiffOn_planePoint hpt.contDiffOn ((hlo.add ((hhi.sub hlo).mul
    ((contDiff_sigmoid.of_le le_top).comp_contDiffOn harg))).congr fun z _ => ?_)
  simp [pullback, E.base_point, GraphRegion.width, Function.comp_def]

lemma contDiffOn_straighten : ContDiffOn ℝ ∞ E.straighten (bandRegion R.a R.b R.lo R.hi) := by
  have hp : ∀ k : Fin 2, ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 2) => z k)
      (bandRegion R.a R.b R.lo R.hi) := fun k => (contDiff_euclidean.1 contDiff_id k).contDiffOn
  have hm : MapsTo (fun z : EuclideanSpace ℝ (Fin 2) => z 0) (bandRegion R.a R.b R.lo R.hi)
      (Ioo R.a R.b) := fun z hz => hz.1
  have hb := E.contDiffOn_base.comp (hp 0) hm
  exact contDiffOn_planePoint hb (((contDiffOn_const.mul (E.contDiffOn_scale.comp (hp 0) hm)).mul
    (R.contDiffOn_height.sub ((R.contDiffOn_height_section E.isSection').comp (hp 0) hm))).sub
      (E.contDiff.comp_contDiffOn hb))

/-- The coordinates of the open region in which the two sections are the graphs of `m` and `-m`. -/
def coords : PlaneCoords S where
  toFun := E.straighten ∘ R.coords
  invFun := R.coords.invFun ∘ E.unstraighten
  source := R.carrier
  target := univ
  map_source' _ _ := trivial
  map_target' w _ := ⟨_, E.unstraighten_mem w, rfl⟩
  left_inv' := by
    rintro _ ⟨z, hz, rfl⟩
    show R.coords.invFun (E.unstraighten (E.straighten (R.coords (R.coords.invFun z)))) = _
    rw [show R.coords (R.coords.invFun z) = z from
      R.coords.right_inv (R.bandRegion_subset_target hz), E.unstraighten_straighten hz]
  right_inv' w _ := by
    show E.straighten (R.coords (R.coords.invFun (E.unstraighten w))) = w
    rw [show R.coords (R.coords.invFun (E.unstraighten w)) = E.unstraighten w from
      R.coords.right_inv (R.bandRegion_subset_target (E.unstraighten_mem w)),
      E.straighten_unstraighten]
  open_source := R.isOpen_carrier
  contMDiffOn_toFun := E.contDiffOn_straighten.contMDiffOn.comp
    (R.coords.contMDiffOn_toFun.mono fun _ hx => (R.carrier_eq ▸ hx :).1)
    fun _ hx => (R.carrier_eq ▸ hx :).2
  contMDiffOn_invFun := R.coords.contMDiffOn_invFun.comp
      E.contDiff_unstraighten.contDiffOn.contMDiffOn
    fun w _ => R.bandRegion_subset_target (E.unstraighten_mem w)

lemma coords_invFun_eq (w : EuclideanSpace ℝ (Fin 2)) :
    E.coords.invFun w = R.coords.invFun (E.unstraighten w) :=
  rfl

/-- The graph of a function pulls back to that of its section. -/
lemma image_graph (F : ℝ → ℝ) {T : Set ℝ} :
    E.coords.invFun '' {w | w 0 ∈ T ∧ w 1 = F (w 0)} =
      (fun u => R.coords.invFun (planePoint u (E.pullback F u))) ''
        {u ∈ Ioo R.a R.b | E.base u ∈ T} := by
  ext x
  constructor
  · rintro ⟨w, ⟨hT, hw⟩, rfl⟩
    refine ⟨E.point (w 0), ⟨E.point_mem _, by rwa [E.base_point]⟩, ?_⟩
    rw [E.coords_invFun_eq]
    simp [unstraighten, pullback, E.base_point, hw]
  · rintro ⟨u, ⟨hu, hT⟩, rfl⟩
    refine ⟨planePoint (E.base u) (F (E.base u)), ⟨by simpa using hT, by simp⟩, ?_⟩
    rw [E.coords_invFun_eq]
    simp [unstraighten, pullback, E.point_base u hu]

/-- The whole graph of a function pulls back to the graph of its section. -/
lemma image_graph_univ (F : ℝ → ℝ) :
    E.coords.invFun '' {w | w 1 = F (w 0)} = R.graph (E.pullback F) := by
  rw [show {w : EuclideanSpace ℝ (Fin 2) | w 1 = F (w 0)} = {w | w 0 ∈ univ ∧ w 1 = F (w 0)} by
    ext; simp, E.image_graph]
  exact congrArg _ (by ext; simp)

lemma graph_eq_image : R.graph g = E.coords.invFun '' {w | w 1 = m (w 0)} := by
  rw [E.image_graph_univ]
  exact image_congr fun u hu => by rw [E.pullback_of_eq hu rfl]

lemma graph_eq_image_neg : R.graph h = E.coords.invFun '' {w | w 1 = -m (w 0)} := by
  rw [E.image_graph_univ (fun x => -m x)]
  exact image_congr fun u hu => by rw [E.pullback_of_eq_neg hu rfl]

end Straightening

end Canon.MarkedSurface.GraphRegion

end
