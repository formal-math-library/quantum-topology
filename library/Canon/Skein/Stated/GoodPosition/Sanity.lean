import Canon.Lemmas.BranchedCover.HopfLink
import Canon.Skein.Stated.GoodPosition
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
import Canon.Models.SphereHomology
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

noncomputable section

open Set unitInterval Topology CombinatorialTriangulation
open scoped Manifold

namespace GoodPositionSanity

local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

/-- The point `(1/2, 1/4, 1/4)`, on the half-line from the centre to the vertex `v₀`. -/
def legPoint : stdSimplex ℝ (Fin 3) :=
  ⟨![1 / 2, 1 / 4, 1 / 4], fun i => by fin_cases i <;> norm_num,
    by simp [Fin.sum_univ_three]; norm_num⟩

/-- The point `(1/2, 1/2, 0)`, the midpoint of the side `0` from `v₀` to `v₁`. -/
def sideMidpoint : stdSimplex ℝ (Fin 3) :=
  ⟨![1 / 2, 1 / 2, 0], fun i => by fin_cases i <;> norm_num,
    by simp [Fin.sum_univ_three]; norm_num⟩

/-- The spine contains a point of the half-line from the centre to an ideal vertex. -/
theorem legPoint_mem_idealTriangleSpine : legPoint ∈ idealTriangleSpine := by
  refine ⟨fun j => ?_, 0, ?_, ?_⟩
  · fin_cases j <;> simp [legPoint]
  · simp [legPoint]
  · simp [legPoint]; norm_num

/-- The spine misses the midpoints of the sides (its legs run to the vertices, not the sides). -/
theorem sideMidpoint_not_mem_idealTriangleSpine : sideMidpoint ∉ idealTriangleSpine := by
  rintro ⟨-, i, h₁, h₂⟩
  fin_cases i <;> simp [sideMidpoint] at h₁ h₂
  norm_num at h₁ h₂

/-- The first coordinate of the point of the spine onto which `(a, b, c)` collapses: it lies on
the leg of the largest coordinate, and is the centre if two are largest. -/
def legCoord (a b c : ℝ) : ℝ :=
  1 / 3 + 2 / 3 * max 0 (a - max b c) - 1 / 3 * (max 0 (b - max c a) + max 0 (c - max a b))

theorem legCoord_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    0 ≤ legCoord a b c := by
  simp only [legCoord, max_def]; split_ifs <;> linarith

theorem legCoord_lt_one {a b c : ℝ} (ha : a < 1) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    legCoord a b c < 1 := by
  simp only [legCoord, max_def]; split_ifs <;> linarith

theorem legCoord_sum (a b c : ℝ) : legCoord a b c + legCoord b c a + legCoord c a b = 1 := by
  simp only [legCoord]; ring

theorem legCoord_of_eq {a b c : ℝ} (h : a + b + c = 1) (h₁ : b = c) (h₂ : c ≤ a) :
    legCoord a b c = a ∧ legCoord b c a = b ∧ legCoord c a b = c := by
  subst h₁
  refine ⟨?_, ?_, ?_⟩ <;> simp only [legCoord, max_def] <;> split_ifs <;> linarith

theorem legCoord_le {a b c : ℝ} (h₁ : b ≤ a) (h₂ : c ≤ a) :
    legCoord b c a = legCoord c a b ∧ legCoord c a b ≤ legCoord a b c := by
  constructor <;> simp only [legCoord, max_def] <;> split_ifs <;> linarith

theorem sum_from (x : stdSimplex ℝ (Fin 3)) (i : Fin 3) :
    x.1 i + x.1 (i + 1) + x.1 (i + 2) = 1 := by
  have h := x.2.2
  rw [Fin.sum_univ_three] at h
  fin_cases i <;> simp <;> linarith

/-- The homotopy that moves each point of the triangle along a segment to the spine. -/
def spineCollapse : C(I × stdSimplex ℝ (Fin 3), stdSimplex ℝ (Fin 3)) where
  toFun p := ⟨fun i => (1 - (p.1 : ℝ)) * p.2.1 i +
      p.1 * legCoord (p.2.1 i) (p.2.1 (i + 1)) (p.2.1 (i + 2)), fun i =>
    add_nonneg (mul_nonneg (sub_nonneg.2 p.1.2.2) (p.2.2.1 i))
      (mul_nonneg p.1.2.1 (legCoord_nonneg (p.2.2.1 _) (p.2.2.1 _) (p.2.2.1 _) (sum_from p.2 i))),
    by
      have h := legCoord_sum (p.2.1 0) (p.2.1 1) (p.2.1 2)
      have h' := sum_from p.2 0
      simp [Fin.sum_univ_three] at h' ⊢
      linear_combination (p.1 : ℝ) * h + (1 - (p.1 : ℝ)) * h'⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    unfold legCoord
    have (i : Fin 3) : Continuous fun p : I × stdSimplex ℝ (Fin 3) => p.2.1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    fun_prop

theorem spineCollapse_apply (t : I) (x : stdSimplex ℝ (Fin 3)) (i : Fin 3) :
    (spineCollapse (t, x)).1 i =
      (1 - (t : ℝ)) * x.1 i + t * legCoord (x.1 i) (x.1 (i + 1)) (x.1 (i + 2)) := rfl

/-- Only the vertices are moved to vertices. -/
theorem spineCollapse_mem_iff (t : I) (x : stdSimplex ℝ (Fin 3)) :
    spineCollapse (t, x) ∈ idealTriangle ↔ x ∈ idealTriangle := by
  refine forall_congr' fun i => not_congr ?_
  have hs := sum_from x i
  have h1 := x.2.1 (i + 1)
  have h2 := x.2.1 (i + 2)
  rw [spineCollapse_apply]
  constructor <;> intro h
  · by_contra hi
    have hlt : x.1 i < 1 := lt_of_le_of_ne (by linarith) hi
    have hc := legCoord_lt_one hlt h1 h2 hs
    rcases t.2.1.eq_or_lt with ht | ht
    · rw [← ht] at h; linarith
    · nlinarith [mul_lt_mul_of_pos_left hc ht, mul_le_mul_of_nonneg_left hlt.le
        (sub_nonneg.2 t.2.2)]
  · have h1' : x.1 (i + 1) = 0 := by linarith
    have h2' : x.1 (i + 2) = 0 := by linarith
    rw [h, h1', h2', (legCoord_of_eq (by norm_num) rfl zero_le_one).1]
    ring

/-- The ideal triangle collapses properly onto its spine: a proper homotopy of the triangle fixes
the spine and ends in it. -/
theorem exists_proper_collapse : ∃ H : C(I × idealTriangle, idealTriangle), IsProperMap H ∧
    ∀ x, H (0, x) = x ∧ (H (1, x)).1 ∈ idealTriangleSpine ∧
      (x.1 ∈ idealTriangleSpine → ∀ t, H (t, x) = x) := by
  have hrot : ∀ j : Fin 3, j + 1 + 1 = j + 2 ∧ j + 1 + 2 = j ∧ j + 2 + 1 = j ∧
      j + 2 + 2 = j + 1 := by decide
  refine ⟨⟨fun p => ⟨spineCollapse (p.1, p.2.1), (spineCollapse_mem_iff _ _).2 p.2.2⟩, by
    fun_prop⟩, ?_, fun x => ⟨?_, ⟨Subtype.prop _, ?_⟩, fun hx t => ?_⟩⟩
  · refine isProperMap_iff_isCompact_preimage.2 ⟨by fun_prop, fun K hK => ?_⟩
    rw [(IsInducing.id.prodMap IsInducing.subtypeVal).isCompact_iff]
    convert ((hK.image continuous_subtype_val).isClosed.preimage spineCollapse.continuous).isCompact
    ext ⟨t, x⟩
    constructor
    · rintro ⟨⟨t, x⟩, hx, rfl, rfl⟩
      exact ⟨_, hx, rfl⟩
    · rintro ⟨y, hy, h⟩
      exact ⟨(t, ⟨x, (spineCollapse_mem_iff t x).1 (h ▸ y.2)⟩),
        (congrArg (· ∈ K) (Subtype.ext h)).mp hy, rfl⟩
  · apply Subtype.ext; apply Subtype.ext; funext i
    simp [spineCollapse_apply]
  · obtain ⟨j, hj⟩ := Finite.exists_max x.1.1
    obtain ⟨h1, h2, h3, h4⟩ := hrot j
    refine ⟨j, ?_⟩
    simpa [spineCollapse_apply, h1, h2, h3, h4] using legCoord_le (hj (j + 1)) (hj (j + 2))
  · apply Subtype.ext; apply Subtype.ext; funext i
    obtain ⟨-, j, hx, hx'⟩ := hx
    obtain ⟨e, e1, e2⟩ := legCoord_of_eq (sum_from x.1 j) hx hx'
    obtain ⟨h1, h2, h3, h4⟩ := hrot j
    have hi : ∀ i j : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 2 := by decide
    obtain rfl | rfl | rfl := hi i j <;>
      simp only [ContinuousMap.coe_mk, spineCollapse_apply, h1, h2, h3, h4, e, e1, e2] <;> ring

/-- No proper map of the ideal triangle to itself has its values in the three segments from the
centre to the midpoints of the sides: they are compact. -/
theorem not_proper_onto_sides (r : C(idealTriangle, idealTriangle)) (hr : IsProperMap r) :
    ∃ x, ¬ ∃ i, (r x).1.1 (i + 1) = (r x).1.1 (i + 2) ∧ (r x).1.1 i ≤ (r x).1.1 (i + 2) := by
  by_contra! h
  have hc (j : Fin 3) : Continuous fun x : stdSimplex ℝ (Fin 3) => x.1 j :=
    (continuous_apply j).comp continuous_subtype_val
  have hA : IsClosed {x : stdSimplex ℝ (Fin 3) | ∃ i, x.1 (i + 1) = x.1 (i + 2) ∧
      x.1 i ≤ x.1 (i + 2)} := by
    simp only [ofPred_exists]
    exact isClosed_iUnion_of_finite fun i =>
      (isClosed_eq (hc _) (hc _)).inter (isClosed_le (hc _) (hc _))
  have hT : IsCompact idealTriangle := by
    rw [isCompact_iff_isCompact_univ]
    convert hr.isCompact_preimage (IsInducing.subtypeVal.isCompact_preimage' hA.isCompact ?_)
    · exact (eq_univ_of_forall h).symm
    · rintro x ⟨i, h1, h2⟩
      refine ⟨⟨x, fun j hj => ?_⟩, rfl⟩
      have hs := sum_from x i
      have := x.2.1 i
      have hi : ∀ j i : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide
      obtain rfl | rfl | rfl := hi j i <;> linarith
  have hu : idealTriangle = univ := IsClopen.eq_univ ⟨hT.isClosed, by
    simp only [idealTriangle, ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_ne_fun (hc j) continuous_const⟩
    ⟨legPoint, legPoint_mem_idealTriangleSpine.1⟩
  exact (hu ▸ mem_univ (⟨_, single_mem_stdSimplex ℝ 0⟩ : stdSimplex ℝ (Fin 3)) :
    (⟨_, single_mem_stdSimplex ℝ 0⟩ : stdSimplex ℝ (Fin 3)) ∈ idealTriangle) 0 (by simp)

variable {Δ : CombinatorialTriangulation} {F : Type*} [TopologicalSpace F]
  (R : Δ.SplitRealization F) (f : Δ.Face)

/-- The single ideal triangle with three boundary edges. -/
abbrev oneTriangleΔ : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Unit
  side _ i := i
  card_side e := by rw [Nat.card_eq_fintype_card]; revert e; decide

/-- The gluing of `λ̂` for one triangle: its side `i` to the side `0` of the bigon of `i`. -/
def oneTriangleGlue
    (x y : oneTriangleΔ.CutSurface ⊕ (Σ _ : oneTriangleΔ.Edge, Surface.idealBigon 1 (-1))) :
    Prop :=
  ∃ f i t p, ∃ q : Surface.idealBigon 1 (-1), x = .inl ⟨f, p⟩ ∧ p.1 = triangleEdge i t ∧
    y = .inr ⟨oneTriangleΔ.side f i, q⟩ ∧ (q : ℂ) = bigonSideArc 0 (σ t)

/-- The split ideal triangulation of one triangle and its three bigons, on the glued space. -/
def oneTriangleSplit : oneTriangleΔ.SplitRealization (Quot oneTriangleGlue) where
  slot _ _ := 0
  slot_injective _ _ _ _ hs _ := ⟨Subsingleton.elim _ _, hs⟩
  toFun := ⟨Quot.mk _, continuous_quot_mk⟩
  isQuotientMap := isQuotientMap_quot_mk
  apply_eq_iff _ _ := ⟨Quot.eqvGen_exact, Quot.eqvGen_sound⟩

/-- The parameter `t` of the point `bigonSideArc 0 (σ t)`, read off its real part. -/
def bigonParam (q : ℂ) : I :=
  ⟨Real.arccos (-q.re) / Real.pi, div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩

theorem bigonParam_bigonSideArc (t : I) : bigonParam (bigonSideArc 0 (σ t)) = t := by
  apply Subtype.ext
  have ht := t.2
  simp only [bigonParam, bigonSideArc, Fin.val_zero, Nat.cast_zero, add_zero, coe_symm_eq,
    Complex.exp_ofReal_mul_I_re, mul_sub, mul_one]
  rw [Real.cos_pi_sub, neg_neg, Real.arccos_cos (by nlinarith [Real.pi_pos, ht.1])
    (by nlinarith [Real.pi_pos, ht.2]), mul_div_cancel_left₀ _ Real.pi_ne_zero]

/-- The point of the triangle a point of the glued space comes from (junk off the triangles and
the glued sides of the bigons). -/
def trianglePoint : Quot oneTriangleGlue → Fin 3 → ℝ :=
  Quot.lift (Sum.elim (fun p => p.2.1.1) fun q => (triangleEdge q.1 (bigonParam q.2)).1) <| by
    rintro _ _ ⟨f, i, t, p, q, rfl, hp, rfl, hq⟩
    simp [hq, bigonParam_bigonSideArc, hp]

theorem oneTriangleSplit_injective {p p' : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}}
    (h : oneTriangleSplit.toFun (.inl ⟨(), p⟩) = oneTriangleSplit.toFun (.inl ⟨(), p'⟩)) :
    p = p' :=
  Subtype.ext (Subtype.ext (congrArg trianglePoint h))

/-- The point `((1-t)(1-y), y, t(1-y))` of the triangle, `y = (1 + 2u)/4`: for `u = ½` the level
arc `x₁ = ½` from the side `0` to the side `1`, thickened across it by `u`. -/
def cornerPoint (t u : I) : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ⟨⟨![(1 - t) * (1 - (1 + 2 * u) / 4), (1 + 2 * u) / 4, t * (1 - (1 + 2 * u) / 4)], by
    intro j; fin_cases j <;> simp <;> nlinarith [t.2.1, t.2.2, u.2.1, u.2.2], by
    simp [Fin.sum_univ_three]; ring⟩, by
    intro j; fin_cases j <;> simp <;> nlinarith [t.2.1, t.2.2, u.2.1, u.2.2]⟩

theorem continuous_cornerPoint : Continuous fun p : I × I => cornerPoint p.1 p.2 := by
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
  fin_cases j <;> simp <;> fun_prop

/-- The level arc `t ↦ ((1-t)/2, 1/2, t/2)`. -/
def levelArc : C(I, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) :=
  ⟨fun t => cornerPoint t ½,
    continuous_cornerPoint.comp (continuous_id.prodMk (continuous_const (y := ½)))⟩

/-- The elevations `∓½` of the two arcs. -/
def stackHeight (a : Fin 2) : Icc (-1 : ℝ) 1 :=
  ⟨((a : ℕ) : ℝ) - 1 / 2, by fin_cases a <;> norm_num, by fin_cases a <;> norm_num⟩

theorem cornerPoint_injective {t u t' u' : I} (h : cornerPoint t u = cornerPoint t' u') :
    t = t' ∧ u = u' := by
  have h1 := congrFun (congrArg (fun x => x.1.1) h) 1
  have h2 := congrFun (congrArg (fun x => x.1.1) h) 2
  simp [cornerPoint] at h1 h2
  have hu : (u : ℝ) = u' := by linarith
  rw [hu] at h2
  refine ⟨Subtype.ext ?_, Subtype.ext hu⟩
  have : (0 : ℝ) < 1 - (1 + 2 * (u' : ℝ)) / 4 := by nlinarith [u'.2.2]
  exact mul_right_cancel₀ this.ne' h2

theorem levelArc_apply (t : I) (j : Fin 3) :
    (levelArc t).1.1 j = ![(1 - (t : ℝ)) / 2, 1 / 2, (t : ℝ) / 2] j := by
  fin_cases j <;> simp [levelArc, cornerPoint] <;> ring

theorem stackHeight_injective : Function.Injective stackHeight := by
  intro a b h
  have := congrArg Subtype.val h
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num [stackHeight] at this

/-- The map `u ↦ c u` of `I`. -/
def scaleI (c : I) : C(I, I) :=
  ⟨fun u => ⟨c * u, unitInterval.mul_mem c.2 u.2⟩,
    (continuous_const.mul continuous_subtype_val).subtype_mk _⟩

/-- The parameter `τ = (t - ½)/4 ∈ [-1/8, 1/8]` of the cubic arc. -/
def cubicTau (t : I) : ℝ := ((t : ℝ) - 1 / 2) / 4

theorem cubicTau_bounds (t : I) : -1 / 8 ≤ cubicTau t ∧ cubicTau t ≤ 1 / 8 ∧
    -1 / 64 ≤ cubicTau t ^ 3 ∧ cubicTau t ^ 3 ≤ 1 / 64 := by
  have h1 : -1 / 8 ≤ cubicTau t := by unfold cubicTau; linarith [t.2.1]
  have h2 : cubicTau t ≤ 1 / 8 := by unfold cubicTau; linarith [t.2.2]
  have h3 : cubicTau t ^ 2 ≤ 1 / 64 := by nlinarith
  refine ⟨h1, h2, ?_, ?_⟩ <;> nlinarith [sq_nonneg (cubicTau t)]

/-- The point `(½ + τ, (½ - τ + τ³ + w)/2, (½ - τ - τ³ - w)/2)` of the triangle, `w = (u - ½)/8`:
for `u = ½` the cubic `x₀ = ½ + τ, x₁ - x₂ = τ³`, tangent at `(½, ¼, ¼)` to the leg
`x₁ = x₂ ≤ x₀` of the spine, thickened across it by `u`. -/
def cubicPoint (t u : I) : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ⟨⟨![1 / 2 + cubicTau t, (1 / 2 - cubicTau t + cubicTau t ^ 3 + ((u : ℝ) - 1 / 2) / 8) / 2,
    (1 / 2 - cubicTau t - cubicTau t ^ 3 - ((u : ℝ) - 1 / 2) / 8) / 2], by
    have := cubicTau_bounds t
    intro j; fin_cases j <;> simp <;> nlinarith [u.2.1, u.2.2], by
    simp [Fin.sum_univ_three]; ring⟩, by
    have := cubicTau_bounds t
    intro j; fin_cases j <;> simp <;> nlinarith [u.2.1, u.2.2]⟩

theorem cubicPoint_apply (t u : I) (j : Fin 3) : (cubicPoint t u).1.1 j =
    ![1 / 2 + cubicTau t, (1 / 2 - cubicTau t + cubicTau t ^ 3 + ((u : ℝ) - 1 / 2) / 8) / 2,
      (1 / 2 - cubicTau t - cubicTau t ^ 3 - ((u : ℝ) - 1 / 2) / 8) / 2] j := rfl

theorem continuous_cubicPoint : Continuous fun p : I × I => cubicPoint p.1 p.2 := by
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
  fin_cases j <;> simp [cubicTau] <;> fun_prop

theorem cubicPoint_injective {t u t' u' : I} (h : cubicPoint t u = cubicPoint t' u') :
    t = t' ∧ u = u' := by
  have h0 := congrFun (congrArg (fun x => x.1.1) h) 0
  have h1 := congrFun (congrArg (fun x => x.1.1) h) 1
  have h2 := congrFun (congrArg (fun x => x.1.1) h) 2
  simp only [cubicPoint_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  have ht : (t : ℝ) = t' := by unfold cubicTau at h0; linarith
  have hτ : cubicTau t = cubicTau t' := by unfold cubicTau; rw [ht]
  rw [hτ] at h1
  exact ⟨Subtype.ext ht, Subtype.ext (by linarith)⟩

/-- The elevation `0`. -/
def zeroElev : Icc (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩

/-- The cubic meets the spine only at `t = ½`, the point `(½, ¼, ¼)` of the leg towards `v₀`. -/
theorem eq_half_of_cubicPoint_mem_spine {t : I} (h : (cubicPoint t ½).1 ∈ idealTriangleSpine) :
    t = ½ := by
  obtain ⟨-, i, h₁, h₂⟩ := h
  have hb := cubicTau_bounds t
  fin_cases i <;> simp [cubicPoint_apply] at h₁ h₂
  · have h3 : cubicTau t ^ 3 = 0 := by linarith
    have : cubicTau t = 0 := pow_eq_zero_iff (by norm_num) |>.1 h3
    exact Subtype.ext (by unfold cubicTau at this; simp; linarith)
  · nlinarith
  · nlinarith

theorem cubicPoint_half_mem_spine : (cubicPoint ½ ½).1 ∈ idealTriangleSpine := by
  refine ⟨(cubicPoint _ _).2, 0, ?_, ?_⟩ <;> simp [cubicPoint_apply, cubicTau]

theorem cubicTau_pos {t : I} (h : (1 / 2 : ℝ) < t) : 0 < cubicTau t := by
  unfold cubicTau; linarith

theorem cubicTau_neg {t : I} (h : (t : ℝ) < 1 / 2) : cubicTau t < 0 := by
  unfold cubicTau; linarith

/-- The parameters `½ ± 1/(4(n+1))`, tending to `½`. -/
def nearHalf (b : Bool) (n : ℕ) : I :=
  ⟨1 / 2 + (bif b then 1 else -1) * (((n : ℝ) + 1)⁻¹ / 4), by
    have : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    have : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    cases b <;> simp <;> linarith, by
    have : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    have : 0 ≤ ((n : ℝ) + 1)⁻¹ := by positivity
    cases b <;> simp <;> linarith⟩

theorem tendsto_nearHalf (b : Bool) : Filter.Tendsto (nearHalf b) Filter.atTop (𝓝 ½) := by
  refine tendsto_subtype_rng.2 ?_
  have := ((tendsto_one_div_add_atTop_nhds_zero_nat).div_const 4).const_mul
    (bif b then (1 : ℝ) else -1)
  simpa [nearHalf] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add this

/-- The level arc `levelArc` through `(¼, ½, ¼)` at `s = 0`, reparametrised by `s ↦ ½ + s`, has
velocity `(-½, 0, ½)` there. -/
theorem hasDerivAt_levelArc_half :
    HasDerivAt (fun s : ℝ => (levelArc (projIcc 0 1 zero_le_one (1 / 2 + s))).1.1)
      ![-1 / 2, 0, 1 / 2] 0 := by
  have hev : (fun s : ℝ => (levelArc (projIcc 0 1 zero_le_one (1 / 2 + s))).1.1) =ᶠ[𝓝 0]
      fun s => ![(1 - (1 / 2 + s)) / 2, 1 / 2, (1 / 2 + s) / 2] := by
    filter_upwards [Ioo_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs
    funext j
    rw [levelArc_apply, projIcc_of_mem _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  refine HasDerivAt.congr_of_eventuallyEq (hasDerivAt_pi.2 fun j => ?_) hev
  fin_cases j
  · show HasDerivAt (fun s : ℝ => (1 - (1 / 2 + s)) / 2) (-1 / 2) 0
    exact ((((hasDerivAt_id (0 : ℝ)).const_add (1 / 2)).const_sub 1).div_const 2).congr_deriv
      (by norm_num)
  · show HasDerivAt (fun _ : ℝ => (1 / 2 : ℝ)) 0 0
    exact hasDerivAt_const _ _
  · show HasDerivAt (fun s : ℝ => (1 / 2 + s) / 2) (1 / 2) 0
    exact (((hasDerivAt_id (0 : ℝ)).const_add (1 / 2)).div_const 2).congr_deriv (by norm_num)

/-- `levelArc` meets the spine only at `t = ½`, the point `(¼, ½, ¼)` of the leg towards `v₁`. -/
theorem eq_half_of_levelArc_mem_spine {t : I} (h : (levelArc t).1 ∈ idealTriangleSpine) :
    t = ½ := by
  obtain ⟨-, i, h₁, h₂⟩ := h
  have ht := t.2
  fin_cases i <;> simp [levelArc_apply] at h₁ h₂
  · linarith
  · exact Subtype.ext (by simp; linarith)
  · linarith

/-- The point `(1, 0, 0, 0)` of `S³`. -/
def basePoint : 𝕊³ := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The double cover branched along the empty link is a genuine two-sheeted cover: its projection
is not injective. -/
theorem DoubleBranchedCover.not_injective_empty (D : DoubleBranchedCover (∅ : Set 𝕊³)) :
    ¬ Function.Injective D.proj := by
  intro hinj
  obtain ⟨a, b, hab, hs⟩ := Set.ncard_eq_two.mp (D.ncard_fiber basePoint (Set.notMem_empty _))
  have ha : a ∈ D.proj ⁻¹' {basePoint} := by rw [hs]; exact Or.inl rfl
  have hb : b ∈ D.proj ⁻¹' {basePoint} := by rw [hs]; exact Or.inr rfl
  exact hab (hinj (ha.trans hb.symm))

/-- Branched along the empty link, `M_{2,∅} → S³` is an (unbranched) covering map. -/
theorem DoubleBranchedCover.isCoveringMap_empty (D : DoubleBranchedCover (∅ : Set 𝕊³)) :
    IsCoveringMap D.proj :=
  isCoveringMap_iff_isCoveringMapOn_univ.mpr
    (by simpa using D.isBranchedCoveringOverLink.isCoveringMapOn)

/-- The cover branches: over a set `L` with points on it and off it, `M_{2,L} → S³` is not a
covering map (the fibres of a covering of the connected `S³` all have one cardinality, but there
is one point over each point of `L` and two over each point off it). -/
theorem DoubleBranchedCover.not_isCoveringMap {L : Set 𝕊³} (D : DoubleBranchedCover L)
    (hL : L.Nonempty) (hLc : Lᶜ.Nonempty) : ¬ IsCoveringMap D.proj := by
  intro hf
  have hloc : IsLocallyConstant fun x : 𝕊³ => (D.proj ⁻¹' {x}).ncard := by
    refine (IsLocallyConstant.iff_exists_open _).2 fun x => ?_
    obtain ⟨hd, U, hxU, hU, hfU, H, hH⟩ := hf x
    refine ⟨U, hU, hxU, fun x' hx' => ?_⟩
    have h' : IsEvenlyCovered D.proj x' (D.proj ⁻¹' {x}) := ⟨hd, U, hx', hU, hfU, H, hH⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr h'.fiberHomeomorph.toEquiv).symm
  have : PreconnectedSpace 𝕊³ := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]; norm_num) 0 1)
  obtain ⟨a, ha⟩ := hL
  obtain ⟨b, hb⟩ := hLc
  have h1 : (D.proj ⁻¹' {a}).ncard = 1 := by
    obtain ⟨y, hy, hu⟩ := D.existsUnique a ha
    exact Set.ncard_eq_one.2 ⟨y, Set.ext fun z => ⟨fun hz => hu z hz, fun hz => hz ▸ hy⟩⟩
  have h2 := D.ncard_fiber b hb
  have := hloc.apply_eq_of_preconnectedSpace a b
  simp only [h1, h2] at this
  omega

/-- `S³` is a manifold, so locally connected. -/
instance : LocallyConnectedSpace 𝕊³ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  exact ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) 𝕊³

/-- Degenerate: `M_{2,∅} = S³ ⊔ S³`, the trivial double cover `S³ × Bool → S³` of the empty link. -/
def trivialDoubleCover : DoubleBranchedCover (∅ : Set 𝕊³) where
  carrier := 𝕊³ × Bool
  proj := Prod.fst
  isBranchedCoveringOverLink :=
    BranchedCover.isBranchedCoveringOverLink_of_finite BranchedCover.isClassicalLink_empty
      continuous_fst Prod.fst_surjective
      (fun y => by rw [← prod_univ]; exact (finite_singleton y).prod finite_univ)
      (fun x _ => IsEvenlyCovered.to_isEvenlyCovered_preimage
        ⟨inferInstance, univ, mem_univ _, isOpen_univ, isOpen_univ,
          (Homeomorph.Set.univ _).trans ((Homeomorph.Set.univ _).symm.prodCongr (.refl Bool)),
          fun _ => rfl⟩)
      fun _ hy => hy.elim
  ncard_fiber x _ := Set.ncard_eq_two.mpr ⟨(x, false), (x, true), by simp, by
    ext ⟨y, b⟩; cases b <;> simp [eq_comm]⟩
  existsUnique x hx := hx.elim

/-- The flat band `(t, s) ↦ t + s i` in the plane. -/
def flatBand (p : I × I) : ℂ := ((p.1 : ℝ) : ℂ) + ((p.2 : ℝ) : ℂ) * Complex.I

/-- The band `(t, s) ↦ t + (s - ½)(1 - 2t) i`, whose cross-section turns over at `t = ½`. -/
def twistedBand (p : I × I) : ℂ :=
  ((p.1 : ℝ) : ℂ) + (((p.2 : ℝ) - 1 / 2) * (1 - 2 * (p.1 : ℝ)) : ℝ) * Complex.I

/-- A band lying flat in the blackboard has no half twists. -/
theorem halfTwistSet_flatBand : halfTwistSet flatBand id = ∅ := by
  refine eq_empty_of_forall_notMem fun t ht => ht fun s s' h => ?_
  have := congrArg Complex.im h
  simp [flatBand] at this
  exact Subtype.ext this

/-- A band turning over at `t = ½` has a half twist there. -/
theorem half_mem_halfTwistSet_twistedBand :
    (⟨1 / 2, by norm_num, by norm_num⟩ : I) ∈ halfTwistSet twistedBand id := by
  intro hinj
  have h := @hinj 0 1 (by simp [twistedBand])
  exact zero_ne_one h

/-- The empty link pattern in `ℂ × ℝ`. -/
def emptyPattern : LinkPattern 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) where
  circles := Empty
  arcs := Empty
  endpoint e := e.1.elim
  endpoint_injective e := e.1.elim
  endpoint_mem e := e.1.elim

instance : IsEmpty emptyPattern.Source := by
  unfold LinkPattern.Source emptyPattern; infer_instance

/-- The empty link in `ℂ × ℝ`. -/
def emptyLink : emptyPattern.Link where
  toFun := ContinuousMap.const _ 0
  toFun_boundaryPoint e := e.1.elim
  mem_interior x := isEmptyElim x
  tame := ⟨ContinuousMap.const _ 0, fun x => isEmptyElim x.1, fun x => isEmptyElim x,
    fun e => e.1.elim⟩

/-- The empty clasper of the empty link in `ℂ × ℝ`. -/
def emptyClasper : Clasper emptyLink where
  Constituent := Empty
  kind := Empty.elim
  Edge := Empty
  target x := Empty.elim x.1
  piece c := Empty.elim c
  piece_tame c := Empty.elim c
  band e := Empty.elim e
  piece_injective x := Empty.elim x.1
  band_injective x := Empty.elim x.1
  end_mem e := Empty.elim e
  band_meets e := Empty.elim e
  mem_interior := ⟨fun c => Empty.elim c, fun e => Empty.elim e⟩
  disjoint_link := ⟨fun c => Empty.elim c, fun e => Empty.elim e⟩
  diskLeaf_meets c := Empty.elim c
  card_ends c := Empty.elim c
  output c := Empty.elim c.1
  target_output c := Empty.elim c.1

/-- Degenerate: the empty clasper is drawn with the blackboard framing. -/
theorem isBlackboard_emptyClasper : emptyClasper.IsBlackboard :=
  ⟨fun c => Empty.elim c, fun e => Empty.elim e⟩

/-- Non-instance: a clasper with an edge seen edge-on (every cross-section of its band projects to
one point of the plane) is not drawn with the blackboard framing. -/
theorem not_isBlackboard_of_edgeOn {P : LinkPattern 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)} {γ : P.Link}
    (G : Clasper γ) (e : G.Edge) (he : ∀ t s, ((G.band e).toFun (t, s)).1 =
      ((G.band e).toFun (t, 0)).1) : ¬ G.IsBlackboard := by
  intro hG
  have huniv : halfTwistSet (G.band e).toFun Prod.fst = univ :=
    eq_univ_of_forall fun t hinj => zero_ne_one (hinj ((he t 0).trans (he t 1).symm))
  have : Infinite I := Set.infinite_coe_iff.mpr (Set.Icc_infinite zero_lt_one)
  exact Set.infinite_univ ((hG.2 e).1.subset huniv.ge)

/-- Decorating the legs of half-edges by `y` is injective. -/
theorem halfEdge_decorate_injective {X : TangleSkeleton} {Y : Type*} (y : Y) :
    Function.Injective (JacobiDiagram.HalfEdge.decorate (X := X) y) := by
  rintro (⟨v, k⟩ | ⟨⟨⟩, n⟩ | ⟨j, t⟩) (⟨v', k'⟩ | ⟨⟨⟩, n'⟩ | ⟨j', t'⟩) h <;>
    simp_all [JacobiDiagram.HalfEdge.decorate]

/-- The edges of `D_y` are those of `D`. -/
theorem decorate_pair {X : TangleSkeleton} {Y : Type*} (y : Y) (D : JacobiDiagram X Unit)
    (a : JacobiDiagram.HalfEdge X Unit) :
    (D.decorate y).pair (JacobiDiagram.HalfEdge.decorate y a) =
      JacobiDiagram.HalfEdge.decorate y (D.pair a) :=
  (halfEdge_decorate_injective y).extend_apply _ _ _

open JacobiDiagram in
/-- The strut of `B`: one edge joining the legs `0` and `1` (CDM's degree-`1` open diagram). -/
def strut : JacobiDiagram (.twist 0) Unit where
  ends := {.leg () 0, .leg () 1}
  pair := Equiv.swap (.leg () 0) (.leg () 1)
  pair_pair _ := Equiv.swap_apply_self _ _ _
  pair_eq_self e := by
    rw [Equiv.swap_apply_eq_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      rw [Equiv.swap_apply_def] at h
      split_ifs at h with h1 h2 <;> simp_all
    · intro h
      rw [Equiv.swap_apply_of_ne_of_ne (by tauto) (by tauto)]
  inner_mem _ _ _ h := by simp at h

/-- Decorating a diagram by different labels gives different diagrams: the strut decorated by
`false` is not the strut decorated by `true`. -/
theorem strut_decorate_ne : strut.decorate false ≠ strut.decorate true := by
  intro h
  have h1 : JacobiDiagram.HalfEdge.leg false 0 ∈ (strut.decorate false).ends :=
    Finset.mem_map_of_mem ⟨_, halfEdge_decorate_injective false⟩
      (show JacobiDiagram.HalfEdge.leg () 0 ∈ strut.ends by simp [strut])
  rw [h] at h1
  obtain ⟨a, -, ha⟩ := Finset.mem_map.1 h1
  change JacobiDiagram.HalfEdge.decorate true a = _ at ha
  rcases a with ⟨v, k⟩ | ⟨⟨⟩, n⟩ | ⟨j, t⟩ <;> simp [JacobiDiagram.HalfEdge.decorate] at ha

/-- `D ↦ D_y` maps `B` to `B`: it keeps every component's leg, so a diagram whose every component
has a leg (CDM Definition 5.6.1) decorates to one. -/
theorem isBoundaryConnected_decorate {Y : Type*} (y : Y) {D : JacobiDiagram (.twist 0) Unit}
    (hD : D.IsBoundaryConnected) : (D.decorate y).IsBoundaryConnected := by
  intro e he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 he
  obtain ⟨a', ha', hp⟩ := hD a ha
  refine ⟨JacobiDiagram.HalfEdge.decorate y a', by
    rcases a' with ⟨v, k⟩ | ⟨⟨⟩, n⟩ | ⟨j, t⟩ <;> simp_all [JacobiDiagram.HalfEdge.decorate,
      JacobiDiagram.HalfEdge.isInner], ?_⟩
  refine hp.lift (JacobiDiagram.HalfEdge.decorate y) fun b c hbc => ?_
  rcases hbc with rfl | ⟨v, k, k', rfl, rfl⟩
  · exact .inl (decorate_pair y D b).symm
  · exact .inr ⟨v, k, k', rfl, rfl⟩

/-- On `B`, `D_y` is induced by the decoration of diagrams. -/
theorem decorate_mk {Y : Type*} (y : Y) (D : JacobiDiagram (.twist 0) Unit) :
    JacobiSpace.decorate ℤ y (Submodule.Quotient.mk (.single D 1)) =
      Submodule.Quotient.mk (.single (D.decorate y) 1) := by
  simp [JacobiSpace.decorate, Finsupp.mapDomain_single]

namespace SwapMovePrep

/-- The space `F × [-1,1]` over the one-triangle split ideal triangulation. -/
abbrev M : Type := Quot oneTriangleGlue × Icc (-1 : ℝ) 1

/-- The level `x₁ = (1 + 4a + u)/8` of the arc `a`, thickened across it by `u`. -/
def lvl (a : Fin 2) (u : I) : ℝ := (1 + 4 * ((a : ℕ) : ℝ) + u) / 8

/-- `h ↦ q + (1 - q) h⁺ + (1 + q) h⁻`: for `|q| < 1` the piecewise linear homeomorphism of
`[-1,1]` fixing `±1` and sending `0` to `q`. -/
def shift (q h : ℝ) : ℝ := q + (1 - q) * max h 0 + (1 + q) * min h 0

/-- The inverse of `shift q`. -/
def unshift (q h : ℝ) : ℝ := max (h - q) 0 / (1 - q) + min (h - q) 0 / (1 + q)

/-- The elevations `∓¼`. -/
def baseH (a : Fin 2) : ℝ := (((a : ℕ) : ℝ) - 1 / 2) / 2

/-- The elevation `baseH a` in `[-1,1]`. -/
def hgt (a : Fin 2) : Icc (-1 : ℝ) 1 :=
  ⟨baseH a, by fin_cases a <;> norm_num [baseH], by fin_cases a <;> norm_num [baseH]⟩

theorem lvl_bounds (a : Fin 2) (u : I) : 1 / 8 ≤ lvl a u ∧ lvl a u ≤ 3 / 4 := by
  have := u.2
  fin_cases a <;> simp [lvl] <;> constructor <;> linarith [this.1, this.2]

theorem hgt_injective : Function.Injective hgt := by
  intro a b h
  have := congrArg Subtype.val h
  fin_cases a <;> fin_cases b <;> first | rfl | norm_num [hgt, baseH] at this

theorem shift_of_nonneg {q h : ℝ} (hh : 0 ≤ h) : shift q h = q + (1 - q) * h := by
  simp [shift, max_eq_left hh, min_eq_right hh]

theorem shift_of_nonpos {q h : ℝ} (hh : h ≤ 0) : shift q h = q + (1 + q) * h := by
  simp [shift, max_eq_right hh, min_eq_left hh]

theorem unshift_of_le {q h : ℝ} (hh : q ≤ h) : unshift q h = (h - q) / (1 - q) := by
  simp [unshift, max_eq_left (sub_nonneg.2 hh), min_eq_right (sub_nonneg.2 hh)]

theorem unshift_of_ge {q h : ℝ} (hh : h ≤ q) : unshift q h = (h - q) / (1 + q) := by
  simp [unshift, max_eq_right (sub_nonpos.2 hh), min_eq_left (sub_nonpos.2 hh)]

theorem shift_zero (h : ℝ) : shift 0 h = h := by
  have := min_add_max h 0
  simp only [shift]; linarith

theorem unshift_shift {q : ℝ} (hq : |q| < 1) (h : ℝ) : unshift q (shift q h) = h := by
  obtain ⟨hq1, hq2⟩ := abs_lt.1 hq
  rcases le_total 0 h with hh | hh
  · rw [shift_of_nonneg hh, unshift_of_le (by nlinarith), add_sub_cancel_left,
      mul_div_cancel_left₀ _ (by linarith : (0 : ℝ) < 1 - q).ne']
  · rw [shift_of_nonpos hh, unshift_of_ge (by nlinarith), add_sub_cancel_left,
      mul_div_cancel_left₀ _ (by linarith : (0 : ℝ) < 1 + q).ne']

theorem shift_unshift {q : ℝ} (hq : |q| < 1) (h : ℝ) : shift q (unshift q h) = h := by
  obtain ⟨hq1, hq2⟩ := abs_lt.1 hq
  have h1 : (0 : ℝ) < 1 - q := by linarith
  have h2 : (0 : ℝ) < 1 + q := by linarith
  rcases le_total q h with hh | hh
  · rw [unshift_of_le hh, shift_of_nonneg (div_nonneg (by linarith) h1.le),
      mul_div_cancel₀ _ h1.ne']
    ring
  · rw [unshift_of_ge hh, shift_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le),
      mul_div_cancel₀ _ h2.ne']
    ring

theorem shift_mem {q h : ℝ} (hq : |q| < 1) (hh : h ∈ Icc (-1 : ℝ) 1) :
    shift q h ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨hq1, hq2⟩ := abs_lt.1 hq
  obtain ⟨hh1, hh2⟩ := hh
  rcases le_total 0 h with h0 | h0
  · rw [shift_of_nonneg h0]; constructor <;> nlinarith
  · rw [shift_of_nonpos h0]; constructor <;> nlinarith

theorem unshift_mem {q h : ℝ} (hq : |q| < 1) (hh : h ∈ Icc (-1 : ℝ) 1) :
    unshift q h ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨hq1, hq2⟩ := abs_lt.1 hq
  obtain ⟨hh1, hh2⟩ := hh
  have h1 : (0 : ℝ) < 1 - q := by linarith
  have h2 : (0 : ℝ) < 1 + q := by linarith
  rcases le_total q h with h0 | h0
  · rw [unshift_of_le h0]
    exact ⟨by linarith [div_nonneg (by linarith : (0 : ℝ) ≤ h - q) h1.le],
      (div_le_one h1).2 (by linarith)⟩
  · rw [unshift_of_ge h0]
    exact ⟨(le_div_iff₀ h2).2 (by linarith),
      by linarith [div_nonpos_of_nonpos_of_nonneg (by linarith : h - q ≤ 0) h2.le]⟩

theorem shift_strictMono {q : ℝ} (hq : |q| < 1) : StrictMono (shift q) := by
  obtain ⟨hq1, hq2⟩ := abs_lt.1 hq
  intro a b hab
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [shift_of_nonneg ha, shift_of_nonneg hb]; nlinarith
  · linarith
  · rw [shift_of_nonpos ha, shift_of_nonneg hb]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · nlinarith
    · nlinarith
  · rw [shift_of_nonpos ha, shift_of_nonpos hb]; nlinarith

/-- The point `((1-t)(1-y), y, t(1-y))`, `y = lvl a u`, of the ideal triangle. -/
def arcPoint (a : Fin 2) (t u : I) : {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1} :=
  ⟨⟨![(1 - t) * (1 - lvl a u), lvl a u, t * (1 - lvl a u)], by
    have := lvl_bounds a u
    intro j; fin_cases j <;> simp <;> nlinarith [t.2.1, t.2.2], by
    simp [Fin.sum_univ_three]; ring⟩, by
    have := lvl_bounds a u
    intro j h; fin_cases j <;> simp at h <;> nlinarith [t.2.1, t.2.2]⟩

theorem arcPoint_val (a : Fin 2) (t u : I) :
    (arcPoint a t u).1.1 = ![(1 - t) * (1 - lvl a u), lvl a u, t * (1 - lvl a u)] := rfl

theorem continuous_arcPoint (a : Fin 2) : Continuous fun p : I × I => arcPoint a p.1 p.2 := by
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
  fin_cases j <;> simp [lvl] <;> fun_prop

theorem arcPoint_injective {a a' : Fin 2} {t u t' u' : I}
    (h : arcPoint a t u = arcPoint a' t' u') : a = a' ∧ t = t' ∧ u = u' := by
  have h1 : lvl a u = lvl a' u' := congrFun (congrArg (fun x => x.1.1) h) 1
  have h2 : (t : ℝ) * (1 - lvl a u) = t' * (1 - lvl a' u') :=
    congrFun (congrArg (fun x => x.1.1) h) 2
  have hu := u.2; have hu' := u'.2
  obtain rfl : a = a' := by
    fin_cases a <;> fin_cases a' <;> simp [lvl] at h1 ⊢ <;> linarith [hu.1, hu.2, hu'.1, hu'.2]
  have hu : (u : ℝ) = u' := by simp only [lvl] at h1; linarith
  have hl : lvl a u = lvl a u' := by simp only [lvl, hu]
  rw [hl] at h2
  refine ⟨rfl, Subtype.ext ?_, Subtype.ext hu⟩
  have : (0 : ℝ) < 1 - lvl a u' := by linarith [(lvl_bounds a u').2]
  exact mul_right_cancel₀ this.ne' h2

/-- The level arc `a`, `t ↦ arcPoint a t ½`, from the side `0` to the side `1`. -/
def lvlArc (a : Fin 2) : C(I, {x : stdSimplex ℝ (Fin 3) // ∀ j, x.1 j ≠ 1}) :=
  ⟨fun t => arcPoint a t ½,
    (continuous_arcPoint a).comp (continuous_id.prodMk (continuous_const (y := ½)))⟩

/-- The point of the surface on the level arc `a` at the parameter `t`. -/
def P (a : Fin 2) (t : I) : Quot oneTriangleGlue :=
  oneTriangleSplit.toFun (.inl ⟨(), lvlArc a t⟩)

theorem continuous_trianglePoint : Continuous trianglePoint := by
  refine continuous_quot_lift _ (continuous_sum_dom.2 ⟨?_, ?_⟩)
  · exact continuous_sigma fun _ => continuous_subtype_val.comp continuous_subtype_val
  · refine continuous_sigma fun i => ?_
    have hb : Continuous fun q : Surface.idealBigon 1 (-1) => bigonParam q :=
      Continuous.subtype_mk ((Real.continuous_arccos.comp
        (Complex.continuous_re.comp continuous_subtype_val).neg).div_const _) _
    exact continuous_subtype_val.comp ((triangleEdge i).continuous.comp hb)

/-- `q = ⅔` over the level `x₁ = 3/16`, `q = -⅔` over `x₁ = 11/16`, clamped to `[-⅔, ⅔]`. -/
def qfun (x : Quot oneTriangleGlue) : ℝ :=
  max (-(2 / 3)) (min (2 / 3) (7 / 6 - 8 / 3 * trianglePoint x 1))

theorem continuous_qfun : Continuous qfun :=
  continuous_const.max (continuous_const.min (continuous_const.sub (continuous_const.mul
    ((continuous_apply 1).comp continuous_trianglePoint))))

theorem abs_mul_qfun_lt (τ : I) (x : Quot oneTriangleGlue) : |(τ : ℝ) * qfun x| < 1 := by
  have hq : |qfun x| ≤ 2 / 3 :=
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  rw [abs_mul, abs_of_nonneg τ.2.1]
  calc (τ : ℝ) * |qfun x| ≤ 1 * (2 / 3) := mul_le_mul τ.2.2 hq (abs_nonneg _) zero_le_one
    _ < 1 := by norm_num

theorem qfun_P (a : Fin 2) (t : I) : qfun (P a t) = 2 / 3 - 4 / 3 * ((a : ℕ) : ℝ) := by
  have : trianglePoint (P a t) 1 = lvl a ½ := rfl
  rw [qfun, this]
  fin_cases a <;> norm_num [lvl]

/-- The isotopy `(τ, x, h) ↦ (x, shift (τ q(x)) h)`. -/
def vshiftFun (p : I × M) : M :=
  (p.2.1, ⟨shift (p.1 * qfun p.2.1) p.2.2, shift_mem (abs_mul_qfun_lt p.1 p.2.1) p.2.2.2⟩)

theorem continuous_vshiftFun : Continuous vshiftFun := by
  refine (continuous_fst.comp continuous_snd).prodMk (Continuous.subtype_mk ?_ _)
  simp only [shift]
  have hq : Continuous fun p : I × M => (p.1 : ℝ) * qfun p.2.1 :=
    (continuous_subtype_val.comp continuous_fst).mul
      (continuous_qfun.comp (continuous_fst.comp continuous_snd))
  have hh : Continuous fun p : I × M => (p.2.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact (hq.add ((continuous_const.sub hq).mul (hh.max continuous_const))).add
    ((continuous_const.add hq).mul (hh.min continuous_const))

theorem vshiftFun_zero (x : M) : vshiftFun (0, x) = x :=
  Prod.ext rfl (Subtype.ext (by simp [vshiftFun, shift_zero]))

/-- The isotopy at the time `τ`, a homeomorphism of `F × [-1,1]`. -/
def vshift (τ : I) : M ≃ₜ M where
  toFun x := vshiftFun (τ, x)
  invFun x := (x.1, ⟨unshift (τ * qfun x.1) x.2, unshift_mem (abs_mul_qfun_lt τ x.1) x.2.2⟩)
  left_inv x := Prod.ext rfl (Subtype.ext (unshift_shift (abs_mul_qfun_lt τ x.1) _))
  right_inv x := Prod.ext rfl (Subtype.ext (shift_unshift (abs_mul_qfun_lt τ x.1) _))
  continuous_toFun := continuous_vshiftFun.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := by
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    simp only [unshift]
    have hq : Continuous fun x : M => (τ : ℝ) * qfun x.1 :=
      continuous_const.mul (continuous_qfun.comp continuous_fst)
    have hh : Continuous fun x : M => (x.2 : ℝ) := continuous_subtype_val.comp continuous_snd
    refine (((hh.sub hq).max continuous_const).div (continuous_const.sub hq) fun x => ?_).add
      (((hh.sub hq).min continuous_const).div (continuous_const.add hq) fun x => ?_)
    · change (1 : ℝ) - τ * qfun x.1 ≠ 0
      exact ne_of_gt (by linarith [(abs_lt.1 (abs_mul_qfun_lt τ x.1)).2])
    · change (1 : ℝ) + τ * qfun x.1 ≠ 0
      exact ne_of_gt (by linarith [(abs_lt.1 (abs_mul_qfun_lt τ x.1)).1])

theorem vshift_P (a : Fin 2) (t : I) :
    vshift 1 (P a t, hgt a) = (P a t, hgt (Equiv.swap 0 1 a)) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change shift ((1 : ℝ) * qfun (P a t)) (baseH a) = baseH (Equiv.swap 0 1 a)
  rw [qfun_P]
  fin_cases a <;> norm_num [shift, baseH]

theorem mem_moveNbhd (z : M) : z.1 ∈ oneTriangleSplit.faceImage () univ ∪
    ⋃ i, range fun q => oneTriangleSplit.toFun (.inr ⟨oneTriangleΔ.side () i, q⟩) := by
  obtain ⟨x, -⟩ := z
  induction x using Quot.ind with
  | mk a =>
    rcases a with ⟨⟨⟩, p⟩ | ⟨i, q⟩
    · exact .inl ⟨p, trivial, rfl⟩
    · exact .inr (mem_iUnion.2 ⟨i, q, rfl⟩)

end SwapMovePrep

/-- `D_y` is defined for every label set, in particular for two labels `{false, true}` (as for
`A(∗∗)`): on `B` it sends the class of `D` to the class of `D` with its legs labelled `true`.
A decoration defined only for a one-element label set (`Subsingleton Y`) fails this.
Catalogue: qt-not-the-decoration-d-y. -/
theorem decorate_mk_bool (D : JacobiDiagram (.twist 0) Unit) :
    JacobiSpace.decorate ℤ true (Submodule.Quotient.mk (.single D 1)) =
      Submodule.Quotient.mk (.single (D.decorate true) 1) :=
  decorate_mk true D

end GoodPositionSanity

noncomputable section
open Set unitInterval Topology
open scoped Manifold

namespace GoodPositionTerms

namespace UnknotCover

local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- `ℂ² → ℝ⁴`. -/
def vec (z w : ℂ) : EuclideanSpace ℝ (Fin 4) := !₂[z.re, z.im, w.re, w.im]

/-- The first complex coordinate. -/
def zc (v : EuclideanSpace ℝ (Fin 4)) : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I

/-- The second complex coordinate. -/
def wc (v : EuclideanSpace ℝ (Fin 4)) : ℂ := (v 2 : ℂ) + (v 3 : ℂ) * Complex.I

/-- The first complex coordinate of `vec z w` is `z`. -/
@[simp] lemma zc_vec (z w : ℂ) : zc (vec z w) = z := by
  apply Complex.ext <;> simp [zc, vec]

/-- The second complex coordinate of `vec z w` is `w`. -/
@[simp] lemma wc_vec (z w : ℂ) : wc (vec z w) = w := by
  apply Complex.ext <;> simp [wc, vec]

/-- A vector of `ℝ⁴` is recovered from its two complex coordinates. -/
lemma vec_zc_wc (v : EuclideanSpace ℝ (Fin 4)) : vec (zc v) (wc v) = v := by
  ext i; fin_cases i <;> simp [vec, zc, wc]

/-- The first complex coordinate is continuous. -/
lemma continuous_zc : Continuous zc := by unfold zc; fun_prop
/-- The second complex coordinate is continuous. -/
lemma continuous_wc : Continuous wc := by unfold wc; fun_prop
/-- `ℂ² → ℝ⁴` is continuous. -/
lemma continuous_vec : Continuous fun x : ℂ × ℂ => vec x.1 x.2 := by unfold vec; fun_prop

/-- `‖(z, w)‖² = ‖z‖² + ‖w‖²`. -/
lemma norm_vec_sq (z w : ℂ) : ‖vec z w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp [vec]; ring

/-- `vec` is additive in both coordinates. -/
lemma vec_sub (z w a b : ℂ) : vec z w - vec a b = vec (z - a) (w - b) := by
  ext i; fin_cases i <;> simp [vec]

/-- A point of `S³` has `‖z‖² + ‖w‖² = 1`. -/
lemma norm_sq_add (y : 𝕊³) : ‖zc y‖ ^ 2 + ‖wc y‖ ^ 2 = 1 := by
  rw [← norm_vec_sq, vec_zc_wc, mem_sphere_zero_iff_norm.1 y.2, one_pow]

/-- A point of `S³` from its complex coordinates. -/
def mkS (z w : ℂ) (h : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1) : 𝕊³ :=
  ⟨vec z w, by
    rw [mem_sphere_zero_iff_norm]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [norm_vec_sq, h])⟩

/-- The first complex coordinate of `mkS z w h` is `z`. -/
@[simp] lemma zc_mkS (z w : ℂ) (h) : zc (mkS z w h) = z := zc_vec z w
/-- The second complex coordinate of `mkS z w h` is `w`. -/
@[simp] lemma wc_mkS (z w : ℂ) (h) : wc (mkS z w h) = w := wc_vec z w

/-- Points of `S³` with the same complex coordinates are equal. -/
lemma S3_ext {x y : 𝕊³} (h1 : zc x = zc y) (h2 : wc x = wc y) : x = y := by
  apply Subtype.ext
  rw [← vec_zc_wc (x : EuclideanSpace ℝ (Fin 4)), ← vec_zc_wc (y : EuclideanSpace ℝ (Fin 4)),
    h1, h2]

variable (n : ℕ)

/-- `w ↦ w ^ n / ‖w‖ ^ (n - 1)`: in polar coordinates `(r, θ) ↦ (r, nθ)`. -/
def wpow (w : ℂ) : ℂ := w ^ n / ((‖w‖ ^ (n - 1) : ℝ) : ℂ)

variable {n}

/-- `w ↦ w ^ n / ‖w‖ ^ (n - 1)` preserves the norm. -/
lemma norm_wpow [NeZero n] (w : ℂ) : ‖wpow n w‖ = ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [wpow, NeZero.ne n]
  · have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    rw [wpow, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero (NeZero.ne n))
    rw [Nat.add_sub_cancel, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero _ hw')]

/-- `wpow n w` vanishes exactly when `w` does. -/
lemma wpow_eq_zero_iff [NeZero n] {w : ℂ} : wpow n w = 0 ↔ w = 0 := by
  rw [← norm_eq_zero, norm_wpow, norm_eq_zero]

/-- `w ↦ w ^ n / ‖w‖ ^ (n - 1)` is continuous, also at `0`. -/
lemma continuous_wpow [NeZero n] : Continuous (wpow n) := by
  rw [continuous_iff_continuousAt]
  intro w
  rcases eq_or_ne w 0 with rfl | hw
  · rw [ContinuousAt, show wpow n 0 = 0 from wpow_eq_zero_iff.2 rfl,
      tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_wpow]
    simpa using (continuous_norm (E := ℂ)).tendsto 0
  · have hw' : ((‖w‖ ^ (n - 1) : ℝ) : ℂ) ≠ 0 := by
      have : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
      exact_mod_cast pow_ne_zero _ this
    unfold wpow
    exact ((continuous_pow n).continuousAt).div (by fun_prop) hw'

variable (n) in
/-- The `n`-fold cyclic branched cover of `S³` over the unknot `{w = 0}`:
`(z, w) ↦ (z, w ^ n / ‖w‖ ^ (n - 1))`. -/
def pmap [NeZero n] (y : 𝕊³) : 𝕊³ :=
  mkS (zc y) (wpow n (wc y)) (by rw [norm_wpow]; exact norm_sq_add y)

/-- The branched cover `pmap n` is continuous. -/
lemma continuous_pmap [NeZero n] : Continuous (pmap n) :=
  (continuous_vec.comp (continuous_zc.comp continuous_subtype_val |>.prodMk
    (continuous_wpow.comp (continuous_wc.comp continuous_subtype_val)))).subtype_mk _

/-- The great circle `z ↦ (z, 0)`. -/
def circ (z : Circle) : 𝕊³ := mkS z 0 (by rw [Circle.norm_coe]; simp)

/-- The unknot `{w = 0}`. -/
def unknot : Set 𝕊³ := range circ

/-- A point of `S³` is on the unknot iff its second coordinate vanishes. -/
lemma mem_unknot_iff {y : 𝕊³} : y ∈ unknot ↔ wc y = 0 := by
  constructor
  · rintro ⟨z, rfl⟩; simp [circ]
  · intro h
    have h1 : ‖zc y‖ = 1 := by
      have := norm_sq_add y
      rw [h, norm_zero] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by simpa using this)
    refine ⟨⟨zc y, by simpa [Submonoid.unitSphere] using h1⟩, S3_ext ?_ ?_⟩
    · simp [circ]
    · simp [circ, h]

/-- `pmap n` maps exactly the unknot to the unknot. -/
lemma preimage_unknot [NeZero n] : pmap n ⁻¹' unknot = unknot := by
  ext y; simp [mem_unknot_iff, pmap, wpow_eq_zero_iff]

/-- The preimage of the complement of the unknot is its complement. -/
lemma preimage_unknot_compl [NeZero n] : pmap n ⁻¹' unknotᶜ = unknotᶜ := by
  rw [preimage_compl, preimage_unknot]

/-- The unknot `{w = 0}` is a knot: an embedded circle. -/
lemma isClassicalKnot_unknot : IsClassicalKnot unknot := by
  refine ⟨circ, ?_, rfl⟩
  have hc : Continuous circ := (continuous_vec.comp
    ((continuous_subtype_val (p := (· ∈ Submonoid.unitSphere ℂ))).prodMk
    continuous_const)).subtype_mk _
  refine (hc.isClosedEmbedding fun a b h => ?_).isEmbedding
  have := congrArg zc (congrArg Subtype.val h)
  exact Circle.ext (by simpa [circ] using this)

/-- `√(1 - ‖u‖²)`. -/
def rho (u : ℂ) : ℝ := √(1 - ‖u‖ ^ 2)

/-- `ρ(u)² = 1 - ‖u‖²` on the closed unit disc. -/
lemma rho_sq {u : ℂ} (hu : ‖u‖ ≤ 1) : rho u ^ 2 = 1 - ‖u‖ ^ 2 :=
  Real.sq_sqrt (by nlinarith [norm_nonneg u])

/-- `ρ(u) > 0` on the open unit disc. -/
lemma rho_pos {u : ℂ} (hu : ‖u‖ < 1) : 0 < rho u :=
  Real.sqrt_pos.2 (by nlinarith [norm_nonneg u])

/-- `(u, ζ) ↦ (u, √(1 - ‖u‖²) ζ)`. -/
def Gm (x : Metric.ball (0 : ℂ) 1 × Circle) : 𝕊³ :=
  mkS x.1 ((rho x.1 : ℂ) * x.2) (by
    have hu : ‖(x.1 : ℂ)‖ < 1 := mem_ball_zero_iff.1 x.1.2
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      rho_sq hu.le]
    ring)

/-- The points `Gm (u, ζ)` lie off the unknot. -/
lemma wc_Gm_ne (x : Metric.ball (0 : ℂ) 1 × Circle) : wc (Gm x) ≠ 0 := by
  simp only [Gm, wc_mkS, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, Circle.coe_ne_zero, or_false]
  exact (rho_pos (mem_ball_zero_iff.1 x.1.2)).ne'

/-- The parametrisation `Gm` of the complement of the unknot is continuous. -/
lemma continuous_Gm : Continuous Gm := by
  refine continuous_induced_rng.2 ?_
  show Continuous fun x : Metric.ball (0 : ℂ) 1 × Circle =>
    vec (x.1 : ℂ) ((rho x.1 : ℂ) * x.2)
  refine continuous_vec.comp ((continuous_subtype_val.comp continuous_fst).prodMk ?_)
  unfold rho
  fun_prop

/-- `w / ‖w‖` on the circle. -/
def unit (w : ℂ) (hw : w ≠ 0) : Circle :=
  ⟨w / ‖w‖, by
    simp [Submonoid.unitSphere, norm_ne_zero_iff.2 hw]⟩

/-- `S³ ∖ unknot ≅ int D² × S¹`. -/
def Gh : Metric.ball (0 : ℂ) 1 × Circle ≃ₜ (unknotᶜ : Set 𝕊³) where
  toFun x := ⟨Gm x, fun h => wc_Gm_ne x (mem_unknot_iff.1 h)⟩
  invFun y := (⟨zc y, by
      have h := norm_sq_add y.1
      have hw : wc y.1 ≠ 0 := fun h' => y.2 (mem_unknot_iff.2 h')
      have : 0 < ‖wc y.1‖ := norm_pos_iff.2 hw
      rw [mem_ball_zero_iff]; nlinarith [norm_nonneg (zc y.1)]⟩,
    unit (wc y) fun h' => y.2 (mem_unknot_iff.2 h'))
  left_inv x := by
    have hu : ‖(x.1 : ℂ)‖ < 1 := mem_ball_zero_iff.1 x.1.2
    ext
    · simp [Gm]
    · simp only [Gm, wc_mkS, unit]
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (rho_pos hu)]
      field_simp [(rho_pos hu).ne']
  right_inv y := by
    have hw : wc y.1 ≠ 0 := fun h' => y.2 (mem_unknot_iff.2 h')
    apply Subtype.ext
    apply S3_ext
    · simp [Gm]
    · simp only [Gm, wc_mkS, unit]
      have h := norm_sq_add y.1
      have hr : rho (zc y.1) = ‖wc y.1‖ := by
        rw [rho, show 1 - ‖zc y.1‖ ^ 2 = ‖wc y.1‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg _)]
      rw [hr]
      field_simp [norm_ne_zero_iff.2 hw]
  continuous_toFun := continuous_Gm.subtype_mk _
  continuous_invFun := by
    refine Continuous.prodMk
      ((continuous_zc.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _) ?_
    have hw : ∀ y : (unknotᶜ : Set 𝕊³), wc y.1 ≠ 0 := fun y h' => y.2 (mem_unknot_iff.2 h')
    refine continuous_induced_rng.2 ?_
    show Continuous fun y : (unknotᶜ : Set 𝕊³) => wc y.1 / ((‖wc y.1‖ : ℝ) : ℂ)
    have hc : Continuous fun y : (unknotᶜ : Set 𝕊³) => wc y.1 :=
      continuous_wc.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact hc.div (Complex.continuous_ofReal.comp hc.norm) fun y => by
      simpa using hw y

/-- `(v, t) ↦ (v, t mod 2π)`. -/
def q0 : ℂ × ℝ →+ ℂ × AddCircle (2 * Real.pi) :=
  (AddMonoidHom.id ℂ).prodMap (QuotientAddGroup.mk' (AddSubgroup.zmultiples (2 * Real.pi)))

/-- The kernel of `q0` is generated by `(0, 2π)`. -/
lemma q0_ker : (q0.ker : Set (ℂ × ℝ)) = AddSubgroup.zmultiples ((0 : ℂ), 2 * Real.pi) := by
  ext ⟨v, t⟩
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
  change ((v, (QuotientAddGroup.mk t : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi))) = 0) ↔ _
  rw [Prod.mk_eq_zero, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨rfl, k, hk⟩; exact ⟨k, by simp [hk]⟩
  · rintro ⟨k, hk⟩
    simp only [Prod.smul_mk, smul_zero, Prod.mk.injEq] at hk
    exact ⟨hk.1.symm, k, hk.2⟩

/-- `q0` is a quotient map. -/
lemma isQuotientMap_q0 : IsQuotientMap q0 := by
  refine IsOpenMap.isQuotientMap (IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe)
    (continuous_id.prodMap continuous_quot_mk) ?_
  rintro ⟨v, t⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  exact ⟨(v, s), rfl⟩

/-- `q0` is the quotient covering map by its kernel. -/
lemma isAddQuotientCoveringMap_q0 : IsAddQuotientCoveringMap q0 q0.ker :=
  isQuotientMap_q0.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom (by
    rw [q0_ker]; exact ⟨NormedSpace.discreteTopology_zmultiples _⟩)

/-- `ℂ × ℝ/2πℤ ≅ S³ ∖ unknot`. -/
def Hh : ℂ × AddCircle (2 * Real.pi) ≃ₜ (unknotᶜ : Set 𝕊³) :=
  (Homeomorph.unitBall.prodCongr AddCircle.homeomorphCircle').trans Gh

/-- The universal cover `(v, t) ↦ (φ v, √(1 - ‖φ v‖²) e^{it})` of `S³ ∖ unknot`. -/
def qmap (x : ℂ × ℝ) : (unknotᶜ : Set 𝕊³) := Hh (q0 x)

/-- `qmap (u, t) = Gm (b u, e^{it})`, `b` the homeomorphism of `ℂ` onto the unit ball. -/
lemma qmap_apply (x : ℂ × ℝ) : (qmap x : 𝕊³) = Gm (Homeomorph.unitBall x.1, Circle.exp x.2) :=
  rfl

/-- `qmap` is the universal cover of the complement of the unknot. -/
lemma isAddQuotientCoveringMap_qmap : IsAddQuotientCoveringMap qmap q0.ker :=
  isAddQuotientCoveringMap_q0.homeomorph_comp Hh

/-- `exp (m t) = exp t ^ m` on the circle. -/
lemma Circle.exp_natCast_mul' (m : ℕ) (t : ℝ) : Circle.exp (m * t) = Circle.exp t ^ m := by
  apply Circle.ext
  simp [Circle.coe_exp, ← Complex.exp_nat_mul]

/-- `pmap n` multiplies the angle of `Gm` by `n`. -/
lemma pmap_Gm [NeZero n] (u : Metric.ball (0 : ℂ) 1) (ζ : Circle) :
    pmap n (Gm (u, ζ)) = Gm (u, ζ ^ n) := by
  have hu : ‖(u : ℂ)‖ < 1 := mem_ball_zero_iff.1 u.2
  have hr := (rho_pos hu).ne'
  apply S3_ext
  · simp [pmap, Gm]
  · simp only [pmap, Gm, wc_mkS, wpow]
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (rho_pos hu)]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero (NeZero.ne n))
    simp only [Nat.add_sub_cancel, Circle.coe_pow]
    have : (rho u : ℂ) ≠ 0 := by exact_mod_cast hr
    field_simp
    push_cast
    ring

variable (n) in
/-- Multiplication by `n` in the `ℝ` factor. -/
def rmap (x : ℂ × ℝ) : ℂ × ℝ := (x.1, n * x.2)

/-- `pmap n` lifts to `rmap n` on the universal cover. -/
lemma pmap_qmap [NeZero n] (x : ℂ × ℝ) : pmap n (qmap x) = qmap (rmap n x) := by
  rw [qmap_apply, qmap_apply, pmap_Gm, rmap, Circle.exp_natCast_mul']

/-- The great circle `z ↦ (z, 0)` is continuous. -/
lemma continuous_circ : Continuous circ := (continuous_vec.comp
    ((continuous_subtype_val (p := (· ∈ Submonoid.unitSphere ℂ))).prodMk
    continuous_const)).subtype_mk _

/-- The complement of the unknot is open. -/
lemma isOpen_unknot_compl : IsOpen (unknotᶜ : Set 𝕊³) :=
  (isCompact_range continuous_circ).isClosed.isOpen_compl

/-- `qmap` is onto the complement of the unknot. -/
lemma surjective_qmap : Function.Surjective qmap :=
  isAddQuotientCoveringMap_qmap.toIsQuotientMap.surjective

/-- The image of `qmap` is the complement of the unknot. -/
lemma range_qmap : range (fun x => (qmap x : 𝕊³)) = unknotᶜ := by
  ext y
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, rfl⟩; exact (qmap x).2
  · obtain ⟨x, hx⟩ := surjective_qmap ⟨y, hy⟩
    exact ⟨x, congrArg Subtype.val hx⟩

/-- `qmap`, seen in `S³`, is a local homeomorphism. -/
lemma isLocalHomeomorph_Q : IsLocalHomeomorph (fun x => (qmap x : 𝕊³)) :=
  isOpen_unknot_compl.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
    isAddQuotientCoveringMap_qmap.isCoveringMap.isLocalHomeomorph

variable (n) in
/-- `rmap` as a homeomorphism. -/
def rmapH [NeZero n] : ℂ × ℝ ≃ₜ ℂ × ℝ :=
  (Homeomorph.refl ℂ).prodCongr (Homeomorph.mulLeft₀ (n : ℝ) (by exact_mod_cast NeZero.ne n))

/-- `pmap n` is a local homeomorphism off the unknot. -/
lemma isLocalHomeomorphOn_pmap [NeZero n] :
    IsLocalHomeomorphOn (pmap n) (pmap n ⁻¹' unknotᶜ) := by
  have h1 : IsLocalHomeomorphOn (pmap n ∘ fun x => (qmap x : 𝕊³)) univ := by
    have : (pmap n ∘ fun x => (qmap x : 𝕊³)) = (fun x => (qmap x : 𝕊³)) ∘ rmapH n :=
      funext fun x => pmap_qmap x
    rw [this]
    exact (isLocalHomeomorph_Q.comp (rmapH n).isLocalHomeomorph).isLocalHomeomorphOn
  have h2 := h1.of_comp_right isLocalHomeomorph_Q.isLocalHomeomorphOn
  rwa [image_univ, range_qmap, ← preimage_unknot_compl (n := n)] at h2

/-- `u ^ n = wpow n u · ‖u‖ ^ (n - 1)`. -/
lemma pow_eq_wpow_mul [NeZero n] (u : ℂ) : u ^ n = wpow n u * ((‖u‖ ^ (n - 1) : ℝ) : ℂ) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [wpow, NeZero.ne n]
  · rw [wpow, div_mul_cancel₀]
    exact_mod_cast pow_ne_zero _ (norm_ne_zero_iff.2 hu)

/-- The fibres of `pmap n` are finite. -/
lemma finite_fibre [NeZero n] (y : 𝕊³) : (pmap n ⁻¹' {y}).Finite := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  set c : ℂ := wc y * ((‖wc y‖ ^ (n - 1) : ℝ) : ℂ)
  have hfin : ((fun x : 𝕊³ => wc x) '' (pmap n ⁻¹' {y})).Finite := by
    refine (Polynomial.nthRoots n c).toFinset.finite_toSet.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_preimage, mem_singleton_iff] at hx
    have hw : wpow n (wc x) = wc y := by rw [← hx]; simp [pmap]
    have hnorm : ‖wc x‖ = ‖wc y‖ := by rw [← hw, norm_wpow]
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots hn]
    rw [pow_eq_wpow_mul, hw, hnorm]
  refine hfin.of_finite_image fun x hx x' hx' h => S3_ext ?_ h
  rw [mem_preimage, mem_singleton_iff] at hx hx'
  have h1 := congrArg zc (congrArg Subtype.val hx)
  have h2 := congrArg zc (congrArg Subtype.val hx')
  simp only [pmap, zc_mkS] at h1 h2
  rw [h1, h2]

/-- `pmap n` is a covering map over the complement of the unknot. -/
lemma isCoveringMapOn_pmap [NeZero n] : IsCoveringMapOn (pmap n) unknotᶜ :=
  continuous_pmap.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun y _ => finite_fibre y) isLocalHomeomorphOn_pmap

/-- `S³` is locally connected. -/
local instance instLocallyConnectedSpaceS3 : LocallyConnectedSpace 𝕊³ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  exact ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) 𝕊³

/-- The complement of the unknot is dense in `S³`. -/
lemma dense_unknot_compl : Dense (unknotᶜ : Set 𝕊³) := by
  intro y
  by_cases hy : y ∈ unknot
  swap
  · exact subset_closure hy
  have hw := mem_unknot_iff.1 hy
  let f : ℝ → 𝕊³ := fun t => mkS ((Real.cos t : ℂ) * zc y) (Real.sin t) (by
    rw [norm_mul, mul_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    have := norm_sq_add y
    rw [hw, norm_zero] at this
    nlinarith [Real.cos_sq_add_sin_sq t])
  have hf : Continuous f := by
    refine continuous_induced_rng.2 ?_
    show Continuous fun t : ℝ => vec ((Real.cos t : ℂ) * zc y) (Real.sin t)
    exact continuous_vec.comp (((Complex.continuous_ofReal.comp Real.continuous_cos).mul
      continuous_const).prodMk (Complex.continuous_ofReal.comp Real.continuous_sin))
  have hf0 : f 0 = y := S3_ext (by simp [f]) (by simp [f, hw])
  rw [← hf0]
  refine mem_closure_of_tendsto ((hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
  rw [mem_compl_iff, mem_unknot_iff]
  simp only [f, wc_mkS, Complex.ofReal_eq_zero]
  exact (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne'

/-- The image of `Gm` is the complement of the unknot. -/
lemma range_Gm : range Gm = unknotᶜ := by
  ext y
  refine ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, rfl⟩; exact fun h => wc_Gm_ne x (mem_unknot_iff.1 h)
  · exact ⟨Gh.symm ⟨y, hy⟩, congrArg Subtype.val (Gh.apply_symm_apply ⟨y, hy⟩)⟩

/-- The squared distance from `Gm (u, ζ)` to a point of the unknot. -/
lemma dist_Gm_sq (u : Metric.ball (0 : ℂ) 1) (ζ : Circle) {y : 𝕊³} (hy : wc y = 0) :
    dist (Gm (u, ζ)) y ^ 2 = 2 - 2 * ((u : ℂ) * (starRingEnd ℂ) (zc y)).re := by
  have hu : ‖(u : ℂ)‖ < 1 := mem_ball_zero_iff.1 u.2
  have h1 := norm_sq_add y
  rw [hy, norm_zero] at h1
  rw [Subtype.dist_eq, dist_eq_norm, ← vec_zc_wc (y : EuclideanSpace ℝ (Fin 4))]
  simp only [Gm, mkS]
  rw [vec_sub, norm_vec_sq, hy, sub_zero, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, rho_sq hu.le, Complex.sq_norm, Complex.normSq_sub,
    ← Complex.sq_norm, ← Complex.sq_norm, zc_vec]
  nlinarith

/-- Points over the unknot have small neighbourhoods connected off it. -/
lemma hasBasis_nhds_unknot [NeZero n] (y : 𝕊³) (hy : y ∈ pmap n ⁻¹' unknot) :
    (𝓝 y).HasBasis
      (fun V : Set 𝕊³ => IsOpen V ∧ y ∈ V ∧ IsConnected (V ∩ pmap n ⁻¹' unknotᶜ)) id := by
  rw [preimage_unknot, mem_unknot_iff] at hy
  set a := zc y
  have ha : ‖a‖ = 1 := by
    have h1 := norm_sq_add y
    rw [hy, norm_zero] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by simpa using h1)
  have hconn : ∀ ε > 0, IsConnected (Metric.ball y ε ∩ pmap n ⁻¹' unknotᶜ) := by
    intro ε hε
    set c := 1 - ε ^ 2 / 2
    rw [preimage_unknot_compl, ← range_Gm, ← image_preimage_eq_inter_range]
    refine IsConnected.image ?_ _ continuous_Gm.continuousOn
    set S : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {u | c < (u * (starRingEnd ℂ) a).re}
    have hpre : Gm ⁻¹' Metric.ball y ε = (Subtype.val ⁻¹' S) ×ˢ univ := by
      ext ⟨u, ζ⟩
      simp only [mem_preimage, Metric.mem_ball, mem_prod, mem_univ, and_true, S, mem_inter_iff,
        mem_ofPred_eq]
      rw [← sq_lt_sq₀ dist_nonneg hε.le, dist_Gm_sq u ζ hy]
      have hu : ‖(u : ℂ)‖ < 1 := mem_ball_zero_iff.1 u.2
      constructor
      · intro h; exact ⟨u.2, by simp only [c]; linarith⟩
      · rintro ⟨-, h⟩; simp only [c] at h; linarith
    rw [hpre]
    refine IsConnected.prod ?_ isConnected_univ
    have hS : IsConnected S := by
      refine Convex.isConnected ((convex_ball (0 : ℂ) 1).inter ?_) ?_
      · exact convex_halfSpace_gt ⟨fun u v => by simp [add_mul], fun r u => by simp; ring⟩ c
      · set t : ℝ := (max c 0 + 1) / 2
        have hc1 : c < 1 := by simp only [c]; nlinarith
        refine ⟨(t : ℂ) * a, ?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_mul, ha, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_lt]
          constructor <;> simp only [t] <;> cases max_cases c 0 <;> linarith
        · show c < ((t : ℂ) * a * (starRingEnd ℂ) a).re
          rw [mul_assoc, Complex.mul_conj, ← Complex.sq_norm, ha]
          simp only [one_pow, Complex.ofReal_one, mul_one, Complex.ofReal_re, t]
          cases max_cases c 0 <;> linarith
    obtain ⟨u, hu⟩ := hS.nonempty
    refine ⟨⟨⟨u, hu.1⟩, hu⟩, ?_⟩
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2 (fun u hu => hu.1)]
    exact hS.isPreconnected
  refine Metric.nhds_basis_ball.to_hasBasis
    (fun ε hε => ⟨Metric.ball y ε, ⟨Metric.isOpen_ball, Metric.mem_ball_self hε, hconn ε hε⟩,
      subset_rfl⟩) ?_
  rintro V ⟨hV, hyV, -⟩
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hV y hyV
  exact ⟨ε, hε, h⟩

/-- `pmap 2` fixes the unknot pointwise. -/
lemma pmap_two_of_wc_eq_zero {y : 𝕊³} (hy : wc y = 0) : pmap 2 y = y :=
  S3_ext (by simp [pmap]) (by simp [pmap, hy, wpow])

/-- `pmap 2 y = x` in complex coordinates. -/
lemma pmap_two_eq_iff (y x : 𝕊³) : pmap 2 y = x ↔ zc y = zc x ∧ wpow 2 (wc y) = wc x := by
  constructor
  · rintro rfl; simp [pmap]
  · rintro ⟨h1, h2⟩; exact S3_ext (by simp [pmap, h1]) (by simp [pmap, h2])

/-- Over a point of the unknot there is exactly one point, the point itself. -/
theorem existsUnique_pmap_two (x : 𝕊³) (hx : x ∈ unknot) : ∃! y, pmap 2 y = x := by
  have hw := mem_unknot_iff.1 hx
  refine ⟨x, pmap_two_of_wc_eq_zero hw, fun y hy => ?_⟩
  have h0 : wc y = 0 := wpow_eq_zero_iff.1 (((pmap_two_eq_iff y x).1 hy).2.trans hw)
  rw [← hy, pmap_two_of_wc_eq_zero h0]

/-- The two square roots `± w₀` of `v ≠ 0` for `w ↦ w ^ 2 / ‖w‖`. -/
theorem wpow_two_eq_iff {v : ℂ} (hv : v ≠ 0) :
    ∃ w₀ : ℂ, w₀ ≠ 0 ∧ ‖w₀‖ = ‖v‖ ∧ ∀ w, wpow 2 w = v ↔ w = w₀ ∨ w = -w₀ := by
  set w₀ : ℂ := (v * (‖v‖ : ℂ)) ^ (((2 : ℕ) : ℂ)⁻¹)
  have hw₀ : w₀ ^ 2 = v * (‖v‖ : ℂ) := Complex.cpow_nat_inv_pow _ two_ne_zero
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hn : ‖w₀‖ = ‖v‖ := by
    have h := congrArg norm hw₀
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [h]; ring)
  have hne : w₀ ≠ 0 := fun h => hv' (by rw [← hn, h, norm_zero])
  refine ⟨w₀, hne, hn, fun w => ?_⟩
  have hw2 : ∀ w : ℂ, wpow 2 w = w ^ 2 / (‖w‖ : ℂ) := fun w => by simp [wpow]
  have hc : ((‖v‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hv'
  constructor
  · intro h
    have hnw : ‖w‖ = ‖v‖ := by rw [← h, norm_wpow]
    rw [hw2, hnw, div_eq_iff hc] at h
    exact sq_eq_sq_iff_eq_or_eq_neg.1 (h.trans hw₀.symm)
  · rintro (rfl | rfl)
    · rw [hw2, hn, hw₀, mul_div_cancel_right₀ _ hc]
    · rw [hw2, norm_neg, neg_sq, hn, hw₀, mul_div_cancel_right₀ _ hc]

/-- Over a point off the unknot there are exactly two points. -/
theorem ncard_fibre_pmap_two (x : 𝕊³) (hx : x ∉ unknot) : (pmap 2 ⁻¹' {x}).ncard = 2 := by
  have hv : wc x ≠ 0 := fun h => hx (mem_unknot_iff.2 h)
  obtain ⟨w₀, hne, hn, hiff⟩ := wpow_two_eq_iff hv
  have hs : ‖zc x‖ ^ 2 + ‖w₀‖ ^ 2 = 1 := by rw [hn]; exact norm_sq_add x
  have hs' : ‖zc x‖ ^ 2 + ‖-w₀‖ ^ 2 = 1 := by rw [norm_neg]; exact hs
  refine Set.ncard_eq_two.2 ⟨mkS (zc x) w₀ hs, mkS (zc x) (-w₀) hs', fun h => ?_, ?_⟩
  · have := congrArg (fun y : 𝕊³ => wc y) h
    simp only [wc_mkS] at this
    exact hne (by linear_combination this / 2)
  · ext y
    simp only [mem_preimage, mem_singleton_iff, mem_insert_iff, pmap_two_eq_iff, hiff]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inl (S3_ext (by simp [h1]) (by simp [h2]))
      · exact Or.inr (S3_ext (by simp [h1]) (by simp [h2]))
    · rintro (rfl | rfl) <;> simp

/-- `pmap 2` is onto. -/
lemma surjective_pmap_two : Function.Surjective (pmap 2) := fun x => by
  by_cases hx : x ∈ unknot
  · exact (existsUnique_pmap_two x hx).exists
  · exact Set.nonempty_of_ncard_ne_zero (s := pmap 2 ⁻¹' {x})
      (by rw [ncard_fibre_pmap_two x hx]; norm_num)

/-- The unknot is a link. -/
theorem isClassicalLink_unknot : IsClassicalLink unknot := by
  have h : unknot = Sphere3.greatCircle := by
    ext y
    simp [mem_unknot_iff, wc, Complex.ext_iff, Sphere3.greatCircle]
  exact h ▸ Sphere3.isTame_greatCircle.isClassicalLink

/-- `M_{2,unknot} = S³`: the double cover `(z, w) ↦ (z, w ^ 2 / ‖w‖)` of `S³` branched along the
unknot `{w = 0}` (in polar coordinates `w = r e^{iθ}`, `(z, r, θ) ↦ (z, r, 2θ)`), with two points
over each point off the unknot and one over each point of it.
See more: Ohtsuki, problem list on invariants, 1.1, where `M_{2,L}` is defined. -/
def unknotDoubleCover : DoubleBranchedCover unknot where
  carrier := 𝕊³
  proj := pmap 2
  isBranchedCoveringOverLink :=
    BranchedCover.isBranchedCoveringOverLink_of_finite isClassicalLink_unknot continuous_pmap
      surjective_pmap_two finite_fibre isCoveringMapOn_pmap hasBasis_nhds_unknot
  ncard_fiber := ncard_fibre_pmap_two
  existsUnique := existsUnique_pmap_two

/-- A point of `S³` off the unknot, `(0, 1)`. -/
def offPoint : 𝕊³ := mkS 0 1 (by simp)

/-- The deck involution `(z, w) ↦ (z, -w)` of `M_{2,unknot} = S³`. -/
def flipW (y : 𝕊³) : 𝕊³ := mkS (zc y) (-wc y) (by rw [norm_neg]; exact norm_sq_add y)

/-- The deck involution commutes with the projection: `pmap 2 ∘ flipW = pmap 2`. -/
theorem pmap_two_flip (y : 𝕊³) : unknotDoubleCover.proj (flipW y) = unknotDoubleCover.proj y :=
  S3_ext (by simp [unknotDoubleCover, pmap, flipW]) (by simp [unknotDoubleCover, pmap, flipW, wpow])

/-- The deck involution moves every point off the unknot: the two sheets are exchanged. -/
theorem flip_ne (y : 𝕊³) (hy : y ∉ unknot) : flipW y ≠ y := by
  intro h
  have h2 : -wc y = wc y := by
    simpa [flipW] using congrArg (fun v : 𝕊³ => wc (v : EuclideanSpace ℝ (Fin 4))) h
  exact hy (mem_unknot_iff.2 (by linear_combination -h2 / 2))

/-- `M_{2,unknot} → S³` genuinely branches; it is not a covering map, since the
branch set and its complement are both nonempty (a trivial or unbranched double cover is one). -/
theorem not_isCoveringMap_unknotDoubleCover : ¬ IsCoveringMap unknotDoubleCover.proj :=
  GoodPositionSanity.DoubleBranchedCover.not_isCoveringMap _ ⟨circ 1, 1, rfl⟩
    ⟨offPoint, by simp [offPoint, mem_unknot_iff]⟩

/-- Separation: `M_{2,unknot}` is connected (it is `S³`), unlike the trivial cover `S³ ⊔ S³`. -/
theorem connectedSpace_unknotDoubleCover : ConnectedSpace unknotDoubleCover.carrier :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]; norm_num) 0
    zero_le_one)

/-- The fibre over `(0, 1)` is `{(0, 1), (0, -1)}`, exchanged by the deck involution. -/
theorem flip_offPoint_ne : flipW offPoint ≠ offPoint :=
  flip_ne _ (by simp [offPoint, mem_unknot_iff])

/-- The deck involution is continuous. -/
theorem continuous_flipW : Continuous flipW :=
  (continuous_vec.comp (continuous_zc.comp continuous_subtype_val |>.prodMk
    (continuous_wc.comp continuous_subtype_val).neg)).subtype_mk _

/-- The deck involution is an involution. -/
theorem flipW_flipW (y : 𝕊³) : flipW (flipW y) = y := S3_ext (by simp [flipW]) (by simp [flipW])

/-- The deck involution as a homeomorphism of `S³`. -/
def flipH : 𝕊³ ≃ₜ 𝕊³ where
  toFun := flipW
  invFun := flipW
  left_inv := flipW_flipW
  right_inv := flipW_flipW
  continuous_toFun := continuous_flipW
  continuous_invFun := continuous_flipW

/-- The fibres of the double cover are orbits of the deck involution. -/
theorem eq_or_eq_flipW {x y : 𝕊³} (h : pmap 2 x = pmap 2 y) : y = x ∨ y = flipW x := by
  have hz : zc x = zc y := by simpa [pmap] using congrArg (fun y : 𝕊³ => zc y) h
  have hw : wpow 2 (wc x) = wpow 2 (wc y) := by
    simpa [pmap] using congrArg (fun y : 𝕊³ => wc y) h
  have hn : ‖wc x‖ = ‖wc y‖ := by rw [← norm_wpow (n := 2), hw, norm_wpow]
  have hsq : wc y ^ 2 = wc x ^ 2 := by
    rcases eq_or_ne ‖wc y‖ 0 with h0 | h0
    · rw [norm_eq_zero.1 h0, norm_eq_zero.1 (hn.trans h0)]
    · simp only [wpow, hn] at hw
      exact ((div_left_inj' (by exact_mod_cast pow_ne_zero _ h0)).1 hw).symm
  rcases (Commute.all _ _).sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h1 | h1
  · exact .inl (S3_ext hz.symm h1)
  · exact .inr (S3_ext (by simp [flipW, hz]) (by simp [flipW, h1]))

/-- `M_{2,unknot} → S³` is a regular branched covering: its deck group `{1, flipW} ≅ ℤ/2` acts
transitively on the fibres. -/
theorem isRegular_unknotDoubleCover :
    IsRegularBranchedCoveringOverLink unknot unknotDoubleCover.proj where
  toIsBranchedCoveringOverLink := unknotDoubleCover.isBranchedCoveringOverLink
  exists_deck x y _ h := by
    rcases eq_or_eq_flipW h with rfl | rfl
    · exact ⟨Homeomorph.refl _, rfl, rfl⟩
    · exact ⟨flipH, funext pmap_two_flip, rfl⟩

/-- The deck involution of `M_{2,unknot}`: a homeomorphism `h` over `S³` with `h ∘ h = id` that
exchanges the two points of every fibre off the unknot. -/
theorem deck_unknotDoubleCover : ∃ h : unknotDoubleCover.carrier ≃ₜ unknotDoubleCover.carrier,
    unknotDoubleCover.proj ∘ h = unknotDoubleCover.proj ∧ (∀ y, h (h y) = y) ∧
      ∀ y, unknotDoubleCover.proj y ∉ unknot → h y ≠ y :=
  ⟨flipH, funext pmap_two_flip, flipW_flipW, fun y hy => flip_ne y fun h =>
    hy (show pmap 2 y ∈ unknot from (preimage_unknot (n := 2)).ge h)⟩

/-- `H₁(M_{2,unknot}; ℤ) = H₁(S³; ℤ) = 0`: every singular `1`-cycle bounds (at the unknot,
`|V(-1)| = 1`). -/
theorem h1_trivial_unknotDoubleCover :
    SmallChains.CyclesBound unknotDoubleCover.carrier 0 :=
  SmallChains.cyclesBound_threeSphere.1

end UnknotCover

namespace HopfCover

open UnknotCover

local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- `S³` is locally connected. -/
local instance instLocallyConnectedSpaceS3' : LocallyConnectedSpace 𝕊³ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  exact ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) 𝕊³

/-- The swap `(z, w) ↦ (w, z)` of `S³`. -/
def swapS (y : 𝕊³) : 𝕊³ := mkS (wc y) (zc y) (by rw [add_comm]; exact norm_sq_add y)

/-- The first coordinate of the swap. -/
@[simp] lemma zc_swapS (y : 𝕊³) : zc (swapS y : EuclideanSpace ℝ (Fin 4)) = wc y := zc_mkS _ _ _
/-- The second coordinate of the swap. -/
@[simp] lemma wc_swapS (y : 𝕊³) : wc (swapS y : EuclideanSpace ℝ (Fin 4)) = zc y := wc_mkS _ _ _

/-- The swap is an involution. -/
lemma swapS_swapS (y : 𝕊³) : swapS (swapS y) = y := S3_ext (by simp) (by simp)

/-- The swap is continuous. -/
lemma continuous_swapS : Continuous swapS :=
  (continuous_vec.comp ((continuous_wc.comp continuous_subtype_val).prodMk
    (continuous_zc.comp continuous_subtype_val))).subtype_mk _

/-- The swap as a homeomorphism. -/
def swapH : 𝕊³ ≃ₜ 𝕊³ where
  toFun := swapS
  invFun := swapS
  left_inv := swapS_swapS
  right_inv := swapS_swapS
  continuous_toFun := continuous_swapS
  continuous_invFun := continuous_swapS

/-- The Hopf link `{w = 0} ∪ {z = 0}`: the unknot and its image under the swap. -/
def hopf : Set 𝕊³ := unknot ∪ swapS ⁻¹' unknot

/-- A point is on the Hopf link iff one of its coordinates vanishes. -/
lemma mem_hopf_iff {y : 𝕊³} : y ∈ hopf ↔ wc y = 0 ∨ zc y = 0 := by
  simp only [hopf, mem_union, mem_preimage, mem_unknot_iff, wc_swapS]

/-- The swap preserves the Hopf link. -/
lemma swapS_mem_hopf {u : 𝕊³} : swapS u ∈ hopf ↔ u ∈ hopf := by
  simp only [mem_hopf_iff, zc_swapS, wc_swapS, or_comm]

/-- The Hopf link has two components, `{w = 0}` and `{z = 0}`: it is the image of an embedding
of two disjoint circles. -/
theorem twoComponents_hopf : ∃ γ : Fin 2 × Circle → 𝕊³, IsEmbedding γ ∧ range γ = hopf := by
  let γ : Fin 2 × Circle → 𝕊³ := fun p => ![circ, fun ζ => swapS (circ ζ)] p.1 p.2
  have hc : Continuous γ := continuous_prod_of_discrete_left.2 fun i => by
    fin_cases i
    · exact continuous_circ
    · exact continuous_swapS.comp continuous_circ
  refine ⟨γ, (hc.isClosedEmbedding ?_).isEmbedding, ?_⟩
  · rintro ⟨i, ζ⟩ ⟨j, ξ⟩ h
    have h1 := congrArg (fun y : 𝕊³ => zc y) h
    have h2 := congrArg (fun y : 𝕊³ => wc y) h
    fin_cases i <;> fin_cases j <;> simp [γ, circ] at h1 h2 ⊢
    · exact Circle.ext h1
    · exact Circle.ext h2
  · ext y
    constructor
    · rintro ⟨⟨i, ζ⟩, rfl⟩
      fin_cases i
      · exact .inl ⟨ζ, rfl⟩
      · exact .inr ⟨ζ, (swapS_swapS _).symm⟩
    · rintro (⟨ζ, rfl⟩ | ⟨ζ, hζ⟩)
      · exact ⟨(0, ζ), rfl⟩
      · refine ⟨(1, ζ), ?_⟩
        show swapS (circ ζ) = y
        rw [hζ, swapS_swapS]

/-- The Hopf link is a link. -/
theorem isClassicalLink_hopf : IsClassicalLink hopf := by
  convert FurtherNotions.isClassicalLink_hopf
  ext y
  simp [mem_hopf_iff, wc, zc, Complex.ext_iff, or_comm]

/-- `(z, w) ↦ (z²/‖z‖, w²/‖w‖)`, the quotient of `S³` by `{±1} × {±1}`. -/
def P4 (y : 𝕊³) : 𝕊³ :=
  mkS (wpow 2 (zc y)) (wpow 2 (wc y)) (by rw [norm_wpow, norm_wpow]; exact norm_sq_add y)

/-- `P4` squares one coordinate after the other. -/
lemma P4_eq (y : 𝕊³) : P4 y = swapS (pmap 2 (swapS (pmap 2 y))) :=
  S3_ext (by simp [P4, pmap]) (by simp [P4, pmap])

/-- `P4` maps exactly the Hopf link to the Hopf link. -/
lemma P4_mem_iff {y : 𝕊³} : P4 y ∈ hopf ↔ y ∈ hopf := by
  simp only [mem_hopf_iff, P4, zc_mkS, wc_mkS, wpow_eq_zero_iff]

/-- `P4` is onto. -/
lemma surjective_P4 : Function.Surjective P4 := by
  rw [show P4 = swapS ∘ pmap 2 ∘ swapS ∘ pmap 2 from funext P4_eq]
  exact swapH.surjective.comp (surjective_pmap_two.comp
    (swapH.surjective.comp surjective_pmap_two))

/-- `P4` is a local homeomorphism off the Hopf link. -/
lemma isLocalHomeomorphOn_P4 : IsLocalHomeomorphOn P4 hopfᶜ := by
  have h1 := isLocalHomeomorphOn_pmap (n := 2)
  rw [preimage_unknot_compl] at h1
  have hs : IsLocalHomeomorphOn swapS univ := swapH.isLocalHomeomorph.isLocalHomeomorphOn
  have h2 : IsLocalHomeomorphOn (swapS ∘ (pmap 2 ∘ swapS)) (swapS ⁻¹' unknotᶜ) :=
    hs.comp (h1.comp (fun x hx => hs x trivial |>.imp fun _ h => h) (mapsTo_preimage _ _))
      (mapsTo_univ _ _)
  rw [show P4 = (swapS ∘ (pmap 2 ∘ swapS)) ∘ pmap 2 from funext P4_eq]
  refine h2.comp (fun x hx => h1 x fun h => hx (.inl h)) fun y hy h => hy ?_
  exact mem_hopf_iff.2 (.inr (by simpa [mem_unknot_iff, pmap] using h))

/-- The complement of the Hopf link is dense. -/
lemma dense_hopf_compl : Dense (hopfᶜ : Set 𝕊³) := by
  rw [hopf, compl_union]
  refine dense_unknot_compl.inter_of_isOpen_left ?_ isOpen_unknot_compl
  rw [← preimage_compl]
  exact dense_unknot_compl.preimage swapH.isOpenMap

/-- `(z, w) ↦ (z², z w, w²)`: it identifies exactly `±(z, w)`. -/
def ver (y : 𝕊³) : ℂ × ℂ × ℂ := (zc y ^ 2, zc y * wc y, wc y ^ 2)

/-- `ver` is continuous. -/
lemma continuous_ver : Continuous ver := by
  have hz : Continuous fun y : 𝕊³ => zc y := continuous_zc.comp continuous_subtype_val
  have hw : Continuous fun y : 𝕊³ => wc y := continuous_wc.comp continuous_subtype_val
  exact (hz.pow 2).prodMk ((hz.mul hw).prodMk (hw.pow 2))

/-- `ℝP³ = S³/±1`, embedded in `ℂ³` by `[z : w] ↦ (z², z w, w²)`. -/
abbrev RP3 : Type := range ver

/-- The quotient map `S³ → ℝP³`. -/
def qv (y : 𝕊³) : RP3 := ⟨ver y, y, rfl⟩

/-- The quotient map is continuous. -/
lemma continuous_qv : Continuous qv := continuous_ver.subtype_mk _

/-- The quotient map is onto. -/
lemma surjective_qv : Function.Surjective qv := by
  rintro ⟨_, y, rfl⟩; exact ⟨y, rfl⟩

/-- `ℝP³` is compact. -/
lemma compactSpace_RP3 : CompactSpace RP3 :=
  isCompact_iff_compactSpace.1 (isCompact_range continuous_ver)

attribute [local instance] compactSpace_RP3

/-- Points of `ℝP³` with the same coordinates are equal. -/
lemma RP3_ext {a b : RP3} (h1 : a.1.1 = b.1.1) (h2 : a.1.2.1 = b.1.2.1)
    (h3 : a.1.2.2 = b.1.2.2) : a = b :=
  Subtype.ext (Prod.ext h1 (Prod.ext h2 h3))

/-- The antipodal map of `S³`. -/
def negS (y : 𝕊³) : 𝕊³ := ⟨-y.1, by simp⟩

/-- The first coordinate of `-y`. -/
@[simp] lemma zc_negS (y : 𝕊³) : zc (negS y : EuclideanSpace ℝ (Fin 4)) = -zc y := by
  simp [negS, zc]; ring
/-- The second coordinate of `-y`. -/
@[simp] lemma wc_negS (y : 𝕊³) : wc (negS y : EuclideanSpace ℝ (Fin 4)) = -wc y := by
  simp [negS, wc]; ring

/-- The antipodal map is an involution. -/
lemma negS_negS (y : 𝕊³) : negS (negS y) = y := Subtype.ext (neg_neg _)

/-- The antipodal map is continuous. -/
lemma continuous_negS : Continuous negS := continuous_subtype_val.neg.subtype_mk _

/-- `qv (-y) = qv y`. -/
lemma qv_negS (y : 𝕊³) : qv (negS y) = qv y := RP3_ext (by simp [qv, ver]) (by simp [qv, ver])
  (by simp [qv, ver])

/-- `qv y = qv y'` only for `y' = ± y`. -/
lemma eq_or_eq_negS_of_qv_eq {y y' : 𝕊³} (h : qv y = qv y') : y' = y ∨ y' = negS y := by
  have h1 : zc y' ^ 2 = zc y ^ 2 := (congrArg (fun a : RP3 => a.1.1) h).symm
  have h2 : zc y' * wc y' = zc y * wc y := (congrArg (fun a : RP3 => a.1.2.1) h).symm
  have h3 : wc y' ^ 2 = wc y ^ 2 := (congrArg (fun a : RP3 => a.1.2.2) h).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with hz | hz <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with hw | hw
  · exact .inl (S3_ext hz hw)
  · rw [hz, hw] at h2
    have : zc y * wc y = 0 := by linear_combination -h2 / 2
    rcases mul_eq_zero.1 this with h0 | h0
    · exact .inr (S3_ext (by simp [hz, h0]) (by simp [hw]))
    · exact .inl (S3_ext hz (by rw [hw, h0, neg_zero]))
  · rw [hz, hw] at h2
    have : zc y * wc y = 0 := by linear_combination -h2 / 2
    rcases mul_eq_zero.1 this with h0 | h0
    · exact .inl (S3_ext (by rw [hz, h0, neg_zero]) hw)
    · exact .inr (S3_ext (by simp [hz]) (by simp [hw, h0]))
  · exact .inr (S3_ext (by simp [hz]) (by simp [hw]))

/-- `qv` is injective on every ball of radius `1`. -/
lemma injOn_qv_ball (v : 𝕊³) : InjOn qv (Metric.ball v 1) := by
  intro y hy y' hy' h
  rcases eq_or_eq_negS_of_qv_eq h with h' | h'
  · exact h'.symm
  · exfalso
    have hd : dist y y' = 2 := by
      rw [h', Subtype.dist_eq, dist_eq_norm]
      show ‖y.1 - -y.1‖ = 2
      rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, mem_sphere_zero_iff_norm.1 y.2]
      norm_num
    have := dist_triangle y v y'
    rw [Metric.mem_ball] at hy hy'
    rw [dist_comm v y'] at this
    linarith

/-- `qv` is a quotient map. -/
lemma isQuotientMap_qv : IsQuotientMap qv :=
  continuous_qv.isClosedMap.isQuotientMap continuous_qv surjective_qv

/-- `qv` is an open map. -/
lemma isOpenMap_qv : IsOpenMap qv := by
  intro U hU
  rw [← isQuotientMap_qv.isOpen_preimage]
  have : qv ⁻¹' (qv '' U) = U ∪ negS ⁻¹' U := by
    ext y
    constructor
    · rintro ⟨y', hy', h⟩
      rcases eq_or_eq_negS_of_qv_eq h with rfl | rfl
      · exact .inl hy'
      · exact .inr (by rwa [mem_preimage, negS_negS])
    · rintro (hy | hy)
      · exact ⟨y, hy, rfl⟩
      · exact ⟨negS y, hy, qv_negS y⟩
  rw [this]
  exact hU.union (hU.preimage continuous_negS)

/-- `qv` is a local homeomorphism. -/
lemma isLocalHomeomorph_qv : IsLocalHomeomorph qv := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro v
  refine ⟨Metric.ball v 1, Metric.ball_mem_nhds v one_pos, ?_⟩
  refine isOpenEmbedding_iff_continuous_injective_isOpenMap.2
    ⟨continuous_qv.comp continuous_subtype_val, fun a b h => ?_, ?_⟩
  · exact Subtype.ext (injOn_qv_ball v a.2 b.2 h)
  · exact isOpenMap_qv.comp Metric.isOpen_ball.isOpenMap_subtype_val

/-- `ℝP³` is locally connected. -/
lemma locallyConnectedSpace_RP3 : LocallyConnectedSpace RP3 :=
  isQuotientMap_qv.isCoinducing.locallyConnectedSpace

attribute [local instance] locallyConnectedSpace_RP3

/-- `a ↦ a / √‖a‖`, so that `hroot (z²) = z²/‖z‖`. -/
def hroot (a : ℂ) : ℂ := a / ((√‖a‖ : ℝ) : ℂ)

/-- `‖hroot a‖ = √‖a‖`. -/
lemma norm_hroot (a : ℂ) : ‖hroot a‖ = √‖a‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [hroot]
  · have hs : 0 < √‖a‖ := Real.sqrt_pos.2 (norm_pos_iff.2 ha)
    rw [hroot, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, div_eq_iff hs.ne',
      Real.mul_self_sqrt (norm_nonneg _)]

/-- `hroot (z²) = z²/‖z‖`. -/
lemma hroot_sq (z : ℂ) : hroot (z ^ 2) = wpow 2 z := by
  simp [hroot, wpow, norm_pow, Real.sqrt_sq (norm_nonneg z)]

/-- `hroot` is continuous, also at `0`. -/
lemma continuous_hroot : Continuous hroot := by
  rw [continuous_iff_continuousAt]
  intro a
  rcases eq_or_ne a 0 with rfl | ha
  · rw [ContinuousAt, show hroot 0 = 0 by simp [hroot], tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_hroot]
    have := (Real.continuous_sqrt.comp continuous_norm).tendsto (0 : ℂ)
    simpa [Function.comp_def] using this
  · unfold hroot
    refine continuousAt_id.div
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_norm)).continuousAt ?_
    exact_mod_cast (Real.sqrt_pos.2 (norm_pos_iff.2 ha)).ne'

/-- The first and last coordinates of a point of `ℝP³` have norms summing to `1`. -/
lemma norm_add_RP3 (x : RP3) : ‖x.1.1‖ + ‖x.1.2.2‖ = 1 := by
  obtain ⟨_, y, rfl⟩ := x
  simpa [ver, norm_pow] using norm_sq_add y

/-- The projection `ℝP³ → S³`, `(a, b, c) ↦ (a/√‖a‖, c/√‖c‖)`, i.e. `[z : w] ↦ (z²/‖z‖, w²/‖w‖)`. -/
def projH (x : RP3) : 𝕊³ := mkS (hroot x.1.1) (hroot x.1.2.2) (by
  rw [norm_hroot, norm_hroot, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _)]
  exact norm_add_RP3 x)

/-- `projH ∘ qv = P4`. -/
lemma projH_qv (y : 𝕊³) : projH (qv y) = P4 y :=
  S3_ext (by simp [projH, qv, ver, P4, hroot_sq]) (by simp [projH, qv, ver, P4, hroot_sq])

/-- The projection is continuous. -/
lemma continuous_projH : Continuous projH :=
  (continuous_vec.comp ((continuous_hroot.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_hroot.comp (continuous_snd.comp (continuous_snd.comp
      continuous_subtype_val))))).subtype_mk _

/-- A point `(a, b, c)` of `ℝP³` over `(z, w)` has `a = z‖z‖`, `c = w‖w‖` and `b² = a c`. -/
lemma coords_of_projH {a : RP3} {x : 𝕊³} (h : projH a = x) :
    a.1.1 = zc x * ‖zc x‖ ∧ a.1.2.2 = wc x * ‖wc x‖ ∧ a.1.2.1 ^ 2 = a.1.1 * a.1.2.2 := by
  obtain ⟨_, y, rfl⟩ := a
  have h' : P4 y = x := (projH_qv y).symm.trans h
  subst h'
  simp only [ver, P4, zc_mkS, wc_mkS, norm_wpow]
  refine ⟨?_, ?_, by ring⟩
  · simpa using pow_eq_wpow_mul (n := 2) (zc y)
  · simpa using pow_eq_wpow_mul (n := 2) (wc y)

/-- Over a point of the Hopf link there is exactly one point of `ℝP³`. -/
theorem existsUnique_projH (x : 𝕊³) (hx : x ∈ hopf) : ∃! a, projH a = x := by
  obtain ⟨y, hy⟩ := surjective_P4 x
  have hq : projH (qv y) = x := (projH_qv y).trans hy
  have hz : ∀ a : RP3, projH a = x → a.1.2.1 = 0 := fun a ha => by
    obtain ⟨h1, h2, h3⟩ := coords_of_projH ha
    rcases mem_hopf_iff.1 hx with h | h <;>
      exact (pow_eq_zero_iff two_ne_zero).1 (by rw [h3, h1, h2, h]; simp)
  refine ⟨qv y, hq, fun b hb => ?_⟩
  have h₁ := coords_of_projH hb
  have h₂ := coords_of_projH hq
  exact RP3_ext (h₁.1.trans h₂.1.symm) ((hz b hb).trans (hz _ hq).symm)
    (h₁.2.1.trans h₂.2.1.symm)

/-- The deck involution `(a, b, c) ↦ (a, -b, c)` of `ℝP³`, `[z : w] ↦ [z : -w]`. -/
def flipR (a : RP3) : RP3 := ⟨(a.1.1, -a.1.2.1, a.1.2.2), by
  obtain ⟨_, y, rfl⟩ := a
  exact ⟨flipW y, by simp [ver, flipW]⟩⟩

/-- The deck involution lies over the identity of `S³`. -/
lemma projH_flipR (a : RP3) : projH (flipR a) = projH a := rfl

/-- Over a point off the Hopf link there are exactly two points of `ℝP³`, `a` and `flipR a`. -/
theorem fibre_projH (x : 𝕊³) (hx : x ∉ hopf) :
    ∃ a, a.1.2.1 ≠ 0 ∧ projH ⁻¹' {x} = {a, flipR a} := by
  obtain ⟨y, hy⟩ := surjective_P4 x
  have hq : projH (qv y) = x := (projH_qv y).trans hy
  have hc := coords_of_projH hq
  have hb : (qv y).1.2.1 ≠ 0 := by
    intro h0
    have : zc x * ‖zc x‖ * (wc x * ‖wc x‖) = 0 := by
      rw [← hc.1, ← hc.2.1, ← hc.2.2, h0]; ring
    simp only [mul_eq_zero, Complex.ofReal_eq_zero, norm_eq_zero, or_self] at this
    exact hx (mem_hopf_iff.2 this.symm)
  refine ⟨qv y, hb, ?_⟩
  ext a
  simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
  constructor
  · intro ha
    have h' := coords_of_projH ha
    have hsq : a.1.2.1 ^ 2 = (qv y).1.2.1 ^ 2 := by
      rw [h'.2.2, hc.2.2, h'.1, h'.2.1, hc.1, hc.2.1]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact .inl (RP3_ext (h'.1.trans hc.1.symm) h (h'.2.1.trans hc.2.1.symm))
    · exact .inr (RP3_ext (h'.1.trans hc.1.symm) h (h'.2.1.trans hc.2.1.symm))
  · rintro (rfl | rfl)
    · exact hq
    · exact hq

/-- The deck involution moves every point with `b ≠ 0`. -/
lemma flipR_ne {a : RP3} (h : a.1.2.1 ≠ 0) : flipR a ≠ a := fun he => by
  have h' := congrArg (fun a : RP3 => a.1.2.1) he
  simp only [flipR] at h'
  exact h (by linear_combination -h' / 2)

/-- Over a point off the Hopf link there are exactly two points. -/
theorem ncard_fibre_projH (x : 𝕊³) (hx : x ∉ hopf) : (projH ⁻¹' {x}).ncard = 2 := by
  obtain ⟨a, ha, he⟩ := fibre_projH x hx
  rw [he]
  exact Set.ncard_pair (flipR_ne ha).symm

/-- The fibres of the projection are finite. -/
lemma finite_fibre_projH (y : 𝕊³) : (projH ⁻¹' {y}).Finite := by
  by_cases hy : y ∈ hopf
  · obtain ⟨a, -, ha⟩ := existsUnique_projH y hy
    exact (finite_singleton a).subset fun b hb => ha b hb
  · exact Set.finite_of_ncard_ne_zero (by rw [ncard_fibre_projH y hy]; norm_num)

/-- The points of `ℝP³` off the preimage of the Hopf link are the images of its complement. -/
lemma image_qv_hopf_compl : qv '' hopfᶜ = projH ⁻¹' hopfᶜ := by
  ext a
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_preimage, projH_qv, mem_compl_iff, P4_mem_iff]
    exact hy
  · intro ha
    obtain ⟨y, rfl⟩ := surjective_qv a
    refine ⟨y, fun h => ha ?_, rfl⟩
    rw [projH_qv]
    exact P4_mem_iff.2 h

/-- The projection is a local homeomorphism off the Hopf link. -/
lemma isLocalHomeomorphOn_projH : IsLocalHomeomorphOn projH (projH ⁻¹' hopfᶜ) := by
  rw [← image_qv_hopf_compl]
  refine IsLocalHomeomorphOn.of_comp_right ?_ isLocalHomeomorph_qv.isLocalHomeomorphOn
  rw [show projH ∘ qv = P4 from funext projH_qv]
  exact isLocalHomeomorphOn_P4

/-- `dist² = ‖Δz‖² + ‖Δw‖²` on `S³`. -/
lemma dist_sq_S3 (u v : 𝕊³) : dist u v ^ 2 = ‖zc u - zc v‖ ^ 2 + ‖wc u - wc v‖ ^ 2 := by
  have := norm_vec_sq (zc u - zc v) (wc u - wc v)
  rw [← vec_sub, vec_zc_wc, vec_zc_wc] at this
  rw [Subtype.dist_eq, dist_eq_norm, this]

/-- The swap is an isometry. -/
lemma dist_swapS (u v : 𝕊³) : dist (swapS u) (swapS v) = dist u v := by
  have h1 := dist_sq_S3 (swapS u) (swapS v)
  have h2 := dist_sq_S3 u v
  simp only [zc_swapS, wc_swapS] at h1
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [h1, h2, add_comm])

/-- Small balls about a point of the unknot are connected off the unknot. -/
lemma isConnected_ball_inter_unknot_compl (y : 𝕊³) (hy : wc y = 0) {ε : ℝ} (hε : 0 < ε) :
    IsConnected (Metric.ball y ε ∩ unknotᶜ) := by
  set a := zc y
  have ha : ‖a‖ = 1 := by
    have h1 := norm_sq_add y
    rw [hy, norm_zero] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by simpa using h1)
  set c := 1 - ε ^ 2 / 2
  rw [← range_Gm, ← image_preimage_eq_inter_range]
  refine IsConnected.image ?_ _ continuous_Gm.continuousOn
  set S : Set ℂ := Metric.ball (0 : ℂ) 1 ∩ {u | c < (u * (starRingEnd ℂ) a).re}
  have hpre : Gm ⁻¹' Metric.ball y ε = (Subtype.val ⁻¹' S) ×ˢ univ := by
    ext ⟨u, ζ⟩
    simp only [mem_preimage, Metric.mem_ball, mem_prod, mem_univ, and_true, S, mem_inter_iff,
      mem_ofPred_eq]
    rw [← sq_lt_sq₀ dist_nonneg hε.le, dist_Gm_sq u ζ hy]
    constructor
    · intro h; exact ⟨u.2, by simp only [c]; linarith⟩
    · rintro ⟨-, h⟩; simp only [c] at h; linarith
  rw [hpre]
  refine IsConnected.prod ?_ isConnected_univ
  have hS : IsConnected S := by
    refine Convex.isConnected ((convex_ball (0 : ℂ) 1).inter ?_) ?_
    · exact convex_halfSpace_gt ⟨fun u v => by simp [add_mul], fun r u => by simp; ring⟩ c
    · set t : ℝ := (max c 0 + 1) / 2
      have hc1 : c < 1 := by simp only [c]; nlinarith
      refine ⟨(t : ℂ) * a, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, ha, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_lt]
        constructor <;> simp only [t] <;> cases max_cases c 0 <;> linarith
      · show c < ((t : ℂ) * a * (starRingEnd ℂ) a).re
        rw [mul_assoc, Complex.mul_conj, ← Complex.sq_norm, ha]
        simp only [one_pow, Complex.ofReal_one, mul_one, Complex.ofReal_re, t]
        cases max_cases c 0 <;> linarith
  obtain ⟨u, hu⟩ := hS.nonempty
  refine ⟨⟨⟨u, hu.1⟩, hu⟩, ?_⟩
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  rw [Subtype.image_preimage_coe, inter_eq_right.2 (fun u hu => hu.1)]
  exact hS.isPreconnected

/-- Balls of radius `≤ 1` about a point of `{w = 0}` are connected off the Hopf link. -/
lemma isConnected_ball_hopf_of_wc (v : 𝕊³) (hw : wc v = 0) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) : IsConnected (Metric.ball v ε ∩ hopfᶜ) := by
  have : Metric.ball v ε ∩ hopfᶜ = Metric.ball v ε ∩ unknotᶜ := by
    ext u
    simp only [mem_inter_iff, mem_compl_iff, mem_hopf_iff, mem_unknot_iff, not_or,
      Metric.mem_ball]
    constructor
    · exact fun h => ⟨h.1, h.2.1⟩
    · refine fun h => ⟨h.1, h.2, fun hz => ?_⟩
      have h1 := norm_sq_add v
      rw [hw, norm_zero] at h1
      have h2 := dist_sq_S3 u v
      rw [hz, hw, zero_sub, norm_neg, sub_zero] at h2
      nlinarith [dist_nonneg (x := u) (y := v), norm_nonneg (wc u), h.1]
  rw [this]
  exact isConnected_ball_inter_unknot_compl v hw hε

/-- Balls of radius `≤ 1` about a point of the Hopf link are connected off the Hopf link. -/
lemma isConnected_ball_hopf (v : 𝕊³) (hv : v ∈ hopf) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IsConnected (Metric.ball v ε ∩ hopfᶜ) := by
  rcases mem_hopf_iff.1 hv with hw | hz
  · exact isConnected_ball_hopf_of_wc v hw hε hε1
  · have hs : Metric.ball v ε ∩ hopfᶜ = swapS ⁻¹' (Metric.ball (swapS v) ε ∩ hopfᶜ) := by
      ext u
      simp only [mem_inter_iff, mem_preimage, Metric.mem_ball, dist_swapS, mem_compl_iff,
        swapS_mem_hopf]
    rw [hs]
    exact swapH.isConnected_preimage.2
      (isConnected_ball_hopf_of_wc _ (by simp [hz]) hε hε1)

/-- Points of `ℝP³` over the Hopf link have small neighbourhoods connected off its preimage. -/
lemma hasBasis_nhds_RP3 (a : RP3) (ha : a ∈ projH ⁻¹' hopf) :
    (𝓝 a).HasBasis
      (fun V : Set RP3 => IsOpen V ∧ a ∈ V ∧ IsConnected (V ∩ projH ⁻¹' hopfᶜ)) id := by
  obtain ⟨v, rfl⟩ := surjective_qv a
  have hv : v ∈ hopf := by
    rw [mem_preimage, projH_qv, P4_mem_iff] at ha; exact ha
  refine ⟨fun s => ⟨fun hs => ?_, ?_⟩⟩
  · obtain ⟨ε, hε, hsub⟩ :=
      Metric.mem_nhds_iff.1 (continuous_qv.continuousAt.preimage_mem_nhds hs)
    have hε' : 0 < min ε 1 := lt_min hε one_pos
    refine ⟨qv '' Metric.ball v (min ε 1), ⟨isOpenMap_qv _ Metric.isOpen_ball,
      ⟨v, Metric.mem_ball_self hε', rfl⟩, ?_⟩, ?_⟩
    · have : qv '' Metric.ball v (min ε 1) ∩ projH ⁻¹' hopfᶜ =
          qv '' (Metric.ball v (min ε 1) ∩ hopfᶜ) := by
        ext b
        constructor
        · rintro ⟨⟨u, hu, rfl⟩, hb⟩
          rw [mem_preimage, projH_qv, mem_compl_iff, P4_mem_iff] at hb
          exact ⟨u, ⟨hu, hb⟩, rfl⟩
        · rintro ⟨u, ⟨hu, hu'⟩, rfl⟩
          refine ⟨⟨u, hu, rfl⟩, ?_⟩
          rw [mem_preimage, projH_qv, mem_compl_iff, P4_mem_iff]
          exact hu'
      rw [this]
      exact (isConnected_ball_hopf v hv hε' (min_le_right _ _)).image _
        continuous_qv.continuousOn
    · rintro _ ⟨u, hu, rfl⟩
      exact hsub (Metric.ball_subset_ball (min_le_left _ _) hu)
  · rintro ⟨V, ⟨hV, haV, -⟩, hVs⟩
    exact Filter.mem_of_superset (hV.mem_nhds haV) hVs

/-- `M_{2,Hopf} = ℝP³`: the double cover of `S³` branched along the Hopf link `{z w = 0}`,
`ℝP³ = S³/±1 ⊆ ℂ³` by `[z : w] ↦ (z², z w, w²)`, over `S³` by `[z : w] ↦ (z²/‖z‖, w²/‖w‖)`; two
points `[z : ±w]` over each point off the link, one over each point of it.
See more: Ohtsuki, problem list on invariants, 1.1, where `M_{2,L}` is defined. -/
def hopfDoubleCover : DoubleBranchedCover hopf where
  carrier := RP3
  proj := projH
  isBranchedCoveringOverLink :=
    BranchedCover.isBranchedCoveringOverLink_of_finite isClassicalLink_hopf continuous_projH
      (fun x => (surjective_P4 x).imp' qv fun y hy => (projH_qv y).trans hy) finite_fibre_projH
      (continuous_projH.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
        (fun y _ => finite_fibre_projH y) isLocalHomeomorphOn_projH)
      hasBasis_nhds_RP3
  ncard_fiber := ncard_fibre_projH
  existsUnique := existsUnique_projH

/-- `flipR` is continuous. -/
lemma continuous_flipR : Continuous flipR :=
  ((continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).neg.prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))).subtype_mk _

/-- `flipR` is an involution. -/
lemma flipR_flipR (a : RP3) : flipR (flipR a) = a := RP3_ext rfl (neg_neg _) rfl

/-- The deck involution as a homeomorphism of `ℝP³`. -/
def flipRH : RP3 ≃ₜ RP3 where
  toFun := flipR
  invFun := flipR
  left_inv := flipR_flipR
  right_inv := flipR_flipR
  continuous_toFun := continuous_flipR
  continuous_invFun := continuous_flipR

/-- The deck involution of `M_{2,Hopf} = ℝP³`, `[z : w] ↦ [z : -w]`: a homeomorphism over `S³`
with `h ∘ h = id` exchanging the two points of every fibre off the Hopf link. -/
theorem deck_hopfDoubleCover : ∃ h : hopfDoubleCover.carrier ≃ₜ hopfDoubleCover.carrier,
    hopfDoubleCover.proj ∘ h = hopfDoubleCover.proj ∧ (∀ y, h (h y) = y) ∧
      ∀ y, hopfDoubleCover.proj y ∉ hopf → h y ≠ y := by
  refine ⟨flipRH, funext projH_flipR, flipR_flipR, fun a ha => flipR_ne ?_⟩
  obtain ⟨b, hb, he⟩ := fibre_projH (projH a) ha
  have hmem := he.subset (show a ∈ projH ⁻¹' {projH a} from rfl)
  rcases hmem with rfl | rfl
  · exact hb
  · exact neg_ne_zero.2 hb

/-- `M_{2,Hopf} → S³` is a regular branched covering: the deck group `{1, flipR} ≅ ℤ/2` acts
transitively on the fibres. -/
theorem isRegular_hopfDoubleCover :
    IsRegularBranchedCoveringOverLink hopf hopfDoubleCover.proj where
  toIsBranchedCoveringOverLink := hopfDoubleCover.isBranchedCoveringOverLink
  exists_deck a a' ha h := by
    obtain ⟨b, -, he⟩ := fibre_projH (projH a) ha
    have h1 := he.subset (show a ∈ projH ⁻¹' {projH a} from rfl)
    have h2 := he.subset (show a' ∈ projH ⁻¹' {projH a} from h.symm)
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact ⟨Homeomorph.refl _, rfl, rfl⟩
    · exact ⟨flipRH, funext projH_flipR, rfl⟩
    · exact ⟨flipRH, funext projH_flipR, flipR_flipR _⟩
    · exact ⟨Homeomorph.refl _, rfl, rfl⟩

/-- The point `(1/√2, 1/√2)` of `S³`, off the Hopf link. -/
def midPoint : 𝕊³ := mkS (√2⁻¹ : ℝ) (√2⁻¹ : ℝ) (by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  norm_num)

/-- `M_{2,Hopf} → S³` genuinely branches; it is not a covering map. -/
theorem not_isCoveringMap_hopfDoubleCover : ¬ IsCoveringMap hopfDoubleCover.proj :=
  GoodPositionSanity.DoubleBranchedCover.not_isCoveringMap _ ⟨circ 1, .inl ⟨1, rfl⟩⟩
    ⟨midPoint, by simp [mem_hopf_iff, midPoint]⟩

/-- Separation: `M_{2,Hopf} = ℝP³` is connected, unlike the trivial cover `S³ ⊔ S³`. -/
theorem connectedSpace_hopfDoubleCover : ConnectedSpace hopfDoubleCover.carrier :=
  haveI : ConnectedSpace 𝕊³ := isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]; norm_num) 0
    zero_le_one)
  surjective_qv.connectedSpace continuous_qv

/-- `ℝP³ = S³/±1`: the quotient map identifies `y` with `-y ≠ y`, and nothing else. -/
theorem qv_eq_qv_iff (y y' : 𝕊³) : qv y = qv y' ↔ y' = y ∨ y' = negS y := by
  refine ⟨eq_or_eq_negS_of_qv_eq, ?_⟩
  rintro (rfl | rfl)
  · rfl
  · exact (qv_negS y).symm

/-- The fibres of `qv` are finite. -/
lemma finite_fibre_qv (a : RP3) : (qv ⁻¹' {a}).Finite := by
  obtain ⟨y, rfl⟩ := surjective_qv a
  exact (Set.toFinite {y, negS y}).subset fun y' h => eq_or_eq_negS_of_qv_eq h.symm

/-- `qv : S³ → ℝP³` is a covering map. -/
lemma isCoveringMap_qv : IsCoveringMap qv :=
  isCoveringMap_iff_isCoveringMapOn_univ.mpr
    (continuous_qv.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun a _ => finite_fibre_qv a) isLocalHomeomorph_qv.isLocalHomeomorphOn)

/-- `-y ≠ y` on `S³`. -/
lemma negS_ne (y : 𝕊³) : negS y ≠ y := fun h => by
  have hd : dist y (negS y) = 2 := by
    rw [Subtype.dist_eq, dist_eq_norm]
    show ‖y.1 - -y.1‖ = 2
    rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, mem_sphere_zero_iff_norm.1 y.2]
    norm_num
  rw [h, dist_self] at hd
  norm_num at hd

/-- Separation from `S³`: `M_{2,Hopf} = ℝP³` is not simply connected. A path from `y` to `-y` in
`S³` projects to a loop in `ℝP³`; were the loop null-homotopic, its lift from `y` would close. -/
theorem not_simplyConnectedSpace_hopfDoubleCover :
    ¬ SimplyConnectedSpace hopfDoubleCover.carrier := by
  intro hsc
  have : SimplyConnectedSpace RP3 := hsc
  have : PathConnectedSpace 𝕊³ := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]; norm_num) 0
      zero_le_one)
  have cov := isCoveringMap_qv
  let v : 𝕊³ := midPoint
  let γ : Path v (negS v) := PathConnectedSpace.somePath v (negS v)
  let P : Path (qv v) (qv v) := (γ.map continuous_qv).cast rfl (qv_negS v).symm
  have h := IsCoveringMap.liftPath_apply_one_eq_of_homotopicRel cov
    (SimplyConnectedSpace.paths_homotopic P (Path.refl (qv v))) v P.source rfl
  have h0 : (γ : C(I, 𝕊³)) = IsCoveringMap.liftPath cov P.toContinuousMap v P.source :=
    (IsCoveringMap.eq_liftPath_iff' cov (γ := P.toContinuousMap) (e := v) P.source).2
      ⟨rfl, γ.source⟩
  have h1 : ContinuousMap.const I v =
      IsCoveringMap.liftPath cov (Path.refl (qv v)).toContinuousMap v rfl :=
    (IsCoveringMap.eq_liftPath_iff' cov (γ := (Path.refl (qv v)).toContinuousMap) (e := v)
      rfl).2 ⟨rfl, rfl⟩
  rw [← h0, ← h1] at h
  exact negS_ne v (by simpa using h)

end HopfCover

end GoodPositionTerms

