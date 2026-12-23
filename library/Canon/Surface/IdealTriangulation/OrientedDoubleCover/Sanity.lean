/-
Tests for the branched double cover along the doubled oriented dual graph.
-/
import Canon.Surface.IdealTriangulation.OrientedDoubleCover
import Canon.Surface.IdealTriangulation.DoubleBranchedCover.Sanity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Real.Sign

/-!
# Tests for `Surface.IdealTriangulation.BranchedDoubleCover`

The projection is a double covering off the vertices of the dual graph, with one point over each
vertex, and the involution is its deck transformation.  It is a double branched cover in the
sense of `Surface.IdealTriangulation.IsDoubleBranchedCover`.  Around the centre of a hexagon the
six half-edges over the dual graph leave and enter alternately, the involution reverses them, and
over the midpoint of a glued side a half-edge which leaves one centre enters the next one.
-/

namespace Surface.IdealTriangulation.BranchedDoubleCover.Sanity

open Set Filter Topology ComplexConjugate
open BonahonTriangulationRouteModels

noncomputable section

section Triangle

/-- The product of the differences of the barycentric coordinates. -/
def diffProd (x : idealTriangle) : ℝ :=
  ((x : Fin 3 → ℝ) 0 - (x : Fin 3 → ℝ) 1) * ((x : Fin 3 → ℝ) 1 - (x : Fin 3 → ℝ) 2) *
    ((x : Fin 3 → ℝ) 2 - (x : Fin 3 → ℝ) 0)

/-- The real part of the squared root. -/
theorem hexagonSq_re (x : idealTriangle) : (hexagonSq x).re = polP x :=
  rfl

/-- The imaginary part of the squared root. -/
theorem hexagonSq_im (x : idealTriangle) : (hexagonSq x).im = -(3 * √3) * polQ x :=
  rfl

/-- The factor of the imaginary part is non-zero. -/
theorem factor_ne_zero : -(3 * √3 : ℝ) ≠ 0 := by
  simp

/-- The squared root depends continuously on the point. -/
theorem continuous_hexagonSq : Continuous hexagonSq := by
  have hc : ∀ k : Fin 3, Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) k := fun k =>
    (continuous_apply k).comp continuous_subtype_val
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  exact Complex.equivRealProdCLM.symm.continuous.comp (f := fun x : idealTriangle =>
    ((hexagonSq x).re, (hexagonSq x).im))
    (((((continuous_const.mul h0).sub continuous_const).mul
      ((continuous_const.mul h1).sub continuous_const)).mul
        ((continuous_const.mul h2).sub continuous_const)).prodMk
      (continuous_const.mul (((h0.sub h1).mul (h1.sub h2)).mul (h2.sub h0))))

/-- The squared root vanishes at the barycentre only. -/
theorem hexagonSq_eq_zero_iff (x : idealTriangle) :
    hexagonSq x = 0 ↔ x = idealTriangleBarycentre := by
  rw [Complex.ext_iff, hexagonSq_re, hexagonSq_im]
  simp only [Complex.zero_re, Complex.zero_im, mul_eq_zero, factor_ne_zero, false_or]
  rw [alg_B _ (idealTriangle_sum_three x.2)]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- The squared root is real and not positive exactly on the three segments of the dual graph. -/
theorem notMem_slitPlane_iff (x : idealTriangle) :
    hexagonSq x ∉ Complex.slitPlane ↔ ∃ k : Fin 3, (x : Fin 3 → ℝ) k = (x : Fin 3 → ℝ) (k + 1) ∧
      (x : Fin 3 → ℝ) (k + 2) ≤ (x : Fin 3 → ℝ) k := by
  have hs := idealTriangle_sum_three x.2
  rw [Complex.mem_slitPlane_iff, hexagonSq_re, hexagonSq_im]
  simp only [not_or, not_lt, not_not, mul_eq_zero, factor_ne_zero, false_or]
  constructor
  · rintro ⟨hP, hQ⟩
    obtain ⟨i, hi, hc⟩ := cube_eq_of _ hs hQ
    have hb : 0 ≤ 3 * (x : Fin 3 → ℝ) i - 1 :=
      (Odd.pow_nonneg_iff (n := 3) (by decide)).1 (by linarith)
    have := idealTriangle_sum x.2 i
    exact ⟨i, hi, by linarith⟩
  · rintro ⟨k, h1, h2⟩
    exact (pair_Γ _ hs k h1 h2).symm

/-- A square root is imaginary exactly over the segments of the dual graph. -/
theorem root_re_eq_zero_iff (p : hexagon) :
    p.1.2.re = 0 ↔ hexagonSq p.1.1 ∉ Complex.slitPlane := by
  have h : p.1.2 ^ 2 = hexagonSq p.1.1 := p.2
  constructor
  · intro h0 hs
    exact re_ne_zero_of_sq_mem (h ▸ hs) h0
  · intro hs
    by_contra h0
    refine hs ?_
    rw [← h, Complex.mem_slitPlane_iff]
    by_cases h1 : p.1.2.im = 0
    · left; simp [sq, Complex.mul_re, h1]; positivity
    · right; rw [re_im_of_sq]; simp [h0, h1]

/-- The squared roots at two glued points are conjugate. -/
theorem hexagonSq_of_sideGlued {F E : Type*} {side : F → Fin 3 → E}
    {p q : (_ : F) × idealTriangle} (h : SideGlued side p q) :
    hexagonSq q.2 = conj (hexagonSq p.2) := by
  obtain ⟨k, l, -, -, hpk, hql, h1, h2⟩ := h
  apply Complex.ext
  · rw [Complex.conj_re, hexagonSq_re, hexagonSq_re]
    fin_cases k <;> fin_cases l <;> simp at hpk hql h1 h2 <;>
      simp only [polP, hpk, hql, h1, h2] <;> ring
  · rw [Complex.conj_im, hexagonSq_im, hexagonSq_im]
    fin_cases k <;> fin_cases l <;> simp at hpk hql h1 h2 <;>
      simp only [polQ, hpk, hql, h1, h2] <;> ring

/-- Both signs of the imaginary part occur near every point of the segments of the dual graph. -/
theorem exists_tendsto_hexagonSq (x : idealTriangle) (hx : hexagonSq x ∉ Complex.slitPlane)
    (ε : ℝ) (hε : ε ≠ 0) :
    ∃ φ : ℝ → idealTriangle, Tendsto φ (𝓝[>] 0) (𝓝 x) ∧
      ∀ᶠ t in 𝓝[>] 0, 0 < ε * (hexagonSq (φ t)).im := by
  obtain ⟨i, hi, hle⟩ := (notMem_slitPlane_iff x).1 hx
  obtain ⟨y, hy⟩ := x
  change y i = y (i + 1) at hi
  change y (i + 2) ≤ y i at hle
  have hsum := idealTriangle_sum_three hy
  have hs3 := idealTriangle_sum hy i
  have hc2 : 0 ≤ y (i + 2) := idealTriangle_nonneg hy _
  have hb : 0 ≤ 3 * y i - 1 := by linarith
  set u := y i - y (i + 2)
  have hu : 0 ≤ u := by simp only [u]; linarith
  set g := ε * -(3 * √3)
  have hg : g ≠ 0 := mul_ne_zero hε factor_ne_zero
  set ς : ℝ := if 0 < g then 1 else -1
  set κ : ℝ := if u = 0 then ς else -ς
  have hκ : κ = 1 ∨ κ = -1 := by simp only [κ, ς]; split_ifs <;> simp
  set D : ℝ → ℝ := fun t => κ * min |t| (1 / 8)
  have hDb : ∀ t, -(1 / 8) ≤ D t ∧ D t ≤ 1 / 8 := fun t => by
    have h1 : 0 ≤ min |t| (1 / 8) := le_min (abs_nonneg _) (by norm_num)
    have h2 : min |t| (1 / 8) ≤ 1 / 8 := min_le_right _ _
    rcases hκ with h | h <;> simp only [D, h] <;> constructor <;> linarith
  have hDc : Continuous D := continuous_const.mul (continuous_abs.min continuous_const)
  set v : Fin 3 → ℝ := Pi.single i 1 - Pi.single (i + 1) 1
  have hpt : ∀ t, y + D t • v ∈ idealTriangle := by
    intro t
    obtain ⟨hD1, hD2⟩ := hDb t
    refine ⟨⟨fun k => ?_, ?_⟩, fun k => ?_⟩
    · fin_cases i <;> fin_cases k <;> simp [v] at hi hc2 hs3 hb ⊢ <;> linarith
    · rw [Fin.sum_univ_three]
      fin_cases i <;> simp [v] at hi hsum ⊢ <;> linarith
    · fin_cases i <;> fin_cases k <;> simp [v] at hi hc2 hs3 hb ⊢ <;> linarith
  let pt : ℝ → idealTriangle := fun t => ⟨y + D t • v, hpt t⟩
  have hptc : Continuous pt :=
    Continuous.subtype_mk (continuous_const.add (hDc.smul continuous_const)) _
  have hpt0 : pt 0 = ⟨y, hy⟩ := by
    have : D 0 = 0 := by simp [D]
    apply Subtype.ext
    simp only [pt, this, zero_smul, add_zero]
  refine ⟨pt, ?_, ?_⟩
  · have := (hptc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [hpt0] at this
  · have hm : 0 < min (1 / 8) (if u = 0 then 1 else u) := by
      refine lt_min (by norm_num) ?_
      split_ifs with h
      · norm_num
      · exact lt_of_le_of_ne hu (Ne.symm h)
    filter_upwards [Ioo_mem_nhdsGT hm] with t ⟨ht0, ht1⟩
    have hDt : D t = κ * t := by
      simp only [D, abs_of_pos ht0, min_eq_left (le_of_lt (lt_of_lt_of_le ht1 (min_le_left _ _)))]
    show 0 < ε * (-(3 * √3) * polQ (y + D t • v))
    rw [polQ_perturb y i hi, hDt]
    have e : ε * (-(3 * √3) * (2 * (κ * t) * ((κ * t) ^ 2 - u ^ 2))) =
        g * (2 * κ * t * (κ ^ 2 * t ^ 2 - u ^ 2)) := by simp only [g]; ring
    rw [e]
    have htu : u = 0 ∨ (0 < u ∧ t < u) := by
      by_cases h : u = 0
      · exact Or.inl h
      · refine Or.inr ⟨lt_of_le_of_ne hu (Ne.symm h), ?_⟩
        have := lt_of_lt_of_le ht1 (min_le_right _ _)
        rwa [if_neg h] at this
    have hgς : 0 < g * ς := by
      simp only [ς]
      split_ifs with h
      · rw [mul_one]; exact h
      · rw [mul_neg_one, neg_pos]; exact lt_of_le_of_ne (not_lt.1 h) hg
    have e2 : κ ^ 2 = 1 := by rcases hκ with h | h <;> rw [h] <;> ring
    rw [e2, one_mul]
    rcases htu with h | ⟨hu0, htu⟩
    · have hκ' : κ = ς := by simp only [κ, if_pos h]
      rw [hκ', h, show g * (2 * ς * t * (t ^ 2 - 0 ^ 2)) = (g * ς) * (2 * t ^ 3) by ring]
      exact mul_pos hgς (by positivity)
    · have hκ' : κ = -ς := by simp only [κ, if_neg hu0.ne']
      have hsq : t ^ 2 < u ^ 2 := by nlinarith
      rw [hκ', show g * (2 * -ς * t * (t ^ 2 - u ^ 2)) = (g * ς) * (2 * (t * (u ^ 2 - t ^ 2)))
        by ring]
      exact mul_pos hgς (mul_pos two_pos (mul_pos ht0 (by linarith)))

/-- Value. At the midpoint of a side, an end of the dual graph, the squared root is `-1 / 4`. -/
theorem hexagonSq_midpoint :
    (hexagonSq ⟨![0, 1 / 2, 1 / 2], ⟨⟨fun k => by fin_cases k <;> norm_num,
      by norm_num [Fin.sum_univ_three, Matrix.cons_val_two]⟩,
      fun k => by fin_cases k <;> norm_num⟩⟩).re = -1 / 4 := by
  norm_num [hexagonSq, Matrix.cons_val_two]

/-- Value. On a side, off the dual graph, the squared root is not real. -/
theorem hexagonSq_third :
    (hexagonSq ⟨![2 / 3, 1 / 3, 0], ⟨⟨fun k => by fin_cases k <;> norm_num,
      by norm_num [Fin.sum_univ_three, Matrix.cons_val_two]⟩,
      fun k => by fin_cases k <;> norm_num⟩⟩).im = 2 / 9 * √3 := by
  norm_num [hexagonSq, Matrix.cons_val_two]
  ring

end Triangle

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {T : IdealTriangulation S F E}

/-- Value. The projection forgets the square root. -/
theorem proj_mk (f : F) (p : hexagon) : proj T (mk T f p) = T.faceMap f p.1.1 :=
  rfl

/-- Value. The involution changes the sign of the square root. -/
theorem involution_mk (f : F) (p : hexagon) : involution T (mk T f p) = mk T f (negRoot p) :=
  rfl

/-- Every point is a point of a hexagon. -/
theorem exists_mk_eq (y : T.BranchedDoubleCover) : ∃ f p, mk T f p = y :=
  Quot.inductionOn y fun p => ⟨p.1, p.2, rfl⟩

/-- Property. The involution is its own inverse. -/
theorem involution_involution (y : T.BranchedDoubleCover) :
    involution T (involution T y) = y :=
  (involution T).left_inv y

/-- Property. The involution is a deck transformation. -/
theorem proj_involution (y : T.BranchedDoubleCover) : proj T (involution T y) = proj T y := by
  obtain ⟨f, p, rfl⟩ := exists_mk_eq y
  rfl

/-- Property. On the hexagon the involution moves every point off the centre. -/
theorem negRoot_ne_self (p : hexagon) (hp : p.1.2 ≠ 0) : negRoot p ≠ p := fun h =>
  hp (neg_eq_self.1 (congrArg (fun r : hexagon => r.1.2) h))

/-- Property. The projection is onto. -/
theorem surjective_proj : Function.Surjective (proj T) := by
  intro s
  obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq s
  exact ⟨mk T f ⟨(x, csqrt (hexagonSq x)), csqrt_sq _⟩, rfl⟩

/-- Property. Two points over one point of the surface are equal or exchanged by the
involution: the projection has degree two. -/
theorem eq_or_eq_involution {y y' : T.BranchedDoubleCover} (h : proj T y = proj T y') :
    y' = y ∨ y' = involution T y := by
  obtain ⟨f, p, rfl⟩ := exists_mk_eq y
  obtain ⟨g, q, rfl⟩ := exists_mk_eq y'
  rcases T.faceMap_eq_faceMap_iff.1 h with ⟨rfl, hx⟩ | hg
  · rcases sq_eq_or (s := hexagonSq) p q hx with hu | hu
    · exact Or.inl (congrArg (mk T f) (Subtype.ext (Prod.ext hx.symm hu)))
    · exact Or.inr (congrArg (mk T f) (Subtype.ext (Prod.ext hx.symm hu)))
  · have hp : (conj p.1.2) ^ 2 = hexagonSq q.1.1 :=
      (map_pow conj _ 2).symm.trans ((congrArg conj p.2).trans (hexagonSq_of_sideGlued hg).symm)
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (q.2.trans hp.symm) with hu | hu
    · exact Or.inl (Quot.sound (show HexagonGlued T.side ⟨f, p⟩ ⟨g, q⟩ from ⟨hg, hu⟩)).symm
    · exact Or.inr (Quot.sound (show HexagonGlued T.side ⟨f, negRoot p⟩ ⟨g, q⟩ from
        ⟨hg, hu.trans (map_neg conj p.1.2).symm⟩)).symm

/-- The real part of the square root, a function on the cover. -/
def reRoot (y : T.BranchedDoubleCover) : ℝ :=
  Quot.lift (fun p : (_ : F) × hexagon => p.2.1.2.re)
    (fun _ _ h => by rw [h.2, Complex.conj_re]) y

/-- The real part of the square root is continuous. -/
theorem continuous_reRoot : Continuous (reRoot (T := T)) :=
  continuous_quot_lift _ (continuous_sigma fun _ => Complex.continuous_re.comp
    (continuous_snd.comp continuous_subtype_val))

/-- The real part changes its sign under the involution. -/
theorem reRoot_involution (y : T.BranchedDoubleCover) :
    reRoot (involution T y) = -reRoot y := by
  obtain ⟨f, p, rfl⟩ := exists_mk_eq y
  exact Complex.neg_re _

open scoped Classical in
/-- The sign of a side with respect to a chosen side `o`: `1` for `o`, `-1` for another side
on the same edge, `0` for the sides on the other edges. -/
def sideSign (o : F × Fin 3) (f : F) (k : Fin 3) : ℝ :=
  if (f, k) = o then 1 else if T.side f k = T.side o.1 o.2 then -1 else 0

/-- A function on the triangle that is positive on the segment to the midpoint of the side `k`,
away from the barycentre, and zero on the other sides. -/
def bump (k : Fin 3) (x : idealTriangle) : ℝ :=
  max 0 (min ((x : Fin 3 → ℝ) k) ((x : Fin 3 → ℝ) (k + 1)) - (x : Fin 3 → ℝ) (k + 2))

/-- Two glued sides have opposite signs. -/
theorem sideSign_add (o : F × Fin 3) {f g : F} {k l : Fin 3} (hne : (f, k) ≠ (g, l))
    (hs : T.side f k = T.side g l) : sideSign (T := T) o g l = -sideSign (T := T) o f k := by
  unfold sideSign
  by_cases h1 : (f, k) = o
  · subst h1
    rw [if_pos rfl, if_neg (Ne.symm hne), if_pos hs.symm]
  by_cases h2 : (g, l) = o
  · subst h2
    rw [if_pos rfl, if_neg hne, if_pos hs, neg_neg]
  rw [if_neg h1, if_neg h2, ← hs]
  split_ifs with h3
  · rcases T.side_le_two (f, k) (g, l) o hs (hs.symm.trans h3) with h | h | h
    · exact absurd h hne
    · exact absurd h h2
    · exact absurd h h1
  · simp

/-- The odd function supported along one edge, on a hexagon. -/
def edgeTerm (o : F × Fin 3) (p : (_ : F) × hexagon) : ℝ :=
  ∑ k : Fin 3, sideSign (T := T) o p.1 k * bump k p.2.1.1 * p.2.1.2.im

/-- On a side only the bump of that side is non-zero. -/
theorem bump_eq_zero_of_side {x : idealTriangle} {k m : Fin 3}
    (hk : (x : Fin 3 → ℝ) (k + 2) = 0) (hm : m ≠ k) : bump m x = 0 := by
  have n0 := idealTriangle_nonneg x.2 0
  have n1 := idealTriangle_nonneg x.2 1
  have n2 := idealTriangle_nonneg x.2 2
  apply max_eq_left
  fin_cases m <;> fin_cases k <;> simp at hm hk n0 n1 n2 ⊢ <;> simp [hk, n0, n1, n2]

/-- The function along an edge agrees on glued points of two hexagons. -/
theorem edgeTerm_eq_of_glued (o : F × Fin 3) {p q : (_ : F) × hexagon}
    (h : HexagonGlued T.side p q) : edgeTerm (T := T) o p = edgeTerm (T := T) o q := by
  obtain ⟨⟨k, l, hne, hs, hpk, hql, h1, h2⟩, hu⟩ := h
  change (p.2.1.1 : Fin 3 → ℝ) (k + 2) = 0 at hpk
  change (q.2.1.1 : Fin 3 → ℝ) (l + 2) = 0 at hql
  unfold edgeTerm
  rw [Finset.sum_eq_single k (fun m _ hm => by rw [bump_eq_zero_of_side hpk hm]; ring) (by simp),
    Finset.sum_eq_single l (fun m _ hm => by rw [bump_eq_zero_of_side hql hm]; ring) (by simp)]
  have hb : bump l q.2.1.1 = bump k p.2.1.1 := by
    change (q.2.1.1 : Fin 3 → ℝ) l = (p.2.1.1 : Fin 3 → ℝ) (k + 1) at h1
    change (q.2.1.1 : Fin 3 → ℝ) (l + 1) = (p.2.1.1 : Fin 3 → ℝ) k at h2
    simp only [bump, h1, h2, hpk, hql, min_comm]
  have hsign : sideSign (T := T) o q.1 l = -sideSign (T := T) o p.1 k := sideSign_add o hne hs
  rw [hsign, hb, hu, Complex.conj_im]
  ring

/-- The odd function supported along the edge of the side `o`. -/
def edgeFunction (o : F × Fin 3) (y : T.BranchedDoubleCover) : ℝ :=
  Quot.lift (edgeTerm (T := T) o) (fun _ _ h => edgeTerm_eq_of_glued o h) y

/-- The function along an edge is continuous. -/
theorem continuous_edgeFunction (o : F × Fin 3) : Continuous (edgeFunction (T := T) o) := by
  have hc : ∀ k : Fin 3, Continuous fun p : hexagon => (p.1.1 : Fin 3 → ℝ) k := fun k =>
    (continuous_apply k).comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val))
  have hi : Continuous fun p : hexagon => p.1.2.im :=
    Complex.continuous_im.comp (continuous_snd.comp continuous_subtype_val)
  refine continuous_quot_lift _ (continuous_sigma fun f => ?_)
  simp only [edgeTerm, bump]
  fun_prop

/-- The function along an edge changes its sign under the involution. -/
theorem edgeFunction_involution (o : F × Fin 3) (y : T.BranchedDoubleCover) :
    edgeFunction o (involution T y) = -edgeFunction o y := by
  obtain ⟨f, p, rfl⟩ := exists_mk_eq y
  show edgeTerm (T := T) o ⟨f, negRoot p⟩ = -edgeTerm (T := T) o ⟨f, p⟩
  simp [edgeTerm, negRoot, Finset.sum_neg_distrib]

/-- At a point which does not lie over a vertex of the dual graph some continuous odd function
is not zero. -/
theorem exists_odd {y : T.BranchedDoubleCover} (hy : proj T y ∉ T.dualVertexSet) :
    ∃ φ : T.BranchedDoubleCover → ℝ, Continuous φ ∧ (∀ z, φ (involution T z) = -φ z) ∧
      φ y ≠ 0 := by
  obtain ⟨f, p, rfl⟩ := exists_mk_eq y
  by_cases h : p.1.2.re = 0
  swap
  · exact ⟨reRoot, continuous_reRoot, reRoot_involution, h⟩
  have hx : p.1.1 ≠ idealTriangleBarycentre := fun e =>
    hy ((DoubleBranchedCoverSanity.faceMap_mem_dualVertexSet_iff T f _).2 e)
  have him : p.1.2.im ≠ 0 := fun h1 => hx ((hexagonSq_eq_zero_iff _).1 (by
    rw [← p.2, show p.1.2 = 0 from Complex.ext h h1]; ring))
  obtain ⟨k, hk, hle⟩ := (notMem_slitPlane_iff _).1 ((root_re_eq_zero_iff p).1 h)
  have hlt : (p.1.1 : Fin 3 → ℝ) (k + 2) < (p.1.1 : Fin 3 → ℝ) k := by
    refine lt_of_le_of_ne hle fun e => hx (Subtype.ext (funext fun j => ?_))
    have hs := idealTriangle_sum p.1.1.2 k
    rw [idealTriangleBarycentre]
    fin_cases k <;> fin_cases j <;> simp at hk e hs ⊢ <;> linarith
  refine ⟨edgeFunction (f, k), continuous_edgeFunction _, edgeFunction_involution _, ?_⟩
  show edgeTerm (T := T) (f, k) ⟨f, p⟩ ≠ 0
  have hb : ∀ m ≠ k, bump m p.1.1 = 0 := by
    intro m hm
    apply max_eq_left
    fin_cases m <;> fin_cases k <;> simp at hm hk hle ⊢ <;> simp [hk]
  unfold edgeTerm
  rw [Finset.sum_eq_single k (fun m _ hm => by rw [hb m hm]; ring) (by simp), sideSign,
    if_pos rfl, bump, ← hk, min_self, max_eq_right (by linarith)]
  exact mul_ne_zero (mul_ne_zero one_ne_zero (sub_ne_zero.2 hlt.ne')) him

/-- Property. The involution fixes exactly the points over the vertices of the dual graph: the
covering is branched there and only there. -/
theorem involution_eq_self_iff (y : T.BranchedDoubleCover) :
    involution T y = y ↔ proj T y ∈ T.dualVertexSet := by
  constructor
  · intro h
    by_contra hy
    obtain ⟨φ, -, hodd, hne⟩ := exists_odd hy
    have := hodd y
    rw [h] at this
    exact hne (by linarith)
  · obtain ⟨f, p, rfl⟩ := exists_mk_eq y
    intro h
    have hx := (DoubleBranchedCoverSanity.faceMap_mem_dualVertexSet_iff T f _).1 h
    have hu : p.1.2 = 0 := by
      have e : p.1.2 ^ 2 = hexagonSq p.1.1 := p.2
      rw [(hexagonSq_eq_zero_iff _).2 hx] at e
      exact pow_eq_zero_iff two_ne_zero |>.1 e
    exact congrArg (mk T f) (Subtype.ext (Prod.ext rfl (show -p.1.2 = p.1.2 by rw [hu, neg_zero])))

/-- The projection is a quotient map. -/
theorem isQuotientMap_proj : IsQuotientMap (proj T) := by
  let G : (_ : F) × hexagon → (_ : F) × idealTriangle := Sigma.map id fun _ p => p.1.1
  have hGc : Continuous G := continuous_sigma fun _ => continuous_sigmaMk.comp
    (continuous_fst.comp continuous_subtype_val)
  have hGs : Function.Surjective G := fun ⟨f, x⟩ =>
    ⟨⟨f, ⟨(x, csqrt (hexagonSq x)), csqrt_sq _⟩⟩, rfl⟩
  have hGm : IsClosedMap G := by
    intro C hC
    rw [isClosed_sigma_iff]
    intro f
    convert isClosedMap_sqProj continuous_hexagonSq _ (hC.preimage (continuous_sigmaMk (i := f)))
      using 1
    ext x
    constructor
    · rintro ⟨⟨g, p⟩, hp, he⟩
      obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.1 he
      exact ⟨p, hp, eq_of_heq hx⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨f, p⟩, hp, rfl⟩
  have hS : IsQuotientMap fun q : (_ : F) × idealTriangle => T.faceMap q.1 q.2 :=
    T.toHomeomorph.isQuotientMap.comp isQuotientMap_quot_mk
  exact IsQuotientMap.of_comp (f := Quot.mk (HexagonGlued T.side)) (g := proj T)
    continuous_quot_mk (proj T).continuous (hS.comp (hGm.isQuotientMap hGc hGs))

/-- The points over the image of a set are its points and their images under the involution. -/
theorem preimage_image_proj (C : Set T.BranchedDoubleCover) :
    proj T ⁻¹' (proj T '' C) = C ∪ involution T ⁻¹' C := by
  ext y
  constructor
  · rintro ⟨z, hz, he⟩
    rcases eq_or_eq_involution he with h | h
    · exact Or.inl (h ▸ hz)
    · exact Or.inr (show involution T y ∈ C by rwa [h, involution_involution])
  · rintro (h | h)
    · exact ⟨y, h, rfl⟩
    · exact ⟨_, h, proj_involution y⟩

/-- Property. The projection is open. -/
theorem isOpenMap_proj : IsOpenMap (proj T) := fun U hU => by
  rw [← isQuotientMap_proj.isOpen_preimage, preimage_image_proj]
  exact hU.union (hU.preimage (involution T).continuous)

/-- Property. The projection is closed: the sheets come together at the branch points. -/
theorem isClosedMap_proj : IsClosedMap (proj T) := fun C hC => by
  rw [← isQuotientMap_proj.isClosed_preimage, preimage_image_proj]
  exact hC.union (hC.preimage (involution T).continuous)

/-- Property. Off the vertices of the dual graph the projection is a covering map. -/
theorem isCoveringMapOn_proj : IsCoveringMapOn (proj T) T.dualVertexSetᶜ := by
  intro s hs
  obtain ⟨y, rfl⟩ := surjective_proj (T := T) s
  obtain ⟨φ₀, hc₀, hodd₀, hne⟩ := exists_odd hs
  obtain ⟨φ, hc, hodd, hpos⟩ : ∃ φ : T.BranchedDoubleCover → ℝ, Continuous φ ∧
      (∀ z, φ (involution T z) = -φ z) ∧ 0 < φ y := by
    rcases hne.lt_or_gt with h | h
    · exact ⟨fun z => -φ₀ z, hc₀.neg, fun z => by simp [hodd₀], by linarith⟩
    · exact ⟨φ₀, hc₀, hodd₀, h⟩
  set V := {z | 0 < φ z}
  set W := proj T '' V
  have hV : IsOpen V := isOpen_lt continuous_const hc
  have hW : IsOpen W := isOpenMap_proj V hV
  have hne0 : ∀ z, proj T z ∈ W → φ z ≠ 0 := by
    rintro z ⟨v, hv, he⟩ h0
    rcases eq_or_eq_involution he with h | h
    · exact hv.ne' (h ▸ h0)
    · rw [h, hodd] at h0
      exact hv.ne' (neg_eq_zero.1 h0)
  let b : proj T ⁻¹' W → Bool := fun z => decide (0 < φ z.1)
  have hb : Continuous b := by
    refine (IsLocallyConstant.iff_isOpen_fiber.2 fun c => ?_).continuous
    have e : b ⁻¹' {c} = {z | 0 < (if c then 1 else -1) * φ z.1} := by
      ext z
      have := hne0 z.1 z.2
      rcases this.lt_or_gt with h | h <;> cases c <;> simp [b, h, h.not_gt]
    rw [e]
    exact isOpen_lt continuous_const (continuous_const.mul (hc.comp continuous_subtype_val))
  let g : proj T ⁻¹' W → W × Bool := fun z => (⟨proj T z.1, z.2⟩, b z)
  have hgc : Continuous g :=
    (((proj T).continuous.comp continuous_subtype_val).subtype_mk _).prodMk hb
  have hgi : Function.Injective g := by
    intro z z' h
    have h1 : proj T z.1 = proj T z'.1 := congrArg (fun w => (w.1 : S)) h
    have h2 : decide (0 < φ z.1) = decide (0 < φ z'.1) := congrArg Prod.snd h
    rcases eq_or_eq_involution h1 with e | e
    · exact Subtype.ext e.symm
    · exfalso
      have := hne0 z.1 z.2
      rw [e, hodd] at h2
      rcases this.lt_or_gt with h | h <;> simp [h, h.not_gt] at h2
  have hgs : Function.Surjective g := by
    rintro ⟨⟨w, hw⟩, c⟩
    obtain ⟨v, hv, rfl⟩ := hw
    cases c
    · refine ⟨⟨involution T v, show proj T (involution T v) ∈ W by
        rw [proj_involution]; exact ⟨v, hv, rfl⟩⟩, Prod.ext (Subtype.ext (proj_involution v)) ?_⟩
      simp [g, b, hodd, le_of_lt (show 0 < φ v from hv)]
    · exact ⟨⟨v, ⟨v, hv, rfl⟩⟩, Prod.ext rfl (decide_eq_true hv)⟩
  have hgo : IsOpenMap g := by
    intro U hU
    have key : g '' U = ⋃ c : Bool, ((fun w : W => (w : S)) ⁻¹'
        (proj T '' (Subtype.val '' (U ∩ b ⁻¹' {c})))) ×ˢ {c} := by
      ext ⟨w, c⟩
      constructor
      · rintro ⟨z, hz, he⟩
        refine Set.mem_iUnion.2 ⟨c, ⟨z.1, ⟨z, ⟨hz, congrArg Prod.snd he⟩, rfl⟩, ?_⟩, rfl⟩
        exact congrArg (fun w => (w.1 : S)) he
      · intro h
        obtain ⟨c', ⟨_, ⟨z, ⟨hz, hbz⟩, rfl⟩, he⟩, hc'⟩ := Set.mem_iUnion.1 h
        exact ⟨z, hz, Prod.ext (Subtype.ext he) (hbz.trans (Eq.symm hc'))⟩
    rw [key]
    exact isOpen_iUnion fun c => ((isOpenMap_proj _ ((hW.preimage (proj T).continuous
      |>.isOpenMap_subtype_val) _ (hU.inter ((isOpen_discrete _).preimage hb)))).preimage
        continuous_subtype_val).prod (isOpen_discrete _)
  exact (show IsEvenlyCovered (proj T) (proj T y) Bool from ⟨inferInstance, W, ⟨y, hpos, rfl⟩, hW,
    hW.preimage (proj T).continuous,
    (Equiv.ofBijective g ⟨hgi, hgs⟩).toHomeomorphOfContinuousOpen hgc hgo,
    fun _ => rfl⟩).to_isEvenlyCovered_preimage

/-- A point lies over the dual graph exactly where the square root is imaginary. -/
theorem proj_mem_dualGraph_iff (y : T.BranchedDoubleCover) :
    proj T y ∈ T.dualGraph ↔ reRoot y = 0 := by
  obtain ⟨f, p, rfl⟩ := exists_mk_eq y
  exact (DoubleBranchedCoverSanity.faceMap_mem_dualGraph_iff T f _).trans
    ((notMem_slitPlane_iff _).symm.trans (root_re_eq_zero_iff p).symm)

/-- Property and link. The cover is the double branched cover of the triangulated surface: a
two-sheeted covering off the vertices, one point over each vertex, sheets exchanged along the
edges of the dual graph. -/
theorem isDoubleBranchedCover_proj : T.IsDoubleBranchedCover (proj T) := by
  refine ⟨isCoveringMapOn_proj, isClosedMap_proj, fun s hs => ?_, fun s hs => ?_,
    fun y => if 0 < reRoot y.1 then 0 else 1, ?_, ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := surjective_proj (T := T) s
    have hne : y ≠ involution T y := fun h => hs ((involution_eq_self_iff y).1 h.symm)
    have e : proj T ⁻¹' {proj T y} = {y, involution T y} := by
      ext y'
      constructor
      · exact fun h => eq_or_eq_involution (Eq.symm h)
      · rintro (rfl | rfl)
        · rfl
        · exact proj_involution y
    rw [e, Set.ncard_pair hne]
  · obtain ⟨y, rfl⟩ := surjective_proj (T := T) s
    refine ⟨y, rfl, fun y' h => ?_⟩
    rcases eq_or_eq_involution h.symm with h | h
    · exact h
    · rw [h, (involution_eq_self_iff y).2 hs]
  · have hc : Continuous fun y : proj T ⁻¹' T.dualGraphᶜ => reRoot y.1 :=
      continuous_reRoot.comp continuous_subtype_val
    refine IsLocallyConstant.iff_exists_open _ |>.2 fun y => ?_
    have hy : reRoot y.1 ≠ 0 := fun h => y.2 ((proj_mem_dualGraph_iff y.1).2 h)
    rcases hy.lt_or_gt with h | h
    · exact ⟨{z | reRoot z.1 < 0}, isOpen_lt hc continuous_const, h,
        fun z (hz : reRoot z.1 < 0) => by simp [h.not_gt, hz.not_gt]⟩
    · exact ⟨{z | 0 < reRoot z.1}, isOpen_lt continuous_const hc, h,
        fun z (hz : 0 < reRoot z.1) => by simp [h, hz]⟩
  · intro y y' h hsheet
    rcases eq_or_eq_involution h with e | e
    · exact Subtype.ext e.symm
    · exfalso
      have hy : reRoot y.1 ≠ 0 := fun h => y.2 ((proj_mem_dualGraph_iff y.1).2 h)
      simp only [e, reRoot_involution] at hsheet
      rcases hy.lt_or_gt with h | h <;> simp [h, h.not_gt] at hsheet
  · intro y hy i
    obtain ⟨f, p, rfl⟩ := exists_mk_eq y
    have hΓ : ∀ x : idealTriangle,
        x ∈ {x | hexagonSq x ∉ Complex.slitPlane} ↔ hexagonSq x ∉ Complex.slitPlane :=
      fun _ => Iff.rfl
    have h := mem_closure_sqSheet continuous_hexagonSq hΓ
      (fun x hx => exists_tendsto_hexagonSq x hx) p
      ((root_re_eq_zero_iff p).1 ((proj_mem_dualGraph_iff _).1 hy)) i
    refine closure_mono ?_ (image_closure_subset_closure_image
      (f := mk T f) (continuous_quot_mk.comp continuous_sigmaMk) (mem_image_of_mem _ h))
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    refine ⟨⟨mk T f q.1, fun hm => q.2 ((root_re_eq_zero_iff q.1).1
      ((proj_mem_dualGraph_iff _).1 hm))⟩, ?_, rfl⟩
    exact hq

section Retraction

/-- The denominator in the retraction of the triangle onto the dual graph. -/
def retractDenom (x : idealTriangle) : ℝ :=
  2 - 2 * max (max ((x : Fin 3 → ℝ) 0) ((x : Fin 3 → ℝ) 1)) ((x : Fin 3 → ℝ) 2) -
    min (min ((x : Fin 3 → ℝ) 0) ((x : Fin 3 → ℝ) 1)) ((x : Fin 3 → ℝ) 2)

/-- The coordinates of the point of the dual graph to which a point is retracted. -/
def retractEnd (x : idealTriangle) (j : Fin 3) : ℝ :=
  1 / 3 + (bump 0 x + bump 1 x + bump 2 x) / (3 * retractDenom x) - bump (j + 1) x / retractDenom x

/-- In every triangle some vertex has the least coordinate. -/
theorem exists_min (x : idealTriangle) :
    ∃ k : Fin 3, (x : Fin 3 → ℝ) (k + 2) ≤ min ((x : Fin 3 → ℝ) k) ((x : Fin 3 → ℝ) (k + 1)) := by
  obtain ⟨j, hj⟩ := Finite.exists_min fun i => (x : Fin 3 → ℝ) i
  exact ⟨j + 1, le_min (by simpa [add_assoc] using hj (j + 1))
    (by simpa [add_assoc] using hj (j + 1 + 1))⟩

/-- The retraction in terms of the least coordinate. -/
theorem retract_eq {x : idealTriangle} {k : Fin 3}
    (hk : (x : Fin 3 → ℝ) (k + 2) ≤ min ((x : Fin 3 → ℝ) k) ((x : Fin 3 → ℝ) (k + 1))) :
    ∃ d, 0 ≤ d ∧ d ≤ 1 / 2 ∧ 0 < retractDenom x ∧
      d * retractDenom x =
        min ((x : Fin 3 → ℝ) k) ((x : Fin 3 → ℝ) (k + 1)) - (x : Fin 3 → ℝ) (k + 2) ∧
      retractDenom x =
        2 * min ((x : Fin 3 → ℝ) k) ((x : Fin 3 → ℝ) (k + 1)) + (x : Fin 3 → ℝ) (k + 2) ∧
      retractEnd x k = 1 / 3 + d / 3 ∧ retractEnd x (k + 1) = 1 / 3 + d / 3 ∧
      retractEnd x (k + 2) = 1 / 3 - 2 * d / 3 := by
  have hs := idealTriangle_sum x.2 k
  have n2 := idealTriangle_nonneg x.2 (k + 2)
  have hne : ∀ i, (x : Fin 3 → ℝ) i ≠ 1 := x.2.2
  have hk0 : (x : Fin 3 → ℝ) (k + 2) ≤ (x : Fin 3 → ℝ) k := hk.trans (min_le_left _ _)
  have hk1 : (x : Fin 3 → ℝ) (k + 2) ≤ (x : Fin 3 → ℝ) (k + 1) := hk.trans (min_le_right _ _)
  have hD : retractDenom x =
      2 * min ((x : Fin 3 → ℝ) k) ((x : Fin 3 → ℝ) (k + 1)) + (x : Fin 3 → ℝ) (k + 2) := by
    have hmin : min (min ((x : Fin 3 → ℝ) 0) ((x : Fin 3 → ℝ) 1)) ((x : Fin 3 → ℝ) 2) =
        (x : Fin 3 → ℝ) (k + 2) := by
      refine le_antisymm ?_ ?_
      · fin_cases k <;> simp
      · fin_cases k <;> simp at hk0 hk1 ⊢ <;> simp [hk0, hk1]
    have hmax : max (max ((x : Fin 3 → ℝ) 0) ((x : Fin 3 → ℝ) 1)) ((x : Fin 3 → ℝ) 2) =
        max ((x : Fin 3 → ℝ) k) ((x : Fin 3 → ℝ) (k + 1)) := by
      fin_cases k <;> simp at hk0 hk1 ⊢
      · exact Or.inl hk0
      · rw [max_assoc, max_eq_right (le_max_of_le_left hk0)]
      · rw [max_comm ((x : Fin 3 → ℝ) 0) ((x : Fin 3 → ℝ) 1), max_assoc,
          max_eq_right (le_max_of_le_right hk0), max_comm]
    unfold retractDenom
    rw [hmin, hmax]
    linarith [max_add_min ((x : Fin 3 → ℝ) k) ((x : Fin 3 → ℝ) (k + 1))]
  have hpos : 0 < retractDenom x := by
    rw [hD]
    by_contra h
    have e2 : (x : Fin 3 → ℝ) (k + 2) = 0 := by linarith
    rcases le_total ((x : Fin 3 → ℝ) k) ((x : Fin 3 → ℝ) (k + 1)) with h' | h'
    · rw [min_eq_left h'] at h
      exact hne (k + 1) (by linarith)
    · rw [min_eq_right h'] at h
      exact hne k (by linarith)
  have b0 : bump k x =
      min ((x : Fin 3 → ℝ) k) ((x : Fin 3 → ℝ) (k + 1)) - (x : Fin 3 → ℝ) (k + 2) :=
    max_eq_right (sub_nonneg.2 hk)
  have b1 : bump (k + 1) x = 0 := by
    refine max_eq_left ?_
    simp only [add_assoc, show (1 + 1 : Fin 3) = 2 from rfl, show (1 + 2 : Fin 3) = 0 from rfl,
      add_zero]
    linarith [min_le_right ((x : Fin 3 → ℝ) (k + 1)) ((x : Fin 3 → ℝ) (k + 2))]
  have b2 : bump (k + 2) x = 0 := by
    refine max_eq_left ?_
    simp only [add_assoc, show (2 + 1 : Fin 3) = 0 from rfl, show (2 + 2 : Fin 3) = 1 from rfl,
      add_zero]
    linarith [min_le_left ((x : Fin 3 → ℝ) (k + 2)) ((x : Fin 3 → ℝ) k)]
  have bsum : bump 0 x + bump 1 x + bump 2 x =
      bump k x + bump (k + 1) x + bump (k + 2) x := by
    fin_cases k <;> simp <;> ring
  refine ⟨bump k x / retractDenom x, div_nonneg (le_max_left _ _) hpos.le, ?_, hpos,
    by rw [div_mul_cancel₀ _ hpos.ne', b0], hD, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hpos, b0, hD]
    linarith
  all_goals
    simp only [retractEnd, bsum, add_assoc, show (1 + 1 : Fin 3) = 2 from rfl,
      show (2 + 1 : Fin 3) = 0 from rfl, add_zero, b1, b2]
    ring

/-- The end of the retraction is a point of the triangle off the vertices. -/
theorem retractEnd_mem (x : idealTriangle) :
    (∀ j, 0 ≤ retractEnd x j ∧ retractEnd x j ≤ 1 / 2) ∧
      retractEnd x 0 + retractEnd x 1 + retractEnd x 2 = 1 := by
  obtain ⟨k, hk⟩ := exists_min x
  obtain ⟨d, h0, h1, -, -, -, e0, e1, e2⟩ := retract_eq hk
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j <;> fin_cases k <;> simp at e0 e1 e2 ⊢ <;> constructor <;> linarith
  · fin_cases k <;> simp at e0 e1 e2 ⊢ <;> linarith

/-- The retraction of the triangle onto the dual graph, along straight segments. -/
def retractPoint (t : unitInterval) (x : idealTriangle) : idealTriangle :=
  ⟨fun j => (1 - (t : ℝ)) * (x : Fin 3 → ℝ) j + (t : ℝ) * retractEnd x j, by
    obtain ⟨he, hsum⟩ := retractEnd_mem x
    have hs := idealTriangle_sum_three x.2
    have ht0 := t.2.1
    have ht1 := t.2.2
    refine ⟨⟨fun j => ?_, ?_⟩, fun j h => ?_⟩
    · have := idealTriangle_nonneg x.2 j
      have := (he j).1
      nlinarith
    · rw [Fin.sum_univ_three]
      linear_combination (1 - (t : ℝ)) * hs + (t : ℝ) * hsum
    · have hle : (x : Fin 3 → ℝ) j ≤ 1 := stdSimplex.le_one ⟨_, x.2.1⟩ j
      have hlt : (x : Fin 3 → ℝ) j < 1 := lt_of_le_of_ne hle (x.2.2 j)
      have := (he j).2
      rcases eq_or_lt_of_le ht1 with e | e <;> nlinarith⟩

/-- The points of the dual graph stay, and the retraction ends on the dual graph. -/
theorem retractPoint_dualGraph (t : unitInterval) (x : idealTriangle) :
    hexagonSq (retractPoint 1 x) ∉ Complex.slitPlane ∧
      (hexagonSq x ∉ Complex.slitPlane → retractPoint t x = x) := by
  constructor
  · obtain ⟨k, hk⟩ := exists_min x
    obtain ⟨d, h0, -, -, -, -, e0, e1, e2⟩ := retract_eq hk
    refine (notMem_slitPlane_iff _).2 ⟨k, ?_, ?_⟩ <;> simp [retractPoint, e0, e1, e2] <;> linarith
  · intro hx
    obtain ⟨k, h1, h2⟩ := (notMem_slitPlane_iff x).1 hx
    obtain ⟨d, -, -, -, hd, hD, e0, e1, e2⟩ :=
      retract_eq (x := x) (k := k) (le_min h2 (h2.trans_eq h1))
    have hs := idealTriangle_sum x.2 k
    rw [← h1, min_self] at hd hD
    rw [show retractDenom x = 1 by linarith, mul_one] at hd
    apply Subtype.ext
    funext j
    show (1 - (t : ℝ)) * (x : Fin 3 → ℝ) j + (t : ℝ) * retractEnd x j = (x : Fin 3 → ℝ) j
    have key : retractEnd x j = (x : Fin 3 → ℝ) j := by
      fin_cases k <;> fin_cases j <;> simp at h1 hs hd e0 e1 e2 ⊢ <;> linarith
    rw [key]
    ring

/-- The two polynomials in the differences from the coordinate `k + 2`. -/
theorem pol_eq (y : Fin 3 → ℝ) (k : Fin 3) (hy : y 0 + y 1 + y 2 = 1) :
    polQ y = -((y k - y (k + 1)) * (y k - y (k + 2)) * (y (k + 1) - y (k + 2))) ∧
    polP y = (2 * (y k - y (k + 2)) - (y (k + 1) - y (k + 2))) *
      (2 * (y (k + 1) - y (k + 2)) - (y k - y (k + 2))) *
      (-(y k - y (k + 2)) - (y (k + 1) - y (k + 2))) := by
  have h2 : y 2 = 1 - y 0 - y 1 := by linarith
  fin_cases k <;> simp [polQ, polP, h2] <;> constructor <;> ring

/-- Along the retraction the imaginary part of the squared root does not change its sign. -/
theorem retractPoint_im (t : unitInterval) (x : idealTriangle) :
    0 ≤ (hexagonSq x).im * (hexagonSq (retractPoint t x)).im ∧
      ((hexagonSq x).im = 0 → (hexagonSq (retractPoint t x)).im = 0 ∧
        (0 ≤ (hexagonSq x).re → 0 ≤ (hexagonSq (retractPoint t x)).re)) := by
  obtain ⟨k, hk⟩ := exists_min x
  obtain ⟨d, h0, -, hpos, hd, -, e0, e1, e2⟩ := retract_eq hk
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hk0 : (x : Fin 3 → ℝ) (k + 2) ≤ (x : Fin 3 → ℝ) k := hk.trans (min_le_left _ _)
  have hk1 : (x : Fin 3 → ℝ) (k + 2) ≤ (x : Fin 3 → ℝ) (k + 1) := hk.trans (min_le_right _ _)
  obtain ⟨qx, px⟩ := pol_eq x k (idealTriangle_sum_three x.2)
  obtain ⟨qy, py⟩ := pol_eq (retractPoint t x) k (idealTriangle_sum_three (retractPoint t x).2)
  set s : ℝ := 1 - (t : ℝ)
  have hs0 : 0 ≤ s := by simp only [s]; linarith
  set A := (x : Fin 3 → ℝ) k - (x : Fin 3 → ℝ) (k + 2)
  set B := (x : Fin 3 → ℝ) (k + 1) - (x : Fin 3 → ℝ) (k + 2)
  have yA : (retractPoint t x : Fin 3 → ℝ) k - (retractPoint t x : Fin 3 → ℝ) (k + 2) =
      s * A + t * d := by
    simp only [retractPoint, e0, e2, s, A]; ring
  have yB : (retractPoint t x : Fin 3 → ℝ) (k + 1) - (retractPoint t x : Fin 3 → ℝ) (k + 2) =
      s * B + t * d := by
    simp only [retractPoint, e1, e2, s, B]; ring
  have yC : (retractPoint t x : Fin 3 → ℝ) k - (retractPoint t x : Fin 3 → ℝ) (k + 1) =
      s * (A - B) := by
    simp only [retractPoint, e0, e1, s, A, B]; ring
  have xC : (x : Fin 3 → ℝ) k - (x : Fin 3 → ℝ) (k + 1) = A - B := by simp only [A, B]; ring
  rw [xC] at qx
  rw [yA, yB, yC] at qy
  rw [yA, yB] at py
  rw [hexagonSq_im, hexagonSq_im, hexagonSq_re, hexagonSq_re, qx, qy, px, py]
  have hA0 : 0 ≤ A := by simp only [A]; linarith
  have hB0 : 0 ≤ B := by simp only [B]; linarith
  have hd0 : A = 0 ∨ B = 0 → d = 0 := fun h => by
    have : d * retractDenom x = 0 := by
      rw [hd, sub_eq_zero]
      rcases h with h | h
      · exact le_antisymm ((min_le_left _ _).trans (by simp only [A] at h; linarith)) hk
      · exact le_antisymm ((min_le_right _ _).trans (by simp only [B] at h; linarith)) hk
    exact (mul_eq_zero.1 this).resolve_right hpos.ne'
  have hA1 : 0 ≤ s * A + t * d := by positivity
  have hB1 : 0 ≤ s * B + t * d := by positivity
  refine ⟨?_, fun h => ?_⟩
  · have : 0 ≤ (3 * √3) * (3 * √3) *
        (s * ((A - B) * (A - B)) * (A * B * ((s * A + t * d) * (s * B + t * d)))) := by
      have := mul_self_nonneg (A - B)
      positivity
    linarith
  have h' : A - B = 0 ∨ A = 0 ∨ B = 0 := by simpa [or_assoc] using h
  clear_value A B s
  refine ⟨?_, fun hre => ?_⟩
  · rcases h' with h | h | h
    · rw [h]; ring
    · rw [h, hd0 (Or.inl h)]; ring
    · rw [h, hd0 (Or.inr h)]; ring
  · rcases h' with h | h | h
    · obtain rfl : B = A := by linarith
      have hA : B = 0 := by
        by_contra hne
        have : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hne)
        nlinarith [pow_pos this 3]
      rw [hA, hd0 (Or.inr hA)]
      norm_num
    · rw [h, hd0 (Or.inl h)]
      have e : (2 * (s * 0 + (t : ℝ) * 0) - (s * B + t * 0)) *
          (2 * (s * B + t * 0) - (s * 0 + t * 0)) * (-(s * 0 + t * 0) - (s * B + t * 0)) =
          2 * (s * B) ^ 3 := by ring
      rw [e]; positivity
    · rw [h, hd0 (Or.inr h)]
      have e : (2 * (s * A + (t : ℝ) * 0) - (s * 0 + t * 0)) *
          (2 * (s * 0 + t * 0) - (s * A + t * 0)) * (-(s * A + t * 0) - (s * 0 + t * 0)) =
          2 * (s * A) ^ 3 := by ring
      rw [e]; positivity

/-- The retraction respects the gluing of the sides. -/
theorem retractPoint_glued {F E : Type*} {side : F → Fin 3 → E} (t : unitInterval)
    {p q : (_ : F) × idealTriangle} (h : SideGlued side p q) :
    SideGlued side ⟨p.1, retractPoint t p.2⟩ ⟨q.1, retractPoint t q.2⟩ := by
  obtain ⟨k, l, hne, hs, hpk, hql, h1, h2⟩ := h
  have key : ∀ (x : idealTriangle) (m : Fin 3), (x : Fin 3 → ℝ) (m + 2) = 0 →
      retractEnd x m = 1 / 2 ∧ retractEnd x (m + 1) = 1 / 2 ∧ retractEnd x (m + 2) = 0 := by
    intro x m hm
    obtain ⟨d, -, -, hpos, hd, hD, e0, e1, e2⟩ := retract_eq (x := x) (k := m) (by
      rw [hm]; exact le_min (idealTriangle_nonneg x.2 _) (idealTriangle_nonneg x.2 _))
    rw [hm, sub_zero] at hd
    rw [hm, add_zero] at hD
    have h2d : (2 * d - 1) * retractDenom x = 0 := by linear_combination 2 * hd - hD
    rcases mul_eq_zero.1 h2d with h | h
    · exact ⟨by linarith, by linarith, by linarith⟩
    · exact absurd h hpos.ne'
  obtain ⟨a0, a1, a2⟩ := key _ k hpk
  obtain ⟨b0, b1, b2⟩ := key _ l hql
  exact ⟨k, l, hne, hs, by simp [retractPoint, hpk, a2], by simp [retractPoint, hql, b2],
    by simp [retractPoint, h1, b0, a1], by simp [retractPoint, h2, b1, a0]⟩

/-- The retraction is continuous in time and point together. -/
theorem continuous_retractPoint :
    Continuous fun q : idealTriangle × unitInterval => retractPoint q.2 q.1 := by
  have hc : ∀ k : Fin 3, Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) k := fun k =>
    (continuous_apply k).comp continuous_subtype_val
  have hD : Continuous retractDenom :=
    (continuous_const.sub (continuous_const.mul (((hc 0).max (hc 1)).max (hc 2)))).sub
      (((hc 0).min (hc 1)).min (hc 2))
  have hne : ∀ x, retractDenom x ≠ 0 := fun x => by
    obtain ⟨k, hk⟩ := exists_min x
    obtain ⟨d, -, -, hpos, -⟩ := retract_eq hk
    exact hpos.ne'
  have hb : ∀ k, Continuous (bump k) := fun k =>
    continuous_const.max (((hc k).min (hc (k + 1))).sub (hc (k + 2)))
  have he : ∀ j, Continuous fun x => retractEnd x j := fun j => by
    unfold retractEnd
    exact (continuous_const.add (((hb 0).add (hb 1)).add (hb 2) |>.div (continuous_const.mul hD)
      fun x => mul_ne_zero three_ne_zero (hne x))).sub ((hb _).div hD hne)
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  have := (he j).comp (continuous_fst (Y := unitInterval))
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
    ((hc j).comp continuous_fst)).add ((continuous_subtype_val.comp continuous_snd).mul this)

/-- A sign times a function which vanishes where the sign does is continuous. -/
theorem continuous_sign_mul {X : Type*} [TopologicalSpace X] {h f : X → ℝ} (hh : Continuous h)
    (hf : Continuous f) (h0 : ∀ x, h x = 0 → f x = 0) :
    Continuous fun x => Real.sign (h x) * f x := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy (h x) 0 with hx | hx | hx
  · refine ((continuous_const (y := (-1 : ℝ))).mul hf).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [hh.continuousAt.eventually (eventually_lt_nhds hx)] with y hy
    simp [Real.sign_of_neg hy]
  · unfold ContinuousAt
    beta_reduce
    rw [h0 x hx, mul_zero]
    refine squeeze_zero_norm (fun y => ?_)
      (by simpa [h0 x hx] using (hf.norm.tendsto x))
    rcases Real.sign_apply_eq (h y) with e | e | e <;> simp [e]
  · refine ((continuous_const (y := (1 : ℝ))).mul hf).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [hh.continuousAt.eventually (eventually_gt_nhds hx)] with y hy
    simp [Real.sign_of_pos hy]

/-- A real number is its sign times its absolute value. -/
theorem sign_mul_abs' (r : ℝ) : Real.sign r * |r| = r := by
  rcases lt_trichotomy r 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp [h]
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

/-- Two signs put back the sign of a number which has the sign of their product. -/
theorem sign_sign_mul_abs {a b y : ℝ} (h : 0 ≤ 2 * a * b * y) (h0 : 2 * a * b = 0 → y = 0) :
    2 * (Real.sign a * Real.sign b) * (|y| / 2) = y := by
  rcases eq_or_ne (2 * a * b) 0 with hab | hab
  · simp [h0 hab]
  have ha : a ≠ 0 := fun e => hab (by simp [e])
  have hb : b ≠ 0 := fun e => hab (by simp [e])
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb
  · rw [Real.sign_of_neg ha, Real.sign_of_neg hb,
      abs_of_nonneg (nonneg_of_mul_nonneg_right h (by nlinarith))]; ring
  · rw [Real.sign_of_neg ha, Real.sign_of_pos hb,
      abs_of_nonpos (nonpos_of_mul_nonneg_right h (by nlinarith))]; ring
  · rw [Real.sign_of_pos ha, Real.sign_of_neg hb,
      abs_of_nonpos (nonpos_of_mul_nonneg_right h (by nlinarith))]; ring
  · rw [Real.sign_of_pos ha, Real.sign_of_pos hb,
      abs_of_nonneg (nonneg_of_mul_nonneg_right h (by nlinarith))]; ring

/-- The square root along the retraction. -/
def retractRoot (t : unitInterval) (p : hexagon) : ℂ :=
  ⟨Real.sign p.1.2.re *
      √((‖hexagonSq (retractPoint t p.1.1)‖ + (hexagonSq (retractPoint t p.1.1)).re) / 2),
    Real.sign p.1.2.im *
      √((‖hexagonSq (retractPoint t p.1.1)‖ - (hexagonSq (retractPoint t p.1.1)).re) / 2)⟩

/-- Where a component of the root is zero, so is the corresponding radicand. -/
theorem radicand_eq_zero (t : unitInterval) (p : hexagon) :
    (p.1.2.re = 0 → ‖hexagonSq (retractPoint t p.1.1)‖ +
      (hexagonSq (retractPoint t p.1.1)).re = 0) ∧
    (p.1.2.im = 0 → ‖hexagonSq (retractPoint t p.1.1)‖ -
      (hexagonSq (retractPoint t p.1.1)).re = 0) := by
  have hu : p.1.2 ^ 2 = hexagonSq p.1.1 := p.2
  have hre : (hexagonSq p.1.1).re = p.1.2.re ^ 2 - p.1.2.im ^ 2 := by
    rw [← hu]; simp [sq, Complex.mul_re]
  have him : (hexagonSq p.1.1).im = 2 * p.1.2.re * p.1.2.im := by rw [← hu, re_im_of_sq]
  constructor <;> intro h
  · rw [(retractPoint_dualGraph t _).2 ((root_re_eq_zero_iff p).1 h)]
    have e : hexagonSq p.1.1 = ((-(p.1.2.im ^ 2) : ℝ) : ℂ) :=
      Complex.ext (by rw [hre, h, Complex.ofReal_re]; ring) (by rw [him, h, Complex.ofReal_im]; ring)
    rw [e, Complex.norm_real, Complex.ofReal_re, norm_neg, Real.norm_eq_abs, abs_pow, sq_abs]
    ring
  · obtain ⟨hi, hr⟩ := (retractPoint_im t p.1.1).2 (by rw [him, h, mul_zero])
    have hr' := hr (by rw [hre, h]; nlinarith [sq_nonneg p.1.2.re])
    have e : hexagonSq (retractPoint t p.1.1) =
        (((hexagonSq (retractPoint t p.1.1)).re : ℝ) : ℂ) :=
      Complex.ext rfl (by rw [hi]; simp)
    rw [e, Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs, abs_of_nonneg hr', sub_self]

/-- The root along the retraction is a square root. -/
theorem retractRoot_sq (t : unitInterval) (p : hexagon) :
    retractRoot t p ^ 2 = hexagonSq (retractPoint t p.1.1) := by
  set z := hexagonSq (retractPoint t p.1.1) with hz
  have hu : p.1.2 ^ 2 = hexagonSq p.1.1 := p.2
  have him : (hexagonSq p.1.1).im = 2 * p.1.2.re * p.1.2.im := by rw [← hu, re_im_of_sq]
  have hle := abs_le.1 (Complex.abs_re_le_norm z)
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  obtain ⟨r0, i0⟩ := radicand_eq_zero t p
  obtain ⟨hsign, hzero⟩ := retractPoint_im t p.1.1
  have ha : 0 ≤ (‖z‖ + z.re) / 2 := by linarith [hle.1]
  have hb : 0 ≤ (‖z‖ - z.re) / 2 := by linarith [hle.2]
  have sa : (Real.sign p.1.2.re * √((‖z‖ + z.re) / 2)) ^ 2 = (‖z‖ + z.re) / 2 := by
    rw [mul_pow, Real.sq_sqrt ha]
    rcases lt_trichotomy p.1.2.re 0 with h | h | h
    · rw [Real.sign_of_neg h]; ring
    · have := r0 h; rw [← hz] at this; rw [this]; ring
    · rw [Real.sign_of_pos h]; ring
  have sb : (Real.sign p.1.2.im * √((‖z‖ - z.re) / 2)) ^ 2 = (‖z‖ - z.re) / 2 := by
    rw [mul_pow, Real.sq_sqrt hb]
    rcases lt_trichotomy p.1.2.im 0 with h | h | h
    · rw [Real.sign_of_neg h]; ring
    · have := i0 h; rw [← hz] at this; rw [this]; ring
    · rw [Real.sign_of_pos h]; ring
  apply Complex.ext
  · simp only [retractRoot, sq, Complex.mul_re, ← hz]
    linarith
  · have hab : √((‖z‖ + z.re) / 2) * √((‖z‖ - z.re) / 2) = |z.im| / 2 := by
      rw [← Real.sqrt_mul ha, ← Real.sqrt_sq (show 0 ≤ |z.im| / 2 by positivity)]
      congr 1
      rw [div_pow, sq_abs]
      linear_combination hn / 4
    simp only [retractRoot, sq, Complex.mul_im, ← hz]
    rw [show Real.sign p.1.2.re * √((‖z‖ + z.re) / 2) *
        (Real.sign p.1.2.im * √((‖z‖ - z.re) / 2)) +
        Real.sign p.1.2.im * √((‖z‖ - z.re) / 2) *
          (Real.sign p.1.2.re * √((‖z‖ + z.re) / 2)) =
        2 * (Real.sign p.1.2.re * Real.sign p.1.2.im) *
          (√((‖z‖ + z.re) / 2) * √((‖z‖ - z.re) / 2)) by ring, hab]
    rw [him, ← hz] at hsign hzero
    exact sign_sign_mul_abs hsign fun h => (hzero h).1

/-- The retraction on a hexagon, at a given time. -/
def retractHexagon (t : unitInterval) (p : hexagon) : hexagon :=
  ⟨(retractPoint t p.1.1, retractRoot t p), retractRoot_sq t p⟩

/-- The retraction of the hexagons respects their gluing. -/
theorem retractHexagon_glued {F E : Type*} {side : F → Fin 3 → E} (t : unitInterval)
    {p q : (_ : F) × hexagon} (h : HexagonGlued side p q) :
    HexagonGlued side ⟨p.1, retractHexagon t p.2⟩ ⟨q.1, retractHexagon t q.2⟩ := by
  have hg := retractPoint_glued t h.1
  refine ⟨hg, ?_⟩
  have e := hexagonSq_of_sideGlued hg
  show retractRoot t q.2 = conj (retractRoot t p.2)
  unfold retractRoot
  rw [h.2]
  change hexagonSq (retractPoint t q.2.1.1) = conj (hexagonSq (retractPoint t p.2.1.1)) at e
  rw [e, Complex.norm_conj, Complex.conj_re, Complex.conj_re, Complex.conj_im]
  apply Complex.ext
  · simp
  · simp [Real.sign_neg]

/-- The retraction of the hexagon is continuous in time and point together. -/
theorem continuous_retractHexagon :
    Continuous fun q : hexagon × unitInterval => retractHexagon q.2 q.1 := by
  have hu : Continuous fun q : hexagon × unitInterval => q.1.1.2 :=
    (continuous_snd.comp continuous_subtype_val).comp continuous_fst
  have hx : Continuous fun q : hexagon × unitInterval => retractPoint q.2 q.1.1.1 :=
    continuous_retractPoint.comp (((continuous_fst.comp continuous_subtype_val).comp
      continuous_fst).prodMk continuous_snd)
  have hs := continuous_hexagonSq.comp hx
  refine Continuous.subtype_mk (hx.prodMk ?_) _
  refine Complex.equivRealProdCLM.symm.continuous.comp (f := fun q : hexagon × unitInterval =>
    ((retractRoot q.2 q.1).re, (retractRoot q.2 q.1).im)) (Continuous.prodMk ?_ ?_)
  · exact continuous_sign_mul (Complex.continuous_re.comp hu)
      ((hs.norm.add (Complex.continuous_re.comp hs)).div_const 2).sqrt
      fun q h => by
        show √(_ / 2) = 0
        rw [Real.sqrt_eq_zero']
        exact le_of_eq (by rw [(radicand_eq_zero q.2 q.1).1 h, zero_div])
  · exact continuous_sign_mul (Complex.continuous_im.comp hu)
      ((hs.norm.sub (Complex.continuous_re.comp hs)).div_const 2).sqrt
      fun q h => by
        show √(_ / 2) = 0
        rw [Real.sqrt_eq_zero']
        exact le_of_eq (by rw [(radicand_eq_zero q.2 q.1).2 h, zero_div])

/-- The retraction on a hexagon, as a path from each point. -/
def retractPath (f : F) : C(hexagon, C(unitInterval, T.BranchedDoubleCover)) :=
  (ContinuousMap.mk (fun q : hexagon × unitInterval => mk T f (retractHexagon q.2 q.1))
    ((continuous_quot_mk.comp continuous_sigmaMk).comp continuous_retractHexagon)).curry

/-- The paths of glued points agree. -/
theorem retractPath_glued (a b : (_ : F) × hexagon) (h : HexagonGlued T.side a b) :
    retractPath (T := T) a.1 a.2 = retractPath b.1 b.2 :=
  ContinuousMap.ext fun t => Quot.sound (retractHexagon_glued t h)

/-- Property (the source's condition 1). The surface deformation retracts onto the doubled dual
graph. -/
theorem exists_deformationRetraction :
    ∃ H : C(T.BranchedDoubleCover × unitInterval, T.BranchedDoubleCover),
      (∀ y, H (y, 0) = y) ∧ (∀ y, proj T (H (y, 1)) ∈ T.dualGraph) ∧
        ∀ y t, proj T y ∈ T.dualGraph → H (y, t) = y := by
  let K : C(T.BranchedDoubleCover, C(unitInterval, T.BranchedDoubleCover)) :=
    ⟨Quot.lift (fun p : (_ : F) × hexagon => retractPath (T := T) p.1 p.2) retractPath_glued,
      continuous_quot_lift _ (continuous_sigma fun f => (retractPath f).continuous)⟩
  have hK : ∀ f p t, K.uncurry (mk T f p, t) = mk T f (retractHexagon t p) := fun _ _ _ => rfl
  have hfix : ∀ (t : unitInterval) (p : hexagon), retractPoint t p.1.1 = p.1.1 →
      retractHexagon t p = p := by
    intro t p e
    refine Subtype.ext (Prod.ext e ?_)
    show retractRoot t p = p.1.2
    have hu : p.1.2 ^ 2 = hexagonSq p.1.1 := p.2
    have hn : ‖hexagonSq p.1.1‖ = p.1.2.re ^ 2 + p.1.2.im ^ 2 := by
      rw [← hu, norm_pow, Complex.sq_norm, Complex.normSq_apply]; ring
    have hre : (hexagonSq p.1.1).re = p.1.2.re ^ 2 - p.1.2.im ^ 2 := by
      rw [← hu]; simp [sq, Complex.mul_re]
    apply Complex.ext <;> simp only [retractRoot, e, hn, hre]
    · rw [show (p.1.2.re ^ 2 + p.1.2.im ^ 2 + (p.1.2.re ^ 2 - p.1.2.im ^ 2)) / 2 =
        p.1.2.re ^ 2 by ring, Real.sqrt_sq_eq_abs, sign_mul_abs']
    · rw [show (p.1.2.re ^ 2 + p.1.2.im ^ 2 - (p.1.2.re ^ 2 - p.1.2.im ^ 2)) / 2 =
        p.1.2.im ^ 2 by ring, Real.sqrt_sq_eq_abs, sign_mul_abs']
  refine ⟨K.uncurry, fun y => ?_, fun y => ?_, fun y t h => ?_⟩
  · obtain ⟨f, p, rfl⟩ := exists_mk_eq y
    rw [hK, hfix 0 p (Subtype.ext (funext fun j => by simp [retractPoint]))]
  · obtain ⟨f, p, rfl⟩ := exists_mk_eq y
    rw [hK]
    exact (proj_mem_dualGraph_iff _).2
      ((root_re_eq_zero_iff (retractHexagon 1 p)).2 (retractPoint_dualGraph 1 _).1)
  · obtain ⟨f, p, rfl⟩ := exists_mk_eq y
    rw [hK, hfix t p ((retractPoint_dualGraph t _).2
      ((root_re_eq_zero_iff p).1 ((proj_mem_dualGraph_iff _).1 h)))]

end Retraction

/-- Property. The points over the dual graph are the centres and the oriented half-edges. -/
theorem proj_mem_dualGraph_iff_oriented (y : T.BranchedDoubleCover) :
    proj T y ∈ T.dualGraph ↔
      proj T y ∈ T.dualVertexSet ∨ ∃ f, y ∈ outgoing T f ∨ y ∈ incoming T f := by
  constructor
  · obtain ⟨f, p, rfl⟩ := exists_mk_eq y
    intro h
    have hre : p.1.2.re = 0 := (proj_mem_dualGraph_iff (mk T f p)).1 h
    rcases lt_trichotomy p.1.2.im 0 with hi | hi | hi
    · exact Or.inr ⟨f, Or.inr ⟨p, ⟨hre, hi⟩, rfl⟩⟩
    · refine Or.inl ((DoubleBranchedCoverSanity.faceMap_mem_dualVertexSet_iff T f _).2
        ((hexagonSq_eq_zero_iff _).1 ?_))
      rw [← p.2, show p.1.2 = 0 from Complex.ext hre hi]; ring
    · exact Or.inr ⟨f, Or.inl ⟨p, ⟨hre, hi⟩, rfl⟩⟩
  · rintro (h | ⟨f, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩⟩)
    · exact DoubleBranchedCoverSanity.dualVertexSet_subset_dualGraph T h
    · exact (proj_mem_dualGraph_iff _).2 hp.1
    · exact (proj_mem_dualGraph_iff _).2 hp.1

/-- Property. The involution reverses the orientation of every half-edge. -/
theorem involution_image_outgoing (f : F) : involution T '' outgoing T f = incoming T f := by
  ext y
  constructor
  · rintro ⟨_, ⟨p, ⟨hr, hi⟩, rfl⟩, rfl⟩
    exact ⟨negRoot p, ⟨by simp [negRoot, hr], by simp [negRoot, hi]⟩, (involution_mk f p).symm⟩
  · rintro ⟨p, ⟨hr, hi⟩, rfl⟩
    refine ⟨involution T (mk T f p), ⟨negRoot p, ⟨by simp [negRoot, hr], by simp [negRoot, hi]⟩,
      (involution_mk f p).symm⟩, involution_involution _⟩

/-- Property. A half-edge that leaves a centre and reaches a glued side goes on into the centre
on the other side, as one oriented edge. -/
theorem outgoing_continues {f g : F} {k l : Fin 3} (hne : (f, k) ≠ (g, l))
    (hs : T.side f k = T.side g l) {p : hexagon} (hk : (p.1.1 : Fin 3 → ℝ) (k + 2) = 0)
    (hp : p.1.2.re = 0 ∧ 0 < p.1.2.im) : mk T f p ∈ outgoing T f ∩ incoming T g := by
  refine ⟨⟨p, hp, rfl⟩, ?_⟩
  have ht : 0 < (p.1.1 : Fin 3 → ℝ) (k + 1) ∧ (p.1.1 : Fin 3 → ℝ) (k + 1) < 1 :=
    (T.isSidePoint_faceMap_sideAt f k (t := (p.1.1 : Fin 3 → ℝ) (k + 1))
      (lt_of_le_of_ne (idealTriangle_nonneg p.1.1.2 _) fun e => p.1.1.2.2 k (by
        have := idealTriangle_sum p.1.1.2 k; linarith))
      (lt_of_le_of_ne (stdSimplex.le_one ⟨_, p.1.1.2.1⟩ _) (p.1.1.2.2 _))).pos_lt_one
  let x : idealTriangle := ⟨sideAt l (1 - (p.1.1 : Fin 3 → ℝ) (k + 1)),
    sideAt_mem l (by linarith [ht.2]) (by linarith [ht.1])⟩
  have hsum := idealTriangle_sum p.1.1.2 k
  have hgl : SideGlued T.side ⟨f, p.1.1⟩ ⟨g, x⟩ :=
    ⟨k, l, hne, hs, hk, sideAt_add_two l _,
      (sideAt_self l _).trans (by ring), (sideAt_add_one l _).trans (by linarith)⟩
  let q : hexagon := ⟨(x, conj p.1.2), show (conj p.1.2) ^ 2 = hexagonSq x by
    rw [← map_pow, p.2, hexagonSq_of_sideGlued hgl]⟩
  exact ⟨q, ⟨by simp [q, hp.1], by simp [q, hp.2]⟩,
    (Quot.sound (show HexagonGlued T.side ⟨f, p⟩ ⟨g, q⟩ from ⟨hgl, rfl⟩)).symm⟩

/-- Property. Between glued hexagons the orientation continues: a half-edge pointing away from
one centre points towards the other, whatever the gluing pattern. -/
theorem im_neg_of_hexagonGlued : ∀ (side : Fin 2 → Fin 3 → Fin 3) (p q : (_ : Fin 2) × hexagon),
    HexagonGlued side p q → 0 < p.2.1.2.im → q.2.1.2.im < 0 := by
  intro side p q h hp
  rw [h.2, Complex.conj_im]
  linarith

/-- The point at the angle `θ` of a small circle about the barycentre. -/
def circlePoint (θ : ℝ) : idealTriangle :=
  ⟨![1 / 3 + Real.cos θ / 12, 1 / 3 + (√3 * Real.sin θ - Real.cos θ) / 24,
      1 / 3 + (-(√3 * Real.sin θ) - Real.cos θ) / 24], by
    have h3 : √3 ≤ 2 := by rw [Real.sqrt_le_left] <;> norm_num
    have h4 : |√3 * Real.sin θ| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 3)]
      exact (mul_le_mul h3 (Real.abs_sin_le_one θ) (abs_nonneg _) (by norm_num)).trans
        (by norm_num)
    have h5 := abs_le.1 h4
    have c1 := Real.neg_one_le_cos θ
    have c2 := Real.cos_le_one θ
    refine ⟨⟨fun k => ?_, ?_⟩, fun k => ?_⟩
    · fin_cases k <;> simp <;> linarith
    · rw [Fin.sum_univ_three]; simp; ring
    · fin_cases k <;> simp <;> linarith⟩

/-- Value. On the circle the squared root is a positive multiple of the exponential of three
times the angle: it winds three times. -/
theorem hexagonSq_circlePoint (θ : ℝ) :
    hexagonSq (circlePoint θ) = ⟨Real.cos (3 * θ) / 256, Real.sin (3 * θ) / 256⟩ := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsc := Real.sin_sq_add_cos_sq θ
  rw [Real.cos_three_mul, Real.sin_three_mul]
  apply Complex.ext
  · simp only [hexagonSq_re, circlePoint, polP, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (-Real.cos θ * Real.sin θ ^ 2 / 256) * h3 +
      (-3 * Real.cos θ / 256) * hsc
  · simp only [hexagonSq_im, circlePoint, polQ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linear_combination (Real.sin θ * Real.cos θ ^ 2 / 256 -
      (√3 ^ 2 + 3) * Real.sin θ ^ 3 / 2304) * h3 + (3 * Real.sin θ / 256) * hsc

/-- The lift of the small circle to the hexagon, a circle around its centre of period `4π`. -/
def circleLift (θ : ℝ) : hexagon :=
  ⟨(circlePoint θ, ⟨Real.cos (3 * θ / 2) / 16, Real.sin (3 * θ / 2) / 16⟩), by
    rw [show hexagon = {p | p.2 ^ 2 = hexagonSq p.1} from rfl, mem_ofPred_eq,
      hexagonSq_circlePoint, show 3 * θ = 2 * (3 * θ / 2) by ring, Real.cos_two_mul',
      Real.sin_two_mul]
    apply Complex.ext <;> simp [sq, Complex.mul_re, Complex.mul_im] <;> ring⟩

/-- The lift turns round the centre once while the circle turns twice. -/
theorem circleLift_add_two_pi (θ : ℝ) :
    circleLift (θ + 2 * Real.pi) = negRoot (circleLift θ) := by
  have h : 3 * (θ + 2 * Real.pi) / 2 = 3 * θ / 2 + Real.pi + 2 * Real.pi := by ring
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
  · simp [circleLift, circlePoint, negRoot, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · apply Complex.ext <;> simp [circleLift, negRoot, h, Real.cos_add_two_pi,
      Real.sin_add_two_pi, Real.cos_add_pi, Real.sin_add_pi] <;> ring

/-- Property (the source's condition 2). Going round a centre, the six half-edges are met in
turn at the angles `π / 3 + 2 π j / 3`, and they point alternately away from the centre and
towards it. -/
theorem alternates (f : F) (j : ℕ) :
    (Even j → mk T f (circleLift (Real.pi / 3 + 2 * Real.pi / 3 * j)) ∈ outgoing T f) ∧
      (Odd j → mk T f (circleLift (Real.pi / 3 + 2 * Real.pi / 3 * j)) ∈ incoming T f) := by
  have ha : 3 * (Real.pi / 3 + 2 * Real.pi / 3 * j) / 2 = Real.pi / 2 + j * Real.pi := by ring
  constructor <;> intro hj <;> refine ⟨_, ⟨?_, ?_⟩, rfl⟩
  all_goals
    simp only [circleLift, ha, Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi,
      Real.cos_pi_div_two, Real.sin_pi_div_two, hj.neg_one_pow]
    norm_num

/-- Property. The circle meets the doubled dual graph at these angles only. -/
theorem circleLift_re_eq_zero_iff (θ : ℝ) :
    (circleLift θ).1.2.re = 0 ↔ ∃ j : ℤ, θ = Real.pi / 3 + 2 * Real.pi / 3 * j := by
  show Real.cos (3 * θ / 2) / 16 = 0 ↔ _
  rw [div_eq_zero_iff, or_iff_left (by norm_num : ¬(16 : ℝ) = 0), Real.cos_eq_zero_iff]
  exact exists_congr fun j => ⟨fun h => by linarith, fun h => by rw [h]; ring⟩

/-- Non-example. The centre lies on no oriented half-edge, so none of them is fixed. -/
theorem centre_notMem (f g : F) (p : hexagon) (hp : p.1.1 = idealTriangleBarycentre) :
    mk T f p ∉ outgoing T g := by
  rintro ⟨q, ⟨-, hq⟩, he⟩
  have h := congrArg (proj T) he
  rw [proj_mk, proj_mk, hp] at h
  obtain ⟨-, hx⟩ := T.eq_of_faceMap_eq_of_pos (fun i => by norm_num [idealTriangleBarycentre])
    h.symm
  have e : q.1.2 ^ 2 = hexagonSq q.1.1 := q.2
  rw [(hexagonSq_eq_zero_iff _).2 hx.symm, pow_eq_zero_iff two_ne_zero] at e
  rw [e] at hq
  simp at hq

/-- Example. The cover of the ideal triangle with free sides is a hexagon with three edges of
the dual graph doubled, and it is branched at one point. -/
theorem oneTriangle_branched_once :
    ∃! y : oneTriangle.BranchedDoubleCover, involution oneTriangle y = y := by
  obtain ⟨y, hy⟩ := surjective_proj (T := oneTriangle)
    (oneTriangle.faceMap () idealTriangleBarycentre)
  have hB : proj oneTriangle y ∈ oneTriangle.dualVertexSet := hy ▸ ⟨(), rfl⟩
  refine ⟨y, (involution_eq_self_iff y).2 hB, fun y' h => ?_⟩
  obtain ⟨g, hg⟩ := (involution_eq_self_iff y').1 h
  rcases eq_or_eq_involution (hy.trans hg : proj oneTriangle y = proj oneTriangle y') with e | e
  · exact e
  · rw [e]; exact (involution_eq_self_iff y).2 hB

section PuncturedTorus

/-- The sides of two faces, the sides of equal number on one edge: a once-punctured torus. -/
def torusSide : Fin 2 → Fin 3 → Fin 3 := fun _ k => k

/-- The once-punctured torus made of two faces, every edge a side of both. -/
def puncturedTorus : IdealTriangulation (IdealRealization torusSide) (Fin 2) (Fin 3) where
  side := torusSide
  finite_faces := inferInstance
  side_surjective e := ⟨0, e, rfl⟩
  side_le_two := by decide
  toHomeomorph := Homeomorph.refl _

/-- Example. On the punctured torus no side is free, so every edge of the dual graph is a full
edge between the two centres. -/
theorem puncturedTorus_not_isBoundaryEdge (e : Fin 3) : ¬puncturedTorus.IsBoundaryEdge e :=
  fun ⟨_, _, hu⟩ => absurd ((hu (0, e) rfl).trans (hu (1, e) rfl).symm) (by simp)

/-- Example. Over the punctured torus the involution fixes two points, one over each of the two
centres. -/
theorem puncturedTorus_branched_twice :
    {y | involution puncturedTorus y = y}.ncard = 2 := by
  have hb : ∀ f, ∃ y, proj puncturedTorus y = puncturedTorus.faceMap f idealTriangleBarycentre :=
    fun f => surjective_proj _
  choose b hb using hb
  have hset : {y | involution puncturedTorus y = y} = {b 0, b 1} := by
    ext y
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, involution_eq_self_iff]
    constructor
    · rintro ⟨g, hg⟩
      have e : y = b g := by
        rcases eq_or_eq_involution (hg.symm.trans (hb g).symm :
            proj puncturedTorus y = proj puncturedTorus (b g)) with h | h
        · exact h.symm
        · rw [(involution_eq_self_iff y).2 ⟨g, hg⟩] at h
          exact h.symm
      fin_cases g <;> [left; right] <;> exact e
    · rintro (rfl | rfl) <;> exact ⟨_, (hb _).symm⟩
  have hne : b 0 ≠ b 1 := fun h => by
    have := (hb 0).symm.trans ((congrArg (proj puncturedTorus) h).trans (hb 1))
    exact absurd (puncturedTorus.eq_of_faceMap_eq_of_pos
      (fun i => by norm_num [idealTriangleBarycentre]) this).1 (by decide)
  rw [hset, ncard_pair hne]

/-- The point `(1/2, 1/2, 0)`, the middle of the side `0`. -/
def sideMidpoint : idealTriangle :=
  ⟨![1 / 2, 1 / 2, 0], ⟨⟨fun k => by fin_cases k <;> norm_num,
    by norm_num [Fin.sum_univ_three, Matrix.cons_val_two]⟩,
    fun k => by fin_cases k <;> norm_num⟩⟩

/-- The point with imaginary root `1 / 2` over the middle of the side `0`. -/
def upperRoot : hexagon :=
  ⟨(sideMidpoint, ⟨0, 1 / 2⟩), by
    show (⟨0, 1 / 2⟩ : ℂ) ^ 2 = hexagonSq sideMidpoint
    apply Complex.ext <;> norm_num [hexagonSq, sideMidpoint, sq, Matrix.cons_val_two]⟩

/-- Example. On the punctured torus an edge of the dual graph is doubled: over its middle one
point lies on an edge from the centre `0` to the centre `1`, the other on an edge from `1` to
`0`, and the involution exchanges them. -/
theorem puncturedTorus_edge_doubled :
    ∃ y, y ∈ outgoing puncturedTorus 0 ∩ incoming puncturedTorus 1 ∧
      involution puncturedTorus y ∈ outgoing puncturedTorus 1 ∩ incoming puncturedTorus 0 ∧
      involution puncturedTorus y ≠ y := by
  have hp : upperRoot.1.2.re = 0 ∧ 0 < upperRoot.1.2.im := by norm_num [upperRoot]
  have hk : (upperRoot.1.1 : Fin 3 → ℝ) ((0 : Fin 3) + 2) = 0 := by
    simp [upperRoot, sideMidpoint]
  obtain ⟨h0, h1⟩ := outgoing_continues (T := puncturedTorus) (f := 0) (g := 1) (k := 0) (l := 0)
    (by decide) rfl hk hp
  refine ⟨_, ⟨h0, h1⟩, ⟨?_, ?_⟩, fun h => ?_⟩
  · rw [← involution_image_outgoing] at h1
    obtain ⟨z, hz, hz'⟩ := h1
    rw [← hz', involution_involution]
    exact hz
  · rw [← involution_image_outgoing]
    exact mem_image_of_mem _ h0
  · obtain ⟨φ, -, hodd, hne⟩ := exists_odd (T := puncturedTorus)
      (y := mk puncturedTorus 0 upperRoot) (fun ⟨g, hg⟩ => by
        obtain ⟨-, hx⟩ := puncturedTorus.eq_of_faceMap_eq_of_pos
          (fun i => by norm_num [idealTriangleBarycentre]) hg
        have := congrArg (fun z : idealTriangle => (z : Fin 3 → ℝ) 2) hx
        simp [upperRoot, sideMidpoint, idealTriangleBarycentre] at this)
    have := hodd (mk puncturedTorus 0 upperRoot)
    rw [h] at this
    exact hne (by linarith)

end PuncturedTorus

end

end Surface.IdealTriangulation.BranchedDoubleCover.Sanity
