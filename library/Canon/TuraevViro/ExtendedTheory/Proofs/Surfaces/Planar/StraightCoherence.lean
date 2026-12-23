/-
Coherence of straight triangulated surfaces in the plane.
-/
import Canon.Lemmas.Triangulation.Realization
import Canon.Triangulation.Basic
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Fans
import Mathlib.Analysis.Complex.Basic

/-!
# Straight triangulated surfaces in the plane

When a triangulation of a space with connected punctured neighbourhoods is mapped to the plane
injectively and affinely on every simplex, the signs of the areas of the triangles orient its
complex coherently.

## Main definitions

* `TuraevViro.Surfaces.area p a b c`: twice the signed area of a triangle.
* `TuraevViro.Surfaces.areaOrderings`: the orderings with area of a given sign.
* `TuraevViro.Surfaces.IsStraight`: an injective piecewise affine map to the plane.

## Main results

* `TuraevViro.Surfaces.IsStraight.isCoherent`: the orderings are coherent.
* `TuraevViro.Surfaces.IsStraight.exists_mem_of_mem_interior`: an inner edge has both triangles.
* `TuraevViro.Surfaces.IsStraight.middle_mem_interior`: an edge with both triangles is inner.
-/

open Function Set Filter AbstractSimplicialComplex
open scoped Topology ComplexConjugate

noncomputable section

namespace TuraevViro.Surfaces

/-- Twice the signed area of the triangle on three of the points `p`. -/
def area {V : Type*} (p : V → ℂ) (a b c : V) : ℝ := (conj (p b - p a) * (p c - p a)).im

variable {X : Type*} [TopologicalSpace X]

/-- The orderings of the triangles whose signed area has the sign of `ε`. -/
def areaOrderings (T : TriangulationB X) (p : Fin T.numVertices → ℂ) (ε : ℝ) :
    Set (Fin 3 → Fin T.numVertices) :=
  {v | Injective v ∧ Finset.univ.image v ∈ T.faces ∧ 0 < ε * area p (v 0) (v 1) (v 2)}

/-- The map that sends the vertices to `p` and is affine on every simplex is injective on the
realisation, which has at most triangles and punctured neighbourhoods connected and not empty. -/
structure IsStraight (T : TriangulationB X) (p : Fin T.numVertices → ℂ) : Prop where
  card_le : ∀ s ∈ T.faces, s.card ≤ 3
  injective : ∀ y y' : T.complex.stdRealization,
    ∑ v, (y : Fin T.numVertices → ℝ) v • p v = ∑ v, (y' : Fin T.numVertices → ℝ) v • p v → y = y'
  punctured : ∀ x : T.complex.stdRealization, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧
    IsPreconnected (V \ {x}) ∧ (V \ {x}).Nonempty

variable {T : TriangulationB X} {p : Fin T.numVertices → ℂ}

theorem area_rotate {V : Type*} (p : V → ℂ) (a b c : V) : area p b c a = area p a b c := by
  simp [area, Complex.mul_im]
  ring

theorem area_swap {V : Type*} (p : V → ℂ) (a b c : V) : area p a c b = -area p a b c := by
  simp [area, Complex.mul_im]
  ring

theorem area_self {V : Type*} (p : V → ℂ) (a b : V) : area p a b a = 0 := by
  simp [area]

theorem mem_areaOrderings {a b c : Fin T.numVertices} {ε : ℝ} :
    ![a, b, c] ∈ areaOrderings T p ε ↔
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ {a, b, c} ∈ T.faces ∧ 0 < ε * area p a b c := by
  have hs : Finset.univ.image ![a, b, c] = {a, b, c} := by
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  simp only [areaOrderings, mem_ofPred_eq, hs]
  refine ⟨fun ⟨hi, hf, hp⟩ => ⟨fun e => absurd (hi (a₁ := 0) (a₂ := 1) e) (by decide),
    fun e => absurd (hi (a₁ := 0) (a₂ := 2) e) (by decide),
    fun e => absurd (hi (a₁ := 1) (a₂ := 2) e) (by decide), hf, by simpa using hp⟩,
    fun ⟨h1, h2, h3, hf, hp⟩ => ⟨?_, hf, by simpa using hp⟩⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

namespace IsStraight

variable (h : IsStraight T p)
include h

/-- A point of the plane has one position in one triangle: weights near a triangle's agree. -/
theorem eq_of_sum_eq {s t : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) (ht : t ∈ T.faces)
    {y y' : Fin T.numVertices → ℝ} (hy : y ∈ closedFace s) (hy' : y' ∈ closedFace t)
    (he : ∑ v, y v • p v = ∑ v, y' v • p v) : y = y' :=
  congrArg Subtype.val (h.injective ⟨y, closedFace_subset_realization T.complex hs hy⟩
    ⟨y', closedFace_subset_realization T.complex ht hy'⟩ he)

omit h in
theorem sum_eq_three {M : Type*} [AddCommGroup M] [Module ℝ M] {a b c : Fin T.numVertices}
    (x y z : ℝ) (q : Fin T.numVertices → M) :
    ∑ v, (Pi.single a x + Pi.single b y + Pi.single c z : Fin T.numVertices → ℝ) v • q v =
      x • q a + y • q b + z • q c := by
  simp [Finset.sum_add_distrib, add_smul, Pi.single_apply, ite_smul]

omit h in
theorem mem_face_three {a b c : Fin T.numVertices} {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hsum : x + y + z = 1) :
    (Pi.single a x + Pi.single b y + Pi.single c z : Fin T.numVertices → ℝ) ∈
      closedFace ({a, b, c} : Finset (Fin T.numVertices)) := by
  refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
  · simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> linarith
  · simp [Finset.sum_add_distrib, hsum]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp [hv.1, hv.2.1, hv.2.2]

/-- No triangle is flat. -/
theorem area_ne_zero {a b c : Fin T.numVertices} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hf : {a, b, c} ∈ T.faces) : area p a b c ≠ 0 := fun h0 => by
  have hne : p b - p a ≠ 0 := fun e => by
    have := h.eq_of_sum_eq hf hf
      (mem_face_three (a := a) (b := b) (c := c) zero_le_one le_rfl le_rfl (by norm_num))
      (mem_face_three (a := a) (b := b) (c := c) le_rfl zero_le_one le_rfl (by norm_num))
      (by rw [sum_eq_three, sum_eq_three]
          simp [sub_eq_zero.1 e])
    simpa [hab, hac] using congrFun this a
  obtain ⟨r, hr⟩ : ∃ r : ℝ, p c - p a = r • (p b - p a) := by
    refine ⟨((p c - p a) / (p b - p a)).re, ?_⟩
    have hi : ((p c - p a) / (p b - p a)).im = 0 := by
      have : ((p c - p a) / (p b - p a)).im =
          area p a b c / Complex.normSq (p b - p a) := by
        simp only [area, Complex.div_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      rw [this, h0, zero_div]
    have he : (((p c - p a) / (p b - p a)).re : ℂ) = (p c - p a) / (p b - p a) :=
      Complex.ext (by simp) (by simp [hi])
    rw [Complex.real_smul, he, div_mul_cancel₀ _ hne]
  -- two positions of one point
  set d : ℝ := 1 / (4 * (|r| + 1)) with hd
  have hdr : 0 < d ∧ |d * r| ≤ 1 / 4 := by
    refine ⟨by positivity, ?_⟩
    rw [abs_mul, abs_of_pos (show 0 < d by positivity), hd, div_mul_eq_mul_div, one_mul,
      div_le_iff₀ (by positivity)]
    linarith
  have hbd := abs_le.1 hdr.2
  have hd4 : d ≤ 1 / 4 := by
    rw [hd, div_le_iff₀ (by positivity)]
    linarith [abs_nonneg r]
  have := h.eq_of_sum_eq hf hf
    (mem_face_three (a := a) (b := b) (c := c) (x := 1 / 3) (y := 1 / 3) (z := 1 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (mem_face_three (a := a) (b := b) (c := c) (x := 1 / 3 - d * r + d)
      (y := 1 / 3 + d * r) (z := 1 / 3 - d) (by linarith) (by linarith) (by linarith) (by ring))
    (by
      rw [sum_eq_three, sum_eq_three,
        show p c = p a + r • (p b - p a) by rw [← hr]; abel]
      simp only [Complex.real_smul]
      push_cast
      ring)
  have hc := congrFun this c
  simp [hac.symm, hbc.symm] at hc
  linarith [hdr.1]

/-- There is one triangle at most on each side of an edge. -/
theorem unique {a b c c' : Fin T.numVertices} {ε : ℝ}
    (hc : ![a, b, c] ∈ areaOrderings T p ε) (hc' : ![a, b, c'] ∈ areaOrderings T p ε) :
    c = c' := by
  obtain ⟨hab, hac, hbc, hf, hp⟩ := mem_areaOrderings.1 hc
  obtain ⟨-, hac', hbc', hf', hp'⟩ := mem_areaOrderings.1 hc'
  by_contra hne
  set A := area p a b c with hA
  have hA0 := h.area_ne_zero hab hac hbc hf
  set γ : ℝ := area p a b c' / A
  set β : ℝ := area p a c' c / A
  have hγ : 0 < γ := by
    rw [show γ = (ε * area p a b c') / (ε * A) by
      rw [mul_div_mul_left _ _ (left_ne_zero_of_mul hp.ne')]]
    exact div_pos hp' hp
  have hγA : γ * A = area p a b c' := div_mul_cancel₀ _ hA0
  have hβA : β * A = area p a c' c := div_mul_cancel₀ _ hA0
  have hsolve : p c' - p a = β • (p b - p a) + γ • (p c - p a) := by
    refine smul_right_injective ℂ (hA ▸ hA0 : A ≠ 0) ?_
    simp only [smul_add, smul_smul, mul_comm A, hγA, hβA]
    apply Complex.ext <;>
      simp [hA, area, Complex.mul_im, Complex.mul_re] <;> ring
  set α := 1 - β - γ
  set d : ℝ := 1 / (2 * (|α| + |β| + |γ| + 2)) with hd
  have hd0 : 0 < d := by positivity
  have hbound : ∀ x : ℝ, |x| ≤ |α| + |β| + |γ| → 0 < 1 / 2 - d / 2 + d * x := fun x hx => by
    have h1 : |d * x| ≤ d * (|α| + |β| + |γ|) := by
      rw [abs_mul, abs_of_pos hd0]; exact mul_le_mul_of_nonneg_left hx hd0.le
    have h2 : d * (2 * (|α| + |β| + |γ| + 2)) = 1 := by
      rw [hd]; field_simp
    linarith [(abs_le.1 h1).1]
  have ha := hbound α (by linarith [abs_nonneg β, abs_nonneg γ])
  have hb := hbound β (by linarith [abs_nonneg α, abs_nonneg γ])
  have hd2 : d ≤ 1 / 4 := by
    rw [hd, div_le_iff₀ (by positivity)]
    linarith [abs_nonneg α, abs_nonneg β, abs_nonneg γ]
  have := h.eq_of_sum_eq hf' hf
    (mem_face_three (a := a) (b := b) (c := c') (x := 1 / 2 - d / 2) (y := 1 / 2 - d / 2) (z := d)
      (by linarith) (by linarith) hd0.le (by ring))
    (mem_face_three (a := a) (b := b) (c := c) (x := 1 / 2 - d / 2 + d * α)
      (y := 1 / 2 - d / 2 + d * β) (z := d * γ) ha.le hb.le (by positivity)
      (by simp only [α]; ring))
    (by
      rw [sum_eq_three, sum_eq_three,
        show p c' = p a + (β • (p b - p a) + γ • (p c - p a)) by rw [← hsolve]; abel]
      simp only [α, Complex.real_smul]
      push_cast
      ring)
  have hcc := congrFun this c
  simp [hac.symm, hbc.symm, hne] at hcc
  rcases hcc with e | e <;> linarith

/-- Near an inner point of an edge in no triangle the space is an interval, which a puncture
disconnects; so every edge is in a triangle. -/
theorem exists_triangle_of_edge {a b : Fin T.numVertices} (hab : a ≠ b)
    (he : {a, b} ∈ T.faces) : ∃ c, c ≠ a ∧ c ≠ b ∧ {a, b, c} ∈ T.faces := by
  by_contra! hno
  have hmem : ∀ s : ℝ, |s| ≤ 1 / 2 →
      (Pi.single a (1 / 2 - s) + Pi.single b (1 / 2 + s) : Fin T.numVertices → ℝ) ∈
        T.complex.stdRealization := fun s hs => by
    obtain ⟨h1, h2⟩ := abs_le.1 hs
    refine closedFace_subset_realization T.complex he ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
    · simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> linarith
    · simp [Finset.sum_add_distrib]; ring
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [hv.1, hv.2]
  let x : ℝ → T.complex.stdRealization := fun s =>
    if hs : |s| ≤ 1 / 2 then ⟨_, hmem s hs⟩ else ⟨_, hmem 0 (by norm_num)⟩
  have hxb : ∀ s, |s| ≤ 1 / 2 → (x s : Fin T.numVertices → ℝ) b = 1 / 2 + s := fun s hs => by
    simp only [x, dif_pos hs]
    simp [hab.symm]
  have hxa : ∀ s, |s| ≤ 1 / 2 → (x s : Fin T.numVertices → ℝ) a = 1 / 2 - s := fun s hs => by
    simp only [x, dif_pos hs]
    simp [hab]
  have hxc : ContinuousAt x 0 := by
    have hev : x =ᶠ[𝓝 0] fun s => ⟨(Pi.single a (1 / 2 - max (-(1 / 2)) (min (1 / 2) s)) +
        Pi.single b (1 / 2 + max (-(1 / 2)) (min (1 / 2) s))),
        hmem _ (abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)⟩ := by
      filter_upwards [Ioo_mem_nhds (show (-(1 / 2) : ℝ) < 0 by norm_num)
        (show (0 : ℝ) < 1 / 2 by norm_num)] with s hs
      have hs' : |s| ≤ 1 / 2 := abs_le.2 ⟨hs.1.le, hs.2.le⟩
      simp only [x, dif_pos hs', min_eq_right hs.2.le, max_eq_right hs.1.le]
    refine ContinuousAt.congr (Continuous.continuousAt ?_) hev.symm
    exact Continuous.subtype_mk (continuous_pi fun v => by
      simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> fun_prop) _
  have hU : {y : T.complex.stdRealization | 0 < (y : Fin T.numVertices → ℝ) a ∧
      0 < (y : Fin T.numVertices → ℝ) b} ∈ 𝓝 (x 0) := by
    refine (IsOpen.inter (isOpen_lt continuous_const ((continuous_apply a).comp
      continuous_subtype_val)) (isOpen_lt continuous_const ((continuous_apply b).comp
      continuous_subtype_val))).mem_nhds ⟨?_, ?_⟩
    · show 0 < (x 0 : Fin T.numVertices → ℝ) a
      rw [hxa 0 (by norm_num)]; norm_num
    · show 0 < (x 0 : Fin T.numVertices → ℝ) b
      rw [hxb 0 (by norm_num)]; norm_num
  obtain ⟨V, hV, hVU, hconn, -⟩ := h.punctured (x 0) _ hU
  -- the edge is all there is
  have hline : ∀ y ∈ V, (y : Fin T.numVertices → ℝ) b = 1 / 2 → y = x 0 := fun y hy hyb => by
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
    have hsub : s ⊆ {a, b} := fun v hv => by
      by_contra hv'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv'
      refine hno v hv'.1 hv'.2 (T.down_closed s hs _ ?_ (Finset.insert_nonempty _ _))
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨mem_of_mem_closedFace_of_ne_zero hys (hVU hy).1.ne',
        mem_of_mem_closedFace_of_ne_zero hys (hVU hy).2.ne', hv⟩
    have hy2 := closedFace_mono hsub hys
    refine Subtype.ext (funext fun v => ?_)
    by_cases hva : v = a
    · subst hva
      rw [hxa 0 (by norm_num)]
      have := hy2.1.2
      rw [Fintype.sum_eq_add v b hab fun w hw => hy2.2 w (by simpa using hw)] at this
      linarith
    by_cases hvb : v = b
    · subst hvb; rw [hxb 0 (by norm_num), hyb]; ring
    rw [hy2.2 v (by simp [hva, hvb]), show x 0 = ⟨_, hmem 0 (by norm_num)⟩ from dif_pos (by norm_num)]
    simp [hva, hvb]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hxc.preimage_mem_nhds hV)
  set s := min (δ / 2) (1 / 4)
  have hs0 : 0 < s := lt_min (by linarith) (by norm_num)
  have hsd : s < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hs4 : s ≤ 1 / 4 := min_le_right _ _
  have hmemV : ∀ r, |r| = s → x r ∈ V \ {x 0} := fun r hr => by
    refine ⟨hball (by simpa [hr] using hsd), fun e => ?_⟩
    have := congrArg (fun y : T.complex.stdRealization => (y : Fin T.numVertices → ℝ) b) e
    simp only [hxb r (by linarith), hxb 0 (by norm_num)] at this
    have : r = 0 := by linarith
    rw [this, abs_zero] at hr
    exact hs0.ne hr
  have := hconn.intermediate_value (hmemV (-s) (by rw [abs_neg, abs_of_pos hs0]))
    (hmemV s (abs_of_pos hs0))
    ((continuous_apply b).comp continuous_subtype_val).continuousOn
  obtain ⟨y, hy, hyb⟩ := this (show (1 / 2 : ℝ) ∈ Icc _ _ from by
    simp only [Function.comp_apply]
    rw [hxb _ (by rw [abs_neg, abs_of_pos hs0]; linarith), hxb _ (by rw [abs_of_pos hs0]; linarith)]
    exact ⟨by linarith, by linarith⟩)
  exact hy.2 (hline y hy.1 hyb)

/-- Triangles at a vertex are joined across edges. -/
theorem joined (w : Fin T.numVertices) (F : Finset (Fin T.numVertices) → Prop)
    (hF : ∀ u a b, u ≠ w → a ≠ u → a ≠ w → b ≠ u → b ≠ w → {a, u, w} ∈ T.faces →
      {b, u, w} ∈ T.faces → (F {a, u, w} ↔ F {b, u, w}))
    {s t : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) (ht : t ∈ T.faces)
    (hs3 : s.card = 3) (ht3 : t.card = 3) (hws : w ∈ s) (hwt : w ∈ t) (hFs : F s) : F t := by
  classical
  by_contra hFt
  set x := T.complex.vertex w
  have hxv : ∀ v, (x : Fin T.numVertices → ℝ) v = if v = w then 1 else 0 := vertex_apply T.complex w
  have hU : {y : T.complex.stdRealization | 0 < (y : Fin T.numVertices → ℝ) w} ∈ 𝓝 x :=
    (isOpen_lt continuous_const ((continuous_apply w).comp continuous_subtype_val)).mem_nhds
      (show 0 < (x : Fin T.numVertices → ℝ) w by rw [hxv, if_pos rfl]; exact one_pos)
  obtain ⟨V, hV, hVU, hconn, -⟩ := h.punctured x _ hU
  let R : Prop → Set T.complex.stdRealization := fun q =>
    ⋃ r ∈ {r | r ∈ T.faces ∧ r.card = 3 ∧ w ∈ r ∧ (F r ↔ q)},
      {y | (y : Fin T.numVertices → ℝ) ∈ closedFace r}
  have hclosed : ∀ q, IsClosed (R q) := fun q => (Set.toFinite _).isClosed_biUnion fun r _ =>
    (isClosed_closedFace r).preimage continuous_subtype_val
  -- every point near the vertex is in a triangle at it
  have hcover : V ⊆ R True ∪ R False := fun y hy => by
    obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.1 y.2
    have hwr := mem_of_mem_closedFace_of_ne_zero hyr (hVU hy).ne'
    have hcard := h.card_le r hr
    obtain ⟨r', hr', hr3, hrr⟩ : ∃ r', r' ∈ T.faces ∧ r'.card = 3 ∧ r ⊆ r' := by
      have hpos := (T.nonempty_of_mem r hr).card_pos
      obtain h1 | h1 | h1 : r.card = 1 ∨ r.card = 2 ∨ r.card = 3 := by omega
      · exact ⟨s, hs, hs3, fun v hv => by
          obtain ⟨u, rfl⟩ := Finset.card_eq_one.1 h1
          rw [Finset.mem_singleton.1 hv, ← Finset.mem_singleton.1 hwr]; exact hws⟩
      · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 h1
        obtain ⟨c, hcu, hcv, hc⟩ := h.exists_triangle_of_edge huv hr
        exact ⟨_, hc, Finset.card_eq_three.2 ⟨u, v, c, huv, hcu.symm, hcv.symm, rfl⟩,
          by simp [Finset.insert_subset_iff]⟩
      · exact ⟨r, hr, h1, Subset.rfl⟩
    rcases em (F r') with hq | hq
    · exact Or.inl (mem_biUnion (x := r') ⟨hr', hr3, hrr hwr, by simp [hq]⟩ (closedFace_mono hrr hyr))
    · exact Or.inr
        (mem_biUnion (x := r') ⟨hr', hr3, hrr hwr, by simp [hq]⟩ (closedFace_mono hrr hyr))
  have hmeet : ∀ y, y ∈ R True → y ∈ R False → y = x := by
    intro y hy hy'
    simp only [R, mem_iUnion₂] at hy hy'
    obtain ⟨r, ⟨hr, hr3, hwr, hq⟩, hyr⟩ := hy
    obtain ⟨r', ⟨hr', hr3', hwr', hq'⟩, hyr'⟩ := hy'
    simp only [iff_true, iff_false] at hq hq'
    have hcap : (y : Fin T.numVertices → ℝ) ∈ closedFace (r ∩ r') := ⟨hyr.1, fun v hv => by
      rcases not_and_or.1 (mt Finset.mem_inter.2 hv) with hv | hv
      exacts [hyr.2 v hv, hyr'.2 v hv]⟩
    by_contra hne
    -- the two triangles then share an edge at the vertex
    obtain ⟨u, hu, huw⟩ : ∃ u ∈ r ∩ r', u ≠ w := by
      by_contra! hall
      refine hne (Subtype.ext (funext fun v => ?_))
      rw [hxv]
      split_ifs with hv
      · subst hv
        have := hcap.1.2
        rwa [Fintype.sum_eq_single v fun i hi => hcap.2 i fun hm => hi (hall i hm)] at this
      · exact hcap.2 v fun hm => hv (hall v hm)
    obtain ⟨hur, hur'⟩ := Finset.mem_inter.1 hu
    have hthird : ∀ {r : Finset (Fin T.numVertices)}, r.card = 3 → u ∈ r → w ∈ r →
        ∃ a, a ≠ u ∧ a ≠ w ∧ r = {a, u, w} := fun {r} h3 hu hw => by
      obtain ⟨a, ha, hau⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {u, w}) (t := r)
        (by rw [Finset.card_pair huw]; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hau
      refine ⟨a, hau.1, hau.2, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
      · simp [Finset.insert_subset_iff, ha, hu, hw]
      · rw [h3, Finset.card_eq_three.2 ⟨a, u, w, hau.1, hau.2, huw, rfl⟩]
    obtain ⟨a, hau, haw, rfl⟩ := hthird hr3 hur hwr
    obtain ⟨b, hbu, hbw, rfl⟩ := hthird hr3' hur' hwr'
    exact hq' ((hF u a b huw hau haw hbu hbw hr hr').1 hq)
  have hpoint : ∀ {r q}, r ∈ T.faces → r.card = 3 → w ∈ r → (F r ↔ q) →
      ∃ y ∈ V \ {x}, y ∈ R q := by
    intro r q hr hr3 hwr hq
    obtain ⟨u, hu, huw⟩ := Finset.exists_mem_ne (s := r) (by omega) w
    let g : ℝ → (Fin T.numVertices → ℝ) := fun τ => (1 - τ) • Pi.single w 1 + τ • Pi.single u 1
    have hg : ∀ τ ∈ Icc (0 : ℝ) 1, g τ ∈ closedFace r := fun τ hτ =>
      convex_closedFace r (single_mem_closedFace hwr) (single_mem_closedFace hu)
        (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel _ _)
    obtain ⟨W, hW, hWV⟩ := mem_nhds_subtype _ x V |>.1 hV
    have hgc : Continuous g := by fun_prop
    have hg0 : g 0 = x := funext fun v => by simp [g, hxv, Pi.single_apply]
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      (hgc.continuousAt.preimage_mem_nhds (hg0.symm ▸ hW) : g ⁻¹' W ∈ 𝓝 (0 : ℝ))
    set τ := min (δ / 2) 1
    have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨le_min (by linarith) zero_le_one, min_le_right _ _⟩
    have hτ0 : 0 < τ := lt_min (by linarith) one_pos
    let y : T.complex.stdRealization := ⟨g τ, closedFace_subset_realization T.complex hr (hg τ hτ)⟩
    refine ⟨y, ⟨hWV (hball ?_), fun e => ?_⟩, mem_biUnion (x := r) ⟨hr, hr3, hwr, hq⟩ (hg τ hτ)⟩
    · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hτ0]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · have := congrArg (fun y : T.complex.stdRealization => (y : Fin T.numVertices → ℝ) u) e
      simp [y, g, hxv, huw] at this
      exact hτ0.ne' this
  obtain ⟨y, hy, hyR⟩ := hpoint (q := True) hs hs3 hws (by simp [hFs])
  obtain ⟨y', hy', hyR'⟩ := hpoint (q := False) ht ht3 hwt (by simp [hFt])
  obtain ⟨z, hz, hz'⟩ := isPreconnected_closed_iff.1 hconn (R True) (R False) (hclosed _)
    (hclosed _) (sdiff_subset.trans hcover) ⟨y, hy, hyR⟩ ⟨y', hy', hyR'⟩
  exact hz.2 (hmeet z hz'.1 hz'.2)

/-- **Coherence.** -/
theorem isCoherent {ε : ℝ} (hε : ε ≠ 0) :
    IsCoherent T.complex.toPreAbstractSimplicialComplex (areaOrderings T p ε) := by
  have hrot : ∀ a b c, ![a, b, c] ∈ areaOrderings T p ε → ![b, c, a] ∈ areaOrderings T p ε :=
    fun a b c hc => by
      obtain ⟨h1, h2, h3, hf, hp⟩ := mem_areaOrderings.1 hc
      refine mem_areaOrderings.2 ⟨h3, h1.symm, h2.symm, ?_, by rwa [area_rotate]⟩
      rwa [Finset.pair_comm c a, Finset.insert_comm b a]
  have hpos : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ T.faces →
      ![a, b, c] ∈ areaOrderings T p ε ∨ ![a, c, b] ∈ areaOrderings T p ε := fun a b c h1 h2 h3 hf => by
    rcases (mul_ne_zero hε (h.area_ne_zero h1 h2 h3 hf)).lt_or_gt with hl | hg
    · refine Or.inr (mem_areaOrderings.2 ⟨h2, h1, h3.symm, ?_, ?_⟩)
      · rwa [Finset.pair_comm c b]
      · rw [area_swap]; linarith
    · exact Or.inl (mem_areaOrderings.2 ⟨h1, h2, h3, hf, hg⟩)
  have oneSided : ∀ d : T.complex.toPreAbstractSimplicialComplex.Dart,
      IsFree (areaOrderings T p ε) d → ¬ IsFree (areaOrderings T p ε) d.swap := fun d hd hd' => by
    obtain ⟨c, hca, hcb, hc⟩ := h.exists_triangle_of_edge d.2.1 d.2.2
    rcases hpos _ _ _ d.2.1 hca.symm hcb.symm hc with hc' | hc'
    · exact hd c hc'
    · exact hd' c (hrot _ _ _ (hrot _ _ _ hc'))
  refine
    { rotate := hrot
      triangle := fun a b c hc => ⟨(mem_areaOrderings.1 hc).1, (mem_areaOrderings.1 hc).2.1,
        (mem_areaOrderings.1 hc).2.2.1, (mem_areaOrderings.1 hc).2.2.2.1⟩
      positive := hpos
      asymm := fun a b c hc hc' => ?_
      unique := fun a b c c' hc hc' => h.unique hc hc'
      oneSided := oneSided
      twoFree := fun d d' e hd hd' _ hdd _ => ?_
      card_le_three := h.card_le
      dart_at := fun x => ?_
      joined := fun w F hF s t hs ht hs3 ht3 hws hwt => h.joined w F hF hs ht hs3 ht3 hws hwt }
  · have h1 := (mem_areaOrderings.1 hc).2.2.2.2
    have h2 := (mem_areaOrderings.1 hc').2.2.2.2
    rw [area_swap] at h2
    linarith
  · -- the triangles at the vertex form one fan
    obtain ⟨⟨w, a⟩, hwa, hfa⟩ := d
    obtain ⟨⟨w', a'⟩, hwa', hfa'⟩ := d'
    simp only at hdd
    subst hdd
    have hlast : ∀ {u : Fin T.numVertices} (hu : w ≠ u) (hf : {w, u} ∈ T.faces),
        IsFree (areaOrderings T p ε) (⟨(w, u), hu, hf⟩ :
          T.complex.toPreAbstractSimplicialComplex.Dart) →
        ∃ z, ![w, z, u] ∈ areaOrderings T p ε := fun {u} hu hf hfree => by
      obtain ⟨z, hz⟩ := Classical.not_forall_not.1 (oneSided _ hfree)
      exact ⟨z, hrot _ _ _ hz⟩
    obtain ⟨z, hz⟩ := hlast hwa hfa hd
    obtain ⟨z', hz'⟩ := hlast hwa' hfa' hd'
    set P := areaOrderings T p ε
    -- the fan that ends at `a`
    let Back : Fin T.numVertices → Prop :=
      Relation.ReflTransGen (fun u v => ![w, v, u] ∈ P) a
    let F : Finset (Fin T.numVertices) → Prop := fun r =>
      ∃ u v, ![w, v, u] ∈ P ∧ r = {w, v, u} ∧ Back u
    have huniq : ∀ {v u u'}, ![w, v, u] ∈ P → ![w, v, u'] ∈ P → u = u' := fun h1 h2 => h.unique h1 h2
    have hpred : ∀ {v v' u}, ![w, v, u] ∈ P → ![w, v', u] ∈ P → v = v' := fun {v v' u} h1 h2 =>
      h.unique (hrot _ _ _ (hrot _ _ _ h1)) (hrot _ _ _ (hrot _ _ _ h2))
    have hback : ∀ {u v}, ![w, v, u] ∈ P → Back v → Back u := fun {u v} huv hv => by
      rcases Relation.ReflTransGen.cases_tail hv with rfl | ⟨u', hu', hstep⟩
      · exact absurd huv (hd u)
      · rwa [huniq huv hstep]
    have hkey : ∀ {u v}, ![w, v, u] ∈ P → F {w, v, u} → Back u := fun {u v} huv ⟨u', v', hp', he, hb⟩ => by
      obtain ⟨h1, h2, h3, -, -⟩ := mem_areaOrderings.1 huv
      obtain ⟨h1', h2', h3', -, harea⟩ := mem_areaOrderings.1 hp'
      have hu' : u' ∈ ({w, v, u} : Finset _) := by rw [he]; simp
      have hv' : v' ∈ ({w, v, u} : Finset _) := by rw [he]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hv'
      rcases hu' with e | e | e
      · exact absurd e.symm h2'
      · rcases hv' with e' | e' | e'
        · exact absurd e'.symm h1'
        · exact absurd (e'.trans e.symm) h3'
        · subst e e'
          have := (mem_areaOrderings.1 huv).2.2.2.2
          rw [area_swap] at harea
          linarith
      · exact e ▸ hb
    have hFz : F {w, z, a} := ⟨a, z, hz, rfl, Relation.ReflTransGen.refl⟩
    have hadj : ∀ u b c, u ≠ w → b ≠ u → b ≠ w → c ≠ u → c ≠ w → {b, u, w} ∈ T.faces →
        {c, u, w} ∈ T.faces → F {b, u, w} → F {c, u, w} := by
      intro u b c huw hbu hbw hcu hcw hfb hfc hb
      by_cases hbc : b = c
      · exact hbc ▸ hb
      have hset : ∀ x : Fin T.numVertices, ({x, u, w} : Finset _) = {w, u, x} := fun x => by
        ext; simp; tauto
      have hset' : ∀ x : Fin T.numVertices, ({x, u, w} : Finset _) = {w, x, u} := fun x => by
        ext; simp; tauto
      rcases hpos w u b huw.symm hbw.symm hbu.symm (hset b ▸ hfb) with hP1 | hP1
      · -- `b` after `u`, so `c` before
        have hBb := hkey hP1 (hset b ▸ hb)
        have hP2 : ![w, c, u] ∈ P := (hpos w u c huw.symm hcw.symm hcu.symm
          (hset c ▸ hfc)).resolve_left fun hh => hbc (huniq hP1 hh)
        have hBu : Back u := Relation.ReflTransGen.tail hBb hP1
        exact ⟨u, c, hP2, hset' c, hBu⟩
      · have hBu := hkey hP1 (hset' b ▸ hb)
        have hP2 : ![w, u, c] ∈ P := (hpos w u c huw.symm hcw.symm hcu.symm
          (hset c ▸ hfc)).resolve_right fun hh => hbc (hpred hP1 hh)
        exact ⟨c, u, hP2, hset c, hback hP2 hBu⟩
    obtain ⟨h1, h2, h3, hfz, -⟩ := mem_areaOrderings.1 hz
    obtain ⟨h1', h2', h3', hfz', -⟩ := mem_areaOrderings.1 hz'
    have hF' : F {w, z', a'} := h.joined w F
      (fun u b c hu hb hb' hc hc' hfb hfc =>
        ⟨hadj u b c hu hb hb' hc hc' hfb hfc, hadj u c b hu hc hc' hb hb' hfc hfb⟩)
      hfz hfz' (Finset.card_eq_three.2 ⟨w, z, a, h1, h2, h3, rfl⟩)
      (Finset.card_eq_three.2 ⟨w, z', a', h1', h2', h3', rfl⟩) (by simp) (by simp) hFz
    rcases Relation.ReflTransGen.cases_tail (hkey hz' hF') with e | ⟨u, -, hu⟩
    · subst e; rfl
    · exact absurd hu (hd' u)
  · obtain ⟨V, -, hVU, -, y, hy, hyne⟩ := h.punctured (T.complex.vertex x) _
      ((T.complex.isOpen_openStar x).mem_nhds (T.complex.vertex_mem_openStar_iff.2 rfl))
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 y.2
    have hpos' : 0 < (y : Fin T.numVertices → ℝ) x := hVU hy
    obtain ⟨u, hu, hux⟩ : ∃ u ∈ s, u ≠ x := by
      by_contra! hall
      refine hyne (Subtype.ext (funext fun v => ?_))
      rw [vertex_apply]
      split_ifs with hv
      · subst hv
        have := hys.1.2
        rwa [Fintype.sum_eq_single v fun i hi => hys.2 i fun hm => hi (hall i hm)] at this
      · exact hys.2 v fun hm => hv (hall v hm)
    exact ⟨⟨(x, u), hux.symm, T.down_closed s hs _ (Finset.insert_subset
      (mem_of_mem_closedFace_of_ne_zero hys hpos'.ne') (Finset.singleton_subset_iff.2 hu))
      (Finset.insert_nonempty _ _)⟩, rfl⟩

/-- An edge whose middle is an inner point of the image has a triangle on each side. -/
theorem exists_mem_of_mem_interior {ε : ℝ} (hε : ε ≠ 0) {a b : Fin T.numVertices} (hab : a ≠ b)
    (he : {a, b} ∈ T.faces)
    (hin : (1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p b ∈
      interior (range fun y : T.complex.stdRealization =>
        ∑ v, (y : Fin T.numVertices → ℝ) v • p v)) :
    ∃ c, ![a, b, c] ∈ areaOrderings T p ε := by
  classical
  set Λ : T.complex.stdRealization → ℂ := fun y => ∑ v, (y : Fin T.numVertices → ℝ) v • p v
  set m : ℂ := (1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p b with hm
  have hK : CompactSpace T.complex.stdRealization :=
    isCompact_iff_compactSpace.1 (isCompact_realization T.complex)
  have hne : p b - p a ≠ 0 := fun e => by
    obtain ⟨c, hca, hcb, hc⟩ := h.exists_triangle_of_edge hab he
    refine h.area_ne_zero hab hca.symm hcb.symm hc ?_
    simp [area, e]
  let ν : ℂ := (ε : ℂ) * Complex.I * (p b - p a)
  have hy₀mem : (Pi.single a (1 / 2) + Pi.single b (1 / 2) : Fin T.numVertices → ℝ) ∈
      closedFace ({a, b} : Finset _) := by
    refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
    · simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> norm_num
    · simp [Finset.sum_add_distrib]; norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [hv.1, hv.2]
  let y₀ : T.complex.stdRealization := ⟨_, closedFace_subset_realization T.complex he hy₀mem⟩
  have hy₀ : Λ y₀ = m := by
    simp only [Λ, y₀, hm, Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply,
      ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hev : ∀ᶠ k : ℕ in atTop, m + (1 / (k + 1 : ℝ)) • ν ∈ range Λ := by
    have ht : Tendsto (fun k : ℕ => m + (1 / (k + 1 : ℝ)) • ν) atTop (𝓝 m) := by
      convert (tendsto_const_nhds (x := m)).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const ν) using 2
      simp
    exact ht.eventually (mem_interior_iff_mem_nhds.1 hin)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  choose y hy using fun k => hN (k + N) (Nat.le_add_left _ _)
  choose r hr hyr using fun k => mem_iUnion₂.1 (y k).2
  obtain ⟨s, hs⟩ := Finite.exists_infinite_fiber r
  have hinf : (r ⁻¹' {s}).Infinite := Set.infinite_coe_iff.1 hs
  obtain ⟨k₀, hk₀⟩ := hinf.nonempty
  have hsf : s ∈ T.faces := hk₀ ▸ hr k₀
  -- the face holds the middle of the edge
  have hy₀s : (y₀ : Fin T.numVertices → ℝ) ∈ closedFace s := by
    have hΛc : Continuous Λ := by
      refine continuous_finsetSum _ fun v _ => ?_
      exact ((continuous_apply v).comp continuous_subtype_val).smul continuous_const
    have hemb := hΛc.isClosedEmbedding fun u v e => h.injective u v e
    have hlim : Tendsto y atTop (𝓝 y₀) := by
      rw [hemb.toIsEmbedding.isInducing.tendsto_nhds_iff]
      have : Λ ∘ y = fun k => m + (1 / ((k + N : ℕ) + 1 : ℝ)) • ν := funext hy
      rw [this, hy₀]
      convert (tendsto_const_nhds (x := m)).add (((tendsto_one_div_add_atTop_nhds_zero_nat
        (𝕜 := ℝ)).comp (tendsto_atTop_mono (fun k => Nat.le_add_right k N) tendsto_id)).smul_const
          ν) using 2
      all_goals simp
    refine ((isClosed_closedFace s).preimage
      (continuous_subtype_val : Continuous (Subtype.val : T.complex.stdRealization → _))
      ).mem_of_frequently_of_tendsto ?_ hlim
    exact (Nat.frequently_atTop_iff_infinite.2 hinf).mono fun k hk => by
      rw [mem_preimage]; exact (show r k = s from hk) ▸ hyr k
  have has : a ∈ s := mem_of_mem_closedFace_of_ne_zero hy₀s (by simp [y₀, hab])
  have hbs : b ∈ s := mem_of_mem_closedFace_of_ne_zero hy₀s (by simp [y₀, hab.symm])
  -- its third vertex is on the side of `ν`
  set δ : ℝ := 1 / ((k₀ + N : ℕ) + 1 : ℝ)
  have hks : (y k₀ : Fin T.numVertices → ℝ) ∈ closedFace s := (show r k₀ = s from hk₀) ▸ hyr k₀
  have hsum : ∑ v ∈ s, (y k₀ : Fin T.numVertices → ℝ) v * area p a b v =
      δ * (ε * Complex.normSq (p b - p a)) := by
    have hlin : ∀ f : Fin T.numVertices → ℝ, ∑ v, f v = 1 →
        ∑ v, f v * area p a b v = (conj (p b - p a) * ((∑ v, f v • p v) - p a)).im := fun f hf => by
      have : (∑ v, f v • p v) - p a = ∑ v, f v • (p v - p a) := by
        simp only [smul_sub, Finset.sum_sub_distrib]
        rw [← Finset.sum_smul, hf, one_smul]
      rw [this, Finset.mul_sum, Complex.im_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [area, Complex.mul_im, Complex.real_smul]
      ring
    rw [Finset.sum_subset (Finset.subset_univ s) fun v _ hv => by rw [hks.2 v hv, zero_mul],
      hlin _ hks.1.2, show (∑ v, (y k₀ : Fin T.numVertices → ℝ) v • p v) = m + δ • ν from hy k₀]
    simp [hm, ν, Complex.normSq_apply, Complex.mul_im, Complex.mul_re, Complex.real_smul]
    ring
  have hne' : ∑ v ∈ s, (y k₀ : Fin T.numVertices → ℝ) v * area p a b v ≠ 0 := by
    rw [hsum]
    exact mul_ne_zero (by positivity) (mul_ne_zero hε (Complex.normSq_pos.2 hne).ne')
  obtain ⟨c, hcs, hc0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
  have hca : c ≠ a := fun e => hc0 (by subst e; rw [area_self, mul_zero])
  have hcb : c ≠ b := fun e => hc0 (by
    subst e
    simp [area, Complex.mul_im]
    exact Or.inr (by ring))
  have hseq : ({a, b, c} : Finset _) = s := by
    refine Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, has, hbs, hcs]) ?_
    rw [Finset.card_eq_three.2 ⟨a, b, c, hab, hca.symm, hcb.symm, rfl⟩]
    exact h.card_le s hsf
  refine ⟨c, mem_areaOrderings.2 ⟨hab, hca.symm, hcb.symm, hseq ▸ hsf, ?_⟩⟩
  have hb0 : area p a b b = 0 := by simp [area, Complex.mul_im]; ring
  rw [← hseq, Finset.sum_insert (by simp [hab, hca.symm]), Finset.sum_pair hcb.symm, area_self,
    hb0, mul_zero, mul_zero, zero_add, zero_add] at hsum
  have hpos : 0 < (y k₀ : Fin T.numVertices → ℝ) c * (ε * area p a b c) := by
    have : (y k₀ : Fin T.numVertices → ℝ) c * (ε * area p a b c) =
        δ * (ε ^ 2 * Complex.normSq (p b - p a)) := by linear_combination ε * hsum
    rw [this]
    exact mul_pos (by positivity) (mul_pos (by positivity) (Complex.normSq_pos.2 hne))
  exact (pos_iff_pos_of_mul_pos hpos).1 (lt_of_le_of_ne (hks.1.1 c) fun e => hc0 (by rw [← e, zero_mul]))

/-- Near the middle of an edge the points on the side of a triangle are in it. -/
theorem eventually_mem_range {a b c : Fin T.numVertices} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hf : {a, b, c} ∈ T.faces) :
    ∀ᶠ z in 𝓝 ((1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p b),
      0 ≤ (conj (p b - p a) * (z - p a)).im / area p a b c →
        z ∈ range fun y : T.complex.stdRealization =>
          ∑ v, (y : Fin T.numVertices → ℝ) v • p v := by
  set A := area p a b c with hA
  have hA0 := h.area_ne_zero hab hac hbc hf
  set m : ℂ := (1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p b with hm
  let γ : ℂ → ℝ := fun z => (conj (p b - p a) * (z - p a)).im / A
  let β : ℂ → ℝ := fun z => (conj (z - p a) * (p c - p a)).im / A
  have hγ : γ m = 0 := by
    simp [γ, hm, Complex.mul_im, Complex.mul_re, Complex.real_smul]
    exact Or.inl (by ring)
  have hβ : β m = 1 / 2 := by
    simp only [β]
    rw [div_eq_iff (hA ▸ hA0)]
    simp [hm, hA, area, Complex.mul_im, Complex.mul_re, Complex.real_smul]
    ring
  have h1 : ∀ᶠ z in 𝓝 m, 0 < β z :=
    (by fun_prop : Continuous β).continuousAt.eventually_const_lt (by rw [hβ]; norm_num)
  have h2 : ∀ᶠ z in 𝓝 m, 0 < 1 - β z - γ z :=
    (by fun_prop : Continuous fun z => 1 - β z - γ z).continuousAt.eventually_const_lt
      (by simp only [hβ, hγ]; norm_num)
  filter_upwards [h1, h2] with z hz1 hz2 hz3
  refine ⟨⟨_, closedFace_subset_realization T.complex hf (mem_face_three (a := a) (b := b) (c := c)
    hz2.le hz1.le (show 0 ≤ γ z from hz3) (by ring))⟩, ?_⟩
  simp only [sum_eq_three]
  refine smul_right_injective ℂ (hA ▸ hA0 : A ≠ 0) ?_
  have e1 : A * β z = (conj (z - p a) * (p c - p a)).im := mul_div_cancel₀ _ (hA ▸ hA0)
  have e2 : A * γ z = (conj (p b - p a) * (z - p a)).im := mul_div_cancel₀ _ (hA ▸ hA0)
  simp only [smul_add, smul_smul, mul_sub, mul_one, e1, e2]
  apply Complex.ext <;>
    simp [hA, area, Complex.mul_im, Complex.mul_re, Complex.real_smul] <;> ring

/-- The middle of an edge with a triangle on each side is an inner point of the image. -/
theorem middle_mem_interior {ε : ℝ} {a b c c' : Fin T.numVertices}
    (hc : ![a, b, c] ∈ areaOrderings T p ε) (hc' : ![b, a, c'] ∈ areaOrderings T p ε) :
    (1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p b ∈
      interior (range fun y : T.complex.stdRealization =>
        ∑ v, (y : Fin T.numVertices → ℝ) v • p v) := by
  obtain ⟨hab, hac, hbc, hf, hp⟩ := mem_areaOrderings.1 hc
  obtain ⟨hba, hbc', hac', hf', hp'⟩ := mem_areaOrderings.1 hc'
  have e2 := h.eventually_mem_range hba hbc' hac' hf'
  rw [add_comm] at e2
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [h.eventually_mem_range hab hac hbc hf, e2] with z hz hz'
  by_cases hs : 0 ≤ (conj (p b - p a) * (z - p a)).im / area p a b c
  · exact hz hs
  refine hz' ?_
  have : (conj (p a - p b) * (z - p b)).im = -(conj (p b - p a) * (z - p a)).im := by
    simp [Complex.mul_im]
    ring
  rw [this]
  have hneg : (conj (p b - p a) * (z - p a)).im / area p a b c < 0 := not_le.1 hs
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos hp with ⟨he, hA⟩ | ⟨he, hA⟩
  · have hA' := (pos_iff_pos_of_mul_pos hp').1 he
    have hn := (div_neg_iff.1 hneg).resolve_left fun x => absurd x.2 hA.not_gt
    exact div_nonneg (by linarith [hn.1]) hA'.le
  · have hA' : area p b a c' < 0 := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hp' with ⟨he', -⟩ | ⟨-, h'⟩
      · exact absurd he' he.not_gt
      · exact h'
    have hn := (div_neg_iff.1 hneg).resolve_right fun x => absurd x.2 hA.not_gt
    exact div_nonneg_of_nonpos (by linarith [hn.1]) hA'.le

end IsStraight

end TuraevViro.Surfaces
