/-
Tests for the double branched cover of a surface with an ideal triangulation.
-/
import Canon.Surface.IdealTriangulation.DoubleBranchedCover
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.IdealTriangulation.OneTriangle
import Canon.Lemmas.Surface.PuncturedTorusTriangulation
import Canon.Skein.Teichmuller.Bonahon.Triangulation.Sanity

/-!
# Tests for `Surface.IdealTriangulation.IsDoubleBranchedCover`

The dual graph of an ideal triangulation has one vertex in the interior of every face, and it
meets every face exactly in the three segments from the barycentre to the midpoints of the sides;
so it crosses every edge of the triangulation at one point only, the midpoint.

Every triangulation whose faces can be coloured with two colours, faces with a common edge
getting different colours, has a double branched cover: the curve `w ^ 2 = s` over the surface,
for a function `s` which vanishes at the barycentres only and is a negative real number exactly
on the rest of the dual graph.  This covers the ideal triangle, where the cover is the hexagon of
the source, and the once-punctured torus cut into two triangles.

A double branched cover is onto and has one point over the barycentre of every face, whose
neighbourhoods are the preimages of the neighbourhoods of the barycentre; it is not the identity
map nor the projection of two disjoint copies of the surface.  Over the complement of the
vertices of the dual graph it is not made of two copies of that complement either: the two
sheets are exchanged around every vertex, because their label changes across each of the three
segments of the dual graph that meet there.

Across every single edge of the dual graph the sheets are exchanged: on the once-punctured
torus this excludes the other classes with the same branch points, which differ from the class
of the intersection with the dual graph by a class of the torus.

One test links the notion with the structure `CutBranchedCover`, which carries the covering
involution as data.
-/

namespace Surface

namespace IdealTriangulation

namespace DoubleBranchedCoverSanity

open Set

universe u

section DualGraph

variable {S : Type u} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)

/-- Value. The three barycentric coordinates of the barycentre are `1 / 3`. -/
theorem idealTriangleBarycentre_apply (k : Fin 3) :
    (idealTriangleBarycentre : Fin 3 → ℝ) k = 1 / 3 :=
  rfl

/-- Value. A point of a face is a vertex of the dual graph exactly when it is the barycentre of
the face: the dual graph has one vertex in every face. -/
theorem faceMap_mem_dualVertexSet_iff (f : F) (x : idealTriangle) :
    T.faceMap f x ∈ T.dualVertexSet ↔ x = idealTriangleBarycentre := by
  constructor
  · rintro ⟨g, hg⟩
    exact ((T.eq_of_faceMap_eq_of_pos (fun i => by
      rw [idealTriangleBarycentre_apply]; norm_num) hg).2).symm
  · rintro rfl
    exact ⟨f, rfl⟩

/-- Property. The vertices of the dual graph correspond to the faces: there are as many. -/
theorem ncard_dualVertexSet : T.dualVertexSet.ncard = Nat.card F := by
  have hinj : Function.Injective fun f => T.faceMap f idealTriangleBarycentre := fun f g h =>
    (T.eq_of_faceMap_eq_of_pos (fun i => by
      rw [idealTriangleBarycentre_apply]; norm_num) h).1
  exact Set.ncard_range_of_injective hinj

/-- Property. The vertices of the dual graph lie in the interior of the faces: none of them is
on an edge of the triangulation. -/
theorem dualVertexSet_disjoint_edgeSet (e : E) : Disjoint T.dualVertexSet (T.edgeSet e) := by
  rw [Set.disjoint_left]
  rintro _ ⟨f, rfl⟩
  exact T.faceMap_notMem_edgeSet_of_pos (fun i => by
    rw [idealTriangleBarycentre_apply]; norm_num) e

/-- Value. The dual graph meets a face exactly in the three segments from the barycentre to the
midpoints of the sides: the points with two equal coordinates which are not less than the
third. -/
theorem faceMap_mem_dualGraph_iff (f : F) (x : idealTriangle) :
    T.faceMap f x ∈ T.dualGraph ↔
      ∃ k : Fin 3, (x : Fin 3 → ℝ) k = (x : Fin 3 → ℝ) (k + 1) ∧
        (x : Fin 3 → ℝ) (k + 2) ≤ (x : Fin 3 → ℝ) k := by
  constructor
  · rintro ⟨g, m, z, hz1, hz2, hzx⟩
    rcases T.faceMap_eq_faceMap_iff.1 hzx with ⟨-, rfl⟩ | ⟨k, l, -, -, hzk, hxl, h1, h2⟩
    · exact ⟨m, hz1, hz2⟩
    · have hs := idealTriangle_sum_three z.2
      have n0 := idealTriangle_nonneg z.2 0
      have n1 := idealTriangle_nonneg z.2 1
      have n2 := idealTriangle_nonneg z.2 2
      refine ⟨l, ?_, ?_⟩
      · show (x : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (l + 1)
        rw [show (x : Fin 3 → ℝ) l = (z : Fin 3 → ℝ) (k + 1) from h1,
          show (x : Fin 3 → ℝ) (l + 1) = (z : Fin 3 → ℝ) k from h2]
        fin_cases m <;> fin_cases k <;> simp at hz1 hz2 hzk ⊢ <;> linarith
      · show (x : Fin 3 → ℝ) (l + 2) ≤ (x : Fin 3 → ℝ) l
        rw [show (x : Fin 3 → ℝ) (l + 2) = 0 from hxl,
          show (x : Fin 3 → ℝ) l = (z : Fin 3 → ℝ) (k + 1) from h1]
        exact idealTriangle_nonneg z.2 _
  · rintro ⟨k, h1, h2⟩
    exact ⟨f, k, x, h1, h2, rfl⟩

/-- Property. The vertices of the dual graph are points of the dual graph. -/
theorem dualVertexSet_subset_dualGraph : T.dualVertexSet ⊆ T.dualGraph := by
  rintro _ ⟨f, rfl⟩
  exact (faceMap_mem_dualGraph_iff T f _).2 ⟨0, rfl, le_rfl⟩

/-- Property. The dual graph crosses a side of a face at its midpoint only: a point of a side
lies on the dual graph exactly when its parameter is `1 / 2`. -/
theorem isSidePoint_mem_dualGraph_iff {f : F} {k : Fin 3} {t : ℝ} {s : S}
    (h : T.IsSidePoint f k t s) : s ∈ T.dualGraph ↔ t = 1 / 2 := by
  obtain ⟨x, hx0, rfl, rfl⟩ := h
  have hs := idealTriangle_sum x.2 k
  have n0 := idealTriangle_nonneg x.2 k
  have n1 := idealTriangle_nonneg x.2 (k + 1)
  rw [faceMap_mem_dualGraph_iff]
  constructor
  · rintro ⟨m, hm1, hm2⟩
    fin_cases m <;> fin_cases k <;> simp at hm1 hm2 hx0 hs n0 n1 ⊢ <;> linarith
  · intro ht
    exact ⟨k, by linarith, by linarith⟩

/-- Property. The dual graph meets every edge of the triangulation at exactly one point: the
edge of the dual graph across an edge `e` crosses `e` once. -/
theorem existsUnique_mem_dualGraph_edgeSet (e : E) :
    ∃! s, s ∈ T.dualGraph ∧ s ∈ T.edgeSet e := by
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  have hp := T.isSidePoint_faceMap_sideAt f k (t := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨_, ⟨(isSidePoint_mem_dualGraph_iff T hp).2 rfl,
    mem_edgeSet_iff_isSidePoint.2 ⟨f, k, _, rfl, hp⟩⟩, ?_⟩
  rintro s ⟨hs, hse⟩
  obtain ⟨g, l, t, hgl, hq⟩ := mem_edgeSet_iff_isSidePoint.1 hse
  obtain rfl := (isSidePoint_mem_dualGraph_iff T hq).1 hs
  by_cases hne : (g, l) = (f, k)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne
    exact hq.eq hp
  · have := hq.opposite hne hgl
    norm_num at this
    exact this.eq hp

/-- Non-example. A point of a median between the barycentre and a vertex is not on the dual
graph: the graph stops at the barycentre. -/
theorem faceMap_notMem_dualGraph (f : F) (x : idealTriangle)
    (h0 : (x : Fin 3 → ℝ) 0 = 1 / 6) (h1 : (x : Fin 3 → ℝ) 1 = 1 / 6) :
    T.faceMap f x ∉ T.dualGraph := by
  have hs := idealTriangle_sum_three x.2
  rw [faceMap_mem_dualGraph_iff]
  rintro ⟨k, hk1, hk2⟩
  fin_cases k <;> simp at hk1 hk2 <;> linarith

end DualGraph

section Link

variable {S : Type} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)

/-- Link. A branched double cover in the sense of the structure `CutBranchedCover`, which
carries the covering involution as data, taken over the dual graph and its vertices, is a
double branched cover of the triangulated surface. -/
theorem isDoubleBranchedCover_proj (c : CutBranchedCover T.dualGraph T.dualVertexSet) :
    T.IsDoubleBranchedCover c.proj := by
  refine ⟨c.isCoveringMapOn, c.isClosedMap, fun s hs => ?_, fun s hs => ?_, c.sheet,
    c.isLocallyConstant, fun y y' h hsh => ?_, c.mem_closure⟩
  · obtain ⟨y, rfl⟩ := c.surjective s
    have hne : y ≠ c.inv y := fun h => hs ((c.inv_eq_iff y).1 h.symm)
    have hfib : c.proj ⁻¹' {c.proj y} = {y, c.inv y} := by
      ext y'
      simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
      constructor
      · intro h
        exact c.fiber y y' h.symm
      · rintro (rfl | rfl)
        · rfl
        · exact c.proj_inv y
    rw [hfib, Set.ncard_pair hne]
  · obtain ⟨y, rfl⟩ := c.surjective s
    refine ⟨y, rfl, fun y' h => ?_⟩
    rcases c.fiber y y' h.symm with h | h
    · exact h
    · rw [h, (c.inv_eq_iff y).2 hs]
  · rcases c.fiber y.1 y'.1 h with h' | h'
    · exact Subtype.ext h'.symm
    · exfalso
      have h1 := c.sheet_inv y
      have e : y' = ⟨c.inv y.1, by
          show c.proj (c.inv y.1) ∈ T.dualGraphᶜ
          rw [c.proj_inv]; exact y.2⟩ := Subtype.ext h'
      rw [← e, ← hsh] at h1
      exact absurd h1 (by generalize c.sheet y = a; revert a; decide)

end Link

section Existence

open BonahonTriangulationRouteModels Filter Topology

variable {S : Type} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)

/-- The function on the surface whose square root gives the double branched cover when the
faces are coloured by `σ`: on the face `f` it is `P + i Q` or `P - i Q`, according to the colour
of `f`, for the polynomials `P = (3 x₀ - 1)(3 x₁ - 1)(3 x₂ - 1)` and
`Q = (x₀ - x₁)(x₁ - x₂)(x₂ - x₀)` in the barycentric coordinates. -/
noncomputable def coverFunction (σ : F → Fin 2) (x : S) : ℂ :=
  faceS (σ (T.exists_faceMap_eq x).choose)
    ((T.exists_faceMap_eq x).choose_spec.choose : idealTriangle)

variable {T} {σ : F → Fin 2}

/-- The two descriptions of the function on two glued sides agree, when the two faces have
different colours. -/
theorem faceS_eq_of_sideGlued
    (hσ : ∀ f g k l, (f, k) ≠ (g, l) → T.side f k = T.side g l → σ f ≠ σ g)
    {p q : (_ : F) × idealTriangle} (h : SideGlued T.side p q) :
    faceS (σ p.1) p.2 = faceS (σ q.1) q.2 := by
  obtain ⟨k, l, hne, hs, hpk, hql, h1, h2⟩ := h
  have hσ' := hσ _ _ _ _ hne hs
  have hsgn : sgn (σ q.1) = -sgn (σ p.1) := by
    generalize σ p.1 = a at hσ' ⊢
    generalize σ q.1 = b at hσ' ⊢
    fin_cases a <;> fin_cases b <;> simp [sgn] at hσ' ⊢
  have hsp := idealTriangle_sum_three p.2.2
  have hsq := idealTriangle_sum_three q.2.2
  apply Complex.ext
  · rw [faceS_re, faceS_re]
    fin_cases k <;> fin_cases l <;> simp at hpk hql h1 h2 <;>
      simp only [polP, hpk, hql, h1, h2] <;> ring
  · rw [faceS_im, faceS_im, hsgn]
    fin_cases k <;> fin_cases l <;> simp at hpk hql h1 h2 <;>
      simp only [polQ, hpk, hql, h1, h2] <;> ring

/-- The function on a face. -/
theorem coverFunction_faceMap
    (hσ : ∀ f g k l, (f, k) ≠ (g, l) → T.side f k = T.side g l → σ f ≠ σ g)
    (f : F) (y : idealTriangle) : coverFunction T σ (T.faceMap f y) = faceS (σ f) y := by
  have key : ∀ (g : F) (z : idealTriangle), T.faceMap g z = T.faceMap f y →
      faceS (σ g) z = faceS (σ f) y := by
    intro g z h
    rcases T.faceMap_eq_faceMap_iff.1 h with ⟨rfl, rfl⟩ | hg
    · rfl
    · exact faceS_eq_of_sideGlued hσ hg
  exact key _ _ (T.exists_faceMap_eq (T.faceMap f y)).choose_spec.choose_spec

/-- The function is continuous. -/
theorem continuous_coverFunction
    (hσ : ∀ f g k l, (f, k) ≠ (g, l) → T.side f k = T.side g l → σ f ≠ σ g) :
    Continuous (coverFunction T σ) := by
  refine continuous_def.2 fun U hU => T.isOpen_iff_faceMap.2 fun f => ?_
  have hc : Continuous fun x : idealTriangle => faceS (σ f) x := by
    have hc : ∀ k : Fin 3, Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) k := fun k =>
      (continuous_apply k).comp continuous_subtype_val
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    have hP : Continuous fun x : idealTriangle => polP x :=
      (((continuous_const.mul h0).sub continuous_const).mul
        ((continuous_const.mul h1).sub continuous_const)).mul
          ((continuous_const.mul h2).sub continuous_const)
    have hQ : Continuous fun x : idealTriangle => polQ x :=
      ((h0.sub h1).mul (h1.sub h2)).mul (h2.sub h0)
    exact (Complex.continuous_ofReal.comp hP).add
      ((Complex.continuous_ofReal.comp (continuous_const.mul hQ)).mul continuous_const)
  convert hU.preimage hc using 1
  ext x
  simp [coverFunction_faceMap hσ]

/-- The function vanishes exactly at the vertices of the dual graph. -/
theorem mem_dualVertexSet_iff_coverFunction
    (hσ : ∀ f g k l, (f, k) ≠ (g, l) → T.side f k = T.side g l → σ f ≠ σ g) (x : S) :
    x ∈ T.dualVertexSet ↔ coverFunction T σ x = 0 := by
  obtain ⟨f, y, rfl⟩ := T.exists_faceMap_eq x
  rw [faceMap_mem_dualVertexSet_iff, coverFunction_faceMap hσ]
  have hs := idealTriangle_sum_three y.2
  constructor
  · rintro rfl
    have := (alg_B _ hs).2 rfl
    apply Complex.ext <;> simp [this.1, this.2]
  · intro h
    have hP := congrArg Complex.re h
    have hQ := congrArg Complex.im h
    simp only [faceS_re, faceS_im, Complex.zero_re, Complex.zero_im, mul_eq_zero, sgn_ne,
      false_or] at hP hQ
    exact Subtype.ext ((alg_B _ hs).1 ⟨hP, hQ⟩)

/-- The function is a real number which is negative or zero exactly on the dual graph. -/
theorem mem_dualGraph_iff_coverFunction
    (hσ : ∀ f g k l, (f, k) ≠ (g, l) → T.side f k = T.side g l → σ f ≠ σ g) (x : S) :
    x ∈ T.dualGraph ↔ coverFunction T σ x ∉ Complex.slitPlane := by
  obtain ⟨f, y, rfl⟩ := T.exists_faceMap_eq x
  rw [faceMap_mem_dualGraph_iff, coverFunction_faceMap hσ, Complex.mem_slitPlane_iff, faceS_re,
    faceS_im]
  simp only [not_or, not_lt, not_not, mul_eq_zero, sgn_ne, false_or]
  have hs := idealTriangle_sum_three y.2
  constructor
  · rintro ⟨k, h1, h2⟩
    exact (pair_Γ _ hs k h1 h2).symm
  · rintro ⟨hP, hQ⟩
    obtain ⟨i, hi, hc⟩ := cube_eq_of _ hs hQ
    have hb : 0 ≤ 3 * (y : Fin 3 → ℝ) i - 1 :=
      (Odd.pow_nonneg_iff (n := 3) (by decide)).1 (by linarith)
    have := idealTriangle_sum y.2 i
    exact ⟨i, hi, by linarith⟩

/-- Every point of the dual graph is a limit, inside one face, of points at which the imaginary
part of the function has a given sign. -/
theorem exists_tendsto_coverFunction
    (hσ : ∀ f g k l, (f, k) ≠ (g, l) → T.side f k = T.side g l → σ f ≠ σ g) (x : S)
    (hx : x ∈ T.dualGraph) (ε : ℝ) (hε : ε ≠ 0) :
    ∃ φ : ℝ → S, Tendsto φ (𝓝[>] 0) (𝓝 x) ∧
      ∀ᶠ t in 𝓝[>] 0, 0 < ε * (coverFunction T σ (φ t)).im := by
  obtain ⟨f, i, ⟨y, hy⟩, hi, hle, rfl⟩ := hx
  change y i = y (i + 1) at hi
  change y (i + 2) ≤ y i at hle
  have hsum := idealTriangle_sum_three hy
  have hs3 := idealTriangle_sum hy i
  have hc2 : 0 ≤ y (i + 2) := idealTriangle_nonneg hy _
  have hb : 0 ≤ 3 * y i - 1 := by linarith
  set u := y i - y (i + 2)
  have hu : 0 ≤ u := by simp only [u]; linarith
  set g := ε * sgn (σ f)
  have hg : g ≠ 0 := mul_ne_zero hε (sgn_ne _)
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
  refine ⟨fun t => T.faceMap f (pt t), ?_, ?_⟩
  · have := (((T.continuous_faceMap f).comp hptc).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rw [Function.comp_apply, hpt0] at this
    exact this
  · have hm : 0 < min (1 / 8) (if u = 0 then 1 else u) := by
      refine lt_min (by norm_num) ?_
      split_ifs with h
      · norm_num
      · exact lt_of_le_of_ne hu (Ne.symm h)
    filter_upwards [Ioo_mem_nhdsGT hm] with t ⟨ht0, ht1⟩
    have hDt : D t = κ * t := by
      simp only [D, abs_of_pos ht0, min_eq_left (le_of_lt (lt_of_lt_of_le ht1 (min_le_left _ _)))]
    show 0 < ε * (coverFunction T σ (T.faceMap f (pt t))).im
    rw [coverFunction_faceMap hσ, faceS_im]
    show 0 < ε * (sgn (σ f) * polQ (y + D t • v))
    rw [polQ_perturb y i hi, hDt]
    have e : ε * (sgn (σ f) * (2 * (κ * t) * ((κ * t) ^ 2 - u ^ 2))) =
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
    have e2 : 2 * κ * t * (κ ^ 2 * t ^ 2 - u ^ 2) = 2 * κ * t * (t ^ 2 - u ^ 2) := by
      rcases hκ with h | h <;> rw [h] <;> ring
    rw [e2]
    rcases htu with h | ⟨hu0, htu⟩
    · have hκ' : κ = ς := by simp only [κ, if_pos h]
      rw [hκ', h, show g * (2 * ς * t * (t ^ 2 - 0 ^ 2)) = (g * ς) * (2 * t ^ 3) by ring]
      exact mul_pos hgς (by positivity)
    · have hκ' : κ = -ς := by simp only [κ, if_neg hu0.ne']
      have hsq : t ^ 2 < u ^ 2 := by nlinarith
      rw [hκ', show g * (2 * -ς * t * (t ^ 2 - u ^ 2)) = (g * ς) * (2 * (t * (u ^ 2 - t ^ 2)))
        by ring]
      exact mul_pos hgς (mul_pos two_pos (mul_pos ht0 (by linarith)))

variable (T) in
/-- Example. A surface with an ideal triangulation whose faces are coloured with two colours,
two faces with a common edge having different colours, has a double branched cover: the curve
`w ^ 2 = s` over the surface, for the function `s` of `coverFunction`, which vanishes at the
barycentres of the faces and is a negative real number on the rest of the dual graph. -/
theorem isDoubleBranchedCover_sqProj (σ : F → Fin 2)
    (hσ : ∀ f g k l, (f, k) ≠ (g, l) → T.side f k = T.side g l → σ f ≠ σ g) :
    T.IsDoubleBranchedCover (sqProj (coverFunction T σ)) :=
  isDoubleBranchedCover_proj T (sqCover (continuous_coverFunction hσ) _ _
    (mem_dualVertexSet_iff_coverFunction hσ) (mem_dualGraph_iff_coverFunction hσ)
    (exists_tendsto_coverFunction hσ))

/-- Example. The ideal triangle has a double branched cover; it is the hexagon of the source,
which lies over the triangle with its centre over the barycentre. -/
theorem oneTriangle_exists_isDoubleBranchedCover :
    ∃ (Y : Type) (_ : TopologicalSpace Y)
      (π : C(Y, IdealRealization fun (_ : Unit) (k : Fin 3) => k)),
      oneTriangle.IsDoubleBranchedCover π :=
  ⟨_, _, _, isDoubleBranchedCover_sqProj oneTriangle (fun _ => 0)
    fun f g _ _ hne hs => absurd (Prod.ext (Subsingleton.elim f g) hs) hne⟩

/-- Example. The once-punctured torus cut into two ideal triangles has a double branched
cover, branched over the barycentres of the two triangles. -/
theorem puncturedTorus_exists_isDoubleBranchedCover :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (π : C(Y, Surface.puncturedTorus)),
      puncturedTorus.IsDoubleBranchedCover π :=
  ⟨_, _, _, isDoubleBranchedCover_sqProj puncturedTorus id (by
    show ∀ (f g : Fin 2) (k l : Fin 3), (f, k) ≠ (g, l) → torusSide f k = torusSide g l → f ≠ g
    decide)⟩

end Existence

section Properties

variable {S : Type u} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)
  {Y : Type*} [TopologicalSpace Y] {π : C(Y, S)}

/-- Property. A double branched cover is onto. -/
theorem surjective_of_isDoubleBranchedCover (h : T.IsDoubleBranchedCover π) :
    Function.Surjective π := by
  intro s
  by_cases hs : s ∈ T.dualVertexSet
  · obtain ⟨y, hy, -⟩ := h.2.2.2.1 s hs
    exact ⟨y, hy⟩
  · obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (s := π ⁻¹' {s}) (by
      rw [h.2.2.1 s hs]; norm_num)
    exact ⟨y, hy⟩

/-- Property. The branch points of a double branched cover correspond to the faces of the
triangulation: the set `B̂` of the points over the vertices of the dual graph has as many
elements as there are faces. -/
theorem ncard_preimage_dualVertexSet (h : T.IsDoubleBranchedCover π) :
    (π ⁻¹' T.dualVertexSet).ncard = Nat.card F := by
  rw [← ncard_dualVertexSet T]
  have himg : π '' (π ⁻¹' T.dualVertexSet) = T.dualVertexSet :=
    Set.image_preimage_eq_of_subset fun s _ => surjective_of_isDoubleBranchedCover T h s
  have hinj : Set.InjOn π (π ⁻¹' T.dualVertexSet) := by
    intro y hy y' _ hyy'
    obtain ⟨y₀, -, huniq⟩ := h.2.2.2.1 (π y) hy
    rw [huniq y rfl, huniq y' hyy'.symm]
  rw [← hinj.ncard_image, himg]

/-- Property. The two sheets of a double branched cover come together at the point over a
vertex of the dual graph: the neighbourhoods of that point are the preimages of the
neighbourhoods of the vertex, so the cover is determined near its branch points by what it is
over the complement of the vertices. -/
theorem nhds_eq_comap_of_isDoubleBranchedCover (h : T.IsDoubleBranchedCover π) {y : Y}
    (hy : π y ∈ T.dualVertexSet) : nhds y = Filter.comap π (nhds (π y)) := by
  refine le_antisymm π.continuous.continuousAt.tendsto.le_comap ?_
  intro W hW
  obtain ⟨U, hUW, hU, hyU⟩ := mem_nhds_iff.1 hW
  obtain ⟨y₀, -, huniq⟩ := h.2.2.2.1 (π y) hy
  have hcl : IsClosed (π '' Uᶜ) := h.2.1 _ hU.isClosed_compl
  refine Filter.mem_comap.2 ⟨(π '' Uᶜ)ᶜ, hcl.isOpen_compl.mem_nhds ?_, fun z hz => hUW ?_⟩
  · rintro ⟨z, hz, hzy⟩
    exact hz (by rwa [huniq z hzy, ← huniq y rfl])
  · by_contra hzU
    exact hz ⟨z, hzU, rfl⟩

/-- Non-example. The identity map of a triangulated surface with at least one face is not a
double branched cover: only one point lies over the midpoint of a side. -/
theorem not_isDoubleBranchedCover_id [Nonempty F] :
    ¬ T.IsDoubleBranchedCover (ContinuousMap.id S) := by
  intro h
  obtain ⟨f⟩ := ‹Nonempty F›
  have hmem := sideAt_mem 0 (t := 1 / 2) (by norm_num) (by norm_num)
  have hs : T.faceMap f ⟨sideAt 0 (1 / 2), hmem⟩ ∉ T.dualVertexSet := by
    rw [faceMap_mem_dualVertexSet_iff]
    intro he
    have := congrArg (fun x : idealTriangle => (x : Fin 3 → ℝ) 2) he
    simp [sideAt, idealTriangleBarycentre] at this
  have h2 := h.2.2.1 _ hs
  rw [ContinuousMap.coe_id, Set.preimage_id, Set.ncard_singleton] at h2
  exact absurd h2 (by norm_num)

/-- Non-example. Two disjoint copies of a triangulated surface with at least one face, mapped
onto the surface, are not a double branched cover: two points lie over the barycentre of a
face. -/
theorem not_isDoubleBranchedCover_fst [Nonempty F] :
    ¬ T.IsDoubleBranchedCover (ContinuousMap.fst : C(S × Bool, S)) := by
  intro h
  obtain ⟨f⟩ := ‹Nonempty F›
  obtain ⟨y, -, huniq⟩ := h.2.2.2.1 _ ⟨f, rfl⟩
  have h1 := huniq (T.faceMap f idealTriangleBarycentre, true) rfl
  have h2 := huniq (T.faceMap f idealTriangleBarycentre, false) rfl
  exact Bool.noConfusion (congrArg Prod.snd (h1.trans h2.symm))

end Properties

section Monodromy

open Topology

variable {S : Type u} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)
  {Y : Type*} [TopologicalSpace Y] {π : C(Y, S)}

/-- The part of the ideal triangle around the vertex `k`, between two of the three segments of
the dual graph: the points with three positive coordinates, the coordinate `k` being the
largest one. -/
def corner (k : Fin 3) : Set idealTriangle :=
  {x | (∀ i, 0 < (x : Fin 3 → ℝ) i) ∧ (x : Fin 3 → ℝ) (k + 1) < (x : Fin 3 → ℝ) k ∧
    (x : Fin 3 → ℝ) (k + 2) < (x : Fin 3 → ℝ) k}

/-- The three parts of the triangle around the vertices are open. -/
theorem isOpen_corner (k : Fin 3) : IsOpen (corner k) := by
  have hc : ∀ i : Fin 3, Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  simp only [corner, Set.ofPred_and, Set.ofPred_forall]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hc i)).inter
    ((isOpen_lt (hc _) (hc _)).inter (isOpen_lt (hc _) (hc _)))

/-- The three parts of the triangle around the vertices are connected. -/
theorem isPreconnected_corner (k : Fin 3) : IsPreconnected (corner k) := by
  have hconv : Convex ℝ {x : Fin 3 → ℝ | x 0 + x 1 + x 2 = 1 ∧ (∀ i, 0 < x i) ∧
      x (k + 1) < x k ∧ x (k + 2) < x k} := by
    rw [convex_iff_forall_pos]
    rintro x ⟨hx1, hx2, hx3, hx4⟩ y ⟨hy1, hy2, hy3, hy4⟩ a b ha hb hab
    refine ⟨?_, fun i => ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination a * hx1 + b * hy1 + hab
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_pos (mul_pos ha (hx2 i)) (mul_pos hb (hy2 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_lt_add (mul_lt_mul_of_pos_left hx3 ha) (mul_lt_mul_of_pos_left hy3 hb)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_lt_add (mul_lt_mul_of_pos_left hx4 ha) (mul_lt_mul_of_pos_left hy4 hb)
  have himg : Subtype.val '' corner k = {x : Fin 3 → ℝ | x 0 + x 1 + x 2 = 1 ∧
      (∀ i, 0 < x i) ∧ x (k + 1) < x k ∧ x (k + 2) < x k} := by
    ext x
    constructor
    · rintro ⟨z, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨idealTriangle_sum_three z.2, h1, h2, h3⟩
    · rintro ⟨h0, h1, h2, h3⟩
      have hx : x ∈ idealTriangle := mem_idealTriangle_iff.2 ⟨fun i => (h1 i).le, h0, fun i => by
        have a0 := h1 0
        have a1 := h1 1
        have a2 := h1 2
        fin_cases i <;> simp <;> linarith⟩
      exact ⟨⟨x, hx⟩, ⟨h1, h2, h3⟩, rfl⟩
  exact Topology.IsInducing.subtypeVal.isPreconnected_image.1 (himg ▸ hconv.isPreconnected)

/-- The three parts of a face around its vertices do not meet the dual graph. -/
theorem faceMap_corner_notMem_dualGraph (f : F) {k : Fin 3} {x : idealTriangle}
    (hx : x ∈ corner k) : T.faceMap f x ∉ T.dualGraph := by
  obtain ⟨-, h1, h2⟩ := hx
  rw [faceMap_mem_dualGraph_iff]
  rintro ⟨m, hm1, hm2⟩
  fin_cases m <;> fin_cases k <;> simp at hm1 hm2 h1 h2 <;> linarith

/-- The image in the surface of an open set of interior points of a face is open. -/
theorem isOpen_image_faceMap (f : F) {R : Set idealTriangle} (hR : IsOpen R)
    (hpos : ∀ x ∈ R, ∀ i, 0 < (x : Fin 3 → ℝ) i) : IsOpen (T.faceMap f '' R) := by
  classical
  refine T.isOpen_iff_faceMap.2 fun g => ?_
  by_cases hg : g = f
  · subst hg
    convert hR using 1
    ext x
    constructor
    · rintro ⟨z, hz, hzx⟩
      obtain ⟨-, rfl⟩ := T.eq_of_faceMap_eq_of_pos (hpos z hz) hzx
      exact hz
    · intro hx
      exact ⟨x, hx, rfl⟩
  · convert isOpen_empty using 1
    ext x
    simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨z, hz, hzx⟩
    exact hg (T.eq_of_faceMap_eq_of_pos (hpos z hz) hzx).1.symm

/-- A point of the segment of the dual graph that ends on the side `m`, between the barycentre
and the midpoint of the side. -/
theorem exists_legPoint (m : Fin 3) : ∃ p : idealTriangle, (p : Fin 3 → ℝ) m = 5 / 12 ∧
    (p : Fin 3 → ℝ) (m + 1) = 5 / 12 ∧ (p : Fin 3 → ℝ) (m + 2) = 1 / 6 := by
  have hmem : (fun i : Fin 3 => if i = m + 2 then (1 / 6 : ℝ) else 5 / 12) ∈ idealTriangle := by
    rw [mem_idealTriangle_iff]
    refine ⟨fun i => by split_ifs <;> norm_num, ?_, fun i => by split_ifs <;> norm_num⟩
    fin_cases m <;> simp <;> norm_num
  refine ⟨⟨_, hmem⟩, ?_, ?_, ?_⟩ <;> fin_cases m <;> simp

/-- Property. The two sheets of a double branched cover are exchanged around the vertices of
the dual graph: the part of the cover over the complement of the vertices is not made of two
copies of that complement.  No locally constant label on it tells apart the two points over
every point, because the label of the sheets changes across each of the three segments of the
dual graph that meet at the barycentre of a face. -/
theorem not_exists_isLocallyConstant_of_isDoubleBranchedCover [Nonempty F]
    (h : T.IsDoubleBranchedCover π) :
    ¬ ∃ ℓ : π ⁻¹' T.dualVertexSetᶜ → ZMod 2, IsLocallyConstant ℓ ∧
      ∀ y y' : π ⁻¹' T.dualVertexSetᶜ, π y.1 = π y'.1 → ℓ y = ℓ y' → y = y' := by
  classical
  rintro ⟨ℓ, hℓ, hℓinj⟩
  obtain ⟨hcov, -, h2, -, sheet, hsh, hshinj, hcl⟩ := h
  obtain ⟨f⟩ := ‹Nonempty F›
  have hBΓ := dualVertexSet_subset_dualGraph T
  set sh : Y → ZMod 2 := fun y => if hy : π y ∈ T.dualGraphᶜ then sheet ⟨y, hy⟩ else 0
  set lb : Y → ZMod 2 := fun y => if hy : π y ∈ T.dualVertexSetᶜ then ℓ ⟨y, hy⟩ else 0
  have hsh_loc : ∀ y, π y ∉ T.dualGraph → ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
      ∀ z ∈ V, π z ∉ T.dualGraph → sh z = sh y := by
    intro y hy
    obtain ⟨U, hU, hyU, hconst⟩ := (IsLocallyConstant.iff_exists_open _).1 hsh ⟨y, hy⟩
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    refine ⟨V, hV, hyU, fun z hz hzΓ => ?_⟩
    simp only [sh, dif_pos (show π z ∈ T.dualGraphᶜ from hzΓ),
      dif_pos (show π y ∈ T.dualGraphᶜ from hy)]
    exact hconst ⟨z, hzΓ⟩ hz
  have hlb_loc : ∀ y, π y ∉ T.dualVertexSet → ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
      ∀ z ∈ V, π z ∉ T.dualVertexSet → lb z = lb y := by
    intro y hy
    obtain ⟨U, hU, hyU, hconst⟩ := (IsLocallyConstant.iff_exists_open _).1 hℓ ⟨y, hy⟩
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    refine ⟨V, hV, hyU, fun z hz hzB => ?_⟩
    simp only [lb, dif_pos (show π z ∈ T.dualVertexSetᶜ from hzB),
      dif_pos (show π y ∈ T.dualVertexSetᶜ from hy)]
    exact hconst ⟨z, hzB⟩ hz
  have hfib : ∀ y y', π y ∉ T.dualGraph → π y = π y' → sh y - lb y = sh y' - lb y' := by
    intro y y' hy hyy'
    have hy' : π y' ∉ T.dualGraph := hyy' ▸ hy
    by_cases e : y = y'
    · rw [e]
    · have h1 : sh y ≠ sh y' := by
        simp only [sh, dif_pos (show π y ∈ T.dualGraphᶜ from hy),
          dif_pos (show π y' ∈ T.dualGraphᶜ from hy')]
        intro h
        exact e (congrArg Subtype.val (hshinj ⟨y, hy⟩ ⟨y', hy'⟩ hyy' h))
      have h2 : lb y ≠ lb y' := by
        simp only [lb, dif_pos (show π y ∈ T.dualVertexSetᶜ from fun hB => hy (hBΓ hB)),
          dif_pos (show π y' ∈ T.dualVertexSetᶜ from fun hB => hy' (hBΓ hB))]
        intro h
        exact e (congrArg Subtype.val (hℓinj ⟨y, fun hB => hy (hBΓ hB)⟩
          ⟨y', fun hB => hy' (hBΓ hB)⟩ hyy' h))
      revert h1 h2
      generalize sh y = a
      generalize sh y' = b
      generalize lb y = c
      generalize lb y' = d
      revert a b c d
      decide
  have hconst : ∀ A : Set S, IsPreconnected A → IsOpen A → (∀ s ∈ A, s ∉ T.dualGraph) →
      ∃ c : ZMod 2, ∀ y, π y ∈ A → sh y - lb y = c := by
    intro A hA hAo hAΓ
    by_contra hne
    push Not at hne
    obtain ⟨y1, hy1A, hy1⟩ := hne 0
    obtain ⟨y0, hy0A, hy0⟩ := hne 1
    have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have hCopen : ∀ i : ZMod 2, IsOpen {s | s ∈ A ∧ ∃ y, π y = s ∧ sh y - lb y = i} := by
      intro i
      rw [isOpen_iff_mem_nhds]
      rintro s ⟨hsA, y, rfl, hyi⟩
      obtain ⟨V, hV, hyV, hVc⟩ := hsh_loc y (hAΓ _ hsA)
      obtain ⟨V', hV', hyV', hVc'⟩ := hlb_loc y (fun hB => hAΓ _ hsA (hBΓ hB))
      have hW : V ∩ V' ∩ π ⁻¹' A ∈ 𝓝 y :=
        (IsOpen.inter (hV.inter hV') (hAo.preimage π.continuous)).mem_nhds ⟨⟨hyV, hyV'⟩, hsA⟩
      have hmap := hcov.isLocalHomeomorphOn.map_nhds_eq (x := y)
        (show y ∈ π ⁻¹' T.dualVertexSetᶜ from fun hB => hAΓ _ hsA (hBΓ hB))
      have himg : π '' (V ∩ V' ∩ π ⁻¹' A) ∈ 𝓝 (π y) := hmap ▸ Filter.image_mem_map hW
      refine Filter.mem_of_superset himg ?_
      rintro _ ⟨z, ⟨⟨hzV, hzV'⟩, hzA⟩, rfl⟩
      refine ⟨hzA, z, rfl, ?_⟩
      rw [hVc z hzV (hAΓ _ hzA), hVc' z hzV' (fun hB => hAΓ _ hzA (hBΓ hB))]
      exact hyi
    obtain ⟨s, hsA, ⟨-, ya, hya, ha⟩, ⟨-, yb, hyb, hb⟩⟩ := hA _ _ (hCopen 0) (hCopen 1)
      (fun s hs => by
        obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (s := π ⁻¹' {s}) (by
          rw [h2 s (fun hB => hAΓ _ hs (hBΓ hB))]; norm_num)
        rcases h01 (sh y - lb y) with h | h
        · exact Or.inl ⟨hs, y, hy, h⟩
        · exact Or.inr ⟨hs, y, hy, h⟩)
      ⟨π y0, hy0A, hy0A, y0, rfl, (h01 _).resolve_right hy0⟩
      ⟨π y1, hy1A, hy1A, y1, rfl, (h01 _).resolve_left hy1⟩
    have := hfib ya yb (hya ▸ hAΓ _ hsA) (hya.trans hyb.symm)
    rw [ha, hb] at this
    exact absurd this (by decide)
  have hc : ∀ k : Fin 3, ∃ c : ZMod 2, ∀ y, π y ∈ T.faceMap f '' corner k → sh y - lb y = c :=
    fun k => hconst _ ((isPreconnected_corner k).image _ (T.continuous_faceMap f).continuousOn)
      (isOpen_image_faceMap T f (isOpen_corner k) fun x hx => hx.1) (by
        rintro _ ⟨x, hx, rfl⟩
        exact faceMap_corner_notMem_dualGraph T f hx)
  choose c hc using hc
  have hcross : ∀ m : Fin 3, c m ≠ c (m + 1) := by
    intro m
    obtain ⟨p, hp0, hp1, hp2⟩ := exists_legPoint m
    have hs : T.faceMap f p ∈ T.dualGraph :=
      (faceMap_mem_dualGraph_iff T f p).2 ⟨m, by rw [hp0, hp1], by rw [hp0, hp2]; norm_num⟩
    have hsB : T.faceMap f p ∉ T.dualVertexSet := by
      rw [faceMap_mem_dualVertexSet_iff]
      intro e
      rw [e, idealTriangleBarycentre_apply] at hp0
      norm_num at hp0
    obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (s := π ⁻¹' {T.faceMap f p}) (by
      rw [h2 _ hsB]; norm_num)
    have hy : π y = T.faceMap f p := hy
    obtain ⟨V', hV', hyV', hVc'⟩ := hlb_loc y (hy ▸ hsB)
    have hcont : ∀ i : Fin 3, Continuous fun x : idealTriangle => (x : Fin 3 → ℝ) i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    have hRo : IsOpen {x : idealTriangle | 0 < (x : Fin 3 → ℝ) (m + 2) ∧
        (x : Fin 3 → ℝ) (m + 2) < (x : Fin 3 → ℝ) m ∧
        (x : Fin 3 → ℝ) (m + 2) < (x : Fin 3 → ℝ) (m + 1)} := by
      simp only [Set.ofPred_and]
      exact (isOpen_lt continuous_const (hcont _)).inter
        ((isOpen_lt (hcont _) (hcont _)).inter (isOpen_lt (hcont _) (hcont _)))
    have hRpos : ∀ x ∈ {x : idealTriangle | 0 < (x : Fin 3 → ℝ) (m + 2) ∧
        (x : Fin 3 → ℝ) (m + 2) < (x : Fin 3 → ℝ) m ∧
        (x : Fin 3 → ℝ) (m + 2) < (x : Fin 3 → ℝ) (m + 1)}, ∀ i, 0 < (x : Fin 3 → ℝ) i := by
      rintro x ⟨h0, h1, h2⟩ i
      fin_cases m <;> fin_cases i <;> simp at h0 h1 h2 ⊢ <;> linarith
    have hWo := hV'.inter ((isOpen_image_faceMap T f hRo hRpos).preimage π.continuous)
    have key : ∀ i : ZMod 2, ∃ z, sh z - lb z = i - lb y ∧
        (sh z - lb z = c m ∨ sh z - lb z = c (m + 1)) := by
      intro i
      obtain ⟨z, ⟨hzV', x, hx, hxz⟩, z', hz'i, rfl⟩ := mem_closure_iff.1 (hcl y (hy ▸ hs) i) _ hWo
        ⟨hyV', p, ⟨by rw [hp2]; norm_num, by rw [hp0, hp2]; norm_num,
          by rw [hp1, hp2]; norm_num⟩, hy.symm⟩
      have hzΓ : π z'.1 ∉ T.dualGraph := z'.2
      have e1 : sh z'.1 = i := by
        simp only [sh, dif_pos (show π z'.1 ∈ T.dualGraphᶜ from hzΓ)]
        exact hz'i
      have e2 : lb z'.1 = lb y := hVc' _ hzV' fun hB => hzΓ (hBΓ hB)
      refine ⟨z'.1, by rw [e1, e2], ?_⟩
      have hxΓ : T.faceMap f x ∉ T.dualGraph := hxz ▸ hzΓ
      rw [faceMap_mem_dualGraph_iff] at hxΓ
      obtain ⟨h0, h1, h2⟩ := hx
      rcases lt_trichotomy ((x : Fin 3 → ℝ) m) ((x : Fin 3 → ℝ) (m + 1)) with hlt | heq | hgt
      · refine Or.inr (hc (m + 1) _ ⟨x, ⟨hRpos x ⟨h0, h1, h2⟩, ?_, ?_⟩, hxz⟩)
        · fin_cases m <;> simp at h0 h1 h2 hlt ⊢ <;> linarith
        · fin_cases m <;> simp at h0 h1 h2 hlt ⊢ <;> linarith
      · exact absurd ⟨m, heq, h1.le⟩ hxΓ
      · exact Or.inl (hc m _ ⟨x, ⟨hRpos x ⟨h0, h1, h2⟩, hgt, h1⟩, hxz⟩)
    obtain ⟨z0, e0, h0⟩ := key 0
    obtain ⟨z1, e1, h1⟩ := key 1
    intro hcm
    rw [← hcm, or_self] at h0 h1
    have : (0 : ZMod 2) - lb y = 1 - lb y := by rw [← e0, ← e1, h0, h1]
    revert this
    generalize lb y = a
    revert a
    decide
  have h01 := hcross 0
  have h12 := hcross 1
  have h20 := hcross 2
  simp only [zero_add, Fin.isValue] at h01
  rw [show (1 : Fin 3) + 1 = 2 from rfl] at h12
  rw [show (2 : Fin 3) + 1 = 0 from rfl] at h20
  revert h01 h12 h20
  generalize c 0 = a
  generalize c 1 = b
  generalize c 2 = d
  revert a b d
  decide

end Monodromy

section Cut

open Topology

variable {S : Type u} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)
  {Y : Type*} [TopologicalSpace Y] {π : C(Y, S)}

/-- Property. The sheets of a double branched cover are exchanged across every single edge of
the dual graph.  Let the complement of the dual graph be connected, as for a surface with one
puncture, and let `V` be an open set that avoids the vertices and meets the dual graph.  Then no
locally constant label over the complement of the graph enlarged by `V` tells apart the two
points over every point: a loop that crosses the graph only inside `V`, once, lifts to a path
between the two sheets.  So the class of the cover is the intersection number with the dual
graph modulo `2`, and not another class with the same branch points. -/
theorem not_exists_label_across_cut (h : T.IsDoubleBranchedCover π)
    (hA : IsPreconnected T.dualGraphᶜ) {V : Set S} (hV : IsOpen V)
    (hVB : Disjoint V T.dualVertexSet) (hne : (V ∩ T.dualGraph).Nonempty) :
    ¬ ∃ ℓ : π ⁻¹' (T.dualGraphᶜ ∪ V) → ZMod 2, IsLocallyConstant ℓ ∧
      ∀ y y' : π ⁻¹' (T.dualGraphᶜ ∪ V), π y.1 = π y'.1 → ℓ y = ℓ y' → y = y' := by
  rintro ⟨ℓ, hℓ, hℓinj⟩
  obtain ⟨hcov, -, h2, -, sheet, hsh, hshinj, hcl⟩ := h
  obtain ⟨p, hpV, hpΓ⟩ := hne
  have hBΓ := dualVertexSet_subset_dualGraph T
  let incl : π ⁻¹' T.dualGraphᶜ → π ⁻¹' (T.dualGraphᶜ ∪ V) := fun y => ⟨y.1, Or.inl y.2⟩
  let d : π ⁻¹' T.dualGraphᶜ → ZMod 2 := fun y => sheet y - ℓ (incl y)
  have hd : IsLocallyConstant d := hsh.comp₂
    (hℓ.comp_continuous (Continuous.subtype_mk continuous_subtype_val _)) (· - ·)
  have hfib : ∀ y y' : π ⁻¹' T.dualGraphᶜ, π y.1 = π y'.1 → d y = d y' := by
    intro y y' e
    by_cases heq : y = y'
    · rw [heq]
    · have h3 : sheet y ≠ sheet y' := fun h => heq (hshinj y y' e h)
      have h4 : ℓ (incl y) ≠ ℓ (incl y') := fun h =>
        heq (Subtype.ext (congrArg Subtype.val (hℓinj (incl y) (incl y') e h) :))
      revert h3 h4
      simp only [d]
      generalize sheet y = a
      generalize sheet y' = b
      generalize ℓ (incl y) = a'
      generalize ℓ (incl y') = b'
      revert a b a' b'
      decide
  have hlift : ∀ s ∈ T.dualGraphᶜ, ∃ y : π ⁻¹' T.dualGraphᶜ, π y.1 = s := by
    intro s hs
    obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (s := π ⁻¹' {s}) (by
      rw [h2 s fun hB => hs (hBΓ hB)]; norm_num)
    have hy : π y = s := hy
    exact ⟨⟨y, by rw [mem_preimage, hy]; exact hs⟩, hy⟩
  choose lift hlift' using hlift
  have hg : IsLocallyConstant fun s : (T.dualGraphᶜ : Set S) => d (lift s.1 s.2) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
    set y := lift s.1 s.2
    obtain ⟨O, hO, hyO, hOc⟩ := (IsLocallyConstant.iff_exists_open _).1 hd y
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hO
    have hmap := hcov.isLocalHomeomorphOn.map_nhds_eq (x := y.1)
      (show y.1 ∈ π ⁻¹' T.dualVertexSetᶜ from fun hB => y.2 (hBΓ hB))
    have hWn : π '' W ∈ 𝓝 s.1 := by
      rw [← show π y.1 = s.1 from hlift' s.1 s.2, ← hmap]
      exact Filter.image_mem_map (hW.mem_nhds hyO)
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hWn] with t ht
    obtain ⟨z, hzW, hzt⟩ := ht
    have hzΓ : π z ∈ T.dualGraphᶜ := hzt ▸ t.2
    rw [hfib _ ⟨z, hzΓ⟩ ((hlift' t.1 t.2).trans hzt.symm)]
    exact hOc ⟨z, hzΓ⟩ hzW
  haveI : PreconnectedSpace (T.dualGraphᶜ : Set S) :=
    isPreconnected_iff_preconnectedSpace.1 hA
  have hconst : ∀ y y' : π ⁻¹' T.dualGraphᶜ, d y = d y' := fun y y' => by
    rw [← hfib (lift _ y.2) y (hlift' _ _), ← hfib (lift _ y'.2) y' (hlift' _ _)]
    exact hg.apply_eq_of_preconnectedSpace ⟨_, y.2⟩ ⟨_, y'.2⟩
  obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (s := π ⁻¹' {p}) (by
    rw [h2 p (Set.disjoint_left.1 hVB hpV)]; norm_num)
  have hy : π y = p := hy
  have hyV : π y ∈ T.dualGraphᶜ ∪ V := Or.inr (hy ▸ hpV)
  obtain ⟨O, hO, hyO, hOc⟩ := (IsLocallyConstant.iff_exists_open _).1 hℓ ⟨y, hyV⟩
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hO
  have key : ∀ i, ∃ z : π ⁻¹' T.dualGraphᶜ, d z = i - ℓ ⟨y, hyV⟩ := fun i => by
    obtain ⟨_, hzW, z, hzi, rfl⟩ := mem_closure_iff.1 (hcl y (hy ▸ hpΓ) i) W hW hyO
    refine ⟨z, ?_⟩
    simp only [d]
    rw [hOc (incl z) hzW, show sheet z = i from hzi]
  obtain ⟨z0, e0⟩ := key 0
  obtain ⟨z1, e1⟩ := key 1
  have e := hconst z0 z1
  rw [e0, e1] at e
  exact absurd (sub_left_injective e) (by decide)

/-- The part of the ideal triangle around the vertex `k`, with its points on the two sides:
the coordinate `k` is the largest one. -/
def closedCorner (k : Fin 3) : Set idealTriangle :=
  {x | (x : Fin 3 → ℝ) (k + 1) < (x : Fin 3 → ℝ) k ∧ (x : Fin 3 → ℝ) (k + 2) < (x : Fin 3 → ℝ) k}

/-- The part around a vertex, with its points on the sides, is connected. -/
theorem isPreconnected_closedCorner (k : Fin 3) : IsPreconnected (closedCorner k) := by
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 (Convex.isPreconnected ?_)
  rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩ _ ⟨y, ⟨hy1, hy2⟩, rfl⟩ a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    exact ⟨y, ⟨hy1, hy2⟩, by simp [hab]⟩
  set z := a • (x : Fin 3 → ℝ) + b • (y : Fin 3 → ℝ) with hz
  have h1 : z (k + 1) < z k := by
    simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx1 ha')
      (mul_le_mul_of_nonneg_left hy1.le hb)
  have h2 : z (k + 2) < z k := by
    simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx2 ha')
      (mul_le_mul_of_nonneg_left hy2.le hb)
  have hmem : z ∈ idealTriangle := by
    refine mem_idealTriangle_iff.2 ⟨fun i => ?_, ?_, fun i => ?_⟩
    · exact add_nonneg (mul_nonneg ha (idealTriangle_nonneg x.2 i))
        (mul_nonneg hb (idealTriangle_nonneg y.2 i))
    · simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination a * idealTriangle_sum_three x.2 + b * idealTriangle_sum_three y.2 + hab
    · have hlt : ∀ w : idealTriangle, (w : Fin 3 → ℝ) i < 1 := fun w =>
        lt_of_le_of_ne (by
          linarith [idealTriangle_sum w.2 i, idealTriangle_nonneg w.2 (i + 1),
            idealTriangle_nonneg w.2 (i + 2)]) ((mem_idealTriangle_iff.1 w.2).2.2 i)
      have hxi := hlt x
      have hyi := hlt y
      simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith
  exact ⟨⟨z, hmem⟩, ⟨h1, h2⟩, rfl⟩

/-- Example. In the once-punctured torus the complement of the dual graph, a punctured disc
around the puncture, is connected: it is made of the six parts of the faces around their
vertices, which meet in a cycle along the edges. -/
theorem puncturedTorus_isPreconnected_compl_dualGraph :
    IsPreconnected puncturedTorus.dualGraphᶜ := by
  let C : Fin 2 × Fin 3 → Set Surface.puncturedTorus :=
    fun a => puncturedTorus.faceMap a.1 '' closedCorner a.2
  have hC : ∀ a, IsPreconnected (C a) := fun a =>
    (isPreconnected_closedCorner a.2).image _ (puncturedTorus.continuous_faceMap _).continuousOn
  have hcov : puncturedTorus.dualGraphᶜ = ⋃ a, C a := by
    ext s
    obtain ⟨f, x, rfl⟩ := puncturedTorus.exists_faceMap_eq s
    constructor
    · intro hs
      rw [mem_compl_iff, faceMap_mem_dualGraph_iff] at hs
      push Not at hs
      have a0 := hs 0
      have a1 := hs 1
      have a2 := hs 2
      simp at a0 a1 a2
      have : ∃ k, x ∈ closedCorner k := by
        by_contra hno
        push Not at hno
        have b0 := hno 0
        have b1 := hno 1
        have b2 := hno 2
        simp only [closedCorner, Set.mem_ofPred_eq, not_and, not_lt] at b0 b1 b2
        simp at b0 b1 b2
        rcases lt_trichotomy ((x : Fin 3 → ℝ) 0) ((x : Fin 3 → ℝ) 1) with h01 | h01 | h01 <;>
          rcases lt_trichotomy ((x : Fin 3 → ℝ) 1) ((x : Fin 3 → ℝ) 2) with h12 | h12 | h12 <;>
          rcases lt_trichotomy ((x : Fin 3 → ℝ) 2) ((x : Fin 3 → ℝ) 0) with h20 | h20 | h20 <;>
          grind
      obtain ⟨k, hk⟩ := this
      exact mem_iUnion.2 ⟨(f, k), x, hk, rfl⟩
    · intro hs
      obtain ⟨⟨g, k⟩, z, ⟨hz1, hz2⟩, hzx⟩ := mem_iUnion.1 hs
      rw [← hzx, mem_compl_iff, faceMap_mem_dualGraph_iff]
      rintro ⟨m, hm1, hm2⟩
      fin_cases m <;> fin_cases k <;> simp at hm1 hm2 hz1 hz2 <;> linarith
  rw [hcov]
  have meet : ∀ k : Fin 3, (C (0, k) ∩ C (1, k + 2)).Nonempty ∧
      (C (0, k + 1) ∩ C (1, k + 1)).Nonempty := by
    intro k
    have key : ∀ t : ℝ, 0 < t → t < 1 → ∃ (x y : idealTriangle),
        (x : Fin 3 → ℝ) = sideAt k t ∧ (y : Fin 3 → ℝ) = sideAt (k + 1) (1 - t) ∧
        puncturedTorus.faceMap 0 x = puncturedTorus.faceMap 1 y := by
      intro t h0 h1
      refine ⟨⟨_, sideAt_mem k h0 h1⟩,
        ⟨_, sideAt_mem (k + 1) (sub_pos.2 h1) (by linarith)⟩, rfl, rfl,
        puncturedTorus.faceMap_eq_faceMap_iff.2 (Or.inr ⟨k, k + 1, by simp, ?_, ?_, ?_, ?_, ?_⟩)⟩
      · show torusSide 0 k = torusSide 1 (k + 1)
        fin_cases k <;> rfl
      all_goals fin_cases k <;> simp [sideAt]
    obtain ⟨x, y, hx, hy, e⟩ := key (1 / 4) (by norm_num) (by norm_num)
    obtain ⟨x', y', hx', hy', e'⟩ := key (3 / 4) (by norm_num) (by norm_num)
    refine ⟨⟨_, ⟨x, ?_, rfl⟩, y, ?_, e.symm⟩, ⟨_, ⟨x', ?_, rfl⟩, y', ?_, e'.symm⟩⟩ <;>
      simp only [closedCorner, Set.mem_ofPred_eq, hx, hy, hx', hy'] <;>
      fin_cases k <;> simp [sideAt] <;> norm_num
  let r : Fin 2 × Fin 3 → Fin 2 × Fin 3 → Prop := fun a b => (C a ∩ C b).Nonempty
  have hsymm : ∀ a b, r a b → r b a := fun a b h => by
    simpa only [r, inter_comm] using h
  have hstep : ∀ j : Fin 3, r (0, j) (1, j) ∧ r (1, j) (0, j + 1) := by
    intro j
    refine ⟨?_, hsymm _ _ ?_⟩
    · have := (meet (j + 2)).2
      rwa [show j + 2 + 1 = j by fin_cases j <;> decide] at this
    · have := (meet (j + 1)).1
      rwa [show j + 1 + 2 = j by fin_cases j <;> decide] at this
  have hreach : ∀ a, Relation.ReflTransGen r (0, 0) a ∧ Relation.ReflTransGen r a (0, 0) := by
    intro a
    obtain ⟨f, j⟩ := a
    have h01 : Relation.ReflTransGen r (0, 0) (0, 1) :=
      (Relation.ReflTransGen.single (hstep 0).1).tail (hstep 0).2
    have h10 : Relation.ReflTransGen r (0, 1) (0, 0) :=
      (Relation.ReflTransGen.single (hsymm _ _ (hstep 0).2)).tail (hsymm _ _ (hstep 0).1)
    have h12 : Relation.ReflTransGen r (0, 1) (0, 2) :=
      (Relation.ReflTransGen.single (hstep 1).1).tail (hstep 1).2
    have h21 : Relation.ReflTransGen r (0, 2) (0, 1) :=
      (Relation.ReflTransGen.single (hsymm _ _ (hstep 1).2)).tail (hsymm _ _ (hstep 1).1)
    have h0 : Relation.ReflTransGen r (0, 0) (0, j) ∧ Relation.ReflTransGen r (0, j) (0, 0) := by
      fin_cases j
      · exact ⟨.refl, .refl⟩
      · exact ⟨h01, h10⟩
      · exact ⟨h01.trans h12, h21.trans h10⟩
    fin_cases f
    · exact h0
    · exact ⟨h0.1.tail (hstep j).1, .head (hsymm _ _ (hstep j).1) h0.2⟩
  exact IsPreconnected.iUnion_of_reflTransGen hC fun a b => (hreach a).2.trans (hreach b).1

/-- Example. In a double branched cover of the once-punctured torus the sheets are exchanged
across each of the three edges of the dual graph separately: a label over the complement of the
graph does not extend across the middle of any edge of the triangulation. -/
theorem puncturedTorus_not_exists_label_across_cut {π : C(Y, Surface.puncturedTorus)}
    (h : puncturedTorus.IsDoubleBranchedCover π) (e : Fin 3) {V : Set Surface.puncturedTorus}
    (hV : IsOpen V) (hVB : Disjoint V puncturedTorus.dualVertexSet)
    (hne : (V ∩ puncturedTorus.edgeSet e ∩ puncturedTorus.dualGraph).Nonempty) :
    ¬ ∃ ℓ : π ⁻¹' (puncturedTorus.dualGraphᶜ ∪ V) → ZMod 2, IsLocallyConstant ℓ ∧
      ∀ y y' : π ⁻¹' (puncturedTorus.dualGraphᶜ ∪ V), π y.1 = π y'.1 → ℓ y = ℓ y' → y = y' :=
  not_exists_label_across_cut puncturedTorus h puncturedTorus_isPreconnected_compl_dualGraph hV
    hVB (hne.mono fun _ hs => ⟨hs.1.1, hs.2⟩)

end Cut

end DoubleBranchedCoverSanity

end IdealTriangulation

end Surface
