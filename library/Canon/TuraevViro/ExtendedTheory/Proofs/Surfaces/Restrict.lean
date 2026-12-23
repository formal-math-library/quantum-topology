/-
The triangulation of the circles inside a triangulated surface.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.AgreeOnCircles
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Topology.Order.DenselyOrdered

/-!
# The restriction of a triangulated surface to its circles

The circles of a triangulated surface are a union of closed simplices: by invariance of domain no
inner point of a triangle is on them, and those on an edge form an open and closed part of it.
Hence they carry a triangulation with some of the vertices of the surface, in their order.

## Main results

* `TuraevViro.Surfaces.notMem_circles_of_card_eq_three`: the inner points of triangles are off
  the circles.
* `TuraevViro.Surfaces.exists_restriction`: the triangulation of the circles.
-/

open Function Set Topology AbstractSimplicialComplex BordismB
open scoped Manifold ContDiff

noncomputable section

namespace TuraevViro.Surfaces

variable {N : ClosedOrientedManifold 1} {S : BordismB (ClosedOrientedManifold.empty 1) N}
  {K : TriangulationB S.carrier}

theorem continuous_circlePoint :
    Continuous fun y : N.carrier => S.outCollar (⟨0, le_rfl⟩, y) :=
  S.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
    (continuous_const.prodMk continuous_id)

theorem injective_circlePoint :
    Injective fun y : N.carrier => S.outCollar (⟨0, le_rfl⟩, y) := fun _ _ h =>
  (Prod.ext_iff.1 (S.injective_outCollar h)).2

/-- The point of the open triangle on `v` is off the circles. -/
theorem notMem_circles_of_card_eq_three (hK : ∀ t ∈ K.faces, t.card ≤ 3)
    {s : Finset (Fin K.numVertices)} (hs : s ∈ K.faces)
    (h3 : s.card = 3) (x : K.complex.stdRealization)
    (hx : ∀ v ∈ s, 0 < (x : Fin K.numVertices → ℝ) v) (y : N.carrier) :
    K.toHomeomorph x ≠ S.outCollar (⟨0, le_rfl⟩, y) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h3
  let U : Set K.complex.stdRealization :=
    {z | 0 < (z : Fin K.numVertices → ℝ) a ∧ 0 < (z : Fin K.numVertices → ℝ) b ∧
      0 < (z : Fin K.numVertices → ℝ) c}
  have hU : IsOpen U := by
    have : ∀ v, IsOpen {z : K.complex.stdRealization | 0 < (z : Fin K.numVertices → ℝ) v} :=
      fun v => isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)
    exact (this a).inter ((this b).inter (this c))
  -- a point with the three coordinates positive has no other one
  have hsupp : ∀ z ∈ U, (∀ v, v ≠ a → v ≠ b → v ≠ c → (z : Fin K.numVertices → ℝ) v = 0) ∧
      (z : Fin K.numVertices → ℝ) a + (z : Fin K.numVertices → ℝ) b +
        (z : Fin K.numVertices → ℝ) c = 1 := fun z hz => by
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 z.2
    have hsub : ({a, b, c} : Finset (Fin K.numVertices)) ⊆ t := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨by_contra fun h => hz.1.ne' (hzt.2 a h), by_contra fun h => hz.2.1.ne' (hzt.2 b h),
        by_contra fun h => hz.2.2.ne' (hzt.2 c h)⟩
    have he : ({a, b, c} : Finset (Fin K.numVertices)) = t :=
      Finset.eq_of_subset_of_card_le hsub (h3 ▸ hK t ht)
    have hzero : ∀ v, v ≠ a → v ≠ b → v ≠ c → (z : Fin K.numVertices → ℝ) v = 0 :=
      fun v h₁ h₂ h₃ => hzt.2 v (by rw [← he]; simp [h₁, h₂, h₃])
    refine ⟨hzero, ?_⟩
    have h1 := hzt.1.2
    rwa [← Finset.sum_subset (Finset.subset_univ ({a, b, c} : Finset (Fin K.numVertices)))
      (fun v _ hv => hzt.2 v (he ▸ hv)), Finset.sum_insert (by simp [hab, hac]),
      Finset.sum_pair hbc, ← add_assoc] at h1
  let q : EuclideanSpace ℝ (Fin 2) → (Fin K.numVertices → ℝ) := fun t =>
    Pi.single a (1 - t 0 - t 1) + Pi.single b (t 0) + Pi.single c (t 1)
  let D := TriangulationB.openSimplex 2
  have hD : ∀ t : D, 0 < t.1 0 ∧ 0 < t.1 1 ∧ t.1 0 + t.1 1 < 1 := fun t =>
    ⟨t.2.1 0, t.2.1 1, by simpa [Fin.sum_univ_two] using t.2.2⟩
  have hq : ∀ t : D, q t ∈ K.complex.stdRealization := fun t => by
    refine closedFace_subset_realization K.complex hs ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
    · simp only [q, Pi.add_apply, Pi.single_apply]
      obtain ⟨h₁, h₂, h₃⟩ := hD t
      split_ifs <;> linarith
    · simp [q, Finset.sum_add_distrib]
      ring
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [q, hv.1, hv.2.1, hv.2.2]
  have hqU : ∀ t : D, (⟨q t, hq t⟩ : K.complex.stdRealization) ∈ U := fun t => by
    obtain ⟨h₁, h₂, h₃⟩ := hD t
    refine ⟨?_, ?_, ?_⟩ <;> simp [q, hab, hac, hbc, hab.symm, hac.symm, hbc.symm] <;> linarith
  let inv : U → D := fun z => ⟨!₂[(z.1 : Fin K.numVertices → ℝ) b, (z.1 : Fin K.numVertices → ℝ) c],
    fun i => by fin_cases i <;> [exact z.2.2.1; exact z.2.2.2], by
      have := (hsupp _ z.2).2
      have := z.2.1
      simp [Fin.sum_univ_two]
      linarith⟩
  let e : D ≃ₜ U := {
    toFun := fun t => ⟨⟨q t, hq t⟩, hqU t⟩
    invFun := inv
    left_inv := fun t => by
      refine Subtype.ext ?_
      ext i
      fin_cases i <;> simp [inv, q, hab.symm, hac.symm, hbc, hbc.symm]
    right_inv := fun z => by
      refine Subtype.ext (Subtype.ext (funext fun v => ?_))
      obtain ⟨h0, h1⟩ := hsupp _ z.2
      by_cases hva : v = a
      · subst hva
        simp [inv, q, hab, hac]
        linarith
      by_cases hvb : v = b
      · subst hvb
        simp [inv, q, hab.symm, hbc]
      by_cases hvc : v = c
      · subst hvc
        simp [inv, q, hac.symm, hbc.symm]
      simp [inv, q, hva, hvb, hvc, h0 v hva hvb hvc]
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun v => ?_) _) _
      simp only [q, Pi.add_apply, Pi.single_apply]
      split_ifs <;> fun_prop
    continuous_invFun := by
      refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
      fin_cases i
      · exact (continuous_apply b).comp (continuous_subtype_val.comp continuous_subtype_val)
      · exact (continuous_apply c).comp (continuous_subtype_val.comp continuous_subtype_val) }
  have hF : IsOpenEmbedding fun t : D => K.toHomeomorph (e t).1 :=
    K.toHomeomorph.isOpenEmbedding.comp (hU.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding)
  have hxU : x ∈ U := ⟨hx a (by simp), hx b (by simp), hx c (by simp)⟩
  intro he
  have hbd : K.toHomeomorph x ∈ TopManifold.boundary 2 S.carrier := by
    rw [TopManifold.boundary_eq_modelBoundary, S.boundary_eq]
    exact Or.inr ⟨_, rfl, he.symm⟩
  rw [show x = (e (e.symm ⟨x, hxU⟩)).1 by rw [e.apply_symm_apply],
    TopManifold.mem_boundary_iff_of_isOpenEmbedding hF] at hbd
  rw [TopManifold.boundary_eq_empty_of_forall_exists_chart fun t : D => ?_] at hbd
  · exact hbd
  · have : Nonempty D := ⟨t⟩
    exact ⟨D.isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val, by simp⟩

/-- The points of the circles on an edge fill it as soon as one inner point is among them. -/
theorem closedFace_subset_of_edge (hK : ∀ t ∈ K.faces, t.card ≤ 3)
    {a b : Fin K.numVertices} (hab : a ≠ b) (he : {a, b} ∈ K.faces)
    (x : K.complex.stdRealization)
    (hx : (x : Fin K.numVertices → ℝ) ∈ closedFace {a, b})
    (ha : 0 < (x : Fin K.numVertices → ℝ) a)
    (hb : 0 < (x : Fin K.numVertices → ℝ) b)
    (hxc : ∃ y, K.toHomeomorph x = S.outCollar (⟨0, le_rfl⟩, y)) :
    ∀ z : K.complex.stdRealization,
      (z : Fin K.numVertices → ℝ) ∈ closedFace {a, b} →
      ∃ y, K.toHomeomorph z = S.outCollar (⟨0, le_rfl⟩, y) := by
  classical
  let c : ℝ → (Fin K.numVertices → ℝ) := fun σ =>
    Pi.single a (1 - max 0 (min 1 σ)) + Pi.single b (max 0 (min 1 σ))
  have hcf : ∀ σ, c σ ∈ closedFace ({a, b} : Finset (Fin K.numVertices)) := fun σ => by
    have h1 : max 0 (min 1 σ) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have h0 : 0 ≤ max 0 (min 1 σ) := le_max_left _ _
    refine ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
    · simp only [c, Pi.add_apply, Pi.single_apply]
      split_ifs <;> linarith
    · simp [c, Finset.sum_add_distrib]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp [c, hv.1, hv.2]
  let pt : ℝ → K.complex.stdRealization := fun σ =>
    ⟨c σ, closedFace_subset_realization K.complex he (hcf σ)⟩
  have hptc : Continuous pt := Continuous.subtype_mk (continuous_pi fun v => by
    simp only [c, Pi.add_apply, Pi.single_apply]
    split_ifs <;> fun_prop) _
  have hline : ∀ z : K.complex.stdRealization,
      (z : Fin K.numVertices → ℝ) ∈ closedFace ({a, b} : Finset (Fin K.numVertices)) →
      (z : Fin K.numVertices → ℝ) b ∈ Icc (0 : ℝ) 1 ∧ z = pt ((z : Fin K.numVertices → ℝ) b) := by
    intro z hz
    have hsum : (z : Fin K.numVertices → ℝ) a + (z : Fin K.numVertices → ℝ) b = 1 := by
      have := hz.1.2
      rwa [Fintype.sum_eq_add a b hab fun v hv => hz.2 v (by simpa using hv)] at this
    have hI : (z : Fin K.numVertices → ℝ) b ∈ Icc (0 : ℝ) 1 :=
      ⟨hz.1.1 b, by linarith [hz.1.1 a]⟩
    refine ⟨hI, Subtype.ext (funext fun v => ?_)⟩
    by_cases hva : v = a
    · subst hva
      simp [pt, c, hab, hI.2, hI.1]
      linarith
    by_cases hvb : v = b
    · subst hvb
      simp [pt, c, hab.symm, hI.2, hI.1]
    simp [pt, c, hva, hvb, hz.2 v (by simp [hva, hvb])]
  set A : Set ℝ := (fun σ => K.toHomeomorph (pt σ)) ⁻¹'
    range (fun y : N.carrier => S.outCollar (⟨0, le_rfl⟩, y)) with hA
  have hAc : IsClosed A :=
    ((isCompact_range continuous_circlePoint).isClosed).preimage
      (K.toHomeomorph.continuous.comp hptc)
  have hAo : IsOpen (A ∩ Ioo 0 1) := by
    refine isOpen_iff_mem_nhds.2 fun σ hσ => ?_
    obtain ⟨⟨y₀, hy₀⟩, hσI⟩ := hσ
    let φ := chartAt (EuclideanSpace ℝ (Fin 1)) y₀
    let back : EuclideanSpace ℝ (Fin 1) → K.complex.stdRealization := fun u =>
      K.toHomeomorph.symm (S.outCollar (⟨0, le_rfl⟩, φ.symm u))
    have hbc : ContinuousOn back φ.target :=
      (K.toHomeomorph.symm.continuous.comp continuous_circlePoint).comp_continuousOn
        φ.continuousOn_symm
    let O := φ.target ∩ back ⁻¹'
      {z | 0 < (z : Fin K.numVertices → ℝ) a ∧ 0 < (z : Fin K.numVertices → ℝ) b}
    have hO : IsOpen O := hbc.isOpen_inter_preimage φ.open_target
      ((isOpen_lt continuous_const ((continuous_apply a).comp continuous_subtype_val)).inter
        (isOpen_lt continuous_const ((continuous_apply b).comp continuous_subtype_val)))
    have hσ₀ : back (φ y₀) = pt σ := by
      show K.toHomeomorph.symm (S.outCollar (⟨0, le_rfl⟩, φ.symm (φ y₀))) = _
      rw [φ.left_inv (mem_chart_source _ y₀)]
      exact (congrArg K.toHomeomorph.symm hy₀).trans (K.toHomeomorph.symm_apply_apply _)
    have hmax : max 0 (min 1 σ) = σ := by rw [min_eq_right hσI.2.le, max_eq_right hσI.1.le]
    have hu₀ : φ y₀ ∈ O := by
      refine ⟨φ.map_source (mem_chart_source _ y₀), ?_⟩
      show _ ∧ _
      rw [hσ₀]
      simp [pt, c, hab, hab.symm, hmax, hσI.1, hσI.2]
    -- near the point the circle stays on the open edge
    have hstay : ∀ u ∈ O,
        (back u : Fin K.numVertices → ℝ) ∈ closedFace ({a, b} : Finset (Fin K.numVertices)) := by
      rintro u ⟨-, hua, hub⟩
      obtain ⟨t, ht, hut⟩ := mem_iUnion₂.1 (back u).2
      refine ⟨hut.1, fun v hv => by_contra fun hne => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      have hvt : v ∈ t := by_contra fun h => hne (hut.2 v h)
      have hat : a ∈ t := by_contra fun h => hua.ne' (hut.2 a h)
      have hbt : b ∈ t := by_contra fun h => hub.ne' (hut.2 b h)
      refine notMem_circles_of_card_eq_three hK (s := {v, a, b})
        (K.down_closed t ht _ (by simp [Finset.insert_subset_iff, hvt, hat, hbt]) (by simp))
        (Finset.card_eq_three.2 ⟨v, a, b, hv.1, hv.2, hab, rfl⟩) (back u) (fun w hw => ?_)
        (φ.symm u) (K.toHomeomorph.apply_symm_apply _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      exacts [lt_of_le_of_ne (hut.1.1 _) (Ne.symm hne), hua, hub]
    let k : EuclideanSpace ℝ (Fin 1) → ℝ := fun u => (back u : Fin K.numVertices → ℝ) b
    have hk : InjOn k O := fun u hu u' hu' h => by
      have h1 : back u = back u' := by
        rw [(hline _ (hstay u hu)).2, (hline _ (hstay u' hu')).2]
        exact congrArg pt h
      exact φ.symm.injOn hu.1 hu'.1
        (injective_circlePoint (S := S) (K.toHomeomorph.symm.injective h1))
    have hint := Brouwer.mem_interior_image_of_injOn (by simp)
      (((continuous_apply b).comp continuous_subtype_val).comp_continuousOn
        (hbc.mono inter_subset_left)) hk (hO.interior_eq.symm ▸ hu₀)
    have hval : (back (φ y₀) : Fin K.numVertices → ℝ) b = σ := by
      simp [hσ₀, pt, c, hab.symm, hmax]
    simp only [Function.comp_apply] at hint
    rw [hval] at hint
    refine Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hint) ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hI, hpt⟩ := hline _ (hstay u hu)
    refine ⟨⟨φ.symm u, ?_⟩, ?_, ?_⟩
    · show _ = K.toHomeomorph (pt ((back u : Fin K.numVertices → ℝ) b))
      rw [← hpt]
      exact (K.toHomeomorph.apply_symm_apply _).symm
    · exact hu.2.2
    · have hab' := hu.2.1
      have := (hstay u hu).1.2
      rw [Fintype.sum_eq_add a b hab fun v hv => (hstay u hu).2 v (by simpa using hv)] at this
      show (back u : Fin K.numVertices → ℝ) b < 1
      linarith
  obtain ⟨hxI, hxpt⟩ := hline x hx
  have hx1 : (x : Fin K.numVertices → ℝ) b < 1 := by
    have := hx.1.2
    rw [Fintype.sum_eq_add a b hab fun v hv => hx.2 v (by simpa using hv)] at this
    linarith
  have hxA : (x : Fin K.numVertices → ℝ) b ∈ A := by
    obtain ⟨y, hy⟩ := hxc
    exact ⟨y, hy.symm.trans (congrArg K.toHomeomorph hxpt)⟩
  have hne : (Ioo (0 : ℝ) 1 ∩ (A ∩ Ioo 0 1)).Nonempty := ⟨_, ⟨hb, hx1⟩, hxA, hb, hx1⟩
  have hsub : Ioo (0 : ℝ) 1 ⊆ A := fun σ hσ =>
    (isPreconnected_Ioo.subset_left_of_subset_union hAo hAc.isOpen_compl
      (disjoint_compl_right.mono_left inter_subset_left) (fun τ hτ => by
        by_cases h : τ ∈ A
        exacts [Or.inl ⟨h, hτ⟩, Or.inr h]) hne hσ).1
  have hall : Icc (0 : ℝ) 1 ⊆ A := by
    rw [← closure_Ioo (zero_ne_one' ℝ)]
    exact hAc.closure_subset_iff.2 hsub
  intro z hz
  obtain ⟨hzI, hzpt⟩ := hline z hz
  obtain ⟨y, hy⟩ := hall hzI
  exact ⟨y, (congrArg K.toHomeomorph hzpt).trans hy.symm⟩

/-- Every point of the circles lies in a closed simplex on the circles. -/
theorem exists_face_on_circles (hK : ∀ t ∈ K.faces, t.card ≤ 3)
    (x : K.complex.stdRealization)
    (hxc : ∃ y, K.toHomeomorph x = S.outCollar (⟨0, le_rfl⟩, y)) :
    ∃ s ∈ K.faces, (x : Fin K.numVertices → ℝ) ∈ closedFace s ∧
      ∀ z : K.complex.stdRealization,
        (z : Fin K.numVertices → ℝ) ∈ closedFace s →
        ∃ y, K.toHomeomorph z = S.outCollar (⟨0, le_rfl⟩, y) := by
  classical
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 x.2
  set s := Finset.univ.filter fun v => (x : Fin K.numVertices → ℝ) v ≠ 0
  have hmem : ∀ v, v ∈ s ↔ (x : Fin K.numVertices → ℝ) v ≠ 0 := fun v => by simp [s]
  have hxs : (x : Fin K.numVertices → ℝ) ∈ closedFace s :=
    ⟨hxt.1, fun v hv => by_contra fun h => hv ((hmem v).2 h)⟩
  have hne : s.Nonempty := by
    by_contra h
    have h1 := hxt.1.2
    rw [Finset.sum_eq_zero fun v _ => hxs.2 v fun hv => h ⟨v, hv⟩] at h1
    exact zero_ne_one h1
  have hs : s ∈ K.faces := K.down_closed t ht s
    (fun v hv => by_contra fun h => (hmem v).1 hv (hxt.2 v h)) hne
  have hpos : ∀ v ∈ s, 0 < (x : Fin K.numVertices → ℝ) v := fun v hv =>
    lt_of_le_of_ne (hxt.1.1 v) (Ne.symm ((hmem v).1 hv))
  refine ⟨s, hs, hxs, ?_⟩
  have h1 := hne.card_pos
  have h2 := hK s hs
  obtain h | h | h : s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
    intro z hz
    have hzx : z = x := by
      refine Subtype.ext (funext fun v => ?_)
      by_cases hv : v ∈ s
      · have e1 := hz.1.2
        have e2 := hxs.1.2
        rw [← Finset.sum_subset (Finset.subset_univ s) fun w _ hw => hz.2 w hw, ha,
          Finset.sum_singleton] at e1
        rw [← Finset.sum_subset (Finset.subset_univ s) fun w _ hw => hxs.2 w hw, ha,
          Finset.sum_singleton] at e2
        rw [ha, Finset.mem_singleton] at hv
        rw [hv, e1, e2]
      · rw [hz.2 v hv, hxs.2 v hv]
    exact hzx ▸ hxc
  · obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 h
    rw [he] at hxs hs hpos ⊢
    exact closedFace_subset_of_edge hK hab hs x hxs (hpos a (by simp)) (hpos b (by simp)) hxc
  · obtain ⟨y, hy⟩ := hxc
    exact absurd hy (notMem_circles_of_card_eq_three hK hs h x hpos y)

/-- The triangulation of the circles by some of the vertices of a triangulation of the surface. -/
theorem exists_restriction_of_card_le (hK : ∀ t ∈ K.faces, t.card ≤ 3) :
    ∃ (Tb : TriangulationB N.carrier) (j : Fin Tb.numVertices → Fin K.numVertices), StrictMono j ∧
      ∀ y : Tb.complex.stdRealization, ∃ h,
        K.toHomeomorph
            ⟨stdSimplex.map j ⟨y, Tb.complex.realization_subset_stdSimplex y.2⟩, h⟩ =
          S.outCollar (⟨0, le_rfl⟩, Tb.toHomeomorph y) := by
  classical
  let Good : Finset (Fin K.numVertices) → Prop := fun s => s ∈ K.faces ∧
    ∀ z : K.complex.stdRealization, (z : Fin K.numVertices → ℝ) ∈ closedFace s →
      ∃ y, K.toHomeomorph z = S.outCollar (⟨0, le_rfl⟩, y)
  have hdown : ∀ {s t}, Good s → t ⊆ s → t.Nonempty → Good t := fun {s t} hs hts hne =>
    ⟨K.down_closed s hs.1 t hts hne, fun z hz => hs.2 z (closedFace_mono hts hz)⟩
  let V := Finset.univ.filter fun v => Good {v}
  let j : Fin V.card → Fin K.numVertices := V.orderEmbOfFin rfl
  have hj : StrictMono j := (V.orderEmbOfFin rfl).strictMono
  have hjr : ∀ v, Good {v} → ∃ u, j u = v := fun v hv => by
    have : v ∈ Set.range (V.orderEmbOfFin (rfl : V.card = V.card)) := by
      rw [Finset.range_orderEmbOfFin]
      simpa [V] using hv
    exact this
  have hjV : ∀ u, Good {j u} := fun u =>
    (Finset.mem_filter.1 (V.orderEmbOfFin_mem rfl u)).2
  let L : AbstractSimplicialComplex (Fin V.card) :=
    { faces := {b | b.Nonempty ∧ Good (b.image j)}
      isRelLowerSet_faces := fun b hb => ⟨hb.1, fun c hcb hc =>
        ⟨hc, hdown hb.2 (Finset.image_subset_image hcb) (hc.image j)⟩⟩
      singleton_mem := fun u => ⟨Finset.singleton_nonempty u, by simpa using hjV u⟩ }
  -- coordinates on the vertices of the circles
  let up : stdSimplex ℝ (Fin V.card) → stdSimplex ℝ (Fin K.numVertices) := stdSimplex.map j
  have hup : ∀ (w : stdSimplex ℝ (Fin V.card)) u, (up w : Fin K.numVertices → ℝ) (j u) = w u :=
    fun w u => by
      simp only [up, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      rw [Finset.sum_eq_single u
        (fun v hv hne => absurd (hj.injective (Finset.mem_filter.1 hv).2) hne)
        (by simp)]
  have hout : ∀ (w : stdSimplex ℝ (Fin V.card)) v, v ∉ Set.range j →
      (up w : Fin K.numVertices → ℝ) v = 0 := fun w v hv => by
    simp only [up, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun u hu => absurd ⟨u, (Finset.mem_filter.1 hu).2⟩ hv
  have hface : ∀ (w : stdSimplex ℝ (Fin V.card)) {b}, b ∈ L.faces →
      (w : Fin V.card → ℝ) ∈ closedFace b →
      (up w : Fin K.numVertices → ℝ) ∈ closedFace (b.image j) := fun w {b} _ hw => by
    refine ⟨(up w).2, fun v hv => ?_⟩
    by_cases hr : v ∈ Set.range j
    · obtain ⟨u, rfl⟩ := hr
      rw [hup]
      exact hw.2 u fun h => hv (Finset.mem_image_of_mem j h)
    · exact hout w v hr
  let sx : L.stdRealization → stdSimplex ℝ (Fin V.card) := fun y =>
    ⟨y, L.realization_subset_stdSimplex y.2⟩
  have hupK : ∀ y : L.stdRealization, (up (sx y) : Fin K.numVertices → ℝ) ∈
      K.complex.stdRealization ∧ ∀ h, ∃ n, K.toHomeomorph ⟨up (sx y), h⟩ =
        S.outCollar (⟨0, le_rfl⟩, n) := fun y => by
    obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.1 y.2
    have := hface (sx y) hb hyb
    exact ⟨closedFace_subset_realization K.complex hb.2.1 this, fun h => hb.2.2 _ this⟩
  choose F hF using fun y => (hupK y).2 (hupK y).1
  have hFc : Continuous F := by
    refine ((continuous_circlePoint (S := S)).isClosedEmbedding
      injective_circlePoint).isEmbedding.continuous_iff.2 ?_
    refine Continuous.congr ?_ fun y => hF y
    exact K.toHomeomorph.continuous.comp (Continuous.subtype_mk (continuous_subtype_val.comp
      ((stdSimplex.continuous_map j).comp (continuous_subtype_val.subtype_mk _))) _)
  have hFi : Injective F := fun y y' h => by
    have h1 := congrArg Subtype.val (K.toHomeomorph.injective
      ((hF y).trans ((congrArg (fun n => S.outCollar (⟨0, le_rfl⟩, n)) h).trans (hF y').symm)))
    refine Subtype.ext (funext fun u => ?_)
    have := congrFun h1 (j u)
    exact (hup (sx y) u).symm.trans (this.trans (hup (sx y') u))
  have hFs : Surjective F := fun n => by
    set z := K.toHomeomorph.symm (S.outCollar (⟨0, le_rfl⟩, n))
    obtain ⟨s, hs, hzs, hgood⟩ := exists_face_on_circles hK z ⟨n, K.toHomeomorph.apply_symm_apply _⟩
    have hsG : Good s := ⟨hs, hgood⟩
    set b : Finset (Fin V.card) := Finset.univ.filter fun u => j u ∈ s
    have hbs : b.image j = s := by
      ext v
      refine ⟨fun hv => ?_, fun hv => ?_⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
        exact (Finset.mem_filter.1 hu).2
      · obtain ⟨u, rfl⟩ := hjr v (hdown hsG (by simpa using hv) (by simp))
        exact Finset.mem_image.2 ⟨u, by simp [b, hv], rfl⟩
    let w : Fin V.card → ℝ := fun u => (z : Fin K.numVertices → ℝ) (j u)
    have hwsum : ∑ u, w u = 1 := by
      rw [← hzs.1.2, ← Finset.sum_subset (Finset.subset_univ s) fun v _ hv => hzs.2 v hv, ← hbs,
        Finset.sum_image fun u _ u' _ h => hj.injective h]
      exact (Finset.sum_subset (Finset.subset_univ b) fun u _ hu =>
        hzs.2 (j u) fun h => hu (by simp [b, h])).symm
    have hw : w ∈ closedFace b :=
      ⟨⟨fun u => hzs.1.1 _, hwsum⟩, fun u hu => hzs.2 _ fun h => hu (by simp [b, h])⟩
    have hbL : b ∈ L.faces := by
      refine ⟨?_, hbs.symm ▸ hsG⟩
      have := K.nonempty_of_mem s hs
      rw [← hbs] at this
      exact Finset.image_nonempty.1 this
    let y : L.stdRealization := ⟨w, closedFace_subset_realization L hbL hw⟩
    refine ⟨y, injective_circlePoint (S := S) ?_⟩
    show S.outCollar (⟨0, le_rfl⟩, F y) = S.outCollar (⟨0, le_rfl⟩, n)
    rw [← hF y, ← K.toHomeomorph.apply_symm_apply (S.outCollar (⟨0, le_rfl⟩, n))]
    refine congrArg K.toHomeomorph (Subtype.ext (funext fun v => ?_))
    by_cases hr : v ∈ Set.range j
    · obtain ⟨u, rfl⟩ := hr
      exact hup _ u
    · refine (hout (sx y) v hr).trans (hzs.2 v fun hv => hr ?_).symm
      rw [← hbs] at hv
      obtain ⟨u, -, hu⟩ := Finset.mem_image.1 hv
      exact ⟨u, hu⟩
  refine ⟨TriangulationB.ofHomeomorph L (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective F ⟨hFi, hFs⟩) hFc), j, hj, fun y => ?_⟩
  exact ⟨(hupK y).1, hF y⟩

/-- **The triangulation of the circles.** -/
theorem exists_restriction {reversed : Bool} {ι : Type} {p : ι → N.carrier}
    (T : SurfaceTriangulation reversed S p) :
    ∃ (Tb : TriangulationB N.carrier)
      (j : Fin Tb.numVertices → Fin T.triangulation.numVertices), StrictMono j ∧
      ∀ y : Tb.complex.stdRealization, T.IsCirclePoint
        (stdSimplex.map j ⟨y, Tb.complex.realization_subset_stdSimplex y.2⟩) (Tb.toHomeomorph y) :=
  exists_restriction_of_card_le T.closure.card_le_three

end TuraevViro.Surfaces
