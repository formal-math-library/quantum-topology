/-
Derived neighbourhoods as superlevel sets.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.DualCells

/-!
# Derived neighbourhoods and levels

The derived neighbourhood of a set of vertices is the union of their dual cells.  When the centres
of the faces with vertices on both sides of a level lie on the level, the neighbourhood of the
vertices above the level is the superlevel set of the function affine on the faces, so the
neighbourhoods of a set of vertices and of the others meet in the level.

## Main results

* `HandleCalculus.derivedNhd`: the derived neighbourhood of a set of vertices.
* `HandleCalculus.derivedNhd_eq_superlevel`: it is a superlevel set.
* `HandleCalculus.exists_levelCentres`: centres on a level.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} {c : Finset E → E} {P : E → ℝ} {θ : ℝ} {V : Set E} {y : E}

/-- The union of the cells dual to the vertices in `V`. -/
def derivedNhd (T : SimplicialComplex ℝ E) (c : Finset E → E) (V : Set E) : Set E :=
  ⋃ v ∈ V, dualCell T c {v}

/-- The points of a derived neighbourhood lie in chains whose faces share a vertex of the set. -/
theorem mem_derivedNhd : y ∈ derivedNhd T c V ↔ ∃ C, IsFaceChain T C ∧ C.Nonempty ∧
    (∃ v ∈ V, ∀ r ∈ C, v ∈ r) ∧ y ∈ convexHull ℝ ((C.image c : Finset E) : Set E) := by
  simp only [derivedNhd, mem_iUnion₂, mem_dualCell, Finset.singleton_subset_iff, exists_prop]
  constructor
  · rintro ⟨v, hv, C, hC, hne, hCv, hy⟩
    exact ⟨C, hC, hne, ⟨v, hv, hCv⟩, hy⟩
  · rintro ⟨C, hC, hne, ⟨v, hv, hCv⟩, hy⟩
    exact ⟨v, hv, C, hC, hne, hCv, hy⟩

/-- Larger sets have larger neighbourhoods. -/
theorem derivedNhd_mono {V' : Set E} (h : V ⊆ V') : derivedNhd T c V ⊆ derivedNhd T c V' :=
  biUnion_subset_biUnion_left h

/-- The neighbourhood of a union. -/
theorem derivedNhd_union {V' : Set E} :
    derivedNhd T c (V ∪ V') = derivedNhd T c V ∪ derivedNhd T c V' :=
  biUnion_union _ _ _

/-- The neighbourhood of one more vertex. -/
theorem derivedNhd_insert {v : E} :
    derivedNhd T c (insert v V) = dualCell T c {v} ∪ derivedNhd T c V :=
  biUnion_insert _ _ _

/-- A derived neighbourhood lies in the space. -/
theorem derivedNhd_subset_space (hc : IsCentreMap T c) : derivedNhd T c V ⊆ T.space :=
  iUnion₂_subset fun _ _ ↦ dualCell_subset_space hc

/-- Only the vertices of the complex count. -/
theorem derivedNhd_congr {V' : Set E} (h : ∀ v, {v} ∈ T.faces → (v ∈ V ↔ v ∈ V')) :
    derivedNhd T c V = derivedNhd T c V' := by
  ext y
  simp only [mem_derivedNhd]
  refine exists_congr fun C ↦ ?_
  constructor <;> rintro ⟨hC, hne, ⟨v, hv, hCv⟩, hy⟩ <;>
    refine ⟨hC, hne, ⟨v, ?_, hCv⟩, hy⟩ <;> obtain ⟨r, hr⟩ := hne <;>
    have := T.down_closed (hC.1 r hr) (Finset.singleton_subset_iff.2 (hCv r hr))
      (Finset.singleton_nonempty v)
  exacts [(h v this).1 hv, (h v this).2 hv]

/-- The value at a combination of the centres of a chain. -/
theorem vertexMap_centre_sum [FiniteDimensional ℝ E] (hc : IsCentreMap T c)
    {C : Finset (Finset E)} (hC : IsFaceChain T C) (hne : C.Nonempty) {l : Finset E → ℝ}
    (hl : ∀ r ∈ C, 0 ≤ l r) (hl1 : ∑ r ∈ C, l r = 1) (P : E → ℝ) :
    vertexMap T P (∑ r ∈ C, l r • c r) = ∑ r ∈ C, l r * vertexMap T P (c r) := by
  obtain ⟨t, ht, hle⟩ := hC.exists_top hne
  obtain ⟨g, hg⟩ := exists_affine_interpolation (T.indep (hC.1 t ht)) P
  have hmem := (hc.bary_sum (hC.1 t ht) (fun s hs ↦ ⟨hC.1 s hs, hle s hs⟩) hl hl1).1
  have hg' : ∀ y, g y = g.contLinear y + g 0 := congrFun g.decomp
  rw [vertexMap_eq_affine (hC.1 t ht) hmem hg, hg', map_sum, ← one_mul (g 0), ← hl1,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [map_smul, smul_eq_mul, ← mul_add, ← hg', vertexMap_eq_affine (hC.1 t ht) (convexHull_mono
    (Finset.coe_subset.2 (hle r hr)) (openFace_subset_convexHull r (hc r (hC.1 r hr)))) hg]

omit [DecidableEq E] in
/-- At a point of a face whose vertices are all below the level the value is below. -/
theorem vertexMap_lt_of_forall_lt {r : Finset E} (hr : r ∈ T.faces)
    (hy : y ∈ convexHull ℝ (r : Set E)) (h : ∀ a ∈ r, P a < θ) : vertexMap T P y < θ := by
  obtain ⟨hnn, -, hsum, -⟩ := bary_spec hr hy
  rw [vertexMap_eq_sum hr hy, ← one_mul θ, ← hsum, Finset.sum_mul]
  refine Finset.sum_lt_sum (fun a ha ↦ mul_le_mul_of_nonneg_left (h a ha).le (hnn a)) ?_
  by_contra! hle
  have : ∑ a ∈ r, bary T a y = 0 := Finset.sum_eq_zero fun a ha ↦ le_antisymm
    (not_lt.1 fun hpos ↦ (hle a ha).not_gt (mul_lt_mul_of_pos_left (h a ha) hpos)) (hnn a)
  linarith

omit [DecidableEq E] in
/-- At a point of a face whose vertices are all above the level the value is above. -/
theorem lt_vertexMap_of_forall_lt {r : Finset E} (hr : r ∈ T.faces)
    (hy : y ∈ convexHull ℝ (r : Set E)) (h : ∀ a ∈ r, θ < P a) : θ < vertexMap T P y := by
  have := vertexMap_lt_of_forall_lt (P := fun w ↦ -P w) (θ := -θ) hr hy fun a ha ↦
    neg_lt_neg (h a ha)
  rwa [vertexMap_neg, neg_lt_neg_iff] at this

section Levels

variable [FiniteDimensional ℝ E] (hc : IsCentreMap T c) (hne : ∀ v, {v} ∈ T.faces → P v ≠ θ)
  (hlev : ∀ r ∈ T.faces, (∃ a ∈ r, θ < P a) → (∃ b ∈ r, P b < θ) → vertexMap T P (c r) = θ)

include hc hne hlev

/-- With the centres of mixed faces on the level, the neighbourhood of the vertices above is the
superlevel set. -/
theorem derivedNhd_eq_superlevel :
    derivedNhd T c {v | θ < P v} = {y ∈ T.space | θ ≤ vertexMap T P y} := by
  have hval : ∀ r ∈ T.faces, (∀ a ∈ r, θ < P a → θ ≤ vertexMap T P (c r)) ∧
      ((∃ b ∈ r, P b < θ) → vertexMap T P (c r) ≤ θ) := by
    intro r hr
    have hy := openFace_subset_convexHull r (hc r hr)
    have hv : ∀ a ∈ r, P a ≠ θ := fun a ha ↦
      hne a (T.down_closed hr (Finset.singleton_subset_iff.2 ha) (Finset.singleton_nonempty a))
    constructor
    · intro a ha haP
      by_cases h : ∃ b ∈ r, P b < θ
      · exact (hlev r hr ⟨a, ha, haP⟩ h).ge
      · push Not at h
        exact (lt_vertexMap_of_forall_lt hr hy fun b hb ↦ (h b hb).lt_of_ne' (hv b hb)).le
    · intro h
      by_cases h' : ∃ a ∈ r, θ < P a
      · exact (hlev r hr h' h).le
      · push Not at h'
        exact (vertexMap_lt_of_forall_lt hr hy fun b hb ↦ (h' b hb).lt_of_ne (hv b hb)).le
  ext y
  constructor
  · intro hy
    refine ⟨derivedNhd_subset_space hc hy, ?_⟩
    obtain ⟨C, hC, hCne, ⟨v, hv, hCv⟩, hy⟩ := mem_derivedNhd.1 hy
    obtain ⟨l, hl, -, hl1, rfl⟩ := hc.exists_weights hC.1 hy
    rw [vertexMap_centre_sum hc hC hCne (fun r _ ↦ hl r) hl1, ← one_mul θ, ← hl1, Finset.sum_mul]
    exact Finset.sum_le_sum fun r hr ↦
      mul_le_mul_of_nonneg_left ((hval r (hC.1 r hr)).1 v (hCv r hr) hv) (hl r)
  · rintro ⟨hy, hθ⟩
    obtain ⟨t, ht, hyt⟩ := exists_face_mem_openFace T hy
    obtain ⟨C, hC, hCne, -, hyC⟩ := exists_chain_mem_convexHull hc ht hyt
    obtain ⟨l, hl, hl0, hl1, rfl⟩ := hc.exists_weights hC.1 hyC
    set C' := C.filter (0 < l ·)
    have hsum : ∀ f : Finset E → ℝ, ∑ r ∈ C', l r * f r = ∑ r ∈ C, l r * f r := fun f ↦
      Finset.sum_subset (Finset.filter_subset _ _) fun r hr hr' ↦ by
        rw [le_antisymm (not_lt.1 fun h ↦ hr' (Finset.mem_filter.2 ⟨hr, h⟩)) (hl r), zero_mul]
    have hsmul : ∑ r ∈ C', l r • c r = ∑ r ∈ C, l r • c r :=
      Finset.sum_subset (Finset.filter_subset _ _) fun r hr hr' ↦ by
        rw [le_antisymm (not_lt.1 fun h ↦ hr' (Finset.mem_filter.2 ⟨hr, h⟩)) (hl r), zero_smul]
    have hl1' : ∑ r ∈ C', l r = 1 := by simpa [hl1] using hsum 1
    have hne' : C'.Nonempty := Finset.nonempty_of_sum_ne_zero (hl1' ▸ one_ne_zero)
    have hC' : IsFaceChain T C' := hC.mono (Finset.filter_subset _ _)
    obtain ⟨m, hm, hmin⟩ := C'.exists_min_image Finset.card hne'
    have hmle : ∀ r ∈ C', m ⊆ r := fun r hr ↦ (hC'.2 m hm r hr).elim id fun h ↦
      (Finset.eq_of_subset_of_card_le h (hmin r hr)).ge
    rw [vertexMap_centre_sum hc hC hCne (fun r _ ↦ hl r) hl1, ← hsum] at hθ
    obtain ⟨v, hvm, hv⟩ : ∃ v ∈ m, θ < P v := by
      by_contra! h
      have hlt : ∀ a ∈ m, P a < θ := fun a ha ↦ (h a ha).lt_of_ne (hne a
        (T.down_closed (hC'.1 m hm) (Finset.singleton_subset_iff.2 ha) (Finset.singleton_nonempty a)))
      obtain ⟨b, hb⟩ := T.nonempty_of_mem_faces (hC'.1 m hm)
      have : ∑ r ∈ C', l r * vertexMap T P (c r) < ∑ r ∈ C', l r * θ :=
        Finset.sum_lt_sum (fun r hr ↦ mul_le_mul_of_nonneg_left
            ((hval r (hC'.1 r hr)).2 ⟨b, hmle r hr hb, hlt b hb⟩) (hl r))
          ⟨m, hm, mul_lt_mul_of_pos_left (vertexMap_lt_of_forall_lt (hC'.1 m hm)
            (openFace_subset_convexHull m (hc m (hC'.1 m hm))) hlt) (Finset.mem_filter.1 hm).2⟩
      rw [← Finset.sum_mul, hl1', one_mul] at this
      exact hθ.not_gt this
    refine mem_derivedNhd.2 ⟨C', hC', hne', ⟨v, hv, fun r hr ↦ hmle r hr hvm⟩, ?_⟩
    rw [← hsmul]
    exact (convex_convexHull ℝ _).sum_mem (fun r _ ↦ hl r) hl1' fun r hr ↦
      subset_convexHull ℝ _ (Finset.mem_image_of_mem c hr)

/-- With the centres of mixed faces on the level, the neighbourhood of the vertices below is the
sublevel set. -/
theorem derivedNhd_eq_sublevel :
    derivedNhd T c {v | P v < θ} = {y ∈ T.space | vertexMap T P y ≤ θ} := by
  have h := derivedNhd_eq_superlevel (P := fun w ↦ -P w) (θ := -θ) hc
    (fun v hv he ↦ hne v hv (neg_injective he)) fun r hr ⟨a, ha, haP⟩ ⟨b, hb, hbP⟩ ↦ by
      rw [vertexMap_neg, hlev r hr ⟨b, hb, neg_lt_neg_iff.1 hbP⟩ ⟨a, ha, neg_lt_neg_iff.1 haP⟩]
  simpa only [neg_lt_neg_iff, vertexMap_neg, neg_le_neg_iff] using h

/-- The neighbourhoods of the two sides meet in the level. -/
theorem derivedNhd_inter_eq_level :
    derivedNhd T c {v | θ < P v} ∩ derivedNhd T c {v | P v < θ} =
      {y ∈ T.space | vertexMap T P y = θ} := by
  rw [derivedNhd_eq_superlevel hc hne hlev, derivedNhd_eq_sublevel hc hne hlev]
  ext y
  exact ⟨fun h ↦ ⟨h.1.1, le_antisymm h.2.2 h.1.2⟩, fun h ↦ ⟨⟨h.1, h.2.ge⟩, ⟨h.1, h.2.le⟩⟩⟩

end Levels

omit [DecidableEq E] in
/-- Centres may be moved onto a level in every face with vertices on both sides of it. -/
theorem exists_levelCentres [FiniteDimensional ℝ E] (hc : IsCentreMap T c) (P : E → ℝ) (θ : ℝ) :
    ∃ c', IsCentreMap T c' ∧
      (∀ r ∈ T.faces, (∃ a ∈ r, θ < P a) → (∃ b ∈ r, P b < θ) → vertexMap T P (c' r) = θ) ∧
      ∀ r, ((∀ a ∈ r, θ ≤ P a) ∨ ∀ b ∈ r, P b ≤ θ) → c' r = c r := by
  have key : ∀ r : Finset E, ∃ z, (r ∈ T.faces → z ∈ openFace r) ∧
      (r ∈ T.faces → (∃ a ∈ r, θ < P a) → (∃ b ∈ r, P b < θ) → vertexMap T P z = θ) ∧
        (((∀ a ∈ r, θ ≤ P a) ∨ ∀ b ∈ r, P b ≤ θ) → z = c r) := by
    intro r
    by_cases h : r ∈ T.faces ∧ (∃ a ∈ r, θ < P a) ∧ ∃ b ∈ r, P b < θ
    swap
    · exact ⟨c r, hc r, fun hr ha hb ↦ absurd ⟨hr, ha, hb⟩ h, fun _ ↦ rfl⟩
    obtain ⟨hr, ⟨a, ha, haP⟩, b, hb, hbP⟩ := h
    obtain ⟨g, hg⟩ := exists_affine_interpolation (T.indep hr) P
    obtain ⟨p, hp, hpθ⟩ := exists_mem_openFace_inter (subset_convexHull ℝ (r : Set E) ha)
      (isOpen_lt continuous_const g.continuous) (show θ < g a by rwa [hg a ha])
    obtain ⟨q, hq, hqθ⟩ := exists_mem_openFace_inter (subset_convexHull ℝ (r : Set E) hb)
      (isOpen_lt g.continuous continuous_const) (show g b < θ by rwa [hg b hb])
    replace hpθ : θ < g p := hpθ
    replace hqθ : g q < θ := hqθ
    set u := (θ - g q) / (g p - g q) with hu
    have hd : 0 < g p - g q := by linarith
    have hu0 : 0 ≤ u := div_nonneg (by linarith) hd.le
    have hu1 : u ≤ 1 := (div_le_one hd).2 (by linarith)
    refine ⟨u • p + (1 - u) • q, fun _ ↦ convex_openFace r hp hq hu0 (by linarith) (by ring),
      fun _ _ _ ↦ ?_, fun h ↦ absurd h (not_or.2 ⟨fun h ↦ (h b hb).not_gt hbP,
        fun h ↦ (h a ha).not_gt haP⟩)⟩
    rw [vertexMap_eq_affine hr (openFace_subset_convexHull r
      (convex_openFace r hp hq hu0 (by linarith) (by ring))) hg]
    have := Convex.combo_affine_apply (f := (g : E →ᵃ[ℝ] ℝ)) (x := p) (y := q)
      (show u + (1 - u) = 1 by ring)
    simp only [ContinuousAffineMap.coe_toAffineMap, smul_eq_mul] at this
    rw [this, hu]
    field_simp
    ring
  choose c' h₁ h₂ h₃ using key
  exact ⟨c', fun r hr ↦ h₁ r hr, h₂, h₃⟩

end HandleCalculus
