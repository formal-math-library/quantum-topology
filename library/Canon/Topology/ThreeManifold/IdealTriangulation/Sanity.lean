import Canon.Topology.ThreeManifold.IdealTriangulation
import Canon.Topology.ThreeManifold.Haken
import Canon.Models.DoubledTetrahedron

open Set Topology Filter
open scoped Manifold

noncomputable section

/-- The sum of squares of barycentric coordinates: `1` exactly at the corners of `Δ³`. -/
private def sqSum (x : Fin 4 → ℝ) : ℝ := ∑ i, x i ^ 2

/-- The centre `(1/3, 1/3, 1/3, 0)` of the face opposite the corner `3`. -/
private def faceCentre : Fin 4 → ℝ := ![1 / 3, 1 / 3, 1 / 3, 0]

/-- The midpoint `(1/2, 1/2, 0, 0)` of the edge from corner `0` to corner `1`. -/
private def edgeMid : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, 0]

/-- The point `(s, (1-s)/3, (1-s)/3, (1-s)/3)`, tending to the corner `0` as `s → 1`. -/
private def approach (s : ℝ) : Fin 4 → ℝ := ![s, (1 - s) / 3, (1 - s) / 3, (1 - s) / 3]

private lemma faceCentre_mem : faceCentre ∈ stdSimplex ℝ (Fin 4) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [faceCentre]
  · simp [faceCentre, Fin.sum_univ_four]; norm_num

private lemma edgeMid_mem : edgeMid ∈ stdSimplex ℝ (Fin 4) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [edgeMid]
  · simp [edgeMid, Fin.sum_univ_four]; norm_num

private lemma approach_mem {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    approach s ∈ stdSimplex ℝ (Fin 4) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [approach] <;> linarith
  · have : ∑ i, approach s i = s + (1 - s) / 3 + (1 - s) / 3 + (1 - s) / 3 := by
      simp [approach, Fin.sum_univ_four]
    rw [this]; ring

private lemma sqSum_approach (s : ℝ) : sqSum (approach s) = s ^ 2 + (1 - s) ^ 2 / 3 := by
  simp [sqSum, approach, Fin.sum_univ_four]; ring

private lemma one_perm (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ) :
    (∃ i, (x ∘ σ) i = 1) ↔ ∃ i, x i = 1 :=
  ⟨fun ⟨i, h⟩ => ⟨σ i, h⟩, fun ⟨i, h⟩ => ⟨σ⁻¹ i, by simpa using h⟩⟩

private lemma edge_perm (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ) :
    (∃ k l : Fin 4, ∀ i, i ≠ k → i ≠ l → (x ∘ σ) i = 0) ↔
      ∃ k l : Fin 4, ∀ i, i ≠ k → i ≠ l → x i = 0 := by
  constructor
  · rintro ⟨k, l, h⟩
    refine ⟨σ k, σ l, fun i hk hl => ?_⟩
    have := h (σ⁻¹ i) (fun e => hk (by rw [← e]; simp)) (fun e => hl (by rw [← e]; simp))
    simpa using this
  · rintro ⟨k, l, h⟩
    exact ⟨σ⁻¹ k, σ⁻¹ l, fun i hk hl =>
      h (σ i) (fun e => hk (by rw [← e]; simp)) (fun e => hl (by rw [← e]; simp))⟩

/-- A point of `Δ³` whose squares of coordinates sum to `1` is a corner. -/
private lemma eq_single_of_sqSum {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4))
    (h : sqSum x = 1) : ∃ k, x = Pi.single k 1 := by
  obtain ⟨h0, h1⟩ := hx
  have hle : ∀ i, x i ≤ 1 := fun i =>
    h1 ▸ Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
  have hsum : ∑ i, (x i - x i ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib, h1]; unfold sqSum at h; linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by nlinarith [h0 i, hle i]).1 hsum
  have hb : ∀ i, x i = 0 ∨ x i = 1 := fun i => by
    have : x i * (1 - x i) = 0 := by linarith [hz i (Finset.mem_univ i)]
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rw [Fin.sum_univ_four] at h1
  rcases hb 0 with a | a <;> rcases hb 1 with b | b <;> rcases hb 2 with c | c <;>
    rcases hb 3 with d | d <;>
    first
    | (exfalso; linarith)
    | (refine ⟨0, ?_⟩; ext i; fin_cases i <;> simp [a, b, c, d]; done)
    | (refine ⟨1, ?_⟩; ext i; fin_cases i <;> simp [a, b, c, d]; done)
    | (refine ⟨2, ?_⟩; ext i; fin_cases i <;> simp [a, b, c, d]; done)
    | (refine ⟨3, ?_⟩; ext i; fin_cases i <;> simp [a, b, c, d])

namespace TetrahedralGluing

variable {τ : Type*} (g : TetrahedralGluing τ)

private lemma glued_perm {x y : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : g.Glued x y) :
    ∃ σ : Equiv.Perm (Fin 4), (y.2 : Fin 4 → ℝ) ∘ σ = x.2 := by
  obtain ⟨a, -, -, hc⟩ := h
  exact ⟨g.vertexMap (x.1, a), funext hc⟩

/-- A permutation-invariant property of barycentric coordinates, as a predicate on `K`. -/
private def liftProp (P : (Fin 4 → ℝ) → Prop)
    (hP : ∀ (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ), P (x ∘ σ) ↔ P x) : g.space → Prop :=
  Quot.lift (fun x => P x.2) fun x y h => by
    obtain ⟨σ, hσ⟩ := g.glued_perm h
    exact propext (by rw [← hσ, hP])

/-- The sum of squares of barycentric coordinates, as a function on `K`. -/
private def sqNorm : g.space → ℝ :=
  Quot.lift (fun x => sqSum x.2) fun x y h => by
    obtain ⟨σ, hσ⟩ := g.glued_perm h
    rw [← hσ]
    exact Equiv.sum_comp σ fun i => (y.2 : Fin 4 → ℝ) i ^ 2

private lemma continuous_sqNorm : Continuous g.sqNorm :=
  continuous_quot_lift _ (continuous_sigma fun _ =>
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_subtype_val).pow 2)

/-- Every corner of every tetrahedron is an ideal vertex of `K`. -/
theorem vertex_mem_idealVertices (t : τ) (a : Fin 4) : g.vertex t a ∈ g.idealVertices :=
  ⟨(t, a), rfl⟩

/-- A point of a tetrahedron none of whose barycentric coordinates is `1` (any point other than a
corner) is not an ideal vertex: the face pairing never identifies it with a corner. -/
theorem mk_notMem_idealVertices (t : τ) (x : Fin 4 → ℝ) (hxs : x ∈ stdSimplex ℝ (Fin 4))
    (hx : ∀ i, x i ≠ 1) : Quot.mk g.Glued ⟨t, ⟨x, hxs⟩⟩ ∉ g.idealVertices := by
  rintro ⟨⟨t', a⟩, h⟩
  have key : g.liftProp (fun y => ∃ i, y i = 1) one_perm (g.vertex t' a) := by
    show ∃ i, (Pi.single a (1 : ℝ) : Fin 4 → ℝ) i = 1
    exact ⟨a, by simp⟩
  have key' : g.liftProp (fun y => ∃ i, y i = 1) one_perm (Quot.mk g.Glued ⟨t, ⟨x, hxs⟩⟩) := by
    rw [← h]; exact key
  obtain ⟨i, hi⟩ : ∃ i, x i = 1 := key'
  exact hx i hi

/-- The centre of a face of a tetrahedron is not an ideal vertex. -/
theorem faceCentre_notMem_idealVertices (t : τ) :
    Quot.mk g.Glued ⟨t, ⟨faceCentre, faceCentre_mem⟩⟩ ∉ g.idealVertices :=
  g.mk_notMem_idealVertices t _ faceCentre_mem fun i => by fin_cases i <;> norm_num [faceCentre]

/-- A gluing of finitely many tetrahedra has finitely many ideal vertices. -/
theorem idealVertices_finite [Finite τ] : g.idealVertices.Finite :=
  Set.finite_range _

end TetrahedralGluing

namespace IdealTetrahedralDecomposition

/-- The face pairing of no tetrahedra. -/
def emptyGluing : TetrahedralGluing (Fin 0) where
  partner f := f.1.elim0
  vertexMap f := f.1.elim0
  partner_partner f := f.1.elim0
  partner_ne f := f.1.elim0
  vertexMap_self f := f.1.elim0
  vertexMap_partner f := f.1.elim0

/-- The empty 3-manifold has an ideal triangulation (with no tetrahedra). -/
theorem nonempty_of_isEmpty (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsEmpty M] :
    Nonempty (IdealTetrahedralDecomposition M) := by
  have : IsEmpty (emptyGluing.idealVerticesᶜ : Set emptyGluing.space) :=
    ⟨fun z => (Quot.exists_rep z.1).choose.1.elim0⟩
  exact ⟨{ n := 0, gluing := emptyGluing, homeo := Homeomorph.empty }⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A nonempty 3-manifold with an ideal triangulation is not compact: the ideal vertices are
deleted, and points of a tetrahedron approaching a corner have no limit in `M`. -/
theorem not_compactSpace [Nonempty M] (T : IdealTetrahedralDecomposition M) :
    ¬CompactSpace M := by
  intro hM
  have : CompactSpace (T.gluing.idealVerticesᶜ : Set T.gluing.space) :=
    T.homeo.symm.compactSpace
  have hf : Continuous fun z : (T.gluing.idealVerticesᶜ : Set T.gluing.space) =>
      T.gluing.sqNorm z.1 := T.gluing.continuous_sqNorm.comp continuous_subtype_val
  have hC := (isCompact_range hf).isClosed
  obtain ⟨m⟩ := ‹Nonempty M›
  obtain ⟨⟨t, -⟩, -⟩ := Quot.exists_rep (T.homeo.symm m : T.gluing.space)
  have hlim : Tendsto (fun s : ℝ => s ^ 2 + (1 - s) ^ 2 / 3) (𝓝[<] 1) (𝓝 1) := by
    have hc : Continuous fun s : ℝ => s ^ 2 + (1 - s) ^ 2 / 3 := by fun_prop
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have h1 := hC.mem_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
    refine ⟨⟨Quot.mk _ ⟨t, ⟨approach s, approach_mem hs.1.le hs.2.le⟩⟩,
      T.gluing.mk_notMem_idealVertices t _ (approach_mem hs.1.le hs.2.le) fun i => ?_⟩,
      sqSum_approach s⟩
    fin_cases i <;> simp [approach] <;> intro h <;> linarith [hs.1, hs.2])
  obtain ⟨z, hz⟩ := h1
  obtain ⟨⟨t', y, hy⟩, hp⟩ := Quot.exists_rep z.1
  have hy1 : sqSum y = 1 := by
    rw [← hz]; show _ = T.gluing.sqNorm z.1; rw [← hp]; rfl
  obtain ⟨k, rfl⟩ := eq_single_of_sqSum hy hy1
  exact z.2 (by rw [← hp]; exact ⟨(t', k), rfl⟩)

variable (T : IdealTetrahedralDecomposition M)

/-- The midpoint of an edge of a tetrahedron is a point of `M` on the 1-skeleton; in particular
the 1-skeleton of an ideal triangulation with a tetrahedron is nonempty. -/
theorem oneSkeleton_nonempty (t : Fin T.n) : T.oneSkeleton.Nonempty := by
  refine ⟨T.homeo ⟨Quot.mk _ ⟨t, ⟨edgeMid, edgeMid_mem⟩⟩,
    T.gluing.mk_notMem_idealVertices t _ edgeMid_mem fun i => by
      fin_cases i <;> norm_num [edgeMid]⟩, ?_⟩
  refine ⟨⟨t, ⟨edgeMid, edgeMid_mem⟩⟩, by rw [Homeomorph.symm_apply_apply], 0, 1, fun i h0 h1 => ?_⟩
  fin_cases i
  · exact absurd rfl h0
  · exact absurd rfl h1
  · rfl
  · rfl

/-- The centre of a face of a tetrahedron is a point of `M` off the 1-skeleton. -/
theorem faceCentre_notMem_oneSkeleton (t : Fin T.n) :
    T.homeo ⟨Quot.mk _ ⟨t, ⟨faceCentre, faceCentre_mem⟩⟩,
      T.gluing.faceCentre_notMem_idealVertices t⟩ ∉ T.oneSkeleton := by
  rintro ⟨x, hx, k, l, hkl⟩
  rw [Homeomorph.symm_apply_apply] at hx
  have key : T.gluing.liftProp (fun y => ∃ k l : Fin 4, ∀ i, i ≠ k → i ≠ l → y i = 0) edge_perm
      (Quot.mk _ x) := ⟨k, l, hkl⟩
  rw [hx] at key
  obtain ⟨k', l', h⟩ : ∃ k l : Fin 4, ∀ i, i ≠ k → i ≠ l → faceCentre i = 0 := key
  obtain ⟨i, hi, hk, hl⟩ : ∃ i : Fin 4, i ≠ 3 ∧ i ≠ k' ∧ i ≠ l' := by
    fin_cases k' <;> fin_cases l' <;> decide
  have hi0 := h i hk hl
  fin_cases i
  · norm_num [faceCentre] at hi0
  · norm_num [faceCentre] at hi0
  · norm_num [faceCentre] at hi0
  · exact hi rfl

/-- A point of `M` lies on the 1-skeleton exactly when a point of a tetrahedron over it, whichever
is taken, has two nonzero barycentric coordinates: the corners, with one, are deleted, and the
points of the open faces and of the open tetrahedra have three and four. -/
theorem mem_oneSkeleton_iff (m : M) (t : Fin T.n) (x : Fin 4 → ℝ)
    (hxs : x ∈ stdSimplex ℝ (Fin 4))
    (hx : Quot.mk T.gluing.Glued ⟨t, ⟨x, hxs⟩⟩ = (T.homeo.symm m : T.gluing.space)) :
    m ∈ T.oneSkeleton ↔ (Finset.univ.filter fun i => x i ≠ 0).card = 2 := by
  constructor
  · rintro ⟨y, hy, k, l, hkl⟩
    have key : T.gluing.liftProp (fun y => ∃ k l : Fin 4, ∀ i, i ≠ k → i ≠ l → y i = 0) edge_perm
        (Quot.mk _ y) := ⟨k, l, hkl⟩
    rw [hy, ← hx] at key
    obtain ⟨k', l', h⟩ : ∃ k l : Fin 4, ∀ i, i ≠ k → i ≠ l → x i = 0 := key
    have hle : (Finset.univ.filter fun i => x i ≠ 0).card ≤ 2 := by
      refine (Finset.card_le_card (t := {k', l'}) fun i hi => ?_).trans Finset.card_le_two
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_contra hne
      rw [not_or] at hne
      exact hi.2 (h i hne.1 hne.2)
    have hge : ¬ (Finset.univ.filter fun i => x i ≠ 0).card ≤ 1 := by
      intro h1
      obtain ⟨j, hj⟩ := Finset.card_le_one_iff_subset_singleton.mp h1
      have h0 : ∀ i, i ≠ j → x i = 0 := fun i hi => by
        by_contra hne
        exact hi (Finset.mem_singleton.mp (hj (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)))
      have hsum : x j = 1 := by
        rw [← hxs.2]
        exact (Finset.sum_eq_single j (fun i _ hi => h0 i hi) fun hj' =>
          absurd (Finset.mem_univ j) hj').symm
      have hxj : x = Pi.single j 1 := by
        funext i
        by_cases hi : i = j
        · rw [hi, hsum, Pi.single_eq_same]
        · rw [h0 i hi, Pi.single_eq_of_ne hi]
      subst hxj
      exact (T.homeo.symm m).2 ⟨(t, j), hx⟩
    omega
  · intro h
    obtain ⟨k, l, -, hkl⟩ := Finset.card_eq_two.mp h
    refine ⟨⟨t, ⟨x, hxs⟩⟩, hx, k, l, fun i hk hl => ?_⟩
    by_contra hne
    have hi : i ∈ ({k, l} : Finset (Fin 4)) := hkl ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    rw [Finset.mem_insert, Finset.mem_singleton] at hi
    exact hi.elim hk hl

end IdealTetrahedralDecomposition

namespace TetrahedralGluing

/-- The vertex maps of Thurston's two ideal tetrahedra: face `j` of tetrahedron `0` is glued to
face `σⱼ j` of tetrahedron `1` by the affine map sending vertex `l` to vertex `σⱼ l`;
`σ₀ = (1 2)`, `σ₁ = (0 2)`, `σ₂ = (0 1 2 3)`, `σ₃ = (0 1 3 2)` (orientation-reversing gluings).
See more: thurston-gt3m-notes, §4.3 (the two tetrahedra of the figure-eight knot complement). -/
def figureEightPerm : Fin 4 → Equiv.Perm (Fin 4) :=
  ![⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩,
    ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩,
    ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩,
    ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩]

/-- The face pairing of Thurston's two ideal tetrahedra for the figure-eight knot complement, as
a `TetrahedralGluing (Fin 2)`: face `j` of tetrahedron `0` is paired with face `![0, 1, 3, 2] j`
of tetrahedron `1`, with vertex map `figureEightPerm j` from `0` to `1` and its inverse back.
Every face is glued, so the complex minus its ideal vertices has no boundary points.
See more: thurston-gt3m-notes, §4.3 (the two tetrahedra of the figure-eight knot complement). -/
def figureEight : TetrahedralGluing (Fin 2) where
  partner f := (f.1 + 1, ![0, 1, 3, 2] f.2)
  vertexMap f := if f.1 = 0 then figureEightPerm f.2 else (figureEightPerm (![0, 1, 3, 2] f.2))⁻¹
  partner_partner := by decide
  partner_ne := by decide
  vertexMap_self := by decide
  vertexMap_partner := by decide

/-- The complex of the figure-eight gluing minus its ideal vertices is nonempty: the centre of a
face of the first tetrahedron lies in it. -/
theorem figureEight_idealVerticesCompl_nonempty :
    (figureEight.idealVerticesᶜ : Set figureEight.space).Nonempty :=
  ⟨Quot.mk _ ⟨0, ⟨faceCentre, faceCentre_mem⟩⟩, figureEight.faceCentre_notMem_idealVertices 0⟩

/-- The figure-eight gluing has finitely many ideal vertices (the eight corners, identified). -/
theorem figureEight_idealVertices_finite : figureEight.idealVertices.Finite :=
  figureEight.idealVertices_finite

/-- In the figure-eight face pairing the corner `b` of the first tetrahedron lies on its face
`a ≠ b`, which is glued to the second tetrahedron by `figureEightPerm a`: the two corners are one
point of `K`. -/
theorem figureEight_vertex_zero_eq (a b : Fin 4) (hab : a ≠ b) :
    figureEight.vertex 0 b = figureEight.vertex 1 (figureEightPerm a b) :=
  Quot.sound ⟨a, by simp [hab], rfl, fun c => by simp [figureEight, Pi.single_apply]⟩

/-- The figure-eight face pairing has exactly one ideal vertex: its eight corners are all
identified, so the complex minus its ideal vertices is the complex minus one point (one cusp). -/
theorem figureEight_idealVertices_ncard : figureEight.idealVertices.ncard = 1 := by
  have e12 : figureEight.vertex 0 0 = figureEight.vertex 1 2 :=
    figureEight_vertex_zero_eq 1 0 (by decide)
  have e11 : figureEight.vertex 0 0 = figureEight.vertex 1 1 :=
    figureEight_vertex_zero_eq 2 0 (by decide)
  have f12 : figureEight.vertex 0 1 = figureEight.vertex 1 2 :=
    figureEight_vertex_zero_eq 0 1 (by decide)
  have f13 : figureEight.vertex 0 1 = figureEight.vertex 1 3 :=
    figureEight_vertex_zero_eq 3 1 (by decide)
  have g13 : figureEight.vertex 0 3 = figureEight.vertex 1 3 :=
    figureEight_vertex_zero_eq 0 3 (by decide)
  have g10 : figureEight.vertex 0 3 = figureEight.vertex 1 0 :=
    figureEight_vertex_zero_eq 2 3 (by decide)
  have h10 : figureEight.vertex 0 2 = figureEight.vertex 1 0 :=
    figureEight_vertex_zero_eq 1 2 (by decide)
  have h : ∀ p : Fin 2 × Fin 4, figureEight.vertex p.1 p.2 = figureEight.vertex 0 0 := by
    rintro ⟨t, b⟩
    fin_cases t <;> fin_cases b
    · rfl
    · exact f12.trans e12.symm
    · exact h10.trans (g10.symm.trans (g13.trans (f13.symm.trans (f12.trans e12.symm))))
    · exact g13.trans (f13.symm.trans (f12.trans e12.symm))
    · exact (g10.symm.trans (g13.trans (f13.symm.trans (f12.trans e12.symm))))
    · exact e11.symm
    · exact e12.symm
    · exact (f13.symm.trans (f12.trans e12.symm))
  have hs : figureEight.idealVertices = {figureEight.vertex 0 0} := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact h p
    · rintro rfl
      exact ⟨(0, 0), rfl⟩
  rw [hs, Set.ncard_singleton]

end TetrahedralGluing

namespace IdealTetrahedralDecomposition

/-- The empty type as a (vacuous) charted space on the half-space `EuclideanHalfSpace 3`. -/
instance emptyChartedSpace : ChartedSpace (EuclideanHalfSpace 3) Empty :=
  ChartedSpace.empty _ _

/-- The complex of the empty gluing has no points at all, so none off the ideal vertices. -/
instance isEmpty_emptyGluing_idealVerticesCompl :
    IsEmpty (emptyGluing.idealVerticesᶜ : Set emptyGluing.space) :=
  ⟨fun z => (Quot.exists_rep z.1).choose.1.elim0⟩

/-- Degenerate witness: the empty manifold is ideally triangulated by no tetrahedra (`n = 0`; the
complex and its complement of ideal vertices are empty). It shows the fields are jointly
satisfiable and clears nothing else: a genuine instance (the figure-eight knot complement by
`TetrahedralGluing.figureEight`) needs a half-space-charted `M` and the homeomorphism
`figureEight.idealVerticesᶜ ≃ₜ M`, see the row tail at the end. The drop's
`nonempty_of_isEmpty` is this object under the binder `[IsEmpty M]`. -/
def empty : IdealTetrahedralDecomposition Empty where
  n := 0
  gluing := emptyGluing
  homeo := Homeomorph.empty

end IdealTetrahedralDecomposition

namespace IdealTetrahedralDecomposition

open Canon.Models.DoubledTetrahedron (doubleGluing puncturedSphere puncturedChartedSpace
  complHomeo kToSphere barycentre barycentre_mem toSphere_barycentre vertex_zero_injective lift
  minCoord_eq_zero)

/-- The ideal triangulation of `S³` minus four points by two tetrahedra (`n = 2`) glued along all
four faces by the identity: face `j` of one tetrahedron is glued to face `j` of the other, vertex
`l` to vertex `l`. The complex `K` is the double of a tetrahedron, homeomorphic to `S³` by the map
sending `x` in tetrahedron `t` to the normalisation of `(x₀ - 1/4, x₁ - 1/4, x₂ - 1/4, ±min xᵢ)`
(`+` for `t = 0`, `-` for `t = 1`); `homeo` is its restriction to `K` minus the four ideal
vertices, onto `S³` minus their four images. This gluing cannot meet the condition of §4.2
(printed p. 49, pdf p. 60) for the hyperbolic structure to extend over an edge.

This example is not in Thurston. Every edge meets two tetrahedra, so no realisation by ideal
hyperbolic tetrahedra has angle sum 2π at an edge (argued, not formalised).
The definition follows thurston-gt3m-notes, §4.2 (printed p. 48, pdf p. 59), unnumbered.
Catalogue: qt-con-ideal-triangulation-of-a-3-manifold. -/
def doubledTetrahedron :
    @IdealTetrahedralDecomposition puncturedSphere _ puncturedChartedSpace :=
  @IdealTetrahedralDecomposition.mk puncturedSphere _ puncturedChartedSpace
    (n := 2) (gluing := doubleGluing) (homeo := complHomeo)

/-- Unfolding only (`rfl`, a projection of the constructor), no evidence: the homeomorphism of
the doubled tetrahedron sends a point of `K` off the ideal vertices to its image under the
explicit map `kToSphere : K → S³`. -/
theorem doubledTetrahedron_homeo_apply
    (z : (doubleGluing.idealVerticesᶜ : Set doubleGluing.space)) :
    ((@homeo puncturedSphere _ puncturedChartedSpace doubledTetrahedron z : puncturedSphere) :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = kToSphere z.1 :=
  rfl

/-- The corner `a` of the first tetrahedron and the corner `a` of the second are one ideal vertex
of the doubled tetrahedron (so `K` has at most four ideal vertices). -/
theorem doubleGluing_vertex_zero_eq_one (a : Fin 4) :
    doubleGluing.vertex 0 a = doubleGluing.vertex 1 a :=
  Quot.sound ⟨a + 1, by fin_cases a <;> simp, rfl, fun _ => rfl⟩

/-- Identification of the ideal vertices: the doubled tetrahedron has exactly four, so its `M`
is `S³` minus the four images (`kHomeoSphere` is injective). The corners of the first
tetrahedron are pairwise distinct in `K`, and each corner of the second is glued to one of
them. -/
theorem doubleGluing_idealVertices_ncard : doubleGluing.idealVertices.ncard = 4 := by
  have h : doubleGluing.idealVertices = Set.range fun a => doubleGluing.vertex 0 a := by
    ext z
    constructor
    · rintro ⟨⟨t, a⟩, rfl⟩
      fin_cases t
      · exact ⟨a, rfl⟩
      · exact ⟨a, doubleGluing_vertex_zero_eq_one a⟩
    · rintro ⟨a, rfl⟩
      exact ⟨(0, a), rfl⟩
  rw [h, Set.ncard_range_of_injective vertex_zero_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- Two tetrahedra can have four ideal vertices: a corner of each tetrahedron is an ideal vertex,
not one corner for each tetrahedron. -/
theorem exists_idealVertices_ncard_eq_four :
    ∃ g : TetrahedralGluing (Fin 2), g.idealVertices.ncard = 4 :=
  ⟨doubleGluing, doubleGluing_idealVertices_ncard⟩

/-- A point of a face of a tetrahedron, on which a barycentric coordinate is zero, need not be an
ideal vertex: the centre of a face of the doubled tetrahedron is none. -/
theorem exists_face_point_notMem_idealVertices :
    ∃ (g : TetrahedralGluing (Fin 2)) (x : Σ _ : Fin 2, stdSimplex ℝ (Fin 4)),
      (x.2 : Fin 4 → ℝ) 3 = 0 ∧ Quot.mk g.Glued x ∉ g.idealVertices :=
  ⟨doubleGluing, ⟨0, ⟨faceCentre, faceCentre_mem⟩⟩, rfl,
    doubleGluing.faceCentre_notMem_idealVertices 0⟩

/-- The barycentre of the first tetrahedron, a point of `K` off the ideal vertices. -/
def barycentrePoint : (doubleGluing.idealVerticesᶜ : Set doubleGluing.space) :=
  ⟨Quot.mk _ ⟨0, barycentre, barycentre_mem⟩,
    doubleGluing.mk_notMem_idealVertices 0 _ barycentre_mem fun _ => by norm_num [barycentre]⟩

/-- Identification on a point: the barycentre of the first tetrahedron goes to the north pole
`(0, 0, 0, 1)` of `S³`. -/
theorem doubledTetrahedron_homeo_barycentre :
    (((@homeo puncturedSphere _ puncturedChartedSpace doubledTetrahedron barycentrePoint :
      puncturedSphere) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = WithLp.toLp 2 ![0, 0, 0, 1] :=
  toSphere_barycentre

/-- The manifold of the doubled tetrahedron, `S³` minus four points, is nonempty. -/
theorem nonempty_puncturedSphere : Nonempty puncturedSphere :=
  ⟨@homeo puncturedSphere _ puncturedChartedSpace doubledTetrahedron barycentrePoint⟩

/-- Not the source's first assertion, only that its subject is not vacuous here; both halves hold
of every ideal triangulation with a tetrahedron (`oneSkeleton_nonempty`,
`faceCentre_notMem_oneSkeleton`). That assertion concerns `M` minus its 1-skeleton, where a
realisation by ideal hyperbolic tetrahedra induces a hyperbolic structure (§4.2, printed p. 48,
pdf p. 59). At the doubled tetrahedron that part of `M` is a proper nonempty part: the
1-skeleton is nonempty (it holds the midpoint of an edge), and so is its complement (the face
centres). -/
theorem doubledTetrahedron_oneSkeleton :
    (@oneSkeleton puncturedSphere _ puncturedChartedSpace doubledTetrahedron).Nonempty ∧
      (@oneSkeleton puncturedSphere _ puncturedChartedSpace doubledTetrahedron)ᶜ.Nonempty :=
  ⟨@oneSkeleton_nonempty puncturedSphere _ puncturedChartedSpace doubledTetrahedron
      (0 : Fin 2),
    ⟨_, @faceCentre_notMem_oneSkeleton puncturedSphere _ puncturedChartedSpace
      doubledTetrahedron (0 : Fin 2)⟩⟩

/-- There is an ideal triangulation whose 1-skeleton has a point: the corners are deleted, the
open edges stay. -/
theorem exists_oneSkeleton_nonempty :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (T : IdealTetrahedralDecomposition M), T.oneSkeleton.Nonempty :=
  ⟨puncturedSphere, inferInstance, puncturedChartedSpace, doubledTetrahedron,
    doubledTetrahedron_oneSkeleton.1⟩

/-- There is an ideal triangulation with a point of a face of a tetrahedron, on which a
barycentric coordinate is zero, off the 1-skeleton: the image of the centre of a face of the
doubled tetrahedron. -/
theorem exists_face_point_notMem_oneSkeleton :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (T : IdealTetrahedralDecomposition M) (m : M) (x : Σ _ : Fin T.n, stdSimplex ℝ (Fin 4)),
      Quot.mk T.gluing.Glued x = (T.homeo.symm m : T.gluing.space) ∧
        (x.2 : Fin 4 → ℝ) 3 = 0 ∧ m ∉ T.oneSkeleton :=
  ⟨puncturedSphere, inferInstance, puncturedChartedSpace, doubledTetrahedron,
    @homeo puncturedSphere _ puncturedChartedSpace doubledTetrahedron
      ⟨Quot.mk _ ⟨(0 : Fin 2), ⟨faceCentre, faceCentre_mem⟩⟩,
        doubleGluing.faceCentre_notMem_idealVertices 0⟩,
    ⟨(0 : Fin 2), ⟨faceCentre, faceCentre_mem⟩⟩, by rw [Homeomorph.symm_apply_apply], rfl,
    @faceCentre_notMem_oneSkeleton puncturedSphere _ puncturedChartedSpace doubledTetrahedron
      (0 : Fin 2)⟩

/-- The vertices are deleted, not kept: `S³` minus four points is not compact, although `K ≅ S³`
is. An instance of `not_compactSpace`, which holds of every nonempty `M`. -/
theorem doubledTetrahedron_not_compactSpace : ¬CompactSpace puncturedSphere :=
  @not_compactSpace puncturedSphere _ puncturedChartedSpace nonempty_puncturedSphere
    doubledTetrahedron

/-- There is an ideal triangulation of a manifold with a point that is not compact: the vertices
of the complex are deleted, and the complex itself is compact. -/
theorem exists_nonempty_not_compactSpace :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IdealTetrahedralDecomposition M), Nonempty M ∧ ¬CompactSpace M :=
  ⟨puncturedSphere, inferInstance, puncturedChartedSpace, doubledTetrahedron,
    nonempty_puncturedSphere, doubledTetrahedron_not_compactSpace⟩

/-- There is an ideal triangulation with no tetrahedron, of the empty manifold. -/
theorem exists_n_eq_zero :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (T : IdealTetrahedralDecomposition M), T.n = 0 :=
  ⟨Empty, inferInstance, emptyChartedSpace, empty, rfl⟩

/-- Separation: `empty` has `n = 0` and no point; here two tetrahedra, four ideal vertices, a
nonempty `M`. -/
theorem doubledTetrahedron_separation :
    @n puncturedSphere _ puncturedChartedSpace doubledTetrahedron = 2 ∧
      doubleGluing.idealVertices.ncard = 4 ∧ Nonempty puncturedSphere :=
  ⟨rfl, doubleGluing_idealVertices_ncard, nonempty_puncturedSphere⟩

/-- Separation within two tetrahedra: the face pairing of the doubled tetrahedron has four ideal
vertices, the figure-eight face pairing (also `n = 2`, every face glued) has one, so the two
gluings are different complexes. -/
theorem doubledTetrahedron_idealVertices_ncard_ne_figureEight :
    (@gluing puncturedSphere _ puncturedChartedSpace doubledTetrahedron).idealVertices.ncard ≠
      TetrahedralGluing.figureEight.idealVertices.ncard := by
  change doubleGluing.idealVertices.ncard ≠ _
  rw [doubleGluing_idealVertices_ncard, TetrahedralGluing.figureEight_idealVertices_ncard]
  decide

/-- A model-specific fact about the 1-skeleton: every point of `M` on an edge of the doubled
tetrahedron lies on the equator `x₃ = 0` of `S³`, since the smallest barycentric coordinate of a
point on an edge is `0`. -/
theorem doubledTetrahedron_oneSkeleton_subset_equator (m : puncturedSphere)
    (hm : m ∈ @oneSkeleton puncturedSphere _ puncturedChartedSpace doubledTetrahedron) :
    ((m : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by
  obtain ⟨⟨t, x, hx⟩, hxm, k, l, hkl⟩ := hm
  obtain ⟨i, hk, hl⟩ : ∃ i : Fin 4, i ≠ k ∧ i ≠ l := by
    fin_cases k <;> fin_cases l <;> decide
  have hmin := minCoord_eq_zero hx i (hkl i hk hl)
  have hm : (m : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      kToSphere ((@homeo puncturedSphere _ puncturedChartedSpace doubledTetrahedron).symm m).1 := by
    conv_lhs => rw [← (@homeo puncturedSphere _ puncturedChartedSpace
      doubledTetrahedron).apply_symm_apply m]
    rfl
  rw [hm, ← hxm]
  change (‖lift t x‖⁻¹ • lift t x) 3 = 0
  simp [lift, hmin]

/-- The north pole of `S³`, the image of the barycentre of the first tetrahedron, is off the
1-skeleton of the doubled tetrahedron (its coordinate `x₃` is `1`, not `0`). -/
theorem doubledTetrahedron_homeo_barycentre_notMem_oneSkeleton :
    @homeo puncturedSphere _ puncturedChartedSpace doubledTetrahedron barycentrePoint ∉
      @oneSkeleton puncturedSphere _ puncturedChartedSpace doubledTetrahedron := by
  intro h
  have h3 := doubledTetrahedron_oneSkeleton_subset_equator _ h
  rw [doubledTetrahedron_homeo_barycentre] at h3
  simp at h3

end IdealTetrahedralDecomposition

namespace IrreducibleAgreement

open Metric

/-- The radial projection of a nonzero vector of `ℝ³` to the unit sphere. -/
def sphereProj : C({x : EuclideanSpace ℝ (Fin 3) | x ≠ 0},
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun x := ⟨‖x.1‖⁻¹ • x.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 x.2)]⟩
  continuous_toFun := by
    have h : Continuous fun x : {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0} => ‖x.1‖⁻¹ :=
      (continuous_norm.comp continuous_subtype_val).inv₀ fun x => norm_ne_zero_iff.2 x.2
    exact (h.smul continuous_subtype_val).subtype_mk _

/-- The cone `x ↦ ‖x‖ • φ (x / ‖x‖)` of a map `φ` of the unit sphere of `ℝ³` (Alexander's
trick), `0` at the origin. -/
def radialExtension (φ : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  if h : x = 0 then 0 else ‖x‖ • (φ (sphereProj ⟨x, h⟩) : EuclideanSpace ℝ (Fin 3))

variable (φ : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

/-- The cone preserves norms. -/
lemma norm_radialExtension (x : EuclideanSpace ℝ (Fin 3)) : ‖radialExtension φ x‖ = ‖x‖ := by
  unfold radialExtension
  split_ifs with h
  · simp [h]
  · rw [norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]

/-- On the unit sphere the cone is `φ`. -/
lemma radialExtension_of_norm_eq_one {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) :
    radialExtension φ x = φ ⟨x, mem_sphere_zero_iff_norm.2 hx⟩ := by
  have h : x ≠ 0 := norm_ne_zero_iff.1 (by rw [hx]; exact one_ne_zero)
  have hp : sphereProj ⟨x, h⟩ = ⟨x, mem_sphere_zero_iff_norm.2 hx⟩ :=
    Subtype.ext (by change ‖x‖⁻¹ • x = x; rw [hx, inv_one, one_smul])
  unfold radialExtension
  rw [dif_neg h, hp]
  simp only [hx, one_smul]

/-- The cone is continuous (at the origin because it preserves norms). -/
lemma continuous_radialExtension : Continuous (radialExtension φ) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  by_cases h₀ : x₀ = 0
  · subst h₀
    have h0 : radialExtension φ 0 = 0 := by simp [radialExtension]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_radialExtension]
    simpa using (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin 3)))
  · have hU : ContinuousOn (radialExtension φ) {x | x ≠ 0} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : {x : EuclideanSpace ℝ (Fin 3) | x ≠ 0}.domRestrict (radialExtension φ) = fun x =>
          ‖x.1‖ • (φ (sphereProj x) : EuclideanSpace ℝ (Fin 3)) := by
        funext x
        change radialExtension φ x.1 = _
        rw [radialExtension, dif_neg x.2]
      rw [this]
      exact (continuous_norm.comp continuous_subtype_val).smul
        (continuous_subtype_val.comp (φ.continuous.comp sphereProj.continuous))
    exact hU.continuousAt (isOpen_ne.mem_nhds h₀)

/-- The cone of an injective map is injective. -/
lemma radialExtension_injective (hφ : Function.Injective φ) :
    Function.Injective (radialExtension φ) := by
  intro x y hxy
  have hn : ‖x‖ = ‖y‖ := by rw [← norm_radialExtension φ x, hxy, norm_radialExtension]
  by_cases hx : x = 0
  · rw [hx, norm_zero, eq_comm, norm_eq_zero] at hn
    rw [hx, hn]
  have hy : y ≠ 0 := fun hy => hx (norm_eq_zero.1 (by rw [hn, hy, norm_zero]))
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  unfold radialExtension at hxy
  rw [dif_neg hx, dif_neg hy, ← hn] at hxy
  have h1 := congrArg Subtype.val (hφ (Subtype.ext (smul_right_injective _ hx' hxy)))
  have h2 : ‖x‖⁻¹ • x = ‖x‖⁻¹ • y := by
    have h1' : ‖x‖⁻¹ • x = ‖y‖⁻¹ • y := h1
    rwa [← hn] at h1'
  exact smul_right_injective _ (inv_ne_zero hx') h2

/-- Alexander's trick: the cone of a map of the unit sphere of `ℝ³` to itself, as a map of the
closed unit ball to itself. -/
def coneMap : C(closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun x := ⟨radialExtension φ x, by
    rw [mem_closedBall_zero_iff, norm_radialExtension]; exact mem_closedBall_zero_iff.1 x.2⟩
  continuous_toFun :=
    ((continuous_radialExtension φ).comp continuous_subtype_val).subtype_mk _

/-- The cone of an injective map of the sphere is an embedding of the ball (compact to
Hausdorff). -/
lemma isEmbedding_coneMap (hφ : Function.Injective φ) : IsEmbedding (coneMap φ) := by
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  refine ((coneMap φ).continuous.isClosedEmbedding fun x y h => ?_).isEmbedding
  exact Subtype.ext (radialExtension_injective φ hφ (congrArg Subtype.val h))

/-- The cone restricts to `φ` on the boundary sphere of the ball. -/
lemma coneMap_inclusion (z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    coneMap φ (inclusion sphere_subset_closedBall z) =
      inclusion sphere_subset_closedBall (φ z) :=
  Subtype.ext (by
    change radialExtension φ z.1 = (φ z).1
    rw [radialExtension_of_norm_eq_one φ (norm_eq_of_mem_sphere z)])

/-- `IsIrreducibleThreeManifold M` formalises the source's notion of an irreducible 3-manifold,
read on subsets: every (bicollared) embedded 2-sphere `S ⊆ M` is the boundary sphere
`B(∂D³)` of an embedded closed 3-ball `B : D³ → M`. The library's definition asks more, that the
ball restrict to the given parametrisation `e` of `S`; the two agree by Alexander's trick (the
cone over `B⁻¹ ∘ e` re-parametrises the ball). The bicollar is a topological stand-in for the
source's smooth spheres.

Catalogue: qt-def-irreducible-3-manifold. -/
theorem isIrreducibleThreeManifold_iff_bounds_ball (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] :
    IsIrreducibleThreeManifold M ↔
      ∀ S : Set M, (∃ e : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, M), IsEmbedding e ∧
          range e = S ∧ ∃ C : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Icc (-1 : ℝ) 1, M),
            IsEmbedding C ∧ ∀ x, C (x, ⟨0, by norm_num, by norm_num⟩) = e x) →
        ∃ B : C(closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, M), IsEmbedding B ∧
          B '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = S := by
  constructor
  · rintro h S ⟨e, he, rfl, hC⟩
    obtain ⟨B, hB, hBe⟩ := h e he hC
    refine ⟨B, hB, Set.ext fun y => ⟨?_, ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩, (hBe _).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨inclusion sphere_subset_closedBall z, norm_eq_of_mem_sphere z, hBe z⟩
  · intro h e he hC
    obtain ⟨B, hB, hBS⟩ := h (range e) ⟨e, he, rfl, hC⟩
    have hmem : ∀ z, ∃ x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 ∧ B x = e z := fun z => by
      obtain ⟨x, hx, hxe⟩ : e z ∈ B '' _ := hBS ▸ mem_range_self z
      exact ⟨x, hx, hxe⟩
    choose x hx hxe using hmem
    have hι : IsEmbedding fun z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        B (inclusion sphere_subset_closedBall z) :=
      hB.comp (IsEmbedding.inclusion sphere_subset_closedBall)
    let φ₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      fun z => ⟨(x z).1, mem_sphere_zero_iff_norm.2 (hx z)⟩
    have hφe : (fun z => B (inclusion sphere_subset_closedBall z)) ∘ φ₀ = e :=
      funext fun z => hxe z
    let φ : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      ⟨φ₀, hι.continuous_iff.2 (hφe ▸ e.continuous)⟩
    have hφi : Function.Injective φ := fun a b hab => by
      have h := congrArg Subtype.val hab
      have hab' : x a = x b := Subtype.ext h
      exact he.injective (by rw [← hxe a, ← hxe b, hab'])
    refine ⟨B.comp (coneMap φ), hB.comp (isEmbedding_coneMap φ hφi), fun z => ?_⟩
    rw [ContinuousMap.comp_apply, coneMap_inclusion]
    exact hxe z

end IrreducibleAgreement

