/-
Tests of the notions of normal surfaces embedded in a triangulated 3-manifold.
-/
import Canon.Lemmas.Checks.NormalSurface.AlmostNormal
import Canon.Lemmas.NormalEfficiency.Coordinates
import Canon.Lemmas.NormalEfficiency.CuspVertices
import Canon.Lemmas.NormalEfficiency.DoubledIsotopy
import Canon.Lemmas.NormalEfficiency.LevelSurface
import Canon.Lemmas.NormalEfficiency.TruncatedIsotopy
import Canon.Lemmas.NormalSurface.Gluing.CoordinateEquations
import Canon.Lemmas.ThreeDIndex.CuspLinkSurface
import Canon.ThreeDIndex.NormalSurface.Embedded
import Canon.ThreeDIndex.NormalSurface.Sanity

/-!
# Tests: embedded normal surfaces

* Finitely many levels near the ideal vertices are a normal surface, with one triangle for each
  level at each corner.  They link a vertex only if they are one level at one vertex.
* The boundary of `M`, `M` itself and a sphere inside a tetrahedron are not normal surfaces, and
  neither are surfaces with an octagon or a tubed piece.
* A normal surface links a vertex exactly when it is connected and has no quadrilaterals.  A surface
  whose vector has a vertex link as a proper summand is not connected.
* Every normal surface has exactly one vector, and every vector occurs.  The vector gives the
  numbers of points on the edges.
* Normal isotopy is an equivalence relation.  Parallel triangles are normally isotopic, but the
  links of two vertices are not, even if an isotopy carries one to the other.  In an oriented ideal
  triangulation normal surfaces are isotopic exactly when their vectors are equal.
* Normal surfaces, their coordinates, the vertex links and normal isotopy agree with those of the
  space that is glued from the whole tetrahedra.
-/

namespace ComparisonTheorems.NormalEfficiency.EmbeddedSanity

open Set TuraevViro _root_.NormalSurface

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {L : T.Cusp → Finset ℝ}
  {S : Set M}

/-- The empty set is a normal surface. -/
theorem isNormalSurface_empty : IsNormalSurface T ∅ := by
  refine ⟨⟨inferInstance, inferInstance, inferInstance, fun x => x.2.elim⟩, fun t => ?_⟩
  have h : tetrahedronPart T t ∅ = ∅ := eq_empty_of_forall_notMem fun _ hx => hx.2
  rw [h]
  exact ⟨⟨∅, by simp⟩, fun x hx => hx.elim⟩

/-- Finitely many levels near the ideal vertices form a normal surface. -/
theorem isNormalSurface_levelSurface (hL : ∀ h, ∀ s ∈ L h, 1 / 2 < s ∧ s < 2 / 3) :
    IsNormalSurface T (levelSurface T L) :=
  ⟨isClosedManifold_levelSurface hL, fun t => ⟨isNormalPieces_levelSurface hL t,
    fun _ hx a _ => lt_of_mem_levelSurface hL hx a⟩⟩

/-- Every level near an ideal vertex contributes one triangle at each corner there. -/
theorem hasCoordinates_levelSurface (hL : ∀ h, ∀ s ∈ L h, 1 / 2 < s ∧ s < 2 / 3) :
    HasCoordinates T (levelSurface T L) (levelVector L) := by
  refine ⟨isNormalSurface_levelSurface hL, fun t => ?_⟩
  let e (a : Fin 4) : Fin ((levelVector L).tri t a) ≃ L (T.cuspAt t a) :=
    (L (T.cuspAt t a)).equivFin.symm
  refine ⟨Sum.elim (fun p => {x | (x : Fin 4 → ℝ) p.1 = e p.1 p.2}) fun p => p.2.elim0,
    fun a i => ?_, fun j i => i.elim0, ?_, ?_⟩
  · have := hL _ _ (e a i).2
    exact isDiscSeparating_coord_eq a (by linarith) (by linarith)
  · rintro (⟨a, i⟩ | ⟨j, i⟩) (⟨b, k⟩ | ⟨l, k⟩) hne
    · refine disjoint_levels (hL _ _ (e a i).2).1 (hL _ _ (e b k).2).1 fun h => hne ?_
      obtain rfl : a = b := congrArg Prod.fst h
      obtain rfl : i = k := (e a).injective (Subtype.ext (congrArg Prod.snd h))
      rfl
    all_goals first | exact i.elim0 | exact k.elim0
  · rw [tetrahedronPart_levelSurface_eq hL]
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨⟨a, s⟩, hx⟩
      exact ⟨.inl ⟨a, (e a).symm s⟩, by simpa using hx⟩
    · rintro ⟨⟨a, i⟩ | ⟨j, i⟩, hx⟩
      · exact ⟨⟨a, e a i⟩, hx⟩
      · exact i.elim0

/-- Levels near the ideal vertices are vertex-linking only if they are one level at one vertex. -/
theorem isVertexLinking_levelSurface_iff (hL : ∀ h, ∀ s ∈ L h, 1 / 2 < s ∧ s < 2 / 3) :
    IsVertexLinking T (levelSurface T L) ↔ ∃ h, (L h).card = 1 ∧ ∀ k ≠ h, L k = ∅ := by
  rw [(hasCoordinates_levelSurface hL).isVertexLinking_iff]
  refine exists_congr fun h => ⟨fun hh => ⟨?_, fun k hk => ?_⟩,
    fun ⟨h1, h0⟩ => ⟨fun t a => ?_, fun _ _ => rfl⟩⟩
  · obtain ⟨⟨t, a⟩, rfl⟩ := Quot.exists_rep h
    exact (hh.1 t a).trans (if_pos rfl)
  · obtain ⟨⟨t, a⟩, rfl⟩ := Quot.exists_rep k
    exact Finset.card_eq_zero.1 ((hh.1 t a).trans (if_neg hk))
  · split_ifs with ha
    · rw [levelVector_tri, ha, h1]
    · rw [levelVector_tri, h0 _ ha, Finset.card_empty]

/-- The frontier of a small neighbourhood of an ideal vertex is vertex-linking. -/
theorem isVertexLinking_frontier (h : T.Cusp) {s : ℝ} (h1 : 1 / 2 < s) (h2 : s < 2 / 3) :
    IsVertexLinking T (frontier (heightSet T fun k r => k = h ∧ s < r)) := by
  classical
  have e : (heightSet T fun k r => k = h ∧ r = s) =
      levelSurface T fun k => if k = h then {s} else ∅ := by
    refine congrArg (heightSet T) (funext₂ fun k r => propext ?_)
    by_cases hk : k = h <;> simp [hk]
  rw [frontier_heightSet h h1 h2, e, isVertexLinking_levelSurface_iff]
  · exact ⟨h, by simp, fun k hk => if_neg hk⟩
  · intro k r hr
    split_ifs at hr
    · rw [Finset.mem_singleton.1 hr]
      exact ⟨h1, h2⟩
    · simp at hr

/-- The boundary of `M` is made of normal triangles, but it is not a normal surface. -/
theorem not_isNormalSurface_truncationSurface {t : T.Tet} {a : Fin 4} (ha : T.ideal t a) :
    ¬IsNormalSurface T T.truncationSurface := fun h => by
  obtain ⟨x, hx, hxa⟩ := exists_truncation_point (T.ideal t) a
  exact ((h.2 t).2 ⟨x, hx.1⟩ ⟨hx, t, a, ⟨x, hx⟩, ha, hxa, rfl⟩ a ha).ne hxa

/-- The whole of `M` is not a normal surface. -/
theorem not_isNormalSurface_univ [Nonempty T.Tet] : ¬IsNormalSurface T univ := fun h => by
  obtain ⟨t⟩ := ‹Nonempty T.Tet›
  by_cases h0 : T.ideal t 0
  · obtain ⟨x, hx, hx0⟩ := exists_truncation_point (T.ideal t) 0
    exact ((h.2 t).2 ⟨x, hx.1⟩ ⟨hx, mem_univ _⟩ 0 h0).ne hx0
  · obtain ⟨F, -, -, hF, hU⟩ := (h.2 t).1
    have hmem : cornerPoint 0 ∈ tetrahedronPart T t univ := by
      refine ⟨⟨(cornerPoint 0).2, fun a ha => ?_⟩, mem_univ _⟩
      have ha0 : a ≠ 0 := fun e => h0 (e ▸ ha)
      rw [cornerPoint_apply, Pi.single_eq_of_ne ha0]
      norm_num
    rw [← hU] at hmem
    obtain ⟨D, hD, hmem⟩ := hmem
    exact (hF D hD).cornerPoint_notMem 0 hmem

/-- An almost normal surface, which has an octagon or a tubed piece in a tetrahedron, is not a
normal surface. -/
theorem not_isNormalSurface_almostNormal {t : T.Tet} {A B : Set (stdSimplex ℝ (Fin 4))}
    (hA : IsOctagon A ∨ IsTubedPiece A) (h : tetrahedronPart T t S = A ∪ B) :
    ¬IsNormalSurface T S := fun hS =>
  TetrahedralGluing.Checks.not_isNormalPieces_union hA (h ▸ (hS.2 t).1)

/-- A connected piece of a normal surface in a tetrahedron does not meet an edge twice. -/
theorem subsingleton_inter_edgeOf (hS : IsNormalSurface T S) {t : T.Tet}
    {D : Set (stdSimplex ℝ (Fin 4))} (hD : IsPreconnected D) (h : D ⊆ tetrahedronPart T t S)
    {a b : Fin 4} (hab : a ≠ b) : (D ∩ edgeOf a b).Subsingleton :=
  by_contra fun h2 => NormalSurfaces.not_subset_of_isNormalPieces (hS.2 t).1 hD hab h2 h

/-- A surface inside a tetrahedron, such as a small sphere, is not a normal surface. -/
theorem not_isNormalSurface_inside {t : T.Tet} (hne : (tetrahedronPart T t S).Nonempty)
    (h : ∀ x ∈ tetrahedronPart T t S, ∀ a, (x : Fin 4 → ℝ) a ≠ 0) : ¬IsNormalSurface T S :=
  fun hS => by
  obtain ⟨F, -, -, hF, hU⟩ := (hS.2 t).1
  obtain ⟨x, hx⟩ := hne
  rw [← hU] at hx h
  obtain ⟨D, hD, -⟩ := hx
  obtain ⟨φ, c, hφ, hc, ⟨i, hi⟩, ⟨j, hj⟩, rfl⟩ := hF D hD
  have hij : i ≠ j := fun e => (e ▸ hi).not_gt hj
  obtain ⟨y, hy, hya⟩ := (zero_inter_edgeOf_nonempty_iff hc hij).2 (mul_neg_of_neg_of_pos hi hj)
  obtain ⟨a, hai, haj⟩ := (by decide : ∀ i j : Fin 4, ∃ a, a ≠ i ∧ a ≠ j) i j
  exact h (φ y) ⟨_, hD, y, hy, rfl⟩ a ((hφ y a).2 (hya a hai haj))

/-- The normal surfaces in `M` are those of the space glued from the whole tetrahedra that stay off
the truncation triangles. -/
theorem isNormalSurface_iff_image {g : TetrahedralGluing T.Tet} (hg : T.HasSamePairings g) :
    IsNormalSurface T S ↔
      g.IsNormalSurface (inclusion hg '' S) ∧ Disjoint S T.truncationSurface := by
  have hpart : ∀ t, g.tetrahedronPart t (inclusion hg '' S) = tetrahedronPart T t S := fun t =>
    tetrahedronPart_image_inclusion hg t S
  refine ⟨fun h => ⟨fun t => hpart t ▸ (h.2 t).1, ?_⟩,
    fun ⟨h, hd⟩ => ⟨?_, fun t => ⟨hpart t ▸ h t, ?_⟩⟩⟩
  · refine disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨t, a, x, ha, hx, rfl⟩ := hm'
    exact ((h.2 t).2 ⟨x, x.2.1⟩ ⟨x.2, hm⟩ a ha).ne hx
  · exact (TetrahedralGluing.Checks.isClosedManifold_of_isNormalSurface h).of_homeomorph
      ((isClosedEmbedding_inclusion hg).isEmbedding.homeomorphImage S).symm
  · rintro x ⟨hx, hm⟩ a ha
    exact lt_of_le_of_ne (hx.2 a ha) fun e => disjoint_left.1 hd hm ⟨t, a, ⟨x, hx⟩, ha, e, rfl⟩

/-- A normal surface is vertex-linking exactly when it is the link of a vertex in the space glued
from the whole tetrahedra. -/
theorem isVertexLinking_iff_image {g : TetrahedralGluing T.Tet} (hg : T.HasSamePairings g) :
    IsVertexLinking T S ↔
      IsNormalSurface T S ∧ ∃ v, g.IsVertexLink v (inclusion hg '' S) := by
  have hpart : ∀ t, g.tetrahedronPart t (inclusion hg '' S) = tetrahedronPart T t S := fun t =>
    tetrahedronPart_image_inclusion hg t S
  refine and_congr_right fun _ => ⟨fun ⟨h, hS⟩ => ?_, fun ⟨v, ⟨t, a, hv⟩, hS⟩ => ?_⟩
  · obtain ⟨t, a, rfl⟩ : ∃ t a, T.cuspAt t a = h := by
      obtain ⟨x, rfl⟩ := Quot.exists_rep h
      exact ⟨x.1, x.2, rfl⟩
    refine ⟨g.vertex t a, ⟨t, a, rfl⟩, fun s => ?_⟩
    simpa only [ne_eq, vertex_eq_vertex_iff hg, hpart] using hS s
  · refine ⟨T.cuspAt t a, fun s => ?_⟩
    subst hv
    simpa only [ne_eq, vertex_eq_vertex_iff hg, hpart] using hS s

/-- A subset of `M` is a normal surface exactly when it has one vector of normal coordinates. -/
theorem isNormalSurface_iff_existsUnique :
    IsNormalSurface T S ↔ ∃! N, HasCoordinates T S N :=
  ⟨fun h => h.exists_hasCoordinates.imp fun _ hN => ⟨hN, fun _ hN' => hN'.unique hN⟩,
    fun ⟨_, hN, _⟩ => hN.1⟩

/-- Every vector is that of a normal surface, which may have quadrilaterals. -/
theorem exists_hasCoordinates (N : T.NormalSurface) : ∃ S, HasCoordinates T S N :=
  NormalEfficiency.exists_hasCoordinates N

/-- The normal coordinates of a surface are those in the space glued from the whole tetrahedra. -/
theorem hasCoordinates_iff_image {g : TetrahedralGluing T.Tet} (hg : T.HasSamePairings g)
    (N : T.NormalSurface) : HasCoordinates T S N ↔
      IsNormalSurface T S ∧ g.HasPieceCoordinates (inclusion hg '' S) N.pieceCoordinates :=
  hasCoordinates_iff hg

/-- A normal surface meets each edge of a tetrahedron as often as its vector says. -/
theorem encard_edge {N : T.NormalSurface} (h : HasCoordinates T S N) (t : T.Tet) (s : TetEdge) :
    {x ∈ tetrahedronPart T t S | ∀ i ∉ s.1, (x : Fin 4 → ℝ) i = 0}.encard = N.weightAt t s := by
  obtain ⟨g, hg⟩ := T.exists_tetrahedralGluing
  have hx := ((hasCoordinates_iff hg).1 h).2
  obtain ⟨s, hs⟩ := s
  obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.1 hs
  obtain ⟨a, hab, hac⟩ : ∃ a : Fin 4, a ≠ b ∧ a ≠ c :=
    (by decide : ∀ b c : Fin 4, ∃ a, a ≠ b ∧ a ≠ c) b c
  have e : ∀ b, a ≠ b → TetrahedralGluing.arcSum N.pieceCoordinates (t, a) b =
      GluedTetrahedra.faceArcs N.tri N.quad t a b := fun b hb => by
    rw [GluedTetrahedra.NormalSurface.arcSum_eq_faceArcs _ N.pieceCoordinates_octagon t hb]
    simp only [N.pieceCoordinates_tri, N.pieceCoordinates_quad]
  rw [N.weightAt_eq_faceArcs t ⟨{b, c}, hs⟩ a (by simp [hab, hac]), Finset.sum_pair hbc, ← e b hab,
    ← e c hac, ← g.encard_tetrahedronPart_inter_edgeOf hx t hab hac hbc,
    tetrahedronPart_image_inclusion]
  refine congrArg Set.encard (Set.ext fun x => and_congr_right fun _ => ?_)
  simp [edgeOf]

/-- A normal surface is vertex-linking exactly when its vector is that of a vertex link. -/
theorem isVertexLinking_iff_vector {N : T.NormalSurface} (h : HasCoordinates T S N) :
    IsVertexLinking T S ↔ ∃ c, N.IsVertexLink c :=
  h.isVertexLinking_iff

/-- A normal surface links a vertex exactly when it is connected and has no quadrilaterals. -/
theorem isVertexLinking_iff_isConnected {N : T.NormalSurface} (h : HasCoordinates T S N) :
    IsVertexLinking T S ↔ IsConnected S ∧ ∀ t j, N.quad t j = 0 := by
  rw [h.isVertexLinking_iff, isConnected_iff_connectedSpace, h.connectedSpace_iff]
  refine ⟨fun ⟨c, hc⟩ => ⟨hc.isConnected, hc.2⟩, fun ⟨hc, hq⟩ => ?_⟩
  let w : T.Cusp → ℕ := Quot.lift (fun x => N.tri x.1 x.2) fun x y ⟨f, hx, hc, hy⟩ => by
    have := N.matching f x.2 hc
    simp only [GluedTetrahedra.faceArcs, hq, add_zero] at this
    rw [hx, hy, this]
  obtain ⟨⟨t, a | j, i⟩, hx⟩ := hc.1
  · refine ⟨T.cuspAt t a,
      GluedTetrahedra.NormalSurfaceSanity.isVertexLink_of_isConnected hc fun t' a' ha => ?_⟩
    have : N.tri t' a' = N.tri t a := congrArg w ha
    exact this ▸ (Nat.zero_le i).trans_lt hx
  · exact absurd (hq t j) (Nat.ne_of_gt ((Nat.zero_le i).trans_lt hx))

/-- If the vector of a normal surface is the sum of those of a vertex link and of another surface
that is not empty, then the surface is not connected. -/
theorem not_isConnected_of_add {F G : Set M} {N N₁ N₂ : T.NormalSurface}
    (h : HasCoordinates T S N) (h₁ : HasCoordinates T F N₁) (h₂ : HasCoordinates T G N₂)
    (hF : F.Nonempty) (hG : IsVertexLinking T G)
    (ht : ∀ t a, N.tri t a = N₁.tri t a + N₂.tri t a)
    (hq : ∀ t j, N.quad t j = N₁.quad t j + N₂.quad t j) : ¬IsConnected S := by
  rw [isConnected_iff_connectedSpace, h.connectedSpace_iff]
  obtain ⟨c, hc⟩ := h₂.isVertexLinking_iff.1 hG
  refine GluedTetrahedra.NormalSurfaceSanity.not_isConnected_add_link hc ?_ ht hq
  obtain ⟨p, hp⟩ := hF
  obtain ⟨⟨t, x, hx⟩, e⟩ := Quot.exists_rep (T.homeo.symm p)
  obtain ⟨D, -, -, -, hD⟩ := h₁.2 t
  have hmem : (⟨x, hx.1⟩ : stdSimplex ℝ (Fin 4)) ∈ tetrahedronPart T t F :=
    ⟨hx, mem_of_eq_of_mem ((congrArg T.homeo e).trans (T.homeo.apply_symm_apply p)) hp⟩
  rw [hD] at hmem
  obtain ⟨⟨a, i⟩ | ⟨j, i⟩, -⟩ := mem_iUnion.1 hmem
  · exact ⟨(t, .inl a, i), i.2⟩
  · exact ⟨(t, .inr j, i), i.2⟩

/-- Normal isotopy is reflexive. -/
theorem isNormallyIsotopic_refl : IsNormallyIsotopic T S S :=
  ⟨fun _ => .refl M, continuous_snd, fun _ => rfl, image_id S, fun _ _ _ => image_id _⟩

variable {S' S'' : Set M}

/-- Normal isotopy is symmetric. -/
theorem isNormallyIsotopic_symm (h : IsNormallyIsotopic T S S') : IsNormallyIsotopic T S' S := by
  obtain ⟨H, hc, h0, rfl, hs⟩ := h
  have himage : ∀ s (A : Set M), (H 1).symm.trans (H s) '' (H 1 '' A) = H s '' A := fun s A => by
    rw [image_image]
    exact image_congr fun p _ => congrArg (H s) ((H 1).symm_apply_apply p)
  refine ⟨fun s => (H 1).symm.trans (H (unitInterval.symm s)), ?_, fun p => ?_, ?_, fun s t F => ?_⟩
  · exact hc.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      ((H 1).symm.continuous.comp continuous_snd))
  · show H (unitInterval.symm 0) ((H 1).symm p) = p
    rw [unitInterval.symm_zero, Homeomorph.apply_symm_apply]
  · rw [himage, unitInterval.symm_one, funext h0, image_id']
  · conv_lhs => rw [← hs 1 t F]
    rw [himage, hs]

/-- Normal isotopy is transitive. -/
theorem isNormallyIsotopic_trans (h : IsNormallyIsotopic T S S')
    (h' : IsNormallyIsotopic T S' S'') : IsNormallyIsotopic T S S'' := by
  obtain ⟨H, hc, h0, rfl, hs⟩ := h
  obtain ⟨K, kc, k0, rfl, ks⟩ := h'
  refine ⟨fun s => (H s).trans (K s), kc.comp (continuous_fst.prodMk hc), fun p => ?_,
    image_comp (K 1) (H 1) S, fun s t F => ?_⟩
  · show K 0 (H 0 p) = p
    rw [h0, k0]
  · exact (image_comp (K s) (H s) _).trans (by rw [hs, ks])

/-- Only the empty set is normally isotopic to the empty set. -/
theorem isNormallyIsotopic_empty_iff : IsNormallyIsotopic T ∅ S ↔ S = ∅ := by
  refine ⟨fun ⟨H, _, _, h, _⟩ => by rw [← h, image_empty], ?_⟩
  rintro rfl
  exact isNormallyIsotopic_refl

/-- In an oriented ideal triangulation two normal surfaces are normally isotopic exactly when their
vectors are equal. -/
theorem isNormallyIsotopic_iff_eq (hT : T.IsOrientedIdeal) {N N' : T.NormalSurface}
    (h : HasCoordinates T S N) (h' : HasCoordinates T S' N') :
    IsNormallyIsotopic T S S' ↔ N = N' :=
  h.isNormallyIsotopic_iff hT h'

/-- Levels near the ideal vertices are normally isotopic exactly when there are equally many of them
at each vertex. -/
theorem isNormallyIsotopic_levelSurface_iff (hT : T.IsOrientedIdeal) {L' : T.Cusp → Finset ℝ}
    (hL : ∀ h, ∀ s ∈ L h, 1 / 2 < s ∧ s < 2 / 3) (hL' : ∀ h, ∀ s ∈ L' h, 1 / 2 < s ∧ s < 2 / 3) :
    IsNormallyIsotopic T (levelSurface T L) (levelSurface T L') ↔
      ∀ h, (L h).card = (L' h).card := by
  rw [isNormallyIsotopic_iff_eq hT (hasCoordinates_levelSurface hL)
    (hasCoordinates_levelSurface hL')]
  refine ⟨fun e h => ?_, fun e => ?_⟩
  · obtain ⟨⟨t, a⟩, rfl⟩ := Quot.exists_rep h
    exact congrFun₂ (congrArg (·.tri) e) t a
  · exact GluedTetrahedra.NormalSurface.ext (funext₂ fun t a => e _) rfl

/-- Two normal surfaces in `M` are normally isotopic exactly when they are so in the space glued
from the whole tetrahedra. -/
theorem isNormallyIsotopic_iff_image (hT : T.IsOrientedIdeal) {g : TetrahedralGluing T.Tet}
    (hg : T.HasSamePairings g) (hS : IsNormalSurface T S) (hS' : IsNormalSurface T S') :
    IsNormallyIsotopic T S S' ↔ g.IsNormallyIsotopic (inclusion hg '' S) (inclusion hg '' S') := by
  obtain ⟨N, h⟩ := hS.exists_hasCoordinates
  obtain ⟨N', h'⟩ := hS'.exists_hasCoordinates
  have k := ((hasCoordinates_iff hg).1 h).2
  have k' := ((hasCoordinates_iff hg).1 h').2
  rw [isNormallyIsotopic_iff_eq hT h h']
  refine ⟨?_, fun ⟨H, _, _, hH, hF⟩ => eq_of_weightAt_eq fun t s => ?_⟩
  · rintro rfl
    exact k.isNormallyIsotopic k'
  · have hrev := hasNoReversedEdge_of_not_hasReversedEdge hg hT.not_hasReversedEdge
    refine Nat.cast_injective (R := ℕ∞) ?_
    rw [← encard_inter_simplexSet_eq_weightAt hrev k, ← encard_inter_simplexSet_eq_weightAt hrev k',
      ← hH]
    conv_rhs => rw [← hF 1 t s.1, ← image_inter (H 1).injective, (H 1).injective.injOn.encard_image]

/-! ### The double of a tetrahedron -/

/-- In the double of a tetrahedron the points halfway between two opposite edges form a normal
surface of two quadrilaterals.  Their type `j` is that of the edge `{0, j + 1}`. -/
theorem hasCoordinates_halfway (j : Fin 3) :
    HasCoordinates (Published3.doubledTetrahedron fun _ => False)
      (doubleSet {x | (x : Fin 4 → ℝ) 0 + (x : Fin 4 → ℝ) j.succ = 1 / 2})
      { tri := fun _ _ => 0
        quad := fun _ k => if k = j then 1 else 0
        admissible := by simp +contextual
        matching := fun _ _ _ => rfl } := by
  have hZ := isDiscSeparating_halfway j
  have hP : IsNormalPieces {x | (x : Fin 4 → ℝ) 0 + (x : Fin 4 → ℝ) j.succ = 1 / 2} :=
    ⟨{_}, finite_singleton _, pairwiseDisjoint_singleton _ _, fun D hD => hD ▸ hZ.isNormalDisc
      ⟨0, by simp⟩ ((by decide : ∀ j : Fin 3, {0, j.succ} ≠ Finset.univ) j), sUnion_singleton _⟩
  have hk : ∀ k, Fin (if k = j then 1 else 0) → k = j := fun k i =>
    by_contra fun h => (i.cast (if_neg h)).elim0
  have hone : Subsingleton (Fin (if j = j then 1 else 0)) := by
    rw [if_pos rfl]
    infer_instance
  refine ⟨⟨isClosedManifold_doubleSet hP, fun t =>
    ⟨(tetrahedronPart_doubleSet _ t).symm ▸ hP, fun _ _ _ h => h.elim⟩⟩, fun t =>
      ⟨fun _ => {x | (x : Fin 4 → ℝ) 0 + (x : Fin 4 → ℝ) j.succ = 1 / 2}, fun a i => i.elim0,
        fun k i => ?_, ?_, (tetrahedronPart_doubleSet _ t).trans ?_⟩⟩
  · obtain rfl := hk k i
    exact hZ
  · rintro (⟨a, i⟩ | ⟨k, i⟩) (⟨b, i'⟩ | ⟨l, i'⟩) hne
    · exact i.elim0
    · exact i.elim0
    · exact i'.elim0
    · obtain rfl := hk k i
      obtain rfl := hk l i'
      exact (hne (by rw [hone.elim i i'])).elim
  · have : Nonempty ((Σ _ : Fin 4, Fin 0) ⊕ (Σ k, Fin (if k = j then 1 else 0))) :=
      ⟨.inr ⟨j, Fin.cast (if_pos rfl).symm 0⟩⟩
    exact (iUnion_const _).symm

/-- This surface of two quadrilaterals links no vertex. -/
theorem not_isVertexLinking_halfway (j : Fin 3) :
    ¬IsVertexLinking (Published3.doubledTetrahedron fun _ => False)
      (doubleSet {x | (x : Fin 4 → ℝ) 0 + (x : Fin 4 → ℝ) j.succ = 1 / 2}) := fun h => by
  simpa using ((isVertexLinking_iff_isConnected (hasCoordinates_halfway j)).1 h).2 false j

/-- Parallel triangles at one vertex are normally isotopic. -/
theorem isNormallyIsotopic_parallel {r r' : ℝ} (hr : r ∈ Ioo 0 1) (hr' : r' ∈ Ioo 0 1) :
    IsNormallyIsotopic (Published3.doubledTetrahedron fun _ => False)
      (doubleSet {x | (x : Fin 4 → ℝ) 0 = r}) (doubleSet {x | (x : Fin 4 → ℝ) 0 = r'}) := by
  obtain ⟨h, hc, h0, hz, h1⟩ := exists_stretch hr hr'
  obtain ⟨H, Hc, hH⟩ := exists_isotopy_double h hc fun s x => exists_congr fun a => hz s x a
  refine ⟨H, Hc, fun p => ?_, ?_, fun s t F => Set.ext fun p => ⟨?_, ?_⟩⟩
  · obtain ⟨t, x, rfl⟩ := exists_doublePoint p
    rw [hH, h0]
  · refine (image_preimage_eq (doubleSet {x | (x : Fin 4 → ℝ) 0 = r'}) (H 1).surjective).symm ▸
      congrArg (H 1 '' ·) (Set.ext fun p => ?_)
    obtain ⟨t, x, rfl⟩ := exists_doublePoint p
    rw [mem_preimage, hH]
    exact (h1 x).symm
  · rintro ⟨_, ⟨x, ⟨_, rfl⟩, hF⟩, rfl⟩
    exact ⟨h s x, ⟨⟨(h s x).2, fun _ h => h.elim⟩, (hH s t x).symm⟩,
      fun i hi => (hz s x i).2 (hF i hi)⟩
  · rintro ⟨x, ⟨_, rfl⟩, hF⟩
    obtain ⟨x, rfl⟩ := (h s).surjective x
    exact ⟨doublePoint t x, ⟨x, ⟨⟨x.2, fun _ h => h.elim⟩, rfl⟩,
      fun i hi => (hz s x i).1 (hF i hi)⟩, hH s t x⟩

/-- The links of two vertices are not normally isotopic, although the 3-sphere can be turned so that
one is carried to the other. -/
theorem not_isNormallyIsotopic_links {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ¬IsNormallyIsotopic (Published3.doubledTetrahedron fun _ => False)
      (doubleSet {x | (x : Fin 4 → ℝ) 0 = r}) (doubleSet {x | (x : Fin 4 → ℝ) 1 = r}) := by
  rintro ⟨H, -, -, h, hs⟩
  let x := edgePoint 0 2 r hr.1.le hr.2.le
  have h1 : H 1 (doublePoint false x) ∈ doubleSet {x | (x : Fin 4 → ℝ) 1 = r} := by
    rw [← h]
    exact mem_image_of_mem _ (edgePoint_apply_left (by decide) r hr.1.le hr.2.le)
  have h2 : H 1 (doublePoint false x) ∈
      simplexSet (Published3.doubledTetrahedron fun _ => False) false {0, 2} :=
    (hs 1 false {0, 2}).subset (mem_image_of_mem _ ⟨x, ⟨⟨x.2, fun _ h => h.elim⟩, rfl⟩,
      fun i hi => edgePoint_mem 0 2 r hr.1.le hr.2.le i (fun e => hi (by simp [e]))
        fun e => hi (by simp [e])⟩)
  obtain ⟨y, ⟨_, hy⟩, h0⟩ := h2
  rw [← (hy : _ = H 1 _)] at h1
  exact hr.1.ne ((h0 1 (by simp)).symm.trans h1)

end ComparisonTheorems.NormalEfficiency.EmbeddedSanity
