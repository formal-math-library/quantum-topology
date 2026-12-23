import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.InadmissibleVertex
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.LiftWindow
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.RimWindow

/-!
# A vertex at the rim of a disc

The rim of a link over a disc is cut into three blocks and no pair joins two points of one block.
Then the strands of the first two blocks run straight through a window just inside the rim. A
planar matching realised there with a turn on the top line gives a pair inside a block, and the
matching of the nested middle turns over as many cups pairs the rim as the link does.

## Main results

* `Canon.Skein.BoxAlgebra.IsFlatOver.exists_rimRow`
* `Canon.Skein.BoxAlgebra.IsRimWindow.exists_support_eq`
-/

noncomputable section

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff

namespace Canon

/-- Replacing pieces of a connected set by connected pieces that hold their points of attachment
keeps it connected. -/
private lemma isPreconnected_replace {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]
    {A : Set X} {B B' : ι → Set X} (hA : IsClosed A) (hB : ∀ j, IsClosed (B j))
    (hd : Pairwise (Disjoint on B)) (hne : ∀ j, (B j).Nonempty)
    (hc : ∀ j, IsPreconnected (B' j)) (hAB : ∀ j, A ∩ B j ⊆ B' j)
    (h : IsPreconnected (A ∪ ⋃ j, B j)) : IsPreconnected (A ∪ ⋃ j, B' j) := by
  classical
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro t u ht hu hsub htu
  have hside : ∀ j, B' j ⊆ t ∨ B' j ⊆ u := fun j =>
    isPreconnected_iff_subset_of_disjoint_closed.1 (hc j) t u ht hu
      ((subset_iUnion B' j).trans subset_union_right |>.trans hsub)
      (subset_eq_empty (inter_subset_inter_left _
        ((subset_iUnion B' j).trans subset_union_right)) htu)
  have hout : ∀ {z}, z ∈ A ∪ ⋃ j, B' j → z ∈ t → z ∉ u := fun hz h1 h2 =>
    (htu.subset ⟨hz, h1, h2⟩ : _ ∈ (∅ : Set X))
  have hu' : ∀ {j}, ¬B' j ⊆ t → B' j ⊆ u := fun hj => (hside _).resolve_left hj
  set U := (A ∩ t) ∪ ⋃ j : {j // B' j ⊆ t}, B j.1 with hU
  set V := (A ∩ u) ∪ ⋃ j : {j // ¬B' j ⊆ t}, B j.1 with hV
  have hUV : (A ∪ ⋃ j, B j) ∩ (U ∩ V) = ∅ := by
    refine subset_empty_iff.1 ?_
    rintro z ⟨-, hzU, hzV⟩
    simp only [hU, hV, mem_union, mem_inter_iff, mem_iUnion, Subtype.exists] at hzU hzV
    rcases hzU with ⟨hzA, hzt⟩ | ⟨j, hj, hzj⟩ <;> rcases hzV with ⟨hzA', hzu⟩ | ⟨k, hk, hzk⟩
    · exact hout (.inl hzA) hzt hzu
    · exact hout (.inl hzA) hzt (hu' hk (hAB k ⟨hzA, hzk⟩))
    · exact hout (.inl hzA') (hj (hAB j ⟨hzA', hzj⟩)) hzu
    · exact (hd (fun e : j = k => hk (e ▸ hj))).notMem_of_mem_left hzj hzk
  have hcov : (A ∪ ⋃ j, B j) ⊆ U ∪ V := by
    rintro z (hz | hz)
    · exact (hsub (.inl hz)).imp (fun e => .inl ⟨hz, e⟩) fun e => .inl ⟨hz, e⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      by_cases hjt : B' j ⊆ t
      exacts [.inl (.inr (mem_iUnion.2 ⟨⟨j, hjt⟩, hj⟩)), .inr (.inr (mem_iUnion.2 ⟨⟨j, hjt⟩, hj⟩))]
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 h U V
    ((hA.inter ht).union (isClosed_iUnion_of_finite fun j => hB j.1))
    ((hA.inter hu).union (isClosed_iUnion_of_finite fun j => hB j.1)) hcov hUV with hK | hK
  · refine .inl ?_
    rintro z (hz | hz)
    · rcases hK (.inl hz) with hzt | hzB
      · exact hzt.2
      · obtain ⟨⟨j, hj⟩, hzj⟩ := mem_iUnion.1 hzB
        exact hj (hAB j ⟨hz, hzj⟩)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      by_contra hzt
      have hjt : ¬B' j ⊆ t := fun e => hzt (e hj)
      obtain ⟨b, hb⟩ := hne j
      rcases hK (.inr (mem_iUnion.2 ⟨j, hb⟩)) with hbA | hbB
      · exact hout (.inl hbA.1) hbA.2 (hu' hjt (hAB j ⟨hbA.1, hb⟩))
      · obtain ⟨⟨k, hk⟩, hbk⟩ := mem_iUnion.1 hbB
        exact (hd (fun e : k = j => hjt (e ▸ hk))).notMem_of_mem_left hbk hb
  · refine .inr ?_
    rintro z (hz | hz)
    · rcases hK (.inl hz) with hzu | hzB
      · exact hzu.2
      · obtain ⟨⟨j, hj⟩, hzj⟩ := mem_iUnion.1 hzB
        exact hu' hj (hAB j ⟨hz, hzj⟩)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hz
      by_contra hzu
      have hjt : B' j ⊆ t := (hside j).resolve_right fun e => hzu (e hj)
      obtain ⟨b, hb⟩ := hne j
      rcases hK (.inr (mem_iUnion.2 ⟨j, hb⟩)) with hbA | hbB
      · exact hout (.inl hbA.1) (hjt (hAB j ⟨hbA.1, hb⟩)) hbA.2
      · obtain ⟨⟨k, hk⟩, hbk⟩ := mem_iUnion.1 hbB
        exact (hd (fun e : k = j => hk (e ▸ hjt))).notMem_of_mem_left hbk hb

namespace PlanarMatching

open Sum

/-- Through `c` points the middle `2 * i` of `a + b` points turn back nested and the others pass
straight. -/
private theorem exists_middle_turns {a b c i : ℕ} (hi : c + 2 * i = a + b) (hia : i ≤ a)
    (hib : i ≤ b) :
    ∃ (F₀ : PlanarMatching (a + b) c) (T : PlanarMatching c (a + b)), ∀ k : Fin (a + b),
      (a ≤ k + i → (k : ℕ) < a + i → ∃ k' : Fin (a + b), (k' : ℕ) + k + 1 = 2 * a ∧
        (F₀.comp T).partner (inr k) = inr k') ∧
      (¬(a ≤ k + i ∧ (k : ℕ) < a + i) → (F₀.comp T).partner (inr k) = inl k) := by
  let g : Fin c ⊕ Fin (a + b) → Fin c ⊕ Fin (a + b) := Sum.elim
    (fun j => if h : (j : ℕ) < a - i then inr ⟨j, by omega⟩ else inr ⟨j + 2 * i, by omega⟩)
    fun k => if h : (k : ℕ) < a - i then inl ⟨k, by omega⟩
      else if h' : (k : ℕ) < a + i then inr ⟨2 * a - 1 - k, by omega⟩
      else inl ⟨k - 2 * i, by omega⟩
  have hinv : Involutive g := by
    rintro (j | k) <;> simp only [g, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;>
      simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;>
      first | omega | (simp [Fin.ext_iff] <;> omega)
  have hne : ∀ z, g z ≠ z := by
    rintro (j | k) <;> simp only [g, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;>
      (simp [Fin.ext_iff]; try omega)
  have hnc : Noncrossing g := by
    rintro (j | k) (j' | k') <;> simp only [g, Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;>
      simp only [boundaryPosition_inl, boundaryPosition_inr] <;> omega
  let T : PlanarMatching c (a + b) := ⟨g, hinv, hne, hnc⟩
  refine ⟨T.reflect, T, fun k => ⟨fun h1 h2 => ?_, fun hk => ?_⟩⟩
  · have hT : T.partner (inr k) = inr ⟨2 * a - 1 - k, by omega⟩ := by
      show g (inr k) = _
      simp only [g, Sum.elim_inr]
      rw [dif_neg (by omega), dif_pos h2]
    exact ⟨_, by show 2 * a - 1 - (k : ℕ) + k + 1 = _; omega, comp_partner_inr_of_eq _ _ hT⟩
  · obtain ⟨j, hj⟩ : ∃ j, T.partner (inr k) = inl j := by
      show ∃ j, g (inr k) = _
      simp only [g, Sum.elim_inr]
      by_cases h : (k : ℕ) < a - i
      · exact ⟨_, dif_pos h⟩
      · exact ⟨_, by rw [dif_neg h, dif_neg (by omega)]⟩
    refine (stackPartner_eq_iff _ _).2 ⟨by simp, ?_⟩
    have hup := stackSetoid_rel_upper T.reflect T (inr k)
    rw [hj] at hup
    have hlow := stackSetoid_rel_lower T.reflect T (inr j)
    rw [show T.reflect.partner (inr j) = inl k by
      show (T.partner (inl j)).swap = _
      rw [show T.partner (inl j) = inr k by rw [← hj, partner_partner]]
      rfl] at hlow
    exact (stackSetoid T.reflect T).trans hup hlow

end PlanarMatching

namespace Skein.BoxAlgebra

open LineKink (Space framed)
open Encircling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}
  {W W' : FibreWindow I o p} {L L' : FramedLink J M} {S : Set (ℝ × ℝ)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- A flat link has no crossing over a disc of its window. -/
lemma IsFlatOver.isSimpleOverDisc (h : IsFlatOver W L S) : W.IsSimpleOverDisc L := by
  intro y hy z hz e
  obtain ⟨u, -, rfl⟩ := h.image_over_eq.subset ⟨hy.1, W.proj_mem_range_of_mem_tube hy.2⟩
  obtain ⟨u', -, rfl⟩ := h.image_over_eq.subset ⟨hz.1, W.proj_mem_range_of_mem_tube hz.2⟩
  rw [W.proj_space, W.proj_space] at e
  have := W.isSurfaceWindow.2.1 e
  rw [planeProj_flatPt, planeProj_flatPt] at this
  rw [this]

namespace IsRimWindow

variable {N : ℕ} {P : ℝ × ℝ → ℝ × ℝ} {x v : Fin N → ℝ} {r : ℝ}
  (hW : IsRimWindow W W' P S x v r) (h : IsFlatOver W L S)
  {D : PlanarMatching N N} {e : ℕ}

include hW

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- The box lies in the small cylinder. -/
lemma box_subset_tube : W'.space '' modelBox ⊆ W.tube r := by
  rintro _ ⟨q, hq, rfl⟩
  rw [hW.isSubWindow.space]
  refine mem_image_of_mem _ ?_
  show (verticalShear P (fun _ => 0) 1 q) 0 ^ 2 + (verticalShear P (fun _ => 0) 1 q) 1 ^ 2 ≤ r ^ 2
  simpa [verticalShear] using hW.image_square _ ⟨hq 0, hq 1⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- A flat point of the window below level two lies over the disc. -/
lemma mem_tube_one {u : ℝ × ℝ} (hu : u.2 ≤ 2) : W'.space (flatPt u) ∈ W.tube 1 := by
  rw [hW.isSubWindow.space_flatPt]
  exact mem_image_of_mem _ (show (P u).1 ^ 2 + (P u).2 ^ 2 ≤ 1 ^ 2 by
    simpa using hW.sq_le_one u hu)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- The strands meet the circle in the points at their places. -/
lemma space_flatPt_two (k : Fin N) : W'.space (flatPt (x k, 2)) = rimPt W (v k) := by
  rw [hW.isSubWindow.space_flatPt, hW.rimPt_eq]
  rfl

include h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- In the window the link runs straight. -/
lemma isFlatOver : IsFlatOver W' L (rowLines x) := by
  simpa only [hW.preimage] using h.sub hW.isSubWindow

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- The strands make a flat row. -/
lemma isFlatRow (hreg : L.IsRegularShadow I p) : IsFlatRow W' (outsideBox W' L) x :=
  (hW.isFlatOver h).isFlatRow hreg hW.abs_lt hW.strictMono

variable (hp : IsLineFibred I J p) (hreg : L.IsRegularShadow I p)
  (hL : Realises W' (outsideBox W' L) x D e L')

include hp hreg hL

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- What is realised in the window is flat over the disc. -/
lemma exists_isFlatOver : ∃ S', IsFlatOver W L' S' ∧ outsideBox W' L' = outsideBox W' L := by
  obtain ⟨T, -, -, hT, hout⟩ := hL.exists_isFlatOver hp (hW.isFlatRow h hreg)
  exact ⟨_, h.glue hW.isSubWindow hT hout, hout⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- It agrees with the link outside the small cylinder. -/
lemma agreesOutside : W.AgreesOutside r L L' := by
  obtain ⟨-, -, hout⟩ := hW.exists_isFlatOver h hp hreg hL
  ext z
  constructor
  · rintro ⟨hz, hn⟩
    exact ⟨(hout.symm.subset ⟨hz, fun hb => hn (hW.box_subset_tube hb)⟩).1, hn⟩
  · rintro ⟨hz, hn⟩
    exact ⟨(hout.subset ⟨hz, fun hb => hn (hW.box_subset_tube hb)⟩).1, hn⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- Outside the small disc the points are those of the link. -/
lemma image_sdiff_eq : L.image \ p ⁻¹' W.closedDisc r = L'.image \ p ⁻¹' W.closedDisc r := by
  have hag := hW.agreesOutside h hp hreg hL
  rw [← W.tube_eq_preimage]
  ext y
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hn⟩
    exact ⟨mem_image_of_mem _ (hag.subset ⟨hz, hn⟩).1, hn⟩
  · rintro ⟨⟨z, hz, rfl⟩, hn⟩
    exact ⟨mem_image_of_mem _ (hag.symm.subset ⟨hz, hn⟩).1, hn⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- The rim is that of the link. -/
lemma rim_eq : W.rim L = W.rim L' := (hW.agreesOutside h hp hreg hL).rim_eq W hW.sq_lt_one

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- It crosses the rim transversally. -/
lemma isTransverseToRim (ht : W.IsTransverseToRim L) : W.IsTransverseToRim L' := by
  refine ht.congr hp.contMDiff.continuous (hW.image_sdiff_eq h hp hreg hL)
    (W.isCompact_closedDisc r).isClosed fun y hy hm => ?_
  obtain ⟨-, q, hq, rfl⟩ := hy
  obtain ⟨z, hz, e⟩ := hm
  rw [W.proj_space] at e
  rw [W.isSurfaceWindow.2.1 e] at hz
  exact absurd ((show axisDistSq q = 1 from hq).symm.le.trans hz) (not_le.2 hW.sq_lt_one)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- The tangle and the pieces of the strands beyond it make up the pieces of the new link over
the disc. -/
lemma exists_pieces : ∃ K : Fin N ⊕ Fin N → Set (ℝ × ℝ), ∀ z,
    IsCompact (K z) ∧ IsConnected (K z) ∧ stripEnd x x (-1) 1 z ∈ K z ∧
      K (D.partner z) = K z ∧
      (fun u => W'.space (flatPt u)) '' (K z ∪ graphPiece (fun _ => z.elim x x) 1 2) ⊆
        L'.image ∩ W.tube 1 := by
  obtain ⟨T, hT, -, hT', -⟩ := hL.exists_isFlatOver hp (hW.isFlatRow h hreg)
  obtain ⟨K, O, hTe, hK, -, -, -, -⟩ := hT.exists_pieces
  refine ⟨K, fun z => ⟨(hK z).1, (hK z).2.1, (hK z).2.2.1, (hK z).2.2.2.1, ?_⟩⟩
  rintro _ ⟨u, hu, rfl⟩
  rcases hu with hu | hu
  · exact ⟨hT'.space_flatPt_mem_iff.2 (.inl (hTe ▸ .inl (mem_iUnion.2 ⟨z, hu⟩))),
      hW.mem_tube_one (by linarith [((hK z).2.2.2.2 u hu).1.2])⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := mem_graphPiece.1 hu
    refine ⟨hT'.space_flatPt_mem_iff.2 (.inr ⟨h1.trans (le_abs_self _), ?_⟩), hW.mem_tube_one h2⟩
    rcases z with k | k <;> exact ⟨k, h3⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- An arc with both ends on the top line joins the points of the rim above them. -/
lemma isJoined_of_partner {k k' : Fin N} (hk : D.partner (.inr k) = .inr k') :
    W.IsJoined L' (rimPt W (v k)) (rimPt W (v k')) := by
  obtain ⟨K, hK⟩ := hW.exists_pieces h hp hreg hL
  obtain ⟨-, hc, hend, hpart, hsub⟩ := hK (.inr k)
  obtain ⟨-, -, hend', -, hsub'⟩ := hK (.inr k')
  rw [hk] at hpart
  set Φ : ℝ × ℝ → M := fun u => W'.space (flatPt u)
  have hΦ : Continuous Φ := W'.isPositiveEmbedding.1.continuous.comp continuous_flatPt
  have hseg : ∀ j, IsConnected (graphPiece (fun _ => x j) 1 2) ∧
      (x j, (1 : ℝ)) ∈ graphPiece (fun _ => x j) 1 2 ∧
      (x j, (2 : ℝ)) ∈ graphPiece (fun _ => x j) 1 2 := fun j =>
    ⟨(isConnected_Icc (by norm_num)).image _ (Continuous.continuousOn (by fun_prop)),
      mem_graphPiece.2 ⟨⟨le_rfl, one_le_two⟩, rfl⟩, mem_graphPiece.2 ⟨⟨one_le_two, le_rfl⟩, rfl⟩⟩
  have h1 : IsConnected (K (.inr k) ∪ graphPiece (fun _ => x k) 1 2) :=
    hc.union ⟨_, hend, (hseg k).2.1⟩ (hseg k).1
  have h2 : IsConnected (K (.inr k) ∪ graphPiece (fun _ => x k) 1 2 ∪
      graphPiece (fun _ => x k') 1 2) :=
    h1.union ⟨_, .inl (hpart ▸ hend'), (hseg k').2.1⟩ (hseg k').1
  have hsub2 : Φ '' (K (.inr k) ∪ graphPiece (fun _ => x k) 1 2 ∪
      graphPiece (fun _ => x k') 1 2) ⊆ L'.image ∩ W.tube 1 := by
    rw [image_union]
    exact union_subset hsub ((image_mono subset_union_right).trans hsub')
  have := (h2.image Φ hΦ.continuousOn).isPreconnected.subset_connectedComponentIn
    (mem_image_of_mem _ (.inl (.inr (hseg k).2.2))) hsub2
  rw [← hW.space_flatPt_two k, ← hW.space_flatPt_two k']
  exact this (mem_image_of_mem _ (.inr (hseg k').2.2))

end IsRimWindow

section Rim

variable {n : ℕ} {v : Fin n → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The pairs of the rim as a matching of its places. -/
private lemma exists_placeMatching (hp : Continuous p) (ht : W.IsTransverseToRim L)
    (hs : W.IsSimpleOverDisc L) (hpole : ∀ y ∈ W.rim L, invFun W.base (p y) ≠ (0, -1))
    (hv : StrictMono v) (hrim : W.rim L = range fun k => rimPt W (v k)) :
    ∃ f : Fin n → Fin n, ThreeBlocks.IsMatching f ∧
      ∀ k, W.rimPartner L (rimPt W (v k)) = rimPt W (v (f k)) := by
  have hmem : ∀ k, rimPt W (v k) ∈ W.rim L := fun k => hrim ▸ ⟨k, rfl⟩
  choose f hf using fun k =>
    hrim.subset (W.rimPartner_spec hp ht (hmem k)).1
  have himg : W.rimPlace '' W.rim L = range v := by
    rw [hrim, ← range_comp]
    exact congrArg range (funext fun k => rimPlace_rimPt _)
  have hvi : Injective fun k => rimPt W (v k) := fun k k' e => hv.injective (by
    simpa using congrArg W.rimPlace e)
  refine ⟨f, ⟨fun k => hvi ?_, fun k e => ?_, ?_⟩, fun k => (hf k).symm⟩
  · show rimPt W (v (f (f k))) = rimPt W (v k)
    have e1 : rimPt W (v (f (f k))) = W.rimPartner L (rimPt W (v (f k))) := hf (f k)
    have e2 : rimPt W (v (f k)) = W.rimPartner L (rimPt W (v k)) := hf k
    rw [e1, e2, W.rimPartner_rimPartner hp ht (hmem k)]
  · exact (W.rimPartner_spec hp ht (hmem k)).2.1 ((hf k).symm.trans (by rw [e]))
  · have hg := FibreWindow.isMatching_rimPlace hp ht hs hpole
      (f := fun t : W.rimPlace '' W.rim L =>
        ⟨W.rimPlace (W.rimPartner L (rimPt W t.1)), mem_image_of_mem _
          (W.rimPartner_spec hp ht (by
            obtain ⟨_, y, hy, rfl⟩ := t
            obtain ⟨k, rfl⟩ := hrim.subset hy
            simpa using hmem k)).1⟩)
      (fun y hy => by
        obtain ⟨k, rfl⟩ := hrim.subset hy
        simp)
    intro k k' h1 h2 h3
    let t : Fin n → W.rimPlace '' W.rim L := fun k => ⟨v k, himg.symm ▸ ⟨k, rfl⟩⟩
    refine hg.noncrossing (t k) (t k') (Subtype.coe_lt_coe.1 (hv h1)) ?_ ?_
    · show v k' < W.rimPlace (W.rimPartner L (rimPt W (v k)))
      rw [← hf, rimPlace_rimPt]
      exact hv h2
    · show W.rimPlace (W.rimPartner L (rimPt W (v k))) <
        W.rimPlace (W.rimPartner L (rimPt W (v k')))
      rw [← hf, ← hf, rimPlace_rimPt, rimPlace_rimPt]
      exact hv h3

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The places of the rim in their order, cut at the sizes of the blocks. -/
private lemma exists_places (hp : Continuous p) (h : IsFlatOver W L S)
    (ht : W.IsTransverseToRim L) (hpole : ∀ y ∈ W.rim L, invFun W.base (p y) ≠ (0, -1))
    {blk : ℝ → Fin 3} (hm : Monotone blk) {a b c : ℕ}
    (ha : {y ∈ W.rim L | blk (W.rimPlace y) = 0}.ncard = a)
    (hb : {y ∈ W.rim L | blk (W.rimPlace y) = 1}.ncard = b)
    (hc : {y ∈ W.rim L | blk (W.rimPlace y) = 2}.ncard = c) :
    ∃ v : Fin (a + b + c) → ℝ, StrictMono v ∧ (W.rim L = range fun k => rimPt W (v k)) ∧
      (∀ k, blk (v k) = 0 ↔ (k : ℕ) < a) ∧ ∀ k, blk (v k) = 2 ↔ a + b ≤ (k : ℕ) := by
  classical
  obtain ⟨n, f, -, hfm, hrim, -⟩ := h.exists_rimGraphs hp ht hpole
  set w : Fin n → ℝ := fun k => f k 1
  have hinj : Injective fun k => rimPt W (w k) := fun k k' e => hfm.injective (by
    simpa using congrArg W.rimPlace e)
  have hcard : ∀ j, {y ∈ W.rim L | blk (W.rimPlace y) = j}.ncard =
      (Finset.univ.filter fun k => blk (w k) = j).card := fun j => by
    rw [← ncard_coe_finset, ← ncard_image_of_injective _ hinj, hrim]
    congr 1
    ext y
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_image, mem_ofPred_eq, mem_range]
    constructor
    · rintro ⟨⟨k, rfl⟩, hk⟩
      exact ⟨k, by simpa [w] using hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, rfl⟩, by simpa [w] using hk⟩
  rw [hcard] at ha hb hc
  obtain rfl : n = a + b + c := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fun k => blk (w k))
      (s := (Finset.univ : Finset (Fin n))) (t := Finset.univ) fun _ _ => Finset.mem_univ _
    rw [Fin.sum_univ_three, Finset.card_univ, Fintype.card_fin, ha, hb, hc] at hsum
    exact hsum
  refine ⟨w, hfm, hrim, ?_⟩
  have hmw : Monotone fun k => blk (w k) := hm.comp hfm.monotone
  have key : ∀ (P : Fin (a + b + c) → Prop) [DecidablePred P] {l : ℕ},
      (∀ k k', k ≤ k' → P k' → P k) → (Finset.univ.filter P).card = l →
      ∀ k, P k ↔ (k : ℕ) < l := by
    intro P _ l hdown hl k
    constructor
    · intro hk
      have hs : Finset.Iic k ⊆ Finset.univ.filter P := fun z hz =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hdown z k (Finset.mem_Iic.1 hz) hk⟩
      have := Finset.card_le_card hs
      rw [Fin.card_Iic, hl] at this
      omega
    · intro hk
      by_contra hP
      have hs : Finset.univ.filter P ⊆ Finset.Iio k := fun z hz => Finset.mem_Iio.2
        (lt_of_not_ge fun hkz => hP (hdown k z hkz (Finset.mem_filter.1 hz).2))
      have := Finset.card_le_card hs
      rw [Fin.card_Iio, hl] at this
      omega
  refine ⟨key (fun k => blk (w k) = 0) (fun k k' hk e =>
    le_antisymm ((hmw hk).trans e.le) (Fin.zero_le _)) ha, fun k => ?_⟩
  have h01 := key (fun k => blk (w k) ≠ 2) (l := a + b)
    (fun k k' hk e e' => e (le_antisymm (Fin.le_last _) (e'.ge.trans (hmw hk)))) (by
      refine Eq.trans (Eq.trans (congrArg Finset.card ?_)
        (Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun k _ e e' => by
          rw [e] at e'; exact absurd e' (by decide)))) (congr_arg₂ (· + ·) ha hb)
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      generalize blk (w k) = u
      revert u
      decide) k
  rw [← not_lt, ← h01, ne_eq, not_not]

variable {a b c i : ℕ} {P : ℝ × ℝ → ℝ × ℝ} {x : Fin (a + b) → ℝ} {v : Fin (a + b + c) → ℝ}
  {r : ℝ} {blk : ℝ → Fin 3} {D : PlanarMatching (a + b) (a + b)} {e : ℕ}
  (hW : IsRimWindow W W' P S x (fun k => v (Fin.castAdd c k)) r) (h : IsFlatOver W L S)
  (hp : IsLineFibred I J p) (hreg : L.IsRegularShadow I p)
  (hL : Realises W' (outsideBox W' L) x D e L') (ht : W.IsTransverseToRim L)
  (hpole : ∀ y ∈ W.rim L, invFun W.base (p y) ≠ (0, -1)) (hv : StrictMono v)
  (hrim : W.rim L = range fun k => rimPt W (v k)) (h0 : ∀ k, blk (v k) = 0 ↔ (k : ℕ) < a)
  (h2 : ∀ k, blk (v k) = 2 ↔ a + b ≤ (k : ℕ))
  {f : Fin (a + b + c) → Fin (a + b + c)}
  (hf : ∀ k, W.rimPartner L (rimPt W (v k)) = rimPt W (v (f k)))
  (hmid : ∀ k : Fin (a + b + c),
      ((k : ℕ) < a + b ∧ (f k : ℕ) < a + b ↔ a ≤ k + i ∧ (k : ℕ) < a + i) ∧
    (a ≤ k + i → (k : ℕ) < a + i → (f k : ℕ) + k + 1 = 2 * a))
include hW h hp hreg hL ht hpole hv hrim h0 h2 hf hmid

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A turn on the top line gives a pair inside a block. -/
private lemma exists_pair_of_hasTopTurn (hm : Monotone blk)
    (hb : ∀ y ∈ W.rim L, ∀ z ∈ W.rim L, W.IsJoined L y z →
      blk (W.rimPlace y) = blk (W.rimPlace z) → z = y)
    (hT : D.HasTopTurn a b i) :
    ∃ y ∈ W.rim L', ∃ z ∈ W.rim L', W.IsJoined L' y z ∧
      blk (W.rimPlace y) = blk (W.rimPlace z) ∧ z ≠ y := by
  classical
  set y := fun k : Fin (a + b + c) => rimPt W (v k)
  have hyi : Injective y := fun k k' e => hv.injective (by simpa [y] using congrArg W.rimPlace e)
  have hrim' : W.rim L' = range y := (hW.rim_eq h hp hreg hL).symm.trans hrim
  have hjoin : ∀ {k k' : Fin (a + b)}, D.partner (.inr k) = .inr k' →
      W.IsJoined L' (y (Fin.castAdd c k)) (y (Fin.castAdd c k')) ∧
        y (Fin.castAdd c k') ≠ y (Fin.castAdd c k) := fun {k k'} hk =>
    ⟨hW.isJoined_of_partner h hp hreg hL hk, fun e =>
      D.partner_ne _ (hk.trans (congrArg Sum.inr ((Fin.castAdd_injective _ _) (hyi e))))⟩
  rcases hT with ⟨j, j', -, hj⟩ | ⟨j, j', -, hj⟩ | hcard
  · obtain ⟨hj1, hj2⟩ := hjoin hj
    refine ⟨_, hrim'.symm ▸ mem_range_self _, _, hrim'.symm ▸ mem_range_self _, hj1, ?_, hj2⟩
    simp only [y, rimPlace_rimPt]
    rw [(h0 _).2 (by simp), (h0 _).2 (by simp)]
  · obtain ⟨hj1, hj2⟩ := hjoin hj
    refine ⟨_, hrim'.symm ▸ mem_range_self _, _, hrim'.symm ▸ mem_range_self _, hj1, ?_, hj2⟩
    simp only [y, rimPlace_rimPt]
    have hone : ∀ j : Fin b, blk (v (Fin.castAdd c (Fin.natAdd a j))) = 1 := fun j => by
      have e0 := (h0 (Fin.castAdd c (Fin.natAdd a j))).not.2 (by simp)
      have e2 := (h2 (Fin.castAdd c (Fin.natAdd a j))).not.2 (by simp)
      revert e0 e2
      generalize blk _ = u
      revert u
      decide
    rw [hone, hone]
  by_contra! hnone
  have hpair : ∀ j : Fin (a + b), (∃ j', D.partner (.inr j) = .inr j') →
      a ≤ j + i ∧ (j : ℕ) < a + i := by
    rintro j ⟨j', hj⟩
    obtain ⟨hj1, hj2⟩ := hjoin hj
    have hy : ∀ k, y k ∈ W.rim L := fun k => hrim.symm ▸ mem_range_self k
    have hy' : ∀ k, y k ∈ W.rim L' := fun k => hrim'.symm ▸ mem_range_self k
    have hiff := FibreWindow.isJoined_iff_of_blocks (W := W) hp.contMDiff.continuous ht
      (hW.isTransverseToRim h hp hreg hL ht) h.isSimpleOverDisc
      (let ⟨_, hS', _⟩ := hW.exists_isFlatOver h hp hreg hL; hS'.isSimpleOverDisc) hpole
      (by rw [hW.rim_eq h hp hreg hL]) hm hb hnone (hy (Fin.castAdd c j))
      (hy (Fin.castAdd c j')) (hy' _) (hy' _) rfl rfl
    have := ((W.rimPartner_spec hp.contMDiff.continuous ht (hy (Fin.castAdd c j))).2.2 _
      (hy (Fin.castAdd c j'))).1 (hiff.2 hj1)
    have hfj : Fin.castAdd c j' = f (Fin.castAdd c j) :=
      hyi ((this.resolve_left hj2).trans (hf _))
    exact (hmid (Fin.castAdd c j)).1.1 ⟨by simp, by rw [← hfj]; simp⟩
  have hsub : (Finset.univ.filter fun j : Fin (a + b) => ∃ j', D.partner (.inr j) = .inr j').card ≤
      2 * i := by
    refine le_trans (Finset.card_le_card_of_injOn (fun j => (j : ℕ) + i - a)
        (t := Finset.range (2 * i))
      (fun j hj => ?_) fun j hj j₂ hj₂ e => ?_) (Finset.card_range _).le
    · have := hpair j (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
      simp only [Finset.coe_range, mem_Iio]
      omega
    · have := hpair j (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
      have := hpair j₂ (Finset.mem_filter.1 (Finset.mem_coe.1 hj₂)).2
      exact Fin.ext (show (j : ℕ) = j₂ by simp only at e; omega)
  omega

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] hpole h0 h2 in
/-- The nested middle turns pair the rim as the link does. -/
private lemma hasSamePairing_of_middle
    (hD : ∀ k : Fin (a + b),
      (a ≤ k + i → (k : ℕ) < a + i → ∃ k' : Fin (a + b), (k' : ℕ) + k + 1 = 2 * a ∧
        D.partner (.inr k) = .inr k') ∧
      (¬(a ≤ k + i ∧ (k : ℕ) < a + i) → D.partner (.inr k) = .inl k)) :
    W.HasSamePairing L L' := by
  classical
  have hc := hp.contMDiff.continuous
  have ht' := hW.isTransverseToRim h hp hreg hL ht
  have hrimeq := hW.rim_eq h hp hreg hL
  set y := fun k : Fin (a + b + c) => rimPt W (v k)
  have hy : ∀ k, y k ∈ W.rim L := fun k => hrim.symm ▸ mem_range_self k
  have hyi : Injective y := fun k k' e => hv.injective (by simpa [y] using congrArg W.rimPlace e)
  have hspec := fun k => (W.rimPartner_spec hc ht (hy k))
  -- it suffices that partners stay joined
  suffices key : ∀ k, W.IsJoined L' (y k) (y (f k)) by
    intro z hz w hw
    obtain ⟨k, rfl⟩ := hrim.subset hz
    obtain ⟨l, rfl⟩ := hrim.subset hw
    have hk' : y k ∈ W.rim L' := hrimeq ▸ hy k
    obtain ⟨-, -, hj'⟩ := W.rimPartner_spec hc ht' hk'
    have hne : y (f k) ≠ y k := fun e' => (hspec k).2.1 ((hf k).trans e')
    have hpart : W.rimPartner L' (y k) = y (f k) :=
      (((hj' _ (hrimeq ▸ hy (f k))).1 (key k)).resolve_left hne).symm
    rw [(hspec k).2.2 _ (hy l), hj' _ (hrimeq ▸ hy l), hf, hpart]
  intro k
  by_cases hk : a ≤ (k : ℕ) + i ∧ (k : ℕ) < a + i
  · obtain ⟨hiff, heq⟩ := hmid k
    obtain ⟨hk1, hk2⟩ := hiff.2 hk
    obtain ⟨k', hk'1, hk'2⟩ := (hD ⟨k, hk1⟩).1 hk.1 hk.2
    have := hW.isJoined_of_partner h hp hreg hL hk'2
    rwa [show Fin.castAdd c ⟨(k : ℕ), hk1⟩ = k from Fin.ext rfl,
      show Fin.castAdd c k' = f k from
        Fin.ext (by have := heq hk.1 hk.2; simp only at hk'1; show (k' : ℕ) = f k; omega)] at this
  obtain ⟨K, hK⟩ := hW.exists_pieces h hp hreg hL
  set Φ : ℝ × ℝ → M := fun u => W'.space (flatPt u)
  have hΦ : Continuous Φ := W'.isPositiveEmbedding.1.continuous.comp continuous_flatPt
  have hΦi : Injective Φ := fun u u' e' => by
    simpa using congrArg Canon.planeProj (W'.isPositiveEmbedding.1.injective e')
  set Y := connectedComponentIn (L.image ∩ W.tube 1) (y k)
  obtain ⟨i₀, t₀, σ, u₁, -, -, -, -, -, -, hcomp⟩ := W.exists_rimArc hc ht (hy k)
  have hY : IsCompact Y := by
    show IsCompact (connectedComponentIn _ _)
    rw [hcomp]
    exact isCompact_Icc.image ((L.continuous_curve i₀).comp (by fun_prop))
  set B : Fin (a + b) → Set M := fun j => Φ '' graphPiece (fun _ => x j) (-1) 1
  have hBL : ∀ j, Φ '' graphPiece (fun _ => x j) (-1) 2 ⊆ L.image ∩ W.tube 1 := fun j => by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hu1, hu2⟩ := mem_graphPiece.1 hu
    exact ⟨(hW.isFlatOver h).space_flatPt_mem_iff.2 ⟨j, hu2⟩, hW.mem_tube_one hu1.2⟩
  have hlong : ∀ j, IsConnected (Φ '' graphPiece (fun _ => x j) (-1) 2) := fun j =>
    ((isConnected_Icc (by norm_num)).image _ (Continuous.continuousOn (by fun_prop))).image Φ
      hΦ.continuousOn
  have hBY : ∀ j z, z ∈ B j → z ∈ Y → B j ⊆ Y ∧ ¬(a ≤ (j : ℕ) + i ∧ (j : ℕ) < a + i) := by
    intro j z hzB hzY
    have hBj : B j ⊆ Φ '' graphPiece (fun _ => x j) (-1) 2 := image_mono fun u hu => by
      obtain ⟨⟨h1, h2'⟩, h3⟩ := mem_graphPiece.1 hu
      exact mem_graphPiece.2 ⟨⟨h1, by linarith⟩, h3⟩
    have hlY : Φ '' graphPiece (fun _ => x j) (-1) 2 ⊆ Y := by
      show _ ⊆ connectedComponentIn _ _
      rw [connectedComponentIn_eq hzY]
      exact (hlong j).isPreconnected.subset_connectedComponentIn (hBj hzB) (hBL j)
    refine ⟨hBj.trans hlY, fun hj => hk ?_⟩
    have htop : y (Fin.castAdd c j) ∈ Y := by
      rw [show y (Fin.castAdd c j) = Φ (x j, 2) from (hW.space_flatPt_two j).symm]
      exact hlY (mem_image_of_mem _ (mem_graphPiece.2 ⟨⟨by norm_num, le_rfl⟩, rfl⟩))
    rcases ((hspec k).2.2 _ (hy _)).1 htop with e | e
    · exact hyi e ▸ hj
    · have ej := hyi (e.trans (hf k))
      obtain ⟨hiff, heq⟩ := hmid (Fin.castAdd c j)
      have hjj := hiff.2 hj
      have hval := heq hj.1 hj.2
      have hfj : f (Fin.castAdd c j) = k := hyi (by
        show rimPt W (v _) = rimPt W (v k)
        rw [← hf, ej, ← hf, W.rimPartner_rimPartner hc ht (hy k)])
      rw [hfj] at hval hjj
      simp only [Fin.val_castAdd] at hval
      omega
  let J₀ := {j : Fin (a + b) // B j ⊆ Y}
  set O := W'.space '' modelBox
  have hO : IsOpen O := W'.isPositiveEmbedding.1.isOpenMap _ isOpen_modelBox
  set A := Y \ O
  have hYeq : A ∪ ⋃ j : J₀, B j = Y := by
    refine Subset.antisymm (union_subset sdiff_subset (iUnion_subset fun j => j.2)) fun z hz => ?_
    by_cases hzO : z ∈ O
    · obtain ⟨q, hq, rfl⟩ := id hzO
      obtain ⟨u, ⟨j, hu⟩, e'⟩ := (hW.isFlatOver h).image_over_eq.subset
        ⟨(connectedComponentIn_subset _ _ hz).1, _, (W'.proj_space q).symm⟩
      have hzB : W'.space q ∈ B j := ⟨u, mem_graphPiece.2 ⟨?_, hu⟩, e'⟩
      · exact .inr (mem_iUnion.2 ⟨⟨j, (hBY j _ hzB hz).1⟩, hzB⟩)
      · obtain rfl : flatPt u = q := W'.isPositiveEmbedding.1.injective e'
        exact abs_le.1 (flatPt_mem_modelBox.1 hq).2.le
    · exact .inl ⟨hz, hzO⟩
  have hthrough : ∀ j : J₀, D.partner (.inr j.1) = .inl j.1 := fun j => by
    obtain ⟨z, hz⟩ : (B j.1).Nonempty :=
      ⟨Φ (x j.1, 1), mem_image_of_mem _ (mem_graphPiece.2 ⟨⟨by norm_num, le_rfl⟩, rfl⟩)⟩
    exact (hD j.1).2 (hBY j.1 z hz (j.2 hz)).2
  set B' : J₀ → Set M := fun j => Φ '' K (.inr j.1)
  have hnew : IsPreconnected (A ∪ ⋃ j, B' j) := by
    refine isPreconnected_replace (B := fun j : J₀ => B j.1) (hY.isClosed.sdiff hO)
      (fun j => ((isCompact_Icc.image (f := fun y : ℝ => ((x j.1, y) : ℝ × ℝ))
        (by fun_prop)).image hΦ).isClosed)
      (fun j j' hjj' => disjoint_image_of_injective hΦi (disjoint_left.2 fun u hu hu' =>
        hjj' (Subtype.ext (hW.strictMono.injective
          ((mem_graphPiece.1 hu).2.symm.trans (mem_graphPiece.1 hu').2)))))
      (fun j => ⟨Φ (x j.1, 1), mem_image_of_mem _ (mem_graphPiece.2 ⟨⟨by norm_num, le_rfl⟩, rfl⟩)⟩)
      (fun j => ((hK (.inr j.1)).2.1.image Φ hΦ.continuousOn).isPreconnected) ?_
      (by rw [hYeq]; exact isPreconnected_connectedComponentIn)
    rintro j z ⟨⟨-, hzO⟩, u, hu, rfl⟩
    obtain ⟨hu1, hu2⟩ := mem_graphPiece.1 hu
    have habs : ¬|u.2| < 1 := fun hlt =>
      hzO ⟨flatPt u, flatPt_mem_modelBox.2 ⟨hu2 ▸ hW.abs_lt j.1, hlt⟩, rfl⟩
    refine mem_image_of_mem _ ?_
    rcases le_abs.1 (not_lt.1 habs) with h1 | h1
    · rw [show u = stripEnd x x (-1) 1 (.inr j.1) from Prod.ext hu2 (le_antisymm hu1.2 h1)]
      exact (hK (.inr j.1)).2.2.1
    · rw [show u = stripEnd x x (-1) 1 (.inl j.1) from
        Prod.ext hu2 (le_antisymm (by show u.2 ≤ -1; linarith) hu1.1), ←
            (hK (.inr j.1)).2.2.2.1, hthrough j]
      exact (hK (.inl j.1)).2.2.1
  obtain ⟨-, -, hout⟩ := hW.exists_isFlatOver h hp hreg hL
  have hsub : A ∪ ⋃ j, B' j ⊆ L'.image ∩ W.tube 1 := by
    refine union_subset (fun z hz => ?_)
      (iUnion_subset fun j => (image_mono subset_union_left).trans (hK (.inr j.1)).2.2.2.2)
    obtain ⟨⟨w, hw, rfl⟩, htz⟩ := connectedComponentIn_subset _ _ hz.1
    exact ⟨mem_image_of_mem _ (hout.symm.subset ⟨hw, hz.2⟩).1, htz⟩
  have hrimO : ∀ z ∈ W.rim L, z ∉ O := fun z hz hzO => by
    obtain ⟨-, q, hq, rfl⟩ := hz
    obtain ⟨q', hq', e'⟩ := hW.box_subset_tube hzO
    rw [W.isPositiveEmbedding.1.injective e'] at hq'
    exact absurd ((show axisDistSq q = 1 from hq).symm.le.trans hq') (not_le.2 hW.sq_lt_one)
  have hA : ∀ l, y l ∈ Y → y l ∈ A := fun l hl => ⟨hl, hrimO _ (hy l)⟩
  exact hnew.subset_connectedComponentIn
    (.inl (hA k (mem_connectedComponentIn (W.rim_subset L (hy k))))) hsub
    (.inl (hA (f k) (((hspec k).2.2 _ (hy (f k))).2 (.inr (hf k).symm))))

end Rim

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- **A row at a vertex on the rim.** If the rim is cut into three blocks of sizes `a`, `b`, `c`
and no pair joins two points of one block, then `c + 2 * i = a + b` and the strands of the first
two blocks make a flat row just inside the rim: what is realised there agrees with the link
outside, a turn on its top line gives a pair inside a block, and the middle turns through `c`
points pair the rim as the link does. -/
theorem IsFlatOver.exists_rimRow (hp : IsLineFibred I J p) (h : IsFlatOver W L S)
    (hreg : L.IsRegularShadow I p) (ht : W.IsTransverseToRim L)
    (hpole : ∀ y ∈ W.rim L, invFun W.base (p y) ≠ (0, -1)) {blk : ℝ → Fin 3} (hm : Monotone blk)
    (hblk : ∀ y ∈ W.rim L, ∀ z ∈ W.rim L, W.IsJoined L y z →
      blk (W.rimPlace y) = blk (W.rimPlace z) → z = y) {a b c : ℕ}
    (ha : {y ∈ W.rim L | blk (W.rimPlace y) = 0}.ncard = a)
    (hb : {y ∈ W.rim L | blk (W.rimPlace y) = 1}.ncard = b)
    (hc : {y ∈ W.rim L | blk (W.rimPlace y) = 2}.ncard = c) :
    ∃ i, c + 2 * i = a + b ∧ i ≤ a ∧ i ≤ b ∧
      ∃ (F₀ : PlanarMatching (a + b) c) (T : PlanarMatching c (a + b)) (W' : FibreWindow I o p)
        (P : ℝ × ℝ → ℝ × ℝ) (x v : Fin (a + b) → ℝ) (r : ℝ),
        IsRimWindow W W' P S x v r ∧ IsFlatRow W' (outsideBox W' L) x ∧
        ∀ (D : PlanarMatching (a + b) (a + b)) (e : ℕ) (L' : FramedLink J M),
          Realises W' (outsideBox W' L) x D e L' →
            W.AgreesOutside r L L' ∧ (∃ S', IsFlatOver W L' S') ∧ W.IsTransverseToRim L' ∧
            (D.HasTopTurn a b i → ∃ y ∈ W.rim L', ∃ z ∈ W.rim L', W.IsJoined L' y z ∧
              blk (W.rimPlace y) = blk (W.rimPlace z) ∧ z ≠ y) ∧
            (D = F₀.comp T → W.HasSamePairing L L') := by
  have hcont := hp.contMDiff.continuous
  obtain ⟨v, hv, hrim, h0, h2⟩ := exists_places hcont h ht hpole hm ha hb hc
  obtain ⟨f, hfm, hf⟩ := exists_placeMatching hcont ht h.isSimpleOverDisc hpole hv hrim
  have hy : ∀ k, rimPt W (v k) ∈ W.rim L := fun k => hrim.symm ▸ ⟨k, rfl⟩
  have hne : ∀ k, blk (v (f k)) ≠ blk (v k) := fun k e => by
    obtain ⟨hr, hne, hj⟩ := W.rimPartner_spec hcont ht (hy k)
    refine hne (hblk _ (hy k) _ hr ((hj _ hr).2 (.inr rfl)) ?_)
    rw [hf, rimPlace_rimPt, rimPlace_rimPt]
    exact e.symm
  obtain ⟨i, hi, hia, hib⟩ := ThreeBlocks.exists_excess (blk := fun k => blk (v k)) hfm hne h0 h2
  have hmid := ThreeBlocks.apply_of_middle (blk := fun k => blk (v k)) hfm hne h0 h2 hi
  obtain ⟨F₀, T, hT⟩ := PlanarMatching.exists_middle_turns hi hia hib
  obtain ⟨W', P, x, r, hW⟩ := h.exists_rimWindow hcont ht hpole
    (v := fun k : Fin (a + b) => v (Fin.castAdd c k))
    (fun _ _ hkk => hv (Fin.lt_def.2 hkk)) (fun k => hy _) (fun y hy' => by
      obtain ⟨k, rfl⟩ := hrim.subset hy'
      rw [rimPlace_rimPt]
      rcases lt_or_ge (k : ℕ) (a + b) with hk | hk
      · exact .inl ⟨⟨k, hk⟩, rfl⟩
      · exact .inr fun j => hv (Fin.lt_def.2 (lt_of_lt_of_le j.2 hk)))
  refine ⟨i, hi, hia, hib, F₀, T, W', P, x, _, r, hW, hW.isFlatRow h hreg, fun D e L' hL => ?_⟩
  obtain ⟨S', hS', -⟩ := hW.exists_isFlatOver h hp hreg hL
  refine ⟨hW.agreesOutside h hp hreg hL, ⟨S', hS'⟩, hW.isTransverseToRim h hp hreg hL ht,
    exists_pair_of_hasTopTurn hW h hp hreg hL ht hpole hv hrim h0 h2 hf hmid hm hblk, ?_⟩
  rintro rfl
  exact hasSamePairing_of_middle hW h hp hreg hL ht hv hrim hf hmid hT

section Product

variable {o' : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
  {U U' : FibreWindow I o' (Prod.fst : F × openUnitInterval → F)}
  {G G' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}

omit [T2Space F] in
/-- In a thickened surface what is realised along the rim of a flat link at the middle height is
one, with the same shadow outside the small disc. -/
theorem IsRimWindow.exists_support_eq {N : ℕ} {P : ℝ × ℝ → ℝ × ℝ} {x v : Fin N → ℝ} {r : ℝ}
    {D : PlanarMatching N N} {e : ℕ}
    (hU : ∀ z, framed (I.prod 𝓘(ℝ)) U.space (flatPt z, vertical) =
      liftPoint I (U.base z) middleHeight 1)
    {X : Set F} (hG : G.support = (fun y => liftPoint I y middleHeight 1) '' X)
    (hW : IsRimWindow U U' P (U.base ⁻¹' X) x v r)
    (hp : IsLineFibred I (I.prod 𝓘(ℝ)) (Prod.fst : F × openUnitInterval → F))
    (hreg : G.IsRegularShadow I Prod.fst)
    (hL : Realises U' (outsideBox U' G) x D e G') :
    ∃ X', G'.support = (fun y => liftPoint I y middleHeight 1) '' X' ∧
      X' \ U.closedDisc r = X \ U.closedDisc r ∧ G'.IsFlat := by
  have h := isFlatOver_of_support_eq hU hG
  have hU' : ∀ z, framed (I.prod 𝓘(ℝ)) U'.space (flatPt z, vertical) =
      liftPoint I (U'.base z) middleHeight 1 := fun z => by
    rw [hW.isSubWindow.framed_flatPt, hU, hW.isSubWindow.base]
    rfl
  obtain ⟨T, -, -, hT, hout⟩ := hL.exists_isFlatOver hp (hW.isFlatRow h hreg)
  have hsupp := support_eq_of_outsideBox_eq hU' hG hT hout
  refine ⟨_, hsupp, ?_, (FramedLink.isFlat_of_support_eq one_pos hsupp).1⟩
  have hsub : U'.base '' square ⊆ U.closedDisc r := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hW.isSubWindow.base]
    exact mem_image_of_mem _ (hW.image_square z hz)
  have key : ∀ y ∉ U.closedDisc r, liftPoint I y middleHeight 1 ∈ G'.support ↔
      liftPoint I y middleHeight 1 ∈ G.support := fun y hy => by
    have hnb : (liftPoint I y middleHeight 1).proj ∉ U'.space '' modelBox := fun hb =>
      hy (hsub ((mem_image_modelBox_iff hU').1 hb))
    exact ⟨fun hz => (hout.subset ⟨hz, hnb⟩).1, fun hz => (hout.symm.subset ⟨hz, hnb⟩).1⟩
  have hinj : Injective fun y => liftPoint I y middleHeight 1 := fun y y' e' =>
    congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) => z.proj.1) e'
  ext y
  refine and_congr_left fun hy => ?_
  rw [← hinj.mem_set_image, ← hsupp, key y hy, hG, hinj.mem_set_image]

end Product

end Skein.BoxAlgebra

end Canon
