import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.BoundaryVertices
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SideProgress
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Side
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.FaceCorrespondence

/-!
# The halves of the sides of the pieces near a marked point

Let triangulations of the pieces of a cut surface assemble to one of the surface. A small
neighbourhood of a marked point lifts into the corners of the faces of the pieces, so a lifted
point of it on a side is in the first or in the last half of that side. Two points over one point
lie in opposite halves, and a point over a boundary side is in the same half as there.

## Main results

* `Canon.SurfaceGluing.IsCompatible.exists_cusp_halves`
-/

noncomputable section

open scoped Manifold Topology
open Set Filter

namespace Canon

/-- A point of the standard triangle with coordinate `1` at a vertex is this vertex. -/
lemma eq_stdTriangleVertex_of_coord_eq_one {w : EuclideanPlane} (hw : w ∈ stdTriangle) {n : Fin 3}
    (h : stdTriangleCoord n w = 1) : w = stdTriangleVertex n := by
  obtain ⟨a, b, c⟩ := hw
  ext i
  fin_cases n <;> fin_cases i <;> simp [stdTriangleCoord, stdTriangleVertex] at h ⊢ <;> linarith

/-- A continuous map of the triangle takes the points near a vertex to points near its image. -/
lemma eventually_coord_map {Φ : EuclideanPlane → EuclideanPlane} (hΦ : ContinuousOn Φ stdTriangle)
    {n m : Fin 3} (h : Φ (stdTriangleVertex n) = stdTriangleVertex m) {c : ℝ} (hc : c < 1) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ w ∈ stdTriangle, 1 - δ ≤ stdTriangleCoord n w →
      c < stdTriangleCoord m (Φ w) := by
  set C := stdTriangle ∩ (fun w => stdTriangleCoord m (Φ w)) ⁻¹' Iic c
  have hC : IsCompact C := isCompact_stdTriangle.of_isClosed_subset
    (((continuous_stdTriangleCoord m).comp_continuousOn hΦ).preimage_isClosed_of_isClosed
      isCompact_stdTriangle.isClosed isClosed_Iic) inter_subset_left
  have hlt : ∀ w ∈ C, stdTriangleCoord n w < 1 := fun w hw => by
    obtain ⟨hw, hw' : stdTriangleCoord m (Φ w) ≤ c⟩ := hw
    refine lt_of_le_of_ne ?_ fun e => ?_
    · obtain ⟨a, b, d⟩ := hw
      fin_cases n <;> simp [stdTriangleCoord] <;> linarith
    · rw [eq_stdTriangleVertex_of_coord_eq_one hw e, h, stdTriangleCoord_vertex, if_pos rfl] at hw'
      linarith
  rcases C.eq_empty_or_nonempty with h0 | h0
  · exact .of_forall fun δ w hw _ => lt_of_not_ge fun h' => h0.subset ⟨hw, h'⟩
  obtain ⟨w₀, hw₀, hmax⟩ := hC.exists_isMaxOn h0 (continuous_stdTriangleCoord n).continuousOn
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (hlt w₀ hw₀))] with δ hδ w hw hn
  by_contra! h'
  linarith [show stdTriangleCoord n w ≤ stdTriangleCoord n w₀ from hmax ⟨hw, h'⟩, hδ.2]

namespace SurfaceGluing.IsCompatible

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- There is a small depth at which the neighbourhood of each marked point lifts into the corners
of the faces of the pieces. Lifted points on sides are then in opposite halves over one point, and
in the same half as below over a boundary side. -/
theorem exists_cusp_halves (h : G.IsCompatible T Tp π) :
    ∃ δ, T.IsSmallDepth δ ∧
      (∀ p k f, ∀ z ∈ stdTriangle, ∀ x : (G.piece k).punctured, (Tp k).face f z = x →
        (G.proj k x : S.carrier) ∈ T.cuspNhd δ p → ∃ n, 3 / 4 < stdTriangleCoord n z) ∧
      (∀ p k f m, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ (x : (G.piece k).punctured) (k' : Fin G.numPieces) f' m',
        ∀ s' ∈ Ioo (0 : ℝ) 1, ∀ x' : (G.piece k').punctured,
          (Tp k).face f (sidePath m s) = x → (Tp k').face f' (sidePath m' s') = x' →
          G.proj k x = G.proj k' x' → (G.proj k x : S.carrier) ∈ T.cuspNhd δ p →
          (⟨k, x⟩ : Σ j, (G.piece j).punctured) ≠ ⟨k', x'⟩ → (s < 1 / 2 ↔ ¬s' < 1 / 2)) ∧
      ∀ p k f m, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ x : (G.piece k).punctured,
        ∀ F₀ l₀, ∀ s₀ ∈ Ioo (0 : ℝ) 1, (T.edge (T.side F₀ l₀)).IsBoundary →
          (Tp k).face f (sidePath m s) = x → (G.proj k x : S.carrier) ∈ T.cuspNhd δ p →
          T.face F₀ (sidePath l₀ s₀) = G.proj k x → (s < 1 / 2 ↔ s₀ < 1 / 2) := by
  classical
  set K := stdTriangle \ range stdTriangleVertex with hK
  obtain ⟨φ, hφ⟩ := h.exists_face_equiv
  -- the transition of each face
  have himg : ∀ a : Σ j, Fin (Tp j).numFaces,
      pieceFace Tp a.1 a.2 '' stdTriangleInterior = T.openFace (φ a) := fun a => by
    rw [← (hφ a.1 a.2).1]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨faceLift Tp a.1 a.2 z,
        ⟨z, hz, (coe_faceLift a.1 a.2 (interior_subset_sdiff_vertex hz)).symm⟩, rfl⟩
    · rintro _ ⟨x, ⟨z, hz, e⟩, rfl⟩
      exact ⟨z, hz, congrArg (fun x => (G.proj a.1 x : S.carrier))
        (Subtype.ext ((coe_faceLift a.1 a.2 (interior_subset_sdiff_vertex hz)).trans e))⟩
  choose Φ d hΦc hΦi hΦe hΦv _ hΦs using
    fun a : Σ j, Fin (Tp j).numFaces => exists_face_transition a.1 a.2 h (himg a)
  -- one depth for all corners
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ (a : Σ j, Fin (Tp j).numFaces) n, ∀ w ∈ stdTriangle,
      1 - δ ≤ stdTriangleCoord n w → (3 / 4 : ℝ) < stdTriangleCoord (n + d a) (Φ a w) :=
    eventually_all.2 fun a => eventually_all.2 fun n =>
      eventually_coord_map (hΦc a) (hΦv a n) (by norm_num)
  obtain ⟨δ₀, hδ₀⟩ := T.exists_isSmallDepth
  obtain ⟨δ, hδd, hδlt⟩ := (hev.and (Ioo_mem_nhdsGT hδ₀.1)).exists
  have hδ : T.IsSmallDepth δ := ⟨hδlt.1, hδlt.2.trans hδ₀.2.1,
    fun f k s hs t ht hst => hδ₀.2.2 f k s hs t ht (hst.trans hδlt.2.le)⟩
  -- a point of a piece and one of the face over it
  have hlift : ∀ a : Σ j, Fin (Tp j).numFaces, ∀ z ∈ stdTriangle,
      ∀ x : (G.piece a.1).punctured, (Tp a.1).face a.2 z = x → z ∈ K ∧
        ∃ w ∈ stdTriangle, Φ a w = z ∧ T.face (φ a) w = G.proj a.1 x := by
    intro a z hz x hx
    have hzK : z ∈ K := ⟨hz, fun hv => x.2 (hx ▸ ((Tp a.1).face_mem_marked_iff hz).2 hv)⟩
    refine ⟨hzK, ?_⟩
    have hsub : stdTriangleInterior ⊆ Φ a '' stdTriangle := fun z' hz' => by
      obtain ⟨w, hw, e⟩ := (himg a).subset (mem_image_of_mem _ hz')
      exact ⟨w, stdTriangleInterior_subset hw,
        injOn_pieceFace a.1 a.2 h (hΦi a hw) hz' ((hΦe a w hw).trans e)⟩
    obtain ⟨w, hw, rfl⟩ := closure_minimal hsub
      (isCompact_stdTriangle.image_of_continuousOn (hΦc a)).isClosed
      (stdTriangle_subset_closure_interior hz)
    refine ⟨w, hw, rfl, ?_⟩
    have hcl := stdTriangle_subset_closure_interior hw
    rw [mem_closure_iff_nhdsWithin_neBot] at hcl
    have h₁ : Tendsto (T.face (φ a)) (𝓝[stdTriangleInterior] w) (𝓝 (T.face (φ a) w)) :=
      ((T.face_continuousOn (φ a)) w hw).mono stdTriangleInterior_subset
    have h₂ : Tendsto (pieceFace Tp a.1 a.2 ∘ Φ a) (𝓝[stdTriangleInterior] w)
        (𝓝 (pieceFace Tp a.1 a.2 (Φ a w))) :=
      ((continuousOn_pieceFace a.1 a.2) _ hzK).comp
        (((hΦc a) w hw).mono stdTriangleInterior_subset)
        fun v hv => interior_subset_sdiff_vertex (hΦi a hv)
    refine (tendsto_nhds_unique h₁ (h₂.congr' (eventually_nhdsWithin_of_forall fun v hv =>
      hΦe a v hv))).trans ?_
    rw [pieceFace, show faceLift Tp a.1 a.2 (Φ a w) = x from
      Subtype.ext ((coe_faceLift a.1 a.2 hzK).trans hx)]
  -- a point of a piece over the neighbourhood is in a corner
  have hcorner : ∀ p (a : Σ j, Fin (Tp j).numFaces), ∀ w ∈ stdTriangle,
      T.face (φ a) w ∈ T.cuspNhd δ p →
        ∃ n, 1 - δ < stdTriangleCoord n w ∧ 3 / 4 < stdTriangleCoord (n + d a) (Φ a w) := by
    intro p a w hw hx
    obtain ⟨n, -, hn⟩ := IdealTriangulation.exists_corner_of_mem_cuspNhd hw hx
    exact ⟨n, hn, hδd a n w hw hn.le⟩
  -- a point of a side and one of the side over it
  have hside : ∀ p (a : Σ j, Fin (Tp j).numFaces) (m : Fin 3), ∀ s ∈ Ioo (0 : ℝ) 1,
      ∀ x : (G.piece a.1).punctured, (Tp a.1).face a.2 (sidePath m s) = x →
        (G.proj a.1 x : S.carrier) ∈ T.cuspNhd δ p →
          ∃ l, ∃ t ∈ Ioo (0 : ℝ) 1, m = l + d a ∧ Φ a (sidePath l t) = sidePath m s ∧
            T.face (φ a) (sidePath l t) = G.proj a.1 x ∧
            (s < 1 / 2 ∧ 1 - δ ≤ stdTriangleCoord l (sidePath l t) ∨
              ¬s < 1 / 2 ∧ 1 - δ ≤ stdTriangleCoord (l + 1) (sidePath l t)) ∧
            (s < 1 / 2 ↔ t < 1 / 2) := by
    intro p a m s hs x hx hN
    have hms : sidePath m s ∈ stdTriangleSide m := sidePath_image m ▸ mem_image_of_mem _ hs
    obtain ⟨hzK, w, hw, hwz, hwx⟩ := hlift a _ (side_subset_sdiff_vertex m hms).1 x hx
    obtain ⟨n, hn, hn'⟩ := hcorner p a w hw (hwx ▸ hN)
    rw [hwz] at hn'
    obtain ⟨l, hl⟩ : ∃ l, w ∈ stdTriangleSide l := by
      rcases mem_stdTriangle_cases hw with hi | hl | ⟨j, rfl⟩
      · refine absurd (hwz ▸ hΦi a hi) fun hi' => ?_
        obtain ⟨n', hn''⟩ := (show ∃ n', stdTriangleCoord n' (sidePath m s) = 0 from
          ⟨m + 2, by rw [stdTriangleCoord_sidePath, if_neg (by omega), if_neg (by omega)]⟩)
        obtain ⟨a', b', c'⟩ := hi'
        fin_cases n' <;> simp [stdTriangleCoord] at hn'' <;> linarith
      · exact hl
      · exact absurd ⟨_, ((hΦv a j).symm.trans hwz)⟩ hzK.2
    have hm : m = l + d a := by_contra fun hne =>
      (disjoint_stdTriangleSide hne).notMem_of_mem_left hms (hwz ▸ hΦs a l hl)
    rw [← sidePath_image] at hl
    obtain ⟨t, ht, rfl⟩ := hl
    refine ⟨l, t, ht, hm, hwz, hwx, ?_⟩
    have h3 := hδlt.2.trans hδ₀.2.1
    rw [stdTriangleCoord_sidePath] at hn hn'
    split_ifs at hn with e₀ e₁
    · subst e₀
      rw [if_pos hm.symm] at hn'
      refine ⟨.inl ⟨by linarith, ?_⟩, iff_of_true (by linarith) (by linarith)⟩
      rw [stdTriangleCoord_sidePath, if_pos rfl]
      exact hn.le
    · subst e₁
      have : l + 1 + d a ≠ m := fun e => by
        rw [hm, add_right_comm] at e
        exact (show ∀ j : Fin 3, j + 1 ≠ j by decide) _ e
      rw [if_neg this, if_pos (by rw [hm, add_right_comm])] at hn'
      refine ⟨.inr ⟨by linarith, ?_⟩, iff_of_false (by linarith) (by linarith)⟩
      rw [stdTriangleCoord_sidePath, if_neg e₀, if_pos rfl]
      exact hn.le
    · linarith
  refine ⟨δ, hδ, fun p k f z hz x hx hN => ?_, fun p k f m s hs x k' f' m' s' hs' x' hx hx' he hN
    hne => ?_, fun p k f m s hs x F₀ l₀ s₀ hs₀ hb hx hN he => ?_⟩
  · obtain ⟨-, w, hw, rfl, hwx⟩ := hlift ⟨k, f⟩ z hz x hx
    obtain ⟨n, -, hn⟩ := hcorner p ⟨k, f⟩ w hw (hwx ▸ hN)
    exact ⟨_, hn⟩
  · obtain ⟨l, t, ht, hm, hz, hT, hhalf, -⟩ := hside p ⟨k, f⟩ m s hs x hx hN
    obtain ⟨l', t', ht', hm', hz', hT', hhalf', -⟩ :=
      hside p ⟨k', f'⟩ m' s' hs' x' hx' (he ▸ hN)
    have hTT : T.face (φ ⟨k, f⟩) (sidePath l t) = T.face (φ ⟨k', f'⟩) (sidePath l' t') :=
      hT.trans ((congrArg Subtype.val he).trans hT'.symm)
    have hmem : ∀ F l₁ t₁, t₁ ∈ Ioo (0 : ℝ) 1 →
        T.face F (sidePath l₁ t₁) ∈ (T.edge (T.side F l₁)).inner := fun F l₁ t₁ h₁ =>
      (T.face_side F l₁).mapsTo (sidePath_image l₁ ▸ mem_image_of_mem _ h₁)
    have hfg : T.side (φ ⟨k', f'⟩) l' = T.side (φ ⟨k, f⟩) l := by_contra fun hne' =>
      (T.edge_disjoint hne').notMem_of_mem_left (hmem _ _ _ ht') (hTT ▸ hmem _ _ _ ht)
    have hinc : (φ ⟨k, f⟩, l) ≠ (φ ⟨k', f'⟩, l') := fun e => by
      obtain ⟨e₁, rfl⟩ := Prod.mk.inj e
      obtain ⟨rfl, e₂⟩ := Sigma.mk.inj (φ.injective e₁)
      obtain rfl := eq_of_heq e₂
      have := (T.face_side (φ ⟨k, f⟩) l).injOn (sidePath_image l ▸ mem_image_of_mem _ ht)
        (sidePath_image l ▸ mem_image_of_mem _ ht') hTT
      rw [← this, hz] at hz'
      exact hne (by rw [show x = x' from Subtype.ext (hx.symm.trans (hz' ▸ hx'))])
    obtain ⟨e₀, e₁, e₂⟩ := T.sideEnd_opposite (p := (φ ⟨k, f⟩, l)) (q := (φ ⟨k', f'⟩, l'))
      hinc hfg.symm
    dsimp only at e₀ e₁ e₂
    rcases hhalf with ⟨hsl, hc⟩ | ⟨hsl, hc⟩ <;> rcases hhalf' with ⟨hsl', hc'⟩ | ⟨hsl', hc'⟩
    · exact absurd ((T.sideEnd_eq_of_face_eq hδ hfg ht ht' hc hc' hTT).2.2.trans e₁.symm) e₂
    · exact iff_of_true hsl hsl'
    · exact iff_of_false hsl (not_not.2 hsl')
    · exact absurd (e₀.trans (T.sideEnd_eq_of_face_eq hδ hfg ht ht' hc hc' hTT).2.2.symm) e₂
  · obtain ⟨l, t, ht, -, -, hT, -, hst⟩ := hside p ⟨k, f⟩ m s hs x hx hN
    rw [hst]
    have h₀ := (T.face_side F₀ l₀).mapsTo (sidePath_image l₀ ▸ mem_image_of_mem _ hs₀)
    have h₁ := (T.face_side (φ ⟨k, f⟩) l).mapsTo (sidePath_image l ▸ mem_image_of_mem _ ht)
    have hfg : T.side (φ ⟨k, f⟩) l = T.side F₀ l₀ := by_contra fun hne' =>
      (T.edge_disjoint hne').notMem_of_mem_left h₁ (hT.symm ▸ he ▸ h₀)
    obtain ⟨q, hq⟩ := ncard_eq_one.1 (T.ncard_boundary _ hb)
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj ((hq.subset (show (φ ⟨k, f⟩, l) ∈ _ from hfg)).trans
      (hq.subset (show (F₀, l₀) ∈ _ from rfl)).symm)
    rw [e₁, e₂, ← he] at hT
    have hw := (T.face_side F₀ l₀).injOn (sidePath_image l₀ ▸ mem_image_of_mem _ ht)
      (sidePath_image l₀ ▸ mem_image_of_mem _ hs₀) hT
    have := congrArg (stdTriangleCoord (l₀ + 1)) hw
    rw [stdTriangleCoord_sidePath, stdTriangleCoord_sidePath] at this
    simp at this
    rw [this]

end SurfaceGluing.IsCompatible

end Canon
