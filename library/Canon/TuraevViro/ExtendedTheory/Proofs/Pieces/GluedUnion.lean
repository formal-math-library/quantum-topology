/-
The union of two glued pieces is glued from the two unions.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumOfTriangulation
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.GluedSum
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelUnion
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedPiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.InterchangeDiffeo
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.PrismPiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Union
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnionAssoc
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Value

/-!
# Gluing and union of pieces interchange

A piece is glued from two along a prism when its triangulation consists of theirs and of the
prism over the middle curve.  When a piece is glued in this way from two unions and an isomorphism
carries the two gluings of the summands onto it part by part, its surface is the disjoint union of
the surfaces of the two glued pieces: it is a relabelling of their union, at the same points.

## Main results

* `Piece.IsPrismPiece.exists_isSumSurface`: the glued unions are the union of the glued.
* `Piece.IsPrismPiece.exists_interchange`: the two pieces on the same sentence are relabellings.
-/

open Set Function BordismB DefectTQFT TuraevViro AbstractSimplicialComplex
open ShortProofs.TuraevViro (IsSumTriangulation IsSumSurface)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViro

variable {X X₁ X₂ : Type*} [TopologicalSpace X] [TopologicalSpace X₁] [TopologicalSpace X₂]
  {T T' : TriangulationB X} {T₁ : TriangulationB X₁} {T₂ : TriangulationB X₂}
  {e : X₁ ⊕ X₂ ≃ₜ X} {i₁ : Fin T₁.numVertices → Fin T.numVertices}
  {i₂ : Fin T₂.numVertices → Fin T.numVertices}

/-- The point of a vertex read on an equal triangulation. -/
theorem toHomeomorph_vertex_cast (hT : T' = T) (v : Fin T.numVertices) :
    T'.toHomeomorph (T'.complex.vertex (Fin.cast (congrArg TriangulationB.numVertices hT).symm v)) =
      T.toHomeomorph (T.complex.vertex v) := by
  subst hT
  rfl

/-- The point of a vertex of the first part. -/
theorem IsSumTriangulation.toHomeomorph_left (h : IsSumTriangulation T T₁ T₂ e i₁ i₂)
    (v : Fin T₁.numVertices) :
    T.toHomeomorph (T.complex.vertex (i₁ v)) =
      e (Sum.inl (T₁.toHomeomorph (T₁.complex.vertex v))) := by
  classical
  let x : stdSimplex ℝ (Fin T₁.numVertices) :=
    ⟨_, T₁.complex.realization_subset_stdSimplex (T₁.complex.vertex v).2⟩
  have hxy : (stdSimplex.map i₁ x : Fin T.numVertices → ℝ) = T.complex.vertex (i₁ v) := by
    funext u
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, coe_vertex, Pi.single_apply]
    by_cases hu : u = i₁ v
    · subst hu
      rw [if_pos rfl, Finset.sum_eq_single v
        (fun w hw hne => absurd (h.strictMono_left.injective (Finset.mem_filter.1 hw).2) hne)
        (by simp)]
      exact (congrFun (coe_vertex T₁.complex v) v).trans (Pi.single_eq_same v 1)
    · rw [if_neg hu]
      exact Finset.sum_eq_zero fun w hw => (congrFun (coe_vertex T₁.complex v) w).trans
        (Pi.single_eq_of_ne
        (fun e => hu ((Finset.mem_filter.1 hw).2.symm.trans (congrArg _ e))) _)
  refine Eq.trans ?_ (h.point_left x (T₁.complex.vertex v).2 (hxy ▸ Subtype.coe_prop _))
  exact congrArg T.toHomeomorph (Subtype.ext hxy.symm)

/-- The point of a vertex of the second part. -/
theorem IsSumTriangulation.toHomeomorph_right (h : IsSumTriangulation T T₁ T₂ e i₁ i₂)
    (v : Fin T₂.numVertices) :
    T.toHomeomorph (T.complex.vertex (i₂ v)) =
      e (Sum.inr (T₂.toHomeomorph (T₂.complex.vertex v))) := by
  classical
  let x : stdSimplex ℝ (Fin T₂.numVertices) :=
    ⟨_, T₂.complex.realization_subset_stdSimplex (T₂.complex.vertex v).2⟩
  have hxy : (stdSimplex.map i₂ x : Fin T.numVertices → ℝ) = T.complex.vertex (i₂ v) := by
    funext u
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, coe_vertex, Pi.single_apply]
    by_cases hu : u = i₂ v
    · subst hu
      rw [if_pos rfl, Finset.sum_eq_single v
        (fun w hw hne => absurd (h.strictMono_right.injective (Finset.mem_filter.1 hw).2) hne)
        (by simp)]
      exact (congrFun (coe_vertex T₂.complex v) v).trans (Pi.single_eq_same v 1)
    · rw [if_neg hu]
      exact Finset.sum_eq_zero fun w hw => (congrFun (coe_vertex T₂.complex v) w).trans
        (Pi.single_eq_of_ne
        (fun e => hu ((Finset.mem_filter.1 hw).2.symm.trans (congrArg _ e))) _)
  refine Eq.trans ?_ (h.point_right x (T₂.complex.vertex v).2 (hxy ▸ Subtype.coe_prop _))
  exact congrArg T.toHomeomorph (Subtype.ext hxy.symm)

/-- Vertices at one point are equal. -/
theorem eq_of_toHomeomorph_vertex {v w : Fin T.numVertices}
    (h : T.toHomeomorph (T.complex.vertex v) = T.toHomeomorph (T.complex.vertex w)) : v = w :=
  by_contra fun hne => by
    have := congrFun (congrArg Subtype.val (T.toHomeomorph.injective h)) v
    classical
    rw [vertex_apply, vertex_apply, if_pos rfl, if_neg hne] at this
    exact one_ne_zero this

end ShortProofs.TuraevViro

namespace DefectTQFT.FullEndsTriangulation

variable {m : ℕ} {M N : BordismB.ClosedOrientedManifold m} {W : BordismB M N}
  {T₀ : TriangulationB M.carrier} {T₁ : TriangulationB N.carrier}
  (A : FullEndsTriangulation W T₀ T₁)

/-- The point of a vertex of the incoming end. -/
theorem toHomeomorph_vertex₀ (u : Fin T₀.numVertices) :
    A.T.toHomeomorph (A.T.complex.vertex (A.ι₀ u)) =
      W.inEnd (T₀.toHomeomorph (T₀.complex.vertex u)) := by
  classical
  exact A.apply₀ _ _ fun v => by simp [vertex_apply, A.strictMono₀.injective.eq_iff]

/-- The point of a vertex of the outgoing end. -/
theorem toHomeomorph_vertex₁ (u : Fin T₁.numVertices) :
    A.T.toHomeomorph (A.T.complex.vertex (A.ι₁ u)) =
      W.outEnd (T₁.toHomeomorph (T₁.complex.vertex u)) := by
  classical
  exact A.apply₁ _ _ fun v => by simp [vertex_apply, A.strictMono₁.injective.eq_iff]

end DefectTQFT.FullEndsTriangulation

namespace ShortProofs.TuraevViroExtended.Pieces.Piece

open ShortProofs.TuraevViro (eq_of_toHomeomorph_vertex)

variable {L L' M M' N N' : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve L}
  {A' : MarkedCurve L'} {B : MarkedCurve M} {B' : MarkedCurve M'} {E : MarkedCurve N}
  {E' : MarkedCurve N'} {f : BordismB L M} {f' : BordismB L' M'} {g : BordismB M N}
  {g' : BordismB M' N'} {h : BordismB L N} {h' : BordismB L' N'}
  {k : BordismB (L.sum L') (N.sum N')}

/-- The point of a vertex of the incoming curve on the surface. -/
theorem toHomeomorph_inVertex (P : Piece A B f) (u : Fin A.triangulation.numVertices) :
    P.surface.triangulation.toHomeomorph
        (P.surface.triangulation.complex.vertex (P.inVertex u)) =
      f.inEnd (A.triangulation.toHomeomorph (A.triangulation.complex.vertex u)) :=
  (ShortProofs.TuraevViro.toHomeomorph_vertex_cast P.surface_triangulation _).trans
    (P.toHomeomorph_vertex₀ u)

/-- The point of a vertex of the outgoing curve on the surface. -/
theorem toHomeomorph_outVertex (P : Piece A B f) (u : Fin B.triangulation.numVertices) :
    P.surface.triangulation.toHomeomorph
        (P.surface.triangulation.complex.vertex (P.outVertex u)) =
      f.outEnd (B.triangulation.toHomeomorph (B.triangulation.complex.vertex u)) :=
  (ShortProofs.TuraevViro.toHomeomorph_vertex_cast P.surface_triangulation _).trans
    (P.toHomeomorph_vertex₁ u)

namespace IsUnion

variable {U : Piece (A.sum A') (B.sum B') (f.sum f')} {P : Piece A B f} {P' : Piece A' B' f'}
  {i₁ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
  {i₂ : Fin P'.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}

/-- The incoming curve of the first piece in that of a union. -/
theorem inVertex_left (hU : IsUnion U P P' i₁ i₂) (u : Fin A.triangulation.numVertices) :
    U.inVertex (inlV u) = i₁ (P.inVertex u) :=
  eq_of_toHomeomorph_vertex ((U.toHomeomorph_inVertex _).trans
    (((hU.isSumSurface.triangulation.toHomeomorph_left _).trans
      ((congrArg Sum.inl (P.toHomeomorph_inVertex u)).trans (congrArg (f.sum f').inEnd
        ((isSumTriangulation_sum A.triangulation A'.triangulation).toHomeomorph_left
          u).symm))).symm))

/-- The incoming curve of the second piece in that of a union. -/
theorem inVertex_right (hU : IsUnion U P P' i₁ i₂) (u : Fin A'.triangulation.numVertices) :
    U.inVertex (inrV u) = i₂ (P'.inVertex u) :=
  eq_of_toHomeomorph_vertex ((U.toHomeomorph_inVertex _).trans
    (((hU.isSumSurface.triangulation.toHomeomorph_right _).trans
      ((congrArg Sum.inr (P'.toHomeomorph_inVertex u)).trans (congrArg (f.sum f').inEnd
        ((isSumTriangulation_sum A.triangulation A'.triangulation).toHomeomorph_right
          u).symm))).symm))

/-- The outgoing curve of the first piece in that of a union. -/
theorem outVertex_left (hU : IsUnion U P P' i₁ i₂) (u : Fin B.triangulation.numVertices) :
    U.outVertex (inlV u) = i₁ (P.outVertex u) :=
  eq_of_toHomeomorph_vertex ((U.toHomeomorph_outVertex _).trans
    (((hU.isSumSurface.triangulation.toHomeomorph_left _).trans
      ((congrArg Sum.inl (P.toHomeomorph_outVertex u)).trans (congrArg (f.sum f').outEnd
        ((isSumTriangulation_sum B.triangulation B'.triangulation).toHomeomorph_left
          u).symm))).symm))

/-- The outgoing curve of the second piece in that of a union. -/
theorem outVertex_right (hU : IsUnion U P P' i₁ i₂) (u : Fin B'.triangulation.numVertices) :
    U.outVertex (inrV u) = i₂ (P'.outVertex u) :=
  eq_of_toHomeomorph_vertex ((U.toHomeomorph_outVertex _).trans
    (((hU.isSumSurface.triangulation.toHomeomorph_right _).trans
      ((congrArg Sum.inr (P'.toHomeomorph_outVertex u)).trans (congrArg (f.sum f').outEnd
        ((isSumTriangulation_sum B.triangulation B'.triangulation).toHomeomorph_right
          u).symm))).symm))

end IsUnion

variable {R : Piece A E h} {P : Piece A B f} {Q : Piece B E g} {R' : Piece A' E' h'}
  {P' : Piece A' B' f'} {Q' : Piece B' E' g'} {G : Piece (A.sum A') (E.sum E') k}
  {U : Piece (A.sum A') (B.sum B') (f.sum f')} {W : Piece (B.sum B') (E.sum E') (g.sum g')}
  {jP : f.carrier → h.carrier} {jQ : g.carrier → h.carrier}
  {jT : PrismSpace 1 M.carrier → h.carrier} {gA : Fin P.T.numVertices → Fin R.T.numVertices}
  {gR : Fin Q.T.numVertices → Fin R.T.numVertices} {jP' : f'.carrier → h'.carrier}
  {jQ' : g'.carrier → h'.carrier} {jT' : PrismSpace 1 M'.carrier → h'.carrier}
  {gA' : Fin P'.T.numVertices → Fin R'.T.numVertices}
  {gR' : Fin Q'.T.numVertices → Fin R'.T.numVertices} {JP : (f.sum f').carrier → k.carrier}
  {JQ : (g.sum g').carrier → k.carrier} {JT : PrismSpace 1 (M.sum M').carrier → k.carrier}
  {GA : Fin U.T.numVertices → Fin G.T.numVertices}
  {GR : Fin W.T.numVertices → Fin G.T.numVertices}
  {i₁ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
  {i₂ : Fin P'.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
  {l₁ : Fin Q.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
  {l₂ : Fin Q'.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}

namespace IsPrismPiece

/-- **The glued unions are the union of the glued.** -/
theorem exists_isSumSurface (hG : IsPrismPiece G U W JP JQ JT GA GR)
    (hR : IsPrismPiece R P Q jP jQ jT gA gR) (hR' : IsPrismPiece R' P' Q' jP' jQ' jT' gA' gR')
    (hU : IsUnion U P P' i₁ i₂) (hW : IsUnion W Q Q' l₁ l₂)
    (Φ : CollarDiffeo (h.sum h') k) (hP : ∀ x, Φ (Sum.inl (jP x)) = JP (Sum.inl x))
    (hP' : ∀ x, Φ (Sum.inr (jP' x)) = JP (Sum.inr x))
    (hQ : ∀ x, Φ (Sum.inl (jQ x)) = JQ (Sum.inl x))
    (hQ' : ∀ x, Φ (Sum.inr (jQ' x)) = JQ (Sum.inr x))
    (hT : ∀ t y, Φ (Sum.inl (jT (toPrismSpace 1 M.carrier (t, y)))) =
      JT (toPrismSpace 1 (M.sum M').carrier (t, Sum.inl y)))
    (hT' : ∀ t y, Φ (Sum.inr (jT' (toPrismSpace 1 M'.carrier (t, y)))) =
      JT (toPrismSpace 1 (M.sum M').carrier (t, Sum.inr y))) :
    ∃ F F', IsSumSurface G.surface R.surface R'.surface Φ.toDiffeomorph F F'
        leftLetter rightLetter ∧
      (∀ x, F (P.surfaceMap R gA x) = U.surfaceMap G GA (i₁ x)) ∧
      (∀ y, F (Q.surfaceMap R gR y) = W.surfaceMap G GR (l₁ y)) ∧
      (∀ x, F' (P'.surfaceMap R' gA' x) = U.surfaceMap G GA (i₂ x)) ∧
      ∀ y, F' (Q'.surfaceMap R' gR' y) = W.surfaceMap G GR (l₂ y) := by
  obtain ⟨F, F', hsum, h₁, h₂, h₃, h₄⟩ := hG.isPrismGlued.exists_isSumTriangulation
    hR.isPrismGlued hR'.isPrismGlued hU.isSumSurface.triangulation hW.isSumSurface.triangulation
    (isSumTriangulation_sum B.triangulation B'.triangulation) hU.outVertex_left hW.inVertex_left
    hU.outVertex_right hW.inVertex_right Φ.toDiffeomorph.toHomeomorph hP hP' hQ hQ' hT hT'
  refine ⟨F, F', ShortProofs.TuraevViro.isSumSurface_of_isSumTriangulation hsum Φ.preserves
    bijective_letters (fun c => ?_) (fun c => ?_), h₁, h₂, h₃, h₄⟩
  · obtain ⟨ε, hε, hi⟩ := Φ.inCollar
    obtain ⟨δ, hδ, ho⟩ := Φ.outCollar
    rcases c with c | c
    · exact ho (⟨0, le_rfl⟩, Sum.inl (E.point c)) hδ
    · exact hi (⟨0, le_rfl⟩, Sum.inl (A.point c)) hε
  · obtain ⟨ε, hε, hi⟩ := Φ.inCollar
    obtain ⟨δ, hδ, ho⟩ := Φ.outCollar
    rcases c with c | c
    · exact ho (⟨0, le_rfl⟩, Sum.inr (E'.point c)) hδ
    · exact hi (⟨0, le_rfl⟩, Sum.inr (A'.point c)) hε

/-- **Gluing and union interchange**: the union of the glued pieces is the glued piece of the
unions with the vertices renumbered, at the same points and in the same order on the circles. -/
theorem exists_interchange (hG : IsPrismPiece G U W JP JQ JT GA GR)
    (hR : IsPrismPiece R P Q jP jQ jT gA gR) (hR' : IsPrismPiece R' P' Q' jP' jQ' jT' gA' gR')
    (hU : IsUnion U P P' i₁ i₂) (hW : IsUnion W Q Q' l₁ l₂)
    {V : Piece (A.sum A') (E.sum E') (h.sum h')}
    {m₁ : Fin R.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
    {m₂ : Fin R'.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
    (hV : IsUnion V R R' m₁ m₂)
    (Φ : CollarDiffeo (h.sum h') k) (hP : ∀ x, Φ (Sum.inl (jP x)) = JP (Sum.inl x))
    (hP' : ∀ x, Φ (Sum.inr (jP' x)) = JP (Sum.inr x))
    (hQ : ∀ x, Φ (Sum.inl (jQ x)) = JQ (Sum.inl x))
    (hQ' : ∀ x, Φ (Sum.inr (jQ' x)) = JQ (Sum.inr x))
    (hT : ∀ t y, Φ (Sum.inl (jT (toPrismSpace 1 M.carrier (t, y)))) =
      JT (toPrismSpace 1 (M.sum M').carrier (t, Sum.inl y)))
    (hT' : ∀ t y, Φ (Sum.inr (jT' (toPrismSpace 1 M'.carrier (t, y)))) =
      JT (toPrismSpace 1 (M.sum M').carrier (t, Sum.inr y))) :
    ∃ σ : Fin V.surface.triangulation.numVertices ≃ Fin G.surface.triangulation.numVertices,
      IsSumSurface G.surface R.surface R'.surface Φ.toDiffeomorph (σ ∘ m₁) (σ ∘ m₂)
        leftLetter rightLetter ∧
      ((∀ x, σ (m₁ (P.surfaceMap R gA x)) = U.surfaceMap G GA (i₁ x)) ∧
        (∀ y, σ (m₁ (Q.surfaceMap R gR y)) = W.surfaceMap G GR (l₁ y)) ∧
        (∀ x, σ (m₂ (P'.surfaceMap R' gA' x)) = U.surfaceMap G GA (i₂ x)) ∧
        ∀ y, σ (m₂ (Q'.surfaceMap R' gR' y)) = W.surfaceMap G GR (l₂ y)) ∧
      IsRelabelling V.surface.closure G.surface.closure σ (Equiv.refl _) ∧
      SurfaceTriangulation.IsCircleMap V.surface G.surface σ ∧
      ∀ (x : stdSimplex ℝ (Fin V.surface.triangulation.numVertices))
        (hx : (x : Fin V.surface.triangulation.numVertices → ℝ) ∈
          V.surface.triangulation.complex.stdRealization)
        (hy : (stdSimplex.map σ x : Fin G.surface.triangulation.numVertices → ℝ) ∈
          G.surface.triangulation.complex.stdRealization),
        G.surface.triangulation.toHomeomorph ⟨_, hy⟩ =
          Φ (V.surface.triangulation.toHomeomorph ⟨_, hx⟩) := by
  obtain ⟨F, F', hF, k₁, k₂, k₃, k₄⟩ := hG.exists_isSumSurface hR hR' hU hW Φ hP hP' hQ hQ' hT hT'
  let hv := hV.isSumSurface
  let σ := (Equiv.ofBijective _ hv.closure.bijective_vert).symm.trans
    (Equiv.ofBijective _ hF.closure.bijective_vert)
  have h₁ : ∀ x, σ (m₁ x) = F x := fun x =>
    congrArg (Sum.elim F F') ((Equiv.ofBijective _ hv.closure.bijective_vert).symm_apply_apply
      (Sum.inl x))
  have h₂ : ∀ x, σ (m₂ x) = F' x := fun x =>
    congrArg (Sum.elim F F') ((Equiv.ofBijective _ hv.closure.bijective_vert).symm_apply_apply
      (Sum.inr x))
  have e₁ : σ ∘ m₁ = F := funext h₁
  have e₂ : σ ∘ m₂ = F' := funext h₂
  have hpt := hv.triangulation.point_map (σ := σ) (Φ := fun x => Φ x)
    (e₁ ▸ hF.triangulation.point_left) (e₂ ▸ hF.triangulation.point_right)
  have hmem : ∀ s ∈ V.surface.triangulation.faces, s.image σ ∈ G.surface.triangulation.faces := by
    intro s hs
    rw [hF.triangulation.faces_iff]
    rcases (hv.triangulation.faces_iff s).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact Or.inl ⟨t, ht, by rw [Finset.image_image, e₁]⟩
    · exact Or.inr ⟨t, ht, by rw [Finset.image_image, e₂]⟩
  have hcp : ∀ x y, V.surface.IsCirclePoint x y →
      G.surface.IsCirclePoint (stdSimplex.map σ x) y := by
    rintro x y ⟨hx, he⟩
    refine ⟨ShortProofs.TuraevViro.map_mem_of_image_mem σ.injective hmem x hx, ?_⟩
    rw [hpt x hx _, he]
    obtain ⟨ε, hε, hi⟩ := Φ.inCollar
    obtain ⟨δ, hδ, ho⟩ := Φ.outCollar
    rcases y with y | y
    · exact ho (⟨0, le_rfl⟩, y) hδ
    · exact hi (⟨0, le_rfl⟩, y) hε
  refine ⟨σ, e₁.symm ▸ e₂.symm ▸ hF, ⟨fun x => (h₁ _).trans (k₁ x), fun y => (h₁ _).trans (k₂ y),
    fun x => (h₂ _).trans (k₃ x), fun y => (h₂ _).trans (k₄ y)⟩, ?_, ⟨?_, hcp⟩, hpt⟩
  · refine IsRelabelling.union (σ₁ := Equiv.refl _) (e₁ := Equiv.refl _) (σ₂ := Equiv.refl _)
      (e₂ := Equiv.refl _) hv.closure hF.closure h₁ h₂ (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · exact ⟨fun a b _ => Iff.rfl, fun d d' hd => by
        obtain rfl : d' = d := Subtype.ext hd
        rfl, fun a => rfl⟩
    · exact ⟨fun a b _ => Iff.rfl, fun d d' hd => by
        obtain rfl : d' = d := Subtype.ext hd
        rfl, fun a => rfl⟩
  · intro a ha c hc hac
    obtain ⟨φ, hφ⟩ := agreeOnCircles_surface (f := h.sum h') (g := k) V G
      ⟨ha.choose_spec.choose⟩
    have key : ∀ v, V.surface.OnCircles {v} → σ v = φ v := fun v hv => by
      obtain ⟨y, hy⟩ := ShortProofs.TuraevViro.exists_isCirclePoint_vertex hv
      have := (hcp _ _ hy).unique (hφ.2 _ _ hy)
      rw [stdSimplex.map_vertex, stdSimplex.map_vertex] at this
      by_contra hne
      have h0 := congrFun (congrArg DFunLike.coe this) (σ v)
      simp [stdSimplex.vertex, hne] at h0
    rw [key a ha, key c hc]
    exact hφ.1 ha hc hac

/-- **Interchange for pieces glued with cylinders between**: the glued piece of two unions is a
relabelling of the union of the glued pieces along the interchange isomorphism. -/
theorem exists_interchange_glue {P : Piece A B f} {Q : Piece B E g} {P' : Piece A' B' f'}
    {Q' : Piece B' E' g'}
    {R : Piece A E (BordismB.glue (BordismB.glue f (BordismB.cylinder M)) g)}
    {R' : Piece A' E' (BordismB.glue (BordismB.glue f' (BordismB.cylinder M')) g')}
    {G : Piece (A.sum A') (E.sum E')
      (BordismB.glue (BordismB.glue (f.sum f') (BordismB.cylinder (M.sum M'))) (g.sum g'))}
    {gA : Fin P.T.numVertices → Fin R.T.numVertices}
    {gR : Fin Q.T.numVertices → Fin R.T.numVertices}
    {gA' : Fin P'.T.numVertices → Fin R'.T.numVertices}
    {gR' : Fin Q'.T.numVertices → Fin R'.T.numVertices}
    {GA : Fin U.T.numVertices → Fin G.T.numVertices}
    {GR : Fin W.T.numVertices → Fin G.T.numVertices}
    {i₁ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    {i₂ : Fin P'.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    {l₁ : Fin Q.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
    {l₂ : Fin Q'.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
    (hG : IsPrismPiece G U W (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder (M.sum M'))) GA GR)
    (hR : IsPrismPiece R P Q (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder M)) gA gR)
    (hR' : IsPrismPiece R' P' Q' (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder M')) gA' gR')
    (hU : IsUnion U P P' i₁ i₂) (hW : IsUnion W Q Q' l₁ l₂) {V : Piece (A.sum A') (E.sum E')
      ((BordismB.glue (BordismB.glue f (BordismB.cylinder M)) g).sum
        (BordismB.glue (BordismB.glue f' (BordismB.cylinder M')) g'))}
    {m₁ : Fin R.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
    {m₂ : Fin R'.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
    (hV : IsUnion V R R' m₁ m₂) :
    ∃ σ : Fin V.surface.triangulation.numVertices ≃ Fin G.surface.triangulation.numVertices,
      IsSumSurface G.surface R.surface R'.surface (interchangeDiffeo f f' g g').toDiffeomorph
        (σ ∘ m₁) (σ ∘ m₂) leftLetter rightLetter ∧
      ((∀ x, σ (m₁ (P.surfaceMap R gA x)) = U.surfaceMap G GA (i₁ x)) ∧
        (∀ y, σ (m₁ (Q.surfaceMap R gR y)) = W.surfaceMap G GR (l₁ y)) ∧
        (∀ x, σ (m₂ (P'.surfaceMap R' gA' x)) = U.surfaceMap G GA (i₂ x)) ∧
        ∀ y, σ (m₂ (Q'.surfaceMap R' gR' y)) = W.surfaceMap G GR (l₂ y)) ∧
      IsRelabelling V.surface.closure G.surface.closure σ (Equiv.refl _) ∧
      SurfaceTriangulation.IsCircleMap V.surface G.surface σ ∧
      ∀ (x : stdSimplex ℝ (Fin V.surface.triangulation.numVertices))
        (hx : (x : Fin V.surface.triangulation.numVertices → ℝ) ∈
          V.surface.triangulation.complex.stdRealization)
        (hy : (stdSimplex.map σ x : Fin G.surface.triangulation.numVertices → ℝ) ∈
          G.surface.triangulation.complex.stdRealization),
        G.surface.triangulation.toHomeomorph ⟨_, hy⟩ =
          interchangeDiffeo f f' g g' (V.surface.triangulation.toHomeomorph ⟨_, hx⟩) :=
  hG.exists_interchange hR hR' hU hW hV (interchangeDiffeo f f' g g')
    (fun x => interchangeDiffeo_glueL_glueL f f' g g' (Sum.inl x))
    (fun x => interchangeDiffeo_glueL_glueL f f' g g' (Sum.inr x))
    (fun x => interchangeDiffeo_glueR f f' g g' (Sum.inl x))
    (fun x => interchangeDiffeo_glueR f f' g g' (Sum.inr x))
    (interchangeDiffeo_prism_left f f' g g') (interchangeDiffeo_prism_right f f' g g')

end IsPrismPiece

end ShortProofs.TuraevViroExtended.Pieces.Piece

end
