/-
The parts of a piece glued from two along a prism, the first a union of two.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.JoinedSpine
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.SeamPieces
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.SeamCircles
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedPiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Union
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Coherence

/-!
# The parts of a seamed piece

A piece is glued along a prism from two, the first of them a union.  The surfaces of the second
and of the two halves of the first are parts of that of the piece for the turns of a spine, their
free circles own the triangles on them, and the marks of these circles are those of the piece.

## Main results

* `Piece.IsPrismPiece.exists_seamParts`: **the three parts.**
-/

open Set Function BordismB DefectTQFT TuraevViro PreAbstractSimplicialComplex TuraevViro.Surfaces
open ShortProofs.TuraevViro (IsPart)
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- A part of a part is a part. -/
theorem IsTurnPart.trans {n n₁ n₂ : ℕ} {ι ι₁ ι₂ : Type}
    {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
    {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
    {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
    {S : DiscClosure K P v} {S₁ : DiscClosure K₁ P₁ v₁} {S₂ : DiscClosure K₂ P₂ v₂}
    {i : Fin n₁ → Fin n} {i' : Fin n₂ → Fin n₁} (h : IsTurnPart S S₁ i)
    (h' : IsTurnPart S₁ S₂ i') : IsTurnPart S S₂ (i ∘ i') where
  strictMono := h.strictMono.comp h'.strictMono
  image_mem s hs := by
    rw [← Finset.image_image]
    exact h.image_mem _ (h'.image_mem s hs)
  orientation t :=
    (h.orientation ⟨(i' t.1.1, i' t.1.2.1, i' t.1.2.2), h'.strictMono t.2.1, h'.strictMono t.2.2.1,
      by simpa using h'.image_mem _ t.2.2.2⟩).trans (h'.orientation t)
  full s hs := h'.full s (h.full _ (by rwa [Finset.image_image]))

namespace Pieces

/-- Positive orderings with discs for the free sides. -/
theorem Piece.isTriangleOrder {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M}
    {B : MarkedCurve N} {f : BordismB M N} (P : Piece A B f) :
    IsTriangleOrder P.complex P.orderings :=
  ⟨P.isCoherent_surface.rotate, P.isCoherent_surface.triangle, P.isCoherent_surface.positive,
    P.isCoherent_surface.asymm⟩

open Classical in
/-- A curve of a piece on whose vertices sides of discs start: the other discs are off it. -/
theorem Piece.notMem_curve {M N L : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M}
    {B : MarkedCurve N} {f : BordismB M N} (P : Piece A B f) {E : MarkedCurve L}
    {rim : Fin E.triangulation.numVertices → Fin P.surface.triangulation.numVertices}
    (hrim : IsRim P.complex P.orderings E.triangulation rim)
    {disc : E.Letter → (B.sum A.reverse).Letter}
    (hmark : ∀ l, P.surface.marked (disc l) = rim (E.mark l)) {z : P.complex.Dart}
    {c : (B.sum A.reverse).Letter} (hz : P.surface.closure.toMap.face z = Sum.inr c)
    (hc : ∀ l, disc l ≠ c) : z.1.1 ∉ Set.range rim := by
  obtain ⟨nxt, hnxt, -, hedge⟩ := hrim.exists_successor P.isCoherent_surface
  exact notMem_seam_of_face P.surface.closure
    (edge := fun u w => {u, w} ∈ E.triangulation.faces) (mark := E.mark) (disc := disc)
    (fun u => (hnxt u).imp fun d hd =>
      ⟨(isFree_iff P.isTriangleOrder P.surface.closure d).1 hd.1, hd.2⟩)
    (fun u w huw => (Classical.em (u = w)).imp_right fun hne => hedge u w hne huw)
    E.connected E.letter_mark (fun l => (hmark l).symm) hz hc

variable {M₁ M₂ N₁ N₂ L : BordismB.ClosedOrientedManifold 1} {A₁ : MarkedCurve M₁}
  {A₂ : MarkedCurve M₂} {B₁ : MarkedCurve N₁} {B₂ : MarkedCurve N₂} {E : MarkedCurve L}
  {f₁ : BordismB M₁ N₁} {f₂ : BordismB M₂ N₂} {g : BordismB (N₁.sum N₂) L}
  {X : BordismB (M₁.sum M₂) L} {Y : BordismB (M₁.sum M₂) (N₁.sum N₂)}
  {R : Piece (A₁.sum A₂) E X} {P : Piece (A₁.sum A₂) (B₁.sum B₂) (f₁.sum f₂)}
  {Q : Piece (B₁.sum B₂) E g} {jP : (f₁.sum f₂).carrier → X.carrier} {jQ : g.carrier → X.carrier}
  {jT : PrismSpace 1 (N₁.sum N₂).carrier → X.carrier}
  {gA : Fin P.T.numVertices → Fin R.T.numVertices}
  {gR : Fin Q.T.numVertices → Fin R.T.numVertices} {P₁ : Piece A₁ B₁ f₁} {P₂ : Piece A₂ B₂ f₂}
  {i₁ : Fin P₁.surface.triangulation.numVertices → Fin P.surface.triangulation.numVertices}
  {i₂ : Fin P₂.surface.triangulation.numVertices → Fin P.surface.triangulation.numVertices}

open Classical in
/-- **The three parts of a seamed piece**: they are parts for the turns, their free circles own
the triangles on them, and the marks of these circles are those of the piece. -/
theorem Piece.IsPrismPiece.exists_seamParts (h : Piece.IsPrismPiece R P Q jP jQ jT gA gR)
    {k₁ : (f₁.sum f₂).carrier → Y.carrier}
    {k₂ : (BordismB.cylinder (N₁.sum N₂)).carrier → Y.carrier} {j₁ : Y.carrier → X.carrier}
    (hG₁ : BordismB.IsGluing (f₁.sum f₂) (BordismB.cylinder (N₁.sum N₂)) Y k₁ k₂)
    (hG₂ : BordismB.IsGluing Y g X j₁ jQ) (hjP : jP = j₁ ∘ k₁)
    (hU : Piece.IsUnion P P₁ P₂ i₁ i₂) :
    (IsTurnPart R.surface.closure Q.surface.closure (Q.surfaceMap R gR) ∧
      IsTurnPart R.surface.closure P₁.surface.closure (P.surfaceMap R gA ∘ i₁) ∧
      IsTurnPart R.surface.closure P₂.surface.closure (P.surfaceMap R gA ∘ i₂)) ∧
    ((∀ (e : E.Letter) (z : Q.complex.Dart), Q.surface.closure.toMap.face z = Sum.inr (Sum.inl e) →
        ∀ w, ({Q.surfaceMap R gR z.1.1, Q.surfaceMap R gR z.1.2, w} : Finset _) ∈ R.complex.faces →
          w ∈ Set.range (Q.surfaceMap R gR)) ∧
      (∀ (a : A₁.Letter) (z : P₁.complex.Dart),
        P₁.surface.closure.toMap.face z = Sum.inr (Sum.inr a) → ∀ w,
        ({(P.surfaceMap R gA ∘ i₁) z.1.1, (P.surfaceMap R gA ∘ i₁) z.1.2, w} : Finset _) ∈
            R.complex.faces → w ∈ Set.range (P.surfaceMap R gA ∘ i₁)) ∧
      ∀ (a : A₂.Letter) (z : P₂.complex.Dart),
        P₂.surface.closure.toMap.face z = Sum.inr (Sum.inr a) → ∀ w,
        ({(P.surfaceMap R gA ∘ i₂) z.1.1, (P.surfaceMap R gA ∘ i₂) z.1.2, w} : Finset _) ∈
            R.complex.faces → w ∈ Set.range (P.surfaceMap R gA ∘ i₂)) ∧
    (∀ e : E.Letter,
      R.surface.marked (Sum.inl e) = Q.surfaceMap R gR (Q.surface.marked (Sum.inl e))) ∧
    (∀ a : A₁.Letter, R.surface.marked (Sum.inr (Sum.inl a)) =
      (P.surfaceMap R gA ∘ i₁) (P₁.surface.marked (Sum.inr a))) ∧
    ∀ a : A₂.Letter, R.surface.marked (Sum.inr (Sum.inr a)) =
      (P.surfaceMap R gA ∘ i₂) (P₂.surface.marked (Sum.inr a)) := by
  have hp := h.isPrismGlued
  obtain ⟨hpA, hpR⟩ := h.orderings_of_isGluing hG₁ hG₂ hjP
  have ha : ∀ t ∈ (B₁.sum B₂).triangulation.faces, t.image P.outVertex ∈ P.complex.faces :=
    fun t ht => (P.isRim_outVertex.mem_iff t).2 ht
  have hb : ∀ t ∈ (B₁.sum B₂).triangulation.faces, t.image Q.inVertex ∈ Q.complex.faces :=
    fun t ht => (Q.isRim_inVertex.mem_iff t).2 ht
  have hT := hU.isSumSurface.triangulation
  have hD := hU.isSumSurface.closure
  have fP : IsTurnPart R.surface.closure P.surface.closure (P.surfaceMap R gA) :=
    .of_positive hp.strictMono_left (hp.full_of_rim_left ha) R.isCoherent_surface
      P.isCoherent_surface hpA
  have fQ : IsTurnPart R.surface.closure Q.surface.closure (Q.surfaceMap R gR) :=
    .of_positive hp.strictMono_right (hp.full_of_rim_right hb) R.isCoherent_surface
      Q.isCoherent_surface hpR
  have g₁ : IsTurnPart P.surface.closure P₁.surface.closure i₁ :=
    ⟨hD.left.strictMono, hD.left.image_mem, hD.left.orientation,
      fun s hs => (hT.image_left_mem_iff s).1 hs⟩
  have g₂ : IsTurnPart P.surface.closure P₂.surface.closure i₂ :=
    ⟨hD.right.strictMono, hD.right.image_mem, hD.right.orientation,
      fun s hs => (hT.image_right_mem_iff s).1 hs⟩
  -- a free circle of a half is off the seam
  have hoff : ∀ {z' : P.complex.Dart} {a : (A₁.sum A₂).reverse.Letter},
      P.surface.closure.toMap.face z' = Sum.inr (Sum.inr a) → z'.1.1 ∉ Set.range P.outVertex :=
    fun hz' => P.notMem_curve P.isRim_outVertex (disc := Sum.inl) P.marked_out hz'
      fun l => Sum.inl_ne_inr
  refine ⟨⟨fQ, fP.trans g₁, fP.trans g₂⟩, ⟨fun e z hz w hw => ?_, fun a z hz w hw => ?_,
    fun a z hz w hw => ?_⟩, fun e => ?_, fun a => ?_, fun a => ?_⟩
  · have hz' := Q.notMem_curve Q.isRim_inVertex (disc := Sum.inr) Q.marked_in hz
      fun l => Sum.inr_ne_inl
    obtain ⟨t, -, et⟩ := hp.own_right hz' hw (by simp)
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1
      (et.symm ▸ (by simp : w ∈ ({Q.surfaceMap R gR z.1.1, Q.surfaceMap R gR z.1.2, w} : Finset _)))
    exact ⟨y, hy⟩
  · have hz' := hoff ((TuraevViro.Excision.face_part_disc_iff hD.left _).2 ⟨z, hz, rfl⟩)
    obtain ⟨t, ht, hxt, et⟩ := hp.own_left hz' hw (by simp [IsPart.mapDart])
    obtain ⟨y, hyt, hy⟩ := Finset.mem_image.1 (et.symm ▸ (by simp : w ∈
      ({(P.surfaceMap R gA ∘ i₁) z.1.1, (P.surfaceMap R gA ∘ i₁) z.1.2, w} : Finset _)))
    rcases (hT.faces_iff t).1 ht with ⟨u, -, rfl⟩ | ⟨u, -, rfl⟩
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hyt
      exact ⟨x, hy⟩
    · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hxt
      exact absurd hx.symm (hT.ne _ _)
  · have hz' := hoff ((TuraevViro.Excision.face_part_disc_iff hD.right _).2 ⟨z, hz, rfl⟩)
    obtain ⟨t, ht, hxt, et⟩ := hp.own_left hz' hw (by simp [IsPart.mapDart])
    obtain ⟨y, hyt, hy⟩ := Finset.mem_image.1 (et.symm ▸ (by simp : w ∈
      ({(P.surfaceMap R gA ∘ i₂) z.1.1, (P.surfaceMap R gA ∘ i₂) z.1.2, w} : Finset _)))
    rcases (hT.faces_iff t).1 ht with ⟨u, -, rfl⟩ | ⟨u, -, rfl⟩
    · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hxt
      exact absurd hx (hT.ne _ _)
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hyt
      exact ⟨x, hy⟩
  · rw [R.marked_out, Q.marked_out, h.outVertex_eq]
  · exact (R.marked_in (Sum.inl a)).trans ((h.inVertex_eq _).trans (congrArg (P.surfaceMap R gA)
      ((P.marked_in (Sum.inl a)).symm.trans
        (TuraevViro.Excision.marked_of_part hD.left (Sum.inr a)))))
  · exact (R.marked_in (Sum.inr a)).trans ((h.inVertex_eq _).trans (congrArg (P.surfaceMap R gA)
      ((P.marked_in (Sum.inr a)).symm.trans
        (TuraevViro.Excision.marked_of_part hD.right (Sum.inr a)))))

end Pieces

end ShortProofs.TuraevViroExtended
