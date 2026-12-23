/-
The two unions of three pieces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.MergedKeys
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Regroup
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelUnion
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Union

/-!
# Associativity of unions of pieces

The union of three pieces in one grouping has the vertices of that in the other in the same
order, at the same points up to regrouping the surfaces, and its surface closed by discs is the
union of the first two and the third.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.Piece.IsUnion.exists_assoc`: associativity.
-/

universe w v u

open Set Function CategoryTheory TensorCat BordismB DefectTQFT TuraevViro
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViro

/-- A map of vertices carries the points of a union when it does those of the two parts. -/
theorem IsSumTriangulation.point_map {X X₁ X₂ Z : Type*} [TopologicalSpace X] [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace Z] {T : TriangulationB X} {T₁ : TriangulationB X₁}
    {T₂ : TriangulationB X₂} {e : X₁ ⊕ X₂ ≃ₜ X} {i₁ : Fin T₁.numVertices → Fin T.numVertices}
    {i₂ : Fin T₂.numVertices → Fin T.numVertices} (h : IsSumTriangulation T T₁ T₂ e i₁ i₂)
    {S : TriangulationB Z} {σ : Fin T.numVertices → Fin S.numVertices} {Φ : X → Z}
    (h₁ : ∀ (x : stdSimplex ℝ (Fin T₁.numVertices))
      (hx : (x : Fin T₁.numVertices → ℝ) ∈ T₁.complex.stdRealization)
      (hy : (stdSimplex.map (σ ∘ i₁) x : Fin S.numVertices → ℝ) ∈ S.complex.stdRealization),
      S.toHomeomorph ⟨_, hy⟩ = Φ (e (Sum.inl (T₁.toHomeomorph ⟨_, hx⟩))))
    (h₂ : ∀ (x : stdSimplex ℝ (Fin T₂.numVertices))
      (hx : (x : Fin T₂.numVertices → ℝ) ∈ T₂.complex.stdRealization)
      (hy : (stdSimplex.map (σ ∘ i₂) x : Fin S.numVertices → ℝ) ∈ S.complex.stdRealization),
      S.toHomeomorph ⟨_, hy⟩ = Φ (e (Sum.inr (T₂.toHomeomorph ⟨_, hx⟩))))
    (x : stdSimplex ℝ (Fin T.numVertices))
    (hx : (x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization)
    (hy : (stdSimplex.map σ x : Fin S.numVertices → ℝ) ∈ S.complex.stdRealization) :
    S.toHomeomorph ⟨_, hy⟩ = Φ (T.toHomeomorph ⟨_, hx⟩) := by
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
  rcases (h.faces_iff s).1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · obtain ⟨z, hz, hzx⟩ := exists_map_eq_of_vanishes h.strictMono_left.injective hxs
    obtain rfl : stdSimplex.map i₁ z = x := Subtype.ext hzx
    have e : stdSimplex.map σ (stdSimplex.map i₁ z) = stdSimplex.map (σ ∘ i₁) z :=
      stdSimplex.map_comp_apply _ _ _
    rw [h.point_left z (mem_iUnion₂.2 ⟨t, ht, hz⟩) hx, ← h₁ z _ (e ▸ hy)]
    exact congrArg S.toHomeomorph (Subtype.ext (congrArg DFunLike.coe e))
  · obtain ⟨z, hz, hzx⟩ := exists_map_eq_of_vanishes h.strictMono_right.injective hxs
    obtain rfl : stdSimplex.map i₂ z = x := Subtype.ext hzx
    have e : stdSimplex.map σ (stdSimplex.map i₂ z) = stdSimplex.map (σ ∘ i₂) z :=
      stdSimplex.map_comp_apply _ _ _
    rw [h.point_right z (mem_iUnion₂.2 ⟨t, ht, hz⟩) hx, ← h₂ z _ (e ▸ hy)]
    exact congrArg S.toHomeomorph (Subtype.ext (congrArg DFunLike.coe e))

/-- Points carried into a part and then into the whole. -/
theorem point_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {T : TriangulationB X} {U : TriangulationB Y} {S : TriangulationB Z}
    {f : Fin T.numVertices → Fin U.numVertices} (hf : Function.Injective f)
    (hmem : ∀ s ∈ T.faces, s.image f ∈ U.faces) {g : Fin U.numVertices → Fin S.numVertices}
    {Φ : X → Y} {Ψ : Y → Z}
    (hΦ : ∀ (x : stdSimplex ℝ (Fin T.numVertices))
      (hx : (x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization)
      (hy : (stdSimplex.map f x : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization),
      U.toHomeomorph ⟨_, hy⟩ = Φ (T.toHomeomorph ⟨_, hx⟩))
    (hΨ : ∀ (x : stdSimplex ℝ (Fin U.numVertices))
      (hx : (x : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization)
      (hy : (stdSimplex.map g x : Fin S.numVertices → ℝ) ∈ S.complex.stdRealization),
      S.toHomeomorph ⟨_, hy⟩ = Ψ (U.toHomeomorph ⟨_, hx⟩))
    (x : stdSimplex ℝ (Fin T.numVertices))
    (hx : (x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization)
    (hy : (stdSimplex.map (g ∘ f) x : Fin S.numVertices → ℝ) ∈ S.complex.stdRealization) :
    S.toHomeomorph ⟨_, hy⟩ = Ψ (Φ (T.toHomeomorph ⟨_, hx⟩)) := by
  obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
  have hm : (stdSimplex.map f x : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization :=
    mem_iUnion₂.2 ⟨_, hmem s hs, map_mem_closedFace hf hxs⟩
  have e : stdSimplex.map g (stdSimplex.map f x) = stdSimplex.map (g ∘ f) x :=
    stdSimplex.map_comp_apply _ _ _
  rw [← hΦ x hx hm, ← hΨ _ hm (e.symm ▸ hy)]
  exact congrArg S.toHomeomorph (Subtype.ext (congrArg DFunLike.coe e.symm))

end ShortProofs.TuraevViro

namespace ShortProofs.TuraevViroExtended.Pieces

open ShortProofs.TuraevViro (circleKey endLabel IsDisjointUnion)

variable {M N M' N' M'' N'' : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M}
  {B : MarkedCurve N} {A' : MarkedCurve M'} {B' : MarkedCurve N'} {A'' : MarkedCurve M''}
  {B'' : MarkedCurve N''} {f : BordismB M N} {f' : BordismB M' N'} {f'' : BordismB M'' N''}

/-- The letters of the union of the first two among those of the three grouped to the right. -/
def pairLetter : ((B.sum B').sum (A.sum A').reverse).Letter →
    ((B.sum (B'.sum B'')).sum (A.sum (A'.sum A'')).reverse).Letter :=
  Sum.map (Sum.map id Sum.inl) (Sum.map id Sum.inl)

/-- The letters of the three pieces in the two groupings. -/
def assocLetter : (((B.sum B').sum B'').sum ((A.sum A').sum A'').reverse).Letter ≃
    ((B.sum (B'.sum B'')).sum (A.sum (A'.sum A'')).reverse).Letter :=
  Equiv.sumCongr (Equiv.sumAssoc B.Letter B'.Letter B''.Letter)
    (Equiv.sumAssoc A.Letter A'.Letter A''.Letter)

namespace Piece.IsUnion

variable {U : Piece (A.sum A') (B.sum B') (f.sum f')} {P : Piece A B f} {Q : Piece A' B' f'}
  {R : Piece A'' B'' f''}
  {a₁ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
  {a₂ : Fin Q.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}

/-- The key of a vertex of the first piece in a union. -/
theorem circleKey_left (h : IsUnion U P Q a₁ a₂)
    (x : Fin P.surface.triangulation.numVertices) :
    circleKey U.surface endLabel (a₁ x) = circleKey P.surface endLabel x := by
  let ν₁ : (N.sum M.reverse).carrier → ((N.sum N').sum (M.sum M').reverse).carrier :=
    Sum.map Sum.inl Sum.inl
  let ν₂ : (N'.sum M'.reverse).carrier → ((N.sum N').sum (M.sum M').reverse).carrier :=
    Sum.map Sum.inr Sum.inr
  have e₁ : endLabel ∘ ν₁ = endLabel := funext fun y => by cases y <;> rfl
  have e₂ : endLabel ∘ ν₂ = endLabel := funext fun y => by cases y <;> rfl
  have key := h.isSumSurface.circleKey_left (π := endLabel) (ν₁ := ν₁) (ν₂ := ν₂)
    (fun y => (ShortProofs.TuraevViro.outCollar_bendIn_sum_left f f' _ y).symm)
    (fun y => (ShortProofs.TuraevViro.outCollar_bendIn_sum_right f f' _ y).symm)
    (ShortProofs.TuraevViro.surjective_regroup _ _ _ _)
    (fun x y => by rw [e₁, e₂]; exact h.lt_iff x y) x
  rwa [e₁] at key

/-- The key of a vertex of the second piece in a union. -/
theorem circleKey_right (h : IsUnion U P Q a₁ a₂)
    (y : Fin Q.surface.triangulation.numVertices) :
    circleKey U.surface endLabel (a₂ y) = circleKey Q.surface endLabel y := by
  let ν₁ : (N.sum M.reverse).carrier → ((N.sum N').sum (M.sum M').reverse).carrier :=
    Sum.map Sum.inl Sum.inl
  let ν₂ : (N'.sum M'.reverse).carrier → ((N.sum N').sum (M.sum M').reverse).carrier :=
    Sum.map Sum.inr Sum.inr
  have e₁ : endLabel ∘ ν₁ = endLabel := funext fun y => by cases y <;> rfl
  have e₂ : endLabel ∘ ν₂ = endLabel := funext fun y => by cases y <;> rfl
  have key := h.isSumSurface.circleKey_right (π := endLabel) (ν₁ := ν₁) (ν₂ := ν₂)
    (fun y => (ShortProofs.TuraevViro.outCollar_bendIn_sum_left f f' _ y).symm)
    (fun y => (ShortProofs.TuraevViro.outCollar_bendIn_sum_right f f' _ y).symm)
    (ShortProofs.TuraevViro.surjective_regroup _ _ _ _)
    (fun x y => by rw [e₁, e₂]; exact h.lt_iff x y) y
  rwa [e₂] at key

variable {V : Piece ((A.sum A').sum A'') ((B.sum B').sum B'') ((f.sum f').sum f'')}
  {c₁ : Fin U.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
  {c₂ : Fin R.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
  {U' : Piece (A'.sum A'') (B'.sum B'') (f'.sum f'')}
  {b₂ : Fin Q.surface.triangulation.numVertices → Fin U'.surface.triangulation.numVertices}
  {b₃ : Fin R.surface.triangulation.numVertices → Fin U'.surface.triangulation.numVertices}
  {V' : Piece (A.sum (A'.sum A'')) (B.sum (B'.sum B'')) (f.sum (f'.sum f''))}
  {d₁ : Fin P.surface.triangulation.numVertices → Fin V'.surface.triangulation.numVertices}
  {d₅ : Fin U'.surface.triangulation.numVertices → Fin V'.surface.triangulation.numVertices}

/-- **The two unions of three pieces** have their vertices in the same order and at the same
points, and either is the union of the union of the first two with the third. -/
theorem exists_assoc (hU : IsUnion U P Q a₁ a₂) (hV : IsUnion V U R c₁ c₂)
    (hU' : IsUnion U' Q R b₂ b₃) (hV' : IsUnion V' P U' d₁ d₅) :
    ∃ σ : Fin V.surface.triangulation.numVertices ≃ Fin V'.surface.triangulation.numVertices,
      StrictMono σ ∧ (∀ x, σ (c₁ (a₁ x)) = d₁ x) ∧ (∀ y, σ (c₁ (a₂ y)) = d₅ (b₂ y)) ∧
      (∀ z, σ (c₂ z) = d₅ (b₃ z)) ∧
      IsDisjointUnion V'.surface.closure U.surface.closure R.surface.closure (σ ∘ c₁) (d₅ ∘ b₃)
        pairLetter (rightLetter ∘ rightLetter) ∧
      IsRelabelling V.surface.closure V'.surface.closure σ assocLetter ∧
      ∀ (x : stdSimplex ℝ (Fin V.surface.triangulation.numVertices))
        (hx : (x : Fin V.surface.triangulation.numVertices → ℝ) ∈
          V.surface.triangulation.complex.stdRealization)
        (hy : (stdSimplex.map σ x : Fin V'.surface.triangulation.numVertices → ℝ) ∈
          V'.surface.triangulation.complex.stdRealization),
        V'.surface.triangulation.toHomeomorph ⟨_, hy⟩ =
          Equiv.sumAssoc f.carrier f'.carrier f''.carrier
            (V.surface.triangulation.toHomeomorph ⟨_, hx⟩) := by
  let hu := hU.isSumSurface
  let hv := hV.isSumSurface
  let hu' := hU'.isSumSurface
  let hv' := hV'.isSumSurface
  let ea := Equiv.ofBijective _ hu.closure.bijective_vert
  let φ : Fin U.surface.triangulation.numVertices →
      Fin V'.surface.triangulation.numVertices := fun v => Sum.elim d₁ (d₅ ∘ b₂) (ea.symm v)
  have hφ₁ : ∀ x, φ (a₁ x) = d₁ x := fun x =>
    congrArg (Sum.elim d₁ (d₅ ∘ b₂)) (ea.symm_apply_apply (Sum.inl x))
  have hφ₂ : ∀ y, φ (a₂ y) = d₅ (b₂ y) := fun y =>
    congrArg (Sum.elim d₁ (d₅ ∘ b₂)) (ea.symm_apply_apply (Sum.inr y))
  have h12 : ∀ x y, d₁ x < d₅ (b₂ y) ↔
      circleKey P.surface endLabel x ≤ circleKey Q.surface endLabel y := fun x y => by
    rw [hV'.lt_iff, hU'.circleKey_left]
  have hφ : StrictMono φ := fun u w huw => by
    rcases hu.triangulation.cover u with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases hu.triangulation.cover w with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [hφ₁, hφ₁]
      exact hv'.triangulation.strictMono_left (hu.triangulation.strictMono_left.lt_iff_lt.1 huw)
    · rw [hφ₁, hφ₂, h12, ← hU.lt_iff]
      exact huw
    · rw [hφ₁, hφ₂]
      refine lt_of_le_of_ne (not_lt.1 fun hl => ?_) (hv'.triangulation.ne _ _).symm
      exact huw.asymm ((hU.lt_iff y x).2 ((h12 y x).1 hl))
    · rw [hφ₂, hφ₂]
      exact hv'.triangulation.strictMono_right (hu'.triangulation.strictMono_left
        (hu.triangulation.strictMono_right.lt_iff_lt.1 huw))
  have hW : IsDisjointUnion V'.surface.closure U.surface.closure R.surface.closure φ (d₅ ∘ b₃)
      pairLetter (rightLetter ∘ rightLetter) :=
    IsDisjointUnion.regroup hu.closure hu'.closure hv'.closure (funext hφ₁) (funext hφ₂)
      (funext fun a => by rcases a with a | a <;> rfl)
      (funext fun a => by rcases a with a | a <;> rfl) hφ
  have hord : ∀ u z, c₁ u < c₂ z ↔ φ u < d₅ (b₃ z) := fun u z => by
    rcases hu.triangulation.cover u with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [hV.lt_iff, hU.circleKey_left, hφ₁, hV'.lt_iff, hU'.circleKey_right]
    · rw [hV.lt_iff, hU.circleKey_right, hφ₂, hv'.triangulation.strictMono_right.lt_iff_lt,
        hU'.lt_iff]
  obtain ⟨σ, hσ, hσ₁, hσ₂⟩ := ShortProofs.TuraevViro.exists_equiv_of_merge
    hv.closure.left.strictMono hv.closure.right.strictMono hφ hW.right.strictMono
    hv.closure.bijective_vert hW.bijective_vert hord
  have hc : σ ∘ c₁ = φ := funext hσ₁
  refine ⟨σ, hσ, fun x => (hσ₁ _).trans (hφ₁ x), fun y => (hσ₁ _).trans (hφ₂ y), hσ₂,
    hc.symm ▸ hW, ?_, ?_⟩
  · refine IsRelabelling.union (σ₁ := Equiv.refl _) (e₁ := Equiv.refl _) (σ₂ := Equiv.refl _)
      (e₂ := Equiv.refl _) hv.closure hW hσ₁ hσ₂
      (fun c => by rcases c with (c | c) | (c | c) <;> rfl)
      (fun c => by rcases c with c | c <;> rfl) ?_ ?_
    · exact ⟨fun a b _ => Iff.rfl, fun d d' hd => by
        obtain rfl : d' = d := Subtype.ext hd
        rfl, fun a => rfl⟩
    · exact ⟨fun a b _ => Iff.rfl, fun d d' hd => by
        obtain rfl : d' = d := Subtype.ext hd
        rfl, fun a => rfl⟩
  · refine hv.triangulation.point_map (Φ := Equiv.sumAssoc f.carrier f'.carrier f''.carrier)
      (hu.triangulation.point_map (Φ := fun p =>
        Equiv.sumAssoc f.carrier f'.carrier f''.carrier (Sum.inl p)) ?_ ?_) ?_
    · rw [hc, show φ ∘ a₁ = d₁ from funext hφ₁]
      exact hv'.triangulation.point_left
    · rw [hc, show φ ∘ a₂ = d₅ ∘ b₂ from funext hφ₂]
      exact ShortProofs.TuraevViro.point_comp hu'.triangulation.strictMono_left.injective
        (fun s => (hu'.triangulation.image_left_mem_iff s).2) hu'.triangulation.point_left
        hv'.triangulation.point_right
    · rw [show σ ∘ c₂ = d₅ ∘ b₃ from funext hσ₂]
      exact ShortProofs.TuraevViro.point_comp hu'.triangulation.strictMono_right.injective
        (fun s => (hu'.triangulation.image_right_mem_iff s).2) hu'.triangulation.point_right
        hv'.triangulation.point_right

end Piece.IsUnion

end ShortProofs.TuraevViroExtended.Pieces

end
