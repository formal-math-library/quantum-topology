/-
Unions of moved pieces.
-/
import Canon.Lemmas.Triangulation.RealizationSupport
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnionMoved

/-!
# A union of moved pieces

A union of two pieces moves to a union of two moved pieces: the renumbering carries the parts
along their renumberings, keeps the simplices, carries points along the two maps, and carries
the union of two vectors to the union of the moved vectors.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.Piece.IsUnion.exists_moved`: the moved union.
-/

universe w v u

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open PreAbstractSimplicialComplex StringNet
open scoped TensorProduct Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.Piece.IsUnion

open ShortProofs.TuraevViro (point_of_map)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  {M N M' N' M₁ N₁ M₁' N₁' : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M}
  {B : MarkedCurve N} {A' : MarkedCurve M'} {B' : MarkedCurve N'} {A₁ : MarkedCurve M₁}
  {B₁ : MarkedCurve N₁} {A₁' : MarkedCurve M₁'} {B₁' : MarkedCurve N₁'}
  {f : BordismB M N} {f' : BordismB M' N'} {f₁ : BordismB M₁ N₁} {f₁' : BordismB M₁' N₁'}
  {P : Piece A B f} {Q : Piece A' B' f'} {P₁ : Piece A₁ B₁ f₁} {Q₁ : Piece A₁' B₁' f₁'}
  {U : Piece (A.sum A') (B.sum B') (f.sum f')} {V : Piece (A₁.sum A₁') (B₁.sum B₁') (f₁.sum f₁')}
  {i₁ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
  {i₂ : Fin Q.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
  {j₁ : Fin P₁.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
  {j₂ : Fin Q₁.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
  {σ : Fin P.surface.triangulation.numVertices ≃ Fin P₁.surface.triangulation.numVertices}
  {τ : Fin Q.surface.triangulation.numVertices ≃ Fin Q₁.surface.triangulation.numVertices}
  {ea : A.Letter ≃ A₁.Letter} {eb : B.Letter ≃ B₁.Letter} {ea' : A'.Letter ≃ A₁'.Letter}
  {eb' : B'.Letter ≃ B₁'.Letter}

omit [IsAlgClosed k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] in
/-- The image of a point of a part in a union, read through the moved part. -/
theorem point_part {p : f.carrier → f₁.carrier} {Z : Type*} [TopologicalSpace Z]
    {T : TriangulationB Z} {ι : Fin P₁.surface.triangulation.numVertices → Fin T.numVertices}
    {E : f₁.carrier → Z}
    (hσ : ∀ s, s.image σ ∈ P₁.surface.triangulation.faces ↔ s ∈ P.surface.triangulation.faces)
    (hp : ∀ (x : P.surface.triangulation.complex.stdRealization)
      (x' : P₁.surface.triangulation.complex.stdRealization),
      (∀ u, (x' : Fin P₁.surface.triangulation.numVertices → ℝ) (σ u) =
        (x : Fin P.surface.triangulation.numVertices → ℝ) u) →
      P₁.surface.triangulation.toHomeomorph x' = p (P.surface.triangulation.toHomeomorph x))
    (hι : ∀ (x : stdSimplex ℝ (Fin P₁.surface.triangulation.numVertices))
      (hx : (x : Fin P₁.surface.triangulation.numVertices → ℝ) ∈
        P₁.surface.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map ι x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization),
      T.toHomeomorph ⟨_, hy⟩ = E (P₁.surface.triangulation.toHomeomorph ⟨_, hx⟩))
    (x : stdSimplex ℝ (Fin P.surface.triangulation.numVertices))
    (hx : (x : Fin P.surface.triangulation.numVertices → ℝ) ∈
      P.surface.triangulation.complex.stdRealization)
    (hy : (stdSimplex.map (ι ∘ σ) x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization) :
    T.toHomeomorph ⟨_, hy⟩ = E (p (P.surface.triangulation.toHomeomorph ⟨_, hx⟩)) := by
  classical
  obtain ⟨y', hy'⟩ := HQFT.StateSum.exists_extend_mem_stdRealization σ.injective
    (fun s hs => (hσ s).2 hs) ⟨_, hx⟩
  have e : (stdSimplex.map σ x : Fin P₁.surface.triangulation.numVertices → ℝ) = y'.1 :=
    funext fun a => by
      obtain ⟨u, rfl⟩ := σ.surjective a
      rw [hy', σ.injective.extend_apply, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      exact Finset.sum_eq_single_of_mem u (by simp) fun b hb hne =>
        absurd (σ.injective (by simpa using hb)) hne
  have hmem : (stdSimplex.map σ x : Fin P₁.surface.triangulation.numVertices → ℝ) ∈
      P₁.surface.triangulation.complex.stdRealization := e ▸ y'.2
  rw [← hp ⟨_, hx⟩ ⟨_, hmem⟩ fun u => by
    show (stdSimplex.map σ x : Fin P₁.surface.triangulation.numVertices → ℝ) (σ u) = x.1 u
    rw [e, hy', σ.injective.extend_apply]
    rfl]
  have ec : stdSimplex.map (ι ∘ σ) x = stdSimplex.map ι (stdSimplex.map σ x) :=
    (stdSimplex.map_comp_apply _ _ _).symm
  have hy₂ : (stdSimplex.map ι (stdSimplex.map σ x) : Fin T.numVertices → ℝ) ∈
      T.complex.stdRealization := ec ▸ hy
  rw [← hι _ hmem hy₂]
  exact congrArg T.toHomeomorph (Subtype.ext (congrArg
    (fun w : stdSimplex ℝ _ => (w : Fin T.numVertices → ℝ)) ec))

set_option maxHeartbeats 1000000 in
-- the colours of the letters of the unions are compared through the two relabellings
/-- **A union moves to the union of the moved pieces.** -/
theorem exists_moved (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (h : IsUnion U P Q i₁ i₂) (h₁ : IsUnion V P₁ Q₁ j₁ j₂)
    (R : IsRelabelling P.surface.closure P₁.surface.closure σ (eb.sumCongr ea))
    (hf : ∀ s, s.image σ ∈ P₁.surface.triangulation.faces ↔ s ∈ P.surface.triangulation.faces)
    {p : f.carrier → f₁.carrier}
    (hp : ∀ (x : P.surface.triangulation.complex.stdRealization)
      (x' : P₁.surface.triangulation.complex.stdRealization),
      (∀ u, (x' : Fin P₁.surface.triangulation.numVertices → ℝ) (σ u) =
        (x : Fin P.surface.triangulation.numVertices → ℝ) u) →
      P₁.surface.triangulation.toHomeomorph x' = p (P.surface.triangulation.toHomeomorph x))
    (R' : IsRelabelling Q.surface.closure Q₁.surface.closure τ (eb'.sumCongr ea'))
    (hf' : ∀ s, s.image τ ∈ Q₁.surface.triangulation.faces ↔ s ∈ Q.surface.triangulation.faces)
    {q : f'.carrier → f₁'.carrier}
    (hq : ∀ (x : Q.surface.triangulation.complex.stdRealization)
      (x' : Q₁.surface.triangulation.complex.stdRealization),
      (∀ u, (x' : Fin Q₁.surface.triangulation.numVertices → ℝ) (τ u) =
        (x : Fin Q.surface.triangulation.numVertices → ℝ) u) →
      Q₁.surface.triangulation.toHomeomorph x' = q (Q.surface.triangulation.toHomeomorph x)) :
    ∃ (ρ : Fin U.surface.triangulation.numVertices ≃ Fin V.surface.triangulation.numVertices)
      (S : IsRelabelling U.surface.closure V.surface.closure ρ
        ((eb.sumCongr eb').sumCongr (ea.sumCongr ea'))),
      (∀ s, s.image ρ ∈ V.surface.triangulation.faces ↔ s ∈ U.surface.triangulation.faces) ∧
      (∀ (z : U.surface.triangulation.complex.stdRealization)
        (z' : V.surface.triangulation.complex.stdRealization),
        (∀ u, (z' : Fin V.surface.triangulation.numVertices → ℝ) (ρ u) =
          (z : Fin U.surface.triangulation.numVertices → ℝ) u) →
        V.surface.triangulation.toHomeomorph z' =
          Sum.map p q (U.surface.triangulation.toHomeomorph z)) ∧
      ∀ {Y₀ : B.Letter → Center C} {Y₀' : B'.Letter → Center C} {X₀ : A.Letter → Center C}
        {X₀' : A'.Letter → Center C} {Y : B₁.Letter → Center C} {Y' : B₁'.Letter → Center C}
        {X : A₁.Letter → Center C} {X' : A₁'.Letter → Center C} (hY : Y₀ = Y ∘ eb)
        (hY' : Y₀' = Y' ∘ eb') (hX : X₀ = X ∘ ea) (hX' : X₀' = X' ∘ ea')
        (hU : Sum.elim Y₀ Y₀' = Sum.elim Y Y' ∘ eb.sumCongr eb')
        (hU' : Sum.elim X₀ X₀' = Sum.elim X X' ∘ ea.sumCongr ea')
        (a : P.space k r Y₀ X₀) (b : Q.space k r Y₀' X₀'),
        moveVector k r S hU hU' (h.unionEquiv k r Y₀ Y₀' X₀ X₀' (a ⊗ₜ b)) =
          h₁.unionEquiv k r Y Y' X X'
            (moveVector k r R hY hX a ⊗ₜ moveVector k r R' hY' hX' b) := by
  classical
  let hu := h.isSumSurface
  let hv := h₁.isSumSurface
  obtain ⟨ρ, e, S, hρ₁, hρ₂, he₁, he₂⟩ := IsRelabelling.exists_union hu.closure hv.closure R R'
  have hc₁ : ρ ∘ i₁ = j₁ ∘ σ := funext hρ₁
  have hc₂ : ρ ∘ i₂ = j₂ ∘ τ := funext hρ₂
  obtain rfl : e = (eb.sumCongr eb').sumCongr (ea.sumCongr ea') := by
    refine Equiv.ext fun c => ?_
    obtain ⟨d | d, rfl⟩ := (bijective_letters (A := A) (B := B) (A' := A') (B' := B')).2 c
    · exact (he₁ d).trans (by cases d <;> rfl)
    · exact (he₂ d).trans (by cases d <;> rfl)
  refine ⟨ρ, S, hu.triangulation.image_mem_iff_of_comp ρ (fun s => ?_) hc₁ hc₂, ?_, ?_⟩
  · refine (hv.triangulation.faces_iff s).trans (or_congr ?_ ?_)
    · exact ⟨fun ⟨t, ht, hs⟩ => ⟨t.image σ.symm, (hf _).1 (by simpa [Finset.image_image] using ht),
        by simpa [Finset.image_image, Function.comp_assoc] using hs⟩,
        fun ⟨t, ht, hs⟩ => ⟨t.image σ, (hf t).2 ht, by rwa [Finset.image_image]⟩⟩
    · exact ⟨fun ⟨t, ht, hs⟩ => ⟨t.image τ.symm, (hf' _).1 (by simpa [Finset.image_image] using ht),
        by simpa [Finset.image_image, Function.comp_assoc] using hs⟩,
        fun ⟨t, ht, hs⟩ => ⟨t.image τ, (hf' t).2 ht, by rwa [Finset.image_image]⟩⟩
  · refine point_of_map ρ (hu.triangulation.point_map (Φ := Sum.map p q) ?_ ?_)
    · rw [hc₁]
      exact point_part hf hp (E := Sum.inl) hv.triangulation.point_left
    · rw [hc₂]
      exact point_part hf' hq (E := Sum.inr) hv.triangulation.point_right
  · intro Y₀ Y₀' X₀ X₀' Y Y' X X' hY hY' hX hX' hU hU' a b
    have key := rangeRelabel_rangeUnion_cast k r hr hu.closure hv.closure hρ₁ hρ₂ he₁ he₂ S R R'
      (colours_sumCongr hU hU') (colours_left _ _ _ _) (colours_right _ _ _ _)
      (colours_left _ _ _ _) (colours_right _ _ _ _) (colours_sumCongr hY hX)
      (colours_sumCongr hY' hX') a b
    rw [unionEquiv_tmul, unionEquiv_tmul, moveVector_apply, moveVector_apply]
    refine (moveVector_apply k r S hU hU' _).trans ?_
    convert key using 1 <;> congr 3

end ShortProofs.TuraevViroExtended.Pieces.Piece.IsUnion

end
