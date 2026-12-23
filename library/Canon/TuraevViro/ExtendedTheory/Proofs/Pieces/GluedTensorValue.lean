/-
The value of the interchange isomorphism on unions of glued states.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedTensor
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.ValueRelabel
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelDiscsTrans

/-!
# The interchange on glued states

The isomorphism that interchanges gluing through cylinders and disjoint union carries the union of
two glued states to the glued state of the unions.

## Main results

* `Piece.IsPrismPiece.value_interchange_glue`: **the value of the interchange.**
-/

universe s w v u

open CategoryTheory hiding SimpleClass Injective
open Set Function MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open TuraevViro.Excision
open ShortProofs.TuraevViro (IsDisjointUnion)
open scoped TensorProduct Manifold ContDiff

noncomputable section

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [IsSpherical C] in
/-- A union of two states read through a renumbering that fixes the two parts. -/
theorem relabel_spaceUnion_of_parts [IsSpherical C]
    (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (hr : ∀ i, r.1 (TensorCat.SimpleClass.dual k i) = r.1 i)
    {n n' n₁ n₂ : ℕ} {ι ι₁ ι₂ : Type}
    {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)} {v : ι → Fin n}
    {K' : PreAbstractSimplicialComplex (Fin n')} {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'}
    {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
    {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
    {S : DiscClosure K P v} {S' : DiscClosure K' P' v'} {S₁ : DiscClosure K₁ P₁ v₁}
    {S₂ : DiscClosure K₂ P₂ v₂} {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι}
    {j₂ : ι₂ → ι} {σ : Fin n ≃ Fin n'} (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂)
    (h' : IsDisjointUnion S' S₁ S₂ (σ ∘ i₁) (σ ∘ i₂) j₁ j₂)
    (R : IsRelabelling S S' σ (Equiv.refl ι)) (Y : ι → Center C) (x : S₁.space k (Y ∘ j₁))
    (y : S₂.space k (Y ∘ j₂)) :
    R.relabel k Y r (h.spaceUnion k Y (x ⊗ₜ y)) = h'.spaceUnion k Y (x ⊗ₜ y) := by
  have R₁ : IsRelabelling S₁ S₁ (Equiv.refl _) (Equiv.refl _) :=
    ⟨fun a b _ => Iff.rfl, fun d d' hd => by
      obtain rfl : d' = d := Subtype.ext hd
      rfl, fun a => rfl⟩
  have R₂ : IsRelabelling S₂ S₂ (Equiv.refl _) (Equiv.refl _) :=
    ⟨fun a b _ => Iff.rfl, fun d d' hd => by
      obtain rfl : d' = d := Subtype.ext hd
      rfl, fun a => rfl⟩
  refine (LinearMap.congr_fun (IsRelabelling.relabel_comp_spaceUnion h h' (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) R R₁ R₂ k r Y hr) (x ⊗ₜ y)).trans ?_
  exact congrArg₂ (fun a b => h'.spaceUnion k Y (a ⊗ₜ b))
    (R₁.relabel_refl_discs k (Y ∘ j₁) r hr x) (R₂.relabel_refl_discs k (Y ∘ j₂) r hr y)

/-- A law of points for the image of a simplex, read at equal coordinates. -/
theorem pointLaw_of_map {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    {T : TriangulationB X} {T' : TriangulationB X'} (σ : Fin T.numVertices ≃ Fin T'.numVertices)
    {Φ : X → X'}
    (h : ∀ (x : stdSimplex ℝ (Fin T.numVertices))
      (hx : (x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization)
      (hy : (stdSimplex.map σ x : Fin T'.numVertices → ℝ) ∈ T'.complex.stdRealization),
      T'.toHomeomorph ⟨_, hy⟩ = Φ (T.toHomeomorph ⟨_, hx⟩))
    (y : T.complex.stdRealization) (y' : T'.complex.stdRealization)
    (hy : ∀ u, (y' : Fin T'.numVertices → ℝ) (σ u) = (y : Fin T.numVertices → ℝ) u) :
    T'.toHomeomorph y' = Φ (T.toHomeomorph y) := by
  classical
  let x : stdSimplex ℝ (Fin T.numVertices) := ⟨y.1, T.complex.realization_subset_stdSimplex y.2⟩
  have e : (stdSimplex.map σ x : Fin T'.numVertices → ℝ) = y'.1 := funext fun u => by
    obtain ⟨u, rfl⟩ := σ.surjective u
    rw [hy u, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    rw [Finset.sum_eq_single u (fun c hc hne => absurd
      (σ.injective (Finset.mem_filter.1 hc).2) hne) (by simp)]
    rfl
  obtain ⟨v, hv⟩ := y'
  obtain rfl : (stdSimplex.map σ x : Fin T'.numVertices → ℝ) = v := e
  exact h x y.2 hv

namespace Piece.IsPrismPiece

variable
  {L L' M M' N N' : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve L}
  {A' : MarkedCurve L'} {B : MarkedCurve M} {B' : MarkedCurve M'} {E : MarkedCurve N}
  {E' : MarkedCurve N'} {f : BordismB L M} {f' : BordismB L' M'} {g : BordismB M N}
  {g' : BordismB M' N'} {P : Piece A B f} {Q : Piece B E g} {P' : Piece A' B' f'}
  {Q' : Piece B' E' g'} {U : Piece (A.sum A') (B.sum B') (f.sum f')}
  {W : Piece (B.sum B') (E.sum E') (g.sum g')}
  {R : Piece A E (BordismB.glue (BordismB.glue f (BordismB.cylinder M)) g)}
  {R' : Piece A' E' (BordismB.glue (BordismB.glue f' (BordismB.cylinder M')) g')}
  {G : Piece (A.sum A') (E.sum E')
    (BordismB.glue (BordismB.glue (f.sum f') (BordismB.cylinder (M.sum M'))) (g.sum g'))}
  {V : Piece (A.sum A') (E.sum E') ((BordismB.glue (BordismB.glue f (BordismB.cylinder M)) g).sum
    (BordismB.glue (BordismB.glue f' (BordismB.cylinder M')) g'))}
  {gA : Fin P.T.numVertices → Fin R.T.numVertices}
  {gR : Fin Q.T.numVertices → Fin R.T.numVertices}
  {gA' : Fin P'.T.numVertices → Fin R'.T.numVertices}
  {gR' : Fin Q'.T.numVertices → Fin R'.T.numVertices}
  {GA : Fin U.T.numVertices → Fin G.T.numVertices} {GR : Fin W.T.numVertices → Fin G.T.numVertices}
  (hR : IsPrismPiece R P Q (glueL _ _ ∘ glueL _ _) (glueR _ _)
    (glueL _ _ ∘ glueR _ (BordismB.cylinder M)) gA gR)
  (hR' : IsPrismPiece R' P' Q' (glueL _ _ ∘ glueL _ _) (glueR _ _)
    (glueL _ _ ∘ glueR _ (BordismB.cylinder M')) gA' gR')
  (hG : IsPrismPiece G U W (glueL _ _ ∘ glueL _ _) (glueR _ _)
    (glueL _ _ ∘ glueR _ (BordismB.cylinder (M.sum M'))) GA GR)
  {i₁ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
  {i₂ : Fin P'.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
  {l₁ : Fin Q.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
  {l₂ : Fin Q'.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
  {m₁ : Fin R.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
  {m₂ : Fin R'.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
  (hU : IsUnion U P P' i₁ i₂) (hW : IsUnion W Q Q' l₁ l₂) (hV : IsUnion V R R' m₁ m₂)
  (r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

include hU hW hV in
/-- **The interchange on glued states**: its value carries the union of two glued states to the
glued state of the unions. -/
theorem value_interchange_glue (hD₀ : D.1 ≠ 0) (Y : E.Letter → Center C)
    (Y' : E'.Letter → Center C) (z' z : B.Letter → Center C) (w' w : B'.Letter → Center C)
    (X : A.Letter → Center C) (X' : A'.Letter → Center C)
    (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C)) (π' : ∀ b, w' b ⊗ w b ⟶ 𝟙_ (Center C))
    (a : P.space k ⟨r.1, r.2.1⟩ z X) (b : Q.space k ⟨r.1, r.2.1⟩ Y z')
    (a' : P'.space k ⟨r.1, r.2.1⟩ w X') (b' : Q'.space k ⟨r.1, r.2.1⟩ Y' w') :
    V.value k r D G (Sum.elim Y Y') (Sum.elim X X')
        (Class.ofDiffeo (interchangeDiffeo f f' g g'))
        (hV.unionEquiv k ⟨r.1, r.2.1⟩ Y Y' X X'
          ((hR.glued.{s} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
              r.2.2.1).glue Y z' z X π a b ⊗ₜ
            (hR'.glued.{s} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
              r.2.2.1).glue Y' w' w X' π' a' b')) =
      (hG.glued.{s} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
          r.2.2.1).glue (Sum.elim Y Y') (Sum.elim z' w') (Sum.elim z w) (Sum.elim X X')
        (pairUnion π π') (hU.unionEquiv k ⟨r.1, r.2.1⟩ z w X X' (a ⊗ₜ a'))
        (hW.unionEquiv k ⟨r.1, r.2.1⟩ Y Y' z' w' (b ⊗ₜ b')) := by
  have hex := hG.exists_interchange_glue hR hR' hU hW hV
  obtain ⟨σ, hsum, ⟨h₁, h₂, h₃, h₄⟩, hrel, -, hpt⟩ := hex
  have hfaces : ∀ s, s.image σ ∈ G.surface.triangulation.faces ↔
      s ∈ V.surface.triangulation.faces := by
    intro s
    rw [hsum.triangulation.faces_iff, hV.isSumSurface.triangulation.faces_iff]
    simp only [← Finset.image_image, (Finset.image_injective σ.injective).eq_iff]
  have hp : ∀ (y : V.surface.triangulation.complex.stdRealization)
      (y' : G.surface.triangulation.complex.stdRealization),
      (∀ u, (y' : Fin G.surface.triangulation.numVertices → ℝ) (σ u) =
        (y : Fin V.surface.triangulation.numVertices → ℝ) u) →
      G.surface.triangulation.toHomeomorph y' =
        (bendInDiffeo (interchangeDiffeo f f' g g')).toDiffeomorph
          (V.surface.triangulation.toHomeomorph y) :=
    pointLaw_of_map σ hpt
  apply Subtype.ext
  refine (coe_value_ofDiffeo_eq_relabel k r D V G _ _ hD₀ _ hrel hfaces hp _).trans ?_
  refine (congrArg (hrel.relabel k _ _)
    (coe_unionEquiv_tmul k ⟨r.1, r.2.1⟩ hV Y Y' X X' _ _)).trans ?_
  refine (relabel_spaceUnion_of_parts k ⟨r.1, r.2.1⟩ r.2.2.1 hV.isSumSurface.closure hsum.closure
    hrel _ _ _).trans ?_
  exact (hR.coe_glue_union.{s} k ⟨r.1, r.2.1⟩ (isGluing_glueL_glueR _ _)
    (isGluing_glueL_glueR _ _) rfl hR' (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl
    hG (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl hU hW hsum.closure h₁ h₂ h₃ h₄
    r.2.2.1 Y Y' z' z w' w X X' π π' a b a' b').symm

end Piece.IsPrismPiece

end ShortProofs.TuraevViroExtended.Pieces

end
