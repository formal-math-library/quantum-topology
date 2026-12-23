import Canon.PrTensor.Presentation.Proofs.Model.CopowerExchange
import Canon.PrTensor.Presentation.Proofs.Model.CopowerBifunctor

/-!
# Copowers carried through bifunctors

A bifunctor that is cocontinuous linear in each variable carries copowers by `V` and by `W` to the
copower by `V ⊗ W`. This comparison sends unit members to the unit member and is compatible with
an interchange between two pairs of such bifunctors. The two compositions of a plane are such
bifunctors, so this is what makes copowers products of planes.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace BraidedDualizability.BrTensModel

open Canon TensModel TensModel.UnitVect TensModel.UnitVect.Copower

universe u

variable {k : Type u} [Field k]
  {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C] [IsLocallyPresentable.{u} C]
  {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D] [IsLocallyPresentable.{u} D]
  {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  (F : C ⥤ D ⥤ E) (hl : ∀ X, IsCocontinuousLinear k (F.obj X))
  (hr : ∀ Y, IsCocontinuousLinear k (F.flip.obj Y))

/-- The comparison for a bifunctor on the families. -/
@[reassoc (attr := simp)]
theorem ι_pairIso_hom (c : Copower k C) (d : Copower k D) (e : Copower k E)
    {V W : (code k).Obj} {X : C} {Y : D} (v : Elem V) (w : Elem W) :
    bimap F (c.ι V X v) (d.ι W Y w) ≫ (pairIso F hl hr c d e V W X Y).hom =
      e.ι (V ⊗ W) _ (pair v w) :=
  bimap_ι_pairIso_hom F hl hr c d e v w

variable (c : Copower k C) (d : Copower k D) (e : Copower k E)

/-- At the unit the comparison sends the values of the unit members to the unit member. -/
theorem pairIso_one (X : C) (Y : D) :
    bimap F (c.unitIso X).inv (d.unitIso Y).inv ≫ (pairIso F hl hr c d e _ _ X Y).hom =
      e.ι (𝟙_ (code k).Obj ⊗ 𝟙_ (code k).Obj) _ (pair (𝟙 _) (𝟙 _)) :=
  bimap_ι_pairIso_hom F hl hr c d e (𝟙 _) (𝟙 _)

section Interchange

variable {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
  [IsLocallyPresentable.{u} A]
  {B : Type (u + 1)} [Category.{u} B] [Preadditive B] [Linear k B] [IsLocallyPresentable.{u} B]
  {A' : Type (u + 1)} [Category.{u} A'] [Preadditive A'] [Linear k A']
  [IsLocallyPresentable.{u} A']
  {B' : Type (u + 1)} [Category.{u} B'] [Preadditive B'] [Linear k B']
  [IsLocallyPresentable.{u} B']
  {C' : Type (u + 1)} [Category.{u} C'] [Preadditive C'] [Linear k C']
  [IsLocallyPresentable.{u} C']
  {A'' : Type (u + 1)} [Category.{u} A''] [Preadditive A''] [Linear k A'']
  [IsLocallyPresentable.{u} A'']
  {B'' : Type (u + 1)} [Category.{u} B''] [Preadditive B''] [Linear k B'']
  [IsLocallyPresentable.{u} B'']
  {C'' : Type (u + 1)} [Category.{u} C''] [Preadditive C''] [Linear k C'']
  [IsLocallyPresentable.{u} C'']
  (G : A ⥤ B ⥤ C) (gl : ∀ X, IsCocontinuousLinear k (G.obj X))
  (gr : ∀ Y, IsCocontinuousLinear k (G.flip.obj Y))
  (G' : A' ⥤ B' ⥤ C') (gl' : ∀ X, IsCocontinuousLinear k (G'.obj X))
  (gr' : ∀ Y, IsCocontinuousLinear k (G'.flip.obj Y))
  (G'' : A'' ⥤ B'' ⥤ C'') (gl'' : ∀ X, IsCocontinuousLinear k (G''.obj X))
  (gr'' : ∀ Y, IsCocontinuousLinear k (G''.flip.obj Y))
  (MA : A ⥤ A' ⥤ A'') (mla : ∀ X, IsCocontinuousLinear k (MA.obj X))
  (mra : ∀ Y, IsCocontinuousLinear k (MA.flip.obj Y))
  (MB : B ⥤ B' ⥤ B'') (mlb : ∀ X, IsCocontinuousLinear k (MB.obj X))
  (mrb : ∀ Y, IsCocontinuousLinear k (MB.flip.obj Y))
  (MC : C ⥤ C' ⥤ C'') (mlc : ∀ X, IsCocontinuousLinear k (MC.obj X))
  (mrc : ∀ Y, IsCocontinuousLinear k (MC.flip.obj Y))
  (a : Copower k A) (b : Copower k B) (a' : Copower k A') (b' : Copower k B')
  (cC' : Copower k C') (a'' : Copower k A'') (b'' : Copower k B'') (cC'' : Copower k C'')

omit [IsLocallyPresentable.{u} C''] in
/-- An interchange between two pairs of bifunctors commutes with the comparisons for them, up to
the exchange of middle factors. -/
theorem pairIso_interchange
    (χ : ∀ X Y X' Y', (MC.obj ((G.obj X).obj Y)).obj ((G'.obj X').obj Y') ≅
      (G''.obj ((MA.obj X).obj X')).obj ((MB.obj Y).obj Y'))
    (hχ : ∀ {X₁ X₂} (f : X₁ ⟶ X₂) {Y₁ Y₂} (g : Y₁ ⟶ Y₂) {X₁' X₂'} (f' : X₁' ⟶ X₂')
      {Y₁' Y₂'} (g' : Y₁' ⟶ Y₂'),
      bimap MC (bimap G f g) (bimap G' f' g') ≫ (χ X₂ Y₂ X₂' Y₂').hom =
        (χ X₁ Y₁ X₁' Y₁').hom ≫ bimap G'' (bimap MA f f') (bimap MB g g'))
    (V W V' W' : (code k).Obj) (X : A) (Y : B) (X' : A') (Y' : B')
    {m : (V ⊗ W) ⊗ (V' ⊗ W') ⟶ (V ⊗ V') ⊗ (W ⊗ W')} (hm : m = tensorμ V W V' W') :
    (χ (a.obj V X) (b.obj W Y) (a'.obj V' X') (b'.obj W' Y')).hom ≫
        bimap G'' (pairIso MA mla mra a a' a'' V V' X X').hom
          (pairIso MB mlb mrb b b' b'' W W' Y Y').hom ≫
            (pairIso G'' gl'' gr'' a'' b'' cC'' (V ⊗ V') (W ⊗ W') _ _).hom =
      bimap MC (pairIso G gl gr a b c V W X Y).hom (pairIso G' gl' gr' a' b' cC' V' W' X' Y').hom ≫
        (pairIso MC mlc mrc c cC' cC'' (V ⊗ W) (V' ⊗ W') _ _).hom ≫
          bimap cC''.act m (χ X Y X' Y').hom := by
  subst hm
  refine (isSpanning_bimap MC mlc mrc
    (isSpanning_bimap G gl gr (a.isSpanning V X) (b.isSpanning W Y))
    (isSpanning_bimap G' gl' gr' (a'.isSpanning V' X') (b'.isSpanning W' Y'))).hom_ext
    fun ⟨⟨v, w⟩, ⟨v', w'⟩⟩ ↦ ?_
  rw [reassoc_of% (hχ (a.ι V X v) (b.ι W Y w) (a'.ι V' X' v') (b'.ι W' Y' w'))]
  simp [bimap_comp_assoc]

end Interchange

end BraidedDualizability.BrTensModel

end
