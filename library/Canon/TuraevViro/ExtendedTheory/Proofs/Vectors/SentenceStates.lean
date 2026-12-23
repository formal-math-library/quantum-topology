/-
The vectors of sentences in a homomorphism as the spaces of a system of pieces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SentenceIso
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.LinearCoherent
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.ImageColour

/-!
# Vectors of sentences as the spaces of pieces

A symmetric monoidal homomorphism `Z` to linear categories gives the sentences of a presentation
spaces of vectors.  If these are those of a model, and the values of this model are compared with a
system of pieces, then the vectors of `Z` correspond to the spaces of the system, and the 2-cells
between sentences out of the unit act on the vectors as they do on the system.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.SentenceStates`: such a correspondence.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.SentenceVectors.nonempty_states`: its existence.
-/

open CategoryTheory Bicategory BordismPresentation
open CategoryTheory.FinSemisimpleLinCat CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat
open StatementNotions.Functional (linear image cell pointComp ext extHom extMap extAssoc extBraid
  extUnit unitIso generator)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

universe w₂ v₂ u₂ v₁ w v u' u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

section Gauge

variable {k : Type w} [Field k] (V : DeligneSymMonBicat.{w, v, u'} k) {G₀ : Type u}
  (o : G₀ → FinSemisimpleLinCat.{w, v, u'} k)
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (wordCat V o a ⟶ wordCat V o b)}
  (γ : ∀ {a b : FreeMonoidalCategory G₀} (x : G₁ a b), m x ≅ m x)
  {I : Type u} (c : ∀ g, I → o g) {a b d a' b' : FreeMonoidalCategory G₀}

/-- The vectors of a sentence moved along isomorphisms of the values of the generators. -/
def gaugeEquiv (s : BinarySentence G₁ a b) (X : WordColour I a) (Y : WordColour I b) :
    pieceHom V o m c s X Y ≃ₗ[k] pieceHom V o m c s X Y :=
  Linear.homCongr k (Iso.refl _)
    (FinSemisimpleLinCat.appIso (sentenceIso (N := V.toSymMonBicat) γ s) (colourPure V o c a X))

/-- The moved vector. -/
theorem gaugeEquiv_apply (s : BinarySentence G₁ a b) (X : WordColour I a) (Y : WordColour I b)
    (v : pieceHom V o m c s X Y) :
    gaugeEquiv V o γ c s X Y v =
      pieceCell V o m c (sentenceIso (N := V.toSymMonBicat) γ s).hom X Y v :=
  (Linear.homCongr_apply k _ _ _).trans (congrArg (· ≫ _) (Category.id_comp _))

/-- Glued vectors are moved factorwise. -/
theorem gaugeEquiv_glue (t : BinarySentence G₁ b d) (s : BinarySentence G₁ a b)
    (X : WordColour I a) (z : WordColour I b) (Y : WordColour I d) (v : pieceHom V o m c s X z)
    (q : pieceHom V o m c t z Y) :
    gaugeEquiv V o γ c (t.comp s) X Y (pieceGlue V o m c t s X z Y v q) =
      pieceGlue V o m c t s X z Y (gaugeEquiv V o γ c s X z v) (gaugeEquiv V o γ c t z Y q) := by
  rw [gaugeEquiv_apply, gaugeEquiv_apply, gaugeEquiv_apply]
  exact app_hcomp_comp _ _ v q

/-- Unions of vectors are moved factorwise. -/
theorem gaugeEquiv_union (s : BinarySentence G₁ a b) (t : BinarySentence G₁ a' b')
    (X : WordColour I a) (Y : WordColour I b) (X' : WordColour I a') (Y' : WordColour I b')
    (v : pieceHom V o m c s X Y) (q : pieceHom V o m c t X' Y') :
    gaugeEquiv V o γ c (s.tensor t) (X, X') (Y, Y') (pieceUnion V o m c s t X Y X' Y' v q) =
      pieceUnion V o m c s t X Y X' Y' (gaugeEquiv V o γ c s X Y v)
        (gaugeEquiv V o γ c t X' Y' q) := by
  refine (gaugeEquiv_apply V o γ c (s.tensor t) (X, X') (Y, Y') _).trans ?_
  rw [gaugeEquiv_apply, gaugeEquiv_apply, pieceUnion_apply, pieceUnion_apply]
  exact app_map₂_union V _ _ v q

end Gauge

variable {B : SymMonBicat.{w₂, v₂, u₂}} {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u'} k}
  (Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat)
  {P : SymmetricMonoidalPresentation.{u}} (φ₀ : P.Model B) {J : Type u}
  (d : ∀ g, J → (linear Z).obj (φ₀.obj g))
  {G₂ : ∀ {a b : FreeMonoidalCategory P.gen₀}, BinarySentence P.gen₁ a b →
    BinarySentence P.gen₁ a b → Type u}
  (S : PieceSystem.{v₁} J k G₂)
  (A : ∀ {y : FreeMonoidalCategory P.gen₀} (s s' : BinarySentence P.gen₁ .unit y),
    (φ₀.sentence s ⟶ φ₀.sentence s') →
      ∀ Y, S.space s PUnit.unit Y →ₗ[k] S.space s' PUnit.unit Y)

/-- The vectors of sentences in the homomorphism `Z`, on the values of `φ₀`, as the spaces of the
system `S`, with the 2-cells out of the unit acting as in `A`. -/
structure SentenceStates where
  /-- The vectors of a sentence correspond to the space. -/
  equiv {a b : FreeMonoidalCategory P.gen₀} (s : BinarySentence P.gen₁ a b) (X : WordColour J a)
    (Y : WordColour J b) : imageHom Z φ₀ d s X Y ≃ₗ[k] S.space s X Y
  equiv_cell {y : FreeMonoidalCategory P.gen₀} (s s' : BinarySentence P.gen₁ .unit y)
    (η : φ₀.sentence s ⟶ φ₀.sentence s') (Y : WordColour J y)
    (v : imageHom Z φ₀ d s PUnit.unit Y) :
    equiv s' PUnit.unit Y (v ≫ cell (linear Z) _ η) = A s s' η Y (equiv s PUnit.unit Y v)
  equiv_glue {a b b' : FreeMonoidalCategory P.gen₀} (t : BinarySentence P.gen₁ b b')
    (s : BinarySentence P.gen₁ a b) (X : WordColour J a) (z : WordColour J b)
    (Y : WordColour J b') (v : imageHom Z φ₀ d s X z) (q : imageHom Z φ₀ d t z Y) :
    equiv (t.comp s) X Y (q ≫ (image (linear Z) (φ₀.sentence t)).functor.map v ≫
        (pointComp (linear Z) _ (φ₀.sentence s) (φ₀.sentence t)).inv) =
      S.glue t s X z Y (equiv s X z v) (equiv t z Y q)
  equiv_union {a b a' b' : FreeMonoidalCategory P.gen₀} (s : BinarySentence P.gen₁ a b)
    (t : BinarySentence P.gen₁ a' b') (X : WordColour J a) (Y : WordColour J b)
    (X' : WordColour J a') (Y' : WordColour J b') (v : imageHom Z φ₀ d s X Y)
    (q : imageHom Z φ₀ d t X' Y') :
    equiv (s.tensor t) (X, X') (Y, Y') (extHom Z v q ≫
        (extMap Z (φ₀.sentence s) (φ₀.sentence t) _ _).inv) =
      S.union s t X Y X' Y' (equiv s X Y v) (equiv t X' Y' q)
  equiv_id (a : FreeMonoidalCategory P.gen₀) (X : WordColour J a) :
    equiv (.word (.sym (.id a))) X X (unitIso Z _).inv = S.symVec (.id a) X
  equiv_assoc (a b b' : FreeMonoidalCategory P.gen₀) (X : WordColour J ((a.tensor b).tensor b')) :
    equiv (.word (.sym (.assoc a b b'))) X (symbolPerm (.assoc a b b') X)
        (extAssoc Z _ _ _).inv = S.symVec (.assoc a b b') X
  equiv_braid (a b : FreeMonoidalCategory P.gen₀) (X : WordColour J (a.tensor b)) :
    equiv (.word (.sym (.braid a b))) X (symbolPerm (.braid a b) X)
        (extBraid Z _ _).inv = S.symVec (.braid a b) X
  equiv_leftUnitor (a : FreeMonoidalCategory P.gen₀) (X : WordColour J (.tensor .unit a)) :
    equiv (.word (.sym (.leftUnitor a))) X (symbolPerm (.leftUnitor a) X)
        (extUnit Z _).inv = S.symVec (.leftUnitor a) X

variable {Z φ₀ d S} {φ : P.Model V.toSymMonBicat} {c : ∀ g, J → letterCat φ g}

/-- **The vectors of sentences as the spaces of pieces**, when the action of the 2-cells is that of
the values of `φ` moved along `γ`. -/
theorem SentenceVectors.nonempty_states (f : SentenceVectors Z φ₀ φ c d)
    {hc : ∀ g, IsSimpleFamily k (c g)}
    {t₂ : ∀ {a b : FreeMonoidalCategory P.gen₀} {f g : BinarySentence P.gen₁ a b}, G₂ f g →
      (sentenceMap V (letterCat φ) φ.hom f ⟶ sentenceMap V (letterCat φ) φ.hom g)}
    (Ψ : WordIso S (linearSystem V (letterCat φ) φ.hom c t₂ hc))
    (γ : ∀ {a b : FreeMonoidalCategory P.gen₀} (x : P.gen₁ a b), φ.hom x ≅ φ.hom x)
    (hfull : ∀ {y : FreeMonoidalCategory P.gen₀} (s s' : BinarySentence P.gen₁ .unit y)
      (η : φ₀.sentence s ⟶ φ₀.sentence s'), ∃ p : Paragraph P.gen₂ s s', φ₀.paragraph p = η)
    (hA : ∀ {y : FreeMonoidalCategory P.gen₀} (s s' : BinarySentence P.gen₁ .unit y)
      (p : Paragraph P.gen₂ s s') (Y) (v : S.space s PUnit.unit Y)
      (w : pieceHom V (letterCat φ) φ.hom c s PUnit.unit Y),
      Ψ.equiv s PUnit.unit Y v = gaugeEquiv V (letterCat φ) γ c s PUnit.unit Y w →
        Ψ.equiv s' PUnit.unit Y (A s s' (φ₀.paragraph p) Y v) =
          gaugeEquiv V (letterCat φ) γ c s' PUnit.unit Y
            (pieceCell V (letterCat φ) φ.hom c (φ.paragraph p) PUnit.unit Y w)) :
    Nonempty (SentenceStates Z φ₀ d S A) := by
  let e {a b : FreeMonoidalCategory P.gen₀} (s : BinarySentence P.gen₁ a b) (X : WordColour J a)
      (Y : WordColour J b) : imageHom Z φ₀ d s X Y ≃ₗ[k] S.space s X Y :=
    f.equiv s X Y ≪≫ₗ gaugeEquiv V (letterCat φ) γ c s X Y ≪≫ₗ (Ψ.equiv s X Y).symm
  have he {a b : FreeMonoidalCategory P.gen₀} (s : BinarySentence P.gen₁ a b) (X : WordColour J a)
      (Y : WordColour J b) (v) : Ψ.equiv s X Y (e s X Y v) =
        gaugeEquiv V (letterCat φ) γ c s X Y (f.equiv s X Y v) :=
    LinearEquiv.apply_symm_apply _ _
  clear_value e
  have hsym {a b : FreeMonoidalCategory P.gen₀} (x : BinaryWord₁.Symbol P.gen₀ a b)
      (X : WordColour J a) (v : imageHom Z φ₀ d (.word (.sym x)) X (symbolPerm x X))
      (hv : f.equiv (.word (.sym x)) X (symbolPerm x X) v = (symPure V (letterCat φ) c x X).inv) :
      e (.word (.sym x)) X (symbolPerm x X) v = S.symVec x X := by
    refine (Ψ.equiv _ _ _).injective ((he _ _ _ _).trans ?_)
    refine (congrArg _ hv).trans ((gaugeEquiv_apply V (letterCat φ) γ c _ _ _ _).trans ?_)
    exact (Category.comp_id _).trans (Ψ.iso_symVec x X).symm
  refine ⟨{
    equiv := e
    equiv_cell := fun s s' η Y v => ?_
    equiv_glue := fun t s X z Y v q => ?_
    equiv_union := fun s t X Y X' Y' v q => ?_
    equiv_id := fun a X => hsym _ X _ (f.equiv_id a X)
    equiv_assoc := fun a b b' X => hsym _ X _ (f.equiv_assoc a b b' X)
    equiv_braid := fun a b X => hsym _ X _ (f.equiv_braid a b X)
    equiv_leftUnitor := fun a X => hsym _ X _ (f.equiv_leftUnitor a X) }⟩
  · obtain ⟨p, rfl⟩ := hfull s s' η
    refine (Ψ.equiv _ _ _).injective ((he _ _ _ _).trans ?_)
    exact (congrArg _ (f.equiv_cell p PUnit.unit Y v)).trans
      (hA s s' p Y _ _ (he s PUnit.unit Y v)).symm
  · refine (Ψ.equiv _ _ _).injective ((he _ _ _ _).trans ?_)
    refine (congrArg _ (f.equiv_glue t s X z Y v q)).trans ?_
    refine (gaugeEquiv_glue V (letterCat φ) γ c t s X z Y _ _).trans ?_
    refine Eq.trans ?_ (Ψ.equiv_glue t s X z Y _ _).symm
    exact congrArg₂ (fun a b => pieceGlue V (letterCat φ) φ.hom c t s X z Y a b)
      (he s X z v).symm (he t z Y q).symm
  · refine (Ψ.equiv _ _ _).injective ((he _ _ _ _).trans ?_)
    refine (congrArg _ (f.equiv_union s t X Y X' Y' v q)).trans ?_
    refine (gaugeEquiv_union V (letterCat φ) γ c s t X Y X' Y' _ _).trans ?_
    refine Eq.trans ?_ (Ψ.equiv_union s t X Y X' Y' _ _).symm
    exact congrArg₂ (fun a b => pieceUnion V (letterCat φ) φ.hom c s t X Y X' Y' a b)
      (he s X Y v).symm (he t X' Y' q).symm

end ShortProofs.TuraevViroExtended.Pieces

end
