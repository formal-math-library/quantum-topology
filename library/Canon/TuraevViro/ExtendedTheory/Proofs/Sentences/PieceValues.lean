/-
The extended theory from a system of pieces compared with the values in linear categories.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.LinearTrees
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.SimpleColours
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.Contexts
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.LinearCoherent
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.Colours
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.SentencePoint
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.SimpleValues

/-!
# The extended theory from pieces

Let a homomorphism be compared, sentence by sentence, with the model of data whose category is
that of the centre by an equivalence `E`, and let a coherent system of pieces be compared with the
values of the data, commuting with the associator, the braiding and the twist.  If the spaces of
the pieces out of the empty word are the images of the operators of the cylinders, paragraphs act
as the state sums of their classes, and gluing a piece commutes with state sums of classes, then
the homomorphism is the extended Turaev–Viro theory.

## Main definitions

* `ShortProofs.TuraevViroExtended.colourHomEquiv`: the morphisms from a colouring into the value
  of a sentence as morphisms of pure tensors in the data.

## Main results

* `ShortProofs.TuraevViroExtended.exists_circleEquivalence`: the centre as the category of the
  circle, through `E`.
* `ShortProofs.TuraevViroExtended.isExtendedTheory_of_pieceValues`: the criterion.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro
open Supplements (circleProduct)
open BordismPresentation BordismPresentation.Model
open CategoryTheory.FinSemisimpleLinCat

universe v v' u

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {k : Type} [Field k]
  {V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, max u v} k}
  {Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
  {I : BuildInput} {hI : I.IsCircleInput} {M : ModularObjectData V.toSymMonBicat}
  {hM : M.IsAnomalyFree}
  (T : SentenceTransport Z (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data)
    (modelOfData M hM))
  {C' : Type max u v} [Category.{v} C']

/-- An equivalence with the category of the data gives one with the category of the circle,
which the comparison carries back to it. -/
theorem exists_circleEquivalence [Preadditive C'] [Linear k C'] (E : C' ≌ Pieces.dataCat V M)
    [E.functor.Additive] [E.functor.Linear k] :
    ∃ (e : C' ≌ (V.imageObj Z TuraevViro.circleObj).carrier) (_ : e.functor.Additive)
      (_ : e.functor.Linear k),
      ∀ x, Nonempty ((circleApp T).functor.obj (e.functor.obj x) ≅ E.functor.obj x) := by
  have := Classification.isEquivalence_functor
    (g := circleApp T) (T.isEquivalence_app (.of PUnit.unit))
  let F : (V.imageObj Z TuraevViro.circleObj).carrier ≌ Pieces.dataCat V M :=
    (circleApp T).functor.asEquivalence
  have : F.functor.Additive := inferInstanceAs (circleApp T).functor.Additive
  have : F.functor.Linear k := inferInstanceAs ((circleApp T).functor.Linear k)
  refine ⟨E.trans F.symm, ?_, ?_, fun x => ⟨F.counitIso.app _⟩⟩
  · exact inferInstanceAs (E.functor ⋙ F.inverse).Additive
  · exact inferInstanceAs ((E.functor ⋙ F.inverse).Linear k)

variable {E : C' ≌ Pieces.dataCat V M} {J : Type} {W : J → C'}

/-- The colours of `n` circles through the comparison. -/
theorem nonempty_circlesApp_colourPure {e : C' ≌ (V.imageObj Z TuraevViro.circleObj).carrier}
    (he : ∀ x, Nonempty ((circleApp T).functor.obj (e.functor.obj x) ≅ E.functor.obj x))
    (n : ℕ) (l : Fin n → J) :
    Nonempty ((circlesApp T n).functor.obj
        ((circleProduct Z n).obj fun j => e.functor.obj (W (l j))) ≅
      Pieces.colourPure V (fun _ => Pieces.dataCat V M) (Pieces.dataColour V M E W)
        (Surfaces.circlesWord n) (circleColour J n l)) := by
  obtain ⟨i⟩ := nonempty_circlesApp_colouring T n fun j => e.functor.obj (W (l j))
  obtain ⟨j⟩ := nonempty_pureWord_iso (V := V) (modelCat (modelOfData M hM)) n
    (x := fun j => (circleApp T).functor.obj (e.functor.obj (W (l j))))
    (y := fun j => E.functor.obj (W (l j))) fun j => he _
  exact ⟨i ≪≫ j ≪≫ eqToIso (pureWord_circleColour (V := V) (fun _ => Pieces.dataCat V M)
    (Pieces.dataColour V M E W) n l).symm⟩

/-- Colourings of circles at the colours of a simple family form a simple family. -/
theorem isSimpleFamily_colouring
    (hc : ∀ g : PUnit.{1}, Pieces.IsSimpleFamily k (Pieces.dataColour V M E W g))
    {e : C' ≌ (V.imageObj Z TuraevViro.circleObj).carrier}
    (he : ∀ x, Nonempty ((circleApp T).functor.obj (e.functor.obj x) ≅ E.functor.obj x))
    (n : ℕ) :
    Pieces.IsSimpleFamily k fun l : Fin n → J =>
      (circleProduct Z n).obj fun j => e.functor.obj (W (l j)) := by
  have : (circlesApp T n).functor.IsEquivalence :=
    T.isEquivalence_castApp (evalWord_circlesWord n)
  have hG := (Pieces.isSimpleFamily_colourPure V (fun _ => Pieces.dataCat V M) hc
    (Surfaces.circlesWord n)).comp_equiv (circleColour J n)
  let F : (V.imageObj Z (TuraevViro.circles n)).carrier ≌
      (Pieces.wordCat V (fun _ => Pieces.dataCat V M) (Surfaces.circlesWord n)).carrier :=
    (circlesApp T n).functor.asEquivalence
  have : F.functor.Additive := inferInstanceAs (circlesApp T n).functor.Additive
  have : F.functor.Linear k := inferInstanceAs ((circlesApp T n).functor.Linear k)
  have hG' := hG.map F.inverse
  let i (l : Fin n → J) := nonempty_circlesApp_colourPure (hI := hI) T (W := W) he n l
  let j l : ((circleProduct Z n).obj fun j => e.functor.obj (W (l j))) ≅
      F.inverse.obj (Pieces.colourPure V (fun _ => Pieces.dataCat V M)
        (Pieces.dataColour V M E W) (Surfaces.circlesWord n) (circleColour J n l)) :=
    F.unitIso.app _ ≪≫ F.inverse.mapIso (i l).some
  refine ⟨generatesSummands_of_iso hG'.generates fun l => ⟨l, ⟨(j l).symm⟩⟩, fun {a b} h f => ?_,
    fun l => ?_⟩
  · rw [← cancel_epi (j a).inv, ← cancel_mono (j b).hom]
    simpa using hG'.eq_zero h ((j a).inv ≫ f ≫ (j b).hom)
  · refine (Function.Bijective.of_comp_iff' (Iso.homCongr (j l) (j l)).bijective _).1 ?_
    simpa [Function.comp_def, Iso.homCongr] using hG'.bijective_smul l

variable (hI) in
/-- The morphisms from a colouring into the value of a sentence, as morphisms of pure tensors in
the data. -/
def colourHomEquiv {e : C' ≌ (V.imageObj Z TuraevViro.circleObj).carrier}
    (θ : (T.functorAt .unit).functor.obj ((unitMap Z).functor.obj V.unitObj) ≅ V.unitObj)
    {n : ℕ} {l : Fin n → J}
    (κ : (circlesApp T n).functor.obj ((circleProduct Z n).obj fun j => e.functor.obj (W (l j))) ≅
      Pieces.colourPure V (fun _ => Pieces.dataCat V M) (Pieces.dataColour V M E W)
        (Surfaces.circlesWord n) (circleColour J n l))
    (s : BinarySentence RibbonGen₁.{0} .unit (Surfaces.circlesWord n)) :
    ((circleProduct Z n).obj (fun j => e.functor.obj (W (l j))) ⟶
        surfaceObject Z (sentenceSurface hI n s)) ≃ₗ[k]
      Pieces.pieceHom V (fun _ => Pieces.dataCat V M) (dataHom.{_, _, _, 0} M)
        (Pieces.dataColour V M E W) s PUnit.unit (circleColour J n l) :=
  have : (circlesApp T n).functor.IsEquivalence :=
    T.isEquivalence_castApp (evalWord_circlesWord n)
  LinearEquiv.ofBijective ((circlesApp T n).functor.mapLinearMap k)
      ⟨(circlesApp T n).functor.map_injective, (circlesApp T n).functor.map_surjective⟩ ≪≫ₗ
    Linear.homCongr k κ (T.valueIso ((unitMap Z).functor.obj V.unitObj) θ (evalWord_circlesWord n)
      (sentenceSurface_heq hI n s))

/-- A morphism after another one, through the identifications. -/
theorem colourHomEquiv_comp {e : C' ≌ (V.imageObj Z TuraevViro.circleObj).carrier}
    (θ : (T.functorAt .unit).functor.obj ((unitMap Z).functor.obj V.unitObj) ≅ V.unitObj)
    {n : ℕ} {l : Fin n → J}
    (κ : (circlesApp T n).functor.obj ((circleProduct Z n).obj fun j => e.functor.obj (W (l j))) ≅
      Pieces.colourPure V (fun _ => Pieces.dataCat V M) (Pieces.dataColour V M E W)
        (Surfaces.circlesWord n) (circleColour J n l))
    {s s' : BinarySentence RibbonGen₁.{0} .unit (Surfaces.circlesWord n)}
    (t : surfaceObject Z (sentenceSurface hI n s) ⟶ surfaceObject Z (sentenceSurface hI n s'))
    (x : (circleProduct Z n).obj (fun j => e.functor.obj (W (l j))) ⟶
      surfaceObject Z (sentenceSurface hI n s))
    {u} (hu : (circlesApp T n).functor.map t ≫
        (T.valueIso ((unitMap Z).functor.obj V.unitObj) θ (evalWord_circlesWord n)
          (sentenceSurface_heq hI n s')).hom =
      (T.valueIso ((unitMap Z).functor.obj V.unitObj) θ (evalWord_circlesWord n)
          (sentenceSurface_heq hI n s)).hom ≫ u) :
    colourHomEquiv hI T θ κ s' (x ≫ t) = colourHomEquiv hI T θ κ s x ≫ u := by
  change (κ.inv ≫ (circlesApp T n).functor.map (x ≫ t)) ≫ _ =
    ((κ.inv ≫ (circlesApp T n).functor.map x) ≫ _) ≫ u
  refine (congrArg (fun f => (κ.inv ≫ f) ≫ _) (Functor.map_comp _ x t)).trans ?_
  exact ((Category.assoc _ _ _).trans (congrArg (κ.inv ≫ ·) (Category.assoc _ _ _))).trans
    ((congrArg (κ.inv ≫ (circlesApp T n).functor.map x ≫ ·) hu).trans
      ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm)

/-- The value of a class after a morphism acts as in the model. -/
theorem colourHomEquiv_cell {e : C' ≌ (V.imageObj Z TuraevViro.circleObj).carrier}
    (θ : (T.functorAt .unit).functor.obj ((unitMap Z).functor.obj V.unitObj) ≅ V.unitObj)
    (hc : ∀ g : PUnit.{1}, Pieces.IsSimpleFamily k (Pieces.dataColour V M E W g))
    {n : ℕ} {l : Fin n → J}
    (κ : (circlesApp T n).functor.obj ((circleProduct Z n).obj fun j => e.functor.obj (W (l j))) ≅
      Pieces.colourPure V (fun _ => Pieces.dataCat V M) (Pieces.dataColour V M E W)
        (Surfaces.circlesWord n) (circleColour J n l))
    {s s' : BinarySentence RibbonGen₁.{0} .unit (Surfaces.circlesWord n)}
    {p' : Paragraph CylinderCell.{0} s s'} {p : Paragraph RibbonGen₂.{0} s s'}
    (hp : V.toSymMonBicat.evalParagraph (fun _ => Pieces.dataCat V M) (dataHom.{_, _, _, 0} M)
      (fun c : CylinderCell _ _ => dataHom₂ M c.1) p' = (modelOfData M hM).paragraph p)
    {η : sentenceSurface hI n s ⟶ sentenceSurface hI n s'}
    (hη : η ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph p)
    (x : (circleProduct Z n).obj (fun j => e.functor.obj (W (l j))) ⟶
      surfaceObject Z (sentenceSurface hI n s)) :
    (Pieces.linearSystem V (fun _ => Pieces.dataCat V M) (dataHom.{_, _, _, 0} M)
      (Pieces.dataColour V M E W) (fun c : CylinderCell _ _ => dataHom₂ M c.1) hc).act p'
        PUnit.unit (circleColour J n l) (colourHomEquiv hI T θ κ s x) =
      colourHomEquiv hI T θ κ s' (x ≫ cobordismValue Z η) := by
  refine Eq.trans ?_ (colourHomEquiv_comp T θ κ (cobordismValue Z η) x
    (T.map_valueIso_cell _ θ (evalWord_circlesWord n) (sentenceSurface_heq hI n s)
      (sentenceSurface_heq hI n s') p hη)).symm
  refine (Pieces.pieceCell_apply V (fun _ => Pieces.dataCat V M) (dataHom.{_, _, _, 0} M)
    (Pieces.dataColour V M E W) _ _ _ _).trans ?_
  rw [hp]
  rfl

/-- A whiskered morphism after a morphism is the functor of the sentence at the whiskered one. -/
theorem colourHomEquiv_whisker {e : C' ≌ (V.imageObj Z TuraevViro.circleObj).carrier}
    (θ : (T.functorAt .unit).functor.obj ((unitMap Z).functor.obj V.unitObj) ≅ V.unitObj)
    {m n : ℕ} {l : Fin n → J}
    (κ : (circlesApp T n).functor.obj ((circleProduct Z n).obj fun j => e.functor.obj (W (l j))) ≅
      Pieces.colourPure V (fun _ => Pieces.dataCat V M) (Pieces.dataColour V M E W)
        (Surfaces.circlesWord n) (circleColour J n l))
    {h : BinarySentence RibbonGen₁.{0} (Surfaces.circlesWord m) (Surfaces.circlesWord n)}
    {h₀ : TuraevViro.circles m ⟶ TuraevViro.circles n}
    (hh : h₀ ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence h)
    {s s' : BinarySentence RibbonGen₁.{0} .unit (Surfaces.circlesWord m)}
    (q : sentenceSurface hI n (h.comp s) = sentenceSurface hI m s ≫ h₀)
    (q' : sentenceSurface hI n (h.comp s') = sentenceSurface hI m s' ≫ h₀)
    (t : surfaceObject Z (sentenceSurface hI m s) ⟶ surfaceObject Z (sentenceSurface hI m s'))
    (x : (circleProduct Z n).obj (fun j => e.functor.obj (W (l j))) ⟶
      surfaceObject Z (sentenceSurface hI n (h.comp s))) :
    colourHomEquiv hI T θ κ (h.comp s') (x ≫ cobordismValue Z (eqToHom q) ≫
        (whiskerObjectIso Z h₀ _).hom ≫ (middleMap Z h₀).functor.map t ≫
          (whiskerObjectIso Z h₀ _).inv ≫ cobordismValue Z (eqToHom q'.symm)) =
      colourHomEquiv hI T θ κ (h.comp s) x ≫
        (Pieces.sentenceMap V (fun _ => Pieces.dataCat V M) (dataHom.{_, _, _, 0} M)
          h).functor.map ((T.valueIso ((unitMap Z).functor.obj V.unitObj) θ
            (evalWord_circlesWord m) (sentenceSurface_heq hI m s)).inv ≫
          (circlesApp T m).functor.map t ≫
            (T.valueIso ((unitMap Z).functor.obj V.unitObj) θ (evalWord_circlesWord m)
              (sentenceSurface_heq hI m s')).hom) :=
  colourHomEquiv_comp T θ κ _ x
    (T.map_valueIso_whisker _ θ (evalWord_circlesWord m) (evalWord_circlesWord n) hh
      (sentenceSurface_heq hI m s) (sentenceSurface_heq hI m s')
      (sentenceSurface_heq hI n (h.comp s)) (sentenceSurface_heq hI n (h.comp s')) q q' t)

section Glue

variable {hc : ∀ g : PUnit.{1}, Pieces.IsSimpleFamily k (Pieces.dataColour V M E W g)}
  {S : Pieces.PieceSystem.{v'} J k CylinderCell.{0}}
  (φ : Pieces.WordIso S (Pieces.linearSystem V (fun _ => Pieces.dataCat V M)
    (dataHom.{_, _, _, 0} M) (Pieces.dataColour V M E W)
    (fun c : CylinderCell _ _ => dataHom₂ M c.1) hc))

/-- Linear maps which agree on glued pieces, up to a morphism `u` between the first factors,
agree up to the functor of the second at `u`. -/
theorem apply_symm_eq_of_glue {a b d : FreeMonoidalCategory PUnit.{1}}
    {h : BinarySentence RibbonGen₁.{0} b d} {s s' : BinarySentence RibbonGen₁.{0} a b}
    {X : Pieces.WordColour J a} {Y : Pieces.WordColour J d} {N : Type*} [AddCommGroup N]
    [Module k N] (L : S.space (h.comp s) X Y →ₗ[k] N) (L' : S.space (h.comp s') X Y →ₗ[k] N)
    (u : (Pieces.sentenceMap V (fun _ => Pieces.dataCat V M) (dataHom.{_, _, _, 0} M) s).functor.obj
        (Pieces.colourPure V (fun _ => Pieces.dataCat V M) (Pieces.dataColour V M E W) a X) ⟶
      (Pieces.sentenceMap V (fun _ => Pieces.dataCat V M) (dataHom.{_, _, _, 0} M) s').functor.obj
        (Pieces.colourPure V (fun _ => Pieces.dataCat V M) (Pieces.dataColour V M E W) a X))
    (hL : ∀ i v, ∃ w, φ.equiv s' X i w = φ.equiv s X i v ≫ u ∧
      ∀ y, L (S.glue h s X i Y v y) = L' (S.glue h s' X i Y w y))
    (x : Pieces.pieceHom V (fun _ => Pieces.dataCat V M) (dataHom.{_, _, _, 0} M)
      (Pieces.dataColour V M E W) (h.comp s) X Y) :
    L ((φ.equiv (h.comp s) X Y).symm x) = L' ((φ.equiv (h.comp s') X Y).symm
      (x ≫ (Pieces.sentenceMap V (fun _ => Pieces.dataCat V M) (dataHom.{_, _, _, 0} M)
        h).functor.map u)) := by
  let H := Pieces.sentenceMap V (fun _ => Pieces.dataCat V M) (dataHom.{_, _, _, 0} M) h
  let R := (φ.equiv (h.comp s') X Y).symm.toLinearMap ∘ₗ
    Linear.rightComp k
      (Pieces.colourPure V (fun _ => Pieces.dataCat V M) (Pieces.dataColour V M E W) d Y)
      (H.functor.map u) ∘ₗ (φ.equiv (h.comp s) X Y).toLinearMap
  have key : L = L' ∘ₗ R := by
    refine S.ext_glue (L := L) (L' := L' ∘ₗ R) fun i v y => ?_
    obtain ⟨w, hw, hy⟩ := hL i v
    refine (hy y).trans (congrArg (fun f => L' f) ((φ.equiv (h.comp s') X Y).eq_symm_apply.2 ?_))
    refine (φ.equiv_glue h s' X i Y w y).trans ?_
    refine Eq.trans ?_ (congrArg (fun f => f ≫ H.functor.map u)
      (φ.equiv_glue h s X i Y v y)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (φ.equiv h i Y y ≫ ·)
      ((congrArg H.functor.map hw).trans (Functor.map_comp _ _ _))
  exact (LinearMap.congr_fun key _).trans (congrArg
    (fun f => L' ((φ.equiv (h.comp s') X Y).symm (f ≫ H.functor.map u)))
    (LinearEquiv.apply_symm_apply _ x))

variable {e : C' ≌ (V.imageObj Z TuraevViro.circleObj).carrier}
  (θ : (T.functorAt .unit).functor.obj ((unitMap Z).functor.obj V.unitObj) ≅ V.unitObj)

variable (hI) in
/-- Morphisms from a colouring into the value of a sentence as elements of a space `N` identified
with the space of the sentence. -/
def pieceValue {n : ℕ} {l : Fin n → J}
    (κ : (circlesApp T n).functor.obj ((circleProduct Z n).obj fun j => e.functor.obj (W (l j))) ≅
      Pieces.colourPure V (fun _ => Pieces.dataCat V M) (Pieces.dataColour V M E W)
        (Surfaces.circlesWord n) (circleColour J n l))
    {s : BinarySentence RibbonGen₁.{0} .unit (Surfaces.circlesWord n)} {N : Type*}
    [AddCommGroup N] [Module k N] (ι : S.space s PUnit.unit (circleColour J n l) ≃ₗ[k] N) :
    ((circleProduct Z n).obj (fun j => e.functor.obj (W (l j))) ⟶
      surfaceObject Z (sentenceSurface hI n s)) ≃ₗ[k] N :=
  colourHomEquiv hI T θ κ s ≪≫ₗ (φ.equiv s PUnit.unit (circleColour J n l)).symm ≪≫ₗ ι

/-- A map of the spaces which is the action of a paragraph commuting with the comparison is
composition with the value of the class. -/
theorem pieceValue_cell {n : ℕ} {l : Fin n → J}
    (κ : (circlesApp T n).functor.obj ((circleProduct Z n).obj fun j => e.functor.obj (W (l j))) ≅
      Pieces.colourPure V (fun _ => Pieces.dataCat V M) (Pieces.dataColour V M E W)
        (Surfaces.circlesWord n) (circleColour J n l))
    {s s' : BinarySentence RibbonGen₁.{0} .unit (Surfaces.circlesWord n)}
    {N N' : Type*} [AddCommGroup N] [Module k N] [AddCommGroup N'] [Module k N']
    (ι : S.space s PUnit.unit (circleColour J n l) ≃ₗ[k] N)
    (ι' : S.space s' PUnit.unit (circleColour J n l) ≃ₗ[k] N') (L : N → N')
    {p' : Paragraph CylinderCell.{0} s s'} (hL : ∀ v, L (ι v) = ι' (S.act p' _ _ v))
    (hcomm : φ.Commutes p') {p : Paragraph RibbonGen₂.{0} s s'}
    (hp : V.toSymMonBicat.evalParagraph (fun _ => Pieces.dataCat V M) (dataHom.{_, _, _, 0} M)
      (fun c : CylinderCell _ _ => dataHom₂ M c.1) p' = (modelOfData M hM).paragraph p)
    {η : sentenceSurface hI n s ⟶ sentenceSurface hI n s'}
    (hη : η ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph p)
    (x : (circleProduct Z n).obj (fun j => e.functor.obj (W (l j))) ⟶
      surfaceObject Z (sentenceSurface hI n s)) :
    L (pieceValue hI T φ θ κ ι x) = pieceValue hI T φ θ κ ι' (x ≫ cobordismValue Z η) := by
  refine (hL _).trans (congrArg ι' ((φ.equiv s' _ _).eq_symm_apply.2 ?_))
  refine ((hcomm _ _ _).trans (congrArg _ (LinearEquiv.apply_symm_apply _ _))).trans ?_
  exact colourHomEquiv_cell T θ hc κ hp hη x

/-- A map of the spaces which commutes with gluing pieces onto given ones is composition with
the whiskered morphism. -/
theorem pieceValue_whisker {m n : ℕ} {l' : Fin n → J}
    (κ : (circlesApp T n).functor.obj ((circleProduct Z n).obj fun j => e.functor.obj (W (l' j))) ≅
      Pieces.colourPure V (fun _ => Pieces.dataCat V M) (Pieces.dataColour V M E W)
        (Surfaces.circlesWord n) (circleColour J n l'))
    (κ₀ : ∀ l : Fin m → J,
      (circlesApp T m).functor.obj ((circleProduct Z m).obj fun j => e.functor.obj (W (l j))) ≅
        Pieces.colourPure V (fun _ => Pieces.dataCat V M) (Pieces.dataColour V M E W)
          (Surfaces.circlesWord m) (circleColour J m l))
    {h : BinarySentence RibbonGen₁.{0} (Surfaces.circlesWord m) (Surfaces.circlesWord n)}
    {h₀ : TuraevViro.circles m ⟶ TuraevViro.circles n}
    (hh : h₀ ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence h)
    {s s' : BinarySentence RibbonGen₁.{0} .unit (Surfaces.circlesWord m)}
    (q : sentenceSurface hI n (h.comp s) = sentenceSurface hI m s ≫ h₀)
    (q' : sentenceSurface hI n (h.comp s') = sentenceSurface hI m s' ≫ h₀)
    (t : surfaceObject Z (sentenceSurface hI m s) ⟶ surfaceObject Z (sentenceSurface hI m s'))
    {N N' : Type*} [AddCommGroup N] [Module k N] [AddCommGroup N'] [Module k N']
    (ι : S.space (h.comp s) PUnit.unit (circleColour J n l') ≃ₗ[k] N)
    (ι' : S.space (h.comp s') PUnit.unit (circleColour J n l') ≃ₗ[k] N') (L : N →ₗ[k] N')
    {N₀ N₀' : (Fin m → J) → Type*} [∀ l, AddCommGroup (N₀ l)] [∀ l, Module k (N₀ l)]
    [∀ l, AddCommGroup (N₀' l)] [∀ l, Module k (N₀' l)]
    (ι₀ : ∀ l, S.space s PUnit.unit (circleColour J m l) ≃ₗ[k] N₀ l)
    (ι₀' : ∀ l, S.space s' PUnit.unit (circleColour J m l) ≃ₗ[k] N₀' l)
    (L₀ : ∀ l, N₀ l → N₀' l)
    (hglue : ∀ l v w, L₀ l (ι₀ l v) = ι₀' l w → ∀ y,
      L (ι (S.glue h s _ _ _ v y)) = ι' (S.glue h s' _ _ _ w y))
    (ht : ∀ l x, L₀ l (pieceValue hI T φ θ (κ₀ l) (ι₀ l) x) =
      pieceValue hI T φ θ (κ₀ l) (ι₀' l) (x ≫ t))
    (x : (circleProduct Z n).obj (fun j => e.functor.obj (W (l' j))) ⟶
      surfaceObject Z (sentenceSurface hI n (h.comp s))) :
    L (pieceValue hI T φ θ κ ι x) = pieceValue hI T φ θ κ ι' (x ≫ cobordismValue Z (eqToHom q) ≫
      (whiskerObjectIso Z h₀ _).hom ≫ (middleMap Z h₀).functor.map t ≫
        (whiskerObjectIso Z h₀ _).inv ≫ cobordismValue Z (eqToHom q'.symm)) := by
  refine Eq.trans ?_ (congrArg (fun f => ι' ((φ.equiv (h.comp s') _ _).symm f))
    (colourHomEquiv_whisker T θ κ hh q q' t x).symm)
  refine apply_symm_eq_of_glue φ (L ∘ₗ ι.toLinearMap) ι'.toLinearMap _ (fun c v => ?_)
    (colourHomEquiv hI T θ κ (h.comp s) x)
  obtain ⟨l, rfl⟩ := (circleColour J m).surjective c
  obtain ⟨x₁, hx₁⟩ := (colourHomEquiv hI T θ (κ₀ l) s).surjective (φ.equiv s _ _ v)
  refine ⟨(φ.equiv s' _ _).symm (colourHomEquiv hI T θ (κ₀ l) s' (x₁ ≫ t)), ?_,
    hglue l v _ ((congrArg (fun y => L₀ l (ι₀ l y))
      ((φ.equiv s _ _).eq_symm_apply.2 hx₁.symm)).trans (ht l x₁))⟩
  refine (LinearEquiv.apply_symm_apply _ _).trans ?_
  exact (colourHomEquiv_comp T θ (κ₀ l) t x₁ (Iso.hom_inv_id_assoc _ _).symm).trans
    (congrArg (fun f => f ≫ _) hx₁)

end Glue

section Criterion

variable [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  {D : {D : k // TensorCat.IsGlobalDimension k C D}}
  {E : DrinfeldCenter C ≌ Pieces.dataCat V M} (z : J → DrinfeldCenter C)
  {hc : ∀ g : PUnit.{1}, Pieces.IsSimpleFamily k (Pieces.dataColour V M E (fun i => (z i)ᘁ) g)}
  {S : Pieces.PieceSystem.{v'} J k CylinderCell.{0}}
  (φ : Pieces.WordIso S (Pieces.linearSystem V (fun _ => Pieces.dataCat V M)
    (dataHom.{_, _, _, 0} M) (Pieces.dataColour V M E fun i => (z i)ᘁ)
    (fun c : CylinderCell _ _ => dataHom₂ M c.1) hc))

/-- **The extended theory from pieces.** -/
theorem isExtendedTheory_of_pieceValues [DecidableEq J] (hD₀ : D.1 ≠ 0)
    (hcircle : ∀ P : BalancedPseudomonoid (BordismBicat 1),
      (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P →
        V.IsBalancedCategoryOfImage Z P (DrinfeldCenter C)
          (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
            PivotalCategoryB.pivotalIso_naturality))
    (hproj : ∀ {n : ℕ}
      {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {W : TwoBordism f f'} {T : SurfaceTriangulation false f (markedPoint n)}
      {T' : SurfaceTriangulation false f' (markedPoint n)}
      (K : CobordismTriangulation W T T') (Y : Fin n → Center C),
      T'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
        K.relative.map k Y r D ∘ₗ T.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hcylinder : ∀ {n : ℕ}
      {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (T : SurfaceTriangulation false f (markedPoint n)), T.IsChordFree →
      ∃ (W : TwoBordism f f) (K : CobordismTriangulation W T T),
        TwoBordism.Class.mk W = 𝟙 f ∧ ∀ Y : Fin n → Center C,
          T.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
            T.closure.projector k Y ⟨r.1, r.2.1⟩)
    {e : DrinfeldCenter C ≌ (V.imageObj Z TuraevViro.circleObj).carrier} [e.functor.Additive]
    [e.functor.Linear k]
    (he : ∀ x, Nonempty ((circleApp T).functor.obj (e.functor.obj x) ≅ E.functor.obj x))
    (hS : S.IsCoherent) (hspan : S.IsSpanned)
    (halpha : φ.Commutes (Paragraph.ofGen (G₂ := CylinderCell.{0}) ⟨.alpha, .alpha⟩))
    (hbeta : φ.Commutes (Paragraph.ofGen (G₂ := CylinderCell.{0}) ⟨.beta, .beta⟩))
    (htheta : φ.Commutes (Paragraph.ofGen (G₂ := CylinderCell.{0}) ⟨.theta, .theta⟩))
    (U : ∀ n s, SurfaceTriangulation false (sentenceSurface hI n s) (markedPoint n))
    (hU : ∀ n s, (U n s).IsChordFree) (hUU : ∀ n s s', (U n s).AgreeOnCircles (U n s'))
    (hsys : ∀ n s (U' : SurfaceTriangulation false (sentenceSurface hI n s) (markedPoint n)),
      U'.IsChordFree → ∃ A : InsertionSystem r D Z (𝟙 (TuraevViro.circles n)) e
        (sentenceSurface hI n) (U n) (fun (l : Fin n → J) j => z (l j)),
        ∀ s', (A.surface s').AgreeOnCircles U')
    (ι : ∀ n (s : BinarySentence RibbonGen₁.{0} .unit (Surfaces.circlesWord n)) (l : Fin n → J),
      S.space s PUnit.unit (circleColour J n l) ≃ₗ[k]
        LinearMap.range ((U n s).closure.projector k (fun j => (z (l j) : Center C))
          ⟨r.1, r.2.1⟩))
    (hact : ∀ n (s s' : BinarySentence RibbonGen₁.{0} .unit (Surfaces.circlesWord n))
      (p : Paragraph CylinderCell.{0} s s') (η : sentenceSurface hI n s ⟶ sentenceSurface hI n s'),
      η ≍ (BordismBicat 1).evalParagraph (fun _ => I.data.obj) (dataHom.{1, 1, 1, 0} I.data)
        (fun c : CylinderCell _ _ => dataHom₂ I.data c.1) p →
      ∀ X : TwoBordism (sentenceSurface hI n s) (sentenceSurface hI n s'),
        TwoBordism.Class.mk X = η → ∀ (K : CobordismTriangulation X (U n s) (U n s'))
          (l : Fin n → J) v, K.value k (fun j => (z (l j) : Center C)) r D (ι n s l v).1 =
            (ι n s' l (S.act p _ _ v)).1)
    (hglue : ∀ m n (h : BinarySentence RibbonGen₁.{0} (Surfaces.circlesWord m)
        (Surfaces.circlesWord n)) (h₀ : TuraevViro.circles m ⟶ TuraevViro.circles n),
      h₀ ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).sentence h →
      ∀ s s' (q : sentenceSurface hI n (h.comp s) = sentenceSurface hI m s ≫ h₀)
        (q' : sentenceSurface hI n (h.comp s') = sentenceSurface hI m s' ≫ h₀)
        (η : sentenceSurface hI m s ⟶ sentenceSurface hI m s') (X : TwoBordism _ _),
        TwoBordism.Class.mk X = η → ∀ (K : CobordismTriangulation X (U m s) (U m s'))
          (X' : TwoBordism _ _),
        TwoBordism.Class.mk X' = eqToHom q ≫ η ▷ h₀ ≫ eqToHom q'.symm →
        ∀ (K' : CobordismTriangulation X' (U n (h.comp s)) (U n (h.comp s')))
          (l : Fin m → J) (l' : Fin n → J) v w,
          K.value k (fun j => (z (l j) : Center C)) r D (ι m s l v).1 = (ι m s' l w).1 →
          ∀ y, K'.value k (fun j => (z (l' j) : Center C)) r D
              (ι n (h.comp s) l' (S.glue h s _ _ _ v y)).1 =
            (ι n (h.comp s') l' (S.glue h s' _ _ _ w y)).1) :
    IsExtendedTheory Z C r D := by
  have hlin := Pieces.isCoherent_linearSystem V (fun _ => Pieces.dataCat V M)
    (dataHom.{_, _, _, 0} M) (Pieces.dataColour V M E fun i => (z i)ᘁ)
    (fun c : CylinderCell _ _ => dataHom₂ M c.1) hc
  obtain ⟨θ⟩ : Nonempty ((T.functorAt .unit).functor.obj ((unitMap Z).functor.obj V.unitObj) ≅
      V.unitObj) := T.nonempty_app_unit.map fun i => appIso i V.unitObj
  let κ (n : ℕ) (l : Fin n → J) :=
    nonempty_circlesApp_colourPure (hI := hI) T (W := fun i => (z i)ᘁ) he n l
  let Φ n s l := pieceValue hI T φ (e := e) θ (κ n l).some (ι n s l)
  have cell : ∀ n s s' (p : Paragraph CylinderCell.{0} s s')
      (p' : Paragraph anomalyFreeModularPresentation.{0}.gen₂ s s'), φ.Commutes p →
      (BordismBicat 1).evalParagraph (fun _ => I.data.obj) (dataHom.{1, 1, 1, 0} I.data)
          (fun c : CylinderCell _ _ => dataHom₂ I.data c.1) p =
        (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph p' →
      V.toSymMonBicat.evalParagraph (fun _ => Pieces.dataCat V M) (dataHom.{_, _, _, 0} M)
          (fun c : CylinderCell _ _ => dataHom₂ M c.1) p = (modelOfData M hM).paragraph p' →
      ∀ η : sentenceSurface hI n s ⟶ sentenceSurface hI n s',
        η ≍ (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph p' →
        IsSimpleMorphism D z (Φ n s) (Φ n s') η (cobordismValue Z η) := by
    intro n s s' p p' hp h₀ h₁ η hη X hX K l x
    have key := (pieceValue_cell T φ θ (κ n l).some (ι n s l) (ι n s' l)
      (ShortProofs.TuraevViro.rangeValue k r D K (fun j => (z (l j) : Center C)))
      (fun v => Subtype.ext (hact n s s' p η (hη.trans (heq_of_eq h₀.symm)) X hX K l v))
      hp h₁ hη x)
    exact congrArg Subtype.val key
  refine isExtendedTheory_of_simpleValues (e := e) z hI hD₀ hcircle hproj hcylinder
    (isSimpleFamily_colouring (hI := hI) T hc he) U hU hUU hsys Φ ?_ ?_ ?_
  · intro n s s' p' hp' η hη
    exact cell n s s' (coherencePart p' hp') p'
      (φ.equiv_act_of_isCoherence hS hlin hspan _ (isCoherence_coherencePart p' hp'))
      (evalParagraph_coherencePart _ _ p' hp') (evalParagraph_coherencePart _ _ p' hp') η hη
  · intro m n h h₀ hh s s' q q' η t ht X' hX' K' l' x
    obtain ⟨X, hX⟩ := exists_mk_eq η
    obtain ⟨K⟩ := nonempty_cobordismTriangulation X (hUU m s s') (hU m s).haveNoCommonChord
    have key := (pieceValue_whisker T φ θ (κ n l').some (fun l => (κ m l).some)
      hh q q' t (ι n (h.comp s) l') (ι n (h.comp s') l')
      (ShortProofs.TuraevViro.rangeValue k r D K' (fun j => (z (l' j) : Center C)))
      (fun l => ι m s l) (fun l => ι m s' l)
      (fun l => ShortProofs.TuraevViro.rangeValue k r D K (fun j => (z (l j) : Center C)))
      (fun l v w hw y => Subtype.ext (hglue m n h h₀ hh s s' q q' η X hX K X' hX' K' l l' v w
        (congrArg Subtype.val hw) y))
      (fun l x₁ => Subtype.ext (ht X hX K l x₁)) x)
    exact congrArg Subtype.val key
  · intro a b f f' c hcell n K η hη
    have hp : φ.Commutes (Paragraph.ofGen (G₂ := CylinderCell.{0}) ⟨c, hcell⟩) := by
      cases hcell <;> assumption
    exact cell n _ _ (K.paragraph (Paragraph.ofGen (G₂ := CylinderCell.{0}) ⟨c, hcell⟩))
      (K.paragraph (Paragraph.ofGen c)) (φ.commutes_paragraph hS hlin K hp)
      (evalParagraph_cylinderCell _ _ _ _ K ⟨c, hcell⟩)
      (evalParagraph_cylinderCell _ _ _ _ K ⟨c, hcell⟩) η hη

end Criterion

end ShortProofs.TuraevViroExtended

end
