/-
The surfaces of sentences out of the empty word from a choice of pieces.
-/
import Canon.Lemmas.BordismPresentation.Model.Build
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.CylinderCells
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumSystem
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnbentPiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.PieceValues

/-!
# The surfaces of chosen pieces

The pieces chosen for the sentences from the empty word into the word of `n` circles are
triangulated surfaces bounded by the circles, on one triangulation of them, with no chord.  At
colours of the circles the images of the operators of their cylinders are the spaces of the
pieces, the state sum of a class is the value of the class, so paragraphs act as in the system of
pieces, and gluing commutes with state sums as soon as it commutes with values of classes.

## Main results

* `ShortProofs.TuraevViroExtended.exists_unbentFamily`: unbent pieces over equal curves.
* `ShortProofs.TuraevViroExtended.exists_circleLetters`: the circles as letters of their word.
* `ShortProofs.TuraevViroExtended.exists_sentenceSpaces`: the surfaces of one number of circles.
-/

open Function CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro DefectTQFT
open BordismPresentation BordismPresentation.Model
open BordismPresentation.Generation (valueBordism)
open ShortProofs.TuraevViro (rangeValue)
open ShortProofs.TuraevViroExtended.Pieces (MarkedCurve Piece PieceChoice CircleColours wordCurve
  letterColour colourSpace WordColour)
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) (hD₀ : D.1 ≠ 0)

include hD₀ in
/-- **Pieces out of the empty curve over an equal curve**: surfaces on one triangulation of it,
without chords, with the spaces and the values of the pieces. -/
theorem exists_unbentFamily {N N' : BordismB.ClosedOrientedManifold 1} (hN : N' = N) {σ : Type}
    {F' : σ → BordismB (BordismB.ClosedOrientedManifold.empty 1) N'}
    {F : σ → BordismB (BordismB.ClosedOrientedManifold.empty 1) N} (hF : ∀ s, F' s ≍ F s)
    {A : MarkedCurve (BordismB.ClosedOrientedManifold.empty 1)} {B : MarkedCurve N'}
    (P : ∀ s, Piece A B (F' s)) {ι : Type} [Fintype ι] {p : ι → N.carrier} (e : ι ≃ B.Letter)
    (hp : (fun j => B.point (e j)) ≍ p) {L : Type} {Y : L → B.Letter → Center C}
    {X₀ : L → A.Letter → Center C} {X : L → ι → Center C} (hX : ∀ l j, Y l (e j) = X l j) :
    ∃ (U : ∀ s, SurfaceTriangulation false (F s) p)
      (Φ : ∀ s l, (P s).space k ⟨r.1, r.2.1⟩ (Y l) (X₀ l) ≃ₗ[k]
        LinearMap.range ((U s).closure.projector k (X l) ⟨r.1, r.2.1⟩)),
      (∀ s, (U s).IsChordFree) ∧ (∀ s s', (U s).AgreeOnCircles (U s')) ∧
      (∃ (T₁ : TriangulationB N.carrier) (mk : ι → Fin T₁.numVertices)
        (col : Fin T₁.numVertices → ι),
        T₁.IsOfClass (𝓡 1) 1 ∧ (∀ j, T₁.simplex {mk j} = {p j}) ∧ (∀ j, col (mk j) = j) ∧
        (∀ u x, {u, x} ∈ T₁.faces → col u = col x) ∧
        (∀ u x, col u = col x → Relation.ReflTransGen (fun a b => {a, b} ∈ T₁.faces) u x) ∧
        ∀ s, ∃ A' : FullEndsTriangulation (F s) A.triangulation T₁,
          (U s).triangulation = A'.T) ∧
      ∀ s s' (W : TwoBordism (F s) (F s')) (c : TwoBordism.Class (F' s) (F' s')),
        c ≍ TwoBordism.Class.mk W → ∀ (K : CobordismTriangulation W (U s) (U s')) l v,
          K.value k (X l) r D (Φ s l v).1 =
            (Φ s' l ((P s).value k r D (P s') (Y l) (X₀ l) c v)).1 := by
  subst hN
  obtain rfl : F' = F := funext fun s => eq_of_heq (hF s)
  have hp' : ∀ j, B.point (e j) = p j := fun j => congrFun (eq_of_heq hp) j
  refine ⟨fun s => (P s).unbent e hp', fun s l => ((P s).unbentEquiv e hp' k r (hX l)).symm,
    fun s => (P s).isChordFree_unbent e hp', fun s s' => (P s).agreeOnCircles_unbent e hp' (P s'),
    ⟨B.triangulation, fun j => B.mark (e j), fun v => e.symm (B.letter v), B.isOfClass,
      fun j => (B.simplex_mark (e j)).trans (congrArg _ (hp' j)),
      fun j => (congrArg e.symm (B.letter_mark (e j))).trans (e.symm_apply_apply j),
      fun u x h => congrArg e.symm (B.letter_eq u x h),
      fun u x h => B.connected u x (e.symm.injective h),
      fun s => ⟨(P s).toFullEndsTriangulation, (P s).unbent_triangulation e hp'⟩⟩,
    fun s s' W c hc K l v => ?_⟩
  obtain rfl := eq_of_heq hc
  obtain ⟨x, rfl⟩ := ((P s).unbentEquiv e hp' k r (hX l) (X₀ := X₀ l)).surjective v
  rw [LinearEquiv.symm_apply_apply, ← Piece.unbentEquiv_rangeValue e hp' k r (hX l) D hD₀,
    LinearEquiv.symm_apply_apply]
  exact (ShortProofs.TuraevViro.coe_rangeValue k r D K (X l) x).symm

/-- The point at one circle and given points at the others, over equal curves. -/
theorem cases_heq {M M' : (BordismBicat 1).carrier} (h : M = M') {n : ℕ}
    {f : Fin n → (Oriented.CobBicat.as M).carrier} {g : Fin n → (Oriented.CobBicat.as M').carrier}
    (hfg : f ≍ g) :
    (Fin.cases (Sum.inl (1 : Circle)) fun i => Sum.inr (f i) : Fin (n + 1) →
        (Oriented.CobBicat.as ((BordismBicat 1).monoidal.tensorObj TuraevViro.circleObj M)).carrier) ≍
      (Fin.cases (Sum.inl (1 : Circle)) fun i => Sum.inr (g i) : Fin (n + 1) →
        (Oriented.CobBicat.as ((BordismBicat 1).monoidal.tensorObj TuraevViro.circleObj M')).carrier) := by
  subst h
  obtain rfl := eq_of_heq hfg
  exact HEq.rfl

variable {A₀ : MarkedCurve circle} [hA₀ : Unique A₀.Letter] (hA : ∀ j, A₀.point j = (1 : Circle))

include hA in
/-- **The circles as the letters of their word**, in order. -/
theorem exists_circleLetters : ∀ n, ∃ e : Fin n ≃ (wordCurve A₀ (Surfaces.circlesWord n)).Letter,
    (fun j => (wordCurve A₀ (Surfaces.circlesWord n)).point (e j)) ≍ markedPoint n ∧
      ∀ (J : Type) (l : Fin n → J) (j : Fin n),
        letterColour (A₀ := A₀) (Surfaces.circlesWord n) (circleColour J n l) (e j) = l j
  | 0 => ⟨@Equiv.equivOfIsEmpty _ _ _ (inferInstanceAs (IsEmpty PEmpty)),
      heq_of_eq (funext fun j => j.elim0), fun _ _ j => j.elim0⟩
  | n + 1 => by
    obtain ⟨e, he, hl⟩ := exists_circleLetters n
    let e' : Fin (n + 1) ≃
        A₀.Letter ⊕ (wordCurve A₀ (Surfaces.circlesWord n)).Letter :=
      { toFun := Fin.cases (Sum.inl hA₀.default) fun i => Sum.inr (e i)
        invFun := Sum.elim (fun _ => 0) fun x => (e.symm x).succ
        left_inv := fun i => by cases i using Fin.cases <;> simp
        right_inv := fun x => by
          rcases x with x | x
          · exact congrArg Sum.inl (hA₀.uniq x).symm
          · simp }
    refine ⟨e', HEq.trans (heq_of_eq (funext fun i => ?_))
      (cases_heq (evalWord_circlesWord n) he), fun J l j => ?_⟩
    · cases i using Fin.cases with
      | zero => exact congrArg Sum.inl (hA hA₀.default)
      | succ i => rfl
    · cases j using Fin.cases with
      | zero => rfl
      | succ i => exact hl J (fun i => l i.succ) i

variable {I : BuildInput} (hI : I.IsCircleInput) {κ : CircleColours k C}
  (P : PieceChoice A₀ (fun x => dataHom.{1, 1, 1, 0} I.data x) r κ)
  {z : κ.Colour → DrinfeldCenter C} (hobj : ∀ i, κ.obj i = z i)

include hA hobj hD₀ in
/-- **The surfaces of `n` circles of the chosen pieces**, their spaces and values. -/
theorem exists_sentenceSpaces (n : ℕ) :
    ∃ (U : ∀ s, SurfaceTriangulation false (sentenceSurface hI n s) (markedPoint n))
      (ι : ∀ (s : BinarySentence RibbonGen₁.{0} .unit (Surfaces.circlesWord n)) (l : Fin n → κ.Colour),
        colourSpace r κ (P.piece s) PUnit.unit (circleColour κ.Colour n l) ≃ₗ[k]
          LinearMap.range ((U s).closure.projector k (fun j => (z (l j) : Center C))
            ⟨r.1, r.2.1⟩)),
      (∀ s, (U s).IsChordFree) ∧ (∀ s s', (U s).AgreeOnCircles (U s')) ∧
      (∃ (T₁ : TriangulationB (Oriented.CobBicat.as (TuraevViro.circles n)).carrier)
        (mk : Fin n → Fin T₁.numVertices) (col : Fin T₁.numVertices → Fin n),
        T₁.IsOfClass (𝓡 1) 1 ∧ (∀ j, T₁.simplex {mk j} = {markedPoint n j}) ∧
        (∀ j, col (mk j) = j) ∧ (∀ u x, {u, x} ∈ T₁.faces → col u = col x) ∧
        (∀ u x, col u = col x → Relation.ReflTransGen (fun a b => {a, b} ∈ T₁.faces) u x) ∧
        ∀ s, ∃ A' : FullEndsTriangulation (sentenceSurface hI n s)
          (wordCurve A₀ .unit).triangulation T₁, (U s).triangulation = A'.T) ∧
      ∀ s s' (W : TwoBordism (sentenceSurface hI n s) (sentenceSurface hI n s'))
        (c : TwoBordism.Class
          (valueBordism (fun _ : PUnit.{1} => circle) (fun x => dataHom.{1, 1, 1, 0} I.data x) s)
          (valueBordism (fun _ : PUnit.{1} => circle) (fun x => dataHom.{1, 1, 1, 0} I.data x) s')),
        c ≍ TwoBordism.Class.mk W → ∀ (K : CobordismTriangulation W (U s) (U s')) l v,
          K.value k (fun j => (z (l j) : Center C)) r D (ι s l v).1 =
            (ι s' l ((P.piece s).value k r D (P.piece s')
              (κ.obj ∘ letterColour (Surfaces.circlesWord n) (circleColour κ.Colour n l))
              (κ.dual ∘ letterColour (.unit : FreeMonoidalCategory PUnit.{1}) PUnit.unit) c
              v)).1 := by
  obtain ⟨e, he, hl⟩ := exists_circleLetters hA n
  exact exists_unbentFamily (r := r) D hD₀
    (N' := Oriented.CobBicat.as (Surfaces.circles (Surfaces.circlesWord n)))
    (congrArg Oriented.CobBicat.as (evalWord_circlesWord n))
    (σ := BinarySentence RibbonGen₁.{0} .unit (Surfaces.circlesWord n))
    (F' := fun s => valueBordism (fun _ : PUnit.{1} => circle)
      (fun x => dataHom.{1, 1, 1, 0} I.data x) s)
    (F := sentenceSurface hI n) (fun s => (sentenceSurface_heq hI n s).symm)
    (fun s => P.piece s) e he
    (Y := fun l => κ.obj ∘ letterColour (Surfaces.circlesWord n) (circleColour κ.Colour n l))
    (X₀ := fun _ => κ.dual ∘ letterColour (.unit : FreeMonoidalCategory PUnit.{1}) PUnit.unit)
    (X := fun l j => (z (l j) : Center C))
    fun l j => (hobj _).trans (congrArg (fun i => (z i : Center C)) (hl κ.Colour l j))

end ShortProofs.TuraevViroExtended

end
