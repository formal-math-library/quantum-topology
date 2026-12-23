/-
State sums of composite classes split at a chord-free triangulation of the middle surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.AgreeOnCircles
import Canon.TuraevViro.ExtendedTheory.Proofs.Induction
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.Closure

/-!
# Splitting the state sums of composite classes

A triangulated cobordism between two surfaces has ends that agree on the circles.  A chord-free
triangulation of a middle surface that agrees with them shares no chord with either, so both
factors of a composite class are triangulated.  With the composition law of state sums and their
commuting with the operators of the cylinders, the equation of the values is kept by composition.

## Main results

* `ShortProofs.TuraevViroExtended.hasStateSumValue_comp_of_chordFree`: the equation is kept by
  composition.
* `ShortProofs.TuraevViroExtended.value_value`: the values of composable triangulations compose.
* `ShortProofs.TuraevViroExtended.mem_range_map`: state sums keep the images of the cylinder
  operators.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro
open scoped CategoryTheory.Prod

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {n : ℕ} {f f' f'' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
  {W : TwoBordism f f'} {W' : TwoBordism f' f''} {W'' : TwoBordism f f''}
  {T : SurfaceTriangulation false f (markedPoint n)}
  {T' : SurfaceTriangulation false f' (markedPoint n)}
  {T'' : SurfaceTriangulation false f'' (markedPoint n)}

/-- A state sum that commutes with the operators of the cylinders carries the image of that of
the source into that of the target. -/
theorem mem_range_map {K : CobordismTriangulation W T T'} {Y : Fin n → Center C}
    (hproj : T'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
      K.relative.map k Y r D ∘ₗ T.closure.projector k Y ⟨r.1, r.2.1⟩)
    {a : T.closure.space k Y}
    (ha : a ∈ LinearMap.range (T.closure.projector k Y ⟨r.1, r.2.1⟩)) :
    K.relative.map k Y r D a ∈ LinearMap.range (T'.closure.projector k Y ⟨r.1, r.2.1⟩) := by
  obtain ⟨b, rfl⟩ := ha
  exact ⟨K.relative.map k Y r D b, LinearMap.congr_fun hproj b⟩

/-- The value of a second triangulation after that of a first is the value of a third whose
state sum is their composite. -/
theorem value_value (hD₀ : D.1 ≠ 0) {K : CobordismTriangulation W T T'}
    {K' : CobordismTriangulation W' T' T''} {K'' : CobordismTriangulation W'' T T''}
    {Y : Fin n → Center C}
    (hproj : T''.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K'.relative.map k Y r D =
      K'.relative.map k Y r D ∘ₗ T'.closure.projector k Y ⟨r.1, r.2.1⟩)
    (h : K''.relative.map k Y r D = K'.relative.map k Y r D ∘ₗ K.relative.map k Y r D)
    (a : T.closure.space k Y) :
    K'.value k Y r D (K.value k Y r D a) = K''.value k Y r D a := by
  let P := T''.closure.projector k Y ⟨r.1, r.2.1⟩
  show P (K'.relative.map k Y r D (T'.closure.projector k Y ⟨r.1, r.2.1⟩
    (K.relative.map k Y r D a))) = P (K''.relative.map k Y r D a)
  refine (congrArg P (LinearMap.congr_fun hproj (K.relative.map k Y r D a)).symm).trans ?_
  refine (LinearMap.congr_fun
    (projector_comp_self k T''.closure _ (categoryDim_ne_zero k D.2 hD₀) Y) _).trans ?_
  exact congrArg P (LinearMap.congr_fun h a).symm

variable {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v, max u v} k}
  {Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
  {e : DrinfeldCenter C ≌ (V.imageObj Z TuraevViro.circleObj).carrier}

/-- **The equation is kept by composition**, when cobordisms are triangulated between
triangulations that agree on the circles and share no chord, every triangulation agrees with a
chord-free one of every surface with the same circles, and state sums compose and commute with
the operators of the cylinders. -/
theorem hasStateSumValue_comp_of_chordFree (Φ : SurfaceSpaces Z r e) (hD₀ : D.1 ≠ 0)
    (hexists : ∀ {g g' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (X : TwoBordism g g') {S : SurfaceTriangulation false g (markedPoint n)}
      {S' : SurfaceTriangulation false g' (markedPoint n)},
      S.AgreeOnCircles S' → S.HaveNoCommonChord S' → Nonempty (CobordismTriangulation X S S'))
    (hagree : ∀ {g g' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {X : TwoBordism g g'} {S : SurfaceTriangulation false g (markedPoint n)}
      {S' : SurfaceTriangulation false g' (markedPoint n)},
      CobordismTriangulation X S S' → S.AgreeOnCircles S')
    (hfree : ∀ {g : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (S : SurfaceTriangulation false g (markedPoint n))
      (g' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n),
      ∃ S' : SurfaceTriangulation false g' (markedPoint n),
        S'.IsChordFree ∧ S.AgreeOnCircles S')
    {η : f ⟶ f'} {θ : f' ⟶ f''}
    (hcomp : ∀ {X : TwoBordism f f'} {X' : TwoBordism f' f''} {X'' : TwoBordism f f''},
      TwoBordism.Class.mk X = η → TwoBordism.Class.mk X' = θ →
      TwoBordism.Class.mk X'' = η ≫ θ →
      ∀ {S : SurfaceTriangulation false f (markedPoint n)}
        {S' : SurfaceTriangulation false f' (markedPoint n)}
        {S'' : SurfaceTriangulation false f'' (markedPoint n)}
        (K : CobordismTriangulation X S S') (K' : CobordismTriangulation X' S' S'')
        (K'' : CobordismTriangulation X'' S S'') (Y : Fin n → Center C),
        K''.relative.map k Y r D = K'.relative.map k Y r D ∘ₗ K.relative.map k Y r D)
    (hproj : ∀ {g g' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {X : TwoBordism g g'} {S : SurfaceTriangulation false g (markedPoint n)}
      {S' : SurfaceTriangulation false g' (markedPoint n)}
      (K : CobordismTriangulation X S S') (Y : Fin n → Center C),
      S'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
        K.relative.map k Y r D ∘ₗ S.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hη : HasStateSumValue D Φ η) (hθ : HasStateSumValue D Φ θ) :
    HasStateSumValue D Φ (η ≫ θ) := by
  refine hasStateSumValue_comp D Φ (fun W'' hW'' T T'' K'' Y => ?_) hη hθ
  obtain ⟨W, hW⟩ := Quot.exists_rep (η : f ⟶ f')
  obtain ⟨W', hW'⟩ := Quot.exists_rep (θ : f' ⟶ f'')
  obtain ⟨T', hT', hTT'⟩ := hfree T f'
  obtain ⟨K⟩ := hexists W hTT' hT'.haveNoCommonChord_right
  obtain ⟨K'⟩ := hexists W' (hTT'.symm.trans (hagree K'')) hT'.haveNoCommonChord
  exact ⟨W, W', hW, hW', T', K, K', fun a _ =>
    (value_value r D hD₀ (hproj K' _) (hcomp hW hW' hW'' K K' K'' _) a).symm⟩

end ShortProofs.TuraevViroExtended
