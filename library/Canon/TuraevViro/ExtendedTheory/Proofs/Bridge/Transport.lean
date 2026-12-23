/-
The spaces of every surface from those of chord-free triangulations of a few surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Bridge.ColourMap
import Canon.TuraevViro.ExtendedTheory.Proofs.Bridge.Splitting

/-!
# Transport of the surface spaces along isomorphisms of surfaces

Let `Base` be a class of surfaces out of the empty manifold, such as the values of sentences,
that meets every isomorphism class, and let natural isomorphisms be given for a class `G` of
chord-free triangulations of these surfaces, with the equation for the identity classes.  The
isomorphism of a triangulation `T` of a surface `f` is that of a triangulation in `G` of a
surface `f₀` of `Base` followed by the state sum of an isomorphism `f₀ ≅ f`.  The family so
defined is natural, extends the given one and has the equation for this isomorphism and for its
inverse, as `ShortProofs.TuraevViroExtended.hasStateSumValue_of_generators` asks.

## Main results

* `ShortProofs.TuraevViroExtended.exists_surfaceSpaces_of_base`: the transported family.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro
open Supplements (circleProduct)
open scoped CategoryTheory.Prod

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {k : Type w} [Field k] [IsAlgClosed k]
  {V : FinSemisimpleLinCat.DeligneSymMonBicat.{w, v, max u v} k}
  {Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

omit [IsAlgClosed k] in
/-- The value of an identity class is the identity. -/
theorem cobordismValue_id {n : ℕ}
    (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n) :
    cobordismValue Z (𝟙 f) = 𝟙 (surfaceObject Z f) := by
  unfold cobordismValue
  rw [PrelaxFunctor.map₂_id]
  rfl

omit [IsAlgClosed k] in
/-- The value of an isomorphism class is an isomorphism. -/
theorem cobordismValue_hom_inv {n : ℕ}
    {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n} (i : f ≅ f') :
    cobordismValue Z i.hom ≫ cobordismValue Z i.inv = 𝟙 (surfaceObject Z f) := by
  rw [← cobordismValue_comp, i.hom_inv_id, cobordismValue_id]

omit [IsAlgClosed k] in
/-- Composition with the value of an isomorphism class, as a linear isomorphism. -/
def cobordismValueEquiv {n : ℕ}
    {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n} (i : f ≅ f')
    (A : (V.imageObj Z (TuraevViro.circles n)).carrier) :
    (A ⟶ surfaceObject Z f) ≃ₗ[k] (A ⟶ surfaceObject Z f') :=
  LinearEquiv.ofLinearMap (Linear.rightComp k A (cobordismValue Z i.hom))
    (Linear.rightComp k A (cobordismValue Z i.inv))
    (LinearMap.ext fun x => by
      show (x ≫ _) ≫ _ = x
      exact (Category.assoc _ _ _).trans
        ((congrArg (x ≫ ·) (cobordismValue_hom_inv i.symm)).trans (Category.comp_id x)))
    (LinearMap.ext fun x => by
      show (x ≫ _) ≫ _ = x
      rw [Category.assoc, cobordismValue_hom_inv i]
      exact Category.comp_id x)

variable {n : ℕ}
  {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
  {W : TwoBordism f f'} {T : SurfaceTriangulation false f (markedPoint n)}
  {T' : SurfaceTriangulation false f' (markedPoint n)}

/-- The state sum between the images of the operators of the cylinders. -/
def rangeMap (K : CobordismTriangulation W T T') (Y : Fin n → Center C)
    (hproj : T'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
      K.relative.map k Y r D ∘ₗ T.closure.projector k Y ⟨r.1, r.2.1⟩) :
    LinearMap.range (T.closure.projector k Y ⟨r.1, r.2.1⟩) →ₗ[k]
      LinearMap.range (T'.closure.projector k Y ⟨r.1, r.2.1⟩) :=
  (K.relative.map k Y r D).restrict fun _ ha => mem_range_map r D hproj ha

/-- On the image of the operator of the source the value is the state sum. -/
theorem value_eq_rangeMap (hD₀ : D.1 ≠ 0) (K : CobordismTriangulation W T T')
    (Y : Fin n → Center C)
    (hproj : T'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
      K.relative.map k Y r D ∘ₗ T.closure.projector k Y ⟨r.1, r.2.1⟩)
    (a : LinearMap.range (T.closure.projector k Y ⟨r.1, r.2.1⟩)) :
    K.value k Y r D a.1 = (rangeMap r D K Y hproj a).1 :=
  (mem_range_projector_iff k _ _ (categoryDim_ne_zero k D.2 hD₀) Y _).1
    (rangeMap r D K Y hproj a).2

/-- The value commutes with the maps of morphisms of colours. -/
theorem value_colourMap (K : CobordismTriangulation W T T') {Y Y' : Fin n → Center C}
    (g : ∀ j, Y j ⟶ Y' j) (a : T.closure.space k Y) :
    K.value k Y' r D (T.closure.colourMap k g a) =
      T'.closure.colourMap k g (K.value k Y r D a) :=
  (congrArg (T'.closure.projector k Y' ⟨r.1, r.2.1⟩)
    (LinearMap.congr_fun (map_comp_colourMap k K.relative g r D) a)).trans
      (LinearMap.congr_fun (colourMap_comp_projector k T'.closure ⟨r.1, r.2.1⟩ g) _).symm

/-- An isomorphism class acts injectively on the image of the operator of the cylinder when it
has a triangulation backwards whose composite with it is absorbed. -/
theorem rangeMap_injective (hD₀ : D.1 ≠ 0) {W' : TwoBordism f' f} {W₀ : TwoBordism f f}
    (K : CobordismTriangulation W T T') (K' : CobordismTriangulation W' T' T)
    (K₀ : CobordismTriangulation W₀ T T) (Y : Fin n → Center C)
    (hproj : T'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
      K.relative.map k Y r D ∘ₗ T.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hproj' : T.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K'.relative.map k Y r D =
      K'.relative.map k Y r D ∘ₗ T'.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hcomp : K₀.relative.map k Y r D = K'.relative.map k Y r D ∘ₗ K.relative.map k Y r D)
    (hid : T.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K₀.relative.map k Y r D =
      T.closure.projector k Y ⟨r.1, r.2.1⟩) :
    Function.Injective (rangeMap r D K Y hproj) := by
  intro a b hab
  have hfix : ∀ c : LinearMap.range (T.closure.projector k Y ⟨r.1, r.2.1⟩),
      K'.value k Y r D (rangeMap r D K Y hproj c).1 = c.1 := fun c => by
    refine (congrArg _ (value_eq_rangeMap r D hD₀ K Y hproj c).symm).trans ?_
    refine (value_value r D hD₀ hproj' hcomp c.1).trans ?_
    exact (LinearMap.congr_fun hid c.1).trans
      ((mem_range_projector_iff k _ _ (categoryDim_ne_zero k D.2 hD₀) Y _).1 c.2)
  exact Subtype.ext ((hfix a).symm.trans
    ((congrArg (fun c => K'.value k Y r D c.1) hab).trans (hfix b)))

omit [IsAlgClosed k] in
/-- An injective map between spaces of one finite dimension, linked by injective maps to a third
space in both directions, is bijective. -/
theorem bijective_of_injective {M M₁ M₂ : Type*} [AddCommGroup M] [Module k M] [AddCommGroup M₁]
    [Module k M₁] [AddCommGroup M₂] [Module k M₂] (hM : FiniteDimensional k M) {a : M →ₗ[k] M₂}
    (ha : Function.Injective a) {b : M →ₗ[k] M₁} (hb : Function.Injective b) {c : M₁ →ₗ[k] M}
    (hc : Function.Injective c) (E : M₁ ≃ₗ[k] M₂) : Function.Bijective a := by
  have := FiniteDimensional.of_injective c hc
  have := LinearEquiv.finiteDimensional E
  exact ⟨ha, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((le_antisymm (LinearMap.finrank_le_finrank_of_injective hb)
      (LinearMap.finrank_le_finrank_of_injective hc)).trans E.finrank_eq)).1 ha⟩

variable {e : DrinfeldCenter C ≌ (V.imageObj Z TuraevViro.circleObj).carrier}

/-- An isomorphism class from a chord-free triangulation acts bijectively on the images of the
operators when these agree in dimension on the target surface. -/
theorem rangeMap_bijective {i : f ≅ f'} (hW : TwoBordism.Class.mk W = i.hom)
    (hexists : ∀ {g g' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (X : TwoBordism g g') {S : SurfaceTriangulation false g (markedPoint n)}
      {S' : SurfaceTriangulation false g' (markedPoint n)},
      S.AgreeOnCircles S' → S.HaveNoCommonChord S' → Nonempty (CobordismTriangulation X S S'))
    (hproj : ∀ {g g' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {X : TwoBordism g g'} {S : SurfaceTriangulation false g (markedPoint n)}
      {S' : SurfaceTriangulation false g' (markedPoint n)} (K : CobordismTriangulation X S S')
      (Y : Fin n → Center C),
      S'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
        K.relative.map k Y r D ∘ₗ S.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hinj : ∀ {g g' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (j : g ≅ g') {X : TwoBordism g g'}, TwoBordism.Class.mk X = j.hom →
      ∀ {S : SurfaceTriangulation false g (markedPoint n)}
        {S' : SurfaceTriangulation false g' (markedPoint n)} (K : CobordismTriangulation X S S')
        (Y : Fin n → Center C), S.IsChordFree →
          Function.Injective (rangeMap r D K Y (hproj K Y)))
    (hT : T.IsChordFree) (hagree : T.AgreeOnCircles T')
    {T₁ : SurfaceTriangulation false f' (markedPoint n)} (hT₁ : T₁.IsChordFree)
    (hagree₁ : T'.AgreeOnCircles T₁) (Y : Fin n → Center C)
    (E : LinearMap.range (T₁.closure.projector k Y ⟨r.1, r.2.1⟩) ≃ₗ[k]
      LinearMap.range (T'.closure.projector k Y ⟨r.1, r.2.1⟩))
    (hfin : FiniteDimensional k (LinearMap.range (T.closure.projector k Y ⟨r.1, r.2.1⟩)))
    (K : CobordismTriangulation W T T') : Function.Bijective (rangeMap r D K Y (hproj K Y)) := by
  obtain ⟨W', hW'⟩ := Quot.exists_rep (i.inv : f' ⟶ f)
  obtain ⟨K₁⟩ := hexists W (hagree.trans hagree₁) hT₁.haveNoCommonChord_right
  obtain ⟨K'⟩ := hexists W' (hagree.trans hagree₁).symm hT₁.haveNoCommonChord
  exact bijective_of_injective hfin (hinj i hW K Y hT) (hinj i hW K₁ Y hT)
    (hinj i.symm hW' K' Y hT₁) E

set_option maxHeartbeats 400000 in
/-- The family transported along a chosen isomorphism from a surface of `Base` to each surface:
it is natural and is the state sum of that isomorphism after the given one, from any triangulation
in `G`. -/
theorem exists_surfaceSpaces_of_selection (hD₀ : D.1 ≠ 0)
    (hexists : ∀ {n : ℕ} {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (W : TwoBordism f f') {T : SurfaceTriangulation false f (markedPoint n)}
      {T' : SurfaceTriangulation false f' (markedPoint n)},
      T.AgreeOnCircles T' → T.HaveNoCommonChord T' → Nonempty (CobordismTriangulation W T T'))
    (hagree : ∀ {n : ℕ} {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {W : TwoBordism f f'} {T : SurfaceTriangulation false f (markedPoint n)}
      {T' : SurfaceTriangulation false f' (markedPoint n)},
      CobordismTriangulation W T T' → T.AgreeOnCircles T')
    (hfree : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (T : SurfaceTriangulation false f (markedPoint n))
      (f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n),
      ∃ T' : SurfaceTriangulation false f' (markedPoint n),
        T'.IsChordFree ∧ T.AgreeOnCircles T')
    (hcomp : ∀ {n : ℕ}
      {f f' f'' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {η : f ⟶ f'} {η' : f' ⟶ f''}
      {W : TwoBordism f f'} {W' : TwoBordism f' f''} {W'' : TwoBordism f f''},
      TwoBordism.Class.mk W = η → TwoBordism.Class.mk W' = η' →
      TwoBordism.Class.mk W'' = η ≫ η' →
      ∀ {T : SurfaceTriangulation false f (markedPoint n)}
        {T' : SurfaceTriangulation false f' (markedPoint n)}
        {T'' : SurfaceTriangulation false f'' (markedPoint n)}
        (K : CobordismTriangulation W T T') (K' : CobordismTriangulation W' T' T'')
        (K'' : CobordismTriangulation W'' T T'') (Y : Fin n → Center C),
        K''.relative.map k Y r D = K'.relative.map k Y r D ∘ₗ K.relative.map k Y r D)
    (hproj : ∀ {n : ℕ} {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {W : TwoBordism f f'} {T : SurfaceTriangulation false f (markedPoint n)}
      {T' : SurfaceTriangulation false f' (markedPoint n)}
      (K : CobordismTriangulation W T T') (Y : Fin n → Center C),
      T'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
        K.relative.map k Y r D ∘ₗ T.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hid : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {W : TwoBordism f f}, TwoBordism.Class.mk W = 𝟙 f →
      ∀ {T : SurfaceTriangulation false f (markedPoint n)} (K : CobordismTriangulation W T T)
        (Y : Fin n → Center C),
        T.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
          T.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hrank : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {T₁ T : SurfaceTriangulation false f (markedPoint n)},
      T₁.IsChordFree → T₁.AgreeOnCircles T → ∀ Y : Fin n → Center C, Nonempty
        (LinearMap.range (T₁.closure.projector k Y ⟨r.1, r.2.1⟩) ≃ₗ[k]
          LinearMap.range (T.closure.projector k Y ⟨r.1, r.2.1⟩)))
    (Base : ∀ {n : ℕ}, ((BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n) → Prop)
    (sel : ∀ {n : ℕ} (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n),
      Σ f₀, f₀ ≅ f)
    (hsel : ∀ {n : ℕ} (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n),
      Base (sel f).1)
    (G : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n},
      SurfaceTriangulation false f (markedPoint n) → Prop)
    (hGchord : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {T : SurfaceTriangulation false f (markedPoint n)}, G T → T.IsChordFree)
    (hGagree : ∀ {n : ℕ}
      {f f₀ : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n},
      Base f₀ → ∀ T : SurfaceTriangulation false f (markedPoint n),
        ∃ T₀ : SurfaceTriangulation false f₀ (markedPoint n), G T₀ ∧ T₀.AgreeOnCircles T)
    (Φ₀ : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n},
      Base f → ∀ {T : SurfaceTriangulation false f (markedPoint n)}, G T →
      ∀ Y : Fin n → DrinfeldCenter C,
        ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f) ≃ₗ[k]
          LinearMap.range (T.closure.projector k (fun j => (Y j : Center C)) ⟨r.1, r.2.1⟩))
    (hnat : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (hf : Base f) {T : SurfaceTriangulation false f (markedPoint n)} (hT : G T)
      (Y Y' : Fin n → DrinfeldCenter C) (g : ∀ j, Y j ⟶ Y' j)
      (x : (circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f),
      (Φ₀ hf hT Y' ((circleProduct Z n).map (fun j => e.functor.map ((g j)ᘁ)) ≫ x) :
          T.closure.space k fun j => (Y' j : Center C)) =
        T.closure.colourMap k (fun j => g j) (Φ₀ hf hT Y x).1)
    (hvalue : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {W : TwoBordism f f}, TwoBordism.Class.mk W = 𝟙 f →
      ∀ (hf : Base f) {T T' : SurfaceTriangulation false f (markedPoint n)} (hT : G T)
        (hT' : G T') (K : CobordismTriangulation W T T') (Y : Fin n → DrinfeldCenter C)
        (x : (circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f),
        K.value k (fun j => (Y j : Center C)) r D (Φ₀ hf hT Y x).1 = (Φ₀ hf hT' Y x).1) :
    ∃ Φ : SurfaceSpaces Z r e,
      (∀ (n : ℕ) (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n)
        (T : SurfaceTriangulation false f (markedPoint n))
        (Y Y' : Fin n → DrinfeldCenter C) (g : ∀ j, Y j ⟶ Y' j)
        (x : (circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f),
        (Φ n f T Y' ((circleProduct Z n).map (fun j => e.functor.map ((g j)ᘁ)) ≫ x) :
            T.closure.space k fun j => (Y' j : Center C)) =
          T.closure.colourMap k (fun j => g j) (Φ n f T Y x).1) ∧
      ∀ {n : ℕ} (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n)
        {X : TwoBordism (sel f).1 f}, TwoBordism.Class.mk X = (sel f).2.hom →
        ∀ {S : SurfaceTriangulation false (sel f).1 (markedPoint n)}
          {T : SurfaceTriangulation false f (markedPoint n)} (hS : G S)
          (K : CobordismTriangulation X S T) (Y : Fin n → DrinfeldCenter C)
          (x : (circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f),
          (Φ n f T Y x).1 = K.value k (fun j => (Y j : Center C)) r D
            (Φ₀ (hsel f) hS Y (x ≫ cobordismValue Z (sel f).2.inv)).1 := by
  let A {n : ℕ} {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    {W : TwoBordism f f'} {T : SurfaceTriangulation false f (markedPoint n)}
    {T' : SurfaceTriangulation false f' (markedPoint n)} (K : CobordismTriangulation W T T')
    (Y : Fin n → Center C) := rangeMap r D K Y (hproj K Y)
  have hAval : ∀ {n : ℕ}
      {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {W : TwoBordism f f'} {T : SurfaceTriangulation false f (markedPoint n)}
      {T' : SurfaceTriangulation false f' (markedPoint n)} (K : CobordismTriangulation W T T')
      (Y : Fin n → Center C) (a : LinearMap.range (T.closure.projector k Y ⟨r.1, r.2.1⟩)),
      K.value k Y r D a.1 = (A K Y a).1 := fun K Y a =>
    value_eq_rangeMap r D hD₀ K Y (hproj K Y) a
  -- out of a chord-free triangulation an isomorphism class acts injectively
  have hinj : ∀ {n : ℕ}
      {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n} (i : f ≅ f')
      {W : TwoBordism f f'}, TwoBordism.Class.mk W = i.hom →
      ∀ {T : SurfaceTriangulation false f (markedPoint n)}
        {T' : SurfaceTriangulation false f' (markedPoint n)} (K : CobordismTriangulation W T T')
        (Y : Fin n → Center C), T.IsChordFree → Function.Injective (A K Y) := by
    intro n f f' i W hW T T' K Y hT
    obtain ⟨W', hW'⟩ := Quot.exists_rep (i.inv : f' ⟶ f)
    obtain ⟨W₀, hW₀⟩ := Quot.exists_rep (𝟙 f : f ⟶ f)
    obtain ⟨K'⟩ := hexists W' (hagree K).symm hT.haveNoCommonChord_right
    obtain ⟨K₀⟩ := hexists W₀ (SurfaceTriangulation.AgreeOnCircles.refl T) hT.haveNoCommonChord
    exact rangeMap_injective r D hD₀ K K' K₀ Y (hproj K Y) (hproj K' Y)
      (hcomp hW hW' (hW₀.trans i.hom_inv_id.symm) K K' K₀ Y) (hid hW₀ K₀ Y)
  -- a triangulation in `G` of the surface of `Base` for every triangulation, and its cylinder
  choose W hW using fun (n : ℕ)
      (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n) =>
    Quot.exists_rep ((sel f).2.hom : (sel f).1 ⟶ f)
  choose T₀ hG hT₀ using fun (n : ℕ)
      (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n)
      (T : SurfaceTriangulation false f (markedPoint n)) => hGagree (hsel f) T
  let L {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
    (T : SurfaceTriangulation false f (markedPoint n)) :
    CobordismTriangulation (W n f) (T₀ n f T) T :=
    (hexists (W n f) (hT₀ n f T) (hGchord (hG n f T)).haveNoCommonChord).some
  have hbij : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (T : SurfaceTriangulation false f (markedPoint n)) (Y : Fin n → DrinfeldCenter C),
      Function.Bijective (A (L T) fun j => (Y j : Center C)) := by
    intro n f T Y
    obtain ⟨T₁, hT₁, hTT₁⟩ := hfree T f
    have := Linear.HomFinite.finiteDimensional_hom (k := k)
      ((circleProduct Z n).obj fun j => e.functor.obj ((Y j)ᘁ)) (surfaceObject Z (sel f).1)
    exact rangeMap_bijective r D (hW n f) hexists hproj hinj (hGchord (hG n f T)) (hT₀ n f T) hT₁
      hTT₁ _ (hrank hT₁ hTT₁.symm fun j => (Y j : Center C)).some
      (LinearEquiv.finiteDimensional (Φ₀ (hsel f) (hG n f T) Y)) (L T)
  let Φ : SurfaceSpaces Z r e := fun n f T Y =>
    LinearEquiv.trans
      (LinearEquiv.trans
        (cobordismValueEquiv (Z := Z) (sel f).2.symm
          ((circleProduct Z n).obj fun j => e.functor.obj ((Y j)ᘁ)))
        (Φ₀ (hsel f) (hG n f T) Y))
      (LinearEquiv.ofBijective (A (L T) fun j => (Y j : Center C)) (hbij T Y))
  have hΦ : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (T : SurfaceTriangulation false f (markedPoint n)) (Y : Fin n → DrinfeldCenter C)
      (x : (circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f),
      (Φ n f T Y x).1 = (L T).value k (fun j => (Y j : Center C)) r D
        (Φ₀ (hsel f) (hG n f T) Y (x ≫ cobordismValue Z (sel f).2.inv)).1 := fun T Y x =>
    (hAval (L T) _ _).symm
  clear_value Φ
  refine ⟨Φ, ?_, fun {n} f {X} hX {S T} hS K Y x => (hΦ T Y x).trans ?_⟩
  · intro n f T Y Y' g x
    refine (hΦ T Y' _).trans (Eq.trans ?_ (congrArg _ (hΦ T Y x).symm))
    refine Eq.trans (congrArg _ ((congrArg (fun y => (Φ₀ (hsel f) (hG n f T) Y' y).1)
      (Category.assoc _ _ _)).trans (hnat (hsel f) (hG n f T) Y Y' g _))) ?_
    exact value_colourMap r D (L T) (fun j => g j) _
  · obtain ⟨W₀, hW₀⟩ := Quot.exists_rep (𝟙 (sel f).1 : (sel f).1 ⟶ (sel f).1)
    obtain ⟨N⟩ := hexists W₀ ((hT₀ n f T).trans (hagree K).symm)
      (hGchord (hG n f T)).haveNoCommonChord
    have h := hcomp hW₀ hX ((hW n f).trans (Category.id_comp _).symm) N K (L T)
      (fun j => (Y j : Center C))
    exact (value_value r D hD₀ (hproj K _) h _).symm.trans
      (congrArg _ (hvalue hW₀ (hsel f) (hG n f T) hS N Y _))

set_option maxHeartbeats 400000 in
/-- **Surface spaces from those of the surfaces of a class.**  Assume that cobordisms are
triangulated between triangulations that agree on the circles and share no chord, that
triangulated cobordisms have ends that agree on the circles, that state sums compose, commute
with the operators of the cylinders and are absorbed by them on the identity class, and that a
chord-free triangulation of a surface has an image of its operator of the dimension of that of
every agreeing one.  Let `Base` meet every isomorphism class of surfaces and let `Φ₀` be natural
on a class `G` of chord-free triangulations of surfaces of `Base`, with the equation for the
identity classes.  Then a natural family on all triangulations extends `Φ₀`, and every surface
has an isomorphism from one of `Base` that has the equation, as does its inverse. -/
theorem exists_surfaceSpaces_of_base (hD₀ : D.1 ≠ 0)
    (hexists : ∀ {n : ℕ} {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (W : TwoBordism f f') {T : SurfaceTriangulation false f (markedPoint n)}
      {T' : SurfaceTriangulation false f' (markedPoint n)},
      T.AgreeOnCircles T' → T.HaveNoCommonChord T' → Nonempty (CobordismTriangulation W T T'))
    (hagree : ∀ {n : ℕ} {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {W : TwoBordism f f'} {T : SurfaceTriangulation false f (markedPoint n)}
      {T' : SurfaceTriangulation false f' (markedPoint n)},
      CobordismTriangulation W T T' → T.AgreeOnCircles T')
    (hfree : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (T : SurfaceTriangulation false f (markedPoint n))
      (f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n),
      ∃ T' : SurfaceTriangulation false f' (markedPoint n),
        T'.IsChordFree ∧ T.AgreeOnCircles T')
    (hcomp : ∀ {n : ℕ}
      {f f' f'' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {η : f ⟶ f'} {η' : f' ⟶ f''}
      {W : TwoBordism f f'} {W' : TwoBordism f' f''} {W'' : TwoBordism f f''},
      TwoBordism.Class.mk W = η → TwoBordism.Class.mk W' = η' →
      TwoBordism.Class.mk W'' = η ≫ η' →
      ∀ {T : SurfaceTriangulation false f (markedPoint n)}
        {T' : SurfaceTriangulation false f' (markedPoint n)}
        {T'' : SurfaceTriangulation false f'' (markedPoint n)}
        (K : CobordismTriangulation W T T') (K' : CobordismTriangulation W' T' T'')
        (K'' : CobordismTriangulation W'' T T'') (Y : Fin n → Center C),
        K''.relative.map k Y r D = K'.relative.map k Y r D ∘ₗ K.relative.map k Y r D)
    (hproj : ∀ {n : ℕ} {f f' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {W : TwoBordism f f'} {T : SurfaceTriangulation false f (markedPoint n)}
      {T' : SurfaceTriangulation false f' (markedPoint n)}
      (K : CobordismTriangulation W T T') (Y : Fin n → Center C),
      T'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
        K.relative.map k Y r D ∘ₗ T.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hid : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {W : TwoBordism f f}, TwoBordism.Class.mk W = 𝟙 f →
      ∀ {T : SurfaceTriangulation false f (markedPoint n)} (K : CobordismTriangulation W T T)
        (Y : Fin n → Center C),
        T.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
          T.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hrank : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {T₁ T : SurfaceTriangulation false f (markedPoint n)},
      T₁.IsChordFree → T₁.AgreeOnCircles T → ∀ Y : Fin n → Center C, Nonempty
        (LinearMap.range (T₁.closure.projector k Y ⟨r.1, r.2.1⟩) ≃ₗ[k]
          LinearMap.range (T.closure.projector k Y ⟨r.1, r.2.1⟩)))
    (Base : ∀ {n : ℕ}, ((BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n) → Prop)
    (hBase : ∀ {n : ℕ} (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n),
      ∃ f₀, Base f₀ ∧ Nonempty (f₀ ≅ f))
    (G : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n},
      SurfaceTriangulation false f (markedPoint n) → Prop)
    (hGchord : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {T : SurfaceTriangulation false f (markedPoint n)}, G T → T.IsChordFree)
    (hGagree : ∀ {n : ℕ}
      {f f₀ : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n},
      Base f₀ → ∀ T : SurfaceTriangulation false f (markedPoint n),
        ∃ T₀ : SurfaceTriangulation false f₀ (markedPoint n), G T₀ ∧ T₀.AgreeOnCircles T)
    (Φ₀ : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n},
      Base f → ∀ {T : SurfaceTriangulation false f (markedPoint n)}, G T →
      ∀ Y : Fin n → DrinfeldCenter C,
        ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f) ≃ₗ[k]
          LinearMap.range (T.closure.projector k (fun j => (Y j : Center C)) ⟨r.1, r.2.1⟩))
    (hnat : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (hf : Base f) {T : SurfaceTriangulation false f (markedPoint n)} (hT : G T)
      (Y Y' : Fin n → DrinfeldCenter C) (g : ∀ j, Y j ⟶ Y' j)
      (x : (circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f),
      (Φ₀ hf hT Y' ((circleProduct Z n).map (fun j => e.functor.map ((g j)ᘁ)) ≫ x) :
          T.closure.space k fun j => (Y' j : Center C)) =
        T.closure.colourMap k (fun j => g j) (Φ₀ hf hT Y x).1)
    (hvalue : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {W : TwoBordism f f}, TwoBordism.Class.mk W = 𝟙 f →
      ∀ (hf : Base f) {T T' : SurfaceTriangulation false f (markedPoint n)} (hT : G T)
        (hT' : G T') (K : CobordismTriangulation W T T') (Y : Fin n → DrinfeldCenter C)
        (x : (circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f),
        K.value k (fun j => (Y j : Center C)) r D (Φ₀ hf hT Y x).1 = (Φ₀ hf hT' Y x).1) :
    ∃ Φ : SurfaceSpaces Z r e,
      (∀ (n : ℕ) (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n)
        (T : SurfaceTriangulation false f (markedPoint n))
        (Y Y' : Fin n → DrinfeldCenter C) (g : ∀ j, Y j ⟶ Y' j)
        (x : (circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f),
        (Φ n f T Y' ((circleProduct Z n).map (fun j => e.functor.map ((g j)ᘁ)) ≫ x) :
            T.closure.space k fun j => (Y' j : Center C)) =
          T.closure.colourMap k (fun j => g j) (Φ n f T Y x).1) ∧
      (∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
        (hf : Base f) {T : SurfaceTriangulation false f (markedPoint n)} (hT : G T)
        (Y : Fin n → DrinfeldCenter C), Φ n f T Y = Φ₀ hf hT Y) ∧
      ∀ {n : ℕ} (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n),
        ∃ f₀, Base f₀ ∧ ∃ i : f₀ ≅ f,
          HasStateSumValue D Φ i.hom ∧ HasStateSumValue D Φ i.inv := by
  classical
  -- the chosen isomorphism from a surface of `Base`, the identity on those of `Base`
  have hsel : ∀ {n : ℕ} (f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n),
      ∃ p : Σ f₀, f₀ ≅ f, Base p.1 ∧ (Base f → p = ⟨f, Iso.refl f⟩) := by
    intro n f
    by_cases h : Base f
    · exact ⟨⟨f, Iso.refl f⟩, h, fun _ => rfl⟩
    · obtain ⟨f₀, hf₀, ⟨i⟩⟩ := hBase f
      exact ⟨⟨f₀, i⟩, hf₀, fun h' => absurd h' h⟩
  choose sel hsel hself using @hsel
  obtain ⟨Φ, hΦnat, hΦ⟩ := exists_surfaceSpaces_of_selection r D hD₀ hexists hagree hfree hcomp
    hproj hid hrank Base sel hsel G hGchord hGagree Φ₀ hnat hvalue
  -- on a surface of `Base` the family is the state sum of an identity class after `Φ₀`
  have hbase : ∀ {n : ℕ} {f : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (hf : Base f) {X : TwoBordism f f}, TwoBordism.Class.mk X = 𝟙 f →
      ∀ {S T : SurfaceTriangulation false f (markedPoint n)} (hS : G S)
        (K : CobordismTriangulation X S T) (Y : Fin n → DrinfeldCenter C)
        (x : (circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f),
        (Φ n f T Y x).1 = K.value k (fun j => (Y j : Center C)) r D (Φ₀ hf hS Y x).1 := by
    intro n f hf X hX S T hS K Y x
    have key : ∀ (p : Σ f₀, f₀ ≅ f) (_ : p = ⟨f, Iso.refl f⟩) (hp : Base p.1),
        (∀ {X : TwoBordism p.1 f}, TwoBordism.Class.mk X = p.2.hom →
          ∀ {S : SurfaceTriangulation false p.1 (markedPoint n)} (hS : G S)
            (K : CobordismTriangulation X S T), (Φ n f T Y x).1 =
              K.value k (fun j => (Y j : Center C)) r D
                (Φ₀ hp hS Y (x ≫ cobordismValue Z p.2.inv)).1) →
        (Φ n f T Y x).1 = K.value k (fun j => (Y j : Center C)) r D (Φ₀ hf hS Y x).1 := by
      rintro p rfl hp h
      exact (h hX hS K).trans (congrArg (fun y => K.value k _ r D (Φ₀ hf hS Y y).1)
        ((congrArg (x ≫ ·) (cobordismValue_id f)).trans (Category.comp_id x)))
    exact key (sel f) (hself f hf) (hsel f) fun {X} h {S} hS K => hΦ f h hS K Y x
  refine ⟨Φ, hΦnat, ?_, fun {n} f => ⟨(sel f).1, hsel f, (sel f).2, ?_, ?_⟩⟩
  · intro n f hf T hT Y
    obtain ⟨W₀, hW₀⟩ := Quot.exists_rep (𝟙 f : f ⟶ f)
    obtain ⟨K⟩ := hexists W₀ (SurfaceTriangulation.AgreeOnCircles.refl T)
      (hGchord hT).haveNoCommonChord
    exact LinearEquiv.ext fun x => Subtype.ext
      ((hbase hf hW₀ hT K Y x).trans (hvalue hW₀ hf hT hT K Y x))
  · intro X hX S T K Y x
    -- both sides factor through a triangulation in `G` that agrees with `S`
    obtain ⟨S₀, hS₀, hS₀S⟩ := hGagree (hsel f) S
    obtain ⟨W₀, hW₀⟩ := Quot.exists_rep (𝟙 (sel f).1 : (sel f).1 ⟶ (sel f).1)
    obtain ⟨M⟩ := hexists W₀ hS₀S (hGchord hS₀).haveNoCommonChord
    obtain ⟨K''⟩ := hexists X (hS₀S.trans (hagree K)) (hGchord hS₀).haveNoCommonChord
    have h := hcomp hW₀ hX (hX.trans (Category.id_comp _).symm) M K K''
      (fun j => (Y j : Center C))
    refine (congrArg (K.value k _ r D) (hbase (hsel f) hW₀ hS₀ M Y x)).trans ?_
    refine (value_value r D hD₀ (hproj K _) h _).trans ?_
    refine Eq.trans (congrArg (fun y => K''.value k _ r D (Φ₀ (hsel f) hS₀ Y y).1) ?_)
      (hΦ f hX hS₀ K'' Y _).symm
    exact (Category.comp_id x).symm.trans
      ((congrArg (x ≫ ·) (cobordismValue_hom_inv (sel f).2).symm).trans
        (Category.assoc _ _ _).symm)
  · intro X hX T S K Y x
    obtain ⟨T₀, hT₀, hT₀T⟩ := hGagree (hsel f) T
    obtain ⟨W, hW⟩ := Quot.exists_rep ((sel f).2.hom : (sel f).1 ⟶ f)
    obtain ⟨W₀, hW₀⟩ := Quot.exists_rep (𝟙 (sel f).1 : (sel f).1 ⟶ (sel f).1)
    obtain ⟨L⟩ := hexists W hT₀T (hGchord hT₀).haveNoCommonChord
    obtain ⟨M⟩ := hexists W₀ (hT₀T.trans (hagree K)) (hGchord hT₀).haveNoCommonChord
    have h := hcomp hW hX (hW₀.trans (sel f).2.hom_inv_id.symm) L K M
      (fun j => (Y j : Center C))
    refine ((congrArg (K.value k _ r D) (hΦ f hW hT₀ L Y x)).trans
      (value_value r D hD₀ (hproj K _) h _)).trans ?_
    exact (hbase (hsel f) hW₀ hT₀ M Y _).symm

end ShortProofs.TuraevViroExtended
