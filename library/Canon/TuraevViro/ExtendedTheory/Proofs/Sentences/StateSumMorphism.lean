/-
The morphism of values that the state sums of a class of cobordisms define.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.ColourDescent
import Canon.TuraevViro.ExtendedTheory.Proofs.Bridge.Transport

/-!
# The morphism of a class of cobordisms

Let natural isomorphisms be given from the spaces of a homomorphism at two surfaces with chosen
triangulations that agree on the circles, the first chord-free, to the images of their cylinder
operators.  Through them the state sum of a class of cobordisms between the surfaces is
composition with exactly one morphism of the values of the surfaces, which composes with the
class.

## Main definitions

* `ShortProofs.TuraevViroExtended.IsStateSumMorphism`: the state sums of a class are composition
  with a morphism.

## Main results

* `ShortProofs.TuraevViroExtended.existsUnique_isStateSumMorphism`: there is exactly one.
* `ShortProofs.TuraevViroExtended.IsStateSumMorphism.comp`: it is kept by composition.
* `ShortProofs.TuraevViroExtended.isStateSumMorphism_id`: the identity has the identity.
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
  (r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {e : DrinfeldCenter C ≌ (V.imageObj Z TuraevViro.circleObj).carrier} {n : ℕ}
  {f f' f'' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
  {T : SurfaceTriangulation false f (markedPoint n)}
  {T' : SurfaceTriangulation false f' (markedPoint n)}
  {T'' : SurfaceTriangulation false f'' (markedPoint n)}

variable (e) in
/-- Through the isomorphisms `Φ` and `Φ'` the state sum of every triangulation of the class `η`
between `T` and `T'` is composition with `t`. -/
def IsStateSumMorphism
    (Φ : ∀ Y : Fin n → DrinfeldCenter C,
      ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f) ≃ₗ[k]
        LinearMap.range (T.closure.projector k (fun j => (Y j : Center C)) ⟨r.1, r.2.1⟩))
    (Φ' : ∀ Y : Fin n → DrinfeldCenter C,
      ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f') ≃ₗ[k]
        LinearMap.range (T'.closure.projector k (fun j => (Y j : Center C)) ⟨r.1, r.2.1⟩))
    (η : f ⟶ f') (t : surfaceObject Z f ⟶ surfaceObject Z f') : Prop :=
  ∀ X : TwoBordism f f', TwoBordism.Class.mk X = η →
    ∀ (K : CobordismTriangulation X T T') (Y : Fin n → DrinfeldCenter C) x,
      K.value k (fun j => (Y j : Center C)) r D (Φ Y x).1 = (Φ' Y (x ≫ t)).1

variable
  {Φ : ∀ Y : Fin n → DrinfeldCenter C,
    ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f) ≃ₗ[k]
      LinearMap.range (T.closure.projector k (fun j => (Y j : Center C)) ⟨r.1, r.2.1⟩)}
  {Φ' : ∀ Y : Fin n → DrinfeldCenter C,
    ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f') ≃ₗ[k]
      LinearMap.range (T'.closure.projector k (fun j => (Y j : Center C)) ⟨r.1, r.2.1⟩)}
  {Φ'' : ∀ Y : Fin n → DrinfeldCenter C,
    ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f'') ≃ₗ[k]
      LinearMap.range (T''.closure.projector k (fun j => (Y j : Center C)) ⟨r.1, r.2.1⟩)}

/-- **The state sums of a class are composition with exactly one morphism.** -/
theorem existsUnique_isStateSumMorphism (hD₀ : D.1 ≠ 0)
    (hexists : ∀ {g g' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      (X : TwoBordism g g') {S : SurfaceTriangulation false g (markedPoint n)}
      {S' : SurfaceTriangulation false g' (markedPoint n)},
      S.AgreeOnCircles S' → S.HaveNoCommonChord S' → Nonempty (CobordismTriangulation X S S'))
    (hproj : ∀ {g g' : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ TuraevViro.circles n}
      {X : TwoBordism g g'} {S : SurfaceTriangulation false g (markedPoint n)}
      {S' : SurfaceTriangulation false g' (markedPoint n)}
      (K : CobordismTriangulation X S S') (Y : Fin n → Center C),
      S'.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
        K.relative.map k Y r D ∘ₗ S.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hcomp : ∀ {η : f ⟶ f'} {X₀ : TwoBordism f f} {X X' : TwoBordism f f'},
      TwoBordism.Class.mk X₀ = 𝟙 f → TwoBordism.Class.mk X = η → TwoBordism.Class.mk X' = η →
      ∀ (K₀ : CobordismTriangulation X₀ T T) (K : CobordismTriangulation X T T')
        (K' : CobordismTriangulation X' T T') (Y : Fin n → Center C),
        K'.relative.map k Y r D = K.relative.map k Y r D ∘ₗ K₀.relative.map k Y r D)
    (hid : ∀ {X : TwoBordism f f}, TwoBordism.Class.mk X = 𝟙 f →
      ∀ (K : CobordismTriangulation X T T) (Y : Fin n → Center C),
        T.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
          T.closure.projector k Y ⟨r.1, r.2.1⟩)
    (hT : T.IsChordFree) (hTT' : T.AgreeOnCircles T')
    (hnat : ∀ (Y Y' : Fin n → DrinfeldCenter C) (g : ∀ j, Y j ⟶ Y' j) x,
      (Φ Y' ((circleProduct Z n).map (fun j => e.functor.map ((g j)ᘁ)) ≫ x)).1 =
        T.closure.colourMap k (fun j => g j) (Φ Y x).1)
    (hnat' : ∀ (Y Y' : Fin n → DrinfeldCenter C) (g : ∀ j, Y j ⟶ Y' j) x,
      (Φ' Y' ((circleProduct Z n).map (fun j => e.functor.map ((g j)ᘁ)) ≫ x)).1 =
        T'.closure.colourMap k (fun j => g j) (Φ' Y x).1)
    (η : f ⟶ f') : ∃! t, IsStateSumMorphism r D e Φ Φ' η t := by
  have hdim := categoryDim_ne_zero k D.2 hD₀
  obtain ⟨X, hX⟩ := Quot.exists_rep (η : f ⟶ f')
  obtain ⟨X₀, hX₀⟩ := Quot.exists_rep (𝟙 f : f ⟶ f)
  obtain ⟨K⟩ := hexists X hTT' hT.haveNoCommonChord
  obtain ⟨K₀⟩ := hexists X₀ (SurfaceTriangulation.AgreeOnCircles.refl T) hT.haveNoCommonChord
  let L : ∀ Y : Fin n → DrinfeldCenter C,
      ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f) →ₗ[k]
        ((circleProduct Z n).obj (fun j => e.functor.obj ((Y j)ᘁ)) ⟶ surfaceObject Z f') :=
    fun Y => (Φ' Y).symm.toLinearMap ∘ₗ
      rangeMap r D K (fun j => (Y j : Center C)) (hproj K _) ∘ₗ (Φ Y).toLinearMap
  have hL : ∀ Y x, (Φ' Y (L Y x)).1 = K.relative.map k (fun j => (Y j : Center C)) r D (Φ Y x).1 :=
    fun Y x => congrArg Subtype.val ((Φ' Y).apply_symm_apply _)
  obtain ⟨t, ht, htu⟩ := existsUnique_colouring_comp_eq Z e L fun Y Y' g x => by
    refine (Φ' Y').injective (Subtype.ext ((hL Y' _).trans ?_))
    refine ((congrArg _ (hnat Y Y' g x)).trans ?_).trans
      ((congrArg _ (hL Y x).symm).trans (hnat' Y Y' g _).symm)
    exact LinearMap.congr_fun (map_comp_colourMap k K.relative (fun j => g j) r D) _
  -- every triangulation of the class has the state sum of `K` on the image of the operator
  have hval : ∀ (X' : TwoBordism f f'), TwoBordism.Class.mk X' = η →
      ∀ (K' : CobordismTriangulation X' T T') Y x,
        K'.value k (fun j => (Y j : Center C)) r D (Φ Y x).1 = (Φ' Y (L Y x)).1 := by
    intro X' hX' K' Y x
    refine (value_eq_rangeMap r D hD₀ K' _ (hproj K' _) (Φ Y x)).trans ?_
    refine Eq.trans ?_ (hL Y x).symm
    refine (LinearMap.congr_fun (hcomp hX₀ hX hX' K₀ K K' _) _).trans (congrArg (K.relative.map k
      (fun j => (Y j : Center C)) r D) ?_)
    exact (((mem_range_projector_iff k _ _ hdim _ _).1
      (mem_range_map r D (hproj K₀ _) (Φ Y x).2)).symm.trans
        (LinearMap.congr_fun (hid hX₀ K₀ _) _)).trans
          ((mem_range_projector_iff k _ _ hdim _ _).1 (Φ Y x).2)
  refine ⟨t, fun X' hX' K' Y x => (hval X' hX' K' Y x).trans ?_, fun t' ht' => htu t' fun Y x => ?_⟩
  · exact congrArg (fun z => (Φ' Y z).1) (ht Y x)
  · exact (Φ' Y).injective (Subtype.ext ((hval X hX K Y x).symm.trans (ht' X hX K Y x)))

/-- **Composition.**  The morphism of a composite is the composite of the morphisms, when every
triangulation of it has the composite state sum of triangulations of the factors. -/
theorem IsStateSumMorphism.comp {η : f ⟶ f'} {θ : f' ⟶ f''}
    {t : surfaceObject Z f ⟶ surfaceObject Z f'} {s : surfaceObject Z f' ⟶ surfaceObject Z f''}
    (hsplit : ∀ X'' : TwoBordism f f'', TwoBordism.Class.mk X'' = η ≫ θ →
      ∀ (K'' : CobordismTriangulation X'' T T'') (Y : Fin n → DrinfeldCenter C),
        ∃ (X : TwoBordism f f') (X' : TwoBordism f' f''),
          TwoBordism.Class.mk X = η ∧ TwoBordism.Class.mk X' = θ ∧
          ∃ (K : CobordismTriangulation X T T') (K' : CobordismTriangulation X' T' T''),
            ∀ a ∈ LinearMap.range
                (T.closure.projector k (fun j => (Y j : Center C)) ⟨r.1, r.2.1⟩),
              K''.value k (fun j => (Y j : Center C)) r D a =
                K'.value k (fun j => (Y j : Center C)) r D
                  (K.value k (fun j => (Y j : Center C)) r D a))
    (ht : IsStateSumMorphism r D e Φ Φ' η t) (hs : IsStateSumMorphism r D e Φ' Φ'' θ s) :
    IsStateSumMorphism r D e Φ Φ'' (η ≫ θ) (t ≫ s) := by
  intro X'' hX'' K'' Y x
  obtain ⟨X, X', hX, hX', K, K', hK⟩ := hsplit X'' hX'' K'' Y
  rw [hK _ (Φ Y x).2, ht X hX K Y x, hs X' hX' K' Y, Category.assoc]

/-- The identity class has the identity morphism. -/
theorem isStateSumMorphism_id (hD₀ : D.1 ≠ 0)
    (hid : ∀ {X : TwoBordism f f}, TwoBordism.Class.mk X = 𝟙 f →
      ∀ (K : CobordismTriangulation X T T) (Y : Fin n → Center C),
        T.closure.projector k Y ⟨r.1, r.2.1⟩ ∘ₗ K.relative.map k Y r D =
          T.closure.projector k Y ⟨r.1, r.2.1⟩) :
    IsStateSumMorphism r D e Φ Φ (𝟙 f) (𝟙 _) := by
  intro X hX K Y x
  rw [Category.comp_id]
  exact (LinearMap.congr_fun (hid hX K _) _).trans
    ((mem_range_projector_iff k _ _ (categoryDim_ne_zero k D.2 hD₀) _ _).1 (Φ Y x).2)

end ShortProofs.TuraevViroExtended

end
