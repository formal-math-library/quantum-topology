/-
States of triangulated surfaces with coloured discs, as spaces of tuples of colours.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.InsertionPieces
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.TupleFunctors
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# States at coloured discs

The states of a triangulated surface closed by discs depend on the colours of the discs in a
functorial way that is linear in the morphism of each colour.

## Main results

* `ShortProofs.TuraevViroExtended.Vectors.isTupleFunctor_stateMap`.
-/

open CategoryTheory MonoidalCategory TensorCat TuraevViro StringNet
open TuraevViro.Excision (colourMap_eq)

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended.Vectors

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]
  {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P : Set (Fin 3 → Fin n)}
  {v : ι → Fin n} (T : DiscClosure K P v)

/-- Composites of morphisms of colours. -/
theorem colourMap_comp {Y Y' Y'' : ι → Center C} (g : ∀ j, Y j ⟶ Y' j) (h : ∀ j, Y' j ⟶ Y'' j) :
    T.colourMap k (fun j => g j ≫ h j) = T.colourMap k h ∘ₗ T.colourMap k g := by
  classical
  rw [colourMap_eq, colourMap_eq, colourMap_eq]
  refine discLabelIncl_hom_ext k T.toMap T.orientation T.base _ fun l y => ?_
  rw [LinearMap.comp_apply, extendedStateSpaceMap_discLabelIncl,
    extendedStateSpaceMap_discLabelIncl, extendedStateSpaceMap_discLabelIncl]
  refine congrArg _ (Eq.trans ?_ (LinearMap.congr_fun (PiTensorProduct.map_comp _ _) y))
  refine LinearMap.congr_fun (congrArg PiTensorProduct.map (funext fun f => ?_)) y
  refine LinearMap.ext fun ψ => ?_
  cases f with
  | inl t => exact ((Category.assoc ψ _ _).trans (congrArg (ψ ≫ ·) (Category.id_comp _))).symm
  | inr j =>
    exact ((Category.assoc ψ _ _).trans (congrArg (ψ ≫ ·) (comp_whiskerRight _ _ _).symm)).symm

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Morphisms of colours act linearly at every disc. -/
theorem exists_multilinear_colourMap (Y Y' : ι → DrinfeldCenter C) :
    ∃ M : MultilinearMap k (fun j => Y j ⟶ Y' j)
      (T.space k (fun j => (Y j : Center C)) →ₗ[k] T.space k fun j => (Y' j : Center C)),
      ∀ g : ∀ j, Y j ⟶ Y' j, M g = T.colourMap k fun j => g j := by
  classical
  let Y₀ (j : ι) : Center C := Y j
  let Y₁ (j : ι) : Center C := Y' j
  let W (l : K.OrdEdge → SimpleClass C) :=
    boundaryWord T.toMap T.orientation T.base.1 fun e => (l e).out
  let H (Y : ι → Center C) l f := 𝟙_ C ⟶ discWord (T.colours Y f) (W l f)
  let d l (j : ι) : (Y j ⟶ Y' j) →ₗ[k] (H Y₀ l (Sum.inr j) →ₗ[k] H Y₁ l (Sum.inr j)) := {
    toFun g := Linear.rightComp k (𝟙_ C) ((show Y₀ j ⟶ Y₁ j from g).f ▷ W l (Sum.inr j))
    map_add' g h := LinearMap.ext fun x => (congrArg (x ≫ ·)
      (MonoidalPreadditive.add_whiskerRight _ _)).trans (Preadditive.comp_add _ _ _ _ _ _)
    map_smul' c g := LinearMap.ext fun x => (congrArg (x ≫ ·)
      (MonoidalLinear.smul_whiskerRight _ _ _)).trans (Linear.comp_smul _ _ _ _ _ _) }
  let M l := ((PiTensorProduct.mapMultilinear (R := k) (ι := K.OrdTriangle ⊕ ι) (s := H Y₀ l)
    (t := H Y₁ l)).currySum fun _ => Linear.rightComp k (𝟙_ C) (𝟙 _)).compLinearMap (d l)
  have hM (g : ∀ j, Y j ⟶ Y' j) l x :
      T.colourMap k (fun j => g j) (T.include_ k Y₀ l x) = T.include_ k Y₁ l (M l g x) := by
    refine (LinearMap.congr_fun (colourMap_eq (k := k) T (Y₀ := Y₀) (Y₁ := Y₁) fun j => g j)
      _).trans ((extendedStateSpaceMap_discLabelIncl k T.toMap T.orientation T.base _ l x).trans
        (congrArg _ ?_))
    refine LinearMap.congr_fun (congrArg PiTensorProduct.map (funext fun f => ?_)) x
    cases f <;> rfl
  refine ⟨MultilinearMap.mk' (fun g => T.colourMap k fun j => g j)
    (fun g j u v => DirectSum.linearMap_ext k fun l => LinearMap.ext fun x => ?_)
    (fun g j c u => DirectSum.linearMap_ext k fun l => LinearMap.ext fun x => ?_), fun g => rfl⟩
  · exact (hM _ l x).trans ((congrArg _ (LinearMap.congr_fun ((M l).map_update_add g j u v)
      x)).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) (hM _ l x) (hM _ l x)).symm))
  · exact (hM _ l x).trans ((congrArg _ (LinearMap.congr_fun ((M l).map_update_smul g j c u)
      x)).trans ((map_smul _ _ _).trans (congrArg (c • ·) (hM _ l x)).symm))

variable [IsAlgClosed k] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

/-- The states of a triangulated surface with coloured discs. -/
abbrev StateSpace (Y : ι → DrinfeldCenter C) : Type _ :=
  LinearMap.range (T.projector k (fun l => (Y l : Center C)) r)

/-- The map of states of morphisms of colours. -/
def stateMap {Y Y' : ι → DrinfeldCenter C} (g : ∀ l, Y l ⟶ Y' l) :
    StateSpace k T r Y →ₗ[k] StateSpace k T r Y' :=
  (T.colourMap k fun l => g l).restrict fun _ hx => colourMap_mem_range_projector k T r
    (Y := fun l => (Y l : Center C)) (Y' := fun l => (Y' l : Center C)) (fun l => g l) hx

/-- **The states are functorial in the colours and linear in each morphism.** -/
theorem isTupleFunctor_stateMap :
    IsTupleFunctor (k := k) (F := StateSpace k T r) (stateMap k T r) where
  id Y x := Subtype.ext (LinearMap.congr_fun
    (TuraevViro.Excision.colourMap_id k T fun l => (Y l : Center C)) x.1)
  comp g h x := Subtype.ext (LinearMap.congr_fun (colourMap_comp k T _ _) x.1)
  multilinear Y Y' := by
    classical
    obtain ⟨M, hM⟩ := exists_multilinear_colourMap k T Y Y'
    have h (g : ∀ j, Y j ⟶ Y' j) (x : StateSpace k T r Y) : (stateMap k T r g x).1 = M g x.1 :=
      (LinearMap.congr_fun (hM g) x.1).symm
    refine ⟨MultilinearMap.mk' (fun g => stateMap k T r g)
      (fun g j u v => LinearMap.ext fun x => Subtype.ext ?_)
      (fun g j c u => LinearMap.ext fun x => Subtype.ext ?_), fun g => rfl⟩
    · exact (h _ x).trans ((LinearMap.congr_fun (M.map_update_add g j u v) x.1).trans
        (congrArg₂ (· + ·) (h _ x) (h _ x)).symm)
    · exact (h _ x).trans ((LinearMap.congr_fun (M.map_update_smul g j c u) x.1).trans
        (congrArg (c • ·) (h _ x)).symm)

end ShortProofs.TuraevViroExtended.Vectors

end
