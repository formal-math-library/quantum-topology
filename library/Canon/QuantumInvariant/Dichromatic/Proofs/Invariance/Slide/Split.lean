import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.CupCap
import Canon.Other.Proofs.Lemmas.Category.Ribbon.SlideKink

/-!
# A strand taken apart in the source of a pivotal functor

Let `F` be a linear pivotal functor from a finite semisimple spherical category to a ribbon
category. A line `F c` split into `F b` and `F a` by the image of a vertex of the source, the line
`F a` uncrossed with a further one and put together again: over a basis of the vertices and over the
colours `b` of a complete family of the source, weighted by their dimensions there, this is the
inverse twist on the further line. This is the local
form of the slide over a component with the Kirby colour of the source; the target need not be
semisimple and the source need not be braided.

## Main definitions

* `HandleCalculus.mapSplit`, `HandleCalculus.mapMerge`: the images of trivalent vertices.

## Main results

* `HandleCalculus.sum_qdim_smul_splitCrossing_map`
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon Canon.StateSum
open RibbonCategory (twist)

namespace HandleCalculus

universe w v u v' u' i

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal]

/-- The image of a vertex with two legs below. -/
def mapSplit {a b c : C} (d : c ⟶ b ⊗ a) : F.obj c ⟶ F.obj b ⊗ F.obj a :=
  F.map d ≫ δ F b a

/-- The image of a vertex with two legs above. -/
def mapMerge {a b c : C} (g : b ⊗ a ⟶ c) : F.obj b ⊗ F.obj a ⟶ F.obj c :=
  μ F b a ≫ F.map g

theorem mapMerge_comp_mapSplit {a b c a' c' : C} (g : b ⊗ a ⟶ c) (d : c ⟶ c' ⊗ a') :
    mapMerge F g ≫ mapSplit F d = μ F b a ≫ F.map (g ≫ d) ≫ δ F c' a' := by
  simp [mapMerge, mapSplit]

variable [RightRigidCategory C] [Canon.PivotalCategory C]

omit [Canon.PivotalCategory C] in
/-- The image of a vertex bent up on the right. -/
theorem mapSplit_bendR' {a a' b c : C} (φ : a' ≅ aᘁ) (g : c ⊗ a ⟶ b) :
    mapSplit F (bendR' φ g) = (ρ_ (F.obj c)).inv ≫
      F.obj c ◁ (Functor.LaxMonoidal.ε F ≫ F.map (cupR φ) ≫ δ F a a') ≫
        (α_ _ _ _).inv ≫ mapMerge F g ▷ F.obj a' := by
  simp only [mapSplit, mapMerge, bendR', Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_rightUnitor_inv,
    Functor.Monoidal.map_associator_inv,
    Functor.map_comp, Category.assoc, Functor.Monoidal.μ_δ, Functor.Monoidal.μ_δ_assoc,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.comp_id]

/-- The image of a vertex bent down on the right. -/
theorem mapMerge_bendR {a a' b c : C} (φ : a' ≅ aᘁ) (d : b ⟶ c ⊗ a) :
    mapMerge F (bendR φ d) = mapSplit F d ▷ F.obj a' ≫ (α_ _ _ _).hom ≫
      F.obj c ◁ (μ F a a' ≫ F.map (capR φ) ≫ Functor.OplaxMonoidal.η F) ≫
        (ρ_ (F.obj c)).hom := by
  simp only [mapSplit, mapMerge, bendR, Functor.Monoidal.map_whiskerLeft,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_rightUnitor,
    Functor.Monoidal.map_associator,
    Functor.map_comp, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]

variable [BraidedCategory D] [RightRigidCategory D] [RibbonCategory D]

/-- The inner part of a split crossing whose vertices are bent on the right, with any cup and cap. -/
def splitLoopR {A A' X : D} (cup : 𝟙_ D ⟶ A' ⊗ A) (cap : A' ⊗ A ⟶ 𝟙_ D)
    (m : X ⊗ A' ⟶ X ⊗ A') : X ⊗ A ⟶ X ⊗ A :=
  𝟙 _ ⊗≫ X ◁ cup ▷ A ⊗≫ (X ⊗ A') ◁ (β_ A A).inv ⊗≫ m ▷ (A ⊗ A) ⊗≫ X ◁ cap ▷ A ⊗≫ 𝟙 _

omit [RightRigidCategory D] [RibbonCategory D] in
/-- Bent vertices joined around an uncrossing see only their composite, bent on the right. -/
theorem splitCrossing_bent_right {A A' B X : D} (cup : 𝟙_ D ⟶ A' ⊗ A) (cap : A' ⊗ A ⟶ 𝟙_ D)
    (g : X ⊗ A' ⟶ B) (d : B ⟶ X ⊗ A') :
    splitCrossing ((ρ_ X).inv ≫ X ◁ cup ≫ (α_ _ _ _).inv ≫ g ▷ A)
        (d ▷ A ≫ (α_ _ _ _).hom ≫ X ◁ cap ≫ (ρ_ X).hom) =
      splitLoopR cup cap (g ≫ d) := by
  calc
    _ = 𝟙 _ ⊗≫ X ◁ cup ▷ A ⊗≫ (g ▷ (A ⊗ A) ≫ B ◁ (β_ A A).inv) ⊗≫ d ▷ A ▷ A ⊗≫
        X ◁ cap ▷ A ⊗≫ 𝟙 _ := by
      rw [splitCrossing]; monoidal
    _ = _ := by
      rw [← whisker_exchange, splitLoopR]; monoidal

/-- The loop bent on the right is the inverse twist. -/
theorem splitLoopR_id {A A' : D} (X : D) (ψ : A' ≅ Aᘁ) :
    splitLoopR (cupL ψ) (capL ψ) (𝟙 (X ⊗ A')) = X ◁ (twist A).inv := by
  calc
    _ = X ◁ leftPartialTrace A (β_ A A).inv := by
      rw [splitLoopR, leftPartialTrace_cupL_capL ψ]; monoidal
    _ = _ := by
      rw [leftPartialTrace_eq_rightPartialTrace, Iso.inv_hom_id, Category.comp_id,
        rightPartialTrace_braiding_inv]

section Sum

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]
  [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [F.Additive] [F.Linear k]

/-- A split crossing of the images of two vertices, as a bilinear map of the vertices. -/
def splitCrossingMapLinear (a b c : C) :
    (c ⟶ b ⊗ a) →ₗ[k] (b ⊗ a ⟶ c) →ₗ[k] (F.obj c ⊗ F.obj a ⟶ F.obj c ⊗ F.obj a) :=
  LinearMap.mk₂ k (fun d g => splitCrossing (mapSplit F d) (mapMerge F g))
    (fun _ _ _ => by simp [splitCrossing, mapSplit, MonoidalPreadditive.add_whiskerRight])
    (fun _ _ _ => by simp [splitCrossing, mapSplit, Functor.map_smul])
    (fun _ _ _ => by simp [splitCrossing, mapMerge, MonoidalPreadditive.add_whiskerRight])
    (fun _ _ _ => by simp [splitCrossing, mapMerge, Functor.map_smul])

/-- The loop bent on the right in the image of the composite, as a linear map of the composite. -/
def splitLoopRLinear {a a' : C} (X : C) (cup : 𝟙_ D ⟶ F.obj a' ⊗ F.obj a)
    (cap : F.obj a' ⊗ F.obj a ⟶ 𝟙_ D) :
    (X ⊗ a' ⟶ X ⊗ a') →ₗ[k] (F.obj X ⊗ F.obj a ⟶ F.obj X ⊗ F.obj a) where
  toFun m := splitLoopR cup cap (μ F X a' ≫ F.map m ≫ δ F X a')
  map_add' _ _ := by simp [splitLoopR, monoidalComp, MonoidalPreadditive.add_whiskerRight]
  map_smul' _ _ := by simp [splitLoopR, monoidalComp, Functor.map_smul]

variable {ι : Type i} [Fintype ι] [DecidableEq ι] {J : ι → C}

/-- **A slide at a crossing, the colours in the source of a pivotal functor.** -/
theorem sum_qdim_smul_splitCrossing_map
    (hF : ∀ X : C, ∃ φ : F.obj (Xᘁ) ⟶ (F.obj X)ᘁ,
      φ ▷ F.obj X ≫ ε_ (F.obj X) (F.obj X)ᘁ =
          μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ Functor.OplaxMonoidal.η F ∧
        F.obj X ◁ φ ≫ pivotalEvaluation (F.obj X) =
          μ F X Xᘁ ≫ F.map (pivotalEvaluation X) ≫ Functor.OplaxMonoidal.η F)
    (hJ : IsCompleteSimpleFamily k J) (a c : C) {ν : ι → Type*}
    [∀ s, Fintype (ν s)] [∀ s, DecidableEq (ν s)]
    (B : ∀ s, Module.Basis (ν s) k (c ⟶ J s ⊗ a)) :
    ∑ s, qdim k (J s) • ∑ j, splitCrossing (mapSplit F (B s j))
        (mapMerge F (traceDual (B s) j)) =
      F.obj c ◁ (twist (F.obj a)).inv := by
  obtain ⟨ψ, -, -, hcup, hcap⟩ := exists_dualIso_of_preservesEvaluations F hF a
  rw [← splitLoopR_id (F.obj c) ψ]
  have hone : μ F c aᘁ ≫ F.map (𝟙 (c ⊗ aᘁ)) ≫ δ F c aᘁ = 𝟙 _ := by simp
  rw [← hone]
  show _ = splitLoopRLinear (k := k) F c (cupL ψ) (capL ψ) (𝟙 _)
  rw [← hJ.sum_qdim_smul_dual_comp (c ⊗ aᘁ) fun s => Module.finBasis k (J s ⟶ c ⊗ aᘁ), map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, map_sum]
  refine congrArg _ ?_
  refine (sum_apply_bendR'_traceDual (PivotalCategory.pivotalIso a)
    (splitCrossingMapLinear (k := k) F a (J s) c) (Module.finBasis k (J s ⟶ c ⊗ aᘁ))
      (B s)).symm.trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  show splitCrossing (mapSplit F _) (mapMerge F _) = splitLoopR _ _ _
  rw [mapSplit_bendR', mapMerge_bendR, splitCrossing_bent_right, mapMerge_comp_mapSplit,
    ← hcup, ← hcap]
  congr 1
  rw [capR_pivotalIso]

end Sum

end HandleCalculus
