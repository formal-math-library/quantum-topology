import Canon.PrTensor.Presentation.Proofs.Model.CollageBundled
import Canon.PrTensor.Presentation.Proofs.Model.CollageHomEquivalence
import Canon.PrTensor.Presentation.Proofs.Model.InterchangeCollage
import Canon.PrTensor.Presentation.Proofs.Model4.Cut.Fusion

/-!
# Semisimplicity in collages

In a Morita collage a composite of finite semisimple cells over a multifusion point is finite
semisimple, and a morphism that preserves compact objects on two composable cells preserves them
on the composite.  Multifusion and fusion points pass along morphisms, products and free points.

## Main definitions

* `BraidedDualizability.BrTensModel.Cut.MultifusionAt`, `Cut.FusionAt`.

## Main results

* `Cut.isFinSemisimple_comp`, `Cut.exists_retract_comp`, `Cut.isCompactPreserving_comp`.
* `Cut.multifusionAt_of_retracts`: the point of a product whose pure tensors cover the simples.
* `Cut.multifusionAt_of_hom`, `Cut.fusionAt_of_hom`, `Cut.fusionAt_of_point`.
-/

universe u

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.BrTensModel.Cut

open Canon TensModel

variable {k : Type u} [Field k] {P : Type} [Preorder P]

attribute [local instance] Cardinal.fact_isRegular_aleph0 Collage.monoidal
  Collage.monoidalPreadditive Collage.monoidalLinear
  Collage.leftAction Collage.rightAction CollageProduct.pairsMonoidal

/-- The category at a point of a collage is the ind-completion of a multifusion category. -/
def MultifusionAt (B : Collage k P) (i : P) : Prop :=
  IsMultifusion k (B.Cell i i le_rfl)

/-- The category at a point of a collage is the ind-completion of a fusion category. -/
def FusionAt (B : Collage k P) (i : P) : Prop :=
  IsFusion k (B.Cell i i le_rfl)

/-- A fusion point is multifusion. -/
theorem FusionAt.multifusionAt {B : Collage k P} {i : P} (h : FusionAt B i) : MultifusionAt B i :=
  IsFusion.isMultifusion h

/-- Tensoring on the left at a point preserves colimits. -/
theorem preservesColimits_tensorLeft (B : Collage k P) (i : P) (X : B.Cell i i le_rfl) :
    PreservesColimitsOfSize.{u, u} (tensorLeft X) :=
  (B.cocontinuous_left le_rfl le_rfl X).preservesColimits

/-- Tensoring on the right at a point preserves colimits. -/
theorem preservesColimits_tensorRight (B : Collage k P) (i : P) (X : B.Cell i i le_rfl) :
    PreservesColimitsOfSize.{u, u} (tensorRight X) :=
  (B.cocontinuous_right le_rfl le_rfl X).preservesColimits

section Comp

variable {B B' : Collage k P} {i j l : P} (h : i ≤ j) (h' : j ≤ l)
  [CharZero k] (hB : B.IsMoritaDiagram) (hj : MultifusionAt B j)

include hB hj

/-- A composite of finite semisimple cells over a multifusion point is finite semisimple. -/
theorem isFinSemisimple_comp (hM : IsFinSemisimple k (B.Cell i j h))
    (hN : IsFinSemisimple k (B.Cell j l h')) :
    IsFinSemisimple k (B.Cell i l (h.trans h')) := by
  obtain ⟨iA, hA⟩ := hj
  obtain ⟨iM, hM⟩ := hM
  obtain ⟨iN, hN⟩ := hN
  let _ := iA.abelian
  let _ := iM.abelian
  let _ := iN.abelian
  exact (hB.universal h h').exists_isIndFiniteSemisimple
    (fun n ↦ B.cocontinuous_right le_rfl h' n) (fun a ↦ B.cocontinuous_left le_rfl h' a)
    (fun a ↦ B.cocontinuous_right h le_rfl a) (fun m ↦ B.cocontinuous_left h le_rfl m)

/-- Every simple object of a composite cell is a retract of a composite of compact objects. -/
theorem exists_retract_comp (hM : IsFinSemisimple k (B.Cell i j h))
    (hN : IsFinSemisimple k (B.Cell j l h')) (S : B.Cell i l (h.trans h')) (hS : Simple S) :
    ∃ (X : B.Cell i j h) (Y : B.Cell j l h'), IsFinitelyPresentable.{u} X ∧
      IsFinitelyPresentable.{u} Y ∧ Nonempty (Retract S (B.mul h h' X Y)) := by
  obtain ⟨iP, hP⟩ := isFinSemisimple_comp h h' hB hj hM hN
  obtain ⟨iA, hA⟩ := hj
  obtain ⟨iM, hM⟩ := hM
  obtain ⟨iN, hN⟩ := hN
  let _ := iA.abelian
  let _ := iM.abelian
  let _ := iN.abelian
  let _ := iP.abelian
  exact (hB.universal h h').exists_retract_simple
    (fun n ↦ B.cocontinuous_right le_rfl h' n) (fun a ↦ B.cocontinuous_left le_rfl h' a)
    (fun a ↦ B.cocontinuous_right h le_rfl a) (fun m ↦ B.cocontinuous_left h le_rfl m) S

/-- A morphism that preserves compact objects on two composable cells preserves them on the
composite. -/
theorem isCompactPreserving_comp (hM : IsFinSemisimple k (B.Cell i j h))
    (hN : IsFinSemisimple k (B.Cell j l h')) (hB' : B'.IsMoritaDiagram) (hj' : MultifusionAt B' j)
    (hM' : IsFinSemisimple k (B'.Cell i j h)) (hN' : IsFinSemisimple k (B'.Cell j l h'))
    (F : CollageHom B B') (hF : IsCompactPreserving (F.app i j h))
    (hG : IsCompactPreserving (F.app j l h')) :
    IsCompactPreserving (F.app i l (h.trans h')) := by
  obtain ⟨iP, hP⟩ := isFinSemisimple_comp h h' hB hj hM hN
  obtain ⟨iA, hA⟩ := hj
  obtain ⟨iM, hM⟩ := hM
  obtain ⟨iN, hN⟩ := hN
  obtain ⟨iA', hA'⟩ := hj'
  obtain ⟨iM', hM'⟩ := hM'
  obtain ⟨iN', hN'⟩ := hN'
  let _ := iA.abelian
  let _ := iM.abelian
  let _ := iN.abelian
  let _ := iP.abelian
  let _ := iA'.abelian
  let _ := iM'.abelian
  let _ := iN'.abelian
  have := (F.cocontinuous i l (h.trans h')).preservesColimits
  refine (hB.universal h h').isCompactPreserving
    (fun n ↦ B.cocontinuous_right le_rfl h' n) (fun a ↦ B.cocontinuous_left le_rfl h' a)
    (fun a ↦ B.cocontinuous_right h le_rfl a) (fun m ↦ B.cocontinuous_left h le_rfl m)
    (F.app i l (h.trans h')) fun m n hm hn ↦ ?_
  obtain ⟨hc, -⟩ := (hB'.universal h h').exists_compact_generator
    (fun n ↦ B'.cocontinuous_right le_rfl h' n) (fun a ↦ B'.cocontinuous_left le_rfl h' a)
    (fun a ↦ B'.cocontinuous_right h le_rfl a) (fun m ↦ B'.cocontinuous_left h le_rfl m)
  have : IsFinitelyPresentable.{u} (B'.mul h h' ((F.app i j h).obj m) ((F.app j l h').obj n)) :=
    hc _ _ (hF m hm) (hG n hn)
  exact isCardinalPresentable_of_iso (F.μ h h' m n) Cardinal.aleph0.{u}

end Comp

section Product

variable {A B C : Collage k P} (Φ : CollageProduct A B C) (i : P)

/-- The point of a product is multifusion when the factors are, it is finite semisimple and
products of compact objects have every simple object as a retract. -/
theorem multifusionAt_of_retracts (hA : MultifusionAt A i) (hB : MultifusionAt B i)
    (hC : IsFinSemisimple k (C.Cell i i le_rfl))
    (h : ∀ S : C.Cell i i le_rfl, Simple S → ∃ (X : A.Cell i i le_rfl) (Y : B.Cell i i le_rfl),
      IsFinitelyPresentable.{u} X ∧ IsFinitelyPresentable.{u} Y ∧
        Nonempty (Retract S (Φ.obj le_rfl X Y))) :
    MultifusionAt C i :=
  isMultifusion_of_retracts (Φ.pairs i i le_rfl) hA hB hC (preservesColimits_tensorLeft C i)
    (preservesColimits_tensorRight C i) h

/-- The point of a Deligne–Kelly product of multifusion points is multifusion. -/
theorem multifusionAt_of_isDeligneKellyProduct [CharZero k]
    (hΦ : IsDeligneKellyProduct k (Φ.functor i i le_rfl)) (hA : MultifusionAt A i)
    (hB : MultifusionAt B i) : MultifusionAt C i :=
  isMultifusion_of_isDeligneKellyProduct (T := Φ.functor i i le_rfl) hΦ
    (preservesColimits_tensorLeft C i) (preservesColimits_tensorRight C i) hA hB

/-- The point of a Deligne–Kelly product of fusion points is fusion. -/
theorem fusionAt_of_isDeligneKellyProduct [CharZero k]
    (hΦ : IsDeligneKellyProduct k (Φ.functor i i le_rfl)) (hA : FusionAt A i)
    (hB : FusionAt B i) : FusionAt C i :=
  isFusion_of_isDeligneKellyProduct (T := Φ.functor i i le_rfl) hΦ
    (preservesColimits_tensorLeft A i) (preservesColimits_tensorRight A i)
    (preservesColimits_tensorLeft B i) (preservesColimits_tensorRight B i)
    (preservesColimits_tensorLeft C i) (preservesColimits_tensorRight C i) hA hB

/-- A point whose distinguished cell generates freely is fusion. -/
theorem fusionAt_of_point (e : CollagePoint C) (h : IsFreeOn k (e.cell i i le_rfl)) :
    FusionAt C i :=
  isFusion_of_isFreeOn (isFreeOn_of_iso (e.unitIso i).symm h) (preservesColimits_tensorLeft C i)
    (preservesColimits_tensorRight C i)
where
  /-- Free generation passes along isomorphisms of objects. -/
  isFreeOn_of_iso {X : Type (u + 1)} [Category.{u} X] [Preadditive X] [Linear k X] {c d : X}
      (a : c ≅ d) (h : IsFreeOn k c) : IsFreeOn k d :=
    { smul_bijective := by
        have : (fun r : k ↦ r • 𝟙 d) = a.homCongr a ∘ fun r : k ↦ r • 𝟙 c :=
          funext fun r ↦ by simp [Iso.homCongr]
        rw [this]
        exact (a.homCongr a).bijective.comp h.smul_bijective
      app_bijective := fun L _ _ _ _ G G' hG hG' ↦ by
        have : (fun η : G ⟶ G' ↦ η.app d) =
            (G.mapIso a).homCongr (G'.mapIso a) ∘ fun η : G ⟶ G' ↦ η.app c :=
          funext fun η ↦ by simp [Iso.homCongr]
        rw [this]
        exact ((G.mapIso a).homCongr (G'.mapIso a)).bijective.comp
          (h.app_bijective L G G' hG hG')
      exists_obj_iso := fun L _ _ _ _ x ↦
        let ⟨G, hG, ⟨e⟩⟩ := h.exists_obj_iso L x
        ⟨G, hG, ⟨(G.mapIso a).symm ≪≫ e⟩⟩ }

end Product

section Hom

variable {B B' : Collage k P}

/-- A morphism is monoidal at a point. -/
@[implicit_reducible]
noncomputable def monoidalAt (F : CollageHom B B') (i : P) : (F.app i i le_rfl).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := F.ε i
      μIso := fun X Y ↦ F.μ le_rfl le_rfl X Y
      μIso_hom_natural_left := fun f Y ↦ F.μ_naturality_left le_rfl le_rfl f Y
      μIso_hom_natural_right := fun X g ↦ F.μ_naturality_right le_rfl le_rfl X g
      associativity := fun X Y Z ↦ F.μ_assoc le_rfl le_rfl le_rfl X Y Z
      left_unitality := fun X ↦ (F.μ_lu le_rfl X).symm
      right_unitality := fun X ↦ (F.μ_ru le_rfl X).symm }

/-- Multifusion points pass along morphisms. -/
theorem multifusionAt_of_hom {i : P} (F : CollageHom B B') (h : MultifusionAt B i) :
    MultifusionAt B' i :=
  let _ := monoidalAt F i
  have := F.isEquivalence i
  have := (F.cocontinuous i i le_rfl).additive
  have := (F.cocontinuous i i le_rfl).linear
  IsMultifusion.of_functor (F.app i i le_rfl) (preservesColimits_tensorLeft B' i)
    (preservesColimits_tensorRight B' i) h

/-- Fusion points pass along morphisms. -/
theorem fusionAt_of_hom {i : P} (F : CollageHom B B') (h : FusionAt B i) : FusionAt B' i :=
  let _ := monoidalAt F i
  have := F.isEquivalence i
  have := (F.cocontinuous i i le_rfl).additive
  have := (F.cocontinuous i i le_rfl).linear
  IsFusion.of_functor (F.app i i le_rfl) (preservesColimits_tensorLeft B' i)
    (preservesColimits_tensorRight B' i) h

end Hom

end BraidedDualizability.BrTensModel.Cut
