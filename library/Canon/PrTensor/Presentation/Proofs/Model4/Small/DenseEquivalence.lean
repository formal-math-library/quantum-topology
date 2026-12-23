import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.CocontinuousExtension
import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.DenseGenerator
import Canon.PrTensor.DeligneKelly
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Presentable.Finite

/-!
# Equivalences from a common subcategory of compact objects

Let `j` and `i` embed one small linear category into two cocomplete linear categories, densely, by
compact objects, with filtered categories of objects over each object. Then the two categories
are equivalent, linearly and cocontinuously, by a functor carrying `j` to `i`.

## Main definitions and results

* `BraidedDualizability.BrTensModel.IsCompactDense j`
* `BraidedDualizability.BrTensModel.exists_equivalence_of_compactDense`
-/

open CategoryTheory Limits Opposite

universe u u₁ u₂

namespace BraidedDualizability.BrTensModel

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {ℬ : Type u} [SmallCategory ℬ] {X : Type u₁} [Category.{u} X] {Y : Type u₂}
  [Category.{u} Y]

/-- A functor from a small category is fully faithful, dense, with compact values and filtered
categories of objects over each object. -/
structure IsCompactDense (j : ℬ ⥤ X) : Prop where
  /-- It is full. -/
  full : j.Full
  /-- It is faithful. -/
  faithful : j.Faithful
  /-- It is dense. -/
  dense : j.IsDense
  /-- Its values are compact. -/
  compact (b : ℬ) : IsFinitelyPresentable.{u} (j.obj b)
  /-- The objects over an object form a filtered category. -/
  filtered (x : X) : IsFiltered (CostructuredArrow j x)

/-- Transformations of functors out of a category with a compact dense subcategory which preserve
filtered colimits are those of the restrictions. -/
theorem whiskerLeft_bijective {L : Type u₂} [Category.{u} L] {j : ℬ ⥤ X} (hj : IsCompactDense j)
    (F F' : X ⥤ L) [PreservesFilteredColimitsOfSize.{u, u} F] :
    Function.Bijective (fun η : F ⟶ F' ↦ Functor.whiskerLeft j η) := by
  have := hj.dense
  let c (x : X) : Cocone ((CostructuredArrow.proj j x ⋙ j) ⋙ F) :=
    { pt := F.obj x
      ι :=
        { app := fun g ↦ F.map g.hom
          naturality := fun g g' φ ↦ by
            change F.map (j.map φ.left) ≫ F.map g'.hom = F.map g.hom ≫ 𝟙 _
            rw [Category.comp_id, ← F.map_comp, CostructuredArrow.w φ] } }
  have hc (x : X) : Nonempty (IsColimit (c x)) :=
    have := hj.filtered x
    ⟨IsColimit.ofIsoColimit (isColimitOfPreserves F (j.denseAt x)) (Cocone.ext (Iso.refl _)
      fun g ↦ (Category.comp_id _).trans (congrArg F.map (Category.id_comp _)))⟩
  refine ⟨fun η θ e ↦ NatTrans.ext (funext fun x ↦ (hc x).some.hom_ext fun g ↦ ?_), fun τ ↦ ?_⟩
  · have e' : η.app (j.obj g.left) = θ.app (j.obj g.left) := congr(($e).app g.left)
    change F.map g.hom ≫ η.app x = F.map g.hom ≫ θ.app x
    rw [η.naturality, θ.naturality, e']
  · let s (x : X) : Cocone ((CostructuredArrow.proj j x ⋙ j) ⋙ F) :=
      { pt := F'.obj x
        ι :=
          { app := fun g ↦ τ.app g.left ≫ F'.map g.hom
            naturality := fun g g' φ ↦ by
              have hn : F.map (j.map φ.left) ≫ τ.app g'.left = τ.app g.left ≫ F'.map
                  (j.map φ.left) :=
                τ.naturality φ.left
              change F.map (j.map φ.left) ≫ τ.app g'.left ≫ F'.map g'.hom =
                (τ.app g.left ≫ F'.map g.hom) ≫ 𝟙 _
              rw [Category.comp_id, reassoc_of% hn, ← F'.map_comp, CostructuredArrow.w φ] } }
    have hs {x : X} {b : ℬ} (g : j.obj b ⟶ x) :
        F.map g ≫ (hc x).some.desc (s x) = τ.app b ≫ F'.map g := by
      exact (hc x).some.fac (s x) (CostructuredArrow.mk g)
    refine ⟨{ app := fun x ↦ (hc x).some.desc (s x), naturality := fun x x' f ↦ ?_ }, ?_⟩
    · refine (hc x).some.hom_ext fun g ↦ ?_
      change F.map g.hom ≫ F.map f ≫ (hc x').some.desc (s x') =
        F.map g.hom ≫ (hc x).some.desc (s x) ≫ F'.map f
      rw [reassoc_of% (hs g.hom), ← Category.assoc, ← F.map_comp, hs,
        F'.map_comp]
    · refine NatTrans.ext (funext fun b ↦ ?_)
      have := hs (𝟙 (j.obj b))
      rw [F.map_id, F'.map_id, Category.id_comp] at this
      exact this.trans (Category.comp_id _)

/-- An isomorphism of restrictions to a compact dense subcategory extends. -/
theorem exists_natIso {L : Type u₂} [Category.{u} L] {j : ℬ ⥤ X} (hj : IsCompactDense j)
    (F F' : X ⥤ L) [PreservesFilteredColimitsOfSize.{u, u} F]
    [PreservesFilteredColimitsOfSize.{u, u} F'] (θ : j ⋙ F ≅ j ⋙ F') :
    ∃ η : F ≅ F', Functor.whiskerLeft j η.hom = θ.hom := by
  obtain ⟨a, ha : Functor.whiskerLeft j a = θ.hom⟩ := (whiskerLeft_bijective hj F F').2 θ.hom
  obtain ⟨b, hb : Functor.whiskerLeft j b = θ.inv⟩ := (whiskerLeft_bijective hj F' F).2 θ.inv
  refine ⟨⟨a, b, (whiskerLeft_bijective hj F F).1 ?_, (whiskerLeft_bijective hj F' F').1 ?_⟩, ha⟩
  · change Functor.whiskerLeft j (a ≫ b) = Functor.whiskerLeft j (𝟙 F)
    rw [Functor.whiskerLeft_comp, ha, hb, θ.hom_inv_id, Functor.whiskerLeft_id']
  · change Functor.whiskerLeft j (b ≫ a) = Functor.whiskerLeft j (𝟙 F')
    rw [Functor.whiskerLeft_comp, ha, hb, θ.inv_hom_id, Functor.whiskerLeft_id']

variable [HasColimitsOfSize.{u, u} X] [HasColimitsOfSize.{u, u} Y]

omit [HasColimitsOfSize.{u, u} X] in
/-- The nerve of a functor with compact values preserves filtered colimits. -/
theorem preservesFilteredColimits_nerve {j : ℬ ⥤ X}
    (hc : ∀ b, IsFinitelyPresentable.{u} (j.obj b)) :
    PreservesFilteredColimitsOfSize.{u, u} (Canon.nerve j) := by
  refine ⟨fun J _ _ ↦ preservesColimitsOfShape_of_evaluation _ J fun b ↦ ?_⟩
  have : IsCardinalPresentable (j.obj b.unop) Cardinal.aleph0.{u} := hc b.unop
  have : IsCardinalFiltered J Cardinal.aleph0.{u} :=
    (CategoryTheory.isCardinalFiltered_aleph0_iff.{u} J).2 inferInstance
  have : PreservesColimitsOfShape J (coyoneda.obj (op (j.obj b.unop))) :=
    preservesColimitsOfShape_of_isCardinalPresentable (j.obj b.unop) Cardinal.aleph0.{u} J
  exact inferInstanceAs
    (PreservesColimitsOfShape J (coyoneda.obj (op (j.obj b.unop)) ⋙ uliftFunctor.{u}))

/-- Two cocomplete categories with one compact dense subcategory are equivalent. -/
theorem exists_equivalence_of_compactDense {j : ℬ ⥤ X} {i : ℬ ⥤ Y} (hj : IsCompactDense j)
    (hi : IsCompactDense i) :
    ∃ Φ : X ⥤ Y, Φ.IsEquivalence ∧ Nonempty (j ⋙ Φ ≅ i) := by
  have := hj.dense
  have := hi.dense
  have := hj.full
  have := hj.faithful
  have := hi.full
  have := hi.faithful
  let Φ := Canon.nerve j ⋙ Canon.realization i
  let Ψ := Canon.nerve i ⋙ Canon.realization j
  have := preservesFilteredColimits_nerve hj.compact
  have := preservesFilteredColimits_nerve hi.compact
  have := (Canon.realizationAdjunction i).leftAdjoint_preservesColimits
  have := (Canon.realizationAdjunction j).leftAdjoint_preservesColimits
  have hΦ : PreservesFilteredColimitsOfSize.{u, u} Φ := ⟨fun J _ _ ↦ inferInstance⟩
  have hΨ : PreservesFilteredColimitsOfSize.{u, u} Ψ := ⟨fun J _ _ ↦ inferInstance⟩
  let eΦ : j ⋙ Φ ≅ i := (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.FullyFaithful.ofFullyFaithful j).compUliftYonedaCompWhiskeringLeft _ ≪≫
      Presheaf.isExtensionAlongULiftYoneda i
  let eΨ : i ⋙ Ψ ≅ j := (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.FullyFaithful.ofFullyFaithful i).compUliftYonedaCompWhiskeringLeft _ ≪≫
      Presheaf.isExtensionAlongULiftYoneda j
  have : PreservesFilteredColimitsOfSize.{u, u} (Φ ⋙ Ψ) := ⟨fun J _ _ ↦ inferInstance⟩
  have : PreservesFilteredColimitsOfSize.{u, u} (Ψ ⋙ Φ) := ⟨fun J _ _ ↦ inferInstance⟩
  have : PreservesFilteredColimitsOfSize.{u, u} (𝟭 X) := ⟨fun J _ _ ↦ inferInstance⟩
  have : PreservesFilteredColimitsOfSize.{u, u} (𝟭 Y) := ⟨fun J _ _ ↦ inferInstance⟩
  obtain ⟨η, -⟩ := exists_natIso hj (𝟭 X) (Φ ⋙ Ψ)
    (j.rightUnitor ≪≫ eΨ.symm ≪≫ Functor.isoWhiskerRight eΦ.symm Ψ ≪≫ Functor.associator _ _ _)
  obtain ⟨ε, -⟩ := exists_natIso hi (Ψ ⋙ Φ) (𝟭 Y)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eΨ Φ ≪≫ eΦ ≪≫
      i.rightUnitor.symm)
  exact ⟨Φ, (CategoryTheory.Equivalence.mk Φ Ψ η ε).isEquivalence_functor, ⟨eΦ⟩⟩

variable {k : Type u} [Field k] [Preadditive ℬ] [Linear k ℬ] {X Y : Type (u + 1)}
  [Category.{u} X] [Category.{u} Y] [HasColimitsOfSize.{u, u} X] [HasColimitsOfSize.{u, u} Y]
  [Preadditive X] [Linear k X] [Preadditive Y] [Linear k Y]

omit [HasColimitsOfSize.{u, u} X] [HasColimitsOfSize.{u, u} Y] in
/-- An equivalence which carries a linear compact dense subcategory to a linear one is linear and
cocontinuous. -/
theorem isCocontinuousLinear_of_compactDense {j : ℬ ⥤ X} {i : ℬ ⥤ Y} [j.Additive] [j.Linear k]
    [i.Additive] [i.Linear k] (hj : IsCompactDense j) {Φ : X ⥤ Y} [Φ.IsEquivalence]
    (e : j ⋙ Φ ≅ i) [HasFiniteBiproducts X] :
    PrTensor.IsCocontinuousLinear k Φ ∧ Φ.Additive ∧ Φ.Linear k := by
  have hadd : Φ.Additive := Functor.additive_of_preserves_binary_products Φ
  have : PreservesFilteredColimitsOfSize.{u, u} Φ := ⟨fun J _ _ ↦ inferInstance⟩
  have hlin : Φ.Linear k := ⟨fun {x x'} f r ↦ by
    let a : Φ ⟶ Φ :=
      { app := fun z ↦ Φ.map (r • 𝟙 z)
        naturality := fun z z' g ↦ by simp [← Φ.map_comp] }
    let b : Φ ⟶ Φ :=
      { app := fun z ↦ r • 𝟙 (Φ.obj z)
        naturality := fun z z' g ↦ by simp }
    have hab : a = b := (whiskerLeft_bijective hj Φ Φ).1 <| NatTrans.ext <| funext fun z ↦ by
      change Φ.map (r • 𝟙 (j.obj z)) = r • 𝟙 (Φ.obj (j.obj z))
      have h := e.hom.naturality (r • 𝟙 z)
      simp only [Functor.comp_map, Functor.map_smul] at h
      rw [← cancel_mono (e.hom.app z)]
      simpa using h
    have h := congr_app hab x
    calc Φ.map (r • f) = Φ.map ((r • 𝟙 x) ≫ f) := by simp
      _ = r • Φ.map f := by rw [Φ.map_comp, show Φ.map (r • 𝟙 x) = r • 𝟙 (Φ.obj x) from h]; simp⟩
  exact ⟨⟨hadd, hlin, inferInstance⟩, hadd, hlin⟩

end BraidedDualizability.BrTensModel
