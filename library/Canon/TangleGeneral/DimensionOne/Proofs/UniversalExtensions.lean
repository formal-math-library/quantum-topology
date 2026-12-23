import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Core
import Canon.TangleGeneral.Values.Proofs.BirthPath

/-!
# Universal components from the extensions of caps

Let configurations over the parameters `S` of the maxima be pulled back along `f : S ⟶ T` from
configurations over the labels `T` of the minima.  A map out of the minima has all its
configurations over `S` in given components as soon as all its configurations over `T` are in the
components below these, those with every component over them among the given ones, and conversely
when `f` is a fibration.  Over such components extensions are a trivial family as soon as one
fibre in each of them is contractible, as at aligned labels, where they are units of adjunctions.

## Main definitions

* `TangleGeneral.DimensionOne.classesBelow χ E`: the components all of whose lifts are in `E`.

## Main results

* `TangleGeneral.DimensionOne.rlp_pullback_snd_components`: extensions over chosen components.
* `TangleGeneral.DimensionOne.sectionsThrough_eq_preimage`,
  `sectionsThrough_preimage_classesBelow`: configurations over `S` read over `T`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex componentsLift)
open TangleGeneral.Values (sectionsThrough)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {S T Q D C X : SSet.{0}}

/-- **Extensions are unique over chosen components**, if at one point in each of them the fibre
of extensions is contractible. -/
theorem rlp_pullback_snd_components [SSet.KanComplex Q] (δ : D ⟶ Q) [Fibration δ]
    (P : Set (SSet.π₀ Q))
    (h : ∀ q : Q _⦋0⦌, SSet.π₀.mk q ∈ P → ∃ a : Q _⦋0⦌, SSet.π₀.mk q = SSet.π₀.mk a ∧
      HigherCat.IsWeakEquivalence (toUnit (pullback δ (SSet.const (X := Δ[0]) a)))) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (pullback.snd δ (componentsSubcomplex Q P).ι) := by
  let w := (componentsSubcomplex Q P).ι
  have : Fibration w := Canon.fibration_componentsSubcomplex_ι Q P
  have : SSet.KanComplex (componentsSubcomplex Q P : SSet.{0}) := isFibrant_of_fibration w
  have := Canon.fibration_pullback_snd δ w
  refine ((HigherCat.Bridge.isWeakEquivalence_iff _).2
    (TangleGeneral.isWeakEquivalence_of_contractible_fibres _ fun x ↦ ?_)).rlp_of_fibration
  obtain ⟨a, ha, hc⟩ := h (w.app _ x) (Canon.π₀_mk_mem_of_componentsSubcomplex _ x)
  have hm : SSet.π₀.mk a ∈ P := ha ▸ Canon.π₀_mk_mem_of_componentsSubcomplex _ x
  let a' : (componentsSubcomplex Q P : SSet.{0}) _⦋0⦌ :=
    SSet.yonedaEquiv (componentsLift P (SSet.const (X := Δ[0]) a)
      fun z ↦ by simpa [SSet.const_app] using hm)
  have e : SSet.const (X := Δ[0]) a' ≫ w = SSet.const a := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply, Canon.componentsLift_ι]
  refine ⟨a', ?_, ?_⟩
  · refine Canon.injective_mapπ₀_componentsSubcomplex_ι _ ?_
    have h' := congrArg SSet.yonedaEquiv e
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ha, h']
  · exact (HigherCat.isWeakEquivalence_toUnit_iff (HigherCat.isWeakEquivalence_of_isIso
      (pullbackLeftPullbackSndIso δ w _ ≪≫ pullback.congrHom rfl e).hom)).2 hc

/-- The components below `E`: every component over them is in `E`. -/
def classesBelow (χ : Q ⟶ C) (E : Set (SSet.π₀ Q)) : Set (SSet.π₀ C) :=
  (SSet.mapπ₀ χ '' Eᶜ)ᶜ

/-- Over the components below `E` lie components in `E`. -/
theorem preimage_classesBelow_subset (χ : Q ⟶ C) (E : Set (SSet.π₀ Q)) :
    SSet.mapπ₀ χ ⁻¹' classesBelow χ E ⊆ E :=
  fun c hc ↦ by_contra fun h ↦ hc ⟨c, h, rfl⟩

/-- A component over that of a vertex meets the fibre over this vertex. -/
theorem exists_mk_eq_and_app_eq [SSet.KanComplex C] (χ : Q ⟶ C) [Fibration χ] (c : SSet.π₀ Q)
    {v : C _⦋0⦌} (h : SSet.mapπ₀ χ c = SSet.π₀.mk v) :
    ∃ q, SSet.π₀.mk q = c ∧ χ.app (op ⦋0⦌) q = v := by
  let w := (componentsSubcomplex Q {c}).ι
  have : Fibration w := Canon.fibration_componentsSubcomplex_ι Q _
  obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective c
  let q' := SSet.yonedaEquiv (componentsLift {SSet.π₀.mk q} (SSet.const (X := Δ[0]) q)
    fun z ↦ by simp [SSet.const_app])
  have hq : w.app (op ⦋0⦌) q' = q := by
    rw [← SSet.yonedaEquiv_comp, Canon.componentsLift_ι, SSet.yonedaEquiv_const]
  obtain ⟨r, hr⟩ := TangleGeneral.Values.exists_app_eq_of_π₀_mk_eq (w ≫ χ) q' v
    (by rw [NatTrans.comp_app_apply, hq, ← SSet.mapπ₀_mk, h])
  exact ⟨w.app _ r, Set.mem_singleton_iff.1 (Canon.π₀_mk_mem_of_componentsSubcomplex _ r),
    (NatTrans.comp_app_apply w χ _ r).symm.trans hr⟩

/-- The value at a parameter, on vertices. -/
theorem lift_const_app (t : T _⦋0⦌) (val : T ⊗ X ⟶ C) (x : X _⦋0⦌) :
    (lift (SSet.const t) (𝟙 X) ≫ val).app (op ⦋0⦌) x = val.app (op ⦋0⦌) (t, x) := by
  rw [NatTrans.comp_app_apply]
  refine congrArg _ (Prod.ext ?_ rfl)
  change T.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op t = t
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from by ext i; fin_cases i; rfl,
    op_id, Functor.map_id_apply]

variable {J : Type} [SmallCategory J] {Z V : J ⥤ SSet.{0}} {f : S ⟶ T} {π : C ⟶ T}
  {val : T ⊗ X ⟶ C} (hval : val ≫ π = fst T X) {γ : mapSpace V Z ⟶ X}
  {e : S ⊗ mapSpace V Z ⟶ pullback f π} (he₁ : e ≫ pullback.fst f π = fst S (mapSpace V Z))
  (he₂ : e ≫ pullback.snd f π = (f ⊗ₘ γ) ≫ val) [Fibration f] [SSet.KanComplex C]
  (E : Set (SSet.π₀ (pullback f π : SSet.{0})))

include he₂ in
omit [Fibration f] [SSet.KanComplex C] in
/-- A configuration over `S`, read over `T`, on vertices. -/
theorem snd_app_configuration (s : S _⦋0⦌) (y : (mapSpace V Z) _⦋0⦌) :
    (pullback.snd f π).app (op ⦋0⦌) (e.app (op ⦋0⦌) (s, y)) =
      val.app (op ⦋0⦌) (f.app _ s, γ.app _ y) :=
  let z : (S ⊗ mapSpace V Z : SSet.{0}) _⦋0⦌ := (s, y)
  (NatTrans.comp_app_apply e (pullback.snd f π) _ z).symm.trans
    ((ConcreteCategory.congr_hom (NatTrans.congr_app he₂ (op ⦋0⦌)) z).trans rfl)

include hval he₁ he₂

/-- **Configurations over the maxima, read over the minima**: a map has all its configurations
over `S` in `E` exactly when all its configurations over `T` are in the components below `E`. -/
theorem sectionsThrough_eq_preimage :
    sectionsThrough e E = SSet.mapπ₀ γ ⁻¹' ⋂ t : T _⦋0⦌,
      SSet.mapπ₀ (lift (SSet.const t) (𝟙 X) ≫ val) ⁻¹' classesBelow (pullback.snd f π) E := by
  have := Canon.fibration_pullback_snd f π
  ext y
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
  simp only [sectionsThrough, Set.mem_iInter, Set.mem_preimage, SSet.mapπ₀_mk, lift_const_app]
  refine ⟨fun hy t ↦ ?_, fun hy s ↦ preimage_classesBelow_subset (pullback.snd f π) E ?_⟩
  · rintro ⟨c, hc, hct⟩
    obtain ⟨q, rfl, hq⟩ := exists_mk_eq_and_app_eq _ c hct
    let s := (pullback.fst f π).app (op ⦋0⦌) q
    have hs : f.app _ s = t := by
      rw [← NatTrans.comp_app_apply, pullback.condition, NatTrans.comp_app_apply, hq]
      exact (NatTrans.comp_app_apply val π _ _).symm.trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app hval (op ⦋0⦌))
          (show (T ⊗ X : SSet.{0}) _⦋0⦌ from (t, γ.app _ y))).trans rfl)
    have heq : SSet.const (X := Δ[0]) (e.app (op ⦋0⦌) (s, y)) = SSet.const q := by
      refine pullback.hom_ext ?_ ?_ <;> rw [SSet.const_comp, SSet.const_comp]
      · refine congrArg SSet.const ?_
        exact (NatTrans.comp_app_apply e (pullback.fst f π) _ _).symm.trans
          ((ConcreteCategory.congr_hom (NatTrans.congr_app he₁ (op ⦋0⦌))
            (show (S ⊗ mapSpace V Z : SSet.{0}) _⦋0⦌ from (s, y))).trans rfl)
      · rw [snd_app_configuration he₂, hs, hq]
    refine hc ?_
    have := congrArg SSet.yonedaEquiv heq
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at this
    exact this ▸ hy s
  · rw [Set.mem_preimage, SSet.mapπ₀_mk, snd_app_configuration he₂]
    exact hy (f.app _ s)

/-- Configurations in `E` are configurations over the components below `E`. -/
theorem sectionsThrough_preimage_classesBelow :
    sectionsThrough e (SSet.mapπ₀ (pullback.snd f π) ⁻¹' classesBelow (pullback.snd f π) E) =
      sectionsThrough e E := by
  refine subset_antisymm (Set.iInter_mono fun _ ↦
    Set.preimage_mono (preimage_classesBelow_subset _ E))
    fun y hy ↦ Set.mem_iInter.2 fun s ↦ ?_
  rw [sectionsThrough_eq_preimage hval he₁ he₂] at hy
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
  have h := Set.mem_iInter.1 hy (f.app _ s)
  simp only [Set.mem_preimage, SSet.mapπ₀_mk, lift_const_app] at h ⊢
  rw [snd_app_configuration he₂]
  exact h

end TangleGeneral.DimensionOne
