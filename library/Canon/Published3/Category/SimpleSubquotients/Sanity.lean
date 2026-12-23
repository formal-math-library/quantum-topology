import Canon.Published3.Category.SimpleSubquotients
import Canon.Lemmas.Links3.Category.SimpleAbelianGroup
import Canon.Lemmas.TensorCat.SimpleClass
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Tests of the objects with given simple subquotients

The class of objects is closed under subobjects, quotients and extensions, and a simple object
belongs to it if and only if its class is in the given set. Abelian groups: the cyclic group of
order four has the only simple subquotient `ℤ/2`, and the group of integers, which has no simple
subgroup, has the simple subquotient `ℤ/p` for every prime `p`.
-/

namespace Published3.SimpleSubquotientsSanity

universe v u

open CategoryTheory CategoryTheory.Limits TensorCat
open scoped ZeroObject

/-! ### General properties -/

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] (S : Set (SimpleClass C))

/-- A simple object belongs to the subcategory if and only if its class is in `S`. -/
theorem simpleSubquotientsIn_iff_of_simple (X : C) [Simple X] :
    simpleSubquotientsIn S X ↔ SimpleClass.mk X ∈ S := by
  constructor
  · exact fun h => h X X (𝟙 X) (𝟙 X) inferInstance inferInstance
  · intro h B Z _ i p hi hp
    have hp0 : p ≠ 0 := fun h0 => id_nonzero Z ((cancel_epi p).1 (by rw [h0, zero_comp, zero_comp]))
    have hi0 : i ≠ 0 := fun h0 => hp0 ((cancel_epi (𝟙 B)).1 (by
      rw [(cancel_mono i).1 (show 𝟙 B ≫ i = 0 ≫ i by rw [h0, comp_zero, zero_comp]), zero_comp,
        zero_comp]))
    have : IsIso i := isIso_of_mono_of_nonzero hi0
    have : Simple B := Simple.of_iso (asIso i)
    have : IsIso p := isIso_of_hom_simple hp0
    rwa [(SimpleClass.mk_eq_mk_iff Z X).2 ⟨(asIso p).symm ≪≫ asIso i⟩]

/-- A zero object has no simple subquotient. -/
theorem simpleSubquotientsIn_of_isZero {X : C} (hX : IsZero X) : simpleSubquotientsIn S X := by
  intro B Z _ i p hi hp
  have hB : 𝟙 B = 0 := (cancel_mono i).1 (hX.eq_of_tgt _ _)
  refine absurd ((cancel_epi p).1 ?_) (id_nonzero Z)
  rw [← Category.id_comp p, hB, zero_comp, zero_comp, zero_comp]

/-- The subcategory is closed under subobjects, quotients and extensions. -/
theorem isSerreClass_simpleSubquotientsIn : (simpleSubquotientsIn S).IsSerreClass where
  exists_zero := ⟨0, isZero_zero C, simpleSubquotientsIn_of_isZero S (isZero_zero C)⟩
  prop_of_mono {X Y} f _ hY B Z _ i p hi hp :=
    hY B Z (i ≫ f) p (mono_comp i f) hp
  prop_of_epi {X Y} f _ hX B Z _ i p hi hp :=
    hX (pullback f i) Z (pullback.fst f i) (pullback.snd f i ≫ p) inferInstance (epi_comp _ _)
  prop_X₂_of_shortExact {T} hT h₁ h₃ B Z _ i p hi hp := by
    have := hT.mono_f
    have hk : (kernel.ι (i ≫ T.g) ≫ i) ≫ T.g = 0 := by
      rw [Category.assoc, kernel.condition]
    by_cases h0 : kernel.ι (i ≫ T.g) ≫ p = 0
    · refine h₃ (Abelian.coimage (i ≫ T.g)) Z (Abelian.factorThruCoimage (i ≫ T.g))
        (cokernel.desc _ p h0) inferInstance ?_
      exact epi_of_epi_fac (cokernel.π_desc _ p h0)
    · have h : hT.exact.lift _ hk ≫ T.f = kernel.ι (i ≫ T.g) ≫ i := hT.exact.lift_f _ hk
      exact h₁ _ Z (hT.exact.lift _ hk) (kernel.ι (i ≫ T.g) ≫ p) (mono_of_mono_fac h)
        (epi_of_nonzero_to_simple h0)

end Abelian

/-! ### Abelian groups -/

section Groups

/-- The cyclic group of order `4` has the only simple subquotient `ℤ/2`. -/
theorem simpleSubquotientsIn_zmod_four :
    simpleSubquotientsIn {SimpleClass.mk (ModuleCat.of ℤ (ZMod 2))} (ModuleCat.of ℤ (ZMod 4)) := by
  have := isSerreClass_simpleSubquotientsIn {SimpleClass.mk (ModuleCat.of ℤ (ZMod 2))}
  let f : ZMod 2 →+ ZMod 4 := AddMonoidHom.mk' (fun a => 2 * (a.val : ZMod 4)) (by decide)
  let g : ZMod 4 →+ ZMod 2 := AddMonoidHom.mk' (fun a => (a.val : ZMod 2)) (by decide)
  let T := ShortComplex.moduleCatMk f.toIntLinearMap g.toIntLinearMap
    (LinearMap.ext (by decide))
  have hT : T.ShortExact :=
    { exact := T.moduleCat_exact_iff.2 (show ∀ x : ZMod 4, (x.val : ZMod 2) = 0 →
        ∃ y : ZMod 2, 2 * (y.val : ZMod 4) = x by decide)
      mono_f := (ModuleCat.mono_iff_injective _).2
        (show Function.Injective fun a : ZMod 2 => 2 * (a.val : ZMod 4) by decide)
      epi_g := (ModuleCat.epi_iff_surjective _).2
        (show Function.Surjective fun a : ZMod 4 => (a.val : ZMod 2) by decide) }
  have h := (simpleSubquotientsIn_iff_of_simple {SimpleClass.mk (ModuleCat.of ℤ (ZMod 2))}
    (ModuleCat.of ℤ (ZMod 2))).2 rfl
  exact ObjectProperty.prop_X₂_of_shortExact _ hT h h

/-- The group of integers has the simple subquotient `ℤ/p` for every prime number `p`. -/
theorem mk_zmod_mem {S : Set (SimpleClass (ModuleCat.{0} ℤ))}
    (h : simpleSubquotientsIn S (ModuleCat.of ℤ ℤ)) (p : ℕ) [Fact p.Prime] :
    SimpleClass.mk (ModuleCat.of ℤ (ZMod p)) ∈ S :=
  h _ _ (𝟙 _) (ModuleCat.ofHom (Int.castAddHom (ZMod p)).toIntLinearMap) inferInstance
    ((ModuleCat.epi_iff_surjective _).2 ZMod.intCast_surjective)

/-- So it does not belong to the subcategory of the empty set, although it has no simple
subgroup. -/
theorem not_simpleSubquotientsIn_int :
    ¬ simpleSubquotientsIn (∅ : Set (SimpleClass (ModuleCat.{0} ℤ))) (ModuleCat.of ℤ ℤ) :=
  fun h => mk_zmod_mem h 2

end Groups

end Published3.SimpleSubquotientsSanity
