import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.TestCategories
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Codes of locally presentable linear categories

A locally presentable category has no more isomorphism classes of objects than there are small
ordinals: each of its objects is a coequalizer of two morphisms between coproducts of objects of
one small family. A code is a locally presentable linear category whose objects are the small
ordinals; every locally presentable linear category is equivalent to the category of a code, and
the codes form a type in the universe of these categories.

## Main definitions

* `BraidedDualizability.TensModel.PrCode`: a code, with `PrCode.Obj` its category.

## Main results

* `BraidedDualizability.TensModel.exists_covering_codeObject`: the small ordinals cover the objects
  of a locally presentable category up to isomorphism.
* `BraidedDualizability.TensModel.PrCode.exists_equivalence`: every locally presentable linear
  category has a code.
-/

noncomputable section

open CategoryTheory Limits Cardinal
open Canon

universe u

namespace BraidedDualizability.TensModel

/-- The objects shared by all codes. -/
def CodeObject : Type (u + 1) := Ordinal.{u}

private theorem mk_small_le (T : Type (u + 1)) [Small.{u} T] : mk T ≤ mk CodeObject.{u} := by
  have h := (lift_lt_univ (mk (Shrink.{u} T))).le
  rw [← mk_uLift] at h
  change _ ≤ (mk Ordinal.{u})
  rw [mk_ordinal]
  exact (mk_congr (Equiv.ulift.trans (equivShrink.{u} T).symm)).symm.trans_le h

private theorem aleph0_le_mk_codeObject : ℵ₀ ≤ mk CodeObject.{u} := by
  change _ ≤ (mk Ordinal.{u})
  rw [mk_ordinal]
  exact (lift_lt_univ ℵ₀).le.trans' (by simp)

/-- A sum over few indices of small types has few elements. -/
private theorem mk_sigma_le {ι : Type (u + 1)} (hι : (mk ι) ≤ mk CodeObject.{u})
    (T : ι → Type (u + 1)) [∀ i, Small.{u} (T i)] : (mk (Σ i, T i)) ≤ mk CodeObject.{u} := by
  calc (mk (Σ i, T i)) = sum fun i ↦ (mk (T i)) := mk_sigma _
    _ ≤ sum fun _ : ι ↦ mk CodeObject.{u} := sum_le_sum _ _ fun i ↦ mk_small_le (T i)
    _ = (mk ι) * mk CodeObject.{u} := by simp
    _ ≤ mk CodeObject.{u} := (mul_le_mul_left hι _).trans (mul_eq_self aleph0_le_mk_codeObject).le

/-- Every object of a locally presentable category is isomorphic to a value of one function on
the small ordinals. -/
theorem exists_covering_codeObject (C : Type (u + 1)) [Category.{u} C]
    [IsLocallyPresentable.{u} C] :
    ∃ f : CodeObject.{u} → C, ∀ X : C, ∃ a, Nonempty (f a ≅ X) := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{u} C
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_generator C κ
  let e := equivSmallModel.{u} P.FullSubcategory
  let Q := SmallModel.{u} P.FullSubcategory
  let g : Q → C := fun q ↦ (e.inverse.obj q).obj
  let sums : (Σ a : Cardinal.{u}, a.out → Q) → C := fun s ↦ ∐ fun x ↦ g (s.2 x)
  have hsums : ∀ {J : Type u} (F : J → C), (∀ j, P (F j)) →
      ∃ s, Nonempty (sums s ≅ ∐ F) := fun {J} F hF ↦
    let r : ((mk J)).out ≃ J := outMkEquiv
    ⟨⟨(mk J), fun x ↦ e.functor.obj ⟨F (r x), hF _⟩⟩,
      ⟨Sigma.whiskerEquiv r fun x ↦
        P.ι.mapIso (e.unitIso.app ⟨F (r x), hF _⟩)⟩⟩
  let ι := Σ s : (Σ a : Cardinal.{u}, a.out → Q) × (Σ a : Cardinal.{u}, a.out → Q),
    (sums s.1 ⟶ sums s.2) × (sums s.1 ⟶ sums s.2)
  let φ : ι → C := fun i ↦ coequalizer i.2.1 i.2.2
  have hle : (mk ι) ≤ mk CodeObject.{u} := by
    have hc : (mk Cardinal.{u}) ≤ mk CodeObject.{u} := by
      change _ ≤ (mk Ordinal.{u})
      rw [mk_ordinal, mk_cardinal]
    have hs : (mk (Σ a : Cardinal.{u}, a.out → Q)) ≤ mk CodeObject.{u} := by
      refine le_trans (le_of_eq (mk_congr (Equiv.sigmaCongrRight fun a ↦
        (Equiv.ulift.{u + 1}).symm))) (mk_sigma_le hc fun a ↦ ULift.{u + 1} (a.out → Q))
    refine le_trans (le_of_eq (mk_congr
        (Equiv.sigmaCongrRight fun (s : (Σ a : Cardinal.{u}, a.out → Q) ×
        (Σ a : Cardinal.{u}, a.out → Q)) ↦
      (Equiv.ulift.{u + 1}).symm))) (mk_sigma_le ?_ fun
          (s : (Σ a : Cardinal.{u}, a.out → Q) × (Σ a : Cardinal.{u}, a.out → Q)) ↦
        ULift.{u + 1} ((sums s.1 ⟶ sums s.2) × (sums s.1 ⟶ sums s.2)))
    rw [mk_prod, lift_id]
    exact (mul_le_mul' hs hs).trans (mul_eq_self aleph0_le_mk_codeObject).le
  obtain ⟨j⟩ := hle
  have : Nonempty ι := let s : Σ a : Cardinal.{u}, a.out → Q :=
      ⟨(mk PEmpty), fun x ↦ (outMkEquiv x).elim⟩
    ⟨⟨(s, s), 𝟙 _, 𝟙 _⟩⟩
  refine ⟨φ ∘ Function.invFun j, fun X ↦ ?_⟩
  suffices ∃ i, Nonempty (φ i ≅ X) by
    obtain ⟨i, hi⟩ := this
    exact ⟨j i, by rwa [Function.comp_apply, Function.leftInverse_invFun j.injective i]⟩
  obtain ⟨J, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape X
  let c := colimitCoconeOfCoequalizerAndCoproduct p.diag
  have hX : Nonempty (c.cocone.pt ≅ X) := ⟨c.isColimit.coconePointUniqueUpToIso p.isColimit⟩
  obtain ⟨w⟩ := hX
  obtain ⟨s₁, ⟨i₁⟩⟩ := hsums (fun f : Σ q : J × J, q.1 ⟶ q.2 ↦ p.diag.obj f.1.1)
    fun _ ↦ p.prop_diag_obj _
  obtain ⟨s₂, ⟨i₂⟩⟩ := hsums p.diag.obj fun _ ↦ p.prop_diag_obj _
  let a : _ ⟶ ∐ p.diag.obj := Sigma.desc fun f : Σ q : J × J, q.1 ⟶ q.2 ↦
    p.diag.map f.2 ≫ Sigma.ι p.diag.obj f.1.2
  let b : _ ⟶ ∐ p.diag.obj := Sigma.desc fun f : Σ q : J × J, q.1 ⟶ q.2 ↦
    Sigma.ι p.diag.obj f.1.1
  refine ⟨⟨(s₁, s₂), i₁.hom ≫ a ≫ i₂.inv, i₁.hom ≫ b ≫ i₂.inv⟩, ⟨?_ ≪≫ w⟩⟩
  exact HasColimit.isoOfNatIso (parallelPair.ext i₁ i₂ (by simp [a]) (by simp [b]))

/-- A locally presentable `k`-linear category on the objects shared by all codes. -/
structure PrCode (k : Type u) [Field k] : Type (u + 1) where
  /-- The category of a code. -/
  category : Category.{u} CodeObject.{u}
  /-- The sums of parallel morphisms. -/
  preadditive : letI := category; Preadditive CodeObject.{u}
  /-- The multiples of morphisms. -/
  linear : letI := category; letI := preadditive; Linear k CodeObject.{u}
  /-- The category of a code is locally presentable. -/
  isLocallyPresentable : letI := category; IsLocallyPresentable.{u} CodeObject.{u}

namespace PrCode

variable {k : Type u} [Field k]

/-- The objects of the category of a code. -/
def Obj (_ : PrCode k) : Type (u + 1) := CodeObject.{u}

variable (A : PrCode k)

instance : Category.{u} A.Obj := A.category

instance : Preadditive A.Obj := A.preadditive

instance : Linear k A.Obj := A.linear

instance : IsLocallyPresentable.{u} A.Obj := A.isLocallyPresentable

instance : HasColimitsOfSize.{u, u} A.Obj := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{u} A.Obj
  infer_instance

variable (k) in
/-- Every locally presentable linear category is equivalent to the category of a code, by a
cocontinuous linear functor. -/
theorem exists_equivalence (C : Type (u + 1)) [Category.{u} C] [Preadditive C] [Linear k C]
    [IsLocallyPresentable.{u} C] :
    ∃ (A : PrCode k) (e : A.Obj ≌ C), IsCocontinuousLinear k e.functor := by
  obtain ⟨f, hf⟩ := exists_covering_codeObject C
  let F := inducedFunctor (C := CodeObject.{u}) f
  have : F.EssSurj := ⟨hf⟩
  have : F.IsEquivalence := { }
  let A : PrCode k :=
    { category := inferInstanceAs (Category.{u} (InducedCategory C f))
      preadditive := inferInstanceAs (Preadditive (InducedCategory C f))
      linear := inferInstanceAs (Linear k (InducedCategory C f))
      isLocallyPresentable := F.asEquivalence.symm.isLocallyPresentable }
  have : F.Additive := inferInstanceAs (inducedFunctor f).Additive
  have : F.Linear k := inferInstanceAs ((inducedFunctor f).Linear k)
  exact ⟨A, F.asEquivalence, ⟨‹_›, ‹_›, F.asEquivalence.toAdjunction.leftAdjoint_preservesColimits⟩⟩

end PrCode

end BraidedDualizability.TensModel
