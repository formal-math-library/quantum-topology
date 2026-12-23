import Canon.PrTensor.Presentation.Proofs.Model4.Small.CodeEquivalence
import Canon.Lemmas.BraidedDualizability.UnitProduct
import Canon.BraidedDualizability.Base.Proofs.Product
import Canon.PrTensor.SubBrTens

/-!
# A small set of objects of BrFus

Objects of BrFus with one code are braided equivalent, so one of them is a product of the other
with the category of vector spaces. As the codes form a small type, a small set of objects meets
every class.

## Main results

* `BraidedDualizability.BrTensModel.Small.nonempty_product_vect_of_equivalence`
* `BraidedDualizability.BrTensModel.Small.exists_small_objects`
-/

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe u

namespace BraidedDualizability.BrTensModel.Small

variable {k : Type u} [Field k]

open PrTensor

/-- A braided tensor category equivalent to `X` is a product of `X` with vector spaces. -/
theorem nonempty_product_vect_of_equivalence (X Y : BrTensCat k) (Φ : X.carrier ⥤ Y.carrier)
    [Φ.Braided] [Φ.IsEquivalence] (hΦ : IsCocontinuousLinear k Φ) :
    Nonempty (BrTensCat.Product X (BrTensCat.vect k) Y) := by
  obtain ⟨U, -⟩ := exists_brRightUnitProduct X
  have := Y.isPrTensor.locallyPresentable
  have := hΦ.1
  have := hΦ.2.1
  have : Φ.asEquivalence.functor.Additive := hΦ.1
  have : Φ.asEquivalence.functor.Linear k := hΦ.2.1
  refine ⟨{
    functor := U.functor ⋙ Φ
    isProdBraided := fun p p' q q' => ?_
    isDeligneKellyProduct :=
      (PrTensorLemmas.isDeligneKellyProduct_comp_equivalence k U.isDeligneKellyProduct
        Φ.asEquivalence).of_iso
          (NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _))) }⟩
  simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_obj, Functor.comp_map, Category.assoc]
  rw [← Φ.map_comp, U.isProdBraided p p' q q', Φ.map_comp, Functor.LaxBraided.braided_assoc]

/-- A small set of objects of `BrFus` has, for every object, a member that is its product with
vector spaces. -/
theorem exists_small_objects (S : SubBrTens k) (hS : S.IsBrFus) :
    ∃ R : Set S.Obj, Small.{u} R ∧
      ∀ X : S.Obj, ∃ Y ∈ R, Nonempty (BrTensCat.Product X.1 (BrTensCat.vect k) Y.1) := by
  classical
  let P (c : BrMonCode k) (X : S.Obj) : Prop := ∃ (j : c.Obj ⥤ X.1.carrier) (_ : j.Braided),
    j.Additive ∧ j.Linear k ∧ IsCompactDense j
  have hP (X : S.Obj) : ∃ c, P c X := by
    obtain ⟨c, j, hj, h⟩ := exists_brMonCode X.1 ((hS.2.1 X.1).1 X.2).1.2.1
    exact ⟨c, j, hj, h⟩
  let T := {c : BrMonCode k // ∃ X, P c X}
  refine ⟨Set.range fun c : T => c.2.choose, small_range _, fun X => ?_⟩
  obtain ⟨c, hc⟩ := hP X
  have hc' : ∃ Y, P c Y := ⟨X, hc⟩
  refine ⟨hc'.choose, ⟨⟨c, hc'⟩, rfl⟩, ?_⟩
  obtain ⟨j, _, _, _, hj⟩ := hc
  obtain ⟨i, _, _, _, hi⟩ := hc'.choose_spec
  obtain ⟨Φ, _, -, _, hΦ, -⟩ := exists_braided_equivalence X.1 hc'.choose.1 j i hj hi
  exact nonempty_product_vect_of_equivalence X.1 hc'.choose.1 Φ hΦ

end BraidedDualizability.BrTensModel.Small
