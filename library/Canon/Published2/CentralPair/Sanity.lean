/-
Tests for the central algebra of two central functors.
-/
import Canon.Lemmas.PrTensor.CompositeUnit
import Canon.Lemmas.PrTensor.ProdSectMonoidal
import Canon.Lemmas.PrTensor.RepBrTensCat
import Canon.Lemmas.PrTensor.TwistedRep
import Canon.PrTensor.RegularAlgebra
import Canon.Published2.CentralPair

/-!
# Tests for `Published2.CentralPair`

* The central functor restricts to the two given functors, and its half-braiding is composed of
  theirs.
* The regular central algebra of a braided tensor category comes from the two functors given by its
  braiding.
* Every central algebra comes from two such functors.
* The images have to centralize each other: the functor given by a braiding cannot be taken on both
  sides when the braiding is not symmetric.
-/

namespace Published2.CentralPair.Test

universe u

open CategoryTheory MonoidalCategory PrTensor
open scoped TensorProduct

attribute [local instance] sectLMonoidal sectRMonoidal

variable {k : Type u} [Field k] {A B : BrTensCat k}

section Pair

variable (T : TensCat k) (L : A.carrier ⥤ Center T.carrier) (R : B.bop.carrier ⥤ Center T.carrier)
  [L.Braided] [R.Braided] (hL : IsCocontinuousLinear k (L ⋙ Center.forget T.carrier))
  (hR : IsCocontinuousLinear k (R ⋙ Center.forget T.carrier))
  (h : ∀ a b, TensorCat.Centralize (L.obj a) (R.obj b))

/-- On the first factor the central functor is the first of the two functors. -/
theorem exists_left_iso :
    ∃ e : (centralAlg T L R hL hR h).left ≅ L, NatTrans.IsMonoidal e.hom :=
  ⟨PrTensorLemmas.sectLCompProdCompTensorIso L R,
    PrTensorLemmas.isMonoidal_sectLCompProdCompTensorIso L R rfl fun _ _ => rfl⟩

/-- On the second factor the central functor is the second of the two functors. -/
theorem exists_right_iso :
    ∃ e : (centralAlg T L R hL hR h).right ≅ R, NatTrans.IsMonoidal e.hom :=
  ⟨PrTensorLemmas.sectRCompProdCompTensorIso L R,
    PrTensorLemmas.isMonoidal_sectRCompProdCompTensorIso L R rfl fun _ _ => rfl⟩

/-- The central functor sends a pair to the tensor product, and the half-braiding of `a ⊠ b` with an
object is that of `b` followed by that of `a`. -/
theorem halfBraiding (a : A.carrier) (b : B.bop.carrier) (x : T.carrier) :
    (((centralAlg T L R hL hR h).functor.obj (a, b)).2.β x).hom =
      (α_ (L.obj a).1 (R.obj b).1 x).hom ≫ (L.obj a).1 ◁ ((R.obj b).2.β x).hom ≫
        (α_ (L.obj a).1 x (R.obj b).1).inv ≫ ((L.obj a).2.β x).hom ▷ (R.obj b).1 ≫
          (α_ x (L.obj a).1 (R.obj b).1).hom :=
  rfl

end Pair

/-- A braided tensor category as a central algebra over itself on both sides, given by its braiding
and the inverse of its braiding. -/
noncomputable def ofBraiding (A : BrTensCat k) : CentralAlg A A :=
  @centralAlg k _ A A A.toTensCat (Center.ofBraided A.carrier) (Center.ofBraided A.bop.carrier)
    (PrTensorLemmas.ofBraidedBraided A.carrier) (PrTensorLemmas.ofBraidedBraided A.bop.carrier)
    (isCocontinuousLinear_id k) (isCocontinuousLinear_id k)
    (PrTensorLemmas.centralize_ofBraided_ofBraided_reverse A.carrier)

/-- It is the regular central algebra. -/
theorem ofBraiding_eq_regular (A : BrTensCat k) : ofBraiding A = CentralAlg.regular A :=
  rfl

/-- Its central functor sends two endomorphisms of a vector space to their tensor product. -/
theorem ofBraiding_map (V : ModuleCat.{u} k) (f g : V ⟶ V) (v w : V) :
    ModuleCat.Hom.hom (A := V ⊗ V) (B := V ⊗ V)
        ((ofBraiding (BrTensCat.vect k)).functor.map (Prod.mkHom f g)).f (v ⊗ₜ[k] w) =
      f.hom v ⊗ₜ[k] g.hom w :=
  rfl

/-- Over a field in which `2` is invertible there is a braided tensor category for which the functor
given by the braiding cannot be taken on both sides: its image does not centralize itself. -/
theorem exists_not_centralize_ofBraided [NeZero (2 : k)] :
    ∃ A : BrTensCat k, ¬ ∀ a b : A.carrier, TensorCat.Centralize
      ((Center.ofBraided A.carrier).obj a) ((Center.ofBraided A.carrier).obj b) :=
  ⟨PrTensorLemmas.kleinBrTensCat k, fun h => PrTensorLemmas.kleinBraiding_not_symmetric k
    (@PrTensorLemmas.centralize_of_centralize_ofBraided _ _ _ (PrTensorLemmas.kleinBraiding k) _ _
      (h _ _))⟩

/-- Every central algebra is given by the restrictions of its central functor to the two factors. -/
theorem exists_centralAlg_iso (C : CentralAlg A B) :
    ∃ (_ : C.left.Braided) (_ : C.right.Braided) (hL : _) (hR : _) (h : _)
      (e : (centralAlg C.toTensCat C.left C.right hL hR h).functor ≅ C.functor),
      NatTrans.IsMonoidal e.hom := by
  refine ⟨⟨fun a a' => ?_⟩, ⟨fun b b' => ?_⟩, ?_, C.isCocontinuousLinear_right_forget,
    fun a b => PrTensorLemmas.centralize_sectL_sectR C.isProdBraided a b,
    PrTensorLemmas.prodSectIso C.functor, ?_⟩
  · exact PrTensorLemmas.braided_sectL C.isProdBraided a a'
  · exact PrTensorLemmas.braided_sectR C.isProdBraided b b'
  · exact PrTensorLemmas.isCocontinuousLinear_of_iso k
      (NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
        (Category.comp_id _).trans (Category.id_comp _).symm)
      (C.isCocontinuousBilinear.2 (𝟙_ B.carrier))
  · exact PrTensorLemmas.isMonoidal_prodSectIso C.functor rfl (fun _ _ => rfl) rfl
      (fun _ _ => rfl) C.isProdBraided

end Published2.CentralPair.Test
