/-
The central algebra of two central functors whose images centralize each other.
-/
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.PrTensor.Central

/-!
# Central algebras from two central functors

For braided tensor categories `A` and `B`, an `A`–`B`-central algebra is a tensor category `T` with
a braided functor from `A ⊠ Bᵇᵒᵖ` to its Drinfeld centre. Such a functor is the same as a braided
functor `L` out of `A` and a braided functor `R` out of `Bᵇᵒᵖ` with images that centralize each
other: the pair `L`, `R` gives `a ⊠ b ↦ L a ⊗ R b`.

## Main definitions

* `Published2.CentralPair.centralAlg`: the central algebra of the two functors.
-/

universe u

namespace Published2.CentralPair

open CategoryTheory MonoidalCategory PrTensor

variable {k : Type u} [Field k] {A B : BrTensCat k}

/-- The functor `(a, b) ↦ L a ⊗ R b` is cocontinuous and linear in each variable when `L` and `R`
are cocontinuous and linear. -/
private theorem isCocontinuousBilinear (T : TensCat k) {L : A.carrier ⥤ Center T.carrier}
    {R : B.bop.carrier ⥤ Center T.carrier}
    (hL : IsCocontinuousLinear k (L ⋙ Center.forget T.carrier))
    (hR : IsCocontinuousLinear k (R ⋙ Center.forget T.carrier)) :
    IsCocontinuousBilinear k (Functor.curry.obj
      ((L.prod R ⋙ tensor (Center T.carrier)) ⋙ Center.forget T.carrier)) := by
  obtain ⟨h₁, h₂⟩ := T.isPrTensor.isCocontinuousBilinear_curriedTensor
  refine ⟨fun a => PrTensorLemmas.isCocontinuousLinear_of_iso k ?_ (hR.comp k (h₁ (L.obj a).1)),
    fun b => PrTensorLemmas.isCocontinuousLinear_of_iso k ?_ (hL.comp k (h₂ (R.obj b).1))⟩
  · refine NatIso.ofComponents (fun _ => Iso.refl _) fun {b b'} g => ?_
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change (L.obj a).1 ◁ (R.map g).f = ((L.map (𝟙 a)).f ⊗ₘ (R.map g).f)
    rw [L.map_id, Center.id_f, id_tensorHom]
  · refine NatIso.ofComponents (fun _ => Iso.refl _) fun {a a'} f => ?_
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change (L.map f).f ▷ (R.obj b).1 = ((L.map f).f ⊗ₘ (R.map (𝟙 b)).f)
    rw [R.map_id, Center.id_f, tensorHom_id]

/-- The `A`–`B`-central algebra given by a tensor category `T` and two braided functors to the
Drinfeld centre of `T`, one `L` from `A` and one `R` from the braiding reverse of `B`, such that
every `L a` centralizes every `R b`. Its central functor sends `a ⊠ b` to `L a ⊗ R b`.

See more: dmno-witt-group-non p.7
See more: brochier-jordan-snyder-dualizability p.34 -/
@[reducible]
noncomputable def centralAlg (T : TensCat k) (L : A.carrier ⥤ Center T.carrier)
    (R : B.bop.carrier ⥤ Center T.carrier) [L.Braided] [R.Braided]
    (hL : IsCocontinuousLinear k (L ⋙ Center.forget T.carrier))
    (hR : IsCocontinuousLinear k (R ⋙ Center.forget T.carrier))
    (h : ∀ a b, TensorCat.Centralize (L.obj a) (R.obj b)) : CentralAlg A B where
  toTensCat := T
  functor := L.prod R ⋙ tensor (Center T.carrier)
  isProdBraided := TensorCat.isProdBraided_prod_comp_tensor L R h
  isCocontinuousBilinear := isCocontinuousBilinear T hL hR

end Published2.CentralPair
