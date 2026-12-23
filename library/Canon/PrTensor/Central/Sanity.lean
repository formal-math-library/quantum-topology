/-
Tests for central algebras, regular central algebra structures and composites of central
algebras.
-/
import Canon.PrTensor.Central
import Canon.Lemmas.BraidedDualizability.ProductExtension.Pair
import Canon.Lemmas.BraidedDualizability.ProductSections
import Canon.Lemmas.FurtherNotions.KellyProduct.Relative
import Canon.Lemmas.PrTensor.CentralLeftAction
import Canon.Lemmas.PrTensor.CentralFunctor
import Canon.Lemmas.PrTensor.CompositeExistence
import Canon.Lemmas.PrTensor.CompositeUniqueness
import Canon.Lemmas.PrTensor.CompositeUnit
import Canon.Lemmas.PrTensor.ModuleOverBase
import Canon.Lemmas.PrTensor.ProdSectMonoidal
import Canon.Lemmas.PrTensor.RegularCentral
import Canon.Lemmas.PrTensor.ZeroCentral
import Canon.Lemmas.PrTensor.ZeroTensor
import Canon.Published5.CentralOpposite

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe u

namespace CentralAlg

section General

attribute [local instance] sectLMonoidal sectRMonoidal

variable {k : Type u} [Field k] {A B : BrTensCat k}

/-- The restriction `a ↦ F (a ⊠ 𝟙)` of the central functor of an `A`–`B`-central algebra is
a braided functor from `A` to the Drinfeld centre. -/
theorem left_braided (C : CentralAlg A B) (X X' : A.carrier) :
    μ C.left X X' ≫ C.left.map (β_ X X').hom =
      (β_ (C.left.obj X) (C.left.obj X')).hom ≫ μ C.left X' X := by
  have h := PrTensorLemmas.braided_sectL C.isProdBraided X X'
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
  exact h

/-- The restriction `b ↦ F (𝟙 ⊠ b)` of the central functor of an `A`–`B`-central algebra is
a braided functor from `B` with the reversed braiding to the Drinfeld centre: it carries the
inverse of the braiding of `Y'` with `Y` to the braiding of `F (𝟙 ⊠ Y)` with
`F (𝟙 ⊠ Y')`. -/
theorem right_braided (C : CentralAlg A B) (Y Y' : B.carrier) :
    μ C.right Y Y' ≫ C.right.map (β_ Y' Y).inv =
      (β_ (C.right.obj Y) (C.right.obj Y')).hom ≫ μ C.right Y' Y := by
  have h := PrTensorLemmas.braided_sectR C.isProdBraided Y Y'
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ]
  exact h

/-- In a central algebra the images of `A` and of `B` centralize each other in the Drinfeld
centre: the double braiding of `F (a ⊠ 𝟙)` and `F (𝟙 ⊠ b)` is an identity. -/
theorem centralize_left_right (C : CentralAlg A B) (a : A.carrier) (b : B.carrier) :
    TensorCat.Centralize (C.left.obj a) (C.right.obj b) :=
  PrTensorLemmas.centralize_sectL_sectR C.isProdBraided a b

/-- In a central algebra the half-braidings of `F (a ⊠ 𝟙)` and of `F (𝟙 ⊠ b)` with each
other are mutually inverse. -/
theorem halfBraiding_left_right (C : CentralAlg A B) (a : A.carrier) (b : B.carrier) :
    ((C.left.obj a).2.β (C.right.obj b).1).hom ≫ ((C.right.obj b).2.β (C.left.obj a).1).hom =
      𝟙 ((C.left.obj a).1 ⊗ (C.right.obj b).1) :=
  congrArg (fun f => f.f) (centralize_left_right C a b)

/-- The central functor of a central algebra is the tensor product of its two restrictions:
`F (a ⊠ 𝟙) ⊗ F (𝟙 ⊠ b) ≅ F (a ⊠ b)`, naturally in `a` and `b`. -/
theorem nonempty_prod_left_right_iso (C : CentralAlg A B) :
    Nonempty (C.left.prod C.right ⋙ tensor (Center C.carrier) ≅ C.functor) :=
  ⟨PrTensorLemmas.prodSectIso C.functor⟩

/-- The left action of `A` on a central algebra is `a ⊙ₗ c = F (a ⊠ 𝟙) ⊗ c`. -/
theorem leftAction_actionObj (C : CentralAlg A B) (a : A.carrier) (c : C.carrier) :
    letI := C.leftAction
    a ⊙ₗ c = (C.left.obj a).1 ⊗ c :=
  rfl

/-- The right action of `B` on a central algebra is `c ⊙ᵣ b = c ⊗ F (𝟙 ⊠ b)`. -/
theorem rightAction_actionObj (C : CentralAlg A B) (c : C.carrier) (b : B.carrier) :
    letI := C.rightAction
    c ⊙ᵣ b = c ⊗ (C.right.obj b).1 :=
  rfl

end General

section Failing

attribute [local instance] sectLMonoidal sectRMonoidal

variable {k : Type u} [Field k] {A B : BrTensCat k}

/-- The central functor of a central algebra is additive in the second variable: it
carries the pair of an identity and a zero morphism to zero. -/
theorem functor_map_zero_right (C : CentralAlg A B) (a : A.carrier) (b b' : B.carrier) :
    (C.functor.map (Prod.mkHom (𝟙 a) (0 : b ⟶ b'))).f = 0 := by
  obtain ⟨h₁, -, -⟩ := C.isCocontinuousBilinear.1 a
  exact ((Functor.curry.obj (C.functor ⋙ Center.forget C.carrier)).obj a).map_zero b b'

/-- The central functor of a central algebra is additive in the first variable: it
carries the pair of a zero morphism and an identity to zero. -/
theorem functor_map_zero_left (C : CentralAlg A B) (a a' : A.carrier) (b : B.carrier) :
    (C.functor.map (Prod.mkHom (0 : a ⟶ a') (𝟙 b))).f = 0 := by
  obtain ⟨h₁, -, -⟩ := C.isCocontinuousBilinear.2 b
  exact ((Functor.curry.obj (C.functor ⋙ Center.forget C.carrier)).flip.obj b).map_zero a a'

/-- The constant functor at the unit object of the Drinfeld centre is braided for the
braiding of `A` and the reversed braiding of `B`. -/
theorem isProdBraided_const_unit (A B : BrTensCat k) (C : TensCat k) :
    letI := PrTensorLemmas.constUnitMonoidalB (A.carrier × B.bop.carrier) (Center C.carrier)
    TensorCat.IsProdBraided
      ((Functor.const (A.carrier × B.bop.carrier)).obj (𝟙_ (Center C.carrier))) :=
  PrTensorLemmas.isProdBraided_const_unit _ _ _

/-- The constant functor at the unit object of the Drinfeld centre, which is monoidal and
braided, is not a central structure when the unit object is not zero: it is not linear in
each variable. -/
theorem not_isCocontinuousBilinear_const_unit (A B : BrTensCat k) (C : TensCat k)
    (h : 𝟙 (𝟙_ C.carrier) ≠ 0) :
    ¬ IsCocontinuousBilinear k (Functor.curry.obj
      ((Functor.const (A.carrier × B.bop.carrier)).obj (𝟙_ (Center C.carrier)) ⋙
        Center.forget C.carrier)) := by
  intro hT
  obtain ⟨h₁, -, -⟩ := hT.1 (𝟙_ A.carrier)
  exact h (@PrTensorLemmas.id_eq_zero_of_additive_const B.bop.carrier _ _ C.carrier _ _
    (𝟙_ C.carrier) (𝟙_ B.bop.carrier) h₁)

/-- If the functor `(a, b) ↦ (a, β_{a,-}) ⊗ (b, β_{b,-})`, with the braiding of `A` as
half-braiding on both factors, is braided for the braiding of `A` on the first factor and
the reversed braiding on the second, then the braiding of `A` is symmetric. So on a braided
tensor category that is not symmetric this functor is not a central structure: the
reversal on the second factor cannot be left out. -/
theorem symmetric_of_isProdBraided_ofBraided_prod_ofBraided (A : BrTensCat k)
    (h : TensorCat.IsProdBraided (C := A.carrier) (D := A.bop.carrier)
      ((Center.ofBraided A.carrier).prod (Center.ofBraided A.carrier) ⋙
        tensor (Center A.carrier)))
    (a b : A.carrier) : (β_ a b).hom ≫ (β_ b a).hom = 𝟙 (a ⊗ b) :=
  PrTensorLemmas.centralize_of_isProdBraided_ofBraided_prod_ofBraided A.carrier h a b

end Failing

section Regular

attribute [local instance] sectLMonoidal sectRMonoidal

variable {k : Type u} [Field k]

/-- Every braided tensor category has a regular central algebra structure. -/
theorem nonempty_regular (A : BrTensCat k) : Nonempty (Regular A) :=
  ⟨Regular.canonical A⟩

/-- The central functor of the canonical regular structure sends `(a, b)` to the object
`a ⊗ b`. -/
theorem Regular.canonical_functor_obj_fst (A : BrTensCat k) (a b : A.carrier) :
    ((Regular.canonical A).functor.obj (a, b)).1 = a ⊗ b :=
  rfl

/-- The half-braiding of `F (a ⊠ b) = a ⊗ b` with `x` in the canonical regular structure
moves `b` across `x` by the inverse of the braiding of `x` with `b` and then `a` across `x`
by the braiding of `a` with `x`. -/
theorem Regular.canonical_functor_obj_β (A : BrTensCat k) (a b x : A.carrier) :
    (((Regular.canonical A).functor.obj (a, b)).2.β x).hom =
      (α_ a b x).hom ≫ a ◁ (β_ x b).inv ≫ (α_ a x b).inv ≫ (β_ a x).hom ▷ b ≫
        (α_ x a b).hom :=
  rfl

/-- The underlying tensor category of the central algebra of a regular structure on `A` is
that of `A`. -/
theorem Regular.toCentralAlg_toTensCat {A : BrTensCat k} (R : Regular A) :
    R.toCentralAlg.toTensCat = A.toTensCat :=
  rfl

/-- The central functor of the central algebra of a regular structure is that of the
structure. -/
theorem Regular.toCentralAlg_functor {A : BrTensCat k} (R : Regular A) :
    R.toCentralAlg.functor = R.functor :=
  rfl

/-- A regular central algebra structure is unique: the central functors of two regular
structures on `A` are isomorphic, both being `(a, b) ↦ (a, β_{a,-}) ⊗ (b, β_{-,b}⁻¹)`. -/
theorem Regular.nonempty_functor_iso {A : BrTensCat k} (R R' : Regular A) :
    Nonempty (R.functor ≅ R'.functor) := by
  have h : ∀ S : Regular A, Nonempty (S.functor ≅
      (Center.ofBraided A.carrier).prod (Center.ofBraided A.bop.carrier) ⋙
        tensor (Center A.carrier)) := fun S =>
    letI := S.monoidal
    ⟨(PrTensorLemmas.prodSectIso S.functor).symm ≪≫
      Functor.isoWhiskerRight (NatIso.prod S.leftIso S.rightIso) (tensor (Center A.carrier))⟩
  obtain ⟨e⟩ := h R
  obtain ⟨e'⟩ := h R'
  exact ⟨e ≪≫ e'.symm⟩

end Regular

section RegularFunctors

attribute [local instance] sectLMonoidal sectRMonoidal

variable {k : Type u} [Field k] {A : BrTensCat k}

/-- In a regular structure the half-braiding of `F (a ⊠ 𝟙)` is the braiding of `a`,
conjugated by the isomorphism `F (a ⊠ 𝟙) ≅ a`. -/
theorem Regular.left_β (R : Regular A) (a d : A.carrier) :
    ((R.toCentralAlg.left.obj a).2.β d).hom =
      (R.leftFunctorIso.hom.app a ▷ d) ≫ (β_ a d).hom ≫ (d ◁ R.leftFunctorIso.inv.app a) :=
  PrTensorLemmas.halfBraiding_hom_eq_of_iso A.carrier (R.leftIso.app a) d

/-- In a regular structure the half-braiding of `F (𝟙 ⊠ a)` is the inverse of the braiding
of `A` with `a` on the right, conjugated by the isomorphism `F (𝟙 ⊠ a) ≅ a`. -/
theorem Regular.right_β (R : Regular A) (a d : A.carrier) :
    ((R.toCentralAlg.right.obj a).2.β d).hom =
      (R.rightFunctorIso.hom.app a ▷ d) ≫ (β_ d a).inv ≫
        (d ◁ R.rightFunctorIso.inv.app a) :=
  PrTensorLemmas.halfBraiding_hom_eq_of_iso A.carrier (R.rightIso.app a) d

end RegularFunctors

section RegularUnique

attribute [local instance] sectLMonoidal sectRMonoidal
attribute [local instance] Regular.monoidal

variable {k : Type u} [Field k] {A : BrTensCat k}

/-- In a regular structure the two isomorphisms of `F (𝟙 ⊠ 𝟙)` with the unit object, from the
restrictions to the first and to the second factor, are the same. -/
theorem Regular.leftIso_tensorUnit (R : Regular A) :
    (R.leftIso.hom.app (𝟙_ A.carrier)).f = (R.rightIso.hom.app (𝟙_ A.carrier)).f := by
  have hL : ε (Prod.sectL A.carrier (𝟙_ A.bop.carrier) ⋙ R.functor) = ε R.functor := by
    rw [comp_ε]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  have hR : ε (Prod.sectR (𝟙_ A.carrier) A.bop.carrier ⋙ R.functor) = ε R.functor := by
    rw [comp_ε]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  have h₁ := R.leftIso_isMonoidal.unit
  have h₂ := R.rightIso_isMonoidal.unit
  rw [hL] at h₁
  rw [hR] at h₂
  have : IsIso (ε R.functor).f :=
    inferInstanceAs (IsIso ((Center.forget A.carrier).map (ε R.functor)))
  exact (cancel_epi (ε R.functor).f).1
    ((congrArg (fun f => f.f) h₁).trans (congrArg (fun f => f.f) h₂).symm)

/-- A regular central algebra structure is unique: the central functors of two regular structures
are isomorphic by a monoidal isomorphism. -/
theorem Regular.exists_isMonoidal_functor_iso (R R' : Regular A) :
    ∃ e : R.functor ≅ R'.functor, NatTrans.IsMonoidal e.hom := by
  let : ((Center.ofBraided A.carrier).prod (Center.ofBraided A.bop.carrier) ⋙
      tensor (Center A.carrier)).Monoidal := inferInstance
  have h : ∀ S : Regular A, ∃ e : S.functor ≅
      (Center.ofBraided A.carrier).prod (Center.ofBraided A.bop.carrier) ⋙
        tensor (Center A.carrier), NatTrans.IsMonoidal e.hom := fun S => by
    have h₁ : NatTrans.IsMonoidal (PrTensorLemmas.prodSectIso S.functor).hom :=
      PrTensorLemmas.isMonoidal_prodSectIso S.functor rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)
        S.isProdBraided
    have h₂ : NatTrans.IsMonoidal (NatIso.prod S.leftIso S.rightIso).hom :=
      { unit := Prod.ext S.leftIso_isMonoidal.unit S.rightIso_isMonoidal.unit
        tensor := fun p q =>
          Prod.ext (S.leftIso_isMonoidal.tensor p.1 q.1) (S.rightIso_isMonoidal.tensor p.2 q.2) }
    exact ⟨(PrTensorLemmas.prodSectIso S.functor).symm ≪≫
      Functor.isoWhiskerRight (NatIso.prod S.leftIso S.rightIso) (tensor (Center A.carrier)),
      inferInstanceAs (NatTrans.IsMonoidal ((PrTensorLemmas.prodSectIso S.functor).inv ≫
        Functor.whiskerRight (NatIso.prod S.leftIso S.rightIso).hom (tensor (Center A.carrier))))⟩
  obtain ⟨e, he⟩ := h R
  obtain ⟨e', he'⟩ := h R'
  exact ⟨e ≪≫ e'.symm, inferInstanceAs (NatTrans.IsMonoidal (e.hom ≫ e'.inv))⟩

end RegularUnique

section Composite

attribute [local instance] sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
attribute [local instance] Regular.leftFunctorMonoidal Regular.rightFunctorMonoidal

variable {k : Type u} [Field k] {A A₁ A₂ A₃ : BrTensCat k}

/-- The factorization property of a composite: every balanced functor from `C × D` to a
locally presentable category that is cocontinuous and linear in each variable is
isomorphic, as a balanced functor, to `(c, d) ↦ c ⊠ d` followed by a cocontinuous linear
functor out of the composite. -/
theorem Composite.exists_factorization {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
    {E : CentralAlg A₁ A₃} (c : Composite C D E) {L : Type (u + 1)} [Category.{u} L]
    [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L]
    (F : TensorCat.BalancedFunctor k A₂.carrier C.carrier D.carrier L)
    (hF : IsCocontinuousBilinear k F.functor) :
    ∃ (G : E.carrier ⥤ L) (hG : IsCocontinuousLinear k G),
      Nonempty (c.balanced.postcomp G hG.isRightExactLinear ≅ F) :=
  c.isRelativeDeligneKellyProduct.exists_factorization F hF

/-- The objects `c ⊠ d` of a composite detect natural transformations of cocontinuous
linear functors out of it. -/
theorem Composite.natTrans_ext {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
    {E : CentralAlg A₁ A₃} (c : Composite C D E) {L : Type (u + 1)} [Category.{u} L]
    [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L] {G G' : E.carrier ⥤ L}
    (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G') (θ θ' : G ⟶ G')
    (h : ∀ (x : C.carrier) (y : D.carrier),
      θ.app ((c.balanced.functor.obj x).obj y) = θ'.app ((c.balanced.functor.obj x).obj y)) :
    θ = θ' :=
  c.isRelativeDeligneKellyProduct.natTrans_ext hG hG' θ θ' h

/-- The composite of two central algebras is unique up to equivalence: two presentations
of composites of `C` and `D` differ by a cocontinuous linear equivalence of the underlying
categories that carries one functor `(c, d) ↦ c ⊠ d` to the other, compatibly with the
balancings. -/
theorem Composite.exists_equivalence {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
    {E E' : CentralAlg A₁ A₃} (c : Composite C D E) (c' : Composite C D E') :
    ∃ (e : E.carrier ≌ E'.carrier) (he : IsCocontinuousLinear k e.functor),
      Nonempty (c.balanced.postcomp e.functor he.isRightExactLinear ≅ c'.balanced) :=
  c.isRelativeDeligneKellyProduct.exists_equivalence c'.isRelativeDeligneKellyProduct

/-- A central algebra `E` whose unit object is zero is not a composite of a central algebra
`C` with nonzero unit object and a regular central algebra: the action functor
`(c, a) ↦ c ⊗ F_C (𝟙 ⊠ a)` is a cocontinuous balanced functor that takes the value
`𝟙 ⊗ F_C (𝟙 ⊠ 𝟙) ≅ 𝟙`, so it does not factor through a category all of whose objects are
zero. -/
theorem not_nonempty_composite_of_isZero_tensorUnit (C : CentralAlg A₁ A₂) (R : Regular A₂)
    (h : ¬ Limits.IsZero (𝟙_ C.carrier)) (E : CentralAlg A₁ A₂)
    (hE : Limits.IsZero (𝟙_ E.carrier)) :
    ¬ Nonempty (Composite C R.toCentralAlg E) := by
  rintro ⟨c⟩
  have : IsLocallyPresentable.{u} C.carrier := C.toTensCat.isPrTensor.locallyPresentable
  obtain ⟨G, hG, ⟨e⟩⟩ := c.exists_factorization (Composite.rightUnit C R).balanced
    ⟨C.rightAction_isCocontinuousBilinear.2, C.rightAction_isCocontinuousBilinear.1⟩
  have := E.toTensCat.isPrTensor.monoidalPreadditiveB
  have := hG.1
  have hz : Limits.IsZero
      (G.obj ((c.balanced.functor.obj (𝟙_ C.carrier)).obj (𝟙_ A₂.carrier))) :=
    G.map_isZero (PrTensorLemmas.isZero_of_isZero_tensorUnit hE _)
  have e1 := ((TensorCat.BalancedFunctor.functorIso e).app (𝟙_ C.carrier)).app (𝟙_ A₂.carrier)
  have e2 : 𝟙_ C.carrier ≅ 𝟙_ C.carrier ⊗ (C.right.obj (𝟙_ A₂.carrier)).1 :=
    (ρ_ _).symm ≪≫ whiskerLeftIso _
      ((Center.forget C.carrier).mapIso (Functor.Monoidal.εIso C.right))
  exact h ((hz.of_iso e1.symm).of_iso e2)

/-- The unit object of the zero central algebra is a zero object. -/
theorem isZero_tensorUnit_zero (A₁ A₃ : BrTensCat k) :
    Limits.IsZero (𝟙_ (zero A₁ A₃).carrier) :=
  (Limits.IsZero.iff_id_eq_zero _).2
    ((PrTensor.subsingleton_hom_moduleCat_punit _ _).elim _ _)

/-- The zero central algebra is not a composite of a central algebra `C` with nonzero unit
object and a regular central algebra. -/
theorem not_nonempty_composite_zero (C : CentralAlg A₁ A₂) (R : Regular A₂)
    (h : ¬ Limits.IsZero (𝟙_ C.carrier)) :
    ¬ Nonempty (Composite C R.toCentralAlg (zero A₁ A₂)) :=
  not_nonempty_composite_of_isZero_tensorUnit C R h _ (isZero_tensorUnit_zero A₁ A₂)

/-- The isomorphism `F (a ⊠ 𝟙) ⊗ F (𝟙 ⊠ b) ≅ F (a ⊠ b)` of a central algebra is
monoidal. -/
theorem isMonoidal_prodSectIso (C : CentralAlg A₁ A₂) :
    NatTrans.IsMonoidal (PrTensorLemmas.prodSectIso C.functor).hom :=
  PrTensorLemmas.isMonoidal_prodSectIso C.functor rfl (fun _ _ => rfl) rfl (fun _ _ => rfl)
    C.isProdBraided

/-- In the right unit presentation the object `c ⊠ a` is `c ⊗ F_C (𝟙 ⊠ a)`. -/
theorem Composite.rightUnit_functor_obj_obj (C : CentralAlg A₁ A₂) (R : Regular A₂)
    (c : C.carrier) (a : A₂.carrier) :
    ((Composite.rightUnit C R).balanced.functor.obj c).obj a = c ⊗ (C.right.obj a).1 :=
  rfl

/-- Composites exist: every central algebra is a composite of itself and a regular central
algebra. -/
theorem nonempty_composite_toCentralAlg (C : CentralAlg A₁ A₂) (R : Regular A₂) :
    Nonempty (Composite C R.toCentralAlg C) :=
  ⟨Composite.rightUnit C R⟩

/-- The regular central algebra of a braided tensor category, with its canonical structure,
is a composite of itself with itself. -/
theorem nonempty_composite_canonical (A : BrTensCat k) :
    Nonempty (Composite (Regular.canonical A).toCentralAlg (Regular.canonical A).toCentralAlg
      (Regular.canonical A).toCentralAlg) :=
  ⟨Composite.rightUnit _ _⟩

/-- The vector spaces over `k` as a central algebra over themselves on both sides, the
example `(a, b) ↦ a ⊗ b`: the unit object is not zero, the central functor at `(a, b)` is
`a ⊗ b`, the algebra is a composite of itself with itself, and the zero algebra is not. -/
theorem vect_regular (k : Type u) [Field k] :
    ¬ Limits.IsZero (𝟙_ (Regular.canonical (BrTensCat.vect k)).toCentralAlg.carrier) ∧
      (∀ a b : ModuleCat.{u} k,
        ((Regular.canonical (BrTensCat.vect k)).functor.obj (a, b)).1 = a ⊗ b) ∧
      Nonempty (Composite (Regular.canonical (BrTensCat.vect k)).toCentralAlg
        (Regular.canonical (BrTensCat.vect k)).toCentralAlg
        (Regular.canonical (BrTensCat.vect k)).toCentralAlg) ∧
      ¬ Nonempty (Composite (Regular.canonical (BrTensCat.vect k)).toCentralAlg
        (Regular.canonical (BrTensCat.vect k)).toCentralAlg
        (zero (BrTensCat.vect k) (BrTensCat.vect k))) :=
  ⟨PrTensorLemmas.not_isZero_tensorUnit_moduleCat k, fun _ _ => rfl,
    nonempty_composite_canonical _,
    not_nonempty_composite_zero _ _ (PrTensorLemmas.not_isZero_tensorUnit_moduleCat k)⟩

/-- On a symmetric braided tensor category, such as the vector spaces, the half-braiding of
`F (a ⊠ b) = a ⊗ b` is the symmetry of `a ⊗ b` with the other object. -/
theorem Regular.canonical_β_of_symmetric (A : BrTensCat k)
    (h : ∀ x y : A.carrier, (β_ x y).hom ≫ (β_ y x).hom = 𝟙 (x ⊗ y)) (a b x : A.carrier) :
    (((Regular.canonical A).functor.obj (a, b)).2.β x).hom = (β_ (a ⊗ b) x).hom := by
  have hb : (β_ x b).inv = (β_ b x).hom := by
    rw [← cancel_epi (β_ x b).hom, Iso.hom_inv_id, h]
  rw [Regular.canonical_functor_obj_β, BraidedCategory.braiding_tensor_left_hom, hb]

/-- For vector spaces that half-braiding is the interchange of `a ⊗ b` with `x`. -/
theorem vect_regular_β (k : Type u) [Field k] (a b x : (BrTensCat.vect k).carrier) :
    (((Regular.canonical (BrTensCat.vect k)).functor.obj (a, b)).2.β x).hom =
      (β_ (a ⊗ b) x).hom :=
  Regular.canonical_β_of_symmetric _
    (fun y z => SymmetricCategory.symmetry (C := ModuleCat.{u} k) y z) a b x

/-- Composition with a regular central algebra is the identity: if `E` is a composite of
`C` and a regular central algebra, then the category `E` is equivalent to `C` by a
cocontinuous linear equivalence that carries `c ⊠ a` to `c ⊗ F_C (𝟙 ⊠ a)`, compatibly with
the balancings. -/
theorem Composite.exists_equivalence_of_regular {C : CentralAlg A₁ A₂} (R : Regular A₂)
    {E : CentralAlg A₁ A₂} (c : Composite C R.toCentralAlg E) :
    ∃ (e : E.carrier ≌ C.carrier) (he : IsCocontinuousLinear k e.functor),
      Nonempty (c.balanced.postcomp e.functor he.isRightExactLinear ≅
        (Composite.rightUnit C R).balanced) :=
  c.exists_equivalence (Composite.rightUnit C R)

end Composite

section CompositeCentral

attribute [local instance] sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
attribute [local instance] Composite.monoidal

variable {k : Type u} [Field k] {A₁ A₂ A₃ : BrTensCat k}

/-- Composites exist on every relative Deligne–Kelly tensor product (Brochier–Jordan–Snyder,
Definition-Propositions 3.6 and 3.7): if a balanced functor `b : C × D → P` is universal, then
there is a composite `E` of `C` and `D` whose functor `(c, d) ↦ c ⊠ d` is `b` followed by a
cocontinuous linear equivalence `P ≌ E`, compatibly with the balancings. -/
theorem Composite.exists_of_isRelativeDeligneKellyProduct {C : CentralAlg A₁ A₂}
    {D : CentralAlg A₂ A₃} {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
    {b : TensorCat.BalancedFunctor k A₂.carrier C.carrier D.carrier P}
    (hb : IsRelativeDeligneKellyProduct k b) :
    ∃ (E : CentralAlg A₁ A₃) (e : P ≌ E.carrier) (he : IsCocontinuousLinear k e.functor)
      (c : Composite C D E),
      Nonempty (b.postcomp e.functor he.isRightExactLinear ≅ c.balanced) :=
  ⟨compositeCentralAlg hb, CategoryTheory.Equivalence.refl,
    isCocontinuousLinear_id (M := P) k, compositeOfUniversal hb,
    ⟨postcompIdIso b⟩⟩

/-- **Composites exist** (Brochier–Jordan–Snyder, Definition-Propositions 3.6 and 3.7): for every
`A₁`–`A₂`-central algebra `C` and `A₂`–`A₃`-central algebra `D` the relative Deligne–Kelly tensor
product over `A₂` exists, and it has a tensor structure and a central structure that make it a
composite. -/
theorem exists_nonempty_composite (C : CentralAlg A₁ A₂) (D : CentralAlg A₂ A₃) :
    ∃ E : CentralAlg A₁ A₃, Nonempty (Composite C D E) := by
  have : IsLocallyPresentable.{u} A₂.carrier := A₂.toTensCat.isPrTensor.locallyPresentable
  have : IsLocallyPresentable.{u} C.carrier := C.toTensCat.isPrTensor.locallyPresentable
  have : IsLocallyPresentable.{u} D.carrier := D.toTensCat.isPrTensor.locallyPresentable
  obtain ⟨P, _, _, _, b, hb⟩ := FurtherNotions.KellyProduct.exists_isRelativeDeligneKellyProduct
    C.rightAction_isCocontinuousBilinear (PrTensorLemmas.leftAction_isCocontinuousBilinear D)
  obtain ⟨E, -, -, c, -⟩ := Composite.exists_of_isRelativeDeligneKellyProduct hb
  exact ⟨E, ⟨c⟩⟩

/-- Composites are unique: two composites `E` and `E'` of `C` and `D` differ by a cocontinuous
linear monoidal equivalence that carries `c ⊠ d` to `c ⊠ d` monoidally and compatibly with
the balancings, and the central functor of `E` to that of `E'` monoidally and compatibly with
the half-braidings. -/
theorem Composite.exists_monoidal_equivalence_centralAlg {C : CentralAlg A₁ A₂}
    {D : CentralAlg A₂ A₃} {E E' : CentralAlg A₁ A₃} (c : Composite C D E)
    (c' : Composite C D E') :
    ∃ (F : E.carrier ⥤ E'.carrier) (_ : F.Monoidal),
      F.IsEquivalence ∧ IsCocontinuousLinear k F ∧
      (∃ θ : Functor.uncurry.obj c.balanced.functor ⋙ F ≅
          Functor.uncurry.obj c'.balanced.functor,
        NatTrans.IsMonoidal θ.hom ∧
        ∀ (x : C.carrier) (a : A₂.carrier) (y : D.carrier),
          F.map (c.balanced.balancing x a y).hom ≫ θ.hom.app (x, a ⊙ₗ y) =
            θ.hom.app (x ⊙ᵣ a, y) ≫ (c'.balanced.balancing x a y).hom) ∧
      ∃ e : (E.functor ⋙ Center.forget E.carrier) ⋙ F ≅ E'.functor ⋙ Center.forget E'.carrier,
        NatTrans.IsMonoidal e.hom ∧
        ∀ (p : A₁.carrier × A₃.bop.carrier) (q : E.carrier),
          e.hom.app p ▷ F.obj q ≫ ((E'.functor.obj p).2.β (F.obj q)).hom =
            μ F (E.functor.obj p).1 q ≫ F.map ((E.functor.obj p).2.β q).hom ≫
              δ F q (E.functor.obj p).1 ≫ F.obj q ◁ e.hom.app p :=
  c.exists_monoidal_equivalence c'

/-- The tensor product of a composite on the objects `c ⊠ d`:
`(c₁ ⊠ d₁) ⊗ (c₂ ⊠ d₂) ≅ (c₁ ⊗ c₂) ⊠ (d₁ ⊗ d₂)`. -/
theorem Composite.nonempty_tensor_iso {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
    {E : CentralAlg A₁ A₃} (c : Composite C D E) (c₁ c₂ : C.carrier) (d₁ d₂ : D.carrier) :
    Nonempty ((c.balanced.functor.obj c₁).obj d₁ ⊗ (c.balanced.functor.obj c₂).obj d₂ ≅
      (c.balanced.functor.obj (c₁ ⊗ c₂)).obj (d₁ ⊗ d₂)) :=
  ⟨Functor.Monoidal.μIso (Functor.uncurry.obj c.balanced.functor) (c₁, d₁) (c₂, d₂)⟩

/-- The unit object of a composite is `𝟙 ⊠ 𝟙`. -/
theorem Composite.nonempty_unit_iso {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
    {E : CentralAlg A₁ A₃} (c : Composite C D E) :
    Nonempty (𝟙_ E.carrier ≅ (c.balanced.functor.obj (𝟙_ C.carrier)).obj (𝟙_ D.carrier)) :=
  ⟨Functor.Monoidal.εIso (Functor.uncurry.obj c.balanced.functor)⟩

/-- In a composite the isomorphism `F_C (𝟙 ⊠ 𝟙) ⊠ F_D (𝟙 ⊠ 𝟙) ≅ F_E (𝟙 ⊠ 𝟙)` of central functors is
the identification of both sides with the unit object. -/
theorem Composite.centralIso_tensorUnit {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
    {E : CentralAlg A₁ A₃} (c : Composite C D E) :
    (ε (Functor.uncurry.obj c.balanced.functor) ≫
      (Functor.uncurry.obj c.balanced.functor).map
        (Prod.mkHom (ε (C.left ⋙ Center.forget C.carrier))
          (ε (D.right ⋙ Center.forget D.carrier)))) ≫ c.centralIso.hom.app (𝟙_ _) =
      ε (E.functor ⋙ Center.forget E.carrier) :=
  c.centralIso_isMonoidal.unit

/-- The central functor of a composite on the first factor is that of `C` followed by
`c ↦ c ⊠ 𝟙`: `F_E (a₁ ⊠ 𝟙) ≅ F_C (a₁ ⊠ 𝟙) ⊠ 𝟙`. -/
theorem Composite.nonempty_left_iso {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
    {E : CentralAlg A₁ A₃} (c : Composite C D E) (a₁ : A₁.carrier) :
    Nonempty ((E.left.obj a₁).1 ≅
      (c.balanced.functor.obj (C.left.obj a₁).1).obj (𝟙_ D.carrier)) :=
  ⟨(c.centralIso.app (a₁, 𝟙_ A₃.carrier)).symm ≪≫
    (c.balanced.functor.obj (C.left.obj a₁).1).mapIso
      ((Center.forget D.carrier).mapIso (Functor.Monoidal.εIso D.right)).symm⟩

/-- The central functor of a composite on the second factor is that of `D` followed by
`d ↦ 𝟙 ⊠ d`: `F_E (𝟙 ⊠ a₃) ≅ 𝟙 ⊠ F_D (𝟙 ⊠ a₃)`. -/
theorem Composite.nonempty_right_iso {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
    {E : CentralAlg A₁ A₃} (c : Composite C D E) (a₃ : A₃.carrier) :
    Nonempty ((E.right.obj a₃).1 ≅
      (c.balanced.functor.obj (𝟙_ C.carrier)).obj (D.right.obj a₃).1) :=
  ⟨(c.centralIso.app (𝟙_ A₁.carrier, a₃)).symm ≪≫
    (c.balanced.functor.mapIso
      ((Center.forget C.carrier).mapIso (Functor.Monoidal.εIso C.left)).symm).app _⟩

/-- The central structure of a composite is determined on the objects `c ⊠ d`: two
half-braidings of an object of a composite that agree on all objects `c ⊠ d` are equal. -/
theorem Composite.halfBraiding_ext {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
    {E : CentralAlg A₁ A₃} (c : Composite C D E) {X : E.carrier} (b b' : HalfBraiding X)
    (h : ∀ (x : C.carrier) (y : D.carrier),
      (b.β ((c.balanced.functor.obj x).obj y)).hom =
        (b'.β ((c.balanced.functor.obj x).obj y)).hom) :
    b = b' := by
  have : IsLocallyPresentable.{u} E.carrier := E.toTensCat.isPrTensor.locallyPresentable
  have hT := E.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor
  let θ : tensorLeft X ⟶ tensorRight X :=
    { app := fun U => (b.β U).hom
      naturality := fun _ _ f => b.naturality f }
  let θ' : tensorLeft X ⟶ tensorRight X :=
    { app := fun U => (b'.β U).hom
      naturality := fun _ _ f => b'.naturality f }
  have e : θ = θ' := c.natTrans_ext (hT.1 X) (hT.2 X) θ θ' h
  obtain ⟨β, m, n⟩ := b
  obtain ⟨β', m', n'⟩ := b'
  have hβ : β = β' := funext fun U => Iso.ext (congrArg (fun τ => τ.app U) e)
  subst hβ
  rfl

/-- A half-braiding `b` of the object `F_E (a₁ ⊠ a₃)` of a composite is *paired* when, on
the objects `c ⊠ d` and through the isomorphism `F_C (a₁ ⊠ 𝟙) ⊠ F_D (𝟙 ⊠ a₃) ≅ F_E (a₁ ⊠ a₃)`,
it is the pair of the half-braidings of `F_C (a₁ ⊠ 𝟙)` with `c` and of `F_D (𝟙 ⊠ a₃)` with
`d`. -/
def Composite.IsPairedHalfBraiding {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
    {E : CentralAlg A₁ A₃} (c : Composite C D E) (p : A₁.carrier × A₃.bop.carrier)
    (b : HalfBraiding (E.functor.obj p).1) : Prop :=
  ∀ (x : C.carrier) (y : D.carrier),
    (c.centralIso.hom.app p ▷ (c.balanced.functor.obj x).obj y) ≫
        (b.β ((c.balanced.functor.obj x).obj y)).hom =
      μ (Functor.uncurry.obj c.balanced.functor) ((C.left.obj p.1).1, (D.right.obj p.2).1)
          (x, y) ≫
        (Functor.uncurry.obj c.balanced.functor).map
            (Prod.mkHom ((C.left.obj p.1).2.β x).hom ((D.right.obj p.2).2.β y).hom) ≫
          δ (Functor.uncurry.obj c.balanced.functor) (x, y)
              ((C.left.obj p.1).1, (D.right.obj p.2).1) ≫
            ((c.balanced.functor.obj x).obj y ◁ c.centralIso.hom.app p)

/-- The half-braiding of `F_E (a₁ ⊠ a₃)` in a composite is paired. -/
theorem Composite.isPairedHalfBraiding {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
    {E : CentralAlg A₁ A₃} (c : Composite C D E) (p : A₁.carrier × A₃.bop.carrier) :
    c.IsPairedHalfBraiding p (E.functor.obj p).2 :=
  c.centralIso_halfBraiding p

/-- The central structure of a composite is determined by those of `C` and `D`: the
half-braiding of `F_E (a₁ ⊠ a₃)` is the only paired half-braiding of this object, that is the
only one that is, on the objects `c ⊠ d`, the pair of the half-braidings of `F_C (a₁ ⊠ 𝟙)`
with `c` and of `F_D (𝟙 ⊠ a₃)` with `d`. -/
theorem Composite.halfBraiding_unique {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
    {E : CentralAlg A₁ A₃} (c : Composite C D E) (p : A₁.carrier × A₃.bop.carrier)
    (b : HalfBraiding (E.functor.obj p).1) (h : c.IsPairedHalfBraiding p b) :
    b = (E.functor.obj p).2 :=
  c.halfBraiding_ext b _ fun x y =>
    (cancel_epi (c.centralIso.hom.app p ▷ (c.balanced.functor.obj x).obj y)).1
      ((h x y).trans (c.centralIso_halfBraiding p x y).symm)

/-- The balancing of a composite is compatible with the tensor product in the first pair of
variables *through* a half-braiding `b` of the object `F_C (𝟙 ⊠ a)`: moving `a` from `c₁` to
`d₁` inside `(c₁ ⊠ d₁) ⊗ (c₂ ⊠ d₂)` is moving it inside `(c₁ ⊗ c₂) ⊠ (d₁ ⊗ d₂)` after passing
it across `c₂` with `b`. -/
def Composite.IsLeftBalancedThrough {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
    {E : CentralAlg A₁ A₃} (c : Composite C D E) (a : A₂.carrier)
    (b : HalfBraiding (C.right.obj a).1) : Prop :=
  ∀ (c₁ c₂ : C.carrier) (d₁ d₂ : D.carrier),
    ((c.balanced.balancing c₁ a d₁).hom ▷
          (Functor.uncurry.obj c.balanced.functor).obj (c₂, d₂)) ≫
        μ (Functor.uncurry.obj c.balanced.functor) (c₁, a ⊙ₗ d₁) (c₂, d₂) =
      μ (Functor.uncurry.obj c.balanced.functor) (c₁ ⊙ᵣ a, d₁) (c₂, d₂) ≫
        (Functor.uncurry.obj c.balanced.functor).map
          (Prod.mkHom ((α_ c₁ (C.right.obj a).1 c₂).hom ≫ (c₁ ◁ (b.β c₂).hom) ≫
            (α_ c₁ c₂ (C.right.obj a).1).inv) (𝟙 (d₁ ⊗ d₂))) ≫
          (c.balanced.balancing (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
            (Functor.uncurry.obj c.balanced.functor).map
              (Prod.mkHom (𝟙 (c₁ ⊗ c₂)) (α_ (D.left.obj a).1 d₁ d₂).inv)

/-- The balancing of a composite is compatible with the tensor product in the first pair of
variables through the half-braiding of `F_C (𝟙 ⊠ a)`. -/
theorem Composite.isLeftBalancedThrough {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
    {E : CentralAlg A₁ A₃} (c : Composite C D E) (a : A₂.carrier) :
    c.IsLeftBalancedThrough a (C.right.obj a).2 :=
  fun c₁ c₂ d₁ d₂ => c.balancing_tensor_left c₁ c₂ a d₁ d₂

/-- In a composite the half-braiding of `F_C (𝟙 ⊠ a)`, seen through the functors `- ⊠ d`, is
determined by the balancing and the tensor product: a half-braiding `b` of `F_C (𝟙 ⊠ a)`
through which the balancing is compatible with the tensor product in the first pair of
variables has the same images `(c₁ ⊗ b_{c₂}) ⊠ d` as the half-braiding of `F_C (𝟙 ⊠ a)`. -/
theorem Composite.map_whiskerLeft_halfBraiding_eq {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
    {E : CentralAlg A₁ A₃} (c : Composite C D E) (a : A₂.carrier)
    (b : HalfBraiding (C.right.obj a).1) (h : c.IsLeftBalancedThrough a b)
    (c₁ c₂ : C.carrier) (d₁ d₂ : D.carrier) :
    (c.balanced.functor.map (c₁ ◁ (b.β c₂).hom)).app (d₁ ⊗ d₂) =
      (c.balanced.functor.map (c₁ ◁ ((C.right.obj a).2.β c₂).hom)).app (d₁ ⊗ d₂) := by
  have hm : IsIso ((Functor.uncurry.obj c.balanced.functor).map
      (Prod.mkHom (𝟙 (c₁ ⊗ c₂)) (α_ (D.left.obj a).1 d₁ d₂).inv)) := by
    have : IsIso (Prod.mkHom (𝟙 (c₁ ⊗ c₂)) (α_ (D.left.obj a).1 d₁ d₂).inv) :=
      (isIso_prod_iff (f := Prod.mkHom (𝟙 (c₁ ⊗ c₂)) (α_ (D.left.obj a).1 d₁ d₂).inv)).2
        ⟨inferInstanceAs (IsIso (𝟙 (c₁ ⊗ c₂))),
          inferInstanceAs (IsIso (α_ (D.left.obj a).1 d₁ d₂).inv)⟩
    infer_instance
  have h1 := (h c₁ c₂ d₁ d₂).symm.trans (c.balancing_tensor_left c₁ c₂ a d₁ d₂)
  have h2 := (cancel_epi _).1 h1
  have hc : Mono ((c.balanced.balancing (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
      (Functor.uncurry.obj c.balanced.functor).map
        (Prod.mkHom (𝟙 (c₁ ⊗ c₂)) (α_ (D.left.obj a).1 d₁ d₂).inv)) :=
    @mono_comp _ _ _ _ _ _ inferInstance _ (@IsIso.mono_of_iso _ _ _ _ _ hm)
  have h3 := (@cancel_mono _ _ _ _ _ _ hc _ _).1 h2
  have h4 : ∀ f : c₁ ⊗ (C.right.obj a).1 ⊗ c₂ ⟶ c₁ ⊗ c₂ ⊗ (C.right.obj a).1,
      (c.balanced.functor.map f).app (d₁ ⊗ d₂) =
        (c.balanced.functor.map (α_ c₁ (C.right.obj a).1 c₂).inv).app (d₁ ⊗ d₂) ≫
          (Functor.uncurry.obj c.balanced.functor).map
              (Prod.mkHom ((α_ c₁ (C.right.obj a).1 c₂).hom ≫ f ≫
                (α_ c₁ c₂ (C.right.obj a).1).inv) (𝟙 (d₁ ⊗ d₂))) ≫
            (c.balanced.functor.map (α_ c₁ c₂ (C.right.obj a).1).hom).app (d₁ ⊗ d₂) := by
    intro f
    simp [← NatTrans.comp_app, ← Functor.map_comp]
  rw [h4 (c₁ ◁ (b.β c₂).hom), h4 (c₁ ◁ ((C.right.obj a).2.β c₂).hom)]
  exact congrArg (fun t => _ ≫ t ≫ _) h3

/-- The balancing of a composite is compatible with the tensor product in the second pair of
variables *through* a half-braiding `b` of the object `F_D (a ⊠ 𝟙)`: moving `a` from `c₂` to
`d₂` inside `(c₁ ⊠ d₁) ⊗ (c₂ ⊠ d₂)` is moving it inside `(c₁ ⊗ c₂) ⊠ (d₁ ⊗ d₂)` and then
passing it across `d₁` with `b`. -/
def Composite.IsRightBalancedThrough {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
    {E : CentralAlg A₁ A₃} (c : Composite C D E) (a : A₂.carrier)
    (b : HalfBraiding (D.left.obj a).1) : Prop :=
  ∀ (c₁ c₂ : C.carrier) (d₁ d₂ : D.carrier),
    ((Functor.uncurry.obj c.balanced.functor).obj (c₁, d₁) ◁
          (c.balanced.balancing c₂ a d₂).hom) ≫
        μ (Functor.uncurry.obj c.balanced.functor) (c₁, d₁) (c₂, a ⊙ₗ d₂) =
      μ (Functor.uncurry.obj c.balanced.functor) (c₁, d₁) (c₂ ⊙ᵣ a, d₂) ≫
        (Functor.uncurry.obj c.balanced.functor).map
          (Prod.mkHom (α_ c₁ c₂ (C.right.obj a).1).inv (𝟙 (d₁ ⊗ d₂))) ≫
          (c.balanced.balancing (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
            (Functor.uncurry.obj c.balanced.functor).map
              (Prod.mkHom (𝟙 (c₁ ⊗ c₂)) ((α_ (D.left.obj a).1 d₁ d₂).inv ≫
                ((b.β d₁).hom ▷ d₂) ≫ (α_ d₁ (D.left.obj a).1 d₂).hom))

/-- The balancing of a composite is compatible with the tensor product in the second pair of
variables through the half-braiding of `F_D (a ⊠ 𝟙)`. -/
theorem Composite.isRightBalancedThrough {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
    {E : CentralAlg A₁ A₃} (c : Composite C D E) (a : A₂.carrier) :
    c.IsRightBalancedThrough a (D.left.obj a).2 :=
  fun c₁ c₂ d₁ d₂ => c.balancing_tensor_right c₁ c₂ a d₁ d₂

/-- In a composite the half-braiding of `F_D (a ⊠ 𝟙)`, seen through the functors `c ⊠ -`, is
determined by the balancing and the tensor product: a half-braiding `b` of `F_D (a ⊠ 𝟙)`
through which the balancing is compatible with the tensor product in the second pair of
variables has the same images `c ⊠ (b_{d₁} ⊗ d₂)` as the half-braiding of `F_D (a ⊠ 𝟙)`. -/
theorem Composite.map_whiskerRight_halfBraiding_eq {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃}
    {E : CentralAlg A₁ A₃} (c : Composite C D E) (a : A₂.carrier)
    (b : HalfBraiding (D.left.obj a).1) (h : c.IsRightBalancedThrough a b)
    (c₁ c₂ : C.carrier) (d₁ d₂ : D.carrier) :
    (c.balanced.functor.obj (c₁ ⊗ c₂)).map ((b.β d₁).hom ▷ d₂) =
      (c.balanced.functor.obj (c₁ ⊗ c₂)).map (((D.left.obj a).2.β d₁).hom ▷ d₂) := by
  have hm : IsIso ((Functor.uncurry.obj c.balanced.functor).map
      (Prod.mkHom (α_ c₁ c₂ (C.right.obj a).1).inv (𝟙 (d₁ ⊗ d₂)))) := by
    have : IsIso (Prod.mkHom (α_ c₁ c₂ (C.right.obj a).1).inv (𝟙 (d₁ ⊗ d₂))) :=
      (isIso_prod_iff (f := Prod.mkHom (α_ c₁ c₂ (C.right.obj a).1).inv (𝟙 (d₁ ⊗ d₂)))).2
        ⟨inferInstanceAs (IsIso (α_ c₁ c₂ (C.right.obj a).1).inv),
          inferInstanceAs (IsIso (𝟙 (d₁ ⊗ d₂)))⟩
    infer_instance
  have h1 := (h c₁ c₂ d₁ d₂).symm.trans (c.balancing_tensor_right c₁ c₂ a d₁ d₂)
  have h2 := (cancel_epi _).1 h1
  have h3 := (@cancel_epi _ _ _ _ _ _ (@IsIso.epi_of_iso _ _ _ _ _ hm) _ _).1 h2
  have h4 := (Iso.cancel_iso_hom_left (c.balanced.balancing (c₁ ⊗ c₂) a (d₁ ⊗ d₂)) _ _).1 h3
  have h5 : ∀ g : (D.left.obj a).1 ⊗ d₁ ⊗ d₂ ⟶ d₁ ⊗ (D.left.obj a).1 ⊗ d₂,
      (Functor.uncurry.obj c.balanced.functor).map (Prod.mkHom (𝟙 (c₁ ⊗ c₂)) g) =
        (c.balanced.functor.obj (c₁ ⊗ c₂)).map g := by
    intro g
    simp
  have h6 : ∀ g : ((D.left.obj a).1 ⊗ d₁) ⊗ d₂ ⟶ (d₁ ⊗ (D.left.obj a).1) ⊗ d₂,
      (c.balanced.functor.obj (c₁ ⊗ c₂)).map g =
        (c.balanced.functor.obj (c₁ ⊗ c₂)).map (α_ (D.left.obj a).1 d₁ d₂).hom ≫
          (c.balanced.functor.obj (c₁ ⊗ c₂)).map ((α_ (D.left.obj a).1 d₁ d₂).inv ≫ g ≫
            (α_ d₁ (D.left.obj a).1 d₂).hom) ≫
            (c.balanced.functor.obj (c₁ ⊗ c₂)).map (α_ d₁ (D.left.obj a).1 d₂).inv := by
    intro g
    simp [← Functor.map_comp]
  rw [h5, h5] at h4
  rw [h6 ((b.β d₁).hom ▷ d₂), h6 (((D.left.obj a).2.β d₁).hom ▷ d₂), h4]

end CompositeCentral

section Extension

variable {k : Type u} [Field k] {A B P : BrTensCat k} (π : BrTensCat.Product A B.bop P)

/-- The central algebra of a braided tensor functor from the Deligne–Kelly product `A ⊠ Bᵇᵒᵖ` to
the Drinfeld centre of a tensor category: its central functor is the restriction to pairs. -/
noncomputable def ofBraidedFunctor (T : TensCat k) (H : P.carrier ⥤ Center T.carrier) [H.Braided]
    (hH : IsCocontinuousLinear k (H ⋙ Center.forget T.carrier)) : CentralAlg A B where
  toTensCat := T
  functor := π.functor ⋙ H
  monoidal := inferInstance
  isProdBraided := BraidedDualizability.isProdBraided_comp π.isProdBraided H
  isCocontinuousBilinear := BraidedDualizability.TensDual.isCocontinuousBilinear_comp
    π.isDeligneKellyProduct.isCocontinuousBilinear hH

/-- Every central algebra comes from a braided tensor functor on the Deligne–Kelly product
`A ⊠ Bᵇᵒᵖ`, as in Brochier–Jordan–Snyder, Definition-Proposition 3.2. -/
theorem exists_braided_iso (C : CentralAlg A B) :
    ∃ (H : P.carrier ⥤ Center C.carrier) (_ : H.Braided) (e : π.functor ⋙ H ≅ C.functor),
      IsCocontinuousLinear k (H ⋙ Center.forget C.carrier) ∧ NatTrans.IsMonoidal e.hom := by
  obtain ⟨E⟩ := BraidedDualizability.nonempty_pairExtension π C.functor C.isProdBraided
    C.isCocontinuousBilinear
  exact ⟨E.functor, { toMonoidal := E.monoidal, braided := E.map_braiding }, E.iso,
    E.isCocontinuousLinear, E.isMonoidal_iso⟩

end Extension

section Module

attribute [local instance] sectLMonoidal sectRMonoidal

variable {k : Type u} [Field k] {A B : BrTensCat k} (C : CentralAlg A B)

/-- A module category `M` of a central algebra `C` is one in the module categories of `A`
(Brochier–Jordan–Snyder, Lemma 3.5): for the action `a ⊙ₗ m = F (a ⊠ 𝟙) ⊙ₗ m` the action of `C`
on `M` is balanced over `A`. -/
theorem nonempty_actionBalancing (M : Type*) [Category* M] [MonoidalLeftAction C.carrier M] :
    letI := PrTensorLemmas.actionAlong (C.left ⋙ Center.forget C.carrier) M
    Nonempty (PrTensorLemmas.ActionBalancing (C.left ⋙ Center.forget C.carrier) M) :=
  ⟨PrTensorLemmas.ActionBalancing.along _ M⟩

/-- Conversely, if `A` acts on a module category `M` of `C` and the action of `C` is balanced over
`A`, then this action of `A` is isomorphic to the action `a ⊙ₗ m = F (a ⊠ 𝟙) ⊙ₗ m`. -/
theorem nonempty_leftLinear_of_actionBalancing {M : Type*} [Category* M]
    [MonoidalLeftAction C.carrier M] [act : MonoidalLeftAction A.carrier M]
    (b : PrTensorLemmas.ActionBalancing (C.left ⋙ Center.forget C.carrier) M) :
    Nonempty (@Functor.LeftLinear M M _ _ (𝟭 M) A.carrier _ _
      (PrTensorLemmas.actionAlong (C.left ⋙ Center.forget C.carrier) M) act) :=
  ⟨b.leftLinear⟩

/-- The multiplication opposite `Cᵐᵒᵖ` of an `A`–`B`-central algebra `C`, its adjoint in the Morita
theory, is a `B`–`A`-central algebra: its central functor sends `(b, a)` to `F (a ⊠ b)` with the
inverse half-braiding. -/
theorem mulOppositeAlg_functor_obj (a : A.carrier) (b : B.carrier) (x : C.carrier) :
    (Published5.mulOppositeAlg C).toTensCat = C.toTensCat.mulOpposite ∧
      ((Published5.mulOppositeAlg C).functor.obj (b, a)).1 = (C.functor.obj (a, b)).1 ∧
      (((Published5.mulOppositeAlg C).functor.obj (b, a)).2.β x).hom =
        ((C.functor.obj (a, b)).2.β x).inv :=
  ⟨rfl, rfl, rfl⟩

end Module

end CentralAlg

end PrTensor
