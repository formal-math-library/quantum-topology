import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SystemLimits
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SystemHom.InverseImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SystemHom.LevelSite

/-!
# The complex of the maps between two complexes of Weil sheaves

A projective system of sheaves is a sheaf on the pairs of a level and a scheme. The maps between two
complexes of Weil sheaves `K` and `L` therefore form a complex of sheaves on these pairs. A section
over the level `i` and the scheme `p` is a family of maps from `K` to `L`, both restricted to the
levels up to `i` and the schemes over `p`. The Frobenius isomorphisms of `K` and `L` give one for
this complex by conjugation.

## Main definitions

* `WebsterWilliamson.Weil.homSystem S F R`: the complex `Hom(K, L)` of Weil sheaves, as a functor of
  the complexes `K` and `L`.
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson.Weil

open QuotientStack LisseEtale

/-- Let `H` be a functor of two variables that commutes with functors `P` and `Q`. Let `φ` be an
isomorphism between `T` and its composition with `P`. The conjugation by `φ` is an isomorphism
between `H(T, T)` and its composition with `Q`. -/
def conjugation {A B B' : Type*} [Category* A] [Category* B] [Category* B'] {T : A ⥤ B} {P : B ⥤ B}
    {Q : B' ⥤ B'} {H : Bᵒᵖ × B ⥤ B'} (β : H ⋙ Q ≅ P.op.prod P ⋙ H) (φ : T ⋙ P ≅ T) :
    (T.op.prod T ⋙ H) ⋙ Q ≅ T.op.prod T ⋙ H :=
  Functor.isoWhiskerLeft (T.op.prod T) β ≪≫
    Functor.isoWhiskerRight (NatIso.prod (NatIso.op φ).symm φ) H

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R]

/-- The topology on the pairs of a level and a scheme over the stack. -/
abbrev pairTopology : GrothendieckTopology (ℕ × LisseEtale S F) :=
  levelTopology ℕ (lisseEtaleTopology S F)

/-- The conjugate of a scheme under the inverse of the Frobenius automorphism, in every level. -/
abbrev pairConj : ℕ × LisseEtale S F ⥤ ℕ × LisseEtale S F :=
  (𝟭 ℕ).prod (conj (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm)

instance : (pairConj S F).IsContinuous (pairTopology S F) (pairTopology S F) :=
  isContinuous_prod _ _

instance (σ : F ≃ₐ[k] F) : (conj (S := S) σ).EssSurj where
  mem_essImage p := ⟨_, ⟨eqToIso (conj_obj_conj_symm_obj σ p)⟩⟩

instance (σ : F ≃ₐ[k] F) : (conj (S := S) σ).IsEquivalence where

instance : (pairConj S F).IsEquivalence :=
  (CategoryTheory.Equivalence.refl.prod (conj (S := S)
    (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm).asEquivalence).isEquivalence_functor

instance : EssentiallySmall.{0} (ℕ × LisseEtale S F) :=
  .mk' (CategoryTheory.Equivalence.refl.prod (equivSmallModel (LisseEtale S F)))

/-- The inverse image of sheaves on the pairs under the Frobenius automorphism. -/
abbrev pairPullback : Sheaf (pairTopology S F) (ModuleCat.{0} R) ⥤
    Sheaf (pairTopology S F) (ModuleCat.{0} R) :=
  (pairConj S F).sheafPushforwardContinuous _ _ _

/-- The sheaf on the pairs that a Weil sheaf is. -/
def toSheaf : WeilSystem S F R ⥤ Sheaf (pairTopology S F) (ModuleCat.{0} R) :=
  forgetSystem S F R ⋙ systemSheaf ℕ _ _

instance : (toSheaf S F R).Additive where

/-- The Frobenius isomorphism of the projective system of a Weil sheaf. -/
def systemFrobenius : forgetSystem S F R ⋙ frobeniusPullback S F R ≅ forgetSystem S F R :=
  NatIso.ofComponents (fun V ↦ @asIso _ _ _ _ V.obj.str V.property) fun f ↦ f.hom.h

/-- The Frobenius isomorphism of the sheaf on the pairs that a Weil sheaf is. -/
def sheafFrobenius : toSheaf S F R ⋙ pairPullback S F R ≅ toSheaf S F R :=
  Functor.isoWhiskerLeft (forgetSystem S F R) (systemInverseImageIso ℕ _ _ _ (conj _)).symm ≪≫
    Functor.isoWhiskerRight (systemFrobenius S F R) (systemSheaf ℕ _ _)

/-- The Frobenius isomorphism of a complex of Weil sheaves. -/
def complexFrobenius : (toSheaf S F R).mapHomologicalComplex (.up ℤ) ⋙
    (pairPullback S F R).mapHomologicalComplex _ ≅ (toSheaf S F R).mapHomologicalComplex _ :=
  NatIso.ofComponents (fun K ↦ HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (sheafFrobenius S F R).app (K.X n))
      fun n m _ ↦ ((sheafFrobenius S F R).hom.naturality (K.d n m)).symm) fun f ↦ by
    ext n : 1
    exact (sheafFrobenius S F R).hom.naturality (f.f n)

/-- The complex of the sheaves of maps between two complexes of Weil sheaves. -/
def homSheaf : (CochainComplex (WeilSystem S F R) ℤ)ᵒᵖ × CochainComplex (WeilSystem S F R) ℤ ⥤
    CochainComplex (Sheaf (pairTopology S F) (ModuleCat.{0} R)) ℤ :=
  ((toSheaf S F R).mapHomologicalComplex _).op.prod ((toSheaf S F R).mapHomologicalComplex _) ⋙
    homFunctor _ _

/-- The Frobenius isomorphism of this complex: the conjugation by those of the two complexes. -/
def homFrobenius :
    homSheaf S F R ⋙ (pairPullback S F R).mapHomologicalComplex _ ≅ homSheaf S F R :=
  conjugation (asIso (inverseImageHom (pairTopology S F) (pairTopology S F) R (pairConj S F)))
    (complexFrobenius S F R)

/-- The projective system of the inverse image of a sheaf on the pairs. -/
def pullbackIso : sheafSystem ℕ (lisseEtaleTopology S F) (ModuleCat.{0} R) ⋙
    frobeniusPullback S F R ≅ pairPullback S F R ⋙ sheafSystem ℕ _ _ :=
  (sheafInverseImageIso ℕ _ _ _ _).symm

variable {S F R}

/-- The Weil sheaf of a sheaf on the pairs with a Frobenius isomorphism. -/
def ofSheaf {M : Sheaf (pairTopology S F) (ModuleCat.{0} R)} (φ : (pairPullback S F R).obj M ≅ M) :
    WeilSystem S F R :=
  ⟨⟨_, ((pullbackIso S F R).app M ≪≫ (sheafSystem ℕ _ _).mapIso φ).hom⟩, Iso.isIso_hom _⟩

/-- The map of Weil sheaves of a map of sheaves that commutes with the Frobenius isomorphisms. -/
def ofSheafMap {M N : Sheaf (pairTopology S F) (ModuleCat.{0} R)}
    {φ : (pairPullback S F R).obj M ≅ M} {ψ : (pairPullback S F R).obj N ≅ N} (f : M ⟶ N)
    (h : (pairPullback S F R).map f ≫ ψ.hom = φ.hom ≫ f) : ofSheaf φ ⟶ ofSheaf ψ :=
  ObjectProperty.homMk ⟨(sheafSystem ℕ _ _).map f, by
    have h₁ := (pullbackIso S F R).hom.naturality f
    have h₂ := congrArg (sheafSystem ℕ _ _).map h
    dsimp [ofSheaf] at h₁ h₂ ⊢
    rw [reassoc_of% h₁, ← Functor.map_comp, h₂, Functor.map_comp, Category.assoc]⟩

theorem system_hom_ext {V W : WeilSystem S F R} {f g : V ⟶ W}
    (h : (forgetSystem S F R).map f = (forgetSystem S F R).map g) : f = g :=
  ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext h)

/-- The functor to complexes of Weil sheaves that a functor `H` to complexes of sheaves on the pairs
with a Frobenius isomorphism gives. -/
def ofSheafFunctor {X : Type*} [Category* X]
    {H : X ⥤ CochainComplex (Sheaf (pairTopology S F) (ModuleCat.{0} R)) ℤ}
    (φ : H ⋙ (pairPullback S F R).mapHomologicalComplex _ ≅ H) :
    X ⥤ CochainComplex (WeilSystem S F R) ℤ where
  obj K :=
    { X n := ofSheaf ((HomologicalComplex.eval _ _ n).mapIso (φ.app K))
      d n m := ofSheafMap ((H.obj K).d n m) ((φ.hom.app K).comm n m).symm
      shape n m h := system_hom_ext (congrArg (sheafSystem ℕ _ _).map ((H.obj K).shape n m h))
      d_comp_d' i j l _ _ := system_hom_ext
        (congrArg (sheafSystem ℕ _ _).map ((H.obj K).d_comp_d i j l)) }
  map f :=
    { f n := ofSheafMap ((H.map f).f n) congr(($(φ.hom.naturality f)).f n)
      comm' n m _ := system_hom_ext (congrArg (sheafSystem ℕ _ _).map ((H.map f).comm n m)) }
  map_id K := HomologicalComplex.Hom.ext (funext fun n ↦ system_hom_ext
    (congrArg (sheafSystem ℕ _ _).map congr(($(H.map_id K)).f n)))
  map_comp f g := HomologicalComplex.Hom.ext (funext fun n ↦ system_hom_ext
    (congrArg (sheafSystem ℕ _ _).map congr(($(H.map_comp f g)).f n)))

variable (S F R)

/-- The complex `Hom(K, L)` of the maps between two complexes of Weil sheaves `K` and `L`, as a
functor.

See more: decataldo-migliorini-decomposition p.86 -/
def homSystem : (CochainComplex (WeilSystem S F R) ℤ)ᵒᵖ × CochainComplex (WeilSystem S F R) ℤ ⥤
    CochainComplex (WeilSystem S F R) ℤ :=
  ofSheafFunctor (homFrobenius S F R)

end WebsterWilliamson.Weil
