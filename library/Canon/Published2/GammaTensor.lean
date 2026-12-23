import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.Links2.GammaTensor
import Canon.Lemmas.StatementNotions.HomotopyBicategory.Products
import Canon.StatementNotions.HomotopyBicategoryMap.Diagram

/-!
# Tensor products in a symmetric monoidal Segal space

A symmetric monoidal n-fold Segal space is a functor `A` out of Segal's category `Γ`. Its tensor
product is the span `A⟨1⟩ × A⟨1⟩ ⟵ A⟨2⟩ ⟶ A⟨1⟩` of the two Segal morphisms and the fold map, whose
left leg is an equivalence. An object of `A⟨2⟩` exhibits its image under the fold map as a tensor
product of its images under the Segal morphisms, and all objects isomorphic to these as well. The
same span on the categories of 1-morphisms gives the tensor product of 1-morphisms.

## Main definitions

* `Published2.GammaTensor.TensorWitness hA a b c`: the ways in which `c` is a tensor product of `a`
  and `b`.
* `Published2.GammaTensor.TensorWitness.tensorHom`: the tensor product of 1-morphisms.
-/

universe u

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie
open StatementNotions

namespace Published2.GammaTensor

variable {n : ℕ}

/-- The isomorphisms from the image of an object `p` of `A⟨m⟩` under a morphism `f` of `Γ` from
`⟨m⟩` to `⟨1⟩` to an object `x`, in the homotopy category of `A⟨1⟩`. -/
abbrev ImageIso {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hA : IsSymmetricMonoidal A)
    {m : SegalGamma} (f : m ⟶ (1 : ℕ)) (p : (A.obj m).Obj) (x : (A.obj (1 : ℕ)).Obj) : Type u :=
  (⟨objMap (A.map f) p⟩ : FirstHoCat (A.obj (1 : ℕ)) (isSegalSpace_zeroSlice (hA.1 _))) ≅ ⟨x⟩

/-- The ways in which an object `c` of a symmetric monoidal n-fold Segal space `A` is a **tensor
product** of the objects `a` and `b`: an object of `A⟨2⟩` with isomorphisms, in the homotopy
category, from its images under the two Segal morphisms to `a` and `b`, and from its image under the
fold map, which sends both elements of `⟨2⟩` to `1`, to `c`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22
Convention: stated for symmetric monoidal (n+1)-fold Segal spaces, n = 0 being the source's case; for positive n the homotopy category is that of the first direction. -/
structure TensorWitness {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (hA : IsSymmetricMonoidal A) (a b c : (A.obj (1 : ℕ)).Obj) where
  /-- The object of `A⟨2⟩`. -/
  pair : (A.obj (2 : ℕ)).Obj
  /-- Its image under the first Segal morphism is isomorphic to `a`. -/
  fst : ImageIso hA (SegalGamma.segalMorphism 2 0) pair a
  /-- Its image under the second Segal morphism is isomorphic to `b`. -/
  snd : ImageIso hA (SegalGamma.segalMorphism 2 1) pair b
  /-- Its image under the fold map is isomorphic to `c`. -/
  fold : ImageIso hA (SegalGamma.ofFun ![1, 1]) pair c

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (hA : IsSymmetricMonoidal A)

/-- The functor that a morphism `f` of `Γ` gives on the 1-morphisms of the homotopy 2-categories of
a symmetric monoidal n-fold Segal space, `n ≥ 2`. -/
noncomputable def mapHom {l m : SegalGamma} (f : l ⟶ m) (p p' : (A.obj l).Obj) :
    ((⟨p⟩ : HomotopyBicategory (A.obj l) (hA.1 l)) ⟶ ⟨p'⟩) ⥤
      ((⟨objMap (A.map f) p⟩ : HomotopyBicategory (A.obj m) (hA.1 m)) ⟶ ⟨objMap (A.map f) p'⟩) :=
  let F : HomotopyBicategory (A.obj l) (hA.1 l) ⥤ᵖ HomotopyBicategory (A.obj m) (hA.1 m) :=
    (homotopyBicategories A hA.1).map f
  F.mapFunctor ⟨p⟩ ⟨p'⟩

/-- An equivalence of the homotopy 2-category whose class is a given isomorphism of the homotopy
category. -/
noncomputable def ImageIso.equivalence {m : SegalGamma} {f : m ⟶ (1 : ℕ)} {p : (A.obj m).Obj}
    {x : (A.obj (1 : ℕ)).Obj} (i : ImageIso hA f p x) :
    {e : Bicategory.Equivalence
      (⟨objMap (A.map f) p⟩ : HomotopyBicategory (A.obj (1 : ℕ)) (hA.1 _)) ⟨x⟩ //
        SSet.π₀.mk (HomotopyBicategory.Hom.arrow e.hom) = i.hom} :=
  Classical.indefiniteDescription _ (exists_equivalence_hom_eq (hA.1 _) i)

/-- Let a morphism of `Γ` send the objects `p` and `p'` to objects isomorphic to `x` and `x'`. The
functor from the 1-morphisms from `p` to `p'` to those from `x` to `x'`: the image, composed with
equivalences that represent the isomorphisms. -/
noncomputable def homFunctor {m : SegalGamma} {f : m ⟶ (1 : ℕ)} {p p' : (A.obj m).Obj}
    {x x' : (A.obj (1 : ℕ)).Obj} (i : ImageIso hA f p x) (i' : ImageIso hA f p' x') :
    ((⟨p⟩ : HomotopyBicategory (A.obj m) (hA.1 m)) ⟶ ⟨p'⟩) ⥤
      ((⟨x⟩ : HomotopyBicategory (A.obj (1 : ℕ)) (hA.1 _)) ⟶ ⟨x'⟩) :=
  mapHom hA f p p' ⋙ precomp _ (i.equivalence hA).1.inv ⋙ postcomp _ (i'.equivalence hA).1.hom

/-- The Segal morphisms give an equivalence from the 1-morphisms of `A⟨m⟩` to the families of
1-morphisms of `A⟨1⟩`. -/
theorem isEquivalence_pi'_mapHom (m : ℕ) (p p' : (A.obj m).Obj) :
    (Functor.pi' fun i => mapHom hA (SegalGamma.segalMorphism m i) p p').IsEquivalence :=
  isEquivalence_pi'_mapFunctor (hX := hA.1 m) (hY := fun _ => hA.1 (1 : ℕ))
    (fun i => A.map (SegalGamma.segalMorphism m i)) (hA.2 m) ⟨p⟩ ⟨p'⟩

namespace TensorWitness

variable {hA} {a b c a' b' c' : (A.obj (1 : ℕ)).Obj}

/-- The two Segal morphisms give an equivalence from the 1-morphisms of `A⟨2⟩` to the pairs of
1-morphisms of `A⟨1⟩`. -/
theorem isEquivalence_homFunctor (t : TensorWitness hA a b c) (t' : TensorWitness hA a' b' c') :
    ((homFunctor hA t.fst t'.fst).prod' (homFunctor hA t.snd t'.snd)).IsEquivalence :=
  isEquivalence_prod'_comp (isEquivalence_prod' _ (isEquivalence_pi'_mapHom hA 2 t.pair t'.pair))
    (isEquivalence_precomp_comp_postcomp _ _) (isEquivalence_precomp_comp_postcomp _ _)

/-- The **tensor product of 1-morphisms** in the symmetric monoidal 2-category that a symmetric
monoidal n-fold Segal space `A`, `n ≥ 2`, has as its homotopy 2-category. Let `c` be a tensor
product of `a` and `b`, and `c'` one of `a'` and `b'`, by objects `p` and `p'` of `A⟨2⟩`. The two
Segal morphisms give an equivalence from the category of 1-morphisms from `p` to `p'` to the pairs
of a 1-morphism from `a` to `a'` and one from `b` to `b'`. The tensor product is the inverse of this
equivalence followed by the functor of the fold map to the 1-morphisms from `c` to `c'`. If `A` is
complete, it is the tensor product of the homotopy category on classes of 1-morphisms.

See more: schommer-pries-tori-detect-invertibility p.7
See more: calaque-scheimbauer-infinity-n-cobordisms p.22
Convention: the source inverts the Segal equivalence on the homotopy category; here this is done on the categories of 1-morphisms of the homotopy 2-categories; quasi-inverses and equivalences that represent isomorphisms are chosen, and others give isomorphic functors. -/
noncomputable def tensorHom (t : TensorWitness hA a b c) (t' : TensorWitness hA a' b' c') :
    ((⟨a⟩ : HomotopyBicategory (A.obj (1 : ℕ)) (hA.1 _)) ⟶ ⟨a'⟩) ×
        ((⟨b⟩ : HomotopyBicategory (A.obj (1 : ℕ)) (hA.1 _)) ⟶ ⟨b'⟩) ⥤
      ((⟨c⟩ : HomotopyBicategory (A.obj (1 : ℕ)) (hA.1 _)) ⟶ ⟨c'⟩) :=
  have := t.isEquivalence_homFunctor t'
  ((homFunctor hA t.fst t'.fst).prod' (homFunctor hA t.snd t'.snd)).inv ⋙
    homFunctor hA t.fold t'.fold

end TensorWitness

end Published2.GammaTensor
