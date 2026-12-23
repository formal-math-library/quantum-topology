import Canon.Lemmas.Links2.GammaTensor.Triple

/-!
# The associativity of the tensor product in a symmetric monoidal Segal space

In a symmetric monoidal n-fold Segal space `A` an object of `A⟨3⟩` has three factors. For two such
objects `p` and `p'`, the 1-morphisms from `p` to `p'` are equivalent to the triples of 1-morphisms
between the factors. On their images both `(f ⊗ g) ⊗ h` and `f ⊗ (g ⊗ h)` are the image under the
fold map, and this makes them isomorphic.

## Main definitions

* `Published2.GammaTensor.TripleWitness.IsAssociator`: the natural transformation that is the
  associativity isomorphism.
* `Published2.GammaTensor.TripleWitness.associator`: the associativity isomorphism.
-/

universe u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie StatementNotions

namespace Published2.GammaTensor

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {hA : IsSymmetricMonoidal A}
  {a b c ab bc abc a₂ b₂ c₂ ab₂ bc₂ abc₂ : (A.obj (1 : ℕ)).Obj}

/-- On the images of the 1-morphisms of `A⟨2⟩` the tensor product is the image under the fold map.
-/
noncomputable def TensorWitness.foldIso (t : TensorWitness hA a b c)
    (t₂ : TensorWitness hA a₂ b₂ c₂) :
    (homFunctor hA t.fst t₂.fst).prod' (homFunctor hA t.snd t₂.snd) ⋙ t.tensorHom t₂ ≅
      homFunctor hA t.fold t₂.fold :=
  let F := (homFunctor hA t.fst t₂.fst).prod' (homFunctor hA t.snd t₂.snd)
  have : F.IsEquivalence := t.isEquivalence_homFunctor t₂
  (Functor.associator F F.inv _).symm ≪≫
    Functor.isoWhiskerRight F.asEquivalence.unitIso.symm _ ≪≫ Functor.leftUnitor _

namespace TripleWitness

variable (p : TripleWitness hA a b c ab bc abc) (p₂ : TripleWitness hA a₂ b₂ c₂ ab₂ bc₂ abc₂)

/-- The functor from the 1-morphisms of `A⟨3⟩` to the triples of 1-morphisms between the factors. -/
noncomputable def factors :=
  ((homFunctor hA p.one p₂.one).prod' (homFunctor hA p.two p₂.two)).prod'
    (homFunctor hA p.three p₂.three)

/-- It is an equivalence. -/
theorem isEquivalence_factors : (p.factors p₂).IsEquivalence :=
  isEquivalence_prod'_prod'_comp
    (isEquivalence_prod'_prod' _ (isEquivalence_pi'_mapHom hA 3 p.triple p₂.triple))
    (isEquivalence_precomp_comp_postcomp _ _) (isEquivalence_precomp_comp_postcomp _ _)
    (isEquivalence_precomp_comp_postcomp _ _)

/-- On the factors of a 1-morphism of `A⟨3⟩` the product `(f ⊗ g) ⊗ h` is its image under the fold
map. -/
noncomputable def leftIso :
    p.factors p₂ ⋙ (p.first.tensorHom p₂.first).prod (𝟭 _) ⋙ p.left.tensorHom p₂.left ≅
      homFunctor hA p.fold p₂.fold :=
  leftCompIso
      (eqToIso (homFunctor_map_comp hA (SegalGamma.hom_ext (by decide)) p.one p₂.one))
      (eqToIso (homFunctor_map_comp hA (SegalGamma.hom_ext (by decide)) p.two p₂.two))
      (eqToIso (homFunctor_map_comp hA (SegalGamma.hom_ext (by decide)) p.three p₂.three))
      (p.first.foldIso p₂.first)
      (eqToIso ((homFunctor_map_comp hA (SegalGamma.hom_ext (by decide)) p.foldFirst
        p₂.foldFirst).symm.trans (homFunctor_map_comp hA (SegalGamma.hom_ext (by decide))
          p.foldFirst p₂.foldFirst)))
      (p.left.foldIso p₂.left) ≪≫
    eqToIso (homFunctor_map_comp hA (SegalGamma.hom_ext (by decide)) p.fold p₂.fold).symm

/-- On the factors of a 1-morphism of `A⟨3⟩` the product `f ⊗ (g ⊗ h)` is its image under the fold
map. -/
noncomputable def rightIso :
    p.factors p₂ ⋙ prod.associator _ _ _ ⋙ (𝟭 _).prod (p.last.tensorHom p₂.last) ⋙
        p.right.tensorHom p₂.right ≅
      homFunctor hA p.fold p₂.fold :=
  rightCompIso
      (eqToIso (homFunctor_map_comp hA (SegalGamma.hom_ext (by decide)) p.one p₂.one))
      (eqToIso (homFunctor_map_comp hA (SegalGamma.hom_ext (by decide)) p.two p₂.two))
      (eqToIso (homFunctor_map_comp hA (SegalGamma.hom_ext (by decide)) p.three p₂.three))
      (p.last.foldIso p₂.last)
      (eqToIso ((homFunctor_map_comp hA (SegalGamma.hom_ext (by decide)) p.foldLast
        p₂.foldLast).symm.trans (homFunctor_map_comp hA (SegalGamma.hom_ext (by decide))
          p.foldLast p₂.foldLast)))
      (p.right.foldIso p₂.right) ≪≫
    eqToIso (homFunctor_map_comp hA (SegalGamma.hom_ext (by decide)) p.fold p₂.fold).symm

/-- Let `(f ⊗ g) ⊗ h ⟶ f ⊗ (g ⊗ h)` be a natural transformation of the tensor products of three
1-morphisms in a symmetric monoidal n-fold Segal space `A`, `n ≥ 2`. It is the **associativity
isomorphism** if, on the factors `f`, `g`, `h` of each 1-morphism `u` of `A⟨3⟩`, it is the composite
of the two isomorphisms with the image of `u` under the fold map from `⟨3⟩` to `⟨1⟩`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22
Convention: on the categories of 1-morphisms of the homotopy 2-categories, where the source takes the homotopy category; the objects of A⟨3⟩ between which the 1-morphisms run are given. -/
def IsAssociator (α : (p.first.tensorHom p₂.first).prod (𝟭 _) ⋙ p.left.tensorHom p₂.left ⟶
      prod.associator _ _ _ ⋙ (𝟭 _).prod (p.last.tensorHom p₂.last) ⋙
        p.right.tensorHom p₂.right) : Prop :=
  ∀ u, α.app ((p.factors p₂).obj u) = (p.leftIso p₂).hom.app u ≫ (p.rightIso p₂).inv.app u

/-- The **associativity isomorphism** `(f ⊗ g) ⊗ h ≅ f ⊗ (g ⊗ h)` of the tensor product of
1-morphisms in a symmetric monoidal n-fold Segal space `A`, `n ≥ 2`, natural in `f`, `g` and `h`. On
the factors of a 1-morphism of `A⟨3⟩` both sides are its image under the fold map from `⟨3⟩` to
`⟨1⟩`, and every triple `(f, g, h)` consists of such factors, up to isomorphism.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22
Convention: on the categories of 1-morphisms of the homotopy 2-categories, where the source takes the homotopy category; the objects of A⟨3⟩ between which the 1-morphisms run are given. -/
noncomputable def associator :
    (p.first.tensorHom p₂.first).prod (𝟭 _) ⋙ p.left.tensorHom p₂.left ≅
      prod.associator _ _ _ ⋙ (𝟭 _).prod (p.last.tensorHom p₂.last) ⋙
        p.right.tensorHom p₂.right :=
  isoOfComp (p.factors p₂) (p.isEquivalence_factors p₂) (p.leftIso p₂ ≪≫ (p.rightIso p₂).symm)

/-- On the factors `f`, `g`, `h` of a 1-morphism `u` of `A⟨3⟩`, the associativity isomorphism
identifies `(f ⊗ g) ⊗ h` with `f ⊗ (g ⊗ h)` by the image of `u` under the fold map. -/
theorem associator_hom_app_factors (u) : (p.associator p₂).hom.app ((p.factors p₂).obj u) =
    (p.leftIso p₂).hom.app u ≫ (p.rightIso p₂).inv.app u :=
  isoOfComp_hom_app _ (p.isEquivalence_factors p₂) _ u

end TripleWitness

end Published2.GammaTensor
