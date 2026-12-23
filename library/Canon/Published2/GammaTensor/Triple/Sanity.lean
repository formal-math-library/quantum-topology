import Canon.Lemmas.Links2.GammaTensor.Triple
import Canon.Published2.GammaTensor.Sanity
import Canon.Published2.GammaTensor.Triple

/-!
# Tests for tensor products of three objects

Any three objects have a tensor product. In a symmetric monoidal Segal space an object is one
exactly when it is isomorphic to `(a ⊗ b) ⊗ c` in the symmetric monoidal homotopy category. In a
commutative monoid, a symmetric monoidal category with only identity morphisms, the tensor product
of three elements is their sum.
-/

namespace Published2.GammaTensorTripleTests

universe u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie GammaTensor
open GammaTensorTests MonoidalCategory

/-- Any three objects of a symmetric monoidal Segal space have a tensor product. -/
theorem exists_tripleWitness {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (hA : IsSymmetricMonoidal A) (a b c : (A.obj (1 : ℕ)).Obj) :
    ∃ ab bc abc, Nonempty (TripleWitness hA a b c ab bc abc) := by
  obtain ⟨p, hp⟩ := exists_factors hA ![a, b, c]
  exact ⟨_, _, _, ⟨p, (hp 0).some, (hp 1).some, (hp 2).some, .refl _, .refl _, .refl _⟩⟩

/-- The objects `ab`, `bc` and `abc` are tensor products of `a`, `b` and `c` exactly when they are
isomorphic to `a ⊗ b`, `b ⊗ c` and `(a ⊗ b) ⊗ c` in the symmetric monoidal homotopy category. -/
theorem nonempty_tripleWitness_iff {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}
    [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    (I : InducedComparisons A) (a b c ab bc abc : (A.obj (1 : ℕ)).Obj) :
    Nonempty (TripleWitness I.isSymmetricMonoidal a b c ab bc abc) ↔
      Nonempty (hoCat.mk a ⊗ hoCat.mk b ≅ hoCat.mk ab) ∧
        Nonempty (hoCat.mk b ⊗ hoCat.mk c ≅ hoCat.mk bc) ∧
          Nonempty ((hoCat.mk a ⊗ hoCat.mk b) ⊗ hoCat.mk c ≅ hoCat.mk abc) := by
  refine ⟨fun ⟨p⟩ => ⟨⟨tensorIso I p.first⟩, ⟨tensorIso I p.last⟩,
    ⟨whiskerRightIso (tensorIso I p.first) _ ≪≫ tensorIso I p.left⟩⟩, fun ⟨⟨i⟩, ⟨j⟩, ⟨k⟩⟩ => ?_⟩
  obtain ⟨ab', bc', abc', ⟨p⟩⟩ := exists_tripleWitness I.isSymmetricMonoidal a b c
  have := FirstHoCat.isEquivalence_toHoCat (h := isSegalSpace_zeroSlice
    (I.isSymmetricMonoidal.1 (1 : ℕ)))
  exact ⟨p.triple, p.one, p.two, p.three,
    p.foldFirst ≪≫ FirstHoCat.toHoCat.preimageIso ((tensorIso I p.first).symm ≪≫ i),
    p.foldLast ≪≫ FirstHoCat.toHoCat.preimageIso ((tensorIso I p.last).symm ≪≫ j),
    p.fold ≪≫ FirstHoCat.toHoCat.preimageIso ((tensorIso I p.left).symm ≪≫
      whiskerRightIso (tensorIso I p.first).symm _ ≪≫ k)⟩

section Monoid

variable {M : Type u} [AddCommMonoid M]

/-- In a commutative monoid a morphism of `Γ` to `⟨1⟩` adds the elements that it sends to `1`. -/
theorem objMap_map_ofFun {n m : ℕ} (g : Fin m → Fin 2) (x : Fin m → M) :
    objMap (((gammaConst n).obj (AddCommMonCat.of M)).map (SegalGamma.ofFun g)) x =
      gammaConst.ofElement _ _ (∑ i, if g i = 1 then x i else 0) :=
  funext fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl

/-- In a commutative monoid, a symmetric monoidal category with only identity morphisms, the tensor
products of three elements are their sums. -/
theorem nonempty_tripleWitness_gammaConst_iff (n : ℕ) (a b c ab bc abc : M) :
    Nonempty (TripleWitness (isSymmetricMonoidalComplete_gammaConst (n + 1) M).1
      (gammaConst.ofElement _ _ a) (gammaConst.ofElement _ _ b) (gammaConst.ofElement _ _ c)
      (gammaConst.ofElement _ _ ab) (gammaConst.ofElement _ _ bc)
      (gammaConst.ofElement _ _ abc)) ↔ ab = a + b ∧ bc = b + c ∧ abc = a + b + c := by
  constructor
  · rintro ⟨p⟩
    have h := (nonempty_tensorWitness_gammaConst_iff n a b ab).1 ⟨p.first⟩
    exact ⟨h, (nonempty_tensorWitness_gammaConst_iff n b c bc).1 ⟨p.last⟩,
      h ▸ (nonempty_tensorWitness_gammaConst_iff n ab c abc).1 ⟨p.left⟩⟩
  · rintro ⟨rfl, rfl, rfl⟩
    have h (g : Fin 3 → Fin 2) {x : M} (hx : ∑ i, (if g i = 1 then ![a, b, c] i else 0) = x) :
        objMap (((gammaConst (n + 1)).obj (AddCommMonCat.of M)).map (SegalGamma.ofFun g))
          ![a, b, c] = gammaConst.ofElement _ _ x :=
      hx ▸ objMap_map_ofFun g _
    exact ⟨![a, b, c], .ofEq (gammaConst_map_segalMorphism 3 0 _ _ _),
      .ofEq (gammaConst_map_segalMorphism 3 1 _ _ _),
      .ofEq (gammaConst_map_segalMorphism 3 2 _ _ _),
      .ofEq (h _ (by simp [Fin.sum_univ_three])), .ofEq (h _ (by simp [Fin.sum_univ_three])),
      .ofEq (h _ (by simp [Fin.sum_univ_three]))⟩

/-- In the natural numbers `7` is a tensor product of `1`, `2` and `4`, with the products `3` of `1`
and `2`, and `6` of `2` and `4`. -/
theorem nonempty_tripleWitness_one_two_four :
    Nonempty (TripleWitness (isSymmetricMonoidalComplete_gammaConst 1 ℕ).1
      (gammaConst.ofElement _ _ 1) (gammaConst.ofElement _ _ 2) (gammaConst.ofElement _ _ 4)
      (gammaConst.ofElement _ _ 3) (gammaConst.ofElement _ _ 6) (gammaConst.ofElement _ _ 7)) :=
  (nonempty_tripleWitness_gammaConst_iff 0 1 2 4 3 6 7).2 ⟨rfl, rfl, rfl⟩

end Monoid

end Published2.GammaTensorTripleTests
