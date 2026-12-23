import Canon.Lemmas.Links3.Braid.EvaluateBraid
import Canon.Lemmas.Links3.Braid.PointedBraid
import Canon.Published3.Braid.PermutationIso

/-!
# Tests for the isomorphisms of positive permutation braids

* The identity acts trivially, the exchange of two factors is their braiding, and the isomorphisms
  compose when the numbers of inversions add.
* In the pointed category of a bicharacter the isomorphism is the product of the scalars of the
  pairs of places that the permutation reverses, each once.
* The components of the natural isomorphism are the isomorphisms of the objects.
-/

namespace Published3.PermutationIso

section General

universe w v u

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The braid of the identity permutation acts as the identity. -/
theorem permIso_one {n : ℕ} (X : Fin n → C) : permIso 1 X = Iso.refl (Anyon.chargeObj X) := by
  ext
  have h : Hecke.positivePermBraid (1 : Equiv.Perm (Fin n)) = 1 := by
    cases n with
    | zero => rfl
    | succ m => exact Garside.Perm.permBraid_one (Braid.braidRel_σ m)
  exact (Anyon.braidMor_congr h X X (comp_toPerm 1 X)).trans (Anyon.braidMor_one X _)

/-- The braid of the exchange of two factors acts by their braiding. -/
theorem permIso_two (X Y : C) : (permIso (Equiv.swap 0 1) ![X, Y]).hom =
    (α_ X Y (𝟙_ C)).inv ≫ (β_ X Y).hom ▷ 𝟙_ C ≫ (α_ Y X (𝟙_ C)).hom := by
  have h : Hecke.positivePermBraid (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) =
      Braid.BraidGroup.σ (n := 2) 0 :=
    Garside.Perm.permBraid_adjSwap (Braid.braidRel_σ 1) 0
  obtain ⟨_, e⟩ := Anyon.braidMor_σ (N := 2) 0 ![X, Y] (![X, Y] ∘ (Equiv.swap 0 1).symm)
    (h ▸ comp_toPerm (Equiv.swap 0 1) ![X, Y])
  exact ((Anyon.braidMor_congr h _ _ (comp_toPerm (Equiv.swap 0 1) ![X, Y])).trans e).trans
    (Category.comp_id _)

/-- The braids of two permutations act one after the other as the braid of the product, when the
numbers of inversions add. -/
theorem permIso_mul {n : ℕ} (π ρ : Equiv.Perm (Fin n)) (X : Fin n → C)
    (h : Garside.Perm.invCount (π * ρ) = Garside.Perm.invCount π + Garside.Perm.invCount ρ) :
    (permIso (π * ρ) X).hom = (permIso ρ X).hom ≫ (permIso π (X ∘ ρ.symm)).hom := by
  have h1 : Hecke.positivePermBraid (π * ρ) =
      Hecke.positivePermBraid π * Hecke.positivePermBraid ρ := by
    cases n with
    | zero => rfl
    | succ m => exact Garside.Perm.permBraid_mul (Braid.braidRel_σ m) h
  exact (Anyon.braidMor_congr h1 _ _ (comp_toPerm (π * ρ) X)).trans
    (Anyon.braidMor_mul _ _ _ _ _ (comp_toPerm ρ X) (comp_toPerm π (X ∘ ρ.symm)) _)

/-- The component of the natural isomorphism at a family of objects is the isomorphism of these
objects. -/
theorem permNatIso_app {ι : Type w} {n : ℕ} (π : Equiv.Perm (Fin n)) (l : Fin n → ι) (X : ι → C) :
    ∃ (h : (tensorFunctor C l).obj X = Anyon.chargeObj (X ∘ l))
      (h' : Anyon.chargeObj ((X ∘ l) ∘ π.symm) = (tensorFunctor C (l ∘ π.symm)).obj X),
      (permNatIso C π l).hom.app X = eqToHom h ≫ (permIso π (X ∘ l)).hom ≫ eqToHom h' :=
  ⟨_, _, EvaluateBraid.braidMor_app X _ _ _ (comp_toPerm π _)⟩

omit [BraidedCategory C] in
/-- The functor of two labels sends a family of morphisms to the tensor product of two of them. -/
theorem tensorFunctor_map_two {ι : Type w} (a b : ι) {X Y : ι → C} (f : X ⟶ Y) :
    (tensorFunctor C ![a, b]).map f = f a ⊗ₘ f b ⊗ₘ 𝟙 (𝟙_ C) :=
  rfl

end General

section Pointed

open CategoryTheory MonoidalCategory TensorCat TensorCat.Pointed Garside.Perm

/-- In the pointed category of a bicharacter `b` the isomorphism of `π` is the product of the
scalars `b(x, y)` over the pairs of factors whose order `π` reverses. -/
theorem scalar_permIso {G R : Type*} [AddCommGroup G] [CommRing R] {b : Bicharacter G R} {n : ℕ}
    (π : Equiv.Perm (Fin n)) (X : Fin n → Pointed b) :
    scalar (permIso π X).hom = ∏ p ∈ inversions π, (b.toFun (X p.1).deg (X p.2).deg : R) :=
  PointedBraid.scalar_braidMor_positivePermBraid π X _ (comp_toPerm π X)

/-- Exchanging two objects of degree `1` of the category of the bicharacter `2 ^ (x y)` gives the
scalar `2`. -/
theorem scalar_permIso_exchange :
    scalar (permIso (Equiv.swap 0 1) ![(⟨1⟩ : Pointed bicharThree), ⟨1⟩]).hom = 2 := by
  rw [scalar_permIso]
  decide

/-- Moving the last of three factors to the front braids it with the two others, which are not
braided with each other. -/
theorem scalar_permIso_rotate :
    scalar (permIso (finRotate 3) ![(⟨1⟩ : Pointed bicharThree), ⟨1⟩, ⟨0⟩]).hom = 1 := by
  rw [scalar_permIso]
  decide

/-- Exchanging two factors twice is not the identity: two braids act one after the other as the
braid of the product only when the numbers of inversions add. -/
theorem scalar_permIso_exchange_twice :
    scalar ((permIso (Equiv.swap 0 1) ![(⟨1⟩ : Pointed bicharThree), ⟨1⟩]).hom ≫
      (permIso (Equiv.swap 0 1) _).hom) = 4 := by
  rw [scalar_comp, scalar_permIso, scalar_permIso]
  decide

/-- The natural isomorphism of the exchange of two labels, at objects of degree `1`. -/
theorem scalar_permNatIso_exchange :
    scalar ((permNatIso (Pointed bicharThree) (Equiv.swap 0 1) ![(), ()]).hom.app fun _ => ⟨1⟩) =
      2 := by
  obtain ⟨h, h', e⟩ := permNatIso_app (C := Pointed bicharThree) (Equiv.swap 0 1) ![(), ()]
    fun _ => ⟨1⟩
  rw [e, scalar_comp, scalar_comp, PointedBraid.scalar_eqToHom, PointedBraid.scalar_eqToHom,
    scalar_permIso]
  decide

end Pointed

end Published3.PermutationIso
