/-
Tests for central structures on monoidal functors.
-/
import Canon.CategoryTheory.Monoidal.CentralFunctor.Sanity
import Canon.Lemmas.Published5.BraidedCentral
import Canon.Lemmas.Published5.HalfBraiding
import Canon.Published5.CentralStructure

/-!
# Tests for central structures

The functor that forgets the half-braidings of the Drinfeld centre has a central structure, which
gives these half-braidings back, and a braided functor has one that consists of the braidings of its
target. On the identity of a braided category there is no other.

The lines graded by the integers, with the braiding `2 ^ (a * b)`, have the half-braiding `64` at the
degrees `2` and `3`. If the target has the braiding of another bicharacter, the half-braidings at the
lines of the source remain those of the source.

A homomorphism from a commutative monoid, as a functor of monoidal categories with only identity
morphisms, has a central structure exactly if its values are central. So the homomorphism from the
integers to the permutations of three letters that takes `1` to a transposition has none.
-/

noncomputable section

namespace Published5.CentralStructure

open CategoryTheory MonoidalCategory GradedLines BraidedCategory

universe v₁ v₂ u₁ u₂

section Examples

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]

variable (C) in
/-- The functor that forgets the half-braidings has a central structure, which consists of them. -/
theorem exists_halfBraiding_forget :
    ∃ s : CentralStructure (Center.forget C), ∀ Z Y, s.halfBraiding Z Y = Z.2.β Y :=
  ⟨{ centralFunctor := CentralFunctor.ofCenter C
     iso := (Center.forget C).leftUnitor
     isMonoidal_iso := inferInstanceAs (NatTrans.IsMonoidal (Center.forget C).leftUnitor.hom) },
    fun Z Y => Iso.ext <| by
      change 𝟙 Z.1 ▷ Y ≫ (Z.2.β Y).hom ≫ Y ◁ 𝟙 Z.1 = (Z.2.β Y).hom
      simp⟩

/-- A braided functor has a central structure, which consists of the braidings of its target. -/
theorem exists_halfBraiding_braided [BraidedCategory C] (F : B ⥤ C) [F.Braided] :
    ∃ s : CentralStructure F, ∀ X Y, s.halfBraiding X Y = β_ (F.obj X) Y :=
  ⟨ofBraided F, halfBraiding_ofBraided F⟩

/-- On the identity of a braided category there is no other. -/
theorem halfBraiding_id (s : CentralStructure (𝟭 B)) (X Y : B) : s.halfBraiding X Y = β_ X Y := by
  ext
  simpa using s.halfBraiding_μ X Y

/-- **Tensor categories**: if `F` is linear, so is the functor to the centre, once the half-braidings
are forgotten. -/
theorem exists_linear_forget {k : Type*} [Ring k] [Preadditive B] [Linear k B] [Preadditive C]
    [Linear k C] (F : B ⥤ C) [F.Monoidal] [F.Additive] [F.Linear k] (s : CentralStructure F) :
    ∃ _ : (s.centralFunctor.toCenter ⋙ Center.forget C).Additive,
      (s.centralFunctor.toCenter ⋙ Center.forget C).Linear k :=
  have := Functor.additive_of_iso s.iso.symm
  ⟨this, Functor.linear_of_iso k s.iso.symm⟩

end Examples

section Lines

/-- For the lines of integral degrees with the braiding `2 ^ (a * b)` the half-braiding is the scalar
`64` at the degrees `2` and `3`. -/
theorem exists_scalar_halfBraiding :
    ∃ s : CentralStructure (𝟭 (Lines (intBichar ratTwo))),
      Lines.scalar (s.halfBraiding (Lines.of _ 2) (Lines.of _ 3)).hom = 64 :=
  ⟨ofBraided _, by
    rw [halfBraiding_id]
    exact CentralFunctor.scalar_lines_σ_two_three⟩

/-- On the functor that keeps the degrees of lines, the half-braidings are those of the source. -/
theorem scalar_halfBraiding_rebraid {A : Type u₁} [AddCommMonoid A] {k : Type u₂} [CommRing k]
    (χ χ' : A →+ A →+ Additive kˣ) (s : CentralStructure (rebraid χ χ')) (X Y : Lines χ) :
    Lines.scalar (s.halfBraiding X ((rebraid χ χ').obj Y)).hom = braidUnit χ X.deg Y.deg := by
  have h := congrArg Lines.scalar (s.halfBraiding_μ X Y)
  simpa using h

end Lines

section Discrete

variable {A : Type u₁} [CommMonoid A] {M : Type u₂} [Monoid M] (φ : A →* M)

/-- A homomorphism with central values, as a functor to the Drinfeld centre. -/
def toCenter (h : ∀ a m, φ a * m = m * φ a) : Discrete A ⥤ Center (Discrete M) where
  obj a := ⟨⟨φ a.as⟩,
    { β m := Discrete.eqToIso (h a.as m.as)
      monoidal _ _ := Subsingleton.elim _ _
      naturality _ := Subsingleton.elim _ _ }⟩
  map f := ⟨Discrete.eqToHom (congrArg φ (Discrete.eq_of_hom f)), fun _ => Subsingleton.elim _ _⟩
  map_id _ := Center.ext _ _ (Subsingleton.elim _ _)
  map_comp _ _ := Center.ext _ _ (Subsingleton.elim _ _)

/-- It is a central functor. -/
def centralFunctorOfCommute (h : ∀ a m, φ a * m = m * φ a) :
    BraidedCategory.CentralFunctor (Discrete A) (Discrete M) where
  toCenter := toCenter φ h
  braided :=
    { toMonoidal := Functor.CoreMonoidal.toMonoidal
        { εIso := Center.isoMk ⟨Discrete.eqToHom φ.map_one.symm, fun _ => Subsingleton.elim _ _⟩
          μIso a b := Center.isoMk
            ⟨Discrete.eqToHom (φ.map_mul a.as b.as).symm, fun _ => Subsingleton.elim _ _⟩
          μIso_hom_natural_left _ _ := Center.ext _ _ (Subsingleton.elim _ _)
          μIso_hom_natural_right _ _ := Center.ext _ _ (Subsingleton.elim _ _)
          associativity _ _ _ := Center.ext _ _ (Subsingleton.elim _ _)
          left_unitality _ := Center.ext _ _ (Subsingleton.elim _ _)
          right_unitality _ := Center.ext _ _ (Subsingleton.elim _ _) }
      braided _ _ := Center.ext _ _ (Subsingleton.elim _ _) }

/-- **Central means central**: a homomorphism from a commutative monoid has a central structure
exactly if its values commute with everything. -/
theorem nonempty_monoidalFunctor_iff :
    Nonempty (CentralStructure (Discrete.monoidalFunctor φ)) ↔ ∀ a m, φ a * m = m * φ a :=
  ⟨fun ⟨s⟩ a m => Discrete.eq_of_hom (s.halfBraiding ⟨a⟩ ⟨m⟩).hom, fun h =>
    ⟨{ centralFunctor := centralFunctorOfCommute φ h
       iso := NatIso.ofComponents (fun _ => Iso.refl _) fun _ => Subsingleton.elim _ _
       isMonoidal_iso := ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩ }⟩⟩

/-- The homomorphism that takes `1` to a transposition of three letters has none. -/
theorem isEmpty_zpowersHom_swap :
    IsEmpty (CentralStructure (Discrete.monoidalFunctor
      (zpowersHom (Equiv.Perm (Fin 3)) (Equiv.swap 0 1)))) := by
  rw [← not_nonempty_iff, nonempty_monoidalFunctor_iff]
  intro h
  have := h (Multiplicative.ofAdd 1) (Equiv.swap 1 2)
  simp at this
  revert this
  decide

end Discrete

end Published5.CentralStructure

end
