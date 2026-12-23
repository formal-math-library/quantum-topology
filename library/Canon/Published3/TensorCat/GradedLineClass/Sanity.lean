/-
Tests for the classes and the products of the graded lines.
-/
import Canon.Lemmas.Links3.TensorCat.LineTensor
import Canon.Published3.TensorCat.GradedLineClass
import Canon.TensorCat.VecG.Untwisted

namespace Published3.GradedLineClassSanity

universe u v

open CategoryTheory MonoidalCategory TensorCat groupCohomology

/-- Value. The class of an element of the group is that of the line in its degree. -/
theorem gradedLineClass_apply (k : Type) [Field k] {G : Type} [Group G] (ω : mulCocycles₃ G kˣ)
    (g : G) [Simple (gradedLine k ω g)] :
    gradedLineClass k ω g = SimpleClass.mk (gradedLine k ω g) :=
  VecG.simpleClassEquiv_apply k ω g

/-- The source's case. In the category `Vec_G` of graded vector spaces with trivial associativity
every simple object is the line of exactly one element of the group. -/
theorem existsUnique_iso_gradedLine (k : Type u) [Field k] (G : Type v) [Group G]
    (X : UntwistedVecG k G) [hX : Simple X] :
    ∃! g : G, Nonempty (X ≅ (gradedLine k 1 g : UntwistedVecG k G)) := by
  have : Simple (C := VecG k 1) X := hX
  have h (g : G) : Nonempty (X ≅ (gradedLine k 1 g : UntwistedVecG k G)) ↔
      gradedLineClass k (1 : mulCocycles₃ G kˣ) g = SimpleClass.mk (C := VecG k 1) X :=
    ⟨fun ⟨e⟩ => (SimpleClass.mk_eq_mk_iff _ _).2 ⟨e.symm⟩,
      fun e => ((SimpleClass.mk_eq_mk_iff _ _).1 e).map Iso.symm⟩
  simpa only [h] using (gradedLineClass k (1 : mulCocycles₃ G kˣ)).bijective.existsUnique _

section Field

variable (k : Type u) [Field k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)

/-- Property. There are as many classes of simple objects as elements of the group. -/
theorem card_simpleClass : Nat.card (SimpleClass (VecG k ω)) = Nat.card G :=
  (Nat.card_congr (gradedLineClass k ω)).symm

end Field

section Ring

variable (k : Type u) [CommRing k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)

/-- Property. The two ways to multiply three lines differ by the value of the cocycle, formula
(2.19) of the source. -/
theorem associator_hom_comp_gradedLineTensor (g h m : G) :
    (α_ (gradedLine k ω g) (gradedLine k ω h) (gradedLine k ω m)).hom ≫
        gradedLine k ω g ◁ (gradedLineTensor k ω h m).hom ≫ (gradedLineTensor k ω g (h * m)).hom =
      (ω.1 g h m : k) • ((gradedLineTensor k ω g h).hom ▷ gradedLine k ω m ≫
        (gradedLineTensor k ω (g * h) m).hom ≫
          eqToHom (congrArg (gradedLine k ω) (mul_assoc g h m))) :=
  Links.TensorCat.associator_hom_comp_lineTensor k ω 1 g h m

end Ring

/-- Property. The product with the unit line is the left unitor times a value of the cocycle, as in
Exercise 2.3.9 of the source. -/
theorem gradedLineTensor_one_left (k : Type) [CommRing k] {G : Type} [Group G]
    (ω : mulCocycles₃ G kˣ) (g : G) :
    (gradedLineTensor k ω 1 g).hom ≫ eqToHom (congrArg (gradedLine k ω) (one_mul g)) =
      (ω.1 1 1 g : k) • (λ_ (gradedLine k ω g)).hom :=
  (Links.TensorCat.lineTensor_one_left k ω 1 g).trans
    (congrArg (· • _) (by rw [Units.val_one, one_mul]))

/-- Value. The product of lines is the line in the product of the degrees, not in another order: in
the symmetric group on three letters the lines of two transpositions have the product `δ_{gh}`. -/
theorem not_nonempty_iso_swap (ω : mulCocycles₃ (Equiv.Perm (Fin 3)) ℚˣ) :
    ¬Nonempty (gradedLine ℚ ω (Equiv.swap 0 1) ⊗ gradedLine ℚ ω (Equiv.swap 1 2) ≅
      gradedLine ℚ ω (Equiv.swap 1 2 * Equiv.swap 0 1)) := by
  rintro ⟨e⟩
  have h := VecG.single_iso_iff.mp ⟨(gradedLineTensor ℚ ω _ _).symm ≪≫ e⟩
  exact absurd h (by decide)

end Published3.GradedLineClassSanity
