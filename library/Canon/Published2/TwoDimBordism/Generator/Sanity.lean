/-
Tests for the generators of the oriented bordism category of dimension two.
-/
import Canon.Bordism.TwoDim.HandleElement
import Canon.Lemmas.Bordism.Dagger
import Canon.Lemmas.Bordism.ElementaryCobordism
import Canon.Lemmas.Bordism.ElementaryCount
import Canon.Published2.TwoDimBordism.Generator

/-!
# Tests for `Canon.Published2.TwoDimBordism.Generator`

What is a generator: every bordism with the standard planar model of the disc or of the pair of
pants represents one, and so does its reverse.

What is none: no morphism from an object to itself is a generator, in particular not the identity
of the circle and not the exchange of two circles; between two given objects there is at most one
generator, so the disc with a handle, which has the source and the target of the disc, is none.

The link with the elementary cobordisms of the library: these are the morphisms obtained from the
generators by adding cylinders.

Generation: every morphism is obtained from the generators and the classes of the
orientation-preserving diffeomorphisms by composition and disjoint union.
-/

namespace Published2.TwoDimBordism.GeneratorSanity

open CategoryTheory MonoidalCategory BordismB
open scoped Manifold ContDiff

variable {X Y : ClosedOrientedManifold 1}

/-! ### Generators -/

/-- A bordism with the standard disc model represents a generator, and so does its reverse. -/
theorem isGenerator_of_isStandardDisc {W : BordismB (ClosedOrientedManifold.empty 1) circle}
    {ι : W.carrier → ℂ} (h : IsStandardDisc W ι) :
    IsGenerator (Hom.mk W) ∧ IsGenerator (Hom.mk W.reverse) := by
  rw [Hom.mk_eq_mk h.equiv_disc, Hom.mk_eq_mk (reverse_equiv_reverse_iff.2 h.equiv_disc)]
  exact ⟨.disc, .cap⟩

/-- A bordism with the standard pair of pants model represents a generator, and so does its
reverse. -/
theorem isGenerator_of_isStandardPants {W : BordismB (circle.sum circle) circle}
    {ι : W.carrier → ℂ} (h : IsStandardPants W ι) :
    IsGenerator (Hom.mk W) ∧ IsGenerator (Hom.mk W.reverse) := by
  rw [Hom.mk_eq_mk h.equiv_pants, Hom.mk_eq_mk (reverse_equiv_reverse_iff.2 h.equiv_pants)]
  exact ⟨.pants, .copants⟩

/-- The reverse of a generator is a generator. -/
theorem isGenerator_reverse {f : X ⟶ Y} (hf : IsGenerator f) :
    IsGenerator (Hom.reverse f : Y ⟶ X) := by
  cases hf with
  | pants => exact .copants
  | disc => exact .cap
  | copants => exact reverse_mk_pants ▸ (Hom.reverse_reverse (Hom.mk pants)).symm ▸ .pants
  | cap => exact reverse_mk_disc ▸ (Hom.reverse_reverse (Hom.mk disc)).symm ▸ .disc

/-! ### The elementary cobordisms -/

/-- Every generator is an elementary cobordism. -/
theorem isElementary_of_isGenerator {f : X ⟶ Y} (hf : IsGenerator f) : Hom.IsElementary f := by
  cases hf with
  | pants => exact .pants
  | disc => exact .disc
  | copants => exact .copants
  | cap => exact .cap

/-- The elementary cobordisms are obtained from the generators by adding cylinders: they form
the smallest class of morphisms that contains the generators and contains with `f` the disjoint
unions of `f` with identities on the left and on the right. -/
theorem isElementary_iff (f : X ⟶ Y) : Hom.IsElementary f ↔
    ∀ P : MorphismProperty (ClosedOrientedManifold 1), IsGenerator ≤ P →
      (∀ ⦃A B : ClosedOrientedManifold 1⦄ (C : ClosedOrientedManifold 1) (g : A ⟶ B), P g →
        P (C ◁ g) ∧ P (g ▷ C)) → P f := by
  constructor
  · intro hf P hP hwhisker
    induction hf with
    | cap => exact hP _ .cap
    | disc => exact hP _ .disc
    | copants => exact hP _ .copants
    | pants => exact hP _ .pants
    | whiskerLeft C _ ih => exact (hwhisker C _ ih).1
    | whiskerRight _ C ih => exact (hwhisker C _ ih).2
  · exact fun h => h (fun _ _ g => Hom.IsElementary g) (fun _ _ _ => isElementary_of_isGenerator)
      fun _ _ C _ hg => ⟨hg.whiskerLeft C, hg.whiskerRight C⟩

/-! ### Morphisms that are no generators -/

/-- No morphism from an object to itself is a generator. -/
theorem not_isGenerator_endo (f : X ⟶ X) : ¬ IsGenerator f :=
  fun hf => Hom.not_isElementary_of_endo f (isElementary_of_isGenerator hf)

/-- The cylinder over the circle is no generator. -/
theorem not_isGenerator_id : ¬ IsGenerator (𝟙 circle) :=
  not_isGenerator_endo _

/-- The exchange of two circles is no generator. -/
theorem not_isGenerator_braiding : ¬ IsGenerator (β_ circle circle).hom :=
  not_isGenerator_endo (X := circle ⊗ circle) _

/-- Between two given objects there is at most one generator. -/
theorem eq_of_isGenerator {f g : X ⟶ Y} (hf : IsGenerator f) (hg : IsGenerator g) : f = g := by
  obtain ⟨Z, hZ⟩ := TQFT.exists_finrank_obj_circle_eq_two
  have h₀ : Module.finrank ℚ (Z.obj (ClosedOrientedManifold.empty 1)) = 1 :=
    TQFT.finrank_obj_unit Z
  have h₂ : Module.finrank ℚ (Z.obj (circle.sum circle)) = 4 := by
    rw [← ClosedOrientedManifold.tensorObj_eq, TQFT.finrank_obj_tensor, hZ]
  have key : ∀ {A B : ClosedOrientedManifold 1} {h : A ⟶ B}, IsGenerator h →
      ∀ {A' B' : ClosedOrientedManifold 1} {h' : A' ⟶ B'}, IsGenerator h' →
        Module.finrank ℚ (Z.obj A) = Module.finrank ℚ (Z.obj A') →
        Module.finrank ℚ (Z.obj B) = Module.finrank ℚ (Z.obj B') → HEq h h' := by
    intro A B h hh A' B' h' hh' hA hB
    cases hh <;> cases hh' <;> first
      | rfl
      | simp only [h₀, h₂, hZ, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, Nat.reduceEqDiff]
          at hA hB
  exact eq_of_heq (key hf hg rfl rfl)

/-- The disc with a handle, glued from the disc, the reversed pair of pants and the pair of pants,
is no generator. -/
theorem not_isGenerator_handleBordism : ¬ IsGenerator handleBordism := by
  open Functor.LaxMonoidal Functor.OplaxMonoidal TensorProduct in
  intro h
  have e : handleBordism = Hom.mk disc := eq_of_isGenerator h .disc
  obtain ⟨Z, φ, hmul, hunit, -, hcomul⟩ := TQFT.exists_basis_weighted ℚ (ι := Fin 1)
    fun _ => Units.mk0 2 two_ne_zero
  have h₁ : ε Z.toFunctor ≫ Z.map handleBordism =
      (ε Z.toFunctor ≫ Z.map (Hom.mk disc)) ≫
        (Z.map (Hom.mk copants) ≫ δ Z.toFunctor circle circle) ≫
          (μ Z.toFunctor circle circle ≫ Z.map (Hom.mk pants)) := by
    simp only [handleBordism, Functor.map_comp, Category.assoc, Functor.Monoidal.δ_μ_assoc]
  have h₂ : Z.circleUnit 1 = Z.circleMul (Z.circleComul (Z.circleUnit 1)) := by
    change (ε Z.toFunctor ≫ Z.map (Hom.mk disc)).hom 1 = _
    rw [← e, h₁]
    rfl
  rw [hunit, Fin.sum_univ_one, hcomul, map_smul, hmul, if_pos rfl] at h₂
  have h₃ := congrArg (fun v => φ.repr v 0) h₂
  simp at h₃

/-! ### Generation -/

/-- The generators generate: a class of morphisms which contains the generators and the classes
of the orientation-preserving diffeomorphisms, among them the identities and the exchanges, and
which is closed under composition and disjoint union, contains every morphism. -/
theorem induction_isGenerator {P : MorphismProperty (ClosedOrientedManifold 1)}
    (hP : IsGenerator ≤ P)
    (hdiffeo : ∀ ⦃A B : ClosedOrientedManifold 1⦄ (φ : A.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ B.carrier)
      (hφ : A.orientation.Preserves B.orientation φ), P (Hom.ofDiffeo φ hφ : A ⟶ B))
    (hcomp : ∀ ⦃A B C : ClosedOrientedManifold 1⦄ (f : A ⟶ B) (g : B ⟶ C), P f → P g → P (f ≫ g))
    (hsum : ∀ ⦃A B A' B' : ClosedOrientedManifold 1⦄ (f : A ⟶ B) (g : A' ⟶ B'),
      P f → P g → P (f ⊗ₘ g)) (f : X ⟶ Y) : P f := by
  refine Hom.induction_isElementary (p := fun {A B} g => P g) (fun {A B} g hg => ?_)
    (fun φ hφ => hdiffeo φ hφ) (fun g h => hcomp g h) f
  refine (isElementary_iff g).1 hg P hP fun A B C h hh => ?_
  have hC : P (𝟙 C) := by
    have := hdiffeo (Diffeomorph.refl (𝓡 1) C.carrier ∞) (BordismB.preserves_refl C)
    rwa [Hom.ofDiffeo_refl] at this
  rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id]
  exact ⟨hsum _ _ hC hh, hsum _ _ hh hC⟩

end Published2.TwoDimBordism.GeneratorSanity
