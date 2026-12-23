import Canon.RepresentationTheory.GeometricLanglands.Foundations.DGCategory
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Limits.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Flat.TorsionFree

open CategoryTheory Limits

namespace DGCategorySanity

section Sections

open Grothendieck

variable {C D : Type} [Category.{0} C] [Category.{0} D]

/-- The lax section of the constant family at `D` given by a functor `G : C ⥤ D`. -/
def sectionOf (G : C ⥤ D) : LaxSection ((Functor.const C).obj (Cat.of D)) :=
  ⟨{ obj := fun c => ⟨c, G.obj c⟩
     map := fun {c c'} f => ⟨f, (G.map f : G.obj c ⟶ G.obj c')⟩
     map_id := fun c => Grothendieck.ext _ _ rfl (by
       simp only [Functor.const_obj_obj, Cat.of_α, id_base, Functor.const_obj_map,
         Cat.Hom.id_toFunctor, CategoryTheory.Functor.map_id, id_fiber]
       exact Category.comp_id _)
     map_comp := fun f g => Grothendieck.ext _ _ rfl (by
       simp only [Functor.const_obj_obj, Cat.of_α, comp_base, Functor.const_obj_map,
         Cat.Hom.id_toFunctor, Functor.map_comp, comp_fiber]
       rfl) },
    rfl⟩

/-- Morphisms in the poset category `Fin 2` are unique. -/
theorem fin2_hom_eq {a b : Fin 2} (f g : a ⟶ b) : f = g := Subsingleton.elim _ _

/-- The one-object category of the group `ℤ/2`. -/
abbrev Z2 : Type := SingleObj (Multiplicative (ZMod 2))

/-- Morphisms of lax sections lie over identities: for the constant family at `Fin 2` over the
one-object category of `ℤ/2`, the constant lax section has only the identity endomorphism.
Catches a `LaxSection` whose morphisms are arbitrary natural transformations of splittings of
`∫ F → C`: the central element of `ℤ/2` then gives a second endomorphism.
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
theorem laxSection_end_subsingleton :
    Subsingleton (sectionOf ((Functor.const Z2).obj (0 : Fin 2)) ⟶
      sectionOf ((Functor.const Z2).obj (0 : Fin 2))) := by
  have key : ∀ (χ : sectionOf ((Functor.const Z2).obj (0 : Fin 2)) ⟶
      sectionOf ((Functor.const Z2).obj (0 : Fin 2))) (c : Z2), (χ.1.app c).base = 𝟙 c := by
    intro χ c
    have := χ.2
    have h := congrArg (fun t => NatTrans.app t c)
      (IsHomLift.fac' ((Functor.whiskeringRight Z2 _ Z2).obj (Grothendieck.forget _))
        (𝟙 (𝟭 Z2)) χ.1)
    simp only [Functor.whiskeringRight_obj_obj, Fin.isValue, Functor.comp_obj,
      Functor.whiskeringRight_obj_map, Functor.whiskerRight_app, forget_map, Category.id_comp,
      eqToHom_trans, eqToHom_refl, NatTrans.id_app] at h
    exact h
  constructor
  intro φ ψ
  apply Functor.Fiber.hom_ext
  apply NatTrans.ext
  funext c
  exact Grothendieck.ext _ _ ((key φ c).trans (key ψ c).symm) (fin2_hom_eq _ _)

/-- The poset `{∅, {true}, {false}}`: a bottom below two incomparable elements, with no top. -/
abbrev Wedge : Type := {s : Finset Bool // s.card ≤ 1}

/-- The bottom `∅` of `Wedge`. -/
def wedgeBot : Wedge := ⟨∅, by decide⟩

/-- The element `{b}` of `Wedge`. -/
def wedgeAt (b : Bool) : Wedge := ⟨{b}, by simp⟩

/-- Morphisms of `Wedgeᵒᵖ` are unique. -/
theorem wedgeOp_hom_eq {a b : Wedgeᵒᵖ} (f g : a ⟶ b) : f = g :=
  Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- `{b}` and `{!b}` are incomparable in `Wedge`. -/
theorem not_wedgeAt_le (b : Bool) : ¬ wedgeAt b ≤ wedgeAt (!b) := by
  intro h
  have := h (Finset.mem_singleton_self b)
  cases b
  · simp only [wedgeAt, Bool.not_false, Finset.mem_singleton, Bool.false_eq_true] at this
  · simp only [wedgeAt, Bool.not_true, Finset.mem_singleton, Bool.true_eq_false] at this

/-- The constant family at `Wedge` over `Fin 2`. -/
abbrev wedgeFamily : Fin 2 ⥤ Cat.{0, 0} := (Functor.const (Fin 2)).obj (Cat.of Wedge)

/-- `sec⁻` of the constant family at the wedge poset `W` over `Fin 2` contains a wedge: one
object with maps to two objects with no map between them either way. With BD's duality
`sec⁻(M·) = (sec⁺(M°·))°` the category is `≃ Arr(W)`, which has it. Catches a `ColaxSection`
taken as `(sec⁺ M·)°` without passing to the opposite fibres: that is `≃ Arr(W)ᵒᵖ`, in which
no object has two incomparable objects under it.
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
theorem colaxSection_wedge :
    ∃ X Y Z : ColaxSection wedgeFamily, Nonempty (X ⟶ Y) ∧ Nonempty (X ⟶ Z) ∧
      IsEmpty (Y ⟶ Z) ∧ IsEmpty (Z ⟶ Y) := by
  let σ : Wedge → ColaxSection wedgeFamily := fun w =>
    Opposite.op ⟨{
      obj := fun c => ⟨c, Opposite.op w⟩
      map := fun f => ⟨f, 𝟙 _⟩
      map_id := fun _ => Grothendieck.ext _ _ rfl (wedgeOp_hom_eq _ _)
      map_comp := fun _ _ => Grothendieck.ext _ _ rfl (wedgeOp_hom_eq _ _) }, rfl⟩
  have hom : ∀ {v w : Wedge}, v ≤ w → Nonempty (σ v ⟶ σ w) := fun h =>
    ⟨Quiver.Hom.op ⟨{ app := fun c => ⟨𝟙 c, (homOfLE h).op⟩
                      naturality := fun _ _ _ => Grothendieck.ext _ _ (by
                          simp only [Functor.whiskeringRight_obj_obj, Functor.const_obj_obj,
                            Cat.of_α, Functor.comp_obj, Functor.comp_map, Functor.const_obj_map,
                            homOfLE_leOfHom, comp_base, Category.comp_id, Category.id_comp])
                        (wedgeOp_hom_eq _ _) },
      IsHomLift.of_fac _ _ _ rfl rfl (NatTrans.ext (funext fun _ => Subsingleton.elim _ _))⟩⟩
  have le : ∀ {v w : Wedge}, (σ v ⟶ σ w) → v ≤ w := fun φ =>
    leOfHom (φ.unop.1.app 0).fiber.unop
  exact ⟨σ wedgeBot, σ (wedgeAt true), σ (wedgeAt false),
    hom (by simp only [wedgeBot, wedgeAt, Subtype.mk_le_mk, Finset.subset_singleton_iff,
      Finset.empty_ne_singleton, or_false]),
    hom (by simp only [wedgeBot, wedgeAt, Subtype.mk_le_mk, Finset.subset_singleton_iff,
      Finset.empty_ne_singleton, or_false]),
    ⟨fun φ => not_wedgeAt_le true (le φ)⟩, ⟨fun φ => not_wedgeAt_le false (le φ)⟩⟩

/-- Degenerate case: over a nonempty index category, the constant family at the empty category
has no lax and no colax sections, since a section picks an object of every fibre.
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
theorem laxSection_colaxSection_const_empty [Nonempty C] :
    IsEmpty (LaxSection ((Functor.const C).obj (Cat.of (Discrete PEmpty.{1})))) ∧
      IsEmpty (ColaxSection ((Functor.const C).obj (Cat.of (Discrete PEmpty.{1})))) := by
  obtain ⟨c⟩ := ‹Nonempty C›
  exact ⟨⟨fun s => ((s.1.obj c).fiber : Discrete PEmpty).as.elim⟩,
    ⟨fun s => ((s.unop.1.obj c).fiber.unop : Discrete PEmpty).as.elim⟩⟩

/-- The fibre component at `c`, a morphism of `D`, of a morphism of lax sections of the
constant family at `D`. -/
def constFiber {s t : LaxSection ((Functor.const C).obj (Cat.of D))} (φ : s ⟶ t) (c : C) :
    ((s.1.obj c).fiber : D) ⟶ (t.1.obj c).fiber :=
  (φ.1.app c).fiber

/-- The fibres of the constant family at a preadditive `D` are preadditive. -/
instance constFamPreadditive [Preadditive D] (c : C) :
    Preadditive (((Functor.const C).obj (Cat.of D)).obj c) :=
  inferInstanceAs (Preadditive D)

/-- The transition functors of the constant family at a preadditive `D` are additive. -/
instance constFamAdditive [Preadditive D] {a b : C} (f : a ⟶ b) :
    (((Functor.const C).obj (Cat.of D)).map f).toFunctor.Additive :=
  inferInstanceAs (𝟭 D).Additive

/-- The preadditive structure on lax sections: in the constant family at a preadditive category
`D`, the sum of two morphisms of lax sections is the componentwise sum in `D`.
Catalogue: rt-def-categories-sec-sec-lax-sections-their-dg-homotopy-categories. -/
theorem laxSection_constFiber_add [Preadditive D]
    {s t : LaxSection ((Functor.const C).obj (Cat.of D))} (φ ψ : s ⟶ t) (c : C) :
    constFiber (φ + ψ) c = constFiber φ c + constFiber ψ c := by
  have h := congrFun (LaxSection.fiberFamily_add φ ψ) c
  simp only [LaxSection.fiberFamily, Pi.add_apply] at h
  erw [eqToHom_refl, Category.id_comp, Category.id_comp, Category.id_comp] at h
  exact h

/-- Degenerate case: a constant functor gives a cocartesian section, since all its structure
maps are identities. Catches an `isCocartesianSection` that rejects sections with invertible
structure maps, such as one with the invertibility condition inverted.
Catalogue: rt-def-category-cocartesian-sections-mtot-cofibered-family-abelian-. -/
theorem isCocartesianSection_const (d : D) :
    isCocartesianSection _ (sectionOf ((Functor.const C).obj d)) :=
  fun _ _ _ => IsIso.id _

/-- Non-instance: the section of the constant family at `Fin 2` over `Fin 2` given by the
identity functor is not cocartesian, as its structure map over `0 ⟶ 1` is `0 ⟶ 1`. Catches an
`isCocartesianSection` with the invertibility of the structure maps dropped, i.e. `Mtot`
taken to be all of `sec⁺`.
Catalogue: rt-def-category-cocartesian-sections-mtot-cofibered-family-abelian-. -/
theorem not_isCocartesianSection_id :
    ¬ isCocartesianSection _ (sectionOf (𝟭 (Fin 2))) := by
  intro h
  have h01 : (0 : Fin 2) ≤ 1 := by decide
  have hiso : IsIso (homOfLE h01 : (0 : Fin 2) ⟶ 1) := h (homOfLE h01)
  exact absurd (leOfHom (inv (homOfLE h01))) (by decide)

end Sections

/-- The cochain complex with `R` in every degree and zero differential. -/
def constComplex (R : Type) [Ring R] : CochainComplex (ModuleCat.{0} R) ℤ where
  X _ := ModuleCat.of R R
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := comp_zero

/-- `constComplex R` is exact in no degree. -/
theorem constComplex_not_exactAt (R : Type) [Ring R] [Nontrivial R] (i : ℤ) :
    ¬ (constComplex R).ExactAt i := by
  intro h
  have hz := ShortComplex.Exact.isZero_X₂ h rfl rfl
  rw [ModuleCat.isZero_iff_subsingleton] at hz
  exact not_subsingleton R hz

/-- `constComplex R` is not bounded on the right. -/
theorem constComplex_not_isStrictlyLE (R : Type) [Ring R] [Nontrivial R] (n : ℤ) :
    ¬ CochainComplex.IsStrictlyLE (constComplex R) n := by
  intro h
  have hz := CochainComplex.isZero_of_isStrictlyLE (constComplex R) n (n + 1)
  rw [ModuleCat.isZero_iff_subsingleton] at hz
  exact not_subsingleton R hz

section Derived

attribute [local instance] HasDerivedCategory.standard

/-- A module placed in degree `0` lies in `D⁻`, the homotopy category of the
bounded-above derived category. Catches a `D⁻` that is too small (empty, or restricted to
acyclic complexes); with `not_minus_constComplex` it places `D⁻` strictly between `0` and `D`.
Catalogue: rt-def-derived-∞-category. -/
theorem minus_single (M : ModuleCat.{0} ℚ) :
    DerivedCategory.TStructure.t.minus ((DerivedCategory.singleFunctor _ 0).obj M) :=
  ⟨0, inferInstance⟩

/-- Non-instance: `D⁻` is not all of `D`, since the complex with `ℚ` in every degree and zero
differential has cohomology in all positive degrees. Catches `D⁻` read as the unbounded derived
category. Catalogue: rt-def-derived-∞-category. -/
theorem not_minus_constComplex :
    ¬ DerivedCategory.TStructure.t.minus (DerivedCategory.Q.obj (constComplex ℚ)) := by
  rintro ⟨n, hn⟩
  have hz := (DerivedCategory.isLE_iff _ n).1 hn (n + 1) (by lia)
  have hK : IsZero ((constComplex ℚ).homology (n + 1)) :=
    hz.of_iso ((DerivedCategory.homologyFunctorFactors _ (n + 1)).app _).symm
  exact constComplex_not_exactAt ℚ (n + 1)
    ((HomologicalComplex.exactAt_iff_isZero_homology _ _).2 hK)

/-- Finite-dimensional `ℚ`-vector spaces, the ⸢coherent⸣ objects of `Mod ℚ = QCoh(Spec ℚ)`. -/
abbrev finDim : ObjectProperty (ModuleCat.{0} ℚ) := fun M => Module.Finite ℚ M

/-- `ℚ^(ℕ)` is not finite-dimensional. -/
theorem not_finite_finsupp : ¬ Module.Finite ℚ (ℕ →₀ ℚ) := by
  intro _
  have h := Module.rank_lt_aleph0 (R := ℚ) (M := ℕ →₀ ℚ)
  rw [rank_finsupp_self', Cardinal.mk_nat] at h
  exact lt_irrefl _ h

/-- A finite-dimensional space in degree `0` lies in `D^b_{fd}(ℚ)`. Catches a
`tBoundedCohomologyIn` asking `P` of something other than the cohomology objects (the zero
cohomology objects must be accepted, the degree-`0` one checked against `P`).
Catalogue: rt-def-bounded-coherent-derived-category-formal-scheme. -/
theorem boundedCohomologyIn_single :
    DerivedCategory.tBoundedCohomologyIn finDim
      ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of ℚ ℚ)) := by
  refine ⟨⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩, fun i => ?_⟩
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · have hz := DerivedCategory.isZero_of_isGE
      ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of ℚ ℚ)) 0 i hi
    have := ModuleCat.isZero_iff_subsingleton.1 hz
    exact Module.Finite.of_finite
  · let e : ℚ ≃ₗ[ℚ] ↑((DerivedCategory.homologyFunctor _ 0).obj
        ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of ℚ ℚ))) :=
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{0} ℚ) 0).app
        (ModuleCat.of ℚ ℚ)).symm.toLinearEquiv
    exact Module.Finite.equiv e
  · have hz := DerivedCategory.isZero_of_isLE
      ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of ℚ ℚ)) 0 i hi
    have := ModuleCat.isZero_iff_subsingleton.1 hz
    exact Module.Finite.of_finite

/-- Non-instance: an infinite-dimensional space in degree `0` does not lie in `D^b_{fd}(ℚ)`.
Catches a `tBoundedCohomologyIn` in which the condition that the cohomology lies in `P` is
vacuous. Catalogue: rt-def-bounded-coherent-derived-category-formal-scheme. -/
theorem not_boundedCohomologyIn_single_finsupp :
    ¬ DerivedCategory.tBoundedCohomologyIn finDim
      ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of ℚ (ℕ →₀ ℚ))) := by
  intro h
  have h0 : Module.Finite ℚ ↑((DerivedCategory.homologyFunctor (ModuleCat.{0} ℚ) 0).obj
      ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of ℚ (ℕ →₀ ℚ)))) := h.2 0
  let e : ↑((DerivedCategory.homologyFunctor (ModuleCat.{0} ℚ) 0).obj
      ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of ℚ (ℕ →₀ ℚ)))) ≃ₗ[ℚ]
        (ℕ →₀ ℚ) :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{0} ℚ) 0).app
      (ModuleCat.of ℚ (ℕ →₀ ℚ))).toLinearEquiv
  exact not_finite_finsupp (Module.Finite.equiv e)

/-- Non-instance: a complex whose cohomology is finite-dimensional in each degree but nonzero in
every degree does not lie in `D^b_{fd}(ℚ)`. Catches a `tBoundedCohomologyIn` without the
boundedness condition, i.e. `D_c` instead of `D^b_c`.
Catalogue: rt-def-bounded-coherent-derived-category-formal-scheme. -/
theorem not_boundedCohomologyIn_constComplex :
    ¬ DerivedCategory.tBoundedCohomologyIn finDim (DerivedCategory.Q.obj (constComplex ℚ)) :=
  fun h => not_minus_constComplex h.1.2

end Derived

section Projective

/-- A `ℤ`-module placed in degree `0`, as an object of the homotopy category. -/
noncomputable abbrev singleZ (M : ModuleCat.{0} ℤ) :
    HomotopyCategory (ModuleCat.{0} ℤ) (.up ℤ) :=
  (HomotopyCategory.quotient _ _).obj ((CochainComplex.singleFunctor _ 0).obj M)

/-- `ℤ` in degree `0` lies in `_ℤ D^b`. Catches a `boundedDerivedProjective` that is
too strong (for example exactness required in every degree, or a misreading of the source's
definition that would exclude complexes concentrated in a single degree).
Catalogue: rt-def-bounded-derived-category-block. -/
theorem boundedDerivedProjective_single_int :
    HomotopyCategory.boundedDerivedProjective ℤ (singleZ (ModuleCat.of ℤ ℤ)) := by
  refine ⟨fun i => ?_, ⟨0, (inferInstance : CochainComplex.IsStrictlyLE
    ((CochainComplex.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)) 0)⟩, ?_⟩
  · by_cases hi : i = 0
    · subst hi
      let e : (singleZ (ModuleCat.of ℤ ℤ)).as.X 0 ≃ₗ[ℤ] ℤ :=
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (ModuleCat.of ℤ ℤ)).toLinearEquiv
      exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv' e.symm⟩
    · have hz : IsZero ((singleZ (ModuleCat.of ℤ ℤ)).as.X i) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ) i hi
      have := ModuleCat.isZero_iff_subsingleton.1 hz
      exact ⟨inferInstance, inferInstance⟩
  · refine (Set.finite_singleton (0 : ℤ)).subset fun i hi => ?_
    by_contra h
    exact hi (HomologicalComplex.exactAt_single_obj (ComplexShape.up ℤ) 0
      (ModuleCat.of ℤ ℤ) i h)

/-- `ℤ/2` is not a projective `ℤ`-module (it has torsion). -/
theorem not_projective_zmod_two : ¬ Module.Projective ℤ (ZMod 2) := by
  intro _
  have hreg := Module.Flat.isSMulRegular_of_isRegular (M := ZMod 2)
    (IsRegular.of_ne_zero (two_ne_zero : (2 : ℤ) ≠ 0))
  have h : (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • (0 : ZMod 2) := by
    rw [smul_zero]; decide
  exact absurd (hreg h) (by decide)

/-- Non-instance: `ℤ/2` in degree `0` does not lie in `_ℤ D^b`, as its term is not projective.
Catches a `boundedDerivedProjective` with projectivity of the terms dropped, a carrier of
arbitrary finitely generated complexes. Catalogue: rt-def-bounded-derived-category-block. -/
theorem not_boundedDerivedProjective_single_zmod :
    ¬ HomotopyCategory.boundedDerivedProjective ℤ (singleZ (ModuleCat.of ℤ (ZMod 2))) := by
  rintro ⟨h, -, -⟩
  have hp : Module.Projective ℤ ((singleZ (ModuleCat.of ℤ (ZMod 2))).as.X 0) := (h 0).2
  let e : (singleZ (ModuleCat.of ℤ (ZMod 2))).as.X 0 ≃ₗ[ℤ] ZMod 2 :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
      (ModuleCat.of ℤ (ZMod 2))).toLinearEquiv
  exact not_projective_zmod_two (Module.Projective.of_equiv' e)

/-- Non-instance: the complex with `ℤ` in every degree is not bounded on the right, so not in
`_ℤ D^b`. Catches a `boundedDerivedProjective` with boundedness on the right dropped.
Catalogue: rt-def-bounded-derived-category-block. -/
theorem not_boundedDerivedProjective_constComplex :
    ¬ HomotopyCategory.boundedDerivedProjective ℤ
      ((HomotopyCategory.quotient _ _).obj (constComplex ℤ)) := by
  rintro ⟨-, ⟨n, hn⟩, -⟩
  exact constComplex_not_isStrictlyLE ℤ n hn

/-- Degenerate case: for the idempotent `e = 0` of `ℤ[1]` the ring `OGe` is zero, so every
complex in `_{OGe} D^b` has zero terms (the block is empty). Catches a `BlockBoundedDerived`
built over the whole group algebra `OG`, ignoring `e`.
Catalogue: rt-def-bounded-derived-category-block. -/
theorem blockBoundedDerived_zero (X : MonoidAlgebra.BlockBoundedDerived (O := ℤ) (G := Unit)
    IsIdempotentElem.zero (Set.mem_center_iff.1 (Set.zero_mem_center))) (i : ℤ) :
    Subsingleton (X.obj.as.X i) := by
  have : Subsingleton (IsIdempotentElem.zero (M₀ := MonoidAlgebra ℤ Unit)).Corner := by
    unfold IsIdempotentElem.Corner
    constructor
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rw [Subsemigroup.mem_corner_iff IsIdempotentElem.zero] at ha hb
    have h1 : a = 0 := by simpa only [zero_mul] using ha.1.symm
    have h2 : b = 0 := by simpa only [zero_mul] using hb.1.symm
    exact Subtype.ext (h1.trans h2.symm)
  exact Module.subsingleton (IsIdempotentElem.zero (M₀ := MonoidAlgebra ℤ Unit)).Corner _

/-- A ring `R` placed in degree `0`, as an object of the homotopy category. -/
noncomputable abbrev singleSelf (R : Type) [Ring R] :
    HomotopyCategory (ModuleCat.{0} R) (.up ℤ) :=
  (HomotopyCategory.quotient _ _).obj ((CochainComplex.singleFunctor _ 0).obj (ModuleCat.of R R))

/-- Any ring `R` placed in degree `0` lies in `_R D^b`.
Catalogue: rt-def-bounded-derived-category-block. -/
theorem boundedDerivedProjective_single (R : Type) [Ring R] :
    HomotopyCategory.boundedDerivedProjective R (singleSelf R) := by
  refine ⟨fun i => ?_, ⟨0, (inferInstance : CochainComplex.IsStrictlyLE
    ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj (ModuleCat.of R R)) 0)⟩, ?_⟩
  · by_cases hi : i = 0
    · subst hi
      let e : (singleSelf R).as.X 0 ≃ₗ[R] R :=
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of R R)).toLinearEquiv
      exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv' e.symm⟩
    · have hz : IsZero ((singleSelf R).as.X i) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of R R) i hi
      have := ModuleCat.isZero_iff_subsingleton.1 hz
      exact ⟨inferInstance, inferInstance⟩
  · refine (Set.finite_singleton (0 : ℤ)).subset fun i hi => ?_
    by_contra h
    exact hi (HomologicalComplex.exactAt_single_obj (ComplexShape.up ℤ) 0
      (ModuleCat.of R R) i h)

/-- Non-degenerate case: for the idempotent `e = 1` of `ℤ[1]` the ring `OGe = e·OG·e` is `OG`
itself, and the block `_{OGe} D^b` contains `OGe` placed in degree `0`, whose degree-`0` term is
nonzero. With `blockBoundedDerived_zero` it shows that the ring of `BlockBoundedDerived` depends on
`e`; catches a `BlockBoundedDerived` built over the complementary corner `(1 - e)·OG·(1 - e)`,
which is zero at `e = 1`. Catalogue: rt-def-bounded-derived-category-block. -/
theorem blockBoundedDerived_one :
    ∃ X : MonoidAlgebra.BlockBoundedDerived (O := ℤ) (G := Unit) IsIdempotentElem.one
      (Set.mem_center_iff.1 Set.one_mem_center), Nontrivial (X.obj.as.X 0) := by
  let R := (IsIdempotentElem.one (M := MonoidAlgebra ℤ Unit)).Corner
  have : Nontrivial R := ⟨⟨1, 0, fun h => one_ne_zero (congrArg Subtype.val h)⟩⟩
  refine ⟨⟨_, boundedDerivedProjective_single R⟩, ?_⟩
  let e : (singleSelf R).as.X 0 ≃ₗ[R] R :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of R R)).toLinearEquiv
  exact e.toEquiv.nontrivial

end Projective

section Hot

open Grothendieck Simplicial

variable {D : Type} [Category.{0} D] [Preadditive D]

/-- Morphisms of the poset `Fin 2` are unique, so a factorisation is determined by its middle
object. -/
noncomputable instance fin2FintypeFactorisation {n m : Fin 2} (α : n ⟶ m) :
    Fintype (Factorisation α) :=
  have : Finite (Factorisation α) := Finite.of_injective (fun p => p.mid) (by
    rintro ⟨k, ι, π, h⟩ ⟨k', ι', π', h'⟩ (e : k = k')
    subst e
    obtain rfl : ι = ι' := Subsingleton.elim _ _
    obtain rfl : π = π' := Subsingleton.elim _ _
    rfl)
  Fintype.ofFinite _

/-- The constant family at `D` over the poset `Fin 2`. -/
abbrev constFin2 (D : Type) [Category.{0} D] : Fin 2 ⥤ Cat.{0, 0} :=
  (Functor.const (Fin 2)).obj (Cat.of D)

/-- The arrow `0 ⟶ 1` of `Fin 2`. -/
abbrev h01 : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

/-- The two factorisations of `0 ⟶ 1` in `Fin 2`, through `0` and through `1`. -/
def factorisation01 : Factorisation h01 ≃ Fin 2 where
  toFun p := p.mid
  invFun := ![⟨0, 𝟙 0, h01, by simp⟩, ⟨1, h01, 𝟙 1, by simp⟩]
  left_inv := by
    rintro ⟨k, ι, π, h⟩
    fin_cases k
    · obtain rfl : ι = 𝟙 0 := Subsingleton.elim _ _
      obtain rfl : π = h01 := Subsingleton.elim _ _
      rfl
    · obtain rfl : ι = h01 := Subsingleton.elim _ _
      obtain rfl : π = 𝟙 1 := Subsingleton.elim _ _
      rfl
  right_inv k := by fin_cases k <;> rfl

/-- The factorisation of `𝟙 0` in `Fin 2` is unique (through `0`). -/
instance uniqueFactorisationId0 : Unique (Factorisation (𝟙 (0 : Fin 2))) where
  default := ⟨0, 𝟙 0, 𝟙 0, by simp⟩
  uniq := by
    rintro ⟨k, ι, π, h⟩
    obtain rfl : k = 0 := le_antisymm (leOfHom π) (Fin.zero_le k)
    obtain rfl : ι = 𝟙 0 := Subsingleton.elim _ _
    obtain rfl : π = 𝟙 0 := Subsingleton.elim _ _
    rfl

/-- The identity of `A` in `hot⁺` has the identity as its component at an identity
arrow. Catches an identity that is zero everywhere.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem hotPlus_id_app_id (A : HotPlus (constFin2 D)) :
    (𝟙 A : A ⟶ A) 0 0 (𝟙 0) = 𝟙 (A.obj 0) := by
  have h : ∃ e : (0 : Fin 2) = 0, 𝟙 (0 : Fin 2) = eqToHom e := ⟨rfl, rfl⟩
  change HotPlus.id A 0 0 (𝟙 0) = _
  simp only [HotPlus.id, dif_pos h, HotPlus.fiberOver, fiber_eqToHom, eqToHom_trans]
  rfl

/-- Non-instance: the identity of `A` in `hot⁺` is zero at the non-identity arrow `0 ⟶ 1`.
Catches an identity with an identity-like component at every arrow.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem hotPlus_id_app_h01 (A : HotPlus (constFin2 D)) :
    (𝟙 A : A ⟶ A) 0 1 h01 = 0 := by
  have h : ¬ ∃ e : (0 : Fin 2) = 1, h01 = eqToHom e := fun ⟨e, _⟩ => absurd e (by decide)
  change HotPlus.id A 0 1 h01 = _
  simp only [HotPlus.id, dif_neg h]

/-- Test (BD's composition law): in `hot⁺` of the constant family at `D` over `Fin 2`, the
component at `0 ⟶ 1` of `f ≫ g` is the sum over the two factorisations of `0 ⟶ 1`:
`f_{𝟙} ≫ g_{0⟶1} + f_{0⟶1} ≫ g_{𝟙}`. Catches a componentwise composition
(`(f ≫ g)_α = f_α ≫ g_α`) and a composition that drops one factorisation.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem hotPlus_comp_app_h01 {A B E : HotPlus (constFin2 D)} (f : A ⟶ B) (g : B ⟶ E) :
    (f ≫ g) 0 1 h01 = (f 0 0 (𝟙 0) ≫ g 0 1 h01 : A.obj 0 ⟶ E.obj 1) +
      (f 0 1 h01 ≫ g 1 1 (𝟙 1) : A.obj 0 ⟶ E.obj 1) := by
  change ∑ p : Factorisation h01, HotPlus.fiberOver (HotPlus.homMk f p.ι ≫ HotPlus.homMk g p.π)
    p.ι_π = _
  rw [← Equiv.sum_comp factorisation01.symm, Fin.sum_univ_two]
  simp only [factorisation01, HotPlus.fiberOver, Equiv.coe_fn_symm_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, comp_fiber, eqToHom_trans_assoc]
  erw [eqToHom_refl, Category.id_comp, Category.id_comp]
  rfl

/-- The preadditive structure of `hot⁺`: morphisms are added componentwise, at every arrow.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem hotPlus_add_app {A B : HotPlus (constFin2 D)} (f g : A ⟶ B) :
    (f + g) 0 1 h01 = f 0 1 h01 + g 0 1 h01 :=
  rfl

/-- The preadditive structure of `hot⁺` is additive in each variable of the composite:
`(f + f') ≫ g = f ≫ g + f' ≫ g`, evaluated at `0 ⟶ 1` through `hotPlus_comp_app_h01`.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem hotPlus_add_comp_app {A B E : HotPlus (constFin2 D)} (f f' : A ⟶ B) (g : B ⟶ E) :
    ((f + f') ≫ g) 0 1 h01 = (f ≫ g) 0 1 h01 + (f' ≫ g) 0 1 h01 := by
  rw [Preadditive.add_comp]
  rfl

/-- The identity of `A` in `hot⁻ = (hot⁺(M°·))°` has the identity as its component at
an identity arrow. Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem hotMinus_id_app_id (A : HotMinus (constFin2 D)) :
    ((𝟙 A : A ⟶ A).unop 0 0 (𝟙 0)).unop = 𝟙 (A.unop.obj 0).unop := by
  have h : ∃ e : (0 : Fin 2) = 0, 𝟙 (0 : Fin 2) = eqToHom e := ⟨rfl, rfl⟩
  change (HotPlus.id A.unop 0 0 (𝟙 0)).unop = _
  simp only [HotPlus.id, dif_pos h, HotPlus.fiberOver, fiber_eqToHom, eqToHom_trans]
  rfl

/-- `hot⁻ = (hot⁺(M°·))°` reverses composition twice: a component of a morphism `A ⟶ B` of
`hot⁻` is a map `Bₘ ⟶ α·Aₙ` of the fibre, and at an identity arrow the component of `φ ≫ ψ` is
the composite `φ_{𝟙} ≫ ψ_{𝟙}` in `D`. Catches `hot⁻` taken as `(hot⁺ M·)°` without passing to
the opposite fibres, where the order would be reversed.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem hotMinus_comp_app_id {A B E : HotMinus (constFin2 D)} (φ : A ⟶ B) (ψ : B ⟶ E) :
    ((φ ≫ ψ).unop 0 0 (𝟙 0)).unop = (φ.unop 0 0 (𝟙 0)).unop ≫ (ψ.unop 0 0 (𝟙 0)).unop := by
  change (∑ p : Factorisation (𝟙 (0 : Fin 2)), HotPlus.fiberOver
    (HotPlus.homMk ψ.unop p.ι ≫ HotPlus.homMk φ.unop p.π) p.ι_π).unop = _
  rw [Fintype.sum_eq_single (⟨0, 𝟙 0, 𝟙 0, by simp⟩ : Factorisation (𝟙 (0 : Fin 2)))
    fun p hp => absurd (Subsingleton.elim p _) hp]
  simp only [HotPlus.fiberOver, comp_fiber, eqToHom_trans_assoc]
  erw [eqToHom_refl, Category.id_comp]
  rfl

/-- An object `K` of `Chot⁺` satisfies a sign-twisted compatibility of its differentials
(BD 7.4.10): over `Fin 2`, the component at `0 ⟶ 1` of `d ≫ d = 0`, computed by the
composition law of `hot⁺`, says `d_{𝟙₀} ≫ d_{0⟶1} + d_{0⟶1} ≫ d_{𝟙₁} = 0`, so the
off-diagonal component `d_{0⟶1}` of the differential anticommutes with the diagonal ones.
Catches a `Chot⁺` whose differentials compose componentwise (where the condition would be
`d_{0⟶1} ≫ d_{0⟶1} = 0`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem chotPlus_d_comp_d_app_h01 (K : ChotPlus (constFin2 D)) (i : ℤ) :
    ((K.d i (i + 1)) 0 0 (𝟙 0) ≫ (K.d (i + 1) (i + 2)) 0 1 h01 :
        (K.X i).obj 0 ⟶ (K.X (i + 2)).obj 1) +
      ((K.d i (i + 1)) 0 1 h01 ≫ (K.d (i + 1) (i + 2)) 1 1 (𝟙 1) :
        (K.X i).obj 0 ⟶ (K.X (i + 2)).obj 1) = 0 := by
  rw [← hotPlus_comp_app_h01, K.d_comp_d]
  rfl

/-- The morphisms of `Chot⁺` are the degree-`0` cocycles of its Hom complexes, and the sum of
two morphisms of complexes is computed termwise in `hot⁺`.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem chotPlus_hom_add {K L : ChotPlus (constFin2 D)} (f g : K ⟶ L) (i : ℤ) :
    (f + g).f i 0 1 h01 = f.f i 0 1 h01 + g.f i 0 1 h01 ∧
      (CochainComplex.HomComplex.Cocycle.equivHom K L (f + g)) =
        CochainComplex.HomComplex.Cocycle.equivHom K L f +
          CochainComplex.HomComplex.Cocycle.equivHom K L g :=
  ⟨rfl, map_add _ _ _⟩

/-- The dual statement for `Chot⁻ = C((hot⁺(M°·))°)`: over `Fin 2` the off-diagonal components of
the differential of `K` run against the arrow, `K^i_1 ⟶ K^{i+1}_0` in `D`, and the component at
`0 ⟶ 1` of `d ≫ d = 0` says `d_{0⟶1} ≫ d_{𝟙₀} + d_{𝟙₁} ≫ d_{0⟶1} = 0` in `D`. Catches a `Chot⁻`
whose differentials compose componentwise, and a `hot⁻` taken without the two reversals.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem chotMinus_d_comp_d_app_h01 (K : ChotMinus (constFin2 D)) (i : ℤ) :
    (((K.d i (i + 1)).unop 0 1 h01).unop ≫ ((K.d (i + 1) (i + 2)).unop 0 0 (𝟙 0)).unop :
        ((K.X i).unop.obj 1).unop ⟶ ((K.X (i + 2)).unop.obj 0).unop) +
      (((K.d i (i + 1)).unop 1 1 (𝟙 1)).unop ≫ ((K.d (i + 1) (i + 2)).unop 0 1 h01).unop :
        ((K.X i).unop.obj 1).unop ⟶ ((K.X (i + 2)).unop.obj 0).unop) = 0 := by
  have h := congrArg (fun φ => ((Quiver.Hom.unop φ) 0 1 h01).unop) (K.d_comp_d i (i + 1) (i + 2))
  change (∑ p : Factorisation h01, HotPlus.fiberOver
    (HotPlus.homMk (K.d (i + 1) (i + 2)).unop p.ι ≫ HotPlus.homMk (K.d i (i + 1)).unop p.π)
      p.ι_π).unop = 0 at h
  rw [← Equiv.sum_comp factorisation01.symm, Fin.sum_univ_two] at h
  simp only [factorisation01, HotPlus.fiberOver, Equiv.coe_fn_symm_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, comp_fiber, eqToHom_trans_assoc] at h
  erw [eqToHom_refl, Category.id_comp, Category.id_comp] at h
  exact h

/-- The morphisms of `Chot⁻` are added termwise in `hot⁻`, and are the degree-`0` cocycles of
its Hom complexes.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem chotMinus_hom_add {K L : ChotMinus (constFin2 D)} (f g : K ⟶ L) (i : ℤ) :
    ((f + g).f i).unop 0 1 h01 = (f.f i).unop 0 1 h01 + (g.f i).unop 0 1 h01 ∧
      (CochainComplex.HomComplex.Cocycle.equivHom K L (f + g)) =
        CochainComplex.HomComplex.Cocycle.equivHom K L f +
          CochainComplex.HomComplex.Cocycle.equivHom K L g :=
  ⟨rfl, map_add _ _ _⟩

/-- The factorisation of `𝟙 ⦋0⦌ₛ` in `SemiSimplexCategory` is unique. -/
instance uniqueFactorisationSemiSimplexZero : Unique (Factorisation (𝟙 ⦋0⦌ₛ)) where
  default := ⟨⦋0⦌ₛ, 𝟙 _, 𝟙 _, by simp⟩
  uniq := by
    rintro ⟨k, ι, π, h⟩
    have hk : k.len = 0 := by
      simpa only [Fintype.card_fin, zero_add, Fintype.card_unique, add_le_iff_nonpos_left,
        nonpos_iff_eq_zero] using
        Fintype.card_le_of_embedding (SemiSimplexCategory.homEquiv π).toEmbedding
    obtain rfl : k = ⦋0⦌ₛ := SemiSimplexCategory.ext hk
    have hs : ∀ f g : ⦋0⦌ₛ ⟶ ⦋0⦌ₛ, f = g := fun f g =>
      SemiSimplexCategory.hom_ext (DFunLike.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
    obtain rfl : ι = 𝟙 _ := hs _ _
    obtain rfl : π = 𝟙 _ := hs _ _
    rfl

/-- Factorisations in `SemiSimplexCategory` are counted by the instance of this module: the
identity of `⦋0⦌ₛ` has exactly one.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem card_factorisation_id_zero : Fintype.card (Factorisation (𝟙 ⦋0⦌ₛ)) = 1 :=
  Fintype.card_unique

/-- In `hot⁺` over BD's index category `(∆) = SemiSimplexCategory` (constant family at `D`), the
component at `𝟙 ⦋0⦌ₛ` of a composite is the composite of the components: the finite sum over the
factorisations of `𝟙 ⦋0⦌ₛ` has the single term.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem hotPlus_semiSimplex_comp_app_id
    {A B E : HotPlus ((Functor.const SemiSimplexCategory).obj (Cat.of D))}
    (f : A ⟶ B) (g : B ⟶ E) :
    (f ≫ g) ⦋0⦌ₛ ⦋0⦌ₛ (𝟙 _) = f ⦋0⦌ₛ ⦋0⦌ₛ (𝟙 _) ≫ g ⦋0⦌ₛ ⦋0⦌ₛ (𝟙 _) := by
  change ∑ p : Factorisation (𝟙 ⦋0⦌ₛ), HotPlus.fiberOver
    (HotPlus.homMk f p.ι ≫ HotPlus.homMk g p.π) p.ι_π = _
  rw [Fintype.sum_eq_single (⟨⦋0⦌ₛ, 𝟙 _, 𝟙 _, by simp⟩ : Factorisation (𝟙 ⦋0⦌ₛ))
    fun p hp => absurd (Subsingleton.elim p _) hp]
  simp only [HotPlus.fiberOver, comp_fiber, eqToHom_trans_assoc]
  erw [eqToHom_refl, Category.id_comp]
  rfl

/-- An object of `hot⁺(M·)` over BD's index category `(∆) = SemiSimplexCategory`, for the
constant family at `ℚ`-vector spaces (abelian fibres, exact transition functors):
`Aₙ = ℚ^{[n]}`, the functions on the `n + 1` vertices of `Δn`. The family is constant (every
transition functor is the identity), so this example is degenerate.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
7.4.10.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
def hotPlusVertexFunctions :
    HotPlus ((Functor.const SemiSimplexCategory).obj (Cat.of (ModuleCat.{0} ℚ))) :=
  ⟨fun n => ModuleCat.of ℚ (Fin (n.len + 1) → ℚ)⟩

/-- The components of `hotPlusVertexFunctions`: `Aₙ = ℚ^{[n]}`. -/
theorem hotPlusVertexFunctions_obj (n : SemiSimplexCategory) :
    (hotPlusVertexFunctions.obj n : ModuleCat.{0} ℚ) = ModuleCat.of ℚ (Fin (n.len + 1) → ℚ) :=
  rfl

/-- The components of `hotPlusVertexFunctions` are nonzero: the one at `⦋n⦌ₛ` has dimension
`n + 1`. (The family itself is constant.) -/
theorem finrank_hotPlusVertexFunctions_obj (n : ℕ) :
    Module.finrank ℚ (ModuleCat.of ℚ (Fin (⦋n⦌ₛ.len + 1) → ℚ)) = n + 1 := by
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

end Hot

section Vertex

open Grothendieck Simplicial

/-- The truncation `[0, m] → [0, n]`, `j ↦ min j n`, a retraction of the inclusion of the first
`n + 1` vertices. -/
def truncRetract (n m : SemiSimplexCategory) : Fin (m.len + 1) → Fin (n.len + 1) :=
  fun j => ⟨min j.val n.len, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Truncations compose: truncating `[0, m]` to `[0, l]` and then to `[0, n]` is truncating to
`[0, n]`. -/
theorem truncRetract_comp {n l m : SemiSimplexCategory} (hnl : n.len ≤ l.len) :
    truncRetract n m = truncRetract n l ∘ truncRetract l m := by
  funext j
  ext
  simp only [truncRetract, Function.comp_apply]
  omega

/-- A morphism `⦋n⦌ₛ ⟶ ⦋m⦌ₛ` of `(∆)` forces `n ≤ m`. -/
theorem len_le_of_hom {n m : SemiSimplexCategory} (α : n ⟶ m) : n.len ≤ m.len := by
  simpa only [Fintype.card_fin, add_le_add_iff_right] using
    Fintype.card_le_of_embedding (SemiSimplexCategory.homEquiv α).toEmbedding

universe u v

/-- The vertex family over `(∆)` with values in `E`: `F ⦋n⦌ₛ = (Fin (n + 1) → E)`, the
`E`-valued families on the vertices of `Δn`, and for `α : ⦋n⦌ₛ ⟶ ⦋m⦌ₛ` the transition functor
`α·` is pull-back along the truncation `[0, m] → [0, n]`, so that `(α·X)_j = X_{min j n}`. The
transition functors are strictly functorial and, for `n < m`, not the identity; for `E` abelian
the fibres are abelian and the transition functors exact, which is BD's setting (7.4.1). -/
def vertexFamily (E : Type u) [Category.{v} E] : SemiSimplexCategory ⥤ Cat.{v, u} where
  obj n := Cat.of (Fin (n.len + 1) → E)
  map {n m} _ := (Pi.comap (fun _ : Fin (n.len + 1) => E) (truncRetract n m)).toCatHom
  map_id n := by
    have : truncRetract n n = id := by
      funext j; ext; simp only [truncRetract, id_eq]; omega
    rw [this]
    rfl
  map_comp {n l m} α β := by
    rw [truncRetract_comp (m := m) (len_le_of_hom α)]
    rfl

variable {E : Type u} [Category.{v} E] [Preadditive E]

/-- The pi category `Fin k → E` of a preadditive `E` is preadditive, pointwise. -/
instance piFinPreadditive (k : ℕ) : Preadditive (Fin k → E) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ _ _ _ := funext fun _ => Preadditive.add_comp _ _ _ _ _ _
  comp_add _ _ _ _ _ _ := funext fun _ => Preadditive.comp_add _ _ _ _ _ _

/-- The fibres of the vertex family are preadditive. -/
instance vertexFamily_obj_preadditive (n : SemiSimplexCategory) :
    Preadditive ((vertexFamily E).obj n) :=
  piFinPreadditive (n.len + 1)

/-- The transition functors of the vertex family are additive. -/
instance vertexFamily_map_additive {n m : SemiSimplexCategory} (α : n ⟶ m) :
    ((vertexFamily E).map α).toFunctor.Additive where
  map_add := rfl

/-- An object of `hot⁺(M·)` for the non-constant vertex family at `ℚ`-vector spaces over BD's
`(∆)`: `Aₙ = (ℚ, ℚ², …, ℚ^{n+1})`, the family on the vertices of `Δn` with `ℚ^{i+1}` at the
vertex `i`. The category `hot⁺` of this family is additive by `HotPlus.preadditive`.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
def hotPlusVertexModel : HotPlus (vertexFamily (ModuleCat.{0} ℚ)) :=
  ⟨fun _ (i : Fin _) => ModuleCat.of ℚ (Fin (i.val + 1) → ℚ)⟩

/-- The face `⦋0⦌ₛ ⟶ ⦋1⦌ₛ` of `(∆)` with image the vertex `1`. -/
def face01 : ⦋0⦌ₛ ⟶ ⦋1⦌ₛ := SemiSimplexCategory.homEquiv.symm
  (OrderEmbedding.ofStrictMono (fun _ => 1) fun a b h => absurd h (by
    have ha : a.val < 0 + 1 := a.2
    have hb : b.val < 0 + 1 := b.2
    rw [Fin.lt_def]
    omega))

omit [Preadditive E] in
/-- In the vertex family the transition functor of the face `⦋0⦌ₛ ⟶ ⦋1⦌ₛ` sends a family `X` on
the one vertex of `Δ0` to the constant family `(X₀, X₀)` on `Δ1`. -/
theorem vertexFamily_map_face01_obj (X : Fin 1 → E) :
    ((vertexFamily E).map face01).toFunctor.obj X = fun _ => X 0 := by
  funext j
  exact congrArg X (Fin.ext (Nat.min_zero _))

omit [Preadditive E] in
/-- The vertex family is not constant in the sense of A4: its transition functor at the face
`⦋0⦌ₛ ⟶ ⦋1⦌ₛ` is not an identity (the fibres differ) and misses the family `(d, d')` on `Δ1`
when `d ≠ d'`. -/
theorem vertexFamily_map_face01_ne (d d' : E) (h : d ≠ d') :
    ((vertexFamily E).map face01).toFunctor.obj (fun _ => d) ≠ ![d, d'] := by
  intro e
  exact h (congrFun e 1)

end Vertex

section TPlus

open Grothendieck Simplicial SemiSimplexCategory

universe v₁ u₁

variable {G : SemiSimplexCategory ⥤ Cat.{v₁, u₁}} [∀ c, Preadditive (G.obj c)]
  [∀ ⦃a b : SemiSimplexCategory⦄ (f : a ⟶ b), (G.map f).toFunctor.Additive]

omit [∀ c, Preadditive (G.obj c)]
  [∀ ⦃a b : SemiSimplexCategory⦄ (f : a ⟶ b), (G.map f).toFunctor.Additive] in
/-- The structure map of a lax section over an identity arrow is the identity. -/
theorem str_id (s : LaxSection G) (c : SemiSimplexCategory) : LaxSection.str s (𝟙 c) = 𝟙 _ := by
  simp only [LaxSection.str, Functor.whiskeringRight_obj_obj, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.hom_inv_id]

omit [∀ c, Preadditive (G.obj c)]
  [∀ ⦃a b : SemiSimplexCategory⦄ (f : a ⟶ b), (G.map f).toFunctor.Additive] in
/-- `HotPlus.fiberOver` depends only on the morphism of `∫ G`. -/
theorem fiberOver_congr {X Y : Grothendieck G} {u v : X ⟶ Y} (e : u = v)
    {α : X.base ⟶ Y.base} (h : u.base = α) (h' : v.base = α) :
    HotPlus.fiberOver u h = HotPlus.fiberOver v h' := by
  subst e; rfl

/-- The sign of the `i`-th face is `(-1)^i`. -/
theorem faceSign_face {n : ℕ} (i : Fin (n + 2)) : homFaceSign (face i) = (-1) ^ (i : ℕ) := by
  have h : ∀ j, (homEquiv (face i) j : ℕ) = (i.succAbove j : ℕ) := fun j => by
    simp only [face, homOfMono, toSimplexCategory_obj, SimplexCategory.δ, SimplexCategory.mkHom,
      SimplexCategory.Hom.toOrderHom_mk, Equiv.apply_symm_apply, OrderEmbedding.coe_ofStrictMono]
    rfl
  simp only [homFaceSign, h]
  rw [Fin.sum_univ_succAbove (fun k : Fin (n + 2) => (k : ℕ)) i]
  simp only [Int.reduceNeg, add_tsub_cancel_right]

/-- The identity component of the differential of `t⁺M` (BD 7.4.10): at `id_{Δm}` the component
`(t⁺M)^a_m ⟶ (t⁺M)^{a+1}_m` is `(-1)^m d_{M_m}`, the differential of `M` in degree `a - m`
moved to lie over `Δm` (`LaxSection.evHom`). Catches a `t⁺M` without the internal differential
of `M` or without its sign `(-1)^m`.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem tPlusObj_d_app_id (M : CochainComplex (LaxSection G) ℤ) (a : ℤ)
    (x : SemiSimplexCategory) :
    (tPlusObj G M).d a (a + 1) x x (𝟙 x) =
      HotPlus.fiberOver (LaxSection.evHom (((-1 : ℤ) ^ x.len) • M.d (a - x.len) (a + 1 - x.len)) x)
        (LaxSection.evHom_base _ x) := by
  simp only [tPlusObj, CochainComplex.of_d]
  change LaxSection.fiberOverEvHom (LaxSection.str _ (𝟙 x)) (LaxSection.str_base _ _)
    (tPlusDiff M a (𝟙 x)) = _
  have hd : tPlusDiff M a (𝟙 x) = ((-1 : ℤ) ^ x.len) • M.d (a - x.len) (a + 1 - x.len) := by
    have h0 : xOfEq M (a - x.len) (a + 1 - x.len) = 0 := dif_neg (by omega)
    simp only [tPlusDiff, h0, smul_zero, add_zero]
  rw [LaxSection.fiberOverEvHom_apply]
  exact fiberOver_congr (by rw [hd, str_id, Category.id_comp]) _ _

/-- The face components of the differential of `t⁺M` (BD 7.4.10): at the `i`-th face
`α_i : Δn ↪ Δ(n+1)` the component `α_i·(t⁺M)^a_n ⟶ (t⁺M)^{a+1}_{n+1}` is `(-1)^i α_i^*`, the
structure map of the lax section `M^{a-n}` over `α_i` (followed by the identification
`M^{a-n} = M^{a+1-(n+1)}`). Catches a `t⁺M` whose differential has no face components (only the
internal differential), and one with the face sign dropped.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem tPlusObj_d_app_face (M : CochainComplex (LaxSection G) ℤ) (a : ℤ) {n : ℕ}
    (i : Fin (n + 2)) :
    (tPlusObj G M).d a (a + 1) ⦋n⦌ₛ ⦋n + 1⦌ₛ (face i) =
      ((-1 : ℤ) ^ (i : ℕ)) • HotPlus.fiberOver (LaxSection.str (M.X (a - n)) (face i) ≫
        LaxSection.evHom (M.XIsoOfEq (by omega : a - n = a + 1 - ((n + 1 : ℕ) : ℤ))).hom
          ⦋n + 1⦌ₛ)
        (by simp only [comp_base, LaxSection.str_base, LaxSection.evHom_base,
          Category.comp_id]) := by
  simp only [tPlusObj, CochainComplex.of_d]
  change LaxSection.fiberOverEvHom (LaxSection.str _ (face i)) (LaxSection.str_base _ _)
    (tPlusDiff M a (face i)) = _
  have hd : tPlusDiff M a (face i) =
      ((-1 : ℤ) ^ (i : ℕ)) • (M.XIsoOfEq (by omega : a - n = a + 1 - ((n + 1 : ℕ) : ℤ))).hom := by
    have h0 : M.d (a - n) (a + 1 - ((n + 1 : ℕ) : ℤ)) = 0 :=
      M.shape _ _ (by simp only [ComplexShape.up_Rel]; omega)
    have h1 : xOfEq M (a - n) (a + 1 - ((n + 1 : ℕ) : ℤ)) =
        (M.XIsoOfEq (by omega : a - n = a + 1 - ((n + 1 : ℕ) : ℤ))).hom := dif_pos _
    simp only [tPlusDiff, h0, h1, smul_zero, zero_add, faceSign_face]
  rw [hd, map_zsmul, LaxSection.fiberOverEvHom_apply]

/-- `t⁺(l)` at identity arrows (BD 7.4.10): the `id_{Δm}`-component of `t⁺(l)` in degree `a` is
`l` in degree `a - m`, moved to lie over `Δm`. Catches a `t⁺` that is zero on morphisms.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem tPlus_map_f_app_id {M M' : CochainComplex (LaxSection G) ℤ} (l : M ⟶ M') (a : ℤ)
    (x : SemiSimplexCategory) :
    ((tPlus G).map l).f a x x (𝟙 x) =
      HotPlus.fiberOver (LaxSection.evHom (l.f (a - x.len)) x) (LaxSection.evHom_base _ x) := by
  change LaxSection.fiberOverEvHom (LaxSection.str _ (𝟙 x)) (LaxSection.str_base _ _)
    (tPlusMap l a (𝟙 x)) = _
  have hl : tPlusMap l a (𝟙 x) = l.f (a - x.len) := by
    simp only [tPlusMap, xOfEq, ↓reduceDIte, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom,
      Category.comp_id]
  rw [LaxSection.fiberOverEvHom_apply]
  exact fiberOver_congr (by rw [hl, str_id, Category.id_comp]) _ _

/-- `t⁺(l)` away from identity arrows (BD 7.4.10): its component at any arrow `α : x ⟶ y` with
`x ≠ y`, in particular at every face, is zero. Catches a `t⁺(l)` with face components.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem tPlus_map_f_app_of_ne {M M' : CochainComplex (LaxSection G) ℤ} (l : M ⟶ M') (a : ℤ)
    {x y : SemiSimplexCategory} (α : x ⟶ y) (h : x.len ≠ y.len) :
    ((tPlus G).map l).f a x y α = 0 := by
  change LaxSection.fiberOverEvHom (LaxSection.str _ α) (LaxSection.str_base _ _)
    (tPlusMap l a α) = 0
  have hl : tPlusMap l a α = 0 := by
    have h0 : xOfEq M' (a - x.len) (a - y.len) = 0 := dif_neg (by omega)
    simp only [tPlusMap, h0, comp_zero]
  rw [hl, map_zero]

end TPlus

section SFunctors

open Grothendieck Simplicial

universe v₃ u₃

variable {G : SemiSimplexCategory ⥤ Cat.{v₃, u₃}} [∀ c, Preadditive (G.obj c)]
  [∀ ⦃a b : SemiSimplexCategory⦄ (f : a ⟶ b), (G.map f).toFunctor.Additive]
  [∀ c, HasFiniteBiproducts (G.obj c)]

/-- The terms of `s⁻A` (BD 7.4.10): `(s⁻A)^a` is `s⁻` of the term `A^a` in the same degree, the
colax section `(⊕_{β : Δn → Δm} β·A_n^a)_m`. Catches an `s⁻` that shifts degrees.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem sMinus_obj_X (A : ChotPlus G) (a : ℤ) :
    ((sMinus G).obj A).X a = (sMinusTerm G).obj (A.X a) :=
  rfl

/-- The differential of `s⁻A` (BD 7.4.10) is `s⁻` of the differential of `A`, whose entries are
sums over factorisations. Catches an `s⁻` whose differential is not induced by that of `A`.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem sMinus_obj_d (A : ChotPlus G) (a b : ℤ) :
    ((sMinus G).obj A).d a b = (sMinusTerm G).map (A.d a b) :=
  rfl

/-- The colax structure maps of `s⁻A` (BD 7.4.10) are the projections onto the summands that
factor through `α`: read in `sec⁻ = (sec⁺(M°·))°`, the structure map over `α : Δn → Δm` sends the
summand at `γ : Δk → Δn` to the summand at `γ ≫ α`. Catches structure maps that mix summands.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem sMinusTerm_str (A : HotPlus G) {n m : SemiSimplexCategory} (α : n ⟶ m)
    (j : Σ k : SemiSimplexCategory, k ⟶ n) :
    ((G ⋙ Cat.opFunctor).map α).toFunctor.map
        (biproduct.ι (freeSummand (H := G ⋙ Cat.opFunctor) (fun k => Opposite.op (A.obj k)) n) j) ≫
      (((sMinusTerm G).obj A).unop.1.map α).fiber =
      eqToHom (map_map_obj (F := G ⋙ Cat.opFunctor) j.2 α _) ≫
        biproduct.ι (freeSummand (H := G ⋙ Cat.opFunctor) (fun k => Opposite.op (A.obj k)) m)
          ⟨j.1, j.2 ≫ α⟩ :=
  map_ι_freeStr _ α j

/-- The terms of `s⁺A` (BD 7.4.10): `(s⁺A)^a` is `s⁺` of the term `A^a` in the same degree.
Catches an `s⁺` that shifts degrees.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem sPlus_obj_X (A : ChotMinus G) (a : ℤ) :
    ((sPlus G).obj A).X a = (sPlusTerm G).obj (A.X a) :=
  rfl

/-- The lax structure maps of `s⁺A` (BD 7.4.10) include the summand at `γ : Δk → Δn` in the
summand at `γ ≫ α`. Catches structure maps that mix summands.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem sPlusTerm_str (A : HotMinus G) {n m : SemiSimplexCategory} (α : n ⟶ m)
    (j : Σ k : SemiSimplexCategory, k ⟶ n) :
    (G.map α).toFunctor.map (biproduct.ι (freeSummand (fun k => (A.unop.obj k).unop) n) j) ≫
      (((sPlusTerm G).obj A).1.map α).fiber =
      eqToHom (map_map_obj j.2 α _) ≫
        biproduct.ι (freeSummand (fun k => (A.unop.obj k).unop) m) ⟨j.1, j.2 ≫ α⟩ :=
  map_ι_freeStr _ α j

/-- The differential of `s⁺A` (BD 7.4.10) is `s⁺` of the differential of `A`.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem sPlus_obj_d (A : ChotMinus G) (a b : ℤ) :
    ((sPlus G).obj A).d a b = (sPlusTerm G).map (A.d a b) :=
  rfl

omit [∀ c, HasFiniteBiproducts (G.obj c)] in
/-- The terms of `t⁻N` (BD 7.4.10, by duality): `(t⁻N)^a` is the opposite of `(t⁺N°)^{-a}`, for
`N°` the complex of lax sections of `M°·` with `(N°)^n = (N^{-n})°`.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem tMinus_obj_X (N : CochainComplex (ColaxSection G) ℤ) (a : ℤ) :
    (((tMinus G).obj N).X a).unop = (tPlusObj (G ⋙ Cat.opFunctor)
      ((CochainComplex.opEquivalence _).inverse.obj N).unop).X (-a) :=
  rfl

omit [∀ c, HasFiniteBiproducts (G.obj c)] in
/-- `t⁻(l)` away from identity arrows (BD 7.4.10): its component at any `α : x ⟶ y` with
`x ≠ y` is zero, as for `t⁺`. Catches a `t⁻(l)` with face components.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem tMinus_map_f_app_of_ne {N N' : CochainComplex (ColaxSection G) ℤ} (l : N ⟶ N') (a : ℤ)
    {x y : SemiSimplexCategory} (α : x ⟶ y) (h : x.len ≠ y.len) :
    (((tMinus G).map l).f a).unop x y α = 0 :=
  tPlus_map_f_app_of_ne (G := G ⋙ Cat.opFunctor) _ (-a) α h

omit [∀ c, HasFiniteBiproducts (G.obj c)] in
/-- BD's degree law for `t⁻` (7.4.10), `(t⁻N)^a_m = N_m^{a+m}`: the value at `⦋m⦌ₛ` of the term
of `t⁻N` in degree `a` is the fibre at `⦋m⦌ₛ` of the colax section `N^{a+m}` (read in
`sec⁻ = (sec⁺(M°·))°`: the value at `⦋m⦌ₛ`, moved over `⦋m⦌ₛ`, of the lax section `(N^{a+m})°`
of `M°·`). Catches a `t⁻` with the degrees of `t⁺` (`N_m^{a-m}`), i.e. without the degree reversal
of `CochainComplex.opEquivalence`, and one with the degree shift dropped.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem tMinus_obj_X_obj (N : CochainComplex (ColaxSection G) ℤ) (a : ℤ)
    (m : SemiSimplexCategory) :
    (((tMinus G).obj N).X a).unop.obj m = (LaxSection.ev (N.X (a + m.len)).unop m).fiber := by
  change (LaxSection.ev (N.X (-(-a - m.len))).unop m).fiber = _
  rw [neg_sub, sub_neg_eq_add, add_comm]

omit [∀ c, HasFiniteBiproducts (G.obj c)] in
/-- `t⁻(l)` at identity arrows (BD 7.4.10): under the identification `(t⁻N)^a_m = N_m^{a+m}` of
`tMinus_obj_X_obj`, the `id_{Δm}`-component of `t⁻(l)` in degree `a` is `l` in degree `a + m`,
moved to lie over `Δm`. Catches a `t⁻` that is zero on morphisms, or that takes `l` in another
degree.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem tMinus_map_f_app_id {N N' : CochainComplex (ColaxSection G) ℤ} (l : N ⟶ N') (a : ℤ)
    (m : SemiSimplexCategory) :
    (((tMinus G).map l).f a).unop m m (𝟙 m) =
      eqToHom (congrArg ((G ⋙ Cat.opFunctor).map (𝟙 m)).toFunctor.obj
          (tMinus_obj_X_obj N' a m)) ≫
        HotPlus.fiberOver (LaxSection.evHom (l.f (a + m.len)).unop m)
          (LaxSection.evHom_base _ m) ≫ eqToHom (tMinus_obj_X_obj N a m).symm := by
  have key : ∀ (b b' : ℤ) (_ : b = b')
      (p : ((G ⋙ Cat.opFunctor).map (𝟙 m)).toFunctor.obj
          (LaxSection.ev (N'.X b).unop m).fiber =
        ((G ⋙ Cat.opFunctor).map (𝟙 m)).toFunctor.obj (LaxSection.ev (N'.X b').unop m).fiber)
      (q : (LaxSection.ev (N.X b').unop m).fiber = (LaxSection.ev (N.X b).unop m).fiber),
      HotPlus.fiberOver (LaxSection.evHom (l.f b).unop m) (LaxSection.evHom_base _ m) =
        eqToHom p ≫ HotPlus.fiberOver (LaxSection.evHom (l.f b').unop m)
          (LaxSection.evHom_base _ m) ≫ eqToHom q := by
    intro b b' hb p q
    subst hb
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  refine (tPlus_map_f_app_id (G := G ⋙ Cat.opFunctor) _ (-a) m).trans ?_
  exact key _ _ (by change -(-a - (m.len : ℤ)) = _; rw [neg_sub, sub_neg_eq_add, add_comm]) _ _

/-- The arrows `l ⟶ k'` of `(∆)` through which `β' : k' ⟶ m` factors a given `β : l ⟶ m` are
finitely many. -/
noncomputable instance fintypeFactorThrough {l k' m : SemiSimplexCategory} (β' : k' ⟶ m)
    (β : l ⟶ m) : Fintype {δ : l ⟶ k' // δ ≫ β' = β} :=
  have : Finite (l ⟶ k') := by
    have : Finite (Fin (l.len + 1) ↪o Fin (k'.len + 1)) :=
      Finite.of_injective _ DFunLike.coe_injective
    exact Finite.of_equiv _ SemiSimplexCategory.homEquiv.symm
  Fintype.ofFinite _

omit [∀ c, Preadditive (G.obj c)]
  [∀ ⦃a b : SemiSimplexCategory⦄ (f : a ⟶ b), (G.map f).toFunctor.Additive]
  [∀ c, HasFiniteBiproducts (G.obj c)] in
/-- The entry of the matrix of `freeLift (freeData B) (freeCol h)` (conjugated by a pair of
inverse `eqToHom`s) from the summand at `β' : k' ⟶ m` to the summand at `β : l ⟶ m` is
`Σ_{δ ≫ β' = β} β'·h_δ`. -/
theorem freeLift_freeCol_entry {H : SemiSimplexCategory ⥤ Cat.{v₃, u₃}}
    [∀ c, Preadditive (H.obj c)]
    [∀ ⦃a b : SemiSimplexCategory⦄ (f : a ⟶ b), (H.map f).toFunctor.Additive]
    [∀ c, HasFiniteBiproducts (H.obj c)] {A B : ∀ k, H.obj k}
    (h : ∀ ⦃k k' : SemiSimplexCategory⦄ (δ : k ⟶ k'), A k' ⟶ (H.map δ).toFunctor.obj (B k))
    {m k' l : SemiSimplexCategory} (β' : k' ⟶ m) (β : l ⟶ m) {Z : H.obj m}
    (p : freeObj A m = Z) (q : Z = freeObj A m) :
    biproduct.ι (freeSummand A m) ⟨k', β'⟩ ≫ eqToHom p ≫
        (eqToHom q ≫ freeLift (freeData B) (freeCol h) m) ≫
          biproduct.π (freeSummand B m) ⟨l, β⟩ =
      ∑ δ : {δ : l ⟶ k' // δ ≫ β' = β}, (H.map β').toFunctor.map (h δ.1) ≫
        eqToHom (by rw [map_map_obj, δ.2]) := by
  rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Category.assoc,
    ι_freeLift, Category.assoc]
  simp only [freeData, freeStr, freeCol, Preadditive.comp_sum, Preadditive.sum_comp,
    Category.assoc]
  refine (Fintype.sum_of_injective (fun δ : {δ : l ⟶ k' // δ ≫ β' = β} =>
    (⟨l, δ.1⟩ : Σ k : SemiSimplexCategory, k ⟶ k')) ?_ _ _ ?_ ?_).symm
  · intro δ δ' e
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
  · rintro ⟨l', δ'⟩ hj
    rw [biproduct.ι_π_ne _ ?_, comp_zero, comp_zero, comp_zero]
    intro e
    obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.1 e
    exact hj ⟨⟨δ', eq_of_heq e'⟩, rfl⟩
  · intro δ
    rw [← Functor.map_comp_assoc, biproduct.lift_π,
      Grothendieck.ι_π_of_eq _ (by rw [δ.2] :
        (⟨l, δ.1 ≫ β'⟩ : Σ k : SemiSimplexCategory, k ⟶ m) = ⟨l, β⟩), eqToHom_trans]

/-- A matrix entry of `s⁻` on morphisms (BD 7.4.10): for `f : A ⟶ B` in `hot⁺`, the entry of
`s⁻(f)` at `⦋m⦌ₛ` from the summand `β·A_l` at `β : l ⟶ m` of `(s⁻A)_m` to the summand `β'·B_{k'}`
at `β' : k' ⟶ m` of `(s⁻B)_m` is `Σ_{δ ≫ β' = β} β'·f_δ`, the sum over the factorisations of `β`
through `β'`. It is read in `sec⁻ = (sec⁺(M°·))°`, where the component of `s⁻(f)` at `⦋m⦌ₛ` is a
morphism `(s⁻B)_m ⟶ (s⁻A)_m` of the opposite fibre and `ι`, `π` are its inclusions and projections
of summands. Catches an `s⁻` on morphisms that keeps only the diagonal entries `f_{𝟙}`, one
without the transition functor `β'·`, and one summing over other arrows than the factorisations.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem sMinusTerm_map_entry {A B : HotPlus G} (f : A ⟶ B) {m k' l : SemiSimplexCategory}
    (β' : k' ⟶ m) (β : l ⟶ m) :
    biproduct.ι (freeSummand (H := G ⋙ Cat.opFunctor) (fun k => Opposite.op (B.obj k)) m)
        ⟨k', β'⟩ ≫
      eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor
          ((G ⋙ Cat.opFunctor).map_id m)) _).symm ≫
        (((sMinusTerm G).map f).unop.1.app m).fiber ≫
          biproduct.π (freeSummand (H := G ⋙ Cat.opFunctor) (fun k => Opposite.op (A.obj k)) m)
            ⟨l, β⟩ =
      ∑ δ : {δ : l ⟶ k' // δ ≫ β' = β},
        ((G ⋙ Cat.opFunctor).map β').toFunctor.map (f l k' δ.1).op ≫
          eqToHom ((map_map_obj (F := G ⋙ Cat.opFunctor) δ.1 β' (Opposite.op (A.obj l))).trans
            (congrArg (fun γ => ((G ⋙ Cat.opFunctor).map γ).toFunctor.obj _) δ.2)) := by
  change _ ≫ eqToHom _ ≫ (eqToHom _ ≫ freeLift (freeData (H := G ⋙ Cat.opFunctor)
    (fun k => Opposite.op (A.obj k))) (freeCol (fun _ _ δ => (f _ _ δ).op)) m) ≫ _ = _
  exact freeLift_freeCol_entry _ β' β _ _

/-- A matrix entry of `s⁺` on morphisms (BD 7.4.10, dual to `sMinusTerm_map_entry`): for
`g : A ⟶ B` in `hot⁻`, with components `g_δ : A_{k'} ⟶ δ·B_l` in `M·`, the entry of `s⁺(g)` at
`⦋m⦌ₛ` from the summand `β'·A_{k'}` at `β' : k' ⟶ m` of `(s⁺A)_m` to the summand `β·B_l` at
`β : l ⟶ m` of `(s⁺B)_m` is `Σ_{δ ≫ β' = β} β'·g_δ`. Catches an `s⁺` on morphisms that keeps
only the diagonal entries, one without the transition functor `β'·`, and one summing over other
arrows than the factorisations.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem sPlusTerm_map_entry {A B : HotMinus G} (g : A ⟶ B) {m k' l : SemiSimplexCategory}
    (β' : k' ⟶ m) (β : l ⟶ m) :
    biproduct.ι (freeSummand (fun k => (A.unop.obj k).unop) m) ⟨k', β'⟩ ≫
      eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor (G.map_id m)) _).symm ≫
        (((sPlusTerm G).map g).1.app m).fiber ≫
          biproduct.π (freeSummand (fun k => (B.unop.obj k).unop) m) ⟨l, β⟩ =
      ∑ δ : {δ : l ⟶ k' // δ ≫ β' = β},
        (G.map β').toFunctor.map (g.unop l k' δ.1).unop ≫
          eqToHom ((map_map_obj (F := G) δ.1 β' (B.unop.obj l).unop).trans
            (congrArg (fun γ => (G.map γ).toFunctor.obj _) δ.2)) := by
  change _ ≫ eqToHom _ ≫ (eqToHom _ ≫ freeLift (freeData (H := G)
    (fun k => (B.unop.obj k).unop)) (freeCol (fun _ _ δ => (g.unop _ _ δ).unop)) m) ≫ _ = _
  exact freeLift_freeCol_entry _ β' β _ _

end SFunctors

section LaxSectionDataModel

open Grothendieck Simplicial

/-- The constant family at `ModuleCat ℚ` over BD's index category `(∆) = SemiSimplexCategory`. -/
abbrev constRatFamily : SemiSimplexCategory ⥤ Cat.{0, 1} :=
  (Functor.const SemiSimplexCategory).obj (Cat.of (ModuleCat.{0} ℚ))

/-- The fibres of the constant family at `ModuleCat ℚ` are preadditive. -/
instance constRatFamily_preadditive (c : SemiSimplexCategory) :
    Preadditive (constRatFamily.obj c) :=
  inferInstanceAs (Preadditive (ModuleCat.{0} ℚ))

/-- The transition functors of the constant family at `ModuleCat ℚ` are additive. -/
instance constRatFamily_additive {a b : SemiSimplexCategory} (f : a ⟶ b) :
    (constRatFamily.map f).toFunctor.Additive :=
  inferInstanceAs (𝟭 (ModuleCat.{0} ℚ)).Additive

/-- The fibres of the constant family at `ModuleCat ℚ` have finite biproducts. -/
instance constRatFamily_hasFiniteBiproducts (c : SemiSimplexCategory) :
    HasFiniteBiproducts (constRatFamily.obj c) :=
  Abelian.hasFiniteBiproducts (C := ModuleCat.{0} ℚ)

/-- The free lax section `(⊕_{β : Δk → Δm} β·ℚ)_m` (BD 7.4.10, the terms of `s⁺`) of the
constant family at `ModuleCat ℚ` over `SemiSimplexCategory`, on the family `A_k = ℚ`: its value
at `⦋m⦌ₛ` is the free `ℚ`-module on the arrows into `⦋m⦌ₛ`, and its structure map over `α`
sends the summand at `γ` to the summand at `γ ≫ α`. The family is constant (every transition
functor is the identity), so this witness is degenerate; the labelled model is
`freeLaxSectionDataVertex`.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
noncomputable def freeLaxSectionDataRat : LaxSectionData constRatFamily :=
  freeData (fun _ => ModuleCat.of ℚ ℚ)

/-- Non-degeneracy of `freeLaxSectionDataRat`: every value `⊕_{β : Δk → Δm} ℚ` is nonzero, as
it contains the summand `ℚ` at `β = 𝟙`.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem freeLaxSectionDataRat_obj_not_isZero (m : SemiSimplexCategory) :
    ¬ IsZero (freeLaxSectionDataRat.obj m) := by
  intro h
  let f := freeSummand (H := constRatFamily) (fun _ => ModuleCat.of ℚ ℚ) m
  have hid : 𝟙 (f ⟨m, 𝟙 m⟩) = 0 := by
    rw [← biproduct.ι_π_self f ⟨m, 𝟙 m⟩, h.eq_of_tgt (biproduct.ι f ⟨m, 𝟙 m⟩) 0]
    exact zero_comp
  have hz : IsZero (ModuleCat.of ℚ ℚ) := (IsZero.iff_id_eq_zero _).2 hid
  exact (not_subsingleton ℚ) (ModuleCat.isZero_iff_subsingleton.1 hz)

/-- The pi category `Fin k → ModuleCat ℚ` has finite products, pointwise. -/
instance piFinModuleCat_hasFiniteProducts (k : ℕ) :
    HasFiniteProducts (Fin k → ModuleCat.{0} ℚ) :=
  ⟨fun _ => ⟨fun _ => pi.hasLimit_of_hasLimit_comp_eval⟩⟩

/-- The fibres `Fin (n + 1) → ModuleCat ℚ` of the vertex family have finite biproducts. -/
instance vertexFamily_hasFiniteBiproducts (c : SemiSimplexCategory) :
    HasFiniteBiproducts ((vertexFamily (ModuleCat.{0} ℚ)).obj c) :=
  HasFiniteBiproducts.of_hasFiniteProducts (C := Fin (c.len + 1) → ModuleCat.{0} ℚ)

/-- The free lax section `(⊕_{β : Δk → Δm} β·A_k)_m` (BD 7.4.10, the terms of `s⁺`) of the
non-constant vertex family `⦋n⦌ₛ ↦ (Fin (n + 1) → ModuleCat ℚ)` over BD's `(∆)`, on the family
`A = hotPlusVertexModel.obj` (`ℚ^{i+1}` at the vertex `i` of `Δk`): its value at `⦋m⦌ₛ` is the
sum over the arrows `β : ⦋k⦌ₛ ⟶ ⦋m⦌ₛ` of the pull-backs of `A_k` along the truncation
`[0, m] → [0, k]`, and its structure map over `α` sends the summand at `γ` to the summand at
`γ ≫ α`. The transition functors of the family are not identities (`vertexFamily_map_face01_ne`).
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
noncomputable def freeLaxSectionDataVertex : LaxSectionData (vertexFamily (ModuleCat.{0} ℚ)) :=
  freeData hotPlusVertexModel.obj

/-- Non-degeneracy of `freeLaxSectionDataVertex`: every value is nonzero, as it contains the
summand `A_m` at `β = 𝟙`, whose component at the vertex `0` is `ℚ`.
Catalogue: rt-def-categories-hot-their-dg-categories-chot-functors-t-s. -/
theorem freeLaxSectionDataVertex_obj_not_isZero (m : SemiSimplexCategory) :
    ¬ IsZero (freeLaxSectionDataVertex.obj m) := by
  intro h
  let f := freeSummand (H := vertexFamily (ModuleCat.{0} ℚ)) hotPlusVertexModel.obj m
  have hid : 𝟙 (f ⟨m, 𝟙 m⟩) = 0 := by
    rw [← biproduct.ι_π_self f ⟨m, 𝟙 m⟩, h.eq_of_tgt (biproduct.ι f ⟨m, 𝟙 m⟩) 0]
    exact zero_comp
  have hid0 : 𝟙 (f ⟨m, 𝟙 m⟩ 0) = 0 := congrFun hid 0
  have hz : IsZero (f ⟨m, 𝟙 m⟩ 0) := (IsZero.iff_id_eq_zero _).2 hid0
  have : Nontrivial (f ⟨m, 𝟙 m⟩ 0) :=
    inferInstanceAs (Nontrivial (Fin ((truncRetract m m 0).val + 1) → ℚ))
  exact not_subsingleton _ (ModuleCat.isZero_iff_subsingleton.1 hz)

end LaxSectionDataModel

end DGCategorySanity
