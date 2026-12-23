import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.TensorCat.CrossingMoves
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.Unitary
import Canon.TensorCat.UnitaryBraiding
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Tests for braidings of unitary fusion categories on particle types

Examples: the braiding isomorphisms of a unitary braided fusion category, restricted to
particle types, are a braiding (`ofBraided`); in the pointed model of an abelian 3-cocycle
`(ω, c)` of absolute value one the crossing of the lines of degrees `g` and `h` is the scalar
`c g h`: the semion has `R = i` on its non-trivial particle, and the lines graded by `ℤ/4` with
`R_{ab} = i^{ab}` have `R_{11} = i`.
Non-examples: graded vector spaces of a group with two elements that do not commute have no
braiding, so those of the permutations of three letters have none; on the lines graded by
`ℤ/2` with trivial associator no braiding has `R = i` on the non-trivial particle, although
these scalars are unitary and satisfy the Yang–Baxter equation.
Properties: the sliding of the crossings across splitting vertices gives, with unitarity, the
other three sliding laws (`ofSplitting`); the opposite crossings form a braiding again, which
for the semion differs from the given one; the Yang–Baxter equation holds also with a crossing
of the opposite kind (`yang_baxter_opposite`); a braiding of a fusion category in Mathlib's
sense is determined by its crossings of particle types, so that the restriction `ofBraided`
loses nothing (`ofBraided_injective`); the crossing with the vacuum is trivial; the
crossings are natural in both particle types; in the pointed model of a 3-cocycle `ω` of
absolute value one on a finite abelian group the crossing scalars of every braiding have
absolute value one and form with `ω` an abelian 3-cocycle, so that the braidings on the lines
are exactly the abelian 3-cocycles `(ω, c)` of absolute value one.
-/

namespace TensorCat.UnitaryBraidingSanity

open CategoryTheory MonoidalCategory

open TensorCat.DaggerCategory

universe v u

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C]

omit [IsFusion ℂ C] [IsUnitaryFusion C] in
/-- If unitary crossings slide across splitting vertices, then so do the opposite
crossings. -/
theorem slidesOverSplitting_dagger (R : ∀ (a b : C) [Simple a] [Simple b], a ⊗ b ⟶ b ⊗ a)
    (h₁ : ∀ (a b : C) [Simple a] [Simple b], R a b ≫ dagger (R a b) = 𝟙 (a ⊗ b))
    (h₂ : ∀ (a b : C) [Simple a] [Simple b], dagger (R a b) ≫ R a b = 𝟙 (b ⊗ a))
    (hs : SlidesOverSplitting R) : SlidesOverSplitting fun p q => dagger (R q p) := by
  intro x y c d _ _ _ _ ψ
  exact ⟨comp_eq_comp_of_inverses (hs x y c d ψ).2 (h₂ d c)
      (cross_left_comp_cross_right x y d (h₁ d x) (h₁ d y)),
    comp_eq_comp_of_inverses (hs x y c d ψ).1 (h₂ c d)
      (cross_right_comp_cross_left x y d (h₁ x d) (h₁ y d))⟩

/-- If crossings slide across splitting vertices, then the adjoints of the crossings slide
across fusion vertices. -/
theorem slidesOverFusion_dagger (X : ∀ (a b : C) [Simple a] [Simple b], a ⊗ b ⟶ b ⊗ a)
    (hs : SlidesOverSplitting X) : SlidesOverFusion fun p q => dagger (X q p) := by
  intro x y c d _ _ _ _ φ
  constructor
  · have h := congrArg dagger (hs x y c d (dagger φ)).2
    rw [dagger_comp, dagger_comp, dagger_cross_left, IsUnitaryFusion.dagger_whiskerRight,
      IsUnitaryFusion.dagger_whiskerLeft, dagger_dagger] at h
    simpa only [Category.assoc] using h
  · have h := congrArg dagger (hs x y c d (dagger φ)).1
    rw [dagger_comp, dagger_comp, dagger_cross_right, IsUnitaryFusion.dagger_whiskerRight,
      IsUnitaryFusion.dagger_whiskerLeft, dagger_dagger] at h
    simpa only [Category.assoc] using h

/-- A braiding from its crossings, their unitarity, the Yang–Baxter equation and the sliding
of the crossings across splitting vertices alone: the sliding of the opposite crossings and
the sliding across fusion vertices follow. -/
def ofSplitting (R : ∀ (a b : C) [Simple a] [Simple b], a ⊗ b ⟶ b ⊗ a)
    (h₁ : ∀ (a b : C) [Simple a] [Simple b], R a b ≫ dagger (R a b) = 𝟙 (a ⊗ b))
    (h₂ : ∀ (a b : C) [Simple a] [Simple b], dagger (R a b) ≫ R a b = 𝟙 (b ⊗ a))
    (yb : ∀ (a b c : C) [Simple a] [Simple b] [Simple c],
      R a b ▷ c ≫ (α_ b a c).hom ≫ b ◁ R a c ≫ (α_ b c a).inv ≫ R b c ▷ a ≫ (α_ c b a).hom =
        (α_ a b c).hom ≫ a ◁ R b c ≫ (α_ a c b).inv ≫ R a c ▷ b ≫ (α_ c a b).hom ≫ c ◁ R a b)
    (hs : SlidesOverSplitting R) : UnitaryBraiding C where
  R := R
  R_comp_dagger := h₁
  dagger_comp_R := h₂
  yang_baxter := yb
  slidesOverSplitting := hs
  slidesOverSplitting_dagger := slidesOverSplitting_dagger R h₁ h₂ hs
  slidesOverFusion := by
    have h := slidesOverFusion_dagger (fun p q => dagger (R q p))
      (slidesOverSplitting_dagger R h₁ h₂ hs)
    simpa only [dagger_dagger] using h
  slidesOverFusion_dagger := slidesOverFusion_dagger R hs

/-- The opposite braiding: every crossing `R p q` is replaced by the crossing of the opposite
kind `(R q p)†`. -/
def opposite (B : UnitaryBraiding C) : UnitaryBraiding C where
  R p q := dagger (B.R q p)
  R_comp_dagger := fun a b _ _ => by
    rw [dagger_dagger]
    exact B.dagger_comp_R b a
  dagger_comp_R := fun a b _ _ => by
    rw [dagger_dagger]
    exact B.R_comp_dagger b a
  yang_baxter := fun a b c _ _ _ => by
    have h := congrArg dagger (B.yang_baxter c b a)
    simp only [dagger_comp, IsUnitaryFusion.dagger_associator,
      IsUnitaryFusion.dagger_associator_inv, IsUnitaryFusion.dagger_whiskerLeft,
      IsUnitaryFusion.dagger_whiskerRight, Category.assoc] at h
    rw [← cancel_epi (α_ a b c).inv, ← cancel_mono (α_ c b a).inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc]
    exact h
  slidesOverSplitting := B.slidesOverSplitting_dagger
  slidesOverSplitting_dagger := by simpa only [dagger_dagger] using B.slidesOverSplitting
  slidesOverFusion := B.slidesOverFusion_dagger
  slidesOverFusion_dagger := by simpa only [dagger_dagger] using B.slidesOverFusion

/-- The crossings of the opposite braiding are the inverses of the crossings: a line passes
under a crossing as it passes over it. -/
theorem opposite_R_comp_R (B : UnitaryBraiding C) (a b : C) [Simple a] [Simple b] :
    (opposite B).R a b ≫ B.R b a = 𝟙 (a ⊗ b) ∧ B.R b a ≫ (opposite B).R a b = 𝟙 (b ⊗ a) :=
  ⟨B.dagger_comp_R b a, B.R_comp_dagger b a⟩

/-- The opposite of the opposite braiding is the braiding. -/
theorem opposite_opposite (B : UnitaryBraiding C) : opposite (opposite B) = B := by
  cases B
  simp only [opposite, dagger_dagger]

/-- The Yang–Baxter equation with a crossing of the opposite kind: the strand `a` passes
across the strands `b` and `c` by the crossings of the braiding while `b` and `c` are exchanged
by the opposite crossing `(R c b)†`. -/
theorem yang_baxter_opposite (B : UnitaryBraiding C) (a b c : C) [Simple a] [Simple b]
    [Simple c] :
    B.R a b ▷ c ≫ (α_ b a c).hom ≫ b ◁ B.R a c ≫ (α_ b c a).inv ≫ dagger (B.R c b) ▷ a ≫
        (α_ c b a).hom =
      (α_ a b c).hom ≫ a ◁ dagger (B.R c b) ≫ (α_ a c b).inv ≫ B.R a c ▷ b ≫
        (α_ c a b).hom ≫ c ◁ B.R a b := by
  have h := comp_eq_comp_of_inverses
    (a := (α_ a c b).hom ≫ a ◁ B.R c b ≫ (α_ a b c).inv)
    (a' := (α_ a b c).hom ≫ a ◁ dagger (B.R c b) ≫ (α_ a c b).inv)
    (f := B.R a b ▷ c ≫ (α_ b a c).hom ≫ b ◁ B.R a c)
    (g := B.R a c ▷ b ≫ (α_ c a b).hom ≫ c ◁ B.R a b)
    (t := (α_ c b a).inv ≫ B.R c b ▷ a ≫ (α_ b c a).hom)
    (t' := (α_ b c a).inv ≫ dagger (B.R c b) ▷ a ≫ (α_ c b a).hom)
    (by simpa only [Category.assoc] using (B.yang_baxter a c b).symm)
    (by
      simp only [Category.assoc]
      rw [Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, B.dagger_comp_R,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id])
    (by
      simp only [Category.assoc]
      rw [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, B.R_comp_dagger, id_whiskerRight,
        Category.id_comp, Iso.inv_hom_id])
  simpa only [Category.assoc] using h.symm

omit [DaggerCategory C] [IsUnitaryFusion C] in
/-- The vacuum, the unit object of a fusion category over the complex numbers, is a particle
type. -/
theorem simple_unit_complex : Simple (𝟙_ C) :=
  simple_unit ℂ

attribute [local instance] simple_unit_complex

omit [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] in
/-- The identity of the tensor product of the unit object and a simple object is not zero. -/
theorem id_unit_tensor_ne_zero (a : C) [Simple a] : 𝟙 (𝟙_ C ⊗ a) ≠ 0 := fun h =>
  id_nonzero a (by rw [← (λ_ a).inv_hom_id, ← Category.id_comp (λ_ a).hom, h,
    Limits.zero_comp, Limits.comp_zero])

omit [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] in
/-- The identity of the tensor product of a simple object and the unit object is not zero. -/
theorem id_tensor_unit_ne_zero (a : C) [Simple a] : 𝟙 (a ⊗ 𝟙_ C) ≠ 0 := fun h =>
  id_nonzero a (by rw [← (ρ_ a).inv_hom_id, ← Category.id_comp (ρ_ a).hom, h,
    Limits.zero_comp, Limits.comp_zero])

/-- The crossing of the vacuum with a particle type is trivial: `R 1 a` is the composite of
the unitors `1 ⊗ a ≅ a ≅ a ⊗ 1`. -/
theorem R_unit_left (B : UnitaryBraiding C) (a : C) [Simple a] :
    B.R (𝟙_ C) a = (λ_ a).hom ≫ (ρ_ a).inv := by
  have hker : Limits.HasKernels C := IsLocallyFinite.hasKernels ℂ C
  have hfin : FiniteDimensional ℂ (a ⟶ a) := IsLocallyFinite.finite_hom (k := ℂ) a a
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨t, ht⟩ := endomorphism_simple_eq_smul_id ℂ ((λ_ a).inv ≫ B.R (𝟙_ C) a ≫ (ρ_ a).hom)
  have hR : B.R (𝟙_ C) a = t • ((λ_ a).hom ≫ (ρ_ a).inv) := by
    calc B.R (𝟙_ C) a
        = (λ_ a).hom ≫ ((λ_ a).inv ≫ B.R (𝟙_ C) a ≫ (ρ_ a).hom) ≫ (ρ_ a).inv := by simp
      _ = t • ((λ_ a).hom ≫ (ρ_ a).inv) := by
        rw [← ht, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
  have hslide := (B.slidesOverSplitting (𝟙_ C) (𝟙_ C) (𝟙_ C) a (λ_ (𝟙_ C)).inv).1
  have hcoh : (λ_ (𝟙_ C)).inv ▷ a ≫ (α_ (𝟙_ C) (𝟙_ C) a).hom ≫
      𝟙_ C ◁ ((λ_ a).hom ≫ (ρ_ a).inv) ≫ (α_ (𝟙_ C) a (𝟙_ C)).inv ≫
        ((λ_ a).hom ≫ (ρ_ a).inv) ▷ 𝟙_ C ≫ (α_ a (𝟙_ C) (𝟙_ C)).hom =
      ((λ_ a).hom ≫ (ρ_ a).inv) ≫ a ◁ (λ_ (𝟙_ C)).inv := by
    monoidal
  have hinv : (((λ_ a).hom ≫ (ρ_ a).inv) ≫ a ◁ (λ_ (𝟙_ C)).inv) ≫
      a ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ a).hom ≫ (λ_ a).inv = 𝟙 _ := by
    monoidal
  rw [hR, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight] at hslide
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul] at hslide
  rw [hcoh] at hslide
  have h1 := congrArg (· ≫ a ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ a).hom ≫ (λ_ a).inv) hslide
  simp only [Linear.smul_comp, hinv] at h1
  have h2 : (t - t * t) • 𝟙 (𝟙_ C ⊗ a) = 0 := by rw [sub_smul, h1, sub_self]
  have h3 : t - t * t = 0 := (smul_eq_zero.mp h2).resolve_right (id_unit_tensor_ne_zero a)
  have h4 : t ≠ 0 := by
    rintro rfl
    have h5 := B.R_comp_dagger (𝟙_ C) a
    rw [hR, zero_smul, Limits.zero_comp] at h5
    exact id_unit_tensor_ne_zero a h5.symm
  have h6 : t = 1 := by
    have h7 : t * (1 - t) = 0 := by linear_combination h3
    rcases mul_eq_zero.mp h7 with h8 | h8
    · exact absurd h8 h4
    · linear_combination -h8
  rw [hR, h6, one_smul]

/-- The crossing of a particle type with the vacuum is trivial: `R a 1` is the composite of
the unitors `a ⊗ 1 ≅ a ≅ 1 ⊗ a`. -/
theorem R_unit_right (B : UnitaryBraiding C) (a : C) [Simple a] :
    B.R a (𝟙_ C) = (ρ_ a).hom ≫ (λ_ a).inv := by
  have hker : Limits.HasKernels C := IsLocallyFinite.hasKernels ℂ C
  have hfin : FiniteDimensional ℂ (a ⟶ a) := IsLocallyFinite.finite_hom (k := ℂ) a a
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨t, ht⟩ := endomorphism_simple_eq_smul_id ℂ ((ρ_ a).inv ≫ B.R a (𝟙_ C) ≫ (λ_ a).hom)
  have hR : B.R a (𝟙_ C) = t • ((ρ_ a).hom ≫ (λ_ a).inv) := by
    calc B.R a (𝟙_ C)
        = (ρ_ a).hom ≫ ((ρ_ a).inv ≫ B.R a (𝟙_ C) ≫ (λ_ a).hom) ≫ (λ_ a).inv := by simp
      _ = t • ((ρ_ a).hom ≫ (λ_ a).inv) := by
        rw [← ht, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
  have hslide := (B.slidesOverSplitting (𝟙_ C) (𝟙_ C) (𝟙_ C) a (λ_ (𝟙_ C)).inv).2
  have hcoh : a ◁ (λ_ (𝟙_ C)).inv ≫ (α_ a (𝟙_ C) (𝟙_ C)).inv ≫
      ((ρ_ a).hom ≫ (λ_ a).inv) ▷ 𝟙_ C ≫ (α_ (𝟙_ C) a (𝟙_ C)).hom ≫
        𝟙_ C ◁ ((ρ_ a).hom ≫ (λ_ a).inv) ≫ (α_ (𝟙_ C) (𝟙_ C) a).inv =
      ((ρ_ a).hom ≫ (λ_ a).inv) ≫ (λ_ (𝟙_ C)).inv ▷ a := by
    monoidal
  have hinv : (((ρ_ a).hom ≫ (λ_ a).inv) ≫ (λ_ (𝟙_ C)).inv ▷ a) ≫
      (λ_ (𝟙_ C)).hom ▷ a ≫ (λ_ a).hom ≫ (ρ_ a).inv = 𝟙 _ := by
    monoidal
  rw [hR, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight] at hslide
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul] at hslide
  rw [hcoh] at hslide
  have h1 := congrArg (· ≫ (λ_ (𝟙_ C)).hom ▷ a ≫ (λ_ a).hom ≫ (ρ_ a).inv) hslide
  simp only [Linear.smul_comp, hinv] at h1
  have h2 : (t - t * t) • 𝟙 (a ⊗ 𝟙_ C) = 0 := by rw [sub_smul, h1, sub_self]
  have h3 : t - t * t = 0 := (smul_eq_zero.mp h2).resolve_right (id_tensor_unit_ne_zero a)
  have h4 : t ≠ 0 := by
    rintro rfl
    have h5 := B.R_comp_dagger a (𝟙_ C)
    rw [hR, zero_smul, Limits.zero_comp] at h5
    exact id_tensor_unit_ne_zero a h5.symm
  have h6 : t = 1 := by
    have h7 : t * (1 - t) = 0 := by linear_combination h3
    rcases mul_eq_zero.mp h7 with h8 | h8
    · exact absurd h8 h4
    · linear_combination -h8
  rw [hR, h6, one_smul]

/-- The crossings are natural in the first particle type: for a morphism `f : c ⟶ c'` of
particle types, `(1 ⊗ f) ∘ R c d = R c' d ∘ (f ⊗ 1)`. In particular the crossings of isomorphic
particle types correspond under the isomorphisms. -/
theorem R_naturality_left (B : UnitaryBraiding C) {c c' : C} [Simple c] [Simple c']
    (f : c ⟶ c') (d : C) [Simple d] : B.R c d ≫ d ◁ f = f ▷ d ≫ B.R c' d := by
  have key : ∀ g : c' ⊗ d ⟶ d ⊗ c',
      (ρ_ c').inv ▷ d ≫ (α_ c' (𝟙_ C) d).hom ≫ c' ◁ ((λ_ d).hom ≫ (ρ_ d).inv) ≫
        (α_ c' d (𝟙_ C)).inv ≫ g ▷ 𝟙_ C ≫ (α_ d c' (𝟙_ C)).hom = g ≫ d ◁ (ρ_ c').inv := by
    intro g
    have h1 : g ▷ 𝟙_ C = (ρ_ (c' ⊗ d)).hom ≫ g ≫ (ρ_ (d ⊗ c')).inv := by simp
    have h2 : (ρ_ c').inv ▷ d ≫ (α_ c' (𝟙_ C) d).hom ≫ c' ◁ ((λ_ d).hom ≫ (ρ_ d).inv) ≫
        (α_ c' d (𝟙_ C)).inv ≫ (ρ_ (c' ⊗ d)).hom = 𝟙 _ := by
      monoidal
    have h3 : (ρ_ (d ⊗ c')).inv ≫ (α_ d c' (𝟙_ C)).hom = d ◁ (ρ_ c').inv := by
      monoidal
    calc (ρ_ c').inv ▷ d ≫ (α_ c' (𝟙_ C) d).hom ≫ c' ◁ ((λ_ d).hom ≫ (ρ_ d).inv) ≫
          (α_ c' d (𝟙_ C)).inv ≫ g ▷ 𝟙_ C ≫ (α_ d c' (𝟙_ C)).hom
        = ((ρ_ c').inv ▷ d ≫ (α_ c' (𝟙_ C) d).hom ≫ c' ◁ ((λ_ d).hom ≫ (ρ_ d).inv) ≫
            (α_ c' d (𝟙_ C)).inv ≫ (ρ_ (c' ⊗ d)).hom) ≫ g ≫
            (ρ_ (d ⊗ c')).inv ≫ (α_ d c' (𝟙_ C)).hom := by
          rw [h1]
          simp only [Category.assoc]
      _ = g ≫ d ◁ (ρ_ c').inv := by rw [h2, h3, Category.id_comp]
  have hs := (B.slidesOverSplitting c' (𝟙_ C) c d (f ≫ (ρ_ c').inv)).1
  rw [R_unit_left, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    key, ← Category.assoc, ← Category.assoc] at hs
  exact (cancel_mono (d ◁ (ρ_ c').inv)).1 hs

/-- The crossings are natural in the second particle type: for a morphism `f : c ⟶ c'` of
particle types, `(f ⊗ 1) ∘ R d c = R d c' ∘ (1 ⊗ f)`. -/
theorem R_naturality_right (B : UnitaryBraiding C) (d : C) [Simple d] {c c' : C} [Simple c]
    [Simple c'] (f : c ⟶ c') : B.R d c ≫ f ▷ d = d ◁ f ≫ B.R d c' := by
  have key : ∀ g : d ⊗ c' ⟶ c' ⊗ d,
      d ◁ (ρ_ c').inv ≫ (α_ d c' (𝟙_ C)).inv ≫ g ▷ 𝟙_ C ≫ (α_ c' d (𝟙_ C)).hom ≫
        c' ◁ ((ρ_ d).hom ≫ (λ_ d).inv) ≫ (α_ c' (𝟙_ C) d).inv = g ≫ (ρ_ c').inv ▷ d := by
    intro g
    have h1 : g ▷ 𝟙_ C = (ρ_ (d ⊗ c')).hom ≫ g ≫ (ρ_ (c' ⊗ d)).inv := by simp
    have h2 : d ◁ (ρ_ c').inv ≫ (α_ d c' (𝟙_ C)).inv ≫ (ρ_ (d ⊗ c')).hom = 𝟙 _ := by
      monoidal
    have h3 : (ρ_ (c' ⊗ d)).inv ≫ (α_ c' d (𝟙_ C)).hom ≫
        c' ◁ ((ρ_ d).hom ≫ (λ_ d).inv) ≫ (α_ c' (𝟙_ C) d).inv = (ρ_ c').inv ▷ d := by
      monoidal
    calc d ◁ (ρ_ c').inv ≫ (α_ d c' (𝟙_ C)).inv ≫ g ▷ 𝟙_ C ≫ (α_ c' d (𝟙_ C)).hom ≫
          c' ◁ ((ρ_ d).hom ≫ (λ_ d).inv) ≫ (α_ c' (𝟙_ C) d).inv
        = (d ◁ (ρ_ c').inv ≫ (α_ d c' (𝟙_ C)).inv ≫ (ρ_ (d ⊗ c')).hom) ≫ g ≫
            (ρ_ (c' ⊗ d)).inv ≫ (α_ c' d (𝟙_ C)).hom ≫
            c' ◁ ((ρ_ d).hom ≫ (λ_ d).inv) ≫ (α_ c' (𝟙_ C) d).inv := by
          rw [h1]
          simp only [Category.assoc]
      _ = g ≫ (ρ_ c').inv ▷ d := by rw [h2, h3, Category.id_comp]
  have hs := (B.slidesOverSplitting c' (𝟙_ C) c d (f ≫ (ρ_ c').inv)).2
  rw [R_unit_right, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    key, ← Category.assoc, ← Category.assoc] at hs
  exact (cancel_mono ((ρ_ c').inv ▷ d)).1 hs

end General

section Braided

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryBraidedFusion C]

/-- The braiding of a unitary braided fusion category, restricted to particle types, is a
braiding in the sense of crossings of particle types. -/
def ofBraided : UnitaryBraiding C :=
  ofSplitting (fun a b => (β_ a b).hom)
    (fun a b _ _ => by rw [IsUnitaryBraidedFusion.dagger_braiding, Iso.hom_inv_id])
    (fun a b _ _ => by rw [IsUnitaryBraidedFusion.dagger_braiding, Iso.inv_hom_id])
    (fun a b c _ _ _ => by rw [← BraidedCategory.yang_baxter, Iso.hom_inv_id_assoc])
    (fun x y c d _ _ _ _ ψ =>
      ⟨by rw [← BraidedCategory.braiding_naturality_left,
          BraidedCategory.braiding_tensor_left_hom],
        by rw [← BraidedCategory.braiding_naturality_right,
          BraidedCategory.braiding_tensor_right_hom]⟩)

/-- The crossings of the braiding of a unitary braided fusion category are its braiding
isomorphisms, and the opposite crossings are the inverse braiding isomorphisms of the
opposite pair. -/
theorem ofBraided_R (a b : C) [Simple a] [Simple b] :
    (ofBraided C).R a b = (β_ a b).hom ∧ (opposite (ofBraided C)).R a b = (β_ b a).inv :=
  ⟨rfl, IsUnitaryBraidedFusion.dagger_braiding b a⟩

end Braided

section Determined

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C]

omit [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] in
/-- Two morphisms out of the image of a semisimple object under a left adjoint functor are
equal when they agree on the images of all morphisms from simple objects. -/
theorem hom_ext_of_leftAdjoint {D : Type*} [Category D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    {X : C} (hX : IsSemisimpleObject X) {Z : D} {f g : F.obj X ⟶ Z}
    (h : ∀ (a : C) [Simple a] (s : a ⟶ X), F.map s ≫ f = F.map s ≫ g) : f = g := by
  obtain ⟨n, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := hX
  apply (adj.homEquiv X Z).injective
  rw [← cancel_epi e.inv]
  refine hc.isColimit.hom_ext fun i => ?_
  have := hS i.as
  have hi := h (S i.as) (c.ι i.as ≫ e.inv)
  show c.ι i.as ≫ e.inv ≫ _ = c.ι i.as ≫ e.inv ≫ _
  rw [← Category.assoc, ← Category.assoc, ← adj.homEquiv_naturality_left,
    ← adj.homEquiv_naturality_left, hi]

/-- In a fusion category two morphisms out of a tensor product `X ⊗ Y` are equal when they
agree after every pair of morphisms from particle types to `X` and to `Y`. -/
theorem tensor_hom_ext_of_simple {X Y Z : C} {f g : X ⊗ Y ⟶ Z}
    (h : ∀ (a b : C) [Simple a] [Simple b] (s : a ⟶ X) (t : b ⟶ Y),
      (s ⊗ₘ t) ≫ f = (s ⊗ₘ t) ≫ g) : f = g := by
  let : RigidCategory C := IsMultitensor.rigidCategory ℂ C
  refine hom_ext_of_leftAdjoint (tensorRightAdjunction Y (Yᘁ))
    (IsSemisimple.isSemisimpleObject X) fun a _ s => ?_
  refine hom_ext_of_leftAdjoint (tensorLeftAdjunction (ᘁa) a)
    (IsSemisimple.isSemisimpleObject Y) fun b _ t => ?_
  have hst := h a b s t
  rw [tensorHom_def', Category.assoc, Category.assoc] at hst
  exact hst

/-- A braiding of a fusion category is determined by its crossings of particle types: two
braidings whose isomorphisms agree on all pairs of simple objects agree on all pairs of
objects. -/
theorem braiding_hom_eq_of_simple (b₁ b₂ : BraidedCategory C)
    (h : ∀ (a b : C) [Simple a] [Simple b], (b₁.braiding a b).hom = (b₂.braiding a b).hom)
    (X Y : C) : (b₁.braiding X Y).hom = (b₂.braiding X Y).hom := by
  refine tensor_hom_ext_of_simple fun a b _ _ s t => ?_
  have e₁ : (s ⊗ₘ t) ≫ (b₁.braiding X Y).hom = (b₁.braiding a b).hom ≫ b ◁ s ≫ t ▷ X := by
    rw [tensorHom_def, Category.assoc, b₁.braiding_naturality_right, ← Category.assoc,
      b₁.braiding_naturality_left, Category.assoc]
  have e₂ : (s ⊗ₘ t) ≫ (b₂.braiding X Y).hom = (b₂.braiding a b).hom ≫ b ◁ s ≫ t ▷ X := by
    rw [tensorHom_def, Category.assoc, b₂.braiding_naturality_right, ← Category.assoc,
      b₂.braiding_naturality_left, Category.assoc]
  rw [e₁, e₂, h a b]

/-- The restriction of the braiding of a unitary braided fusion category to particle types
loses nothing: two unitary braided structures on one unitary fusion category with the same
crossings of particle types are equal. -/
theorem ofBraided_injective [DaggerCategory C] (b₁ b₂ : BraidedCategory C)
    (h₁ : @IsUnitaryBraidedFusion C _ _ _ _ b₁ _ _)
    (h₂ : @IsUnitaryBraidedFusion C _ _ _ _ b₂ _ _)
    (h : @ofBraided C _ _ _ _ b₁ _ _ h₁ = @ofBraided C _ _ _ _ b₂ _ _ h₂) : b₁ = b₂ := by
  have hR : ∀ (a b : C) [Simple a] [Simple b],
      (b₁.braiding a b).hom = (b₂.braiding a b).hom := fun a b _ _ =>
    congrArg (fun B : UnitaryBraiding C => B.R a b) h
  have hb : b₁.braiding = b₂.braiding := by
    funext X Y
    exact Iso.ext (braiding_hom_eq_of_simple b₁ b₂ hR X Y)
  cases b₁
  cases b₂
  cases hb
  rfl

end Determined

section Pointed

open VecG groupCohomology

variable {G : Type} [Group G] {ω : mulCocycles₃ G ℂˣ}

/-- A line, a one-dimensional object of the pointed model, has one basis vector. -/
@[reducible]
def uniqueSingle (g : G) : Unique (single ℂ ω g).ι :=
  inferInstanceAs (Unique PUnit)

/-- A tensor product of objects with one basis vector each has one basis vector. -/
@[reducible]
def uniqueTensor (X Y : VecG ℂ ω) [Unique X.ι] [Unique Y.ι] : Unique (X ⊗ Y).ι where
  default := ((default : X.ι), (default : Y.ι))
  uniq p := Prod.ext (Unique.eq_default p.1) (Unique.eq_default p.2)

attribute [local instance] uniqueSingle uniqueTensor

/-- The entries of a composite through an object with one basis vector. -/
theorem mat_comp_unique {X Y Z : VecG ℂ ω} [Unique Y.ι] (f : X ⟶ Y) (g : Y ⟶ Z) (i : X.ι)
    (l : Z.ι) : mat (f ≫ g) i l = mat f i default * mat g default l := by
  rw [mat_comp_apply, Fintype.sum_unique]

/-- The splitting vertex from the line of degree `g * h` to the tensor product of the lines of
degrees `g` and `h` whose matrix entry is `1`. -/
noncomputable def splitSingle (ω : mulCocycles₃ G ℂˣ) (g h : G) :
    single ℂ ω (g * h) ⟶ single ℂ ω g ⊗ single ℂ ω h :=
  ofMat (fun _ _ => 1) (fun _ _ hij => absurd rfl hij)

variable [Finite G] [IsUnitaryCocycle ω]

/-- The scalar of the crossing of two lines: the matrix entry of the crossing of the lines of
degrees `g` and `h`, a morphism between objects with one basis vector each. -/
noncomputable def rScalar (B : UnitaryBraiding (VecG ℂ ω)) (g h : G) : ℂ :=
  mat (B.R (single ℂ ω g) (single ℂ ω h)) (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)

/-- Sliding the line of degree `k` from the right across the splitting vertex of the lines of
degrees `g` and `h`, in scalars: the second hexagon equation of an abelian 3-cocycle,
`c(gh, k) = ω(g, h, k) c(h, k) ω(g, k, h)⁻¹ c(g, k) ω(k, g, h)`. -/
theorem rScalar_mul_left (B : UnitaryBraiding (VecG ℂ ω)) (g h k : G) :
    rScalar B (g * h) k =
      (ω.1 g h k : ℂ) * (rScalar B h k *
        ((((ω.1 g k h)⁻¹ : ℂˣ) : ℂ) * (rScalar B g k * (ω.1 k g h : ℂ)))) := by
  have hs := congrArg
    (fun f => mat f (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit, PUnit.unit))
    (B.slidesOverSplitting (single ℂ ω g) (single ℂ ω h) (single ℂ ω (g * h)) (single ℂ ω k)
      (splitSingle ω g h)).1
  beta_reduce at hs
  rw [mat_comp_unique, mat_whiskerLeft, if_pos rfl, mat_comp_unique, mat_whiskerRight,
    if_pos rfl, mat_associator_hom_comp, mat_comp_unique, mat_whiskerLeft, if_pos rfl,
    mat_associator_inv_comp, mat_comp_unique, mat_whiskerRight, if_pos rfl,
    mat_associator_hom, if_pos rfl] at hs
  change rScalar B (g * h) k * 1 = 1 * _ at hs
  rw [mul_one, one_mul] at hs
  exact hs

/-- Sliding the line of degree `k` from the left across the splitting vertex of the lines of
degrees `g` and `h`, in scalars: the first hexagon equation of an abelian 3-cocycle,
`c(k, gh) = ω(k, g, h)⁻¹ c(k, g) ω(g, k, h) c(k, h) ω(g, h, k)⁻¹`. -/
theorem rScalar_mul_right (B : UnitaryBraiding (VecG ℂ ω)) (g h k : G) :
    rScalar B k (g * h) =
      (((ω.1 k g h)⁻¹ : ℂˣ) : ℂ) * (rScalar B k g *
        ((ω.1 g k h : ℂ) * (rScalar B k h * (((ω.1 g h k)⁻¹ : ℂˣ) : ℂ)))) := by
  have hs := congrArg
    (fun f => mat f (PUnit.unit, PUnit.unit) ((PUnit.unit, PUnit.unit), PUnit.unit))
    (B.slidesOverSplitting (single ℂ ω g) (single ℂ ω h) (single ℂ ω (g * h)) (single ℂ ω k)
      (splitSingle ω g h)).2
  beta_reduce at hs
  rw [mat_comp_unique, mat_whiskerRight, if_pos rfl, mat_comp_unique, mat_whiskerLeft,
    if_pos rfl, mat_associator_inv_comp, mat_comp_unique, mat_whiskerRight, if_pos rfl,
    mat_associator_hom_comp, mat_comp_unique, mat_whiskerLeft, if_pos rfl,
    mat_associator_inv, if_pos rfl] at hs
  change rScalar B k (g * h) * 1 = 1 * _ at hs
  rw [mul_one, one_mul] at hs
  exact hs

/-- The crossing scalars of a braiding have absolute value one. -/
theorem norm_rScalar (B : UnitaryBraiding (VecG ℂ ω)) (g h : G) : ‖rScalar B g h‖ = 1 := by
  have h1 := congrArg (fun f => mat f (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit))
    (B.R_comp_dagger (single ℂ ω g) (single ℂ ω h))
  beta_reduce at h1
  rw [mat_comp_unique, mat_id_apply_self] at h1
  change rScalar B g h * star (rScalar B g h) = 1 at h1
  rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_one, Complex.ofReal_inj,
    Complex.normSq_eq_norm_sq] at h1
  nlinarith [norm_nonneg (rScalar B g h)]

/-- The crossing scalars of the opposite braiding are the conjugates of the crossing scalars
of the opposite pair. -/
theorem rScalar_opposite (B : UnitaryBraiding (VecG ℂ ω)) (g h : G) :
    rScalar (opposite B) g h = star (rScalar B h g) :=
  rfl

/-- Graded vector spaces of a group with two elements that do not commute have no braiding:
the crossing of their lines would be an invertible morphism between lines of different
degrees. -/
theorem isEmpty_unitaryBraiding_of_mul_ne {g h : G} (hgh : g * h ≠ h * g) :
    IsEmpty (UnitaryBraiding (VecG ℂ ω)) :=
  ⟨fun B => by
    have h1 := norm_rScalar B g h
    rw [rScalar, mat_eq_zero _ hgh, norm_zero] at h1
    exact zero_ne_one h1⟩

/-- Graded vector spaces of the group of permutations of three letters, with trivial
associator, are a unitary fusion category without a braiding. -/
theorem isEmpty_unitaryBraiding_perm :
    IsEmpty (UnitaryBraiding (VecG ℂ (1 : mulCocycles₃ (Equiv.Perm (Fin 3)) ℂˣ))) :=
  isEmpty_unitaryBraiding_of_mul_ne
    (show (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) ≠
      Equiv.swap 1 2 * Equiv.swap 0 1 by decide)

omit [IsUnitaryCocycle ω] in
/-- With trivial associator the crossing scalars of a braiding are a bicharacter:
multiplicative in each of the two degrees. -/
theorem rScalar_mul_of_one (B : UnitaryBraiding (VecG ℂ (1 : mulCocycles₃ G ℂˣ))) (g h k : G) :
    rScalar B (g * h) k = rScalar B g k * rScalar B h k ∧
      rScalar B k (g * h) = rScalar B k g * rScalar B k h := by
  have h1 := rScalar_mul_left B g h k
  have h2 := rScalar_mul_right B g h k
  simp only [OneMemClass.coe_one, Pi.one_apply, inv_one, Units.val_one, one_mul, mul_one]
    at h1 h2
  exact ⟨by rw [h1, mul_comm], h2⟩

end Pointed

section Abelian

open VecG groupCohomology

variable {G : Type} [CommGroup G] [Finite G]

/-- On a finite abelian group, the crossing scalars `c` of a braiding of the graded vector
spaces with associator `ω` form with `ω` an abelian 3-cocycle: the sliding laws are the two
hexagon equations. -/
theorem exists_isAbelianMulCocycle₃_rScalar {ω : mulCocycles₃ G ℂˣ} [IsUnitaryCocycle ω]
    (B : UnitaryBraiding (VecG ℂ ω)) :
    ∃ c : G → G → ℂˣ, IsAbelianMulCocycle₃ ω.1 c ∧ ∀ g h, (c g h : ℂ) = rScalar B g h := by
  have hne : ∀ g h, rScalar B g h ≠ 0 := fun g h h0 => by
    have h1 := norm_rScalar B g h
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  refine ⟨fun g h => Units.mk0 _ (hne g h),
    ⟨mem_mulCocycles₃.1 ω.2, fun g₁ g₂ g₃ => ?_, fun g₁ g₂ g₃ => ?_⟩, fun g h => rfl⟩
  · apply Units.ext
    simp only [Units.val_mul, Units.val_mk0]
    rw [rScalar_mul_right B g₂ g₃ g₁]
    simp only [Units.val_inv_eq_inv_val]
    field_simp
  · apply Units.ext
    simp only [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val]
    rw [rScalar_mul_left B g₁ g₂ g₃]
    simp only [Units.val_inv_eq_inv_val]
    field_simp

/-- Every abelian 3-cocycle `(ω, c)` of absolute value one is realised: the braiding of its
pointed model has the crossing scalars `c`. With the previous test, the braidings on the
lines of graded vector spaces are the abelian 3-cocycles of absolute value one. -/
theorem rScalar_ofBraided {ζ : mulAbelianCocycles₃ G ℂˣ} [IsUnitaryAbelianCocycle ζ] (g h : G) :
    rScalar (ofBraided (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ))) g h = (ζ.1.2 g h : ℂ) := by
  change mat (β_ (single ℂ _ g) (single ℂ _ h)).hom _ _ = _
  rw [mat_braiding_hom, if_pos rfl]

end Abelian

section Models

open VecG groupCohomology

/-- The abelian 3-cocycle of the semion has values of absolute value one. -/
instance isUnitaryAbelianCocycle_semion : IsUnitaryAbelianCocycle semion where
  norm_assoc_eq_one a b c := by
    change ‖((if a = genTwo ∧ b = genTwo ∧ c = genTwo then (-1 : ℂˣ) else 1 : ℂˣ) : ℂ)‖ = 1
    split_ifs <;> simp
  norm_braid_eq_one a b := by
    rw [semion_braid]
    split_ifs <;> simp [imagUnit]

/-- The semion: the lines graded by `ℤ/2` whose associator is `-1` on the non-trivial particle
have a braiding whose crossing of the non-trivial particle with itself is `i`. -/
theorem exists_rScalar_semion :
    ∃ B : UnitaryBraiding (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)),
      rScalar B genTwo genTwo = Complex.I :=
  ⟨ofBraided _, by rw [rScalar_ofBraided, semion_braid, if_pos ⟨rfl, rfl⟩]; rfl⟩

/-- A braiding is a structure and not a property: the braiding of the semion and its opposite
are two braidings of one unitary fusion category, with crossings `i` and `-i` of the
non-trivial particle with itself. -/
theorem opposite_ne_semion :
    opposite (ofBraided (VecG ℂ (mulAbelianCocycles₃.toCocycle semion))) ≠ ofBraided _ ∧
      rScalar (opposite (ofBraided (VecG ℂ (mulAbelianCocycles₃.toCocycle semion))))
        genTwo genTwo = -Complex.I := by
  have h1 : rScalar (opposite (ofBraided (VecG ℂ (mulAbelianCocycles₃.toCocycle semion))))
      genTwo genTwo = -Complex.I := by
    rw [rScalar_opposite, rScalar_ofBraided, semion_braid, if_pos ⟨rfl, rfl⟩]
    exact Complex.conj_I
  refine ⟨fun h => ?_, h1⟩
  rw [h, rScalar_ofBraided, semion_braid, if_pos ⟨rfl, rfl⟩] at h1
  have h2 : (imagUnit : ℂ) = Complex.I := rfl
  have h3 : (2 : ℂ) * Complex.I = 0 := by linear_combination h1 - h2
  simp at h3

/-- With trivial associator the crossing of the non-trivial particle of the lines graded by
`ℤ/2` with itself squares to one, so it is not `i`: the scalars of the semion, which are
unitary and satisfy the Yang–Baxter equation for any associator, are not a braiding for the
trivial associator. -/
theorem rScalar_genTwo_sq
    (B : UnitaryBraiding (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) :
    rScalar B genTwo genTwo ^ 2 = 1 ∧ rScalar B genTwo genTwo ≠ Complex.I := by
  have h1 := (rScalar_mul_of_one B genTwo genTwo genTwo).1
  have h2 := (rScalar_mul_of_one B 1 1 genTwo).1
  rw [genTwo_mul_genTwo] at h1
  rw [mul_one] at h2
  have h3 : rScalar B 1 genTwo ≠ 0 := fun h0 => by
    have h4 := norm_rScalar B 1 genTwo
    rw [h0, norm_zero] at h4
    exact zero_ne_one h4
  have h5 : rScalar B 1 genTwo = 1 := by
    have h6 : rScalar B 1 genTwo * (rScalar B 1 genTwo - 1) = 0 := by linear_combination -h2
    rcases mul_eq_zero.mp h6 with h7 | h7
    · exact absurd h7 h3
    · linear_combination h7
  have h8 : rScalar B genTwo genTwo ^ 2 = 1 := by rw [sq, ← h1, h5]
  refine ⟨h8, fun h9 => ?_⟩
  rw [h9, Complex.I_sq] at h8
  norm_num at h8

/-- The abelian 3-cocycle of the lines graded by `ℤ/4` with trivial associator and crossing
scalars `i ^ (a b)`. -/
noncomputable def quarterAnyon : mulAbelianCocycles₃ (Multiplicative (ZMod 4)) ℂˣ :=
  mulAbelianCocycles₃.cyclic imagUnit
    (Units.ext (by simp [imagUnit]))
    (Units.ext (by simp [imagUnit]))

/-- The abelian 3-cocycle of the lines graded by `ℤ/4` has values of absolute value one. -/
instance isUnitaryAbelianCocycle_quarterAnyon : IsUnitaryAbelianCocycle quarterAnyon where
  norm_assoc_eq_one a b c := by
    change ‖((imagUnit ^ _ : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_pow_eq_pow_val, norm_pow]
    change ‖Complex.I‖ ^ _ = 1
    rw [Complex.norm_I, one_pow]
  norm_braid_eq_one a b := by
    change ‖((imagUnit ^ _ : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_pow_eq_pow_val, norm_pow]
    change ‖Complex.I‖ ^ _ = 1
    rw [Complex.norm_I, one_pow]

/-- The lines graded by `ℤ/4` with `R_{ab} = i ^ (a b)`: the crossing of the lines of degrees
`a` and `b` is `i ^ (a b)`, and `R_{11} = i`. -/
theorem rScalar_quarterAnyon (a b : Multiplicative (ZMod 4)) :
    rScalar (ofBraided (VecG ℂ (mulAbelianCocycles₃.toCocycle quarterAnyon))) a b =
        Complex.I ^ (a.toAdd.val * b.toAdd.val) ∧
      rScalar (ofBraided (VecG ℂ (mulAbelianCocycles₃.toCocycle quarterAnyon)))
        (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = Complex.I := by
  have h : ∀ a b : Multiplicative (ZMod 4),
      rScalar (ofBraided (VecG ℂ (mulAbelianCocycles₃.toCocycle quarterAnyon))) a b =
        Complex.I ^ (a.toAdd.val * b.toAdd.val) := fun a b => by
    rw [rScalar_ofBraided]
    change ((imagUnit ^ _ : ℂˣ) : ℂ) = _
    rw [Units.val_pow_eq_pow_val]
    rfl
  refine ⟨h a b, ?_⟩
  rw [h]
  have hv : (1 : ZMod 4).val * (1 : ZMod 4).val = 1 := by decide
  change Complex.I ^ ((1 : ZMod 4).val * (1 : ZMod 4).val) = Complex.I
  rw [hv, pow_one]

end Models

end TensorCat.UnitaryBraidingSanity
