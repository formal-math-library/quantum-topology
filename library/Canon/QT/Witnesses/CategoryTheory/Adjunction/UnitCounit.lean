import Canon.CategoryTheory.Adjunction.UnitCounit
import Canon.CategoryTheory.Adjunction.UnitCounit.Sanity
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Types

open CategoryTheory CategoryTheory.Enriched MonoidalCategory Opposite

namespace QT.Witnesses.CategoryTheory.Adjunction.UnitCounit

section TypeEnriched

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- Evaluate an element of the internal hom of `Type`. -/
abbrev ev {X Y : Type} (f : (ihom X).obj Y) (x : X) : Y :=
  TypeCat.homEquiv (X := X) (Y := Y) f x

lemma ihom_ext {X Y : Type} {f g : (ihom X).obj Y} (h : ∀ x, ev f x = ev g x) : f = g :=
  TypeCat.homEquiv.injective (funext h)

/-- An element of the internal hom of `Type` from a function. -/
abbrev lam {X Y : Type} (f : X → Y) : (ihom X).obj Y := TypeCat.homEquiv.symm f

variable {D : Type} [EnrichedCategory Type D] (W : EnrichedFunctor Type Dᵒᵖ Type)
  (F : EnrichedFunctor Type D Type)

/-- The relation `(f^* w', x) ~ (w', f_* x)` generating the weighted colimit in `Type`. -/
inductive ColimRel : (Σ d : D, W.obj (op d) × F.obj d) → (Σ d : D, W.obj (op d) × F.obj d) →
    Prop
  | mk (d d' : D) (f : EnrichedCategory.Hom (V := Type) d d') (w : W.obj (op d'))
      (x : F.obj d) :
      ColimRel ⟨d, ev (W.map (op d') (op d) f) w, x⟩ ⟨d', w, ev (F.map d d' f) x⟩

/-- The weighted colimit in `Type`: `Σ d, W d × F d` modulo the `D`-action. -/
def ColimPt : Type := Quot (ColimRel W F)

/-- The weighted colimit cocone in `Type`, with legs the quotient map. -/
def colimCocone : WeightedCocone W F where
  pt := ColimPt W F
  ι d := ↾fun w ↦ lam fun x ↦ Quot.mk _ ⟨d, w, x⟩
  naturality d d' := by
    ext ⟨f, w⟩
    exact ihom_ext fun x ↦ Quot.sound (ColimRel.mk d d' f w x)

theorem isColimit_colimCocone : (colimCocone W F).IsColimit := by
  intro A m ν hν
  have hν' : ∀ d d' f w a x, ev (ν d (ev (W.map (op d') (op d) f) w, a)) x =
      ev (ν d' (w, a)) (ev (F.map d d' f) x) := fun d d' f w a x ↦
    congrArg (fun φ ↦ ev (φ (f, (w, a))) x) (hν d d')
  refine ⟨↾fun a ↦ lam (Quot.lift (fun p ↦ ev (ν p.1 (p.2.1, a)) p.2.2) ?_),
    fun d ↦ ?_, fun g hg ↦ ?_⟩
  · rintro _ _ ⟨d, d', f, w, x⟩
    exact hν' d d' f w a x
  · ext ⟨w, a⟩
    exact ihom_ext fun x ↦ rfl
  · ext a
    refine ihom_ext (Quot.ind fun ⟨d, w, x⟩ ↦ ?_)
    exact congrArg (fun φ ↦ ev (φ (w, a)) x) (hg d)

/-- `Type` is `Type`-cocomplete: every weighted colimit over a small `Type`-category exists. -/
theorem hasWeightedColimits_type : HasWeightedColimits Type Type :=
  ⟨fun _ _ W F ↦ ⟨⟨colimCocone W F, isColimit_colimCocone W F⟩⟩⟩

/-- The self-enriched `Type` is Cauchy complete: it is `Type`-cocomplete, so every weighted
colimit, absolute or not, exists.

See more: Cooke, Excision of skein categories and factorisation homology, Definition 3.20. -/
theorem hasAbsoluteColimits_type_self : Enriched.HasAbsoluteColimits Type Type :=
  letI := hasWeightedColimits_type
  Enriched.hasAbsoluteColimits_of_hasWeightedColimits Type

end TypeEnriched

section Dual

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- BDSV's situation: `X` is a left dual of `A` and a retract of the auxiliary object `A'`;
the pairing `f = η ≫ i ▷ A`, `g = A ◁ r ≫ ε` has idempotent `r ≫ i`, split by `X`. -/
def dualSplittingOfRetract {X A A' : C} [ExactPairing X A] (R : Retract X A') :
    DualSplitting (η_ X A ≫ R.i ▷ A) (A ◁ R.r ≫ ε_ X A) where
  obj := X
  retract := R
  r_i := by
    have h := ExactPairing.evaluation_coevaluation (X := X) (Y := A)
    simp only [dualIdempotent, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
      ← whisker_exchange_assoc, rightUnitor_naturality, reassoc_of% h]
    simp

/-- The coordinate plane `ℚ²` in `FGModuleCat ℚ`. -/
abbrev plane : FGModuleCat ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)

/-- The auxiliary object `A' = ℚ² × ℚ`. -/
abbrev auxSpace : FGModuleCat ℚ := FGModuleCat.of ℚ ((Fin 2 → ℚ) × ℚ)

/-- `ℚ²` is a retract of `ℚ² × ℚ`, by `inl` and `fst`. -/
def planeRetract : Retract plane auxSpace where
  i := FGModuleCat.ofHom (LinearMap.inl ℚ (Fin 2 → ℚ) ℚ)
  r := FGModuleCat.ofHom (LinearMap.fst ℚ (Fin 2 → ℚ) ℚ)
  retract := by
    ext
    rfl

/-- BDSV's dual `A*` of `A = (ℚ²)*` in `FGModuleCat ℚ`, obtained by splitting the projection
idempotent `fst ≫ inl` of `ℚ² × ℚ` built from the non-exact pairing `coev ≫ inl ▷ A`,
`A ◁ fst ≫ ev`; the split object is `ℚ²`.

See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §4.5, (77)–(78), within the proof of Proposition 4.8. -/
noncomputable def dualSplittingPlane :
    DualSplitting (η_ plane (FGModuleCat.FGModuleCatDual ℚ plane) ≫ planeRetract.i ▷ _)
      (_ ◁ planeRetract.r ≫ ε_ plane (FGModuleCat.FGModuleCatDual ℚ plane)) :=
  dualSplittingOfRetract planeRetract

end Dual

end QT.Witnesses.CategoryTheory.Adjunction.UnitCounit

