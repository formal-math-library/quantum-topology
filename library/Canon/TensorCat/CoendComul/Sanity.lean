import Canon.TensorCat.CoendComul
import Canon.TensorCat.CoendPairing.Sanity

/-!
# Tests for the coproduct of the coend

It is unique, it is the coproduct of the Hopf algebra of the coend, its two contractions with any
morphism to the unit agree, the evaluation is its counit, and for the toric code it is
`e_g ↦ e_g ⊗ e_g` and no other.  The unit object with the evaluations is not the coend.
-/

namespace TensorCat.CoendComulTest

open CategoryTheory MonoidalCategory VecG groupCohomology CoendPairingSanity
open scoped MonObj ComonObj

universe v₁ v₂ u₁ u₂

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {ι : C ⥤ D} [ι.Monoidal] {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}

omit [BraidedCategory C] in
/-- A coend has at most one coproduct. -/
theorem isCoendComul_unique {Δ₁ Δ₂ : F ⟶ F ⊗ F} (h₁ : IsCoendComul ι F i Δ₁)
    (h₂ : IsCoendComul ι F i Δ₂) : Δ₁ = Δ₂ := by
  have hd : IsDinaturalDual ι fun L => i L ≫ Δ₁ := fun A B f => by
    rw [← Category.assoc, h₁.1.1 f, Category.assoc]
  exact (h₁.1.2 _ hd).unique (fun _ => rfl) fun L => (h₂.2 L).trans (h₁.2 L).symm

/-- The coproduct of the Hopf algebra of the coend is the coproduct of the coend. -/
theorem isCoendComul_of_isCoendHopfAlgebra [BraidedCategory D] [HopfObj F]
    (hF : IsDualCoend ι F i) (h : IsCoendHopfAlgebra ι F i) : IsCoendComul ι F i Δ[F] :=
  ⟨hF, h.2.2⟩

end General

section Contractions

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]

/-- The endomorphism of `X` that a form `φ` on `X ⊗ X∨` gives, followed by the evaluation, is `φ`. -/
theorem endOfForm_whiskerRight_evaluation (X : C) (φ : X ⊗ (ᘁX : C) ⟶ 𝟙_ C) :
    ((ρ_ X).inv ≫ X ◁ η_ (ᘁX : C) X ≫ (α_ _ _ _).inv ≫ φ ▷ X ≫ (λ_ X).hom) ▷ (ᘁX : C) ≫
      ε_ (ᘁX : C) X = φ := by
  calc _ = (ρ_ X).inv ▷ _ ≫ (X ◁ η_ (ᘁX : C) X) ▷ _ ≫ (α_ _ _ _).inv ▷ _ ≫ (α_ _ _ _).hom ≫
        (φ ▷ (X ⊗ (ᘁX : C)) ≫ 𝟙_ C ◁ ε_ (ᘁX : C) X) ≫ (λ_ _).hom := by monoidal
    _ = (ρ_ X).inv ▷ _ ≫ (X ◁ η_ (ᘁX : C) X) ▷ _ ≫ (α_ _ _ _).inv ▷ _ ≫ (α_ _ _ _).hom ≫
        ((X ⊗ (ᘁX : C)) ◁ ε_ (ᘁX : C) X ≫ φ ▷ 𝟙_ C) ≫ (λ_ _).hom := by rw [whisker_exchange]
    _ = X ◁ (λ_ _).inv ≫ X ◁ (η_ (ᘁX : C) X ▷ _ ≫ (α_ _ _ _).hom ≫ (ᘁX : C) ◁ ε_ (ᘁX : C) X) ≫
        X ◁ (ρ_ _).hom ≫ φ := by monoidal
    _ = φ := by
      rw [ExactPairing.evaluation_coevaluation]
      monoidal

/-- The two contractions of the coproduct with a morphism `f : F ⟶ 𝟙` agree: both are the
endomorphism of `F` by the natural endomorphism of the identity functor that `f` gives. -/
theorem comp_whiskerRight_eq_whiskerLeft {F : C}
    {i : ∀ L : C, (𝟭 C).obj (L ⊗ (ᘁL : C)) ⟶ F} {δ : F ⟶ F ⊗ F}
    (h : IsCoendComul (𝟭 C) F i δ) (f : F ⟶ 𝟙_ C) :
    δ ≫ f ▷ F ≫ (λ_ F).hom = δ ≫ F ◁ f ≫ (ρ_ F).hom := by
  have hd : IsDinaturalDual (𝟭 C) fun L => i L ≫ δ ≫ f ▷ F ≫ (λ_ F).hom := fun A B g => by
    rw [← Category.assoc, h.1.1 g, Category.assoc]
  refine (h.1.2 _ hd).unique (fun _ => rfl) fun X => ?_
  let a : X ⟶ X :=
    (ρ_ X).inv ≫ X ◁ η_ (ᘁX : C) X ≫ (α_ _ _ _).inv ≫ (i X ≫ f) ▷ X ≫ (λ_ X).hom
  have ha : (ᘁa) = (λ_ _).inv ≫ η_ (ᘁX : C) X ▷ (ᘁX : C) ≫ (α_ _ _ _).hom ≫
      (ᘁX : C) ◁ (i X ≫ f) ≫ (ρ_ _).hom := by
    rw [← endOfForm_whiskerRight_evaluation X (i X ≫ f), leftAdjointMate]
    simp only [a]
    monoidal
  have hi := h.1.1 a
  simp only [Functor.id_map] at hi
  have hc := h.2 X
  simp only [Functor.id_map, Functor.OplaxMonoidal.id_δ, Category.id_comp] at hc
  simp only [← Category.assoc, hc]
  calc _ = coendComulLeg X ≫ (X ⊗ (ᘁX : C)) ◁ (i X ≫ f) ≫ (ρ_ _).hom ≫ i X := by
        simp only [Category.assoc, MonoidalCategory.tensorHom_def]
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← whisker_exchange_assoc,
          rightUnitor_naturality]
        rfl
    _ = X ◁ (ᘁa) ≫ i X := by
        rw [ha, coendComulLeg]; monoidal
    _ = a ▷ (ᘁX : C) ≫ i X := hi.symm
    _ = coendComulLeg X ≫ (i X ≫ f) ▷ (X ⊗ (ᘁX : C)) ≫ (λ_ _).hom ≫ i X := by
        simp only [a, coendComulLeg]; monoidal
    _ = _ := by
        simp only [Category.assoc, MonoidalCategory.tensorHom_def']
        rw [← MonoidalCategory.comp_whiskerRight_assoc, whisker_exchange_assoc,
          leftUnitor_naturality]
        rfl

/-- The morphism that is the evaluation on every component is a counit of the coproduct, on both
sides by the preceding theorem. -/
theorem comp_whiskerRight_counit {F : C} {i : ∀ L : C, (𝟭 C).obj (L ⊗ (ᘁL : C)) ⟶ F}
    {δ : F ⟶ F ⊗ F} (h : IsCoendComul (𝟭 C) F i δ) {e : F ⟶ 𝟙_ C}
    (he : ∀ X : C, i X ≫ e = ε_ (ᘁX : C) X) :
    δ ≫ e ▷ F ≫ (λ_ F).hom = 𝟙 F := by
  refine (h.1.2 i h.1.1).unique (fun X => ?_) fun X => Category.comp_id _
  have hc := h.2 X
  simp only [Functor.id_map, Functor.OplaxMonoidal.id_δ, Category.id_comp] at hc
  simp only [← Category.assoc, hc]
  simp only [Category.assoc, MonoidalCategory.tensorHom_def']
  rw [← MonoidalCategory.comp_whiskerRight_assoc, whisker_exchange_assoc, leftUnitor_naturality,
    he X]
  calc _ = ((ρ_ X).inv ▷ (ᘁX : C) ≫ (X ◁ η_ (ᘁX : C) X ≫ (α_ _ _ _).inv ≫
          ε_ (ᘁX : C) X ▷ X) ▷ (ᘁX : C) ≫ (λ_ X).hom ▷ (ᘁX : C)) ≫ i X := by
        simp only [coendComulLeg]; monoidal
    _ = i X := by
        rw [ExactPairing.coevaluation_evaluation]
        monoidal

end Contractions

/-- Example (toric code): the coproduct of the group algebra is that of the coend. -/
theorem isCoendComul_toric :
    IsCoendComul (𝟭 (VecG ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))))
      (coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))) coendι
      (diagComul (toricCocycle ℚ)) :=
  letI := coendHopfObj (k := ℚ) (toricCocycle ℚ) (fun _ _ _ => rfl) 1
  ⟨isDualCoend_coendObj, isCoendHopfAlgebra_toric.2.2⟩

/-- Value (toric code): every coproduct of the coend sends `e_g` to `e_g ⊗ e_g`. -/
theorem mat_of_isCoendComul_toric
    {δ : coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)) ⟶
      coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)) ⊗
        coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))}
    (h : IsCoendComul (𝟭 (VecG ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))))
      (coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))) coendι δ)
    (g : Multiplicative (ZMod 2 × ZMod 2)) (q : Multiplicative (ZMod 2 × ZMod 2) ×
      Multiplicative (ZMod 2 × ZMod 2)) :
    mat δ g q = if (g, g) = q then 1 else 0 := by
  rw [isCoendComul_unique h isCoendComul_toric, diagComul, mat_smap]

/-- Property (toric code): whatever the legs, there is at most one coproduct. -/
theorem isCoendComul_unique_toric :
    ∀ (i : ∀ L : VecG ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)),
        L ⊗ (ᘁL : VecG ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))) ⟶
          coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)))
      (a b : coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)) ⟶
        coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)) ⊗
          coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))),
      IsCoendComul (𝟭 _) _ i a → IsCoendComul (𝟭 _) _ i b → a = b :=
  fun _ _ _ => isCoendComul_unique

/-- Property (toric code): every coproduct of the coend is coassociative, and the counit
`e_g ↦ 1` is its counit on both sides. -/
theorem comon_laws_toric
    {δ : coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)) ⟶
      coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)) ⊗
        coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))}
    (h : IsCoendComul (𝟭 (VecG ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))))
      (coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))) coendι δ) :
    δ ≫ sumCounit (toricCocycle ℚ) ▷ _ = (λ_ _).inv ∧
      δ ≫ _ ◁ sumCounit (toricCocycle ℚ) = (ρ_ _).inv ∧
      δ ≫ _ ◁ δ = δ ≫ δ ▷ _ ≫ (α_ _ _ _).hom := by
  rw [isCoendComul_unique h isCoendComul_toric]
  exact comon_laws (toricCocycle ℚ) fun _ _ _ => rfl

/-- Non-example (toric code): `e_g ↦ e_0 ⊗ e_g` is not the coproduct of the coend. -/
theorem not_isCoendComul_toric :
    ¬ IsCoendComul (𝟭 (VecG ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))))
      (coendObj ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ))) coendι
      (smap (fun g : Multiplicative (ZMod 2 × ZMod 2) => ((1, g) :
        Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2)))
        (fun _ => 1) (fun _ _ => mul_one (1 : Multiplicative (ZMod 2 × ZMod 2)))) := by
  intro h
  have e := mat_of_isCoendComul_toric h (Multiplicative.ofAdd (1, 0))
    (1, Multiplicative.ofAdd (1, 0))
  rw [mat_smap, if_pos rfl, if_neg (by decide)] at e
  exact one_ne_zero e

/-- Non-example (toric code): the unit object with the evaluations as legs satisfies the same
formula, and its legs determine the morphisms out of it, but it is not the coend. -/
theorem not_isCoendComul_unit_toric :
    ¬ IsCoendComul (𝟭 (VecG ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)))) (𝟙_ _)
      (fun L => ε_ (ᘁL) L) (λ_ _).inv := by
  intro h
  obtain ⟨f, hf, -⟩ := h.1.2 coendι isDualCoend_coendObj.1
  have key : ∀ g : Multiplicative (ZMod 2 × ZMod 2),
      evLScalar (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)) g * mat f PUnit.unit 1 =
        if g = 1 then 1 else 0 := fun g => by
    have e := congrArg (fun φ => mat φ ((PUnit.unit, PUnit.unit) : PUnit × PUnit)
      (1 : Multiplicative (ZMod 2 × ZMod 2)))
      (hf (single ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)) g))
    rw [mat_comp_apply, mat_coendι] at e
    refine Eq.trans (Eq.symm (Fintype.sum_unique fun x : PUnit =>
      mat (evL (single ℚ (mulAbelianCocycles₃.toCocycle (toricCocycle ℚ)) g))
        (PUnit.unit, PUnit.unit) x * mat f x (1 : Multiplicative (ZMod 2 × ZMod 2)))) (e.trans ?_)
    exact if_congr (and_iff_right rfl) rfl rfl
  have h1 := key 1
  have h2 := key (Multiplicative.ofAdd (1, 0))
  rw [if_neg (by decide)] at h2
  rw [if_pos rfl] at h1
  rcases mul_eq_zero.1 h2 with h0 | h0
  · exact (Units.ne_zero _ h0).elim
  · rw [h0, mul_zero] at h1
    exact zero_ne_one h1

end TensorCat.CoendComulTest
