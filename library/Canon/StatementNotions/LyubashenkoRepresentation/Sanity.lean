import Canon.Lemmas.FurtherTheory.HandleCycles.Torus
import Canon.Lemmas.FurtherTheory.TorusRepresentation
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.Commute
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.Factorizable
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.FibonacciCoend
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.TailTwist
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.ThirteenBraid
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.ThirteenTorus
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.ThirteenTrace
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.ToricStandard
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.Unique
import Canon.Lemmas.TensorCat.STransformIso
import Canon.Lyubashenko.HandleOperators
import Canon.StatementNotions.LyubashenkoRepresentation
import Canon.Surface.DehnTwist.Sanity

/-!
# Tests for Lyubashenko's representation

* Examples: a ribbon finite tensor category with trivial Müger centre has Lyubashenko's operators
  for every number of handles; the toric code has a representation in every genus, the modular
  category of `ℤ/3` has one on the torus.
* Values: the operators for the modular category of `ℤ/3` and one or two handles, as matrices, and
  their braid relations.
* Properties: on the legs of the coend `A`, `D` and `E` are the ribbon twists of the strands that
  the source names; the operators of curves that do not meet commute; they are unique, do not depend
  on the scale of the integral, and stay the same when a handle is added; for the last handle `D`
  and `E` agree on the points. They are made of the operators of the coend in
  `Lyubashenko.IsHandleOperators`. The genus is the number of factors. A diffeomorphism carries the
  representation to a conjugate one.
* Non-examples: the identities in place of the operators; an element of the coend that is no
  integral; homomorphisms for which the twists act as their inverses should, or for which the twists
  about the meridian and the longitude of the torus act alike.
-/

noncomputable section

open CategoryTheory hiding tensorPow
open MonoidalCategory TensorCat BraidRep groupCohomology
open groupCohomology.mulAbelianCocycles₃ (toCocycle)

universe w v u

namespace StatementNotions.LyubashenkoRepresentationTest

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : IsDualCoend (𝟭 C) F i}
  {Λ : 𝟙_ C ⟶ F} {n : ℕ}
  {A B D E A' B' D' E' : Fin (n + 1) → (tensorPow F (n + 1) ≅ tensorPow F (n + 1))}

/-- Property (the source's exercise): for the last handle `D` and `E` agree on the morphisms from
the unit. -/
theorem comp_E_last (h : IsCycleOperators θ hF Λ A B D E) (v : 𝟙_ C ⟶ tensorPow F (n + 1)) :
    v ≫ (E (Fin.last n)).hom = v ≫ (D (Fin.last n)).hom := by
  obtain ⟨hθ, m, ε, hε, Ω, hΩ, R, T, S, -, -, hR, hT, -, -, -, h⟩ := h
  obtain ⟨-, hD, hE⟩ := h (Fin.last n)
  rw [hD, hE, Fin.rev_last]
  exact comp_tailTwist hθ hT (hR n) v

/-- Property: the operators are determined by the category, the twist and the integral. -/
theorem eq_of_isCycleOperators (h : IsCycleOperators θ hF Λ A B D E)
    (h' : IsCycleOperators θ hF Λ A' B' D' E') : A = A' ∧ B = B' ∧ D = D' ∧ E = E' :=
  h.unique h'

/-- Property: the operators do not depend on the scale of the integral. -/
theorem smul {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] {c : k} (hc : c ≠ 0) (h : IsCycleOperators θ hF Λ A B D E) :
    IsCycleOperators θ hF (c • Λ) A B D E := by
  obtain ⟨hθ, m, ε, hε, Ω, hΩ, R, T, S, hm, hΛ, hR, hT, hS, hA0, hA, h⟩ := h
  let S' : F ≅ F := ⟨c • S.hom, c⁻¹ • S.inv, by simp [smul_smul, hc], by simp [smul_smul, hc]⟩
  refine ⟨hθ, m, ε, hε, Ω, hΩ, R, T, S', hm, ⟨?_, ?_⟩, hR, hT, ?_, hA0, hA, fun j =>
    ⟨(h j).1.trans (congrArg (fun t => atFactor t _ _) (Iso.ext ?_)), (h j).2⟩⟩
  · simp [MonoidalLinear.smul_whiskerRight, hΛ.1]
  · simp [MonoidalLinear.whiskerLeft_smul, hΛ.2]
  · simp [S', hS, TensorCat.sTransformMinus, MonoidalLinear.whiskerLeft_smul]
  · simp [S', smul_smul, hc]

/-- Property (the source's description of `d k`): on a leg `X ⊗ X∨` in the first factor the operator
`D` of the last handle is the ribbon twist of `X`. -/
theorem leg_comp_D_last (h : IsCycleOperators θ hF Λ A B D E) (X : C) :
    i X ▷ tensorPow F n ≫ (D (Fin.last n)).hom =
      (θ.hom.app X ▷ (ᘁX : C)) ▷ tensorPow F n ≫ i X ▷ tensorPow F n := by
  obtain ⟨-, m, ε, hε, Ω, hΩ, R, T, S, -, -, -, hT, -, -, -, h⟩ := h
  rw [(h (Fin.last n)).2.1, Fin.rev_last]
  change i X ▷ tensorPow F n ≫ T.hom ▷ tensorPow F n = _
  rw [← comp_whiskerRight, hT X, comp_whiskerRight]

/-- Property (the source's description of `e k`): on a leg `X ⊗ X∨` in the first factor the operator
`E` of the last handle is the ribbon twist of `X∨` together with all other factors. -/
theorem leg_comp_E_last (h : IsCycleOperators θ hF Λ A B D E) (X : C) :
    i X ▷ tensorPow F n ≫ (E (Fin.last n)).hom =
      (α_ X (ᘁX : C) (tensorPow F n)).hom ≫ X ◁ θ.hom.app ((ᘁX : C) ⊗ tensorPow F n) ≫
        (α_ X (ᘁX : C) (tensorPow F n)).inv ≫ i X ▷ tensorPow F n := by
  obtain ⟨hθ, m, ε, hε, Ω, hΩ, R, T, S, -, -, hR, hT, -, -, -, h⟩ := h
  rw [(h (Fin.last n)).2.2, Fin.rev_last]
  exact leg_comp_tailTwist hθ hT (hR n) X

/-- Property: `D` and `A` are made of the operators `T` and `J` of `Lyubashenko.IsHandleOperators`,
and `B` is the conjugate of `T` by the transpose of `S` for the pairing of the coend. -/
theorem eq_of_isHandleOperators (h : IsCycleOperators θ hF Λ A B D E) {w : F ⊗ F ⟶ 𝟙_ C}
    {Δ : F ⟶ F ⊗ F} {T S : F ≅ F} {J : F ⊗ F ≅ F ⊗ F}
    (h' : Lyubashenko.IsHandleOperators θ i w Δ Λ T S J) :
    (∀ j, D j = atFactor T (n + 1) j.rev) ∧ (∀ j : Fin n, A j.succ = atPair J n j.rev) ∧
      ∃ R : F ≅ F, R.hom ▷ F ≫ w = F ◁ S.hom ≫ w ∧
        ∀ j, B j = atFactor (R ≪≫ T ≪≫ R.symm) (n + 1) j.rev := by
  obtain ⟨hθ, m, ε, hε, Ω, hΩ, M, T', R, -, -, -, hT, hR, -, hA, h⟩ := h
  obtain rfl : T = T' := Iso.ext (hF.hom_ext fun X => (h'.comp_T X).trans (hT X).symm)
  obtain rfl : J = Ω ≪≫ (T ⊗ᵢ T) := Iso.ext (hF.pair_hom_ext fun X Y =>
    (h'.comp_J X Y).trans (legs_comp_joinTwist hθ hT hΩ X Y).symm)
  refine ⟨fun j => (h j).2.1, hA, R, ?_, fun j => (h j).1⟩
  rw [hR, hΩ.sTransformMinus_eq hε h'.isLeftCoendPairing.2 fun X => by
    simpa using h'.isCoendComul.2 X, h'.S_hom]
  calc _ = 𝟙 _ ⊗≫ (F ◁ (Λ ≫ Δ)) ▷ F ⊗≫ (w ▷ (F ⊗ F) ≫ 𝟙_ C ◁ w) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The ribbon twist of the two inner strands of `(X ⊗ X') ⊗ (Y ⊗ Y')`. -/
def innerTwist (θ : 𝟭 C ≅ 𝟭 C) (X X' Y Y' : C) : (X ⊗ X') ⊗ (Y ⊗ Y') ⟶ (X ⊗ X') ⊗ (Y ⊗ Y') :=
  (α_ X X' (Y ⊗ Y')).hom ≫ X ◁ ((α_ X' Y Y').inv ≫ θ.hom.app (X' ⊗ Y) ▷ Y' ≫ (α_ X' Y Y').hom) ≫
    (α_ X X' (Y ⊗ Y')).inv

/-- Property (the source's description of `a k`): on legs `X ⊗ X∨` and `Y ⊗ Y∨` in the first two
factors the operator `A` of the last handle is the ribbon twist of `X∨ ⊗ Y`. -/
theorem legs_comp_A_last {A B D E : Fin (n + 2) → (tensorPow F (n + 2) ≅ tensorPow F (n + 2))}
    (h : IsCycleOperators θ hF Λ A B D E) (X Y : C) :
    (i X ⊗ₘ i Y) ▷ tensorPow F n ≫ (α_ F F (tensorPow F n)).hom ≫ (A (Fin.last (n + 1))).hom =
      (innerTwist θ X (ᘁX : C) Y (ᘁY : C) ≫ (i X ⊗ₘ i Y)) ▷ tensorPow F n ≫
        (α_ F F (tensorPow F n)).hom := by
  obtain ⟨hθ, m, ε, hε, Ω, hΩ, R, T, S, -, -, hR, hT, -, -, hA, -⟩ := h
  rw [← Fin.succ_last, hA, Fin.rev_last, innerTwist, Category.assoc, Category.assoc,
    ← legs_comp_joinTwist hθ hT hΩ]
  change _ ≫ (α_ F F (tensorPow F n)).hom ≫ (α_ F F (tensorPow F n)).inv ≫
    (Ω.hom ≫ (T.hom ⊗ₘ T.hom)) ▷ tensorPow F n ≫ (α_ F F (tensorPow F n)).hom = _
  simp

/-- Property: a further handle does not change the operators of the others. -/
theorem exists_castSucc {A B D E : Fin (n + 2) → (tensorPow F (n + 2) ≅ tensorPow F (n + 2))}
    (h : IsCycleOperators θ hF Λ A B D E) :
    ∃ A' B' D' E' : Fin (n + 1) → (tensorPow F (n + 1) ≅ tensorPow F (n + 1)),
      IsCycleOperators θ hF Λ A' B' D' E' ∧ ∀ j : Fin (n + 1),
        A j.castSucc = whiskerLeftIso F (A' j) ∧ B j.castSucc = whiskerLeftIso F (B' j) ∧
          D j.castSucc = whiskerLeftIso F (D' j) ∧ E j.castSucc = whiskerLeftIso F (E' j) :=
  h.exists_castSucc

/-- Property (the source's first exercise): the operators `A`, `D` and `E` commute. -/
theorem comm_of_mem_range (h : IsCycleOperators θ hF Λ A B D E)
    {f g : tensorPow F (n + 1) ≅ tensorPow F (n + 1)}
    (hf : f ∈ Set.range A ∪ Set.range D ∪ Set.range E)
    (hg : g ∈ Set.range A ∪ Set.range D ∪ Set.range E) : f ≪≫ g = g ≪≫ f :=
  h.comm_of_mem_range hf hg

/-- Property (the source's first exercise): `B j` commutes with all operators except those of the
curves `a j`, `a (j + 1)`, `d j` and `e j`. -/
theorem comm_of_ne (h : IsCycleOperators θ hF Λ A B D E) {j l : Fin (n + 1)} (hjl : j ≠ l) :
    B j ≪≫ B l = B l ≪≫ B j ∧ B j ≪≫ D l = D l ≪≫ B j ∧ B j ≪≫ E l = E l ≪≫ B j ∧
      ((l : ℕ) ≠ j + 1 → B j ≪≫ A l = A l ≪≫ B j) :=
  h.comm_of_ne hjl

end General

section Factorizable

/-- Example (the perfect modular categories of the source): a ribbon finite tensor category with
trivial Müger centre has the operators for every number of handles. -/
theorem exists_of_hasTrivialMugerCenter (k : Type v) [Field k] [IsAlgClosed k] {C : Type (v + 1)}
    [Category.{v} C] [Preadditive C] [Linear k C] [IsFiniteAbelian k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsTensor k C] [BraidedCategory C]
    [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (hC : HasTrivialMugerCenter C) :
    ∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (hF : IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F),
      ∀ n : ℕ, ∃ A B D E : Fin (n + 1) → (tensorPow F (n + 1) ≅ tensorPow F (n + 1)),
        IsCycleOperators θ hF Λ A B D E := by
  obtain ⟨F, i, hF⟩ := exists_isDualCoend k (C := C)
  obtain ⟨m, ε, hε, Λ, Ω, hΩ, R, T, S, hm, hΛ, hR, hT, hS⟩ :=
    exists_integral_and_operators k hθ hC hF
  exact ⟨F, i, hF, Λ, fun n =>
    ⟨Fin.cases (atFactor T _ (Fin.rev 0)) fun j => atPair (Ω ≪≫ (T ⊗ᵢ T)) n j.rev,
      fun j => atFactor (S ≪≫ T ≪≫ S.symm) _ j.rev, fun j => atFactor T _ j.rev,
      fun j => atTail (fun m => (T ⊗ᵢ θ.app (tensorPow F m)) ≪≫ R _) _ j.rev,
      hθ, m, ε, hε, Ω, hΩ, fun _ => R _, T, S, hm, hΛ, fun _ => hR _, hT, hS, rfl, fun _ => rfl,
      fun _ => ⟨rfl, rfl, rfl⟩⟩⟩

open FSymbol.Fibonacci in
/-- Example (the Fibonacci category): for two handles the operators of the two curves `d` and `e` on
the sides of the second handle differ. -/
theorem exists_isCycleOperators_fibonacci :
    ∃ (_ : RigidCategory (Fib complexDatum)) (F : Fib complexDatum)
      (i : ∀ X : Fib complexDatum, X ⊗ (ᘁX : Fib complexDatum) ⟶ F)
      (hF : IsDualCoend (𝟭 _) F i) (Λ : 𝟙_ _ ⟶ F)
      (A B D E : Fin 2 → (tensorPow F 2 ≅ tensorPow F 2)),
      IsCycleOperators (n := 1) (Fib.twist complexDatum zeta zeta_cyclotomic) hF Λ A B D E ∧
        E 1 ≠ D 1 := by
  obtain ⟨hR⟩ := Fib.nonempty_rigidCategory complexDatum
  have := Fib.isFusion complexDatum
  obtain ⟨F, i, hF, Λ, h⟩ := exists_of_hasTrivialMugerCenter ℂ
    (Fib.isRibbon_twist complexDatum zeta_cyclotomic rfl) Fibonacci.hasTrivialMugerCenter
  obtain ⟨A, B, D, E, h⟩ := h 1
  refine ⟨hR, F, i, hF, Λ, A, B, D, E, h, fun hE => ?_⟩
  obtain ⟨hθ, m, ε, hε, Ω, hΩ, R, T, S, -, -, hR, hT, -, -, -, h⟩ := h
  rw [(h 1).2.1, (h 1).2.2] at hE
  have h1 := twist_eq_id_of_tailTwist_eq hθ hT hε (hR 1) (congrArg Iso.hom hE)
  refine Fibonacci.twist_coend_ne_id hF ?_
  have h2 := (Fib.twist complexDatum zeta zeta_cyclotomic).hom.naturality (ρ_ F).inv
  rw [show (Fib.twist complexDatum zeta zeta_cyclotomic).hom.app (F ⊗ 𝟙_ _) = 𝟙 _ from h1] at h2
  rw [← cancel_mono (ρ_ F).inv]
  exact h2.symm.trans ((Category.comp_id _).trans (Category.id_comp _).symm)

end Factorizable

section Thirteen

open VecG Lyubashenko.Graded

attribute [local instance] fact_prime_thirteen

/-- Example (two handles): for graded vector spaces of `ℤ/3` over `ℤ/13` with braiding `3 ^ (x y)`
the operators multiply `e_x ⊗ e_y`, whose last factor belongs to the first handle, by
`A 0 = D 0 = E 0 = 3 ^ (y ^ 2)`, `A 1 = 3 ^ ((x - y) ^ 2)` and `D 1 = E 1 = 3 ^ (x ^ 2)`, and
`B` is the circulant matrix of `11, 8, 8` in the factor of the handle. -/
theorem isCycleOperators_thirteen :
    IsCycleOperators (n := 1) (twist cyclicThirteen) isDualCoend_coendObj
      (weighted cyclicThirteen fun _ => 1)
      ![diagonalThirteen fun _ y => y ^ 2, diagonalThirteen fun x y => (x - y) ^ 2]
      ![thirteenCoend ◁ᵢ (circulantThirteen ▷ᵢ 𝟙_ _), circulantThirteen ▷ᵢ (thirteenCoend ⊗ 𝟙_ _)]
      ![diagonalThirteen fun _ y => y ^ 2, diagonalThirteen fun x _ => x ^ 2]
      ![diagonalThirteen fun _ y => y ^ 2, diagonalThirteen fun x _ => x ^ 2] := by
  refine ⟨isRibbon_twist cyclicThirteen, coendMul (ZMod 13) cyclicThirteen,
    coendCounit (ZMod 13) cyclicThirteen, isCoendCounit_thirteen, coendMonodromyIso cyclicThirteen,
    isCoendMonodromy_thirteen, fun m => rightMonodromyIso cyclicThirteen _,
    coendTwistIso cyclicThirteen, fourier 1, isDualCoendMul_thirteen,
    isTwoSidedIntegral_coendUniform cyclicThirteen cyclicThirteen_assoc 1,
    fun m => isRightMonodromy_rightMonodromyIso cyclicThirteen_assoc _,
    coendι_comp_coendTwist cyclicThirteen,
    fourier_hom_eq_sTransformMinus 1, rfl, fun j => ?_, fun j => ?_⟩
  · obtain rfl := Fin.fin_one_eq_zero j
    exact atPair_twist.symm
  · rw [fourier_conj_twist]
    fin_cases j
    · exact ⟨rfl, atFactor_twist_one.symm, tail_twist_one.symm⟩
    · exact ⟨rfl, atFactor_twist_zero.symm, tail_twist_zero.symm⟩

/-- Value (the source's exercises): with two handles the operators of curves that cross once satisfy
the braid relation. -/
theorem braid_thirteen {A B D E : Fin 2 → (tensorPow thirteenCoend 2 ≅ tensorPow thirteenCoend 2)}
    (h : IsCycleOperators (n := 1) (twist cyclicThirteen) isDualCoend_coendObj
      (weighted cyclicThirteen fun _ => 1) A B D E) :
    (∀ j, A j ≪≫ B j ≪≫ A j = B j ≪≫ A j ≪≫ B j ∧ D j ≪≫ B j ≪≫ D j = B j ≪≫ D j ≪≫ B j ∧
      E j ≪≫ B j ≪≫ E j = B j ≪≫ E j ≪≫ B j) ∧ A 1 ≪≫ B 0 ≪≫ A 1 = B 0 ≪≫ A 1 ≪≫ B 0 := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq_of_isCycleOperators h isCycleOperators_thirteen
  have h1 := circulant_braid_snd (s := fun _ y => y ^ 2) (.inl rfl)
  have h2 := circulant_braid_snd (s := fun x y => (x - y) ^ 2) (.inr rfl)
  have h3 := circulant_braid_fst (s := fun x _ => x ^ 2) (.inl rfl)
  have h4 := circulant_braid_fst (s := fun x y => (x - y) ^ 2) (.inr rfl)
  exact ⟨Fin.forall_fin_two.2 ⟨⟨h1, h1, h1⟩, h4, h3, h3⟩, h2⟩

/-- Non-example: identities in place of the operators. -/
theorem not_isCycleOperators_refl :
    ¬ IsCycleOperators (n := 1) (twist cyclicThirteen) isDualCoend_coendObj
      (weighted cyclicThirteen fun _ => 1) (fun _ => Iso.refl _) (fun _ => Iso.refl _)
      (fun _ => Iso.refl _) fun _ => Iso.refl _ := by
  intro h
  have h1 := congrArg (fun f => mat (f 0).hom
    ((.ofAdd 0, .ofAdd 1, .unit) : Multiplicative (ZMod 3) × Multiplicative (ZMod 3) × PUnit)
    ((.ofAdd 0, .ofAdd 1, .unit) : Multiplicative (ZMod 3) × Multiplicative (ZMod 3) × PUnit))
    (eq_of_isCycleOperators h isCycleOperators_thirteen).1
  revert h1
  decide

/-- Non-example: `e_0 + 2 e_1 + e_2` is no integral, and there are no operators for it, though the
formula for its Fourier transform gives an automorphism of the coend. -/
theorem not_exists_isCycleOperators_uneven :
    ¬ ∃ A B D E : Fin 1 → (tensorPow thirteenCoend 1 ≅ tensorPow thirteenCoend 1),
      IsCycleOperators (n := 0) (twist cyclicThirteen) isDualCoend_coendObj
        (weighted cyclicThirteen fun g => (unevenScalar g : ZMod 13)) A B D E := by
  rintro ⟨A, B, D, E, -, m, ε, hε, -, -, -, -, -, hm, ⟨hΛ, -⟩, -⟩
  obtain rfl : ε = coendCounit (ZMod 13) cyclicThirteen :=
    isDualCoend_coendObj.hom_ext fun L => (hε.2 L).trans (isCoendCounit_thirteen.2 L).symm
  obtain rfl : m = coendMul (ZMod 13) cyclicThirteen :=
    isDualCoend_coendObj.tensorHom_jointly_epi _ _ fun L M =>
      (hm L M).1.trans (isDualCoendMul_thirteen L M).1.symm
  have h1 := congrArg (fun f => mat f (.ofAdd 1 : Multiplicative (ZMod 3))
    (.ofAdd 2 : Multiplicative (ZMod 3))) hΛ
  rw [mat_leftUnitor_inv_comp, mat_comp_apply, mat_comp_apply, cyclicThirteen_assoc] at h1
  change (1 : ZMod 13) * ∑ q : Multiplicative (ZMod 3) × Multiplicative (ZMod 3), _ = _ at h1
  rw [Finset.sum_congr rfl fun q _ => congrArg₂ (· * ·) (mat_whiskerRight _ _ _ _)
    (mat_coendMul cyclicThirteen q.1 q.2 _)] at h1
  revert h1
  decide

/-- Example (one handle): `A`, `D` and `E` are the twist of the coend, `B` is the circulant matrix
of `11, 8, 8`. -/
theorem isCycleOperators_thirteen_one :
    IsCycleOperators (n := 0) (twist cyclicThirteen) isDualCoend_coendObj
      (weighted cyclicThirteen fun _ => 1) (fun _ => coendTwistIso cyclicThirteen ▷ᵢ 𝟙_ _)
      (fun _ => circulantThirteen ▷ᵢ 𝟙_ _) (fun _ => coendTwistIso cyclicThirteen ▷ᵢ 𝟙_ _)
      fun _ => coendTwistIso cyclicThirteen ▷ᵢ 𝟙_ _ := by
  refine ⟨isRibbon_twist cyclicThirteen, coendMul (ZMod 13) cyclicThirteen,
    coendCounit (ZMod 13) cyclicThirteen, isCoendCounit_thirteen, coendMonodromyIso cyclicThirteen,
    isCoendMonodromy_thirteen, fun m => rightMonodromyIso cyclicThirteen _,
    coendTwistIso cyclicThirteen, fourier 1, isDualCoendMul_thirteen,
    isTwoSidedIntegral_coendUniform cyclicThirteen cyclicThirteen_assoc 1,
    fun m => isRightMonodromy_rightMonodromyIso cyclicThirteen_assoc _,
    coendι_comp_coendTwist cyclicThirteen,
    fourier_hom_eq_sTransformMinus 1, rfl, finZeroElim, fun j => ?_⟩
  rw [fourier_conj_twist]
  obtain rfl := Fin.fin_one_eq_zero j
  exact ⟨rfl, rfl, tail_twist_unit.symm⟩

/-- There is a right-handed twist about `{z} × Circle`. -/
theorem exists_isDehnTwist_fst (z : Circle) :
    ∃ s, Surface.IsDehnTwist Surface.torusOrientation ∅ {p : Circle × Circle | p.1 = z} s := by
  have h : Set.range (fun w : Circle => (z, w)) = {p : Circle × Circle | p.1 = z} := by
    ext ⟨x, y⟩
    simp [eq_comm]
  exact h ▸ ⟨_, Surface.DehnTwistSanity.isDehnTwist_torus_snd z⟩

/-- There is a right-handed twist about `Circle × {w}`. -/
theorem exists_isDehnTwist_snd (w : Circle) :
    ∃ s, Surface.IsDehnTwist Surface.torusOrientation ∅ {p : Circle × Circle | p.2 = w} s := by
  have h : Set.range (fun z : Circle => (z, w)) = {p : Circle × Circle | p.2 = w} := by
    ext ⟨x, y⟩
    simp [eq_comm]
  exact h ▸ ⟨_, Surface.DehnTwistSanity.isDehnTwist_torus w⟩

/-- Example (the torus): the inverse of the right-handed twist about `{z} × Circle` acts by the
twist of the coend, with the eigenvalues `1, 3, 3`, and that about `Circle × {w}` by the circulant
matrix of `11, 8, 8`. -/
theorem exists_isLyubashenkoRepresentation_torus :
    ∃ ρ : Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle)) →*
        LinearEquiv.ProjGenLinGroup (ZMod 13)
          (𝟙_ (VecG (ZMod 13) (toCocycle cyclicThirteen)) ⟶ tensorPow thirteenCoend 1),
      IsLyubashenkoRepresentation (n := 0) (twist cyclicThirteen) isDualCoend_coendObj
          (weighted cyclicThirteen fun _ => 1) Surface.torusOrientation ρ ∧
        (∀ w : Circle, (∃ s, Surface.IsDehnTwist Surface.torusOrientation ∅ {p | p.2 = w} s) ∧
          ∀ s, Surface.IsDehnTwist Surface.torusOrientation ∅ {p | p.2 = w} s →
            ρ s⁻¹ = actionThirteen circulantThirteen) ∧
        ∀ z : Circle, (∃ s, Surface.IsDehnTwist Surface.torusOrientation ∅ {p | p.1 = z} s) ∧
          ∀ s, Surface.IsDehnTwist Surface.torusOrientation ∅ {p | p.1 = z} s →
            ρ s⁻¹ = actionThirteen (coendTwistIso cyclicThirteen) := by
  obtain ⟨ρ, hA, hB, -⟩ := FurtherTheory.exists_monoidHom_mod_torus actionThirteen_relations.1
    actionThirteen_relations.2
  obtain ⟨U, hU⟩ := FurtherTheory.exists_isHandleCycles_torus 1 1
  have ha := fun z => And.intro (exists_isDehnTwist_fst z) (hB z)
  have hb := fun w => And.intro (exists_isDehnTwist_snd w) (hA w)
  exact ⟨ρ, ⟨_, _, _, _, U, _, _, _, _, isCycleOperators_thirteen_one, hU, fun j =>
    ⟨ha 1, hb 1, ha 1, ha 1⟩⟩, hb, ha⟩

/-- Non-example: on the torus the right-handed twists themselves, instead of their inverses, do not
act by these operators in Lyubashenko's representation. -/
theorem exists_not_isLyubashenkoRepresentation_torus :
    ∃ ρ : Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle)) →*
        LinearEquiv.ProjGenLinGroup (ZMod 13)
          (𝟙_ (VecG (ZMod 13) (toCocycle cyclicThirteen)) ⟶ tensorPow thirteenCoend 1),
      ¬ IsLyubashenkoRepresentation (n := 0) (twist cyclicThirteen) isDualCoend_coendObj
          (weighted cyclicThirteen fun _ => 1) Surface.torusOrientation ρ ∧
        (∀ w : Circle, (∃ s, Surface.IsDehnTwist Surface.torusOrientation ∅ {p | p.2 = w} s) ∧
          ∀ s, Surface.IsDehnTwist Surface.torusOrientation ∅ {p | p.2 = w} s →
            ρ s = actionThirteen circulantThirteen) ∧
        ∀ z : Circle, (∃ s, Surface.IsDehnTwist Surface.torusOrientation ∅ {p | p.1 = z} s) ∧
          ∀ s, Surface.IsDehnTwist Surface.torusOrientation ∅ {p | p.1 = z} s →
            ρ s = actionThirteen (coendTwistIso cyclicThirteen) := by
  obtain ⟨h1, h2⟩ := actionThirteen_relations
  set a := actionThirteen circulantThirteen
  set b := actionThirteen (coendTwistIso cyclicThirteen)
  obtain ⟨ρ, hA, hB, hρ⟩ := FurtherTheory.exists_monoidHom_mod_torus (A := a⁻¹) (B := b⁻¹)
    (by simpa [mul_assoc] using congrArg Inv.inv h1) (by
      rw [← _root_.mul_inv_rev, inv_pow, show b * a = a⁻¹ * (a * b) * a⁻¹⁻¹ by group, conj_pow, h2]
      group)
  have hρ' : ∀ s y, ρ s⁻¹ = y⁻¹ → ρ s = y := fun s y h => by rwa [map_inv, inv_inj] at h
  refine ⟨ρ, ?_, fun w => ⟨exists_isDehnTwist_snd w, fun s hs => hρ' s a (hA w s hs)⟩,
    fun z => ⟨exists_isDehnTwist_fst z, fun s hs => hρ' s b (hB z s hs)⟩⟩
  rintro ⟨A, B, D, E, U, α, β, δ, ε, hop, -, h⟩
  obtain ⟨⟨s, hs⟩, hs'⟩ := (h 0).1
  obtain ⟨rfl, -⟩ := eq_of_isCycleOperators hop isCycleOperators_thirteen_one
  have h3 : ρ s⁻¹ = b := hs' s hs
  have h5 : a = (a * b)⁻¹ * b * (a * b) := by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq, h1, mul_assoc]
  obtain h4 | ⟨x, h4⟩ := hρ _ s hs
  · refine actionThirteen_twist_ne_conj_inv 1 ?_
    change b = 1 * b⁻¹ * 1⁻¹
    rw [← h3, map_inv, h4]
    group
  · refine actionThirteen_twist_ne_conj_inv (x * (a * b)⁻¹) ?_
    change b = _ * b⁻¹ * _
    rw [h3, h5] at h4
    exact h4.trans (by group)

/-- The coordinates of the image of a point of the coend. -/
theorem pointsThirteen_homCongr (z : thirteenCoend ≅ thirteenCoend)
    (w : Multiplicative (ZMod 3) → ZMod 13) (g : Multiplicative (ZMod 3)) :
    pointsThirteen (Linear.homCongr (ZMod 13) (Iso.refl (𝟙_ _)) (z ▷ᵢ 𝟙_ _)
      (pointsThirteen.symm w)) g = ∑ h : Multiplicative (ZMod 3), w h * mat z.hom h g := by
  change mat ((𝟙 _ ≫ pointsThirteen.symm w) ≫ z.hom ▷ 𝟙_ _) PUnit.unit _ = _
  rw [Category.id_comp, mat_comp_apply]
  refine Eq.trans (Finset.sum_congr rfl fun (p : Multiplicative (ZMod 3) × PUnit.{1}) _ =>
    congrArg (w p.1 * ·) ((mat_whiskerRight _ _ _ _).trans
      (if_pos (Subsingleton.elim (α := PUnit.{1}) _ _)))) ?_
  exact (Fintype.sum_prod_type fun p : Multiplicative (ZMod 3) × PUnit.{1} => _).trans
    (Finset.sum_congr rfl fun h _ => Fintype.sum_unique _)

/-- The circulant matrix is no multiple of a diagonal one. -/
theorem actionThirteen_circulant_ne {z : thirteenCoend ≅ thirteenCoend}
    (hz : mat z.hom (1 : Multiplicative (ZMod 3)) (.ofAdd 1 : Multiplicative (ZMod 3)) = 0) :
    actionThirteen circulantThirteen ≠ actionThirteen z := by
  intro h
  obtain ⟨c, hc⟩ := LinearEquiv.mk_eq_mk_iff_exists_smul.1 h
  have h1 := (pointsThirteen_homCongr z (Pi.single 1 1) (.ofAdd 1)).symm.trans
    (congrArg (fun v => pointsThirteen v (.ofAdd 1)) (hc (pointsThirteen.symm (Pi.single 1 1))))
  have h2 : mat z.hom (1 : Multiplicative (ZMod 3)) (.ofAdd 1 : Multiplicative (ZMod 3)) =
      c * 8 := by
    rw [Units.smul_def, map_smul, Pi.smul_apply, pointsThirteen_homCongr] at h1
    have h2 : mat circulantThirteen.hom (1 : Multiplicative (ZMod 3))
      (.ofAdd 1 : Multiplicative (ZMod 3)) = 8 := rfl
    simpa [Pi.single_apply, h2] using h1
  rw [hz, eq_comm, c.mul_right_eq_zero] at h2
  exact absurd h2 (by decide)

/-- Non-example: a homomorphism for which the twists about both kinds of coordinate circles act by
the twist of the coend. -/
theorem exists_not_isLyubashenkoRepresentation_equal :
    ∃ ρ : Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle)) →*
        LinearEquiv.ProjGenLinGroup (ZMod 13)
          (𝟙_ (VecG (ZMod 13) (toCocycle cyclicThirteen)) ⟶ tensorPow thirteenCoend 1),
      ¬ IsLyubashenkoRepresentation (n := 0) (twist cyclicThirteen) isDualCoend_coendObj
          (weighted cyclicThirteen fun _ => 1) Surface.torusOrientation ρ ∧
        (∀ w : Circle, (∃ s, Surface.IsDehnTwist Surface.torusOrientation ∅ {p | p.2 = w} s) ∧
          ∀ s, Surface.IsDehnTwist Surface.torusOrientation ∅ {p | p.2 = w} s →
            ρ s⁻¹ = actionThirteen (coendTwistIso cyclicThirteen)) ∧
        ∀ z : Circle, (∃ s, Surface.IsDehnTwist Surface.torusOrientation ∅ {p | p.1 = z} s) ∧
          ∀ s, Surface.IsDehnTwist Surface.torusOrientation ∅ {p | p.1 = z} s →
            ρ s⁻¹ = actionThirteen (coendTwistIso cyclicThirteen) := by
  set t := actionThirteen (coendTwistIso cyclicThirteen)
  have hκ (x y : thirteenCoend ≅ thirteenCoend) :
      actionThirteen (x ≪≫ y) = actionThirteen y * actionThirteen x := by
    rw [actionThirteen, show (x ≪≫ y) ▷ᵢ 𝟙_ _ = (x ▷ᵢ 𝟙_ _) ≪≫ (y ▷ᵢ 𝟙_ _) by ext; simp]
    exact mk_homCongr_trans _ _
  have h1 : actionThirteen (Iso.refl _) = 1 := by
    have h := hκ (Iso.refl _) (Iso.refl _)
    rwa [Iso.refl_trans, eq_comm, mul_eq_left] at h
  have ht : t ^ 3 = 1 := by
    rw [pow_succ', pow_two, ← hκ, ← hκ, ← h1]
    refine congrArg _ (Iso.ext ?_)
    rw [Iso.trans_hom, Iso.trans_hom, coendTwistIso, monoIso_hom, mono_comp_mono, mono_comp_mono,
      Iso.refl_hom, id_eq_mono]
    exact mono_congr (fun _ => rfl) (by decide)
  let u : Subgroup.zpowers t := ⟨t, Subgroup.mem_zpowers t⟩
  obtain ⟨ρ, hA, hB, hρ⟩ := FurtherTheory.exists_monoidHom_mod_torus (A := u) (B := u) rfl
    (Subtype.ext (by
      change (t * t) ^ 6 = 1
      rw [← pow_two, ← pow_mul, show 2 * 6 = 3 * 4 from rfl, pow_mul, ht, one_pow]))
  refine ⟨(Subgroup.zpowers t).subtype.comp ρ, ?_,
    fun w => ⟨exists_isDehnTwist_snd w, fun s hs => congrArg Subtype.val (hA w s hs)⟩,
    fun z => ⟨exists_isDehnTwist_fst z, fun s hs => congrArg Subtype.val (hB z s hs)⟩⟩
  rintro ⟨A, B, D, E, U, α, β, δ, ε, hop, -, h⟩
  obtain ⟨⟨s, hs⟩, hs'⟩ := (h 0).2.1
  obtain ⟨-, rfl, -⟩ := eq_of_isCycleOperators hop isCycleOperators_thirteen_one
  have h3 : ((ρ s⁻¹ : Subgroup.zpowers t) : LinearEquiv.ProjGenLinGroup (ZMod 13) _) =
    actionThirteen circulantThirteen := hs' s hs
  obtain h4 | ⟨x, h4⟩ := hρ _ s hs
  · rw [map_inv, h4, inv_one] at h3
    exact actionThirteen_circulant_ne (z := Iso.refl _) rfl (h3.symm.trans h1.symm)
  · have hx : x * u = u * x := by
      obtain ⟨_, n, rfl⟩ := x
      exact Subtype.ext ((Commute.refl t).zpow_left n)
    rw [hx, mul_inv_cancel_right] at h4
    rw [h4] at h3
    exact actionThirteen_circulant_ne rfl h3.symm

end Thirteen

section Toric

open VecG

/-- Automorphisms of `F ⊗ F^{⊗m}` that are the identity on `F^{⊗m}` act on one factor. -/
theorem atTail_whiskerRight {C : Type u} [Category.{v} C] [MonoidalCategory C] {F : C}
    (T : F ≅ F) : ∀ (n : ℕ) (j : Fin n), atTail (fun m => T ▷ᵢ tensorPow F m) n j = atFactor T n j
  | n + 1, j => Fin.cases rfl (fun i => congrArg (whiskerLeftIso F) (atTail_whiskerRight T n i)) j

/-- Example (every genus): the toric code over the field with three elements has a representation
for the standard surface of genus `n + 1`. Its kernel is that of the action of the mapping class
group on the classes of maps to the circle modulo two. -/
theorem exists_isLyubashenkoRepresentation_standard (n : ℕ) :
    ∃ ρ : Surface.Mod (Surface.standardOrientation (n + 1)) (∅ : Set (Surface.standard (n + 1))) →*
        LinearEquiv.ProjGenLinGroup (ZMod 3)
          (𝟙_ (VecG (ZMod 3) (toCocycle toricThree)) ⟶ tensorPow toricCoend (n + 1)),
      IsLyubashenkoRepresentation (n := n) (twist toricThree) isDualCoend_coendObj
          (coendUniform toricThree 1) (Surface.standardOrientation (n + 1)) ρ ∧
        ∀ s, ρ s = 1 ↔ modTwoAction (Surface.standardOrientation (n + 1)) s = 1 := by
  obtain ⟨ρ, U, a, b, d, e, h, ha, hb, hd, he, hρ⟩ := exists_toricRepresentation n
  let T := coendTwistIso toricThree
  have ha0 : a 0 = d 0 := by
    obtain ⟨F, D, -, -, -, hk⟩ := h
    exact ((hk 0).2.2.1 rfl).1
  refine ⟨ρ, ⟨Fin.cases (atFactor T (n + 1) (Fin.rev 0))
    fun j => atPair (coendMonodromyIso toricThree ≪≫ (T ⊗ᵢ T)) n j.rev,
    fun j => atFactor (toricFourier ≪≫ T ≪≫ toricFourier.symm) (n + 1) j.rev,
    fun j => atFactor T (n + 1) j.rev, fun j => atFactor T (n + 1) j.rev, U, a, b, d, e,
    ⟨isRibbon_twist toricThree, coendMul (ZMod 3) toricThree, coendCounit (ZMod 3) toricThree,
      isCoendCounit_coendCounit toricThree_assoc, coendMonodromyIso toricThree,
      isCoendMonodromy_coendMonodromyIso toricThree_assoc, fun m => rightMonodromyIso toricThree _,
      T, toricFourier, isDualCoendMul_coendMul toricThree toricThree_assoc isDualCoend_coendObj,
      isTwoSidedIntegral_coendUniform toricThree toricThree_assoc 1,
      fun m => isRightMonodromy_rightMonodromyIso toricThree_assoc _,
      coendι_comp_coendTwist toricThree, toricFourier_hom, rfl, fun j => rfl,
      fun j => ⟨rfl, rfl, ?_⟩⟩, h, fun j => ⟨?_, hb j, hd j, he j⟩⟩, hρ⟩
  · exact (atTail_whiskerRight T (n + 1) j.rev).symm.trans (congrArg (atTail · (n + 1) j.rev)
      (funext fun m =>
        (tailTwist_eq_whiskerRight toricThree_assoc (deg_tensorPow deg_toricCoend m) T).symm))
  · induction j using Fin.cases with
    | zero => exact ha0 ▸ hd 0
    | succ j => exact ha j

end Toric

section Representation

open scoped ContDiff

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {hF : IsDualCoend (𝟭 C) F i}
  {Λ : 𝟙_ C ⟶ F} {n : ℕ} {k : Type w} [Field k] [Preadditive C] [Linear k C]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace H X]
  [IsManifold I ∞ X] {o : Manifold.Orientation I X}
  {ρ : Surface.Mod o (∅ : Set X) →* LinearEquiv.ProjGenLinGroup k (𝟙_ C ⟶ tensorPow F (n + 1))}

/-- Property: the representation does not depend on the scale of the integral. -/
theorem isLyubashenkoRepresentation_smul [MonoidalPreadditive C] [MonoidalLinear k C] {c : k}
    (hc : c ≠ 0) (h : IsLyubashenkoRepresentation θ hF Λ o ρ) :
    IsLyubashenkoRepresentation θ hF (c • Λ) o ρ :=
  let ⟨A, B, D, E, U, a, b, d, e, h, h'⟩ := h
  ⟨A, B, D, E, U, a, b, d, e, smul hc h, h'⟩

/-- Property: the genus of the surface is the number of factors of the coend. -/
theorem nonempty_homeomorph_standard (h : IsLyubashenkoRepresentation θ hF Λ o ρ) :
    Nonempty (X ≃ₜ Surface.standard (n + 1)) :=
  let ⟨_, _, _, _, _, _, _, _, _, _, ⟨F, _⟩, _⟩ := h
  ⟨F⟩

/-- Property: a diffeomorphism carries the cycles to others, and the representation to one that
differs from it by an inner automorphism. -/
theorem comp_conj (h : IsLyubashenkoRepresentation θ hF Λ o ρ) (x : Surface.Mod o (∅ : Set X)) :
    IsLyubashenkoRepresentation θ hF Λ o (ρ.comp (MulAut.conj x).toMonoidHom) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨A, B, D, E, U, a, b, d, e, hop, ⟨Φ, δ, hδ, hU, hU', hk⟩, h⟩ := h
  let φ : X ≃ₜ X := f
  refine ⟨A, B, D, E, φ ⁻¹' U, fun j => φ ⁻¹' a j, fun j => φ ⁻¹' b j, fun j => φ ⁻¹' d j,
    fun j => φ ⁻¹' e j, hop, ⟨φ.trans Φ, φ.symm ∘ δ, φ.symm.isOpenEmbedding.comp hδ, ?_, ?_,
      fun j => ?_⟩, ?_⟩
  · rw [hU, Set.image_comp, φ.symm.image_eq_preimage_symm]
    rfl
  · rintro _ ⟨q, hq, rfl⟩ j
    simpa using hU' (δ q) ⟨q, hq, rfl⟩ j
  · obtain ⟨h1, h2, h3, h4⟩ := hk j
    refine ⟨congrArg (φ ⁻¹' ·) h1, congrArg (φ ⁻¹' ·) h2, fun h0 => ?_, fun h0 => ?_⟩
    · exact ⟨congrArg (φ ⁻¹' ·) (h3 h0).1, congrArg (φ ⁻¹' ·) (h3 h0).2⟩
    · exact ⟨congrArg (φ ⁻¹' ·) (h4 h0).1, congrArg (φ ⁻¹' ·) (h4 h0).2⟩
  · have key : ∀ {γ : Set X} {y : LinearEquiv.ProjGenLinGroup k (𝟙_ C ⟶ tensorPow F (n + 1))},
        ((∃ s, Surface.IsDehnTwist o ∅ γ s) ∧ ∀ s, Surface.IsDehnTwist o ∅ γ s → ρ s⁻¹ = y) →
          (∃ s, Surface.IsDehnTwist o ∅ (φ ⁻¹' γ) s) ∧ ∀ s, Surface.IsDehnTwist o ∅ (φ ⁻¹' γ) s →
            ρ.comp (MulAut.conj (QuotientGroup.mk f)).toMonoidHom s⁻¹ = y := by
      rintro γ y ⟨⟨s, hs⟩, hy⟩
      refine ⟨⟨_, φ.symm.image_eq_preimage_symm γ ▸
        Surface.DehnTwistSanity.isDehnTwist_conj hs f⁻¹⟩, fun s hs => ?_⟩
      have h1 := Surface.DehnTwistSanity.isDehnTwist_conj hs f
      rw [φ.image_preimage] at h1
      rw [← hy _ h1]
      simp [mul_assoc]
    exact fun j => ⟨key (h j).1, key (h j).2.1, key (h j).2.2.1, key (h j).2.2.2⟩

end Representation

end StatementNotions.LyubashenkoRepresentationTest

end
