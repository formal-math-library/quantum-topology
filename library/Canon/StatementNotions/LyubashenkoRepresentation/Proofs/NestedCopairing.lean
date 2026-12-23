import Canon.BraidRep.AtPair
import Canon.CategoryTheory.Monoidal.Semisimplification
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Trace

/-!
# Nested copairings of tensor powers

A copairing `𝟙 ⟶ F ⊗ F` gives one of each tensor power with itself, one pair of factors inside the
other.  It exchanges the operators in opposite positions: an endomorphism of one factor that is its
own adjoint goes to the same endomorphism of the factor in the opposite position.  If the copairing
is non-degenerate the forms on the power are its points, with the factors in the opposite order.

## Main definitions

* `StatementNotions.DGGPR.nestCopairing`: a copairing around another.
* `StatementNotions.DGGPR.powCopairing`: the nested copairing of a tensor power.
* `StatementNotions.DGGPR.formsEquivPoints`: the forms on an object are the points of its dual.

## Main results

* `StatementNotions.DGGPR.powCopairing_comp_atFactor` and
  `StatementNotions.DGGPR.powCopairing_comp_atPair`: operators in opposite positions are adjoint.
* `StatementNotions.DGGPR.exists_exactPairing_powCopairing`: the nested copairing is non-degenerate.
-/

open CategoryTheory hiding tensorPow
open MonoidalCategory BraidRep FieldTheoryResults.DGGPR

universe w v u

namespace StatementNotions.DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Endomorphisms that are adjoint for the evaluation are adjoint for the coevaluation. -/
theorem coevaluation_comp_eq {X Y : C} [ExactPairing X Y] {A : X ⟶ X} {B : Y ⟶ Y}
    (h : Y ◁ A ≫ ε_ X Y = B ▷ X ≫ ε_ X Y) : η_ X Y ≫ A ▷ Y = η_ X Y ≫ X ◁ B := by
  apply (tensorLeftHomEquiv (𝟙_ C) X Y Y).symm.injective
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk, MonoidalCategory.whiskerLeft_comp,
    Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, h,
    comp_whiskerRight_assoc, ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality,
    ExactPairing.coevaluation_evaluation_assoc, ExactPairing.coevaluation_evaluation_assoc]
  simp

/-- The forms on `X` are the points of its dual. -/
def formsEquivPoints (k : Type w) [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (X Y : C) [ExactPairing X Y] : (X ⟶ 𝟙_ C) ≃ₗ[k] (𝟙_ C ⟶ Y) where
  toFun x := η_ X Y ≫ x ▷ Y ≫ (λ_ Y).hom
  invFun v := (λ_ X).inv ≫ v ▷ X ≫ ε_ X Y
  map_add' x y := by
    rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' r x := by
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, RingHom.id_apply]
  left_inv x := by
    calc _ = (λ_ X).inv ≫ η_ X Y ▷ X ⊗≫ (x ▷ (Y ⊗ X) ≫ 𝟙_ C ◁ ε_ X Y) ⊗≫ 𝟙 _ := by monoidal
      _ = (λ_ X).inv ≫ (η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y) ≫ (ρ_ X).hom ≫ x := by
          rw [← whisker_exchange]; monoidal
      _ = x := by rw [ExactPairing.evaluation_coevaluation]; monoidal
  right_inv v := by
    calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ X Y ≫ v ▷ (X ⊗ Y)) ⊗≫ ε_ X Y ▷ Y ⊗≫ 𝟙 _ := by monoidal
      _ = v ⊗≫ (Y ◁ η_ X Y ≫ (α_ Y X Y).inv ≫ ε_ X Y ▷ Y) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = v := by rw [ExactPairing.coevaluation_evaluation]; monoidal

variable {F : C}

section Snoc

/-- An automorphism of one of the first factors, with a factor joined on the right. -/
theorem atFactor_whiskerRight_powSnoc (A : F ≅ F) : ∀ (n : ℕ) (j : Fin n),
    (atFactor A n j).hom ▷ F ≫ (powSnoc F n).hom =
      (powSnoc F n).hom ≫ (atFactor A (n + 1) j.castSucc).hom
  | 0, j => j.elim0
  | n + 1, j => by
    refine Fin.cases ?_ (fun l => ?_) j
    · change (A.hom ▷ tensorPow F n) ▷ F ≫ (α_ F (tensorPow F n) F).hom ≫ F ◁ (powSnoc F n).hom =
        ((α_ F (tensorPow F n) F).hom ≫ F ◁ (powSnoc F n).hom) ≫ A.hom ▷ tensorPow F (n + 1)
      rw [associator_naturality_left_assoc, ← whisker_exchange, Category.assoc]
    · change (F ◁ (atFactor A n l).hom) ▷ F ≫ (α_ F (tensorPow F n) F).hom ≫
          F ◁ (powSnoc F n).hom =
        ((α_ F (tensorPow F n) F).hom ≫ F ◁ (powSnoc F n).hom) ≫
          F ◁ (atFactor A (n + 1) l.castSucc).hom
      rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
        atFactor_whiskerRight_powSnoc A n l, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- An automorphism of the factor joined on the right. -/
theorem whiskerLeft_powSnoc (A : F ≅ F) : ∀ n : ℕ,
    tensorPow F n ◁ A.hom ≫ (powSnoc F n).hom =
      (powSnoc F n).hom ≫ (atFactor A (n + 1) (Fin.last n)).hom
  | 0 => by
    change 𝟙_ C ◁ A.hom ≫ (λ_ F).hom ≫ (ρ_ F).inv = ((λ_ F).hom ≫ (ρ_ F).inv) ≫ A.hom ▷ 𝟙_ C
    rw [leftUnitor_naturality_assoc, rightUnitor_inv_naturality, Category.assoc]
  | n + 1 => by
    change (F ⊗ tensorPow F n) ◁ A.hom ≫ (α_ F (tensorPow F n) F).hom ≫ F ◁ (powSnoc F n).hom =
      ((α_ F (tensorPow F n) F).hom ≫ F ◁ (powSnoc F n).hom) ≫
        F ◁ (atFactor A (n + 1) (Fin.last n)).hom
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
      whiskerLeft_powSnoc A n, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- An automorphism of a pair of the first factors, with a factor joined on the right. -/
theorem atPair_whiskerRight_powSnoc (J : F ⊗ F ≅ F ⊗ F) : ∀ (n : ℕ) (j : Fin n),
    (atPair J n j).hom ▷ F ≫ (powSnoc F (n + 1)).hom =
      (powSnoc F (n + 1)).hom ≫ (atPair J (n + 1) j.castSucc).hom
  | 0, j => j.elim0
  | n + 1, j => by
    refine Fin.cases ?_ (fun l => ?_) j
    · have key : ∀ {L L' : C} (s : L ⊗ F ⟶ L'),
          ((α_ F F L).inv ≫ J.hom ▷ L ≫ (α_ F F L).hom) ▷ F ≫ (α_ F (F ⊗ L) F).hom ≫
            F ◁ ((α_ F L F).hom ≫ F ◁ s) =
          ((α_ F (F ⊗ L) F).hom ≫ F ◁ ((α_ F L F).hom ≫ F ◁ s)) ≫
            (α_ F F L').inv ≫ J.hom ▷ L' ≫ (α_ F F L').hom := fun {L L'} s => by
        calc _ = 𝟙 _ ⊗≫ (J.hom ▷ (L ⊗ F) ≫ (F ⊗ F) ◁ s) ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by rw [← whisker_exchange]; monoidal
      exact key (powSnoc F n).hom
    · change (F ◁ (atPair J n l).hom) ▷ F ≫ (α_ F (tensorPow F (n + 1)) F).hom ≫
          F ◁ (powSnoc F (n + 1)).hom =
        ((α_ F (tensorPow F (n + 1)) F).hom ≫ F ◁ (powSnoc F (n + 1)).hom) ≫
          F ◁ (atPair J (n + 1) l.castSucc).hom
      rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
        atPair_whiskerRight_powSnoc J n l, MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- An automorphism of the last two factors, both joined on the right. -/
theorem whiskerLeft_powSnoc_powSnoc (J : F ⊗ F ≅ F ⊗ F) : ∀ n : ℕ,
    tensorPow F n ◁ J.hom ≫ (α_ (tensorPow F n) F F).inv ≫ (powSnoc F n).hom ▷ F ≫
        (powSnoc F (n + 1)).hom =
      (α_ (tensorPow F n) F F).inv ≫ (powSnoc F n).hom ▷ F ≫ (powSnoc F (n + 1)).hom ≫
        (atPair J (n + 1) (Fin.last n)).hom
  | 0 => by
    change 𝟙_ C ◁ J.hom ≫ (α_ (𝟙_ C) F F).inv ≫ ((λ_ F).hom ≫ (ρ_ F).inv) ▷ F ≫
        (α_ F (𝟙_ C) F).hom ≫ F ◁ ((λ_ F).hom ≫ (ρ_ F).inv) =
      (α_ (𝟙_ C) F F).inv ≫ ((λ_ F).hom ≫ (ρ_ F).inv) ▷ F ≫
        ((α_ F (𝟙_ C) F).hom ≫ F ◁ ((λ_ F).hom ≫ (ρ_ F).inv)) ≫
        (α_ F F (𝟙_ C)).inv ≫ J.hom ▷ 𝟙_ C ≫ (α_ F F (𝟙_ C)).hom
    monoidal
  | n + 1 => by
    have key : ∀ {L L' L'' : C} (s : L ⊗ F ⟶ L') (t : L' ⊗ F ⟶ L'') (B : L'' ⟶ L''),
        F ◁ (L ◁ J.hom ≫ (α_ L F F).inv ≫ s ▷ F ≫ t) = F ◁ ((α_ L F F).inv ≫ s ▷ F ≫ t ≫ B) →
        (F ⊗ L) ◁ J.hom ≫ (α_ (F ⊗ L) F F).inv ≫ ((α_ F L F).hom ≫ F ◁ s) ▷ F ≫
            (α_ F L' F).hom ≫ F ◁ t =
          (α_ (F ⊗ L) F F).inv ≫ ((α_ F L F).hom ≫ F ◁ s) ▷ F ≫
            ((α_ F L' F).hom ≫ F ◁ t) ≫ F ◁ B := fun {L L' L''} s t B h => by
      calc _ = (α_ F L (F ⊗ F)).hom ≫ F ◁ (L ◁ J.hom ≫ (α_ L F F).inv ≫ s ▷ F ≫ t) := by
            monoidal
        _ = _ := by rw [h]; monoidal
    exact key _ _ _ (congrArg (F ◁ ·) (whiskerLeft_powSnoc_powSnoc J n))

end Snoc

section Nest

variable {F' L L' M : C}

/-- The copairing `c` of `F` and `F'` around the copairing `P` of `L` and `L'`, the second factors
joined by `s`. -/
def nestCopairing (c : 𝟙_ C ⟶ F ⊗ F') (P : 𝟙_ C ⟶ L ⊗ L') (s : L' ⊗ F' ⟶ M) :
    𝟙_ C ⟶ (F ⊗ L) ⊗ M :=
  c ≫ F ◁ ((λ_ F').inv ≫ P ▷ F' ≫ (α_ L L' F').hom ≫ L ◁ s) ≫ (α_ F L M).inv

/-- An endomorphism of the outer factor. -/
theorem nestCopairing_comp_outer {c : 𝟙_ C ⟶ F ⊗ F} {P : 𝟙_ C ⟶ L ⊗ L'} {s : L' ⊗ F ⟶ M}
    {A : F ⟶ F} {B : M ⟶ M} (h : c ≫ A ▷ F = c ≫ F ◁ A) (hs : L' ◁ A ≫ s = s ≫ B) :
    nestCopairing c P s ≫ (A ▷ L) ▷ M = nestCopairing c P s ≫ (F ⊗ L) ◁ B := by
  calc _ = c ≫ (F ◁ ((λ_ F).inv ≫ P ▷ F ≫ (α_ L L' F).hom ≫ L ◁ s) ≫ A ▷ (L ⊗ M)) ≫
        (α_ F L M).inv := by rw [nestCopairing]; monoidal
    _ = (c ≫ A ▷ F) ≫ F ◁ ((λ_ F).inv ≫ P ▷ F ≫ (α_ L L' F).hom ≫ L ◁ s) ≫ (α_ F L M).inv := by
        rw [whisker_exchange]; simp only [Category.assoc]
    _ = c ≫ F ◁ ((λ_ F).inv ≫ (𝟙_ C ◁ A ≫ P ▷ F) ≫ (α_ L L' F).hom ≫ L ◁ s) ≫
        (α_ F L M).inv := by rw [h]; monoidal
    _ = c ≫ F ◁ ((λ_ F).inv ≫ P ▷ F ≫ (α_ L L' F).hom ≫ L ◁ (L' ◁ A ≫ s)) ≫
        (α_ F L M).inv := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [hs, nestCopairing]; monoidal

/-- An endomorphism of the inner factor. -/
theorem nestCopairing_comp_inner {c : 𝟙_ C ⟶ F ⊗ F} {P : 𝟙_ C ⟶ L ⊗ L'} {s : L' ⊗ F ⟶ M}
    {A : L ⟶ L} {A' : L' ⟶ L'} {B : M ⟶ M} (h : P ≫ A ▷ L' = P ≫ L ◁ A')
    (hs : A' ▷ F ≫ s = s ≫ B) :
    nestCopairing c P s ≫ (F ◁ A) ▷ M = nestCopairing c P s ≫ (F ⊗ L) ◁ B := by
  calc _ = c ≫ F ◁ ((λ_ F).inv ≫ P ▷ F ≫ (α_ L L' F).hom ≫ (L ◁ s ≫ A ▷ M)) ≫
        (α_ F L M).inv := by rw [nestCopairing]; monoidal
    _ = c ≫ F ◁ ((λ_ F).inv ≫ (P ≫ A ▷ L') ▷ F ≫ (α_ L L' F).hom ≫ L ◁ s) ≫
        (α_ F L M).inv := by rw [whisker_exchange]; monoidal
    _ = c ≫ F ◁ ((λ_ F).inv ≫ P ▷ F ≫ (α_ L L' F).hom ≫ L ◁ (A' ▷ F ≫ s)) ≫
        (α_ F L M).inv := by rw [h]; monoidal
    _ = _ := by rw [hs, nestCopairing]; monoidal

/-- An endomorphism of the two outer factors of a copairing nested twice. -/
theorem nestCopairing_comp_outerPair {c : 𝟙_ C ⟶ F ⊗ F} {P : 𝟙_ C ⟶ L ⊗ L'} {N : C}
    {s : L' ⊗ F ⟶ M} {t : M ⊗ F ⟶ N} {J : F ⊗ F ⟶ F ⊗ F} {B : N ⟶ N}
    (h : nestCopairing c c (𝟙 _) ≫ J ▷ (F ⊗ F) = nestCopairing c c (𝟙 _) ≫ (F ⊗ F) ◁ J)
    (hs : L' ◁ J ≫ (α_ L' F F).inv ≫ s ▷ F ≫ t = (α_ L' F F).inv ≫ s ▷ F ≫ t ≫ B) :
    nestCopairing c (nestCopairing c P s) t ≫
        ((α_ F F L).inv ≫ J ▷ L ≫ (α_ F F L).hom) ▷ N =
      nestCopairing c (nestCopairing c P s) t ≫ (F ⊗ (F ⊗ L)) ◁ B := by
  calc _ = nestCopairing c c (𝟙 _) ≫ ((F ⊗ F) ◁ ((λ_ (F ⊗ F)).inv ≫ P ▷ (F ⊗ F) ≫
        (α_ L L' (F ⊗ F)).hom ≫ L ◁ ((α_ L' F F).inv ≫ s ▷ F ≫ t)) ≫ J ▷ (L ⊗ N)) ⊗≫ 𝟙 _ := by
        simp only [nestCopairing]; monoidal
    _ = (nestCopairing c c (𝟙 _) ≫ J ▷ (F ⊗ F)) ≫ (F ⊗ F) ◁ ((λ_ (F ⊗ F)).inv ≫
        P ▷ (F ⊗ F) ≫ (α_ L L' (F ⊗ F)).hom ≫
          L ◁ ((α_ L' F F).inv ≫ s ▷ F ≫ t)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; simp only [Category.assoc, monoidalComp]
    _ = nestCopairing c c (𝟙 _) ≫ (F ⊗ F) ◁ ((λ_ (F ⊗ F)).inv ≫ (𝟙_ C ◁ J ≫ P ▷ (F ⊗ F)) ≫
        (α_ L L' (F ⊗ F)).hom ≫ L ◁ ((α_ L' F F).inv ≫ s ▷ F ≫ t)) ⊗≫ 𝟙 _ := by
        rw [h]; monoidal
    _ = nestCopairing c c (𝟙 _) ≫ (F ⊗ F) ◁ ((λ_ (F ⊗ F)).inv ≫ P ▷ (F ⊗ F) ≫
        (α_ L L' (F ⊗ F)).hom ≫ L ◁ (L' ◁ J ≫ (α_ L' F F).inv ≫ s ▷ F ≫ t)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [hs]; simp only [nestCopairing]; monoidal

end Nest

/-- The copairing of the power of `F` with itself that pairs opposite factors. -/
def powCopairing (c : 𝟙_ C ⟶ F ⊗ F) : (n : ℕ) → (𝟙_ C ⟶ tensorPow F n ⊗ tensorPow F n)
  | 0 => (λ_ (𝟙_ C)).inv
  | n + 1 => nestCopairing c (powCopairing c n) (powSnoc F n).hom

/-- The nested copairing of the powers is the coevaluation of an exact pairing. -/
theorem exists_exactPairing_powCopairing [ExactPairing F F] : ∀ n : ℕ,
    ∃ P : ExactPairing (tensorPow F n) (tensorPow F n),
      @ExactPairing.coevaluation _ _ _ _ _ P = powCopairing (η_ F F) n
  | 0 => ⟨(exactPairingUnit : ExactPairing (𝟙_ C) (𝟙_ C)), by
      change (ρ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).inv
      monoidal⟩
  | n + 1 => by
    obtain ⟨P, hP⟩ := exists_exactPairing_powCopairing n
    refine ⟨@exactPairingCongrRight C _ _ (F ⊗ tensorPow F n) (tensorPow F (n + 1))
      (tensorPow F n ⊗ F) ExactPairing.tensor (powSnoc F n).symm, ?_⟩
    change η_ (F ⊗ tensorPow F n) (tensorPow F n ⊗ F) ≫ (F ⊗ tensorPow F n) ◁ (powSnoc F n).hom =
      nestCopairing (η_ F F) (powCopairing (η_ F F) n) (powSnoc F n).hom
    rw [ExactPairing.tensor_coevaluation, hP, nestCopairing]
    monoidal

/-- **Opposite factors are adjoint**: an automorphism of one factor that is its own adjoint for the
copairing goes to the same automorphism of the factor in the opposite position. -/
theorem powCopairing_comp_atFactor {c : 𝟙_ C ⟶ F ⊗ F} {A : F ≅ F}
    (h : c ≫ A.hom ▷ F = c ≫ F ◁ A.hom) : ∀ (n : ℕ) (j : Fin n),
    powCopairing c n ≫ (atFactor A n j).hom ▷ tensorPow F n =
      powCopairing c n ≫ tensorPow F n ◁ (atFactor A n j.rev).hom
  | 0, j => j.elim0
  | n + 1, j => by
    refine Fin.cases ?_ (fun l => ?_) j
    · rw [Fin.rev_zero]
      exact nestCopairing_comp_outer h (whiskerLeft_powSnoc A n)
    · rw [Fin.rev_succ]
      exact nestCopairing_comp_inner (powCopairing_comp_atFactor h n l)
        (atFactor_whiskerRight_powSnoc A n l.rev)

/-- **Opposite pairs are adjoint**: an automorphism of `F ⊗ F` that is its own adjoint for the
nested copairing goes to the same automorphism of the neighbours in the opposite positions. -/
theorem powCopairing_comp_atPair {c : 𝟙_ C ⟶ F ⊗ F} {J : F ⊗ F ≅ F ⊗ F}
    (h : nestCopairing c c (𝟙 _) ≫ J.hom ▷ (F ⊗ F) =
      nestCopairing c c (𝟙 _) ≫ (F ⊗ F) ◁ J.hom) : ∀ (n : ℕ) (j : Fin n),
    powCopairing c (n + 1) ≫ (atPair J n j).hom ▷ tensorPow F (n + 1) =
      powCopairing c (n + 1) ≫ tensorPow F (n + 1) ◁ (atPair J n j.rev).hom
  | 0, j => j.elim0
  | n + 1, j => by
    refine Fin.cases ?_ (fun l => ?_) j
    · rw [Fin.rev_zero]
      exact nestCopairing_comp_outerPair h (whiskerLeft_powSnoc_powSnoc J n)
    · rw [Fin.rev_succ]
      exact nestCopairing_comp_inner (powCopairing_comp_atPair h n l)
        (atPair_whiskerRight_powSnoc J n l.rev)

end StatementNotions.DGGPR
