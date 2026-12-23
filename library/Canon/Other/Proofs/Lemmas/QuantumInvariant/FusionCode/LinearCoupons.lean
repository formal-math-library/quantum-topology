import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Absorption
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.SidePairs
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.TurnInsertion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Circle.BlockBundle

/-!
# Coupons beside pairs of sides

The sum over dual bases on pairs of sides is linear in the vector of a coupon, coupons of
composites split, and a loop beside the pairs gives the dimension of its colour.

## Main results

* `Canon.StringNet.pairsTerm_sum_smul`: linearity;
* `Canon.StringNet.bundleVector_comp_padEnds`: a coupon of a composite;
* `Canon.StringNet.pairsTerm_turn`: the loop.
-/

open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon.StringNet

universe w v u t r

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type t} {F : κ → C}

/-- A morphism applied to the far bundle of a coupon composes with its morphism. -/
theorem bundleVector_comp_padEnds (r t t' : List (TangleEnd κ))
    (f : endsObject F (TuraevViro.reverseEnds r) ⟶ endsObject F t)
    (g : endsObject F t ⟶ endsObject F t') :
    HEq ((bundleVector F r t f : 𝟙_ C ⟶ endsObject F ([] ++ (t ++ r))) ≫ padEnds F [] r g)
      (bundleVector F r t' (f ≫ g)) := by
  refine HEq.trans ?_ (heq_of_eq (?_ : bundleVector F r t f ≫ padRight F g r = _))
  · exact heq_comp rfl rfl rfl HEq.rfl (heq_of_eq (padEnds_nil_left F r g))
  · simp [bundleVector, padRight]

/-- A coupon of an identity between two single ends is a turn. -/
theorem bundleVector_single (a b : TangleEnd κ)
    (h : endsObject F (TuraevViro.reverseEnds [b]) = endsObject F [a])
    (hab : renameEnd F b = (renameEnd F a).flip) :
    HEq (bundleVector F [b] [a] (eqToHom h)) (cupEnd id (renameEnd F a)) := by
  obtain ⟨e, β⟩ := a
  obtain ⟨e', β'⟩ := b
  simp only [renameEnd, TangleEnd.flip, Prod.mk.injEq] at hab
  obtain ⟨he, rfl⟩ := hab
  cases β
  · dsimp only [bundleVector, Bool.not_false]
    erw [coevaluation_single_true]
    have key : ∀ {X Y : C} (_ : Y = X) (h' : ((Yᘁ : C) ⊗ 𝟙_ C) = (Xᘁ : C) ⊗ 𝟙_ C),
        HEq ((pivotalCoevaluation Y ⊗≫ 𝟙 (((Yᘁ : C) ⊗ 𝟙_ C) ⊗ (Y ⊗ 𝟙_ C))) ≫
            eqToHom h' ▷ (Y ⊗ 𝟙_ C) ≫ (α_ (Xᘁ : C) (𝟙_ C) (Y ⊗ 𝟙_ C)).hom ≫
              (Xᘁ : C) ◁ (λ_ (Y ⊗ 𝟙_ C)).hom)
          (cupEnd id (X, false)) := by
      rintro X _ rfl h'
      refine heq_of_eq ?_
      simp only [cupEnd, SlicedNet.birthMap, eqToHom_refl, id_eq]
      monoidal
    exact key he h
  · dsimp only [bundleVector, Bool.not_true]
    erw [coevaluation_single_false]
    have key : ∀ {X Y : C} (_ : Y = X) (h' : (Y ⊗ 𝟙_ C) = X ⊗ 𝟙_ C),
        HEq ((η_ Y Yᘁ ⊗≫ 𝟙 ((Y ⊗ 𝟙_ C) ⊗ ((Yᘁ : C) ⊗ 𝟙_ C))) ≫
            eqToHom h' ▷ ((Yᘁ : C) ⊗ 𝟙_ C) ≫ (α_ X (𝟙_ C) ((Yᘁ : C) ⊗ 𝟙_ C)).hom ≫
              X ◁ (λ_ ((Yᘁ : C) ⊗ 𝟙_ C)).hom)
          (cupEnd id (X, true)) := by
      rintro X _ rfl h'
      refine heq_of_eq ?_
      simp only [cupEnd, SlicedNet.birthMap, eqToHom_refl, id_eq]
      monoidal
    exact key he h

variable [Preadditive C] [MonoidalPreadditive C] {k : Type w} [Field k] [Linear k C]
  [MonoidalLinear k C]

/-- Coupons are linear in their morphism. -/
theorem bundleVector_sum_smul {ν : Type r} [Fintype ν] (rs t : List (TangleEnd κ)) (a : ν → k)
    (f : ν → (endsObject F (TuraevViro.reverseEnds rs) ⟶ endsObject F t)) :
    bundleVector F rs t (∑ i, a i • f i) = ∑ i, a i • bundleVector F rs t (f i) := by
  classical
  let := TuraevViro.endsPairing F rs
  simp [bundleVector, Preadditive.sum_comp, Preadditive.comp_sum,
    sum_whiskerRight]

variable [IsFiniteSemisimpleSpherical k C]

/-- The sum is linear in the vector of a first further block. -/
theorem pairsTerm_sum_smul {Q : List (SidePair F)} (x : List (TangleEnd κ)) (M : List (Block F))
    (hn : (pairsWords Q ++ x :: M.map Block.word).flatten.Nodup) {ν : Type r} [Fintype ν]
    (a : ν → k) (χ : ν → (𝟙_ C ⟶ endsObject F x)) :
    pairsTerm k Q (⟨x, ∑ i, a i • χ i⟩ :: M) = ∑ i, a i * pairsTerm k Q (⟨x, χ i⟩ :: M) := by
  let L : (𝟙_ C ⟶ endsObject F x) →ₗ[k] k :=
    { toFun := fun χ => pairsTerm k Q (⟨x, χ⟩ :: M)
      map_add' := fun χ χ' => by
        simpa using pairsTerm_linear_comb (k := k) [] M x (by simpa using hn) 1 1 χ χ'
      map_smul' := fun c χ => by
        simpa using pairsTerm_linear_comb (k := k) [] M x (by simpa using hn) c 0 χ χ }
  show L (∑ i, a i • χ i) = ∑ i, a i * L (χ i)
  simp

/-- A loop beside the pairs multiplies by the dimension of its colour. -/
theorem pairsTerm_turn {Q : List (SidePair F)} {R : List (Block F)} (a : TangleEnd κ)
    (τ : 𝟙_ C ⟶ endsObject F [a, a.flip]) (hτ : HEq τ (cupEnd id (renameEnd F a)))
    (hc : Contracts F (pairsWords Q ++ R.map Block.word))
    (hn : (pairsWords Q ++ [a, a.flip] :: R.map Block.word).flatten.Nodup) :
    pairsTerm k Q (⟨[a, a.flip], τ⟩ :: R) = qdim k (F a.1) * pairsTerm k Q R := by
  obtain rfl : τ = cupEnd F a := eq_of_heq (hτ.trans (cupEnd_colour a))
  refine (pairsTerm_congr_sum (ν := Unit) (a := fun _ => qdim k (F a.1)) (R' := fun _ => R)
    fun A hA => ?_).trans (by simp)
  simp only [Finset.univ_unique, Finset.sum_singleton]
  have hS : ((A ++ R).map Block.word).Perm (pairsWords Q ++ R.map Block.word) := by
    simpa using hA.append_right (R.map Block.word)
  obtain ⟨z, hz⟩ := hc.exists_evaluates k hS
  have hn' : (Block.darts (A ++ ⟨[a, a.flip], cupEnd F a⟩ :: R)).Nodup :=
    (darts_perm_of_map_word (by
      simpa using hA.append_right ([a, a.flip] :: R.map Block.word))).nodup_iff.2 hn
  have h := Block.Evaluates.similar (.of_perm (List.perm_middle (l₁ := A) (l₂ := R)))
    ((Block.evaluates_turn (F := F) k a).append hz)
  rw [Block.scalarValue_eq k hn' h, Block.scalarValue_eq k (hc.nodup_darts hS) hz]
  rw [End.mul_def, Linear.comp_smul, Category.comp_id]
  exact endScalar_smul _ _

end Canon.StringNet
