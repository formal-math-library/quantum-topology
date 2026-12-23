import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
import Canon.Other.Proofs.Lemmas.Category.NegligibleQuotient.Functor
import Canon.Other.Proofs.Lemmas.Category.NegligibleQuotient.RibbonSpherical
import Canon.Other.Proofs.Lemmas.Category.Splitting.Dual
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuotientTwist
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.SlideDiagram
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.AlcoveSimples
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.ClosureEvaluation

/-!
# The slide of a coloured closed braid at the root of a level

At the root of a level the coloured numbers of a closed braid, with colours in the fundamental
alcove, keep their sum over one colour, weighted by its quantum dimension, when another component
is slid over that one in the form of a cable.

## Main results

* `Canon.CartanDatum.IsNormalisedSimple.sum_weightedCharacterSum_mul_slide`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

open BraidGroup BraidWord CableFormula SlicedTangle LusztigSpecialisation BraidLine

namespace LusztigSpecialisation

universe u w

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type w} [Field k] [CharZero k]
  {ζ s : kˣ} {word : List I}
  {P : ObjectProperty (FinDimModule k (LusztigSpecialisation D ζ))} [P.IsMonoidal]
  [BraidedCategory P.FullSubcategory] [IsClosedUnderRightDuals P]

attribute [local instance] DualClosed.rightRigidCategory

/-- A coloured number is the evaluation of a closed diagram in the quotient by negligible
morphisms, with dual colours. -/
theorem IsColouredInvariant.eq_endScalar_closeUp_quotient (hD : D.IsFiniteType)
    [RibbonCategory P.FullSubcategory] [HasScalarEnd_o k (𝟙_ P.FullSubcategory)]
    [MonoidalPreadditive P.FullSubcategory] [MonoidalLinear k P.FullSubcategory]
    [HasScalarEnd_o k (𝟙_ (NegligibleQuotient P.FullSubcategory))]
    (hβ : ∀ A B : P.FullSubcategory,
      IsRMatrixCommutor D ζ s word A.obj B.obj (β_ A B).hom.hom.hom.hom.hom)
    (hθ : ∀ A : P.FullSubcategory,
      IsInverseRibbonAction D ζ s word A.obj (RibbonCategory.twist A).hom.hom.hom.hom.hom)
    {n : ℕ} {J : Type*} {w : BraidWord (n + 1)} {f : Fin (n + 1) → J}
    {X : J → P.FullSubcategory} {x : k}
    (h : topColours (f ∘ Fin.rev) (w.map (Prod.map Fin.rev id) : BraidWord (n + 1)) = f ∘ Fin.rev)
    (hx : IsColouredInvariant D ζ s (fun j => (X j).obj) (ofWord w) f x) :
    x = endScalar k (X := 𝟙_ (NegligibleQuotient P.FullSubcategory))
      ((closeUp (cutClosure (Coupon := NoCoupon J) (f ∘ Fin.rev)
        (w.map (Prod.map Fin.rev id)) h)).eval
          (fun j => (NegligibleQuotient.functor P.FullSubcategory).obj ((X j)ᘁ))
          (noCouponMap fun j => (NegligibleQuotient.functor P.FullSubcategory).obj ((X j)ᘁ))) := by
  have := NegligibleQuotient.functor_linear (T := P.FullSubcategory) k
  rw [hx.eq_endScalar_closeUp hD hβ hθ h, eval_closeUp_cutClosure_ofFn,
    eval_closeUp_cutClosure_ofFn]
  exact (endScalar_catTrace_act_map NegligibleQuotient.isRibbonFunctor_functor
    (fun j => ((X j)ᘁ)) ((top_ofFn_natLetters _ _).trans (congrArg List.ofFn h))).symm

end LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {ℓ : ℕ}

/-- **The slide at the root of a level, on coloured numbers.** A component `i` is slid over a
component `j` at a crossing of a closed braid. The colours at `j` are weighted by their quantum
dimensions, the other colours by any function that does not see `j`. -/
theorem CartanDatum.IsNormalisedSimple.sum_weightedCharacterSum_mul_slide
    (hD : D.IsNormalisedSimple)
    (hℓd : D.lacingNumber ∣ ℓ) (hℓ : D.lacingNumber * D.dualCoxeterNumber ≤ ℓ) {ζ q : ℂˣ}
    (hζ : ζ = D.levelRoot ℓ ^ D.weightDenominator) (hq : q = D.levelRoot ℓ)
    [Fintype {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}]
    {m n N : ℕ} (f : Fin (n + 1) → Fin m) (u w : BraidWord (n + 1)) (e : Fin (n + 1 - 1))
    {i j : Fin m} (hij : i ≠ j)
    (W : (Fin m → {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}) → ℂ)
    (hW : ∀ ψ t, W (Function.update ψ j t) = W ψ)
    (h : topColours (f ∘ Fin.rev) ((u ++ (e, true) :: w : BraidWord (n + 1)).map
      (Prod.map Fin.rev _root_.id)) = f ∘ Fin.rev)
    (hcyc : ∀ p q, f p = j → f q = j →
      (toPerm (ofWord (u ++ (e, true) :: w : BraidWord (n + 1)))).SameCycle p q)
    (hl : f (toPerm (ofWord u) (left e)) = j) (hr : f (toPerm (ofWord u) (right e)) = i)
    (s : Fin (n + 1) → ℕ) (hs : ∀ p, s p = if f p = j then 2 else 1) (hN : ∑ p, s p = N + 1)
    {d : ℕ} (hd : d = 0 ∨ d = 1) (g : Fin (N + 1) → Fin m)
    (hg : ∀ (P : Fin (N + 1)) p a, a < s p → (P : ℕ) = blockStart s p + a →
      g P = if f p = j ∧ a + d = 1 then i else f p)
    (x y : (Fin m → {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}) → ℂ)
    (hx : ∀ ψ, IsColouredInvariant D ζ
      q
      (fun l => WeylModule D ζ (ψ l).1)
      (ofWord (u ++ (e, true) :: w : BraidWord (n + 1))) f (x ψ))
    (hy : ∀ ψ, IsColouredInvariant D ζ
      q
      (fun l => WeylModule D ζ (ψ l).1)
      (ofWord (toWord (N + 1) (blockLetters u s ++
        ((blockGrid (s ∘ toPerm (ofWord u)) (e, true)).eraseIdx d ++
          blockLetters w (s ∘ toPerm (ofWord u) ∘ Equiv.swap (left e) (right e)))))) g (y ψ)) :
    ∑ ψ, weightedCharacterSum D ζ (WeylModule D ζ (ψ j).1) q D.weylVector * W ψ * x ψ =
      ∑ ψ, weightedCharacterSum D ζ (WeylModule D ζ (ψ j).1) q D.weylVector * W ψ *
        ((q ^ weylTwistExponent D (ψ i).1 : ℂˣ) : ℂ) * y ψ := by
  classical
  have hfin := hD.1.1
  have hℓ0 : ℓ ≠ 0 :=
    (lt_of_lt_of_le (Nat.mul_pos hfin.lacingNumber_mem.1 (Nat.succ_pos _)) hℓ).ne'
  subst hζ hq
  obtain ⟨word, hword⟩ := hfin.exists_isLongestWord
  obtain ⟨_, _, _, _, hβ', hθ'⟩ := exists_ribbonCategory_forall_word
    (ζ := D.levelRoot ℓ ^ D.weightDenominator) (s := D.levelRoot ℓ) hfin rfl
  have hβ := hβ' word hword
  have hθ := hθ' word hword
  set ζ := D.levelRoot ℓ ^ D.weightDenominator
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  have hA := fun a : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} =>
    isSimpleModule_weylModule_levelRoot hD hℓ0 a.2
  let T : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} →
      (tiltingModules D ζ).FullSubcategory := fun a =>
    ⟨weylModuleObject D ζ hfin a.1, isTypeOne_weylModule D ζ a.1, (hA a).2.1⟩
  have hs' := isSplittingFamily_levelRoot hD hℓd hℓ hword hβ hθ T fun a => (hA a).2
  have hsph : IsAdditiveSpherical ℂ (tiltingModules D ζ).FullSubcategory := by
    rw [show (RibbonCategory.pivotalCategory :
        PivotalCategory (tiltingModules D ζ).FullSubcategory) = _ from
      pivotalCategory_eq_of_isInverseRibbonAction hfin hword rfl hβ hθ]
    exact tiltingModules_isAdditiveSpherical (k := ℂ) (ζ := ζ) hfin
  have : HasScalarEnd_o ℂ (𝟙_ (tiltingModules D ζ).FullSubcategory) := ⟨hsph.unit_bijective⟩
  let Q := NegligibleQuotient (tiltingModules D ζ).FullSubcategory
  let : PivotalCategory Q := RibbonCategory.pivotalCategory
  have hQ : IsFiniteSemisimpleSpherical ℂ Q :=
    NegligibleQuotient.isFiniteSemisimpleSpherical_of_isSplittingFamily hs'
  let F := NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory
  let J : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} → Q := fun a => F.obj ((T a)ᘁ)
  have hJ : IsCompleteSimpleFamily ℂ J :=
    (hs'.rightDual fun a => PivotalCategory.pivotalIso (F.obj (T a))).isCompleteSimpleFamily ℂ
  set ρ := D.weylVector
  let θ : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} → ℂ := fun a =>
    ((D.levelRoot ℓ ^ weylTwistExponent D a.1 : ℂˣ) : ℂ)
  have hJθ : ∀ a, (RibbonCategory.twist (J a)).hom = θ a • 𝟙 (J a) := fun a => by
    obtain ⟨v, hv, hgen, htop⟩ := exists_generator_of_equiv_weylModule hfin
      (LinearEquiv.refl (LusztigSpecialisation D ζ) (WeylModule D ζ a.1))
    have hmax : IsMaximalWeight D ζ (T a).obj fun i => (a.1 i : ℤ) :=
      ⟨(hA a).2.2.2.2.1, htop⟩
    have ht := twist_quotient_eq_smul hfin (hθ (T a)) hmax v hv
      (eq_top_iff.2 fun z _ => Submodule.mem_span_singleton.2 (hgen z))
    rw [← zpow_weylTwistExponent hfin rfl] at ht
    show (RibbonCategory.twist ((F.obj (T a))ᘁ)).hom = _
    rw [RibbonCategory.twist_rightDual, ht, rightAdjointMate_smul, rightAdjointMate_id]
    rfl
  have hdim : ∀ a, qdim ℂ (J a) =
      weightedCharacterSum D ζ (WeylModule D ζ a.1) (D.levelRoot ℓ) ρ := fun a => by
    show qdim ℂ ((F.obj (T a))ᘁ) = _
    rw [qdim, catDim_rightDual_eq, ← qdim, NegligibleQuotient.qdim_functor_obj]
    exact qdim_eq_weightedCharacterSum (tiltingModules D ζ) hfin (hβ _ _) (hθ _)
  obtain ⟨h', key⟩ := BraidLine.sum_qdim_mul_eval_slide hJ hJθ f u w e hij W hW h hcyc hl hr s hs
    hN hd g hg
  have hX : ∀ ψ, x ψ = _ := fun ψ =>
    (hx ψ).eq_endScalar_closeUp_quotient (X := fun l => T (ψ l)) hfin hβ hθ h
  have hY : ∀ ψ, y ψ = _ := fun ψ =>
    (hy ψ).eq_endScalar_closeUp_quotient (X := fun l => T (ψ l)) hfin hβ hθ h'
  simp only [hX, hY, ← hdim]
  exact key

end Canon

end
