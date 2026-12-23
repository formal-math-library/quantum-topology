import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
import Canon.Other.Proofs.Lemmas.Category.NegligibleQuotient.RibbonSpherical
import Canon.Other.Proofs.Lemmas.Category.Splitting.Dual
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedExistence
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedReversal
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.AlcoveSimples
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.AlcoveValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.ClosureEvaluation

/-!
# Reversed components at the root of a level

At the root of a level the duals of the alcove colours are alcove colours, with the same quantum
dimensions. Reversing components of a link gives its numbers with the duals on these components.

## Main results

* `Canon.CartanDatum.IsNormalisedSimple.exists_alcoveDuality`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

open BraidGroup SlicedTangle LusztigSpecialisation

/-- A diagram with chosen strands reversed and then all strands evaluates as the diagram with all
strands reversed, for colours dual at the chosen strands. -/
private theorem eval_redirect_all_redirect {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] {n : ℕ}
    (d : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] []) (G G' : Fin n → C) (r : Fin n → Bool)
    (e : ∀ l, ((G l)ᘁ : C) ≅ bif r l then (((G' l)ᘁ)ᘁ : C) else (G' l)ᘁ) :
    (d.redirect _root_.id fun _ => true).eval G (noCouponMap G) =
      ((d.redirect _root_.id r).redirect _root_.id fun _ => true).eval G' (noCouponMap G') := by
  rw [eval_redirect_of_iso _root_.id (fun _ => true) (F := fun l => ((G l)ᘁ : C))
      (fun _ => Iso.refl _) d,
    eval_redirect_of_iso _root_.id (fun _ => true) (F := fun l => ((G' l)ᘁ : C))
      (fun _ => Iso.refl _) (d.redirect _root_.id r),
    eval_redirect_of_iso _root_.id r e d]

variable {I : Type} [Fintype I] {D : CartanDatum I} {ℓ : ℕ}

/-- **Reversing components at the root of a level.** A permutation of the fundamental alcove keeps
the quantum dimensions, and reversing components of a link moves their colours by it. -/
theorem CartanDatum.IsNormalisedSimple.exists_alcoveDuality (hD : D.IsNormalisedSimple)
    (hℓd : D.lacingNumber ∣ ℓ) (hℓ : D.lacingNumber * D.dualCoxeterNumber ≤ ℓ)
    [Fintype {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}] :
    ∃ σ : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} ≃
        {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ},
      (∀ a, D.levelCharacter ℓ (σ a).1 0 = D.levelCharacter ℓ a.1 0) ∧
      ∀ (F : SpatialFramedLink) (r : Fin F.numComponents → Bool)
        (h : Fin F.numComponents → {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ})
        (x : ℂ), D.IsLinkColourValue (D.kirbyLevelRoot ℓ) (F.reverseComponents r)
          (fun k => Finsupp.single (h k).1 1) x →
        D.IsLinkColourValue (D.kirbyLevelRoot ℓ) F
          (fun k => Finsupp.single (if r k then σ (h k) else h k).1 1) x := by
  classical
  have hfin := hD.1.1
  have hℓ0 : ℓ ≠ 0 :=
    (lt_of_lt_of_le (Nat.mul_pos hfin.lacingNumber_mem.1 (Nat.succ_pos _)) hℓ).ne'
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
  choose σ hσ using hs'.exists_rightDual_iso
  have hσσ : ∀ a, σ (σ a) = a := fun a => hs'.eq_of_iso <| (hσ (σ a)).some.symm ≪≫
    rightDualMapIso (hσ a).some ≪≫ (PivotalCategory.pivotalIso (F.obj (T a))).symm
  have hdim : ∀ a, weightedCharacterSum D ζ (WeylModule D ζ a.1) (D.levelRoot ℓ) D.weylVector =
      qdim ℂ (F.obj (T a)) := fun a =>
    ((NegligibleQuotient.qdim_functor_obj (k := ℂ) (T a)).trans
      (qdim_eq_weightedCharacterSum (tiltingModules D ζ) hfin (hβ _ _) (hθ (T a)))).symm
  have key : ∀ (b : Bool) a, (F.obj (T a))ᘁ ≅
      bif b then (((F.obj (T (bif b then σ a else a)))ᘁ)ᘁ : Q)
        else (F.obj (T (bif b then σ a else a)))ᘁ := fun b a =>
    match b with
    | false => Iso.refl _
    | true => (hσ a).some ≪≫ PivotalCategory.pivotalIso _
  have hqd : ∀ a,
      weightedCharacterSum D ζ (WeylModule D ζ (σ a).1) (D.levelRoot ℓ) D.weylVector =
      weightedCharacterSum D ζ (WeylModule D ζ a.1) (D.levelRoot ℓ) D.weylVector := fun a => by
    rw [hdim, hdim, qdim, qdim, ← catDim_congr (hσ a).some, catDim_rightDual_eq]
  have hζ' := hfin.quantumParameter_kirbyLevelRoot ℓ
  have hq' := hfin.rMatrixRoot_kirbyLevelRoot ℓ
  refine ⟨Function.Involutive.toPerm σ hσσ, fun a => ?_, fun L r h₀ x hx => ?_⟩
  · have h0 : (fun i => ((0 : I → ℕ) i : ℤ)) + D.weylVector = D.weylVector := by
      ext i
      simp
    have step : ∀ z w : ℂˣ, z = ζ → w = D.levelRoot ℓ →
        weightedCharacterSum D z (WeylModule D z (σ a).1) w D.weylVector =
          weightedCharacterSum D z (WeylModule D z a.1) w D.weylVector := by
      rintro _ _ rfl rfl
      exact hqd a
    rw [CartanDatum.levelCharacter, CartanDatum.levelCharacter, h0]
    exact step _ _ hζ' hq'
  set h : Fin L.numComponents → {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} :=
    fun k => if r k then σ (h₀ k) else h₀ k
  obtain ⟨y, hy₀⟩ := exists_isLinkColourValue hfin (D.kirbyLevelRoot ℓ) L
    fun k => Finsupp.single (h k).1 1
  suffices e : y = x from e ▸ hy₀
  obtain ⟨n, β, f, hl⟩ := BraidGroup.exists_isLabelledClosure L
  obtain ⟨m, γ, f', hl'⟩ := BraidGroup.exists_isLabelledClosure (L.reverseComponents r)
  have hx' := hy₀.isColouredInvariant_of_single hl
  have hy' := hx.isColouredInvariant_of_single hl'
  have he : h₀ = fun l => bif r l then σ (h l) else h l := funext fun l => by
    cases hr : r l <;> simp [h, hr, hσσ]
  rw [hζ', hq'] at hx' hy'
  rw [he] at hy'
  clear he hy₀ hx
  rename' hx' => hx, hy' => hy
  obtain _ | n := n
  · -- a link without components
    have : IsEmpty (Fin L.numComponents) := ⟨fun l => (hl.surjective l).choose.elim0⟩
    obtain _ | m := m
    · obtain rfl : β = γ := by
        obtain ⟨u, rfl⟩ := ofWord_surjective β
        obtain ⟨v, rfl⟩ := ofWord_surjective γ
        rcases u with _ | ⟨l, _⟩ <;> rcases v with _ | ⟨l', _⟩ <;>
          first
          | rfl
          | exact l.1.elim0
          | exact l'.1.elim0
      obtain rfl : f = f' := funext fun p => p.elim0
      obtain rfl : r = fun _ => false := funext isEmptyElim
      exact hx.unique hfin hy
    · exact isEmptyElim (show Fin L.numComponents from f' 0)
  obtain _ | m := m
  · exact (hl'.surjective (f 0)).choose.elim0
  obtain ⟨d, hd⟩ := L.exists_isNumberedDiagram
  rw [hx.eq_endScalar_eval_quotient hfin hβ hθ hl (fun l => T (h l))
      (fun l => LinearEquiv.refl _ (WeylModule D ζ (h l).1)) (hd.redirect fun _ => true),
    hy.eq_endScalar_eval_quotient hfin hβ hθ hl' (fun l => T (bif r l then σ (h l) else h l))
      (fun l => LinearEquiv.refl _ (WeylModule D ζ (bif r l then σ (h l) else h l).1))
      ((hd.redirect r).redirect fun _ => true)]
  refine congrArg (endScalar ℂ) (eval_redirect_all_redirect d _ _ r fun l => ?_)
  exact key (r l) (h l)

end Canon

end
