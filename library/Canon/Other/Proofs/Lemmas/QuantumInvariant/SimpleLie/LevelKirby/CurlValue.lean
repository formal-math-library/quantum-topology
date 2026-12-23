import Canon.Other.Proofs.Lemmas.Category.Modular.BraidingTrace
import Canon.Other.Proofs.Lemmas.Category.Modular.GaussSum
import Canon.Other.Proofs.Lemmas.Category.Ribbon.SlideKink
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelModularity
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuotientMultiplicity
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.AlcoveExpansion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.WordSlide

/-!
# The values of the unknots framed `±1` at the root of a level

The closure of one letter on two strands in the colour `h` of the alcove has the twist to the
exponent times the dimension, so in the colour `Ω_g` the two closures have non-zero constants
times the Gauss sums of the modular quotient of tilting modules.

## Main results

* `Canon.CartanDatum.IsNormalisedSimple.exists_curlValue_ne_zero`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon

namespace BraidLine

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [HasScalarEnd_o k (𝟙_ C)]

/-- One letter closed up on two strands of one colour has the twist to the exponent times the
dimension. -/
theorem endScalar_catTrace_act_letter {α : Type*} (f : α → C) (a : α) [HasScalarEnd_o k (f a)]
    (o : Bool) :
    endScalar k (X := 𝟙_ C) (catTrace (act f [a, a] [(0, o)] ≫
        eqToHom (congrArg (tensorList f) (show top [a, a] [(0, o)] = [a, a] from rfl)))) =
      (if o then twistScalar k (f a) else (twistScalar k (f a))⁻¹) * qdim k (f a) := by
  have e : act f [a, a] [(0, o)] ≫
      eqToHom (congrArg (tensorList f) (show top [a, a] [(0, o)] = [a, a] from rfl)) =
      (whiskerLeftIso (f a) (ρ_ (f a))).hom ≫ overUnder (f a) (f a) o ≫
        (whiskerLeftIso (f a) (ρ_ (f a))).inv := by
    show (((α_ _ _ _).inv ≫ overUnder (f a) (f a) o ▷ 𝟙_ C ≫ (α_ _ _ _).hom) ≫ 𝟙 _) ≫ 𝟙 _ = _
    rw [Category.comp_id, Category.comp_id, whiskerLeftIso_hom, whiskerLeftIso_inv]
    monoidal
  rw [e]
  have key : ∀ {A B : C} (i : A ≅ B) (g : B ⟶ B), catTrace (i.hom ≫ g ≫ i.inv) = catTrace g :=
    fun i g => by rw [catTrace_comp_comm, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine (congrArg (fun g : 𝟙_ C ⟶ 𝟙_ C => endScalar k g) (key _ _)).trans ?_
  cases o
  · show endScalar k (catTrace (β_ (f a) (f a)).inv) = _
    have h1 : endScalar k (RibbonCategory.twist (f a)).inv = (twistScalar k (f a))⁻¹ :=
      eq_inv_of_mul_eq_one_left (by
        rw [twistScalar, ← endScalar_comp, Iso.inv_hom_id, endScalar_id])
    rw [catTrace_tensor_eq, rightPartialTrace_braiding_inv]
    conv_lhs => rw [← endScalar_smul_id (k := k) (RibbonCategory.twist (f a)).inv, catTrace_smul,
      endScalar_smul, catTrace_id, h1]
    rfl
  · exact endScalar_catTrace_braiding (k := k) (f a)

end BraidLine

section GaussSum

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Finite (SimpleClass C)]

/-- The twisted squares of the dimensions of a splitting family do not add up to zero when the
S-matrix is invertible. -/
theorem IsSplittingFamily.sum_twist_mul_qdim_sq_ne_zero (hS : IsUnit (sMatrix k C)) {ι : Type*}
    [Fintype ι] {J : ι → C} (hJ : IsSplittingFamily k J) [∀ i, HasScalarEnd_o k (J i)] (o : Bool) :
    ∑ i, (if o then twistScalar k (J i) else (twistScalar k (J i))⁻¹) * qdim k (J i) ^ 2 ≠ 0 := by
  classical
  have := fun i => hJ.simple i
  have : Fintype (SimpleClass C) := Fintype.ofFinite _
  have h : ∀ g : k → k, ∑ i, g (twistScalar k (J i)) * qdim k (J i) ^ 2 =
      ∑ s : SimpleClass C, g (twistScalar k s.rep) * qdim k s.rep ^ 2 := fun g =>
    Fintype.sum_bijective _ hJ.bijective_simpleClass_mk _ _ fun i => by
      obtain ⟨e⟩ := SimpleClass.rep_mk (J i)
      rw [twistScalar_congr e, qdim_congr (k := k) e]
  cases o
  · simp only [Bool.false_eq_true, if_false]
    rw [h (·⁻¹)]
    convert gaussSumInv_ne_zero hS using 1
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  · simp only [if_true]
    rw [h fun x => x]
    convert gaussSum_ne_zero hS using 1
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl

end GaussSum

open BraidGroup SlicedTangle BraidWord BraidLine CableFormula LusztigSpecialisation

namespace CartanDatum

variable {I : Type} [Fintype I] {D : CartanDatum I} {ℓ : ℕ}

/-- In the colours of the alcove, weighted by their dimensions, the values of the closure of one
letter on two strands do not add up to zero. -/
theorem IsNormalisedSimple.sum_weightedCharacterSum_mul_letter_ne_zero
    (hD : D.IsNormalisedSimple) (hℓd : D.lacingNumber ∣ ℓ)
    (hℓ : D.lacingNumber * D.dualCoxeterNumber ≤ ℓ) {ζ q : ℂˣ}
    (hζ : ζ = D.levelRoot ℓ ^ D.weightDenominator) (hq : q = D.levelRoot ℓ)
    [Fintype {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}] (o : Bool)
    {y : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} → ℂ}
    (hy : ∀ a : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ},
      IsColouredInvariant D ζ q (fun _ : Unit => WeylModule D ζ a.1)
        (ofWord ([(0, o)] : BraidWord 2)) (fun _ => ()) (y a)) :
    ∑ a, weightedCharacterSum D ζ (WeylModule D ζ a.1) q D.weylVector * y a ≠ 0 := by
  classical
  have hfin := hD.1.1
  obtain ⟨κ, rfl⟩ := hℓd
  have hκ : D.dualCoxeterNumber ≤ κ := Nat.le_of_mul_le_mul_left hℓ hfin.lacingNumber_mem.1
  have hℓ0 : D.lacingNumber * κ ≠ 0 :=
    (lt_of_lt_of_le (Nat.mul_pos hfin.lacingNumber_mem.1 (Nat.succ_pos _)) hℓ).ne'
  subst hζ hq
  obtain ⟨word, hword⟩ := hfin.exists_isLongestWord
  obtain ⟨_, _, _, _, hβ', hθ'⟩ := exists_ribbonCategory_forall_word
    (ζ := D.levelRoot (D.lacingNumber * κ) ^ D.weightDenominator)
    (s := D.levelRoot (D.lacingNumber * κ)) hfin rfl
  have hβ := hβ' word hword
  have hθ := hθ' word hword
  set ζ := D.levelRoot (D.lacingNumber * κ) ^ D.weightDenominator
  let := DualClosed.rightRigidCategory (tiltingModules D ζ)
  obtain ⟨_, _, _, _, _, L, hmod, _⟩ :=
    exists_isModularCategory_levelQuotient hD hκ rfl rfl hword hβ hθ
  let : Abelian (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) := {}
  let : RigidCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) := { L with }
  have hA := fun a : {n : I → ℕ // (fun i => (n i : ℤ)) ∈
      D.fundamentalAlcove (D.lacingNumber * κ)} =>
    isSimpleModule_weylModule_levelRoot hD hℓ0 a.2
  let T : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove (D.lacingNumber * κ)} →
      (tiltingModules D ζ).FullSubcategory := fun a =>
    ⟨weylModuleObject D ζ hfin a.1, isTypeOne_weylModule D ζ a.1, (hA a).2.1⟩
  have hs' := isSplittingFamily_levelRoot hD (Dvd.intro κ rfl) hℓ hword hβ hθ T fun a => (hA a).2
  have hsph : IsAdditiveSpherical ℂ (tiltingModules D ζ).FullSubcategory := by
    rw [show (RibbonCategory.pivotalCategory :
        PivotalCategory (tiltingModules D ζ).FullSubcategory) = _ from
      pivotalCategory_eq_of_isInverseRibbonAction hfin hword rfl hβ hθ]
    exact tiltingModules_isAdditiveSpherical (k := ℂ) (ζ := ζ) hfin
  have : HasScalarEnd_o ℂ (𝟙_ (tiltingModules D ζ).FullSubcategory) := ⟨hsph.unit_bijective⟩
  let : PivotalCategory (NegligibleQuotient (tiltingModules D ζ).FullSubcategory) :=
    RibbonCategory.pivotalCategory
  let F := NegligibleQuotient.functor (tiltingModules D ζ).FullSubcategory
  let J : {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove (D.lacingNumber * κ)} →
      NegligibleQuotient (tiltingModules D ζ).FullSubcategory := fun a => F.obj ((T a)ᘁ)
  have hJ : IsSplittingFamily ℂ J :=
    hs'.rightDual fun a => PivotalCategory.pivotalIso (F.obj (T a))
  have := fun a => hJ.simple a
  have hdim : ∀ a, qdim ℂ (J a) =
      weightedCharacterSum D ζ (WeylModule D ζ a.1) (D.levelRoot (D.lacingNumber * κ))
        D.weylVector := fun a => by
    show qdim ℂ ((F.obj (T a))ᘁ) = _
    rw [qdim, catDim_rightDual_eq, ← qdim, NegligibleQuotient.qdim_functor_obj]
    exact qdim_eq_weightedCharacterSum (tiltingModules D ζ) hfin (hβ _ _) (hθ _)
  have hval : ∀ a, y a =
      (if o then twistScalar ℂ (J a) else (twistScalar ℂ (J a))⁻¹) * qdim ℂ (J a) := fun a => by
    rw [(hy a).eq_endScalar_closeUp_quotient (X := fun _ : Unit => T a) hfin hβ hθ
        (funext fun p => rfl), eval_closeUp_cutClosure_ofFn]
    exact BraidLine.endScalar_catTrace_act_letter (fun _ : Unit => J a) () o
  refine fun h => hJ.sum_twist_mul_qdim_sq_ne_zero IsModularCategory.isUnit_sMatrix o ?_
  rw [← h]
  exact Finset.sum_congr rfl fun a _ => by rw [hval, ← hdim]; ring

/-- **The unknots framed `±1` in the colour `Ω_g` at the root of a level** have non-zero values. -/
theorem IsNormalisedSimple.exists_curlValue_ne_zero (hD : D.IsNormalisedSimple)
    (hℓd : D.lacingNumber ∣ ℓ) (hℓ : D.lacingNumber * D.dualCoxeterNumber ≤ ℓ) (ε : ℤˣ) :
    ∃ x : ℂ, x ≠ 0 ∧ D.IsColourValue (D.kirbyLevelRoot ℓ) (BraidGroup.σ (n := 2) 0 ^ (ε : ℤ))
      (fun _ => ()) (fun _ : Unit => D.kirbyCandidate (D.kirbyLevelRoot ℓ)) x := by
  classical
  have hfin := hD.1.1
  have : Fintype {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} :=
    (hD.1.finite_natCast_mem_fundamentalAlcove _).fintype
  obtain ⟨o, ho⟩ : ∃ o : Bool,
      BraidGroup.σ (n := 2) 0 ^ (ε : ℤ) = ofWord ([(0, o)] : BraidWord 2) := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact ⟨true, (zpow_one _).trans (mul_one _).symm⟩
    · exact ⟨false, (zpow_neg_one _).trans (mul_one _).symm⟩
  rw [ho]
  set β := ofWord ([(0, o)] : BraidWord 2)
  have hperm : toPerm β = Equiv.swap (0 : Fin 2) 1 := by
    cases o <;> simp [β, Equiv.swap_inv] <;> rfl
  have hex := fun g : Unit → I → ℕ => exists_isColouredInvariant_weylModule (k := ℂ) g hfin
    (hfin.rMatrixRoot_pow (D.kirbyLevelRoot ℓ)) β (fun _ => ()) fun _ => rfl
  choose value hvalue using hex
  have hx : D.IsColourValue (D.kirbyLevelRoot ℓ) β (fun _ => ())
      (fun _ : Unit => D.kirbyCandidate (D.kirbyLevelRoot ℓ)) _ :=
    ⟨⟨fun _ => ⟨0, rfl⟩, fun p q => ⟨fun _ => by
      rw [hperm]
      fin_cases p <;> fin_cases q <;>
        first | exact Equiv.Perm.SameCycle.refl _ _ | exact ⟨1, by simp⟩, fun _ => rfl⟩⟩,
      value, fun g _ => hvalue g, rfl⟩
  refine ⟨_, ?_, hx⟩
  obtain ⟨a, c, hc, ha, hexp⟩ := hD.exists_alcoveExpansion hℓd hℓ
  rw [hexp 2 Unit β _ _ _ (fun h => value fun j => (h j).1) hx fun h => hvalue _]
  have hne := hD.sum_weightedCharacterSum_mul_letter_ne_zero hℓd hℓ
    (hfin.quantumParameter_kirbyLevelRoot ℓ) (hfin.rMatrixRoot_kirbyLevelRoot ℓ) o
    (y := fun n => value fun _ => n.1) fun n => hvalue _
  intro h0
  refine hne ((mul_eq_zero.1 ?_).resolve_left hc)
  rw [Finset.mul_sum, ← h0]
  refine (Fintype.sum_equiv (Equiv.funUnique Unit _) _ _ fun h => ?_).symm
  rw [Fintype.prod_unique, ha, levelCharacter_zero, mul_assoc]
  rfl

end CartanDatum

end Canon

end
