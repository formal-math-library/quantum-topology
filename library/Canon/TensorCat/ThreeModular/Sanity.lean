import Canon.TensorCat.ThreeModular
import Canon.TensorCat.PerfectModular.Sanity
import Canon.Lemmas.TensorCat.VecG.GaussIntegrals
import Canon.Lemmas.TensorCat.VecG.GradedModules
import Canon.Lemmas.TensorCat.VecG.ModularIntegralUnique
import Canon.Lemmas.Hopf.CoendProduct
import Canon.Lemmas.Hopf.DualBraidedIntegral
import Canon.Lemmas.Hopf.ModuleCoend
import Canon.Lemmas.Hopf.NicholsTwoRibbon
import Canon.Lemmas.Hopf.SweedlerIntegral
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Tests for 3-modular categories

* Properties: a 2-modular category with projection an isomorphism and an integral is 3-modular,
  so perfect modular categories with an integral are (`isThreeModular_of_isPerfectModular`); may be checked with any multiplication and counit of the coend
  (`IsThreeModular.forall_mul_counit`); for a nondegenerate pairing the pair `(μ, λ)` is unique
  up to a common sign (`isModularIntegral_unique_up_to_sign`).
* Examples: the toric code, where `μ` is half the sum of the basis and `λ = 1`
  (`isThreeModular_toric`, `isModularIntegral_toric_iff`); graded vector spaces of `ℤ/3` with
  `c(x, y) = ω ^ (x y)`, where `λ = i` differs from `λ⁻¹` (`isThreeModular_cyclicThree`,
  `isModularIntegral_cyclicThree_iff`); super vector spaces with the identity twist, which are
  3-modular and not perfect (`isThreeModular_sVec`).
* Non-examples: graded vector spaces of `ℤ/2` over the field of two elements are 2-modular with
  integral `1`, and no integral of the coend projects to it (`not_isThreeModular_two`); the
  unit of the coend of the toric code is neither an integral nor half of a pair
  (`not_isTwoSidedIntegral_unit_toric`, `not_isModularIntegral_unit_toric`); interchanging `λ`
  with `λ⁻¹` fails for `ℤ/3` (`not_isModularIntegral_cyclicThree_inv`).
* The coend has one counit, the sum of the coordinates (`isCoendCounit_iff`), and a dinatural
  family that is no coend has none (`not_isCoendCounit_evaluations_toric`); its
  two-sided integrals are the multiples of the sum of the basis (`isTwoSidedIntegral_iff`); in
  Sweedler's Hopf algebra one-sided integrals are not two-sided
  (`not_isTwoSidedIntegral_sweedler`).
* For the modules of a finite-dimensional Hopf algebra the counit of the coend is evaluation at `1`
  (`isCoendCounit_modules_iff`) and the two-sided integrals are the left integrals on the algebra
  that are invariant (`isTwoSidedIntegral_modules_iff`); for Nichols' algebra, which is not
  semisimple, one of them is not zero and all have counit zero (`isTwoSidedIntegral_nicholsTwo`).
-/

namespace TensorCat

namespace ThreeModularSanity

open CategoryTheory MonoidalCategory Limits PerfectModularSanity

universe w v₁ v₂ u₁ u₂

/-! ### General properties -/

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Abelian D] {ι : C ⥤ D} [ι.Monoidal]
  {θ : 𝟭 C ≅ 𝟭 C} {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ D} {f : D}
  {π : F ⟶ f} {μ : 𝟙_ D ⟶ f} {l : kˣ}

/-- Property. When the projection is an isomorphism the coend has the integral `π⁻¹ μ`, and the
category is 3-modular. -/
theorem isThreeModular_of_isIso (h : IsModularIntegral k ι θ F i ω π μ l) [IsIso π] :
    IsThreeModular k ι θ F i ω π μ l := by
  obtain ⟨h2, hF, m, mf, ε, εf, N, T, hm, hmf, hε, hεf, hμ, -⟩ := id h
  refine ⟨h, Functor.essImage.ofIso (asIso π).symm h2.2.2.2.1, hF, m, ε, μ ≫ inv π, hm, hε,
    ⟨?_, ?_⟩, by simp⟩
  · rw [← cancel_mono π]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← hmf, MonoidalCategory.tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← whisker_exchange_assoc,
      ← leftUnitor_inv_naturality_assoc, hμ.1, ← hεf, Category.assoc]
  · rw [← cancel_mono π]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [← hmf, MonoidalCategory.tensorHom_def', Category.assoc, ← whiskerLeft_comp_assoc,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id, whisker_exchange_assoc,
      ← rightUnitor_inv_naturality_assoc, hμ.2, ← hεf, Category.assoc]

/-- Property. A perfect modular category with an integral is 3-modular. -/
theorem isThreeModular_of_isPerfectModular (hP : IsPerfectModular k ι θ F i ω π)
    (h : IsModularIntegral k ι θ F i ω π μ l) : IsThreeModular k ι θ F i ω π μ l :=
  have := (isPerfectModular_iff_isIso.1 hP).2
  isThreeModular_of_isIso h

/-- Property. A 3-modular category is 2-modular and its coend comes from the category. -/
theorem IsThreeModular.isTwoModular_and_essImage (h : IsThreeModular k ι θ F i ω π μ l) :
    IsTwoModular k ι θ F i ω π ∧ ι.essImage F :=
  ⟨h.1.1, h.2.1⟩

/-- Choice. (M3) holds with every multiplication and counit of the coend, both being
determined when the morphisms `i_L ⊗ i_M` are jointly epimorphic. -/
theorem IsThreeModular.forall_mul_counit (h : IsThreeModular k ι θ F i ω π μ l)
    (hFF : ∀ ⦃Z : D⦄ (a b : F ⊗ F ⟶ Z),
      (∀ L M : C, (i L ⊗ₘ i M) ≫ a = (i L ⊗ₘ i M) ≫ b) → a = b)
    {hF : IsDualCoend ι F i} {m : F ⊗ F ⟶ F} {ε : F ⟶ 𝟙_ D} (hm : IsDualCoendMul ι hF m)
    (hε : IsCoendCounit ι F i ε) :
    ∃ σ : 𝟙_ D ⟶ F, IsTwoSidedIntegral m ε σ ∧ σ ≫ π = μ := by
  obtain ⟨-, -, hF', m', ε', σ, hm', hε', hσ, hσπ⟩ := h
  have h1 : m' = m := hFF _ _ fun L M => (hm' L M).1.trans (hm L M).1.symm
  have h2 : ε' = ε := hF'.hom_ext fun L => (hε'.2 L).trans (hε.2 L).symm
  exact ⟨σ, h1 ▸ h2 ▸ hσ, hσπ⟩

end General

/-! ### Graded vector spaces -/

section Graded

open VecG groupCohomology

variable {k : Type} [Field k] {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
  {ζ : mulAbelianCocycles₃ G kˣ} {D : Type*} [Category D] [Abelian D] [MonoidalCategory D]
  (Φ : VecG k (mulAbelianCocycles₃.toCocycle ζ) ⥤ D) [Φ.Additive] [Φ.Monoidal]
  (h1 : ∀ a b c, (mulAbelianCocycles₃.toCocycle ζ).1 a b c = 1)

include h1

/-- The counit of the coend of graded vector spaces is the sum of the coordinates, and nothing
else. -/
theorem isCoendCounit_iff
    (ε : Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)) ⟶ 𝟙_ D) :
    IsCoendCounit Φ (Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)))
        (fun L => Φ.map (coendι L)) ε ↔
      ε = Φ.map (coendSum k ζ) ≫ Functor.OplaxMonoidal.η Φ :=
  ⟨fun h => eq_map_coendCounit Φ h1 h, fun h => h ▸ isCoendCounit_map Φ h1⟩

omit [Φ.Additive] in
/-- The two-sided integrals of the coend of graded vector spaces are `c ∑ e_g`. -/
theorem isTwoSidedIntegral_iff [Φ.Full] [Φ.Faithful]
    (σ : 𝟙_ D ⟶ Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ))) :
    IsTwoSidedIntegral (Functor.LaxMonoidal.μ Φ _ _ ≫ Φ.map (coendMul k ζ))
        (Φ.map (coendSum k ζ) ≫ Functor.OplaxMonoidal.η Φ) σ ↔
      ∃ c : k, σ = Functor.LaxMonoidal.ε Φ ≫ Φ.map (coendUniform ζ c) :=
  ⟨exists_eq_map_coendUniform Φ h1, fun ⟨_, h⟩ =>
    h ▸ isTwoSidedIntegral_map Φ (isTwoSidedIntegral_coendUniform ζ h1 _)⟩

omit h1 [Φ.Additive] [Abelian D] in
theorem map_coendUniform_injective [Φ.Faithful] {c c' : k}
    (h : Functor.LaxMonoidal.ε Φ ≫ Φ.map (coendUniform ζ c) =
      Functor.LaxMonoidal.ε Φ ≫ Φ.map (coendUniform ζ c')) : c = c' :=
  congrArg (fun T : 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ⟶
    coendObj k (mulAbelianCocycles₃.toCocycle ζ) => mat T PUnit.unit (1 : G))
    (Φ.map_injective ((cancel_epi _).1 h))

/-- Property. For a nondegenerate pairing the pair `(μ, λ)` is unique up to a common sign. -/
theorem isModularIntegral_unique_up_to_sign [Φ.Full] [Φ.Faithful] (hι : IsCocompletion Φ)
    (hC : IsNoetherianAbelianRibbon k (twist ζ))
    (hnd : ∀ v : G → k, (∀ h, ∑ g : G, v g * (pairingScalar ζ g h : k) = 0) → v = 0)
    {μ μ' : 𝟙_ D ⟶ Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ))} {l l' : kˣ}
    (h : IsModularIntegral k Φ (twist ζ) (Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)))
      (fun L => Φ.map (coendι L)) (imagePairing Φ)
      (Φ.map (𝟙 (coendObj k (mulAbelianCocycles₃.toCocycle ζ)))) μ l)
    (h' : IsModularIntegral k Φ (twist ζ) (Φ.obj (coendObj k (mulAbelianCocycles₃.toCocycle ζ)))
      (fun L => Φ.map (coendι L)) (imagePairing Φ)
      (Φ.map (𝟙 (coendObj k (mulAbelianCocycles₃.toCocycle ζ)))) μ' l') :
    (μ' = μ ∧ l' = l) ∨ (μ' = -μ ∧ l' = -l) := by
  obtain ⟨c, rfl, hp, hm⟩ := (isModularIntegral_nondegenerate_iff Φ h1 hι hC hnd _ _).1 h
  obtain ⟨c', rfl, hp', hm'⟩ := (isModularIntegral_nondegenerate_iff Φ h1 hι hC hnd _ _).1 h'
  have e : ∀ (a : k) (b : G → k), ∑ g, a * b g * (pairingScalar ζ g 1 : k) =
      a * ∑ g, b g * (pairingScalar ζ g 1 : k) := fun a b => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => mul_assoc _ _ _
  have a1 := hp 1
  have a2 := hm 1
  have a3 := hp' 1
  have a4 := hm' 1
  simp only [e, braid_one_right ζ h1, inv_one, Units.val_one, mul_one] at a1 a2 a3 a4
  generalize (∑ g, (ζ.1.2 g g : k) * (pairingScalar ζ g 1 : k)) = A at a1 a3
  generalize (∑ g, (((ζ.1.2 g g)⁻¹ : kˣ) : k) * (pairingScalar ζ g 1 : k)) = B at a2 a4
  have e1 : (c * A) * (c * B) = 1 := by rw [a1, a2, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have e2 : (c' * A) * (c' * B) = 1 := by
    rw [a3, a4, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hAB : A * B ≠ 0 := fun h0 => one_ne_zero (α := k) (by linear_combination -e1 + c * c * h0)
  have hcc : (c' - c) * (c' + c) = 0 :=
    (mul_eq_zero.1 (show (A * B) * ((c' - c) * (c' + c)) = 0 by
      linear_combination e2 - e1)).resolve_left hAB
  have hneg : coendUniform ζ (-c) = -coendUniform ζ c := hom_ext fun u x => by
    rw [mat_neg]
    rfl
  rcases mul_eq_zero.1 hcc with h0 | h0
  · obtain rfl : c' = c := sub_eq_zero.1 h0
    exact .inl ⟨rfl, Units.ext (a3.symm.trans a1)⟩
  · obtain rfl : c' = -c := eq_neg_of_add_eq_zero_left h0
    refine .inr ⟨by rw [hneg, Functor.map_neg, Preadditive.comp_neg], Units.ext ?_⟩
    rw [Units.val_neg, ← a3, ← a1, neg_mul]

end Graded

section Examples

open VecG groupCohomology PerfectModularSanity TwoModularSanity

/-- The pairs `(μ, λ)` of the toric code: half the sum of the basis with `λ = 1`, and minus
this. -/
theorem isModularIntegral_toric_iff
    (μ : 𝟙_ (Rep.{0} ℂ (Multiplicative (ZMod 2 × ZMod 2))) ⟶
      toricRep.obj (coendObj ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)))) (l : ℂˣ) :
    IsModularIntegral ℂ toricRep (twist (toricCocycle ℂ))
        (toricRep.obj (coendObj ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))))
        (fun L => toricRep.map (coendι L)) (imagePairing toricRep)
        (toricRep.map (𝟙 (coendObj ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))))) μ l ↔
      (μ = Functor.LaxMonoidal.ε toricRep ≫ toricRep.map (coendUniform _ (1 / 2)) ∧ l = 1) ∨
        (μ = Functor.LaxMonoidal.ε toricRep ≫ toricRep.map (coendUniform _ (-1 / 2)) ∧ l = -1) := by
  rw [isModularIntegral_nondegenerate_iff toricRep toricCocycle_assoc isCocompletion_toricRep
    (isNoetherianAbelianRibbon_of_isRibbon _ _ (isRibbon_twist _))
    (eq_zero_of_sum_mul_pairingScalar_toricCocycle two_ne_zero)]
  simp only [inv_braid_self_toricCocycle, mul_assoc, ← Finset.mul_sum,
    sum_twist_pairingScalar_toricCocycle]
  constructor
  · rintro ⟨c, rfl, hp, hm⟩
    have a := hp 1
    have b := hm 1
    rw [braid_one_right _ toricCocycle_assoc, Units.val_one, mul_one, mul_one] at a b
    have hll : (l : ℂ) * l = 1 := by
      conv_lhs => arg 2; rw [← a, b]
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rcases mul_self_eq_one_iff.1 hll with hl | hl
    · exact .inl ⟨by rw [show c = 1 / 2 by linear_combination a / 2 + hl / 2],
        Units.ext hl⟩
    · exact .inr ⟨by rw [show c = -1 / 2 by linear_combination a / 2 + hl / 2],
        Units.ext (hl.trans (Units.val_neg 1).symm)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨1 / 2, rfl, fun h => by simp, fun h => by simp⟩
    · exact ⟨-1 / 2, rfl, fun h => by norm_num; ring, fun h => by norm_num; ring⟩

/-- The counit of the coend of the toric code is the sum of the coordinates, and nothing
else. -/
theorem isCoendCounit_toric_iff :
    ∀ ε : toricRep.obj (coendObj ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) ⟶ 𝟙_ _,
      IsCoendCounit toricRep (toricRep.obj (coendObj ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))))
          (fun L => toricRep.map (coendι L)) ε ↔
        ε = toricRep.map (coendSum ℂ (toricCocycle ℂ)) ≫ Functor.OplaxMonoidal.η toricRep :=
  isCoendCounit_iff toricRep toricCocycle_assoc

/-- Example (the toric code). It is 3-modular, with `μ` half the sum of the basis and
`λ = 1`. -/
theorem isThreeModular_toric :
    IsThreeModular ℂ toricRep (twist (toricCocycle ℂ))
      (toricRep.obj (coendObj ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))))
      (fun L => toricRep.map (coendι L)) (imagePairing toricRep)
      (toricRep.map (𝟙 (coendObj ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)))))
      (Functor.LaxMonoidal.ε toricRep ≫ toricRep.map (coendUniform _ (1 / 2))) 1 :=
  isThreeModular_of_isPerfectModular isPerfectModular_toric
    ((isModularIntegral_toric_iff _ _).2 (.inl ⟨rfl, rfl⟩))

/-- Non-example. The unit object with the evaluations has morphisms through which they factor,
and it is not the coend of the toric code, so the identity is not a counit. -/
theorem not_isCoendCounit_evaluations_toric :
    ¬ IsCoendCounit toricRep (𝟙_ _)
      (fun L => toricRep.map (ε_ (ᘁL : VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))) L) ≫
        Functor.OplaxMonoidal.η toricRep)
      (𝟙 _) := by
  rintro ⟨⟨-, hu⟩, -⟩
  obtain ⟨ψ, hψ, -⟩ := hu (fun L => toricRep.map (coendι L)) (isDualCoend_map toricRep).1
  have key : toricRep.map (coendSum ℂ (toricCocycle ℂ)) ≫ Functor.OplaxMonoidal.η toricRep ≫ ψ =
      𝟙 _ := (isDualCoend_map toricRep).hom_ext fun L => by
    rw [Category.comp_id, ← toricRep.map_comp_assoc,
      coendι_comp_coendCounit _ toricCocycle_assoc, ← Category.assoc]
    exact hψ L
  obtain ⟨χ, hχ⟩ := toricRep.map_surjective (Functor.OplaxMonoidal.η toricRep ≫ ψ)
  rw [← hχ, ← toricRep.map_comp, ← toricRep.map_id] at key
  have e := fun g : Multiplicative (ZMod 2 × ZMod 2) => congrArg (fun T => mat T g
    (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))) (toricRep.map_injective key)
  have e1 := e 1
  have ea := e (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))
  refine one_ne_zero (α := ℂ) (Eq.trans (Eq.trans ((mat_id_apply_self _ _).symm.trans ea.symm) ?_)
    (e1.trans (mat_id_apply_ne _ (show (1 : Multiplicative (ZMod 2 × ZMod 2)) ≠
      Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) by decide))))
  exact (mat_comp_apply _ _ _ _).trans ((Finset.sum_congr rfl fun _ _ => rfl).trans
    (mat_comp_apply _ _ _ _).symm)


theorem map_unit_ne_map_coendUniform {c : ℂ} (hc : c ≠ 0) :
    Functor.LaxMonoidal.ε toricRep ≫ toricRep.map (coendBasis ℂ (toricCocycle ℂ) 1) ≠
      Functor.LaxMonoidal.ε toricRep ≫ toricRep.map (coendUniform _ c) := fun h => by
  have h' := congrArg (fun T => mat T PUnit.unit (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2)))
    (toricRep.map_injective ((cancel_epi _).1 h))
  change (if Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) = 1 then (1 : ℂ) else 0) = c at h'
  rw [if_neg (by decide)] at h'
  exact hc h'.symm

/-- Non-example. The unit of the coend of the toric code is not a two-sided integral. -/
theorem not_isTwoSidedIntegral_unit_toric :
    ¬ IsTwoSidedIntegral (Functor.LaxMonoidal.μ toricRep _ _ ≫ toricRep.map (coendMul ℂ _))
      (toricRep.map (coendSum ℂ (toricCocycle ℂ)) ≫ Functor.OplaxMonoidal.η toricRep)
      (Functor.LaxMonoidal.ε toricRep ≫ toricRep.map (coendBasis ℂ (toricCocycle ℂ) 1)) := by
  intro h
  obtain ⟨c, hc⟩ := (isTwoSidedIntegral_iff toricRep toricCocycle_assoc _).1 h
  refine map_unit_ne_map_coendUniform (fun h0 => ?_) hc
  subst h0
  have h' := congrArg (fun T => mat T PUnit.unit (1 : Multiplicative (ZMod 2 × ZMod 2)))
    (toricRep.map_injective ((cancel_epi _).1 hc))
  change (if (1 : Multiplicative (ZMod 2 × ZMod 2)) = 1 then (1 : ℂ) else 0) = 0 at h'
  rw [if_pos rfl] at h'
  exact one_ne_zero h'

/-- Non-example. The unit of the coend of the toric code is not `μ` for any `λ`. -/
theorem not_isModularIntegral_unit_toric (l : ℂˣ) :
    ¬ IsModularIntegral ℂ toricRep (twist (toricCocycle ℂ))
        (toricRep.obj (coendObj ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))))
        (fun L => toricRep.map (coendι L)) (imagePairing toricRep)
        (toricRep.map (𝟙 (coendObj ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)))))
        (Functor.LaxMonoidal.ε toricRep ≫ toricRep.map (coendBasis ℂ (toricCocycle ℂ) 1)) l := by
  intro h
  rcases (isModularIntegral_toric_iff _ _).1 h with ⟨e, -⟩ | ⟨e, -⟩ <;>
    exact map_unit_ne_map_coendUniform (by norm_num) e

/-- The functor of the graded vector spaces of `ℤ/3` to all graded vector spaces. -/
noncomputable abbrev threeFunctor :
    VecG ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex) ⥤
      GradedModules ℂ (Multiplicative (ZMod 3)) :=
  gradedModules

noncomputable instance : threeFunctor.Monoidal := gradedModulesMonoidal cyclicThreeComplex_assoc

/-- The pairs `(μ, λ)` for `ℤ/3`: `λ = i` with a fixed square root of `1/3` as scalar of the
sum of the basis, and minus this. -/
theorem isModularIntegral_cyclicThree_iff
    (μ : 𝟙_ (GradedModules ℂ (Multiplicative (ZMod 3))) ⟶
      threeFunctor.obj (coendObj ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex)))
    (l : ℂˣ) :
    IsModularIntegral ℂ threeFunctor (twist cyclicThreeComplex)
        (threeFunctor.obj (coendObj ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex)))
        (fun L => threeFunctor.map (coendι L)) (imagePairing threeFunctor)
        (threeFunctor.map (𝟙 (coendObj ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex))))
        μ l ↔
      (μ = Functor.LaxMonoidal.ε threeFunctor ≫
          threeFunctor.map (coendUniform _ cyclicThreeScalar) ∧ l = cyclicThreeLambda) ∨
        (μ = Functor.LaxMonoidal.ε threeFunctor ≫
          threeFunctor.map (coendUniform _ (-cyclicThreeScalar)) ∧ l = -cyclicThreeLambda) := by
  rw [isModularIntegral_nondegenerate_iff threeFunctor cyclicThreeComplex_assoc
    (isCocompletion_gradedModules _ cyclicThreeComplex_assoc)
    (isNoetherianAbelianRibbon_of_isRibbon _ _ (isRibbon_twist _))
    eq_zero_of_sum_mul_pairingScalar_cyclicThreeComplex]
  simp only [mul_assoc, ← Finset.mul_sum, sum_twist_pairingScalar_cyclicThreeComplex,
    sum_twist_inv_pairingScalar_cyclicThreeComplex]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  constructor
  · rintro ⟨c, rfl, hp, hm⟩
    have a := hp 1
    have b := hm 1
    rw [braid_one_right _ cyclicThreeComplex_assoc] at a b
    simp only [inv_one, Units.val_one, mul_one] at a b
    have hll : (l : ℂ) * (l⁻¹ : ℂˣ) = 1 := Units.mul_inv l
    rw [← a, ← b] at hll
    have hs := one_add_cubeRootUnit_add_sq
    have h3 : (c - cyclicThreeScalar) * (c + cyclicThreeScalar) = 0 := by
      linear_combination (1 / 3 : ℂ) * hll - cyclicThreeScalar_sq -
        (c * c / 3) * (4 * (cubeRootUnit : ℂ) - 2) * hs
    rcases mul_eq_zero.1 h3 with h0 | h0
    · obtain rfl : c = cyclicThreeScalar := sub_eq_zero.1 h0
      exact .inl ⟨rfl, Units.ext (a.symm.trans cyclicThreeScalar_mul)⟩
    · obtain rfl : c = -cyclicThreeScalar := eq_neg_of_add_eq_zero_left h0
      refine .inr ⟨rfl, Units.ext ?_⟩
      rw [← a, Units.val_neg, neg_mul, cyclicThreeScalar_mul]
      rfl
  · have hli : ((cyclicThreeLambda⁻¹ : ℂˣ) : ℂ) = -Complex.I := by
      rw [Units.val_inv_eq_inv_val]
      exact Complex.inv_I
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨_, rfl, fun h => ?_, fun h => ?_⟩
      · rw [← mul_assoc, cyclicThreeScalar_mul]
        rfl
      · rw [← mul_assoc, cyclicThreeScalar_mul_sq, hli]
    · refine ⟨_, rfl, fun h => ?_, fun h => ?_⟩
      · rw [← mul_assoc, neg_mul, cyclicThreeScalar_mul, Units.val_neg]
        rfl
      · rw [← mul_assoc, neg_mul, cyclicThreeScalar_mul_sq, inv_neg, Units.val_neg, hli]

/-- Example. The graded vector spaces of `ℤ/3` are 3-modular, with `λ = i`. -/
theorem isThreeModular_cyclicThree :
    IsThreeModular ℂ threeFunctor (twist cyclicThreeComplex)
      (threeFunctor.obj (coendObj ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex)))
      (fun L => threeFunctor.map (coendι L)) (imagePairing threeFunctor)
      (threeFunctor.map (𝟙 (coendObj ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex))))
      (Functor.LaxMonoidal.ε threeFunctor ≫
        threeFunctor.map (coendUniform _ cyclicThreeScalar)) cyclicThreeLambda :=
  isThreeModular_of_isIso ((isModularIntegral_cyclicThree_iff _ _).2 (.inl ⟨rfl, rfl⟩))

/-- Non-example. For `ℤ/3` the same `μ` with `λ⁻¹ = -i` in the place of `λ` is no pair. -/
theorem not_isModularIntegral_cyclicThree_inv :
    ¬ IsModularIntegral ℂ threeFunctor (twist cyclicThreeComplex)
        (threeFunctor.obj (coendObj ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex)))
        (fun L => threeFunctor.map (coendι L)) (imagePairing threeFunctor)
        (threeFunctor.map (𝟙 (coendObj ℂ (mulAbelianCocycles₃.toCocycle cyclicThreeComplex))))
        (Functor.LaxMonoidal.ε threeFunctor ≫
          threeFunctor.map (coendUniform _ cyclicThreeScalar)) cyclicThreeLambda⁻¹ := by
  intro h
  rcases (isModularIntegral_cyclicThree_iff _ _).1 h with ⟨-, e⟩ | ⟨e, -⟩
  · have h' := congrArg (fun u : ℂˣ => (u : ℂ) * Complex.I) e
    simp [cyclicThreeLambda, Units.val_inv_eq_inv_val] at h'
    norm_num at h'
  · have h' := map_coendUniform_injective threeFunctor e
    have h2 := cyclicThreeScalar_sq
    rw [show cyclicThreeScalar = 0 by linear_combination h' / 2] at h2
    norm_num at h2

/-- Example (3-modular and not perfect). The super vector spaces with the identity twist are
3-modular, with `μ = λ = ±1` and half the sum of the basis, times `λ`, as integral of the
coend. -/
theorem isThreeModular_sVec (l : ℂˣ) (hl : l * l = 1) :
    IsThreeModular ℂ sVecRep
        (Iso.refl (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)))))
        (sVecRep.obj (coendObj ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))))
        (fun L => sVecRep.map (coendι L)) (imagePairing sVecRep)
        (sVecRep.map (coendSum ℂ (sVecCocycle ℂ)))
        (Functor.LaxMonoidal.ε sVecRep ≫ sVecRep.map ((l : ℂ) • 𝟙 _)) l ∧
      ¬ IsIso (sVecRep.map (coendSum ℂ (sVecCocycle ℂ))) := by
  have h := isModularIntegral_symmetric sVecRep (fun _ _ _ => rfl) isCocompletion_sVecRep
    (isNoetherianAbelianRibbon_of_isRibbon _ _ (isRibbon_refl _ sVecCocycle_pairing))
    pairingScalar_sVecCocycle l hl
  refine ⟨⟨h, ⟨_, ⟨Iso.refl _⟩⟩, isDualCoend_map sVecRep, _, _,
    Functor.LaxMonoidal.ε sVecRep ≫ sVecRep.map (coendUniform _ ((l : ℂ) / 2)),
    isDualCoendMul_map sVecRep (fun _ _ _ => rfl), isCoendCounit_map sVecRep (fun _ _ _ => rfl),
    isTwoSidedIntegral_map sVecRep
      (isTwoSidedIntegral_coendUniform _ (fun _ _ _ => rfl) _), ?_⟩,
    isTwoModular_sVec_refl.2.2⟩
  rw [Category.assoc, ← Functor.map_comp]
  refine congrArg (fun T => Functor.LaxMonoidal.ε sVecRep ≫ sVecRep.map T) (hom_ext fun u v => ?_)
  rw [mat_comp_apply, mat_smul_apply]
  change ∑ g : Multiplicative (ZMod 2), _ = (l : ℂ) * (if u = v then 1 else 0)
  rw [if_pos (Subsingleton.elim (α := PUnit) u v),
    show (Finset.univ : Finset (Multiplicative (ZMod 2))) =
    {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1} by decide, Finset.sum_pair (by decide)]
  rw [mat_coendUniform, mat_coendSum, mat_coendUniform, mat_coendSum]
  ring

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The graded vector spaces of `ℤ/2` over the field of two elements, inside all graded vector
spaces. -/
noncomputable abbrev twoFunctor :
    VecG (ZMod 2) (mulAbelianCocycles₃.toCocycle
        (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) (ZMod 2)ˣ)) ⥤
      GradedModules (ZMod 2) (Multiplicative (ZMod 2)) :=
  gradedModules

noncomputable instance : twoFunctor.Monoidal := gradedModulesMonoidal fun _ _ _ => rfl

/-- Non-example. The graded vector spaces of `ℤ/2` over the field of two elements, with the
identity twist, are 2-modular with `μ = λ = 1` and are not 3-modular: the two-sided integrals
`c (e_0 + e_1)` of the coend project to `2 c = 0`. -/
theorem not_isThreeModular_two :
    IsModularIntegral (ZMod 2) twoFunctor (Iso.refl _) (twoFunctor.obj (coendObj _ _))
        (fun L => twoFunctor.map (coendι L)) (imagePairing twoFunctor)
        (twoFunctor.map (coendSum (ZMod 2) 1))
        (Functor.LaxMonoidal.ε twoFunctor ≫ twoFunctor.map ((1 : ZMod 2) • 𝟙 _)) 1 ∧
      ¬ IsThreeModular (ZMod 2) twoFunctor (Iso.refl _) (twoFunctor.obj (coendObj _ _))
        (fun L => twoFunctor.map (coendι L)) (imagePairing twoFunctor)
        (twoFunctor.map (coendSum (ZMod 2) 1))
        (Functor.LaxMonoidal.ε twoFunctor ≫ twoFunctor.map ((1 : ZMod 2) • 𝟙 _)) 1 := by
  have hu : ∀ a b : (ZMod 2)ˣ, a = b := by decide
  refine ⟨isModularIntegral_symmetric twoFunctor (fun _ _ _ => rfl)
    (isCocompletion_gradedModules _ fun _ _ _ => rfl)
    (isNoetherianAbelianRibbon_of_squares (fun a => ⟨a, by revert a; decide⟩) _
      (isRibbon_refl _ fun _ _ => hu _ _)) (fun _ _ => hu _ _) 1 (one_mul 1), ?_⟩
  rintro ⟨-, -, hF, m, ε, σ, hm, hε, hσ, hσπ⟩
  rw [eq_map_coendMul twoFunctor (fun _ _ _ => rfl) hm,
    eq_map_coendCounit twoFunctor (fun _ _ _ => rfl) hε] at hσ
  obtain ⟨c, rfl⟩ := exists_eq_map_coendUniform twoFunctor (fun _ _ _ => rfl) hσ
  rw [Category.assoc, ← Functor.map_comp] at hσπ
  have h := congrArg (fun T => mat T PUnit.unit PUnit.unit)
    (twoFunctor.map_injective ((cancel_epi _).1 hσπ))
  rw [mat_comp_apply, mat_smul_apply] at h
  change ∑ g : Multiplicative (ZMod 2), _ = (1 : ZMod 2) * (if PUnit.unit.{1} = PUnit.unit then 1 else 0) at h
  rw [show (Finset.univ : Finset (Multiplicative (ZMod 2))) =
    {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1} by decide, Finset.sum_pair (by decide),
    mat_coendUniform, mat_coendSum, mat_coendUniform, mat_coendSum, if_pos rfl] at h
  clear hσπ hσ
  revert h
  revert c
  decide

end Examples

section Modules

open Hopf TensorProduct

attribute [local instance] FDRep.rigidCategory

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]
  {F : FDRep k A} {i : ∀ L : FDRep k A, L ⊗ (ᘁL : FDRep k A) ⟶ F}

/-- Example. The coend of the modules of a finite-dimensional Hopf algebra `A` is the dual space of
`A`, with the matrix coefficients as its legs, and its counit is evaluation at `1`, and nothing
else. -/
theorem isCoendCounit_modules_iff (hF : IsDualCoend (𝟭 (FDRep k A)) F i) :
    ∃ e : F.V ≃ₗ[k] Module.Dual k A,
      (∀ (L : FDRep k A) (x : L.V) (φ : Module.Dual k L.V) (a : A),
        e ((i L).1 (x ⊗ₜ[k] φ)) a = φ (L.ρ a x)) ∧
      ∀ c : F ⟶ 𝟙_ (FDRep k A), IsCoendCounit (𝟭 (FDRep k A)) F i c ↔ ∀ f, c.1 f = e f 1 := by
  obtain ⟨e, he⟩ := FDRep.exists_dualEquiv hF
  refine ⟨e, fun L x φ a => by rw [he]; rfl, fun c => ⟨fun hc => FDRep.counit_apply_eq he hc,
    fun hc => ⟨hF, fun L => FDRep.hom_ext (TensorProduct.ext' fun x (φ : Module.Dual k L.V) => ?_)⟩⟩⟩
  refine (hc _).trans ((congrArg (fun f => f 1) (he L (x ⊗ₜ[k] φ))).trans ?_)
  refine Eq.trans ?_ (FDRep.evaluation_leftDual_tmul L x φ).symm
  exact congrArg (fun g : Module.End k L.V => φ (g x)) (map_one L.ρ)

/-- Value. In the category of modules of a finite-dimensional Hopf algebra `A` with an R-matrix, a
morphism from the unit to the coend is a two-sided integral exactly when the linear form on `A` that
it picks is a left integral on `A`. -/
theorem isTwoSidedIntegral_modules_iff {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)
    {e : F.V ≃ₗ[k] Module.Dual k A} (he : ∀ L z, e ((i L).1 z) = matrixCoeff L.ρ z)
    {hF : IsDualCoend (𝟭 (FDRep k A)) F i} {m : F ⊗ F ⟶ F}
    (hm : letI := FDRep.braidedCategory hR
      IsDualCoendMul (𝟭 (FDRep k A)) hF m)
    {c : F ⟶ 𝟙_ (FDRep k A)} (hc : IsCoendCounit (𝟭 (FDRep k A)) F i c)
    (σ : 𝟙_ (FDRep k A) ⟶ F) :
    IsTwoSidedIntegral m c σ ↔ IsLeftIntegralOn k (e (σ.1 (1 : k))) :=
  (FDRep.isTwoSidedIntegral_iff he hm hc σ).trans <| (forall_coendMul_eq_iff R _).trans <|
    hR.forall_dualBraidedComul_eq_iff <| (FDRep.exists_unitHom_iff he _).1 ⟨σ, rfl⟩

/-- Example (not semisimple). In the category of modules of Nichols' eight-dimensional Hopf algebra,
braided by any R-matrix, the coend has a two-sided integral that is not zero, and the counit of every
two-sided integral is zero. -/
theorem isTwoSidedIntegral_nicholsTwo {R : NicholsTwo k ⊗[k] NicholsTwo k}
    (hR : IsUniversalRMatrix k R) {F : FDRep k (NicholsTwo k)}
    {i : ∀ L : FDRep k (NicholsTwo k), L ⊗ (ᘁL : FDRep k (NicholsTwo k)) ⟶ F}
    {hF : IsDualCoend (𝟭 (FDRep k (NicholsTwo k))) F i} {m : F ⊗ F ⟶ F}
    (hm : letI := FDRep.braidedCategory hR
      IsDualCoendMul (𝟭 (FDRep k (NicholsTwo k))) hF m)
    {c : F ⟶ 𝟙_ (FDRep k (NicholsTwo k))}
    (hc : IsCoendCounit (𝟭 (FDRep k (NicholsTwo k))) F i c) :
    (∃ σ, IsTwoSidedIntegral m c σ ∧ σ.1 ≠ 0) ∧
      ∀ σ, IsTwoSidedIntegral m c σ → (σ ≫ c).1 = 0 := by
  obtain ⟨e, he⟩ := FDRep.exists_dualEquiv hF
  constructor
  · obtain ⟨σ, hσ⟩ := (FDRep.exists_unitHom_iff he NicholsTwo.coeffXYLin).2
      ((isAdInvariant_iff_apply_mul_comm _).2 NicholsTwo.coeffXY_mul)
    refine ⟨σ, (isTwoSidedIntegral_modules_iff hR he hm hc σ).2
      (hσ ▸ NicholsTwo.isLeftIntegralOn_coeffXYLin), fun h0 => ?_⟩
    have h1 := LinearMap.congr_fun hσ NicholsTwo.xy
    rw [h0] at h1
    simp at h1
  · intro σ hσ
    have h1 := NicholsTwo.eq_smul_coeffXYLin_of_rid_lTensor_comul
      ((isTwoSidedIntegral_modules_iff hR he hm hc σ).1 hσ)
    refine LinearMap.ext_ring ((FDRep.counit_apply_eq he hc _).trans ?_)
    rw [h1]
    simp

end Modules

section Sweedler

open Hopf.Sweedler

/-- Non-example. In the Hopf algebra of Sweedler, `x + gx` satisfies `h σ = ε(h) σ` and `x - gx`
satisfies `σ h = ε(h) σ`, and neither is a two-sided integral. -/
theorem not_isTwoSidedIntegral_sweedler :
    let H := ModuleCat.of ℚ (Hopf.Sweedler ℚ)
    let m : H ⊗ H ⟶ H := ModuleCat.ofHom (LinearMap.mul' ℚ (Hopf.Sweedler ℚ))
    let ε : H ⟶ 𝟙_ (ModuleCat ℚ) :=
      ModuleCat.ofHom (Coalgebra.counit (R := ℚ) (A := Hopf.Sweedler ℚ))
    let σ : 𝟙_ (ModuleCat ℚ) ⟶ H :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (Hopf.Sweedler ℚ) (x + gx))
    let σ' : 𝟙_ (ModuleCat ℚ) ⟶ H :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (Hopf.Sweedler ℚ) (x - gx))
    (∀ h : Hopf.Sweedler ℚ, h * (x + gx) = Coalgebra.counit (R := ℚ) h • (x + gx)) ∧
      (∀ h : Hopf.Sweedler ℚ, (x - gx) * h = Coalgebra.counit (R := ℚ) h • (x - gx)) ∧
      ¬ IsTwoSidedIntegral m ε σ ∧ ¬ IsTwoSidedIntegral m ε σ' := by
  refine ⟨mul_x_add_gx, x_sub_gx_mul, fun h => ?_, fun h => ?_⟩
  · have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h.1)
      (g : Hopf.Sweedler ℚ)
    change LinearMap.mul' ℚ (Hopf.Sweedler ℚ)
        (((1 : ℚ) • ((x : Hopf.Sweedler ℚ) + gx)) ⊗ₜ[ℚ] (g : Hopf.Sweedler ℚ)) =
      Coalgebra.counit (R := ℚ) (g : Hopf.Sweedler ℚ) • (x + gx) at e
    rw [LinearMap.mul'_apply, one_smul] at e
    exact x_add_gx_mul_g_ne two_ne_zero e
  · have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h.2)
      (g : Hopf.Sweedler ℚ)
    change LinearMap.mul' ℚ (Hopf.Sweedler ℚ)
        ((g : Hopf.Sweedler ℚ) ⊗ₜ[ℚ] ((1 : ℚ) • ((x : Hopf.Sweedler ℚ) - gx))) =
      Coalgebra.counit (R := ℚ) (g : Hopf.Sweedler ℚ) • (x - gx) at e
    rw [LinearMap.mul'_apply, one_smul] at e
    exact g_mul_x_sub_gx_ne two_ne_zero e

end Sweedler

end ThreeModularSanity

end TensorCat
