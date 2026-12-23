/-
Tests for ribbon structures with the R-matrix in a completion.
-/
import Canon.Hopf.DualHopfAlgebra
import Canon.Lemmas.FurtherTheory.RibbonCompletion.SlNSeparation
import Canon.Lemmas.QuantumGroup.QuantumDModule.CyclicThreeCompletion
import Canon.Lemmas.QuantumGroup.QuantumDModule.LOperators
import Canon.Lemmas.QuantumGroup.QuantumDModule.RibbonRMatrix
import Canon.Lemmas.QuantumGroup.QuantumDModule.SlNHecke
import Canon.Lemmas.QuantumGroup.QuantumDModule.SlNRibbon
import Canon.Lemmas.QuantumGroup.QuantumDModule.TrivialModules
import Canon.Models.FurtherNotions.QuantumDModule.UsualSlTwo
import Canon.QuantumGroup.QuantumDModule.RibbonCompletion
import Canon.Lemmas.QuantumGroup.QuantumDModule.MonodromyFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.TrivialCompletion
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.FunLike.Fintype
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.MatrixAlgebra
import Canon.Lemmas.Hopf.LarsonSweedler

/-!
# Tests for ribbon structures in a completion

* For a finite-dimensional Hopf algebra a ribbon structure on all modules is the same as a universal
  R-matrix in `U ⊗ U` with a ribbon element.
* The class contains the trivial module; with the regular module it contains every module.
* Values of `R`, of the ribbon element and of the braiding for the group `ℤ/3` and for `U_t(sl_2)`.
* The square of the ribbon element is `u S(u)` for the Drinfeld element `u` of `R`.
* The class is a braided category with a twist: naturality, the two hexagon identities and
  `θ_{V ⊗ W} = c_{W,V} c_{V,W} (θ_V ⊗ θ_W)`.
* Modules that separate the elements of `U`, and modules that do not. For the class of all modules
  this is the condition on the common annihilator of the finite-dimensional modules.
* L-operators: their values, their uniqueness, their action on modules that need not be
  finite-dimensional, the exchange relation; the usual quantum group of `sl₂` has a ribbon structure
  without L-operators. If `R` lies in `U ⊗ U`, they exist exactly when the modules of the class
  separate the elements of `U`.
* The matrix `(ρ ⊗ id) (R₂₁ R)`: it is the only one that acts as the double braiding, and it
  satisfies the reflection equation.
* The L-operators of `U_t(sl_2)` and their product as matrices over the quantum group.
-/

noncomputable section

namespace Hopf.RibbonCompletion.Sanity

universe u v

open TensorProduct OfRibbonElement

section UniversalRMatrix

/-- A universal R-matrix in `U ⊗ U` with a ribbon element gives a ribbon structure on the class of
all modules. `R` acts on `V ⊗ W` by its two legs, the braiding is the flip after this action, and
the ribbon element acts as an element of `U`. -/
theorem exists_of_isRibbonElement {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]
    {R : U ⊗[k] U} {v : U} (hv : IsRibbonElement k R v) :
    ∃ (𝓡 : RibbonCompletion k U) (hall : ∀ W, 𝓡.category W),
      (∀ V W, (𝓡.rMatrix V W (hall V) (hall W) : Module.End k (V.V ⊗[k] W.V)) =
        FDRep.tensorAction V W R) ∧
      (∀ V W, 𝓡.braiding V W (hall V) (hall W) =
        (TensorProduct.comm k V.V W.V).toLinearMap ∘ₗ FDRep.tensorAction V W R) ∧
      ∀ W, (𝓡.ribbon W (hall W) : Module.End k W.V) = W.ρ v :=
  ⟨ofRibbonElement hv, fun _ => trivial, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- For a finite-dimensional `U` a ribbon structure on the class of all modules is a universal
R-matrix in `U ⊗ U` with a ribbon element, which act on every module. -/
theorem exists_isRibbonElement_of_forall_category {k U : Type u} [Field k] [Ring U]
    [HopfAlgebra k U] [Module.Finite k U] (𝓡 : RibbonCompletion k U) (hall : ∀ W, 𝓡.category W) :
    ∃ (R : U ⊗[k] U) (v : U), IsRibbonElement k R v ∧
      (∀ V W, (𝓡.rMatrix V W (hall V) (hall W) : Module.End k (V.V ⊗[k] W.V)) =
        FDRep.tensorAction V W R) ∧
      ∀ W, (𝓡.ribbon W (hall W) : Module.End k W.V) = W.ρ v := by
  let W₀ : FDRep k U := ⟨U, Algebra.lmul k U⟩
  let orbit (W : FDRep k U) (w : W.V) : U →ₗ[k] W.V := W.ρ.toLinearMap.flip w
  have horbit : ∀ W w, IsRepHom W₀.ρ W.ρ (orbit W w) := fun W w x =>
    LinearMap.ext fun y => by simp [orbit, W₀, map_mul]
  set R : U ⊗[k] U := (𝓡.rMatrix W₀ W₀ (hall _) (hall _) : Module.End k (U ⊗[k] U)) (1 ⊗ₜ[k] 1)
  set v : U := (𝓡.ribbon W₀ (hall _) : Module.End k U) 1
  have hmap : ∀ (V W : FDRep k U) x y (r : U ⊗[k] U),
      TensorProduct.map (orbit V x) (orbit W y) r = FDRep.tensorAction V W r (x ⊗ₜ[k] y) := by
    intro V W x y r
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul a b => rfl
  have hR : ∀ V W, (𝓡.rMatrix V W (hall V) (hall W) : Module.End k (V.V ⊗[k] W.V)) =
      FDRep.tensorAction V W R := fun V W => TensorProduct.ext' fun x y => by
    have h := LinearMap.congr_fun (𝓡.rMatrix_natural W₀ W₀ V W (hall _) (hall _) (hall _) (hall _)
      (orbit V x) (orbit W y) (horbit V x) (horbit W y)) ((1 : U) ⊗ₜ[k] (1 : U))
    rw [← hmap]
    refine (Eq.trans h ?_).symm
    simp [orbit]
  have hν : ∀ W, (𝓡.ribbon W (hall W) : Module.End k W.V) = W.ρ v := fun W =>
    LinearMap.ext fun w => by
      have h := LinearMap.congr_fun
        (𝓡.ribbon_natural W₀ W (hall _) (hall _) _ (horbit W w)) (1 : U)
      simpa [orbit, v] using h.symm
  have hone : ∀ r : U ⊗[k] U, FDRep.tensorAction W₀ W₀ r ((1 : U) ⊗ₜ[k] (1 : U)) = r := fun r => by
    rw [← hmap]
    refine (congrFun (congrArg DFunLike.coe (?_ : TensorProduct.map (orbit W₀ 1) (orbit W₀ 1) =
      LinearMap.id)) r)
    exact TensorProduct.ext' fun x y => by simp [orbit, W₀]
  have hfaith : Function.Injective (FDRep.tensorAction W₀ W₀) := fun x y h =>
    (hone x).symm.trans ((LinearMap.congr_fun h _).trans (hone y))
  have hRu : IsUnit R := by
    have hu : IsUnit (FDRep.tensorAction W₀ W₀ R) := hR W₀ W₀ ▸ (𝓡.rMatrix W₀ W₀ _ _).isUnit
    obtain ⟨y, hy⟩ := ((Module.End.isUnit_iff _).1 hu).2 ((1 : U) ⊗ₜ[k] (1 : U))
    have hy' : R * y = 1 := by
      rw [← hone (R * y), map_mul, Module.End.mul_apply, hone]
      exact hy
    exact ⟨⟨R, y, hy', hfaith (hu.mul_left_cancel (by
      rw [← map_mul, ← mul_assoc, hy', one_mul, map_one, mul_one]))⟩, rfl⟩
  have hvc : ∀ x, v * x = x * v := fun x => by
    have h := LinearMap.congr_fun (𝓡.ribbon_isRepHom W₀ (hall _) x) (1 : U)
    rw [hν] at h
    simpa [W₀] using h
  have hvu : IsUnit v := by
    obtain ⟨y, hy⟩ := ((Module.End.isUnit_iff _).1 (𝓡.ribbon W₀ (hall _)).isUnit).2 (1 : U)
    rw [hν] at hy
    exact ⟨⟨v, y, hy, by rw [← hvc]; exact hy⟩, rfl⟩
  have hUR : IsUniversalRMatrix k R :=
    { isUnit := hRu
      mul_comul := fun x => hfaith (by
        rw [map_mul, map_mul, ← hR]
        exact 𝓡.rMatrix_mul_tensorRep W₀ W₀ (hall _) (hall _) x)
      comul_fst := by
        have h := 𝓡.rMatrix_tensor_left W₀ W₀ W₀ (hall _) (hall _) (hall _)
        rw [hR, hR, tensorAction_eq_leftTriple, ← leftTriple_mul] at h
        have key : ∀ t, leftTriple W₀ W₀ W₀ t
            (((1 : U) ⊗ₜ[k] (1 : U)) ⊗ₜ[k] (1 : U)) = t := fun t => by
          induction t using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
          | tmul a b =>
            change FDRep.tensorAction W₀ W₀ a ((1 : U) ⊗ₜ[k] (1 : U)) ⊗ₜ[k] (b * 1) = a ⊗ₜ[k] b
            rw [hone, mul_one]
        exact (key _).symm.trans ((LinearMap.congr_fun h _).trans (key _))
      comul_snd := by
        have h := 𝓡.rMatrix_tensor_right W₀ W₀ W₀ (hall _) (hall _) (hall _)
        rw [hR, hR, tensorAction_eq_rightTriple, ← rightTriple_mul] at h
        have key : ∀ t, rightTriple W₀ W₀ W₀ t ((1 : U) ⊗ₜ[k] ((1 : U) ⊗ₜ[k] (1 : U))) = t :=
          fun t => by
            induction t using TensorProduct.induction_on with
            | zero => simp
            | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
            | tmul a b =>
              change (a * 1) ⊗ₜ[k] FDRep.tensorAction W₀ W₀ b ((1 : U) ⊗ₜ[k] (1 : U)) = a ⊗ₜ[k] b
              rw [hone, mul_one]
        exact (LinearEquiv.symm_apply_eq _).2
          ((key _).symm.trans ((LinearMap.congr_fun h _).trans (key _))) }
  refine ⟨R, v, hUR.isRibbonElement_of_antipode_eq hvu hvc (hfaith ?_) ?_, hR, hν⟩
  · have h := 𝓡.ribbon_tensor W₀ W₀ (hall _) (hall _)
    rw [hν, hν, hR, conj_tensorAction] at h
    rw [map_mul, map_mul]
    exact h
  · have h := 𝓡.ribbon_dual W₀ (hall _)
    rw [hν, hν] at h
    have h' : W₀.ρ (HopfAlgebra.antipode k v) = W₀.ρ v :=
      LinearMap.ext fun x => Module.eval_apply_injective k (V := U) (LinearMap.ext fun φ =>
        LinearMap.congr_fun (LinearMap.congr_fun h φ) x)
    simpa [W₀] using LinearMap.congr_fun h' (1 : U)

/-- So a finite-dimensional `U` has a ribbon structure on the class of all modules exactly when it
has a universal R-matrix in `U ⊗ U` with a ribbon element. -/
theorem exists_forall_category_iff {k U : Type u} [Field k] [Ring U] [HopfAlgebra k U]
    [Module.Finite k U] : (∃ 𝓡 : RibbonCompletion k U, ∀ W, 𝓡.category W) ↔
      ∃ (R : U ⊗[k] U) (v : U), IsRibbonElement k R v :=
  ⟨fun ⟨𝓡, hall⟩ => have ⟨R, v, hv, _⟩ := exists_isRibbonElement_of_forall_category 𝓡 hall
    ⟨R, v, hv⟩, fun ⟨_, _, hv⟩ => ⟨ofRibbonElement hv, fun _ => trivial⟩⟩

/-- The functions on a finite group with two elements that do not commute have no ribbon structure
on the class of all modules. -/
theorem not_forall_category_dual_group {k : Type} [Field k] {G : Type} [Group G] [Finite G]
    {a b : G} (hab : a * b ≠ b * a) (𝓡 : RibbonCompletion k (Dual k (MonoidAlgebra k G))) :
    ¬ ∀ W, 𝓡.category W := fun hall => by
  classical
  have := Fintype.ofFinite G
  obtain ⟨R, v, hv, -⟩ := exists_isRibbonElement_of_forall_category 𝓡 hall
  let ev : G → (Dual k (MonoidAlgebra k G) →ₐ[k] k) := fun g =>
    AlgHom.ofLinearMap
      ((LinearMap.applyₗ (MonoidAlgebra.single g 1)).comp
        (Dual.linearEquiv k (MonoidAlgebra k G)).toLinearMap)
      (by
        change (1 : Dual k (MonoidAlgebra k G)) (MonoidAlgebra.single g 1) = 1
        rw [Dual.one_apply]; simp)
      (fun f h => by
        change (f * h) (MonoidAlgebra.single g 1) =
          f (MonoidAlgebra.single g 1) * h (MonoidAlgebra.single g 1)
        rw [Dual.mul_apply f h {()} (fun _ => MonoidAlgebra.single g 1)
          (fun _ => MonoidAlgebra.single g 1) (by simp)]
        simp)
  let χ := Algebra.TensorProduct.lift (ev a) (ev b) fun _ _ => Commute.all _ _
  have hχ : ∀ t,
      χ t = Dual.dualDistrib k _ t (MonoidAlgebra.single a 1 ⊗ₜ MonoidAlgebra.single b 1) ∧
      χ (TensorProduct.comm k _ _ t) =
        Dual.dualDistrib k _ t (MonoidAlgebra.single b 1 ⊗ₜ MonoidAlgebra.single a 1) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      exact ⟨by simp only [map_add, hx.1, hy.1, LinearMap.add_apply],
        by simp only [map_add, hx.2, hy.2, LinearMap.add_apply]⟩
    | tmul x y => exact ⟨rfl, mul_comm _ _⟩
  let δ : Dual k (MonoidAlgebra k G) :=
    (Dual.linearEquiv k (MonoidAlgebra k G)).symm ((MonoidAlgebra.basis G k).coord (a * b))
  have h := congrArg χ (hv.mul_comul δ)
  rw [map_mul, map_mul, mul_comm _ (χ R)] at h
  have h' := mul_left_cancel₀ (hv.isUnit.map χ).ne_zero h
  rw [(hχ _).1, (hχ _).2] at h'
  change Dual.dualDistrib k _ (Dual.comul k _ δ) _ = Dual.dualDistrib k _ (Dual.comul k _ δ) _ at h'
  rw [Dual.dualDistrib_comul_tmul, Dual.dualDistrib_comul_tmul, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, mul_one] at h'
  have hδ : ∀ g : G, δ (MonoidAlgebra.single g 1) = if g = a * b then 1 else 0 := fun g => by
    change (MonoidAlgebra.basis G k).coord (a * b) (MonoidAlgebra.single g 1) = _
    rw [← MonoidAlgebra.basis_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
  rw [hδ, hδ, if_pos rfl, if_neg (Ne.symm hab)] at h'
  exact one_ne_zero h'

end UniversalRMatrix

section Class

/-- The class contains the trivial module. The ribbon element acts on it as `1`, and `R` acts as `1`
on its tensor products with the modules of the class. -/
theorem exists_category_trivial {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]
    (𝓡 : RibbonCompletion k U) :
    ∃ h : 𝓡.category (FDRep.trivial k U), (𝓡.ribbon _ h : Module.End k k) = 1 ∧
      ∀ V (hV : 𝓡.category V), (𝓡.rMatrix _ V h hV : Module.End k (k ⊗[k] V.V)) = 1 ∧
        (𝓡.rMatrix V _ hV h : Module.End k (V.V ⊗[k] k)) = 1 :=
  ⟨𝓡.trivial_mem, 𝓡.ribbon_trivial _, fun V hV =>
    ⟨𝓡.rMatrix_trivial_left V _ hV, 𝓡.rMatrix_trivial_right V _ hV⟩⟩

/-- For a finite-dimensional `U` a class that contains the regular module is the class of all
modules: every module embeds into a power of the dual of the regular module. -/
theorem forall_category_of_regular {k U : Type u} [Field k] [Ring U] [HopfAlgebra k U]
    [Module.Finite k U] (𝓡 : RibbonCompletion k U) (h : 𝓡.category ⟨U, Algebra.lmul k U⟩)
    (W : FDRep k U) : 𝓡.category W := by
  classical
  have hS := antipode_bijective k U
  let T : U →ₗ[k] U := (LinearEquiv.ofBijective (HopfAlgebra.antipode k) hS).symm.toLinearMap
  have hT : ∀ y, HopfAlgebra.antipode k (T y) = y :=
    (LinearEquiv.ofBijective (HopfAlgebra.antipode k) hS).apply_symm_apply
  have hT' : ∀ x y, T (HopfAlgebra.antipode k x * y) = T y * x := fun x y => hS.1 <| by
    rw [hT, HopfAlgebra.antipode_mul_antidistrib, hT]
  let f (b : Module.Dual k W.V) : W.V →ₗ[k] Module.Dual k U :=
    (W.ρ.toLinearMap ∘ₗ T).flip.compr₂ b
  have key : ∀ F : Finset (Module.Dual k W.V), ∃ (P : FDRep k U) (_ : 𝓡.category P)
      (g : W.V →ₗ[k] P.V), IsRepHom W.ρ P.ρ g ∧ ∀ w, g w = 0 → ∀ b ∈ F, f b w = 0 := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      exact ⟨FDRep.trivial k U, 𝓡.trivial_mem, 0,
        fun _ => (LinearMap.zero_comp _).trans (LinearMap.comp_zero _).symm, by simp⟩
    | insert b F _ ih =>
      obtain ⟨P, hP, g, hg, hker⟩ := ih
      refine ⟨_, 𝓡.prod_mem _ P (𝓡.dual_mem _ h) hP, (f b).prod g, fun x => LinearMap.ext fun w =>
        Prod.ext (LinearMap.ext fun y => ?_) (LinearMap.congr_fun (hg x) w), fun w hw c hc => ?_⟩
      · change b (W.ρ (T y) (W.ρ x w)) = b (W.ρ (T (HopfAlgebra.antipode k x * y)) w)
        rw [hT', map_mul]
        rfl
      · rcases Finset.mem_insert.1 hc with rfl | hc
        · exact congrArg Prod.fst hw
        · exact hker w (congrArg Prod.snd hw) c hc
  obtain ⟨P, hP, g, hg, hker⟩ := key (Finset.univ.image (Module.finBasis k W.V).coord)
  refine 𝓡.sub_mem W P g hg (LinearMap.ker_eq_bot.1 <| LinearMap.ker_eq_bot'.2 fun w hw => ?_) hP
  refine (Module.finBasis k W.V).ext_elem fun i => ?_
  have e := LinearMap.congr_fun (hker w hw _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    (HopfAlgebra.antipode k (1 : U))
  have e₁ : T (HopfAlgebra.antipode k 1) = 1 :=
    (LinearEquiv.ofBijective (HopfAlgebra.antipode k) hS).symm_apply_apply 1
  change (Module.finBasis k W.V).coord i (W.ρ (T (HopfAlgebra.antipode k 1)) w) = 0 at e
  rw [e₁, map_one] at e
  simpa using e

end Class

section CyclicThree

open Hopf.CyclicThree CyclicThree

/-- The group algebra of `ℤ/3` has a ribbon structure in which, on the module `χ` of the character
that takes the generator to a primitive root of unity `ζ`, `R` acts on `χ ⊗ χ` as `ζ` and the ribbon
element acts on `χ` as `ζ⁻¹`. The double braiding of `χ` with itself is `ζ²`. -/
theorem exists_cyclicThree {k : Type} [Field k] [Invertible (3 : k)] {ζ : k}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∃ (𝓡 : RibbonCompletion k (MonoidAlgebra k (Multiplicative (ZMod 3))))
      (χ : FDRep k (MonoidAlgebra k (Multiplicative (ZMod 3)))) (hχ : 𝓡.category χ),
      Module.finrank k χ.V = 1 ∧ χ.ρ (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) = ζ • 1 ∧
        (𝓡.rMatrix χ χ hχ hχ : Module.End k (χ.V ⊗[k] χ.V)) = ζ • 1 ∧
        (𝓡.ribbon χ hχ : Module.End k χ.V) = ζ⁻¹ • 1 ∧
        𝓡.braiding χ χ hχ hχ ∘ₗ 𝓡.braiding χ χ hχ hχ = ζ ^ 2 • LinearMap.id := by
  have h3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  let c := MonoidAlgebra.lift k k _ (character hζ)
  have hc := (lift_character_gen hζ).1
  have hρ : ∀ a, (characterModule hζ).ρ a = c a • 1 := fun a => by
    refine LinearMap.ext fun x => ?_
    rfl
  have hR : ((completion hζ).rMatrix (characterModule hζ) (characterModule hζ) trivial trivial :
      Module.End k ((characterModule hζ).V ⊗[k] (characterModule hζ).V)) = ζ • 1 := by
    have e : ∀ r, FDRep.tensorAction (characterModule hζ) (characterModule hζ) r =
        Algebra.TensorProduct.lift c c (fun _ _ => Commute.all _ _) r • 1 := fun r => by
      induction r using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, add_smul, hx, hy]
      | tmul a b =>
        refine TensorProduct.ext' fun x y => ?_
        change (characterModule hζ).ρ a x ⊗ₜ[k] (characterModule hζ).ρ b y = _
        rw [hρ, hρ]
        change (c a • x) ⊗ₜ[k] (c b • y) = _
        rw [TensorProduct.smul_tmul_smul]
        simp
    refine (e (Hopf.CyclicThree.rMatrix k ζ (gen k))).trans (congrArg (· • _) ?_)
    rw [Hopf.CyclicThree.rMatrix, tensor, map_smul, map_poly]
    simp only [Algebra.TensorProduct.lift_tmul, map_one, mul_one, one_mul, c, hc, poly, smul_eq_mul]
    linear_combination (⅟3 : k) * 2 * hζ + (⅟3 : k) * (3 * ζ + ζ ^ 3 + 1) * h3 +
      ζ * invOf_mul_self (3 : k)
  have hν : ((completion hζ).ribbon (characterModule hζ) trivial :
      Module.End k (characterModule hζ).V) = ζ⁻¹ • 1 := by
    refine (hρ (drinfeldElement k (Hopf.CyclicThree.rMatrix k ζ (gen k)))).trans
      (congrArg (· • _) ?_)
    rw [drinfeldElement_rMatrix ζ (isGroupLikeElem_gen k) (gen_pow_three k)]
    simp only [map_smul, map_add, map_one, map_pow, c, hc, smul_eq_mul, mul_one]
    refine eq_inv_of_mul_eq_one_left ?_
    linear_combination (⅟3 : k) * 2 * hζ + (⅟3 : k) * (5 + ζ) * h3 + invOf_mul_self (3 : k)
  refine ⟨completion hζ, characterModule hζ, trivial, Module.finrank_self k, ?_, hR, hν, ?_⟩
  · exact (hρ _).trans (congrArg (· • _) hc)
  · have e : (completion hζ).braiding (characterModule hζ) (characterModule hζ) trivial trivial =
        ζ • (TensorProduct.comm k (characterModule hζ).V (characterModule hζ).V).toLinearMap :=
      (congrArg (_ ∘ₗ ·) hR).trans (LinearMap.comp_smul _ _ _)
    rw [e]
    refine TensorProduct.ext' fun x y => ?_
    simp [smul_smul, pow_two]

end CyclicThree

section Braided

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  {V V' W W' : FDRep k U} (hV : 𝓡.category V) (hV' : 𝓡.category V') (hW : 𝓡.category W)
  (hW' : 𝓡.category W')

/-- The braiding is an isomorphism of modules. -/
theorem braiding_isIso : Function.Bijective (𝓡.braiding V W hV hW) ∧
    IsRepHom (V.tensor W).ρ (W.tensor V).ρ (𝓡.braiding V W hV hW) :=
  ⟨(𝓡.braidingEquiv V W hV hW).bijective, 𝓡.isRepHom_braidingEquiv V W hV hW⟩

/-- The braiding is natural in both modules. -/
theorem braiding_natural {f : V.V →ₗ[k] V'.V} {g : W.V →ₗ[k] W'.V} (hf : IsRepHom V.ρ V'.ρ f)
    (hg : IsRepHom W.ρ W'.ρ g) :
    TensorProduct.map g f ∘ₗ 𝓡.braiding V W hV hW =
      𝓡.braiding V' W' hV' hW' ∘ₗ TensorProduct.map f g := by
  have h := 𝓡.rMatrix_natural V W V' W' hV hW hV' hW' f g hf hg
  rw [braiding, braiding, LinearMap.comp_assoc, ← h, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
  exact congrArg (· ∘ₗ _) (TensorProduct.ext' fun _ _ => rfl)

/-- The first hexagon identity: `V ⊗ V'` passes `W` by first `V'` and then `V`. -/
theorem braiding_tensor_left :
    𝓡.braiding (V.tensor V') W (𝓡.tensor_mem V V' hV hV') hW =
      (TensorProduct.assoc k W.V V.V V'.V).toLinearMap ∘ₗ (𝓡.braiding V W hV hW).rTensor V'.V ∘ₗ
        (TensorProduct.assoc k V.V W.V V'.V).symm.toLinearMap ∘ₗ
          (𝓡.braiding V' W hV' hW).lTensor V.V ∘ₗ
            (TensorProduct.assoc k V.V V'.V W.V).toLinearMap := by
  rw [braiding, 𝓡.rMatrix_tensor_left V V' W hV hV' hW]
  refine TensorProduct.ext_threefold fun x y z => ?_
  simp only [LinearMap.comp_apply, Module.End.mul_apply, LinearEquiv.conj_apply,
    LinearEquiv.coe_coe, braiding]
  simp only [LinearEquiv.symm_symm, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  generalize (𝓡.rMatrix V' W hV' hW).val (y ⊗ₜ[k] z) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [tmul_add, map_add, hp, hq]
  | tmul y z =>
    simp
    generalize (𝓡.rMatrix V W hV hW).val (x ⊗ₜ[k] z) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [add_tmul, map_add, hp, hq]
    | tmul x z => simp

/-- The second hexagon identity: `V` passes `W ⊗ W'` by first `W` and then `W'`. -/
theorem braiding_tensor_right :
    𝓡.braiding V (W.tensor W') hV (𝓡.tensor_mem W W' hW hW') =
      (TensorProduct.assoc k W.V W'.V V.V).symm.toLinearMap ∘ₗ
        (𝓡.braiding V W' hV hW').lTensor W.V ∘ₗ
          (TensorProduct.assoc k W.V V.V W'.V).toLinearMap ∘ₗ
            (𝓡.braiding V W hV hW).rTensor W'.V ∘ₗ
              (TensorProduct.assoc k V.V W.V W'.V).symm.toLinearMap := by
  rw [braiding, 𝓡.rMatrix_tensor_right V W W' hV hW hW']
  refine TensorProduct.ext_threefold' fun x y z => ?_
  simp only [LinearMap.comp_apply, Module.End.mul_apply, LinearEquiv.conj_apply,
    LinearEquiv.coe_coe, braiding]
  simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  generalize (𝓡.rMatrix V W hV hW).val (x ⊗ₜ[k] y) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [add_tmul, map_add, hp, hq]
  | tmul x y =>
    simp
    generalize (𝓡.rMatrix V W' hV hW').val (x ⊗ₜ[k] z) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [tmul_add, map_add, hp, hq]
    | tmul x z => simp

/-- The inverse of the ribbon element is a twist: `θ_{V ⊗ W} = c_{W,V} c_{V,W} (θ_V ⊗ θ_W)`. -/
theorem twist_tensor :
    ((𝓡.ribbon (V.tensor W) (𝓡.tensor_mem V W hV hW))⁻¹).val =
      𝓡.braiding W V hW hV ∘ₗ 𝓡.braiding V W hV hW ∘ₗ
        TensorProduct.map ((𝓡.ribbon V hV)⁻¹).val ((𝓡.ribbon W hW)⁻¹).val := by
  have e : 𝓡.braiding W V hW hV ∘ₗ 𝓡.braiding V W hV hW =
      (TensorProduct.comm k W.V V.V).conj
          (𝓡.rMatrix W V hW hV : Module.End k (W.V ⊗[k] V.V)) *
        (𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) := rfl
  rw [← LinearMap.comp_assoc, e]
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [← Module.End.mul_eq_comp, ← mul_assoc]
  refine (congrArg (· * _) (𝓡.ribbon_tensor V W hV hW)).trans ?_
  rw [← TensorProduct.map_mul, Units.mul_inv, Units.mul_inv, TensorProduct.map_one]

end Braided

section EnoughModules

/-- The modules of a finite-dimensional Hopf algebra separate its elements. -/
theorem hasEnoughModules_of_finite {k U : Type u} [Field k] [Ring U] [HopfAlgebra k U]
    [Module.Finite k U] (𝓡 : RibbonCompletion k U) (hall : ∀ W, 𝓡.category W) :
    𝓡.HasEnoughModules := fun x hx =>
  (mul_one x).symm.trans (LinearMap.congr_fun (hx ⟨U, Algebra.lmul k U⟩ (hall _)) (1 : U))

/-- For the class of all finite-dimensional modules the condition is that their common annihilator
is zero. -/
theorem hasEnoughModules_iff_iInf_ker {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]
    (𝓡 : RibbonCompletion k U) (hall : ∀ W, 𝓡.category W) :
    𝓡.HasEnoughModules ↔ ⨅ W : FDRep k U, RingHom.ker W.ρ = ⊥ := by
  refine (forall_congr' fun x => ?_).trans (Submodule.eq_bot_iff _).symm
  simp [Submodule.mem_iInf, RingHom.mem_ker, hall]

/-- The trivial modules of any Hopf algebra have a ribbon structure with `R = 1` and `ν = 1`. They
do not separate its elements, unless the counit is injective. -/
theorem exists_not_hasEnoughModules {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]
    {x : U} (hx : Coalgebra.counit (R := k) x = 0) (hx0 : x ≠ 0) :
    ∃ 𝓡 : RibbonCompletion k U, (∀ W, 𝓡.category W ↔ ∀ y, W.ρ y = Coalgebra.counit (R := k) y • 1) ∧
      ¬ 𝓡.HasEnoughModules :=
  ⟨trivialModules k U, fun _ => Iff.rfl, fun h => hx0 (h x fun W hW => by rw [hW x, hx, zero_smul])⟩

end EnoughModules

section LOperators

/-- For a universal R-matrix `R` in `U ⊗ U` the L-operators are `(ρ_V ⊗ id) R` and `(ρ_V ⊗ id) R₂₁`,
and their product is `(ρ_V ⊗ id) (R₂₁ R)`. -/
theorem exists_lOperators {k U : Type u} [Field k] [Ring U] [HopfAlgebra k U] [Module.Finite k U]
    {R : U ⊗[k] U} {v : U} (hv : IsRibbonElement k R v) :
    ∃ (𝓡 : RibbonCompletion k U) (hall : ∀ W, 𝓡.category W) (_ : 𝓡.LOperators),
      (∀ V W, (𝓡.rMatrix V W (hall V) (hall W) : Module.End k (V.V ⊗[k] W.V)) =
        FDRep.tensorAction V W R) ∧
      (∀ V, (𝓡.lPlus V (hall V) : Module.End k V.V ⊗[k] U) =
        Algebra.TensorProduct.map V.ρ (AlgHom.id k U) R) ∧
      (∀ V, (𝓡.lMinus V (hall V) : Module.End k V.V ⊗[k] U) =
        Algebra.TensorProduct.map V.ρ (AlgHom.id k U) (TensorProduct.comm k U U R)) ∧
      ∀ V, 𝓡.monodromy V (hall V) =
        Algebra.TensorProduct.map V.ρ (AlgHom.id k U) (TensorProduct.comm k U U R * R) :=
  ⟨ofRibbonElement hv, fun _ => trivial,
    ofRibbonElement.lOperators hv (ofRibbonElement.hasEnoughModules hv), fun _ _ => rfl,
    fun _ => rfl, fun _ => rfl, fun V => (map_mul (leg V) _ _).symm⟩

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)

/-- There is at most one family of L-operators. -/
theorem lOperators_unique : Subsingleton 𝓡.LOperators := ⟨fun h h' => by
  have h₁ : h.lPlus = h'.lPlus := funext fun V => funext fun hV =>
    Units.ext (h.hasEnoughModules.ext_of_actOn fun W hW => by
      rw [h.actOn_lPlus V W hV hW, h'.actOn_lPlus V W hV hW])
  have h₂ : h.lMinus = h'.lMinus := funext fun V => funext fun hV =>
    Units.ext (h.hasEnoughModules.ext_of_actOn fun W hW => by
      rw [h.actOn_lMinus V W hV hW, h'.actOn_lMinus V W hV hW])
  cases h
  cases h'
  cases h₁
  cases h₂
  rfl⟩

/-- On `V ⊗ W` the element `(ρ_V ⊗ id) (R₂₁ R)` acts as the double braiding. -/
theorem actOn_monodromy [𝓡.LOperators] (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) :
    actOn k V.V U W.ρ (𝓡.monodromy V hV) = 𝓡.braiding W V hW hV ∘ₗ 𝓡.braiding V W hV hW := by
  rw [monodromy, map_mul, LOperators.actOn_lMinus V W hV hW, LOperators.actOn_lPlus V W hV hW]
  rfl

/-- For every module `M` over `U`, of any dimension, the operator that `(ρ_V ⊗ id) R` gives on `V ⊗
M`, followed by the flip, is an isomorphism of modules. -/
theorem bijective_flip_actOn_lPlus [𝓡.LOperators] (V : FDRep k U) (hV : 𝓡.category V) {M : Type*}
    [AddCommGroup M] [Module k M] (ρ : U →ₐ[k] Module.End k M) :
    let c := (TensorProduct.comm k V.V M).toLinearMap ∘ₗ
      actOn k V.V U ρ (𝓡.lPlus V hV : Module.End k V.V ⊗[k] U)
    Function.Bijective c ∧ IsRepHom (tensorRep V.ρ ρ) (tensorRep ρ V.ρ) c := by
  refine ⟨(TensorProduct.comm k V.V M).bijective.comp
    ((Module.End.isUnit_iff _).1 ((𝓡.lPlus V hV).isUnit.map (actOn k V.V U ρ))), fun x => ?_⟩
  have h₁ : ∀ t : U ⊗[k] U, actOn k V.V U ρ (Algebra.TensorProduct.map V.ρ (AlgHom.id k U) t) =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (Algebra.TensorProduct.map V.ρ ρ t) ∧
      (TensorProduct.comm k V.V M).toLinearMap ∘ₗ actOn k V.V U ρ
          (Algebra.TensorProduct.map V.ρ (AlgHom.id k U) (TensorProduct.comm k U U t)) =
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (Algebra.TensorProduct.map ρ V.ρ t) ∘ₗ
          (TensorProduct.comm k V.V M).toLinearMap := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb =>
      exact ⟨by simp only [map_add, ha.1, hb.1],
        by simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ha.2, hb.2]⟩
    | tmul a b => exact ⟨rfl, TensorProduct.ext' fun _ _ => rfl⟩
  have h₂ := congrArg (actOn k V.V U ρ) (𝓡.lPlus_comul V hV x)
  rw [map_mul, map_mul, (h₁ _).1] at h₂
  rw [LinearMap.comp_assoc]
  refine (congrArg (_ ∘ₗ ·) h₂).trans ?_
  rw [Module.End.mul_eq_comp, ← LinearMap.comp_assoc, (h₁ _).2]
  rfl

end LOperators

section SlTwo

open QuantumGroup QuantumGroup.SlN FurtherNotions.QuantumDModule

/-- The parameter `q = 2`. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero

theorem two_pow_ne_one : ∀ r : ℕ, 0 < r → two ^ r ≠ 1 := fun r hr h => by
  have h' : (2 : ℚ) ^ r = 1 := by simpa [two, Units.val_pow_eq_pow_val] using congrArg Units.val h
  exact (one_lt_pow₀ one_lt_two hr.ne').ne' h'

theorem two_sq_ne_one : (two ^ (1 + 1)) ^ 2 ≠ 1 := by
  rw [← pow_mul]
  exact two_pow_ne_one _ (by norm_num)

/-- In `U_t(sl_2)`, `t = q²`, `q = 2`, the modules of type 1 have a ribbon structure with
L-operators. The braiding `σ = τ ∘ R` of the defining representation sends `e₀ ⊗ e₀` to `2`, `e₀ ⊗
e₁` to `(1/2) e₁ ⊗ e₀` and `e₁ ⊗ e₀` to `(1/2) e₀ ⊗ e₁ + (15/8) e₁ ⊗ e₀`; it satisfies `(σ - 2) (σ +
1/8) = 0`. For `τ ∘ R₂₁` the value with two terms is at `e₀ ⊗ e₁`, and the inverse has `1/2` at `e₀
⊗ e₀`. -/
theorem exists_sl_two :
    ∃ 𝓡 : RibbonCompletion ℚ (SlN.Algebra 1 (two ^ (1 + 1))),
      Nonempty 𝓡.LOperators ∧ (∀ W, 𝓡.category W ↔ IsTypeOne 1 two W) ∧
      ∃ hV : 𝓡.category (definingRep 1 two two_sq_ne_one),
        let σ : Module.End ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ)) := 𝓡.braiding _ _ hV hV
        let e : Fin 2 → Fin 2 → ℚ := fun i => Pi.single i 1
        σ (e 0 ⊗ₜ[ℚ] e 0) = (2 : ℚ) • (e 0 ⊗ₜ[ℚ] e 0) ∧
          σ (e 0 ⊗ₜ[ℚ] e 1) = (1 / 2 : ℚ) • (e 1 ⊗ₜ[ℚ] e 0) ∧
          σ (e 1 ⊗ₜ[ℚ] e 0) = (1 / 2 : ℚ) • (e 0 ⊗ₜ[ℚ] e 1) + (15 / 8 : ℚ) • (e 1 ⊗ₜ[ℚ] e 0) ∧
          (σ - (2 : ℚ) • 1) * (σ + (1 / 8 : ℚ) • 1) = 0 := by
  obtain ⟨𝓡, hL, h⟩ := exists_isStandard (m := 1) two_pow_ne_one
  refine ⟨𝓡, hL, h.1, category_definingRep h two_sq_ne_one, ?_⟩
  intro σ e
  have hσ : ∀ i j, σ (e i ⊗ₜ[ℚ] e j) = ((two⁻¹ : ℚˣ) : ℚ) •
      ((if i = j then ((two ^ (1 + 1) : ℚˣ) : ℚ) else 1) • (e j ⊗ₜ[ℚ] e i) +
        (if j < i then ((two ^ (1 + 1) : ℚˣ) : ℚ) - ((two ^ (1 + 1) : ℚˣ) : ℚ)⁻¹ else 0) •
          (e i ⊗ₜ[ℚ] e j)) := fun i j => by
    have h' := TypeAVector.vectorBraiding_apply (Pi.basisFun ℚ (Fin 2)) ((two⁻¹ : ℚˣ) : ℚ)
      ((two ^ (1 + 1) : ℚˣ) : ℚ) i j
    simp only [Pi.basisFun_apply] at h'
    exact (LinearMap.congr_fun (braiding_definingRep h two_sq_ne_one) _).trans h'
  have hH : (σ - ((two ^ 1 : ℚˣ) : ℚ) • 1) * (σ + (((two ^ (1 + 2))⁻¹ : ℚˣ) : ℚ) • 1) = 0 :=
    braiding_hecke h two_sq_ne_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hσ]
    simp [two, smul_smul]
    norm_num
  · rw [hσ]
    simp [two]
  · rw [hσ]
    simp [two, smul_smul]
    norm_num
  · simpa [two, show (2 : ℚ) ^ 3 = 8 by norm_num] using hH

/-- The usual quantum group of `sl₂`, with one generator `K` and no square root of `K`, at `q = 2`.
Its modules of type 1 separate its elements and have a ribbon structure, but there are no
L-operators: for the two-dimensional module the element `(ρ ⊗ id) R` would contain a square root of
`K`. -/
theorem exists_isEmpty_lOperators :
    ∃ 𝓡 : RibbonCompletion ℚ (Uq ℚ (two ^ (1 + 1)) (RootDatum.rootLattice (CartanDatum.typeA 1))),
      𝓡.HasEnoughModules ∧ (∃ V, 𝓡.category V ∧ Module.finrank ℚ V.V = 2 ∧
        V.ρ (Uq.E ℚ _ _ 0) ≠ 0) ∧ IsEmpty 𝓡.LOperators := by
  obtain ⟨𝓡, -, h⟩ := exists_isStandard (m := 1) two_pow_ne_one
  have hsep : 𝓡.HasEnoughModules := fun x hx =>
    FurtherTheory.RibbonCompletion.eq_zero_of_forall_isTypeOne_slN two_pow_ne_one fun W hW =>
      hx W ((h.1 W).2 hW)
  have hV := category_definingRep h two_sq_ne_one
  have hv : IsHighestVector 1 two (definingRep 1 two two_sq_ne_one)
      (fun i => (if (0 : Fin 2) = i.castSucc then 1 else 0) - if (0 : Fin 2) = i.succ then 1 else 0)
      (Pi.single 0 1) :=
    ⟨isWeightVector_single 1 two two_sq_ne_one 0, fun i =>
      ((definingRep_ρ_apply 1 two two_sq_ne_one 0).1 i).trans (if_neg (Fin.succ_ne_zero i).symm)⟩
  refine ⟨usualSlTwo two_pow_ne_one h, usualSlTwo_hasEnoughModules two_pow_ne_one h hsep,
    ⟨_, usualSlTwo_category two_pow_ne_one h hV, Module.finrank_fin_fun ℚ, fun hE => ?_⟩,
    usualSlTwo_isEmpty_lOperators two_pow_ne_one h hsep hV hv
      ((Pi.single_eq_zero_iff (i := (0 : Fin 2))).not.2 (one_ne_zero (α := ℚ))) (by simp)⟩
  have e : usualInclusion 1 (two ^ (1 + 1)) (Uq.E ℚ _ _ 0) =
      CartanDatum.simplyConnectedQuantumGroup.E _ ℚ _ 0 := Uq.ofRootLattice_E _ _ 0
  have h₁ := (definingRep_ρ_apply 1 two two_sq_ne_one 1).1 0
  rw [← e] at h₁
  have h₂ := congrFun (h₁.symm.trans (LinearMap.congr_fun hE (Pi.single 1 1))) 0
  rw [if_pos (show (1 : Fin 2) = Fin.succ 0 from rfl)] at h₂
  exact one_ne_zero (α := ℚ) h₂

end SlTwo

end Hopf.RibbonCompletion.Sanity

namespace Supplements.RibbonCompletion

universe u v

open TensorProduct Hopf Hopf.RibbonCompletion
open scoped Coalgebra

section DrinfeldElement

open scoped Coalgebra

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

/-- An invariant pairing of two modules is a homomorphism from the first to the dual of the
second. -/
private theorem isRepHom_curry {V X : Type*} [AddCommGroup V] [Module k V] [AddCommGroup X]
    [Module k X] {ρ : U →ₐ[k] Module.End k V} {σ : U →ₐ[k] Module.End k X} {B : V ⊗[k] X →ₗ[k] k}
    (hB : IsRepHom (tensorRep ρ σ) (trivialRep k U) B) :
    IsRepHom ρ (dualRep σ) (TensorProduct.curry B) := fun x => by
  refine LinearMap.ext fun v => LinearMap.ext fun f => ?_
  let A := (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.map ρ σ)
  have hA (a b : U) : A (a ⊗ₜ[k] b) (v ⊗ₜ[k] f) = ρ a v ⊗ₜ[k] σ b f := rfl
  have key (a b : U) : B (A (Coalgebra.comul a * 1 ⊗ₜ[k] b) (v ⊗ₜ[k] f)) =
      Coalgebra.counit (R := k) a * B (v ⊗ₜ[k] σ b f) := by
    have h := LinearMap.congr_fun (hB a) (v ⊗ₜ[k] σ b f)
    rw [map_mul, Module.End.mul_apply, hA, map_one, Module.End.one_apply]
    exact h
  have h := congrArg (fun t => B (A t (v ⊗ₜ[k] f))) (sum_comul_mul_tmul_antipode (k := k) x)
  simp only [map_sum, LinearMap.sum_apply, key] at h
  have h' := congrArg (fun y => B (v ⊗ₜ[k] σ (HopfAlgebra.antipode k y) f))
    (Coalgebra.sum_counit_smul (ℛ k x))
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, tmul_sum, tmul_smul,
    smul_eq_mul] at h'
  refine Eq.trans ?_ (h.symm.trans h')
  rw [hA, map_one]
  rfl

/-- The source's law `ν² = u S(u)`, for the Drinfeld element `u = ∑ S(b) a` of `R = ∑ a ⊗ b`. It
acts on every module `W` of the class: `f (u w) = ∑ (b f) (a w)` is the evaluation after the
braiding of `W` with its dual. The element `S(u)` acts on `W` as the transpose of `u` on the
dual. -/
theorem exists_ribbon_sq (𝓡 : RibbonCompletion k U) :
    ∃ u : ∀ W, 𝓡.category W → Module.End k W.V,
      (∀ W hW (w : W.V) (f : Module.Dual k W.V), f (u W hW w) =
        contractLeft k W.V (𝓡.braiding W W.dual hW (𝓡.dual_mem W hW) (w ⊗ₜ[k] f))) ∧
      ∀ W hW (w : W.V) (f : Module.Dual k W.V),
        f ((𝓡.ribbon W hW).val ((𝓡.ribbon W hW).val w)) =
          contractLeft k W.V (u W.dual (𝓡.dual_mem W hW) f ⊗ₜ[k] u W hW w) := by
  let B (W : FDRep k U) (hW : 𝓡.category W) : W.V ⊗[k] Module.Dual k W.V →ₗ[k] k :=
    contractLeft k W.V ∘ₗ 𝓡.braiding W W.dual hW (𝓡.dual_mem W hW)
  have hB W hW : IsRepHom (tensorRep W.ρ W.dual.ρ) (trivialRep k U) (B W hW) :=
    (isRepHom_contractLeft W.ρ).comp (𝓡.isRepHom_braidingEquiv W W.dual hW (𝓡.dual_mem W hW))
  let u (W : FDRep k U) (hW : 𝓡.category W) : Module.End k W.V :=
    (Module.evalEquiv k W.V).symm.toLinearMap ∘ₗ TensorProduct.curry (B W hW)
  have hu W hW (w : W.V) (f : Module.Dual k W.V) : f (u W hW w) = B W hW (w ⊗ₜ[k] f) :=
    Module.apply_evalEquiv_symm_apply k W.V f _
  refine ⟨u, hu, fun W hW w f => ?_⟩
  have hd := 𝓡.dual_mem W hW
  have hT := 𝓡.tensor_mem W.dual W hd hW
  have h₁ : contractLeft k W.V (u W.dual hd f ⊗ₜ[k] u W hW w) =
      B W.dual hd (f ⊗ₜ[k] TensorProduct.curry (B W hW) w) :=
    (hu W hW w _).trans (hu W.dual hd f (TensorProduct.curry (B W hW) w))
  have h₂ : B W.dual hd (f ⊗ₜ[k] TensorProduct.curry (B W hW) w) =
      B W hW (𝓡.braiding W.dual W hd hW (f ⊗ₜ[k] w)) := by
    have h := LinearMap.congr_fun (Sanity.braiding_natural 𝓡 hd hd hW (𝓡.dual_mem _ hd)
      (f := LinearMap.id) (fun _ => rfl) (isRepHom_curry (hB W hW))) (f ⊗ₜ[k] w)
    have e : contractLeft k (Module.Dual k W.V) ∘ₗ
        TensorProduct.map (TensorProduct.curry (B W hW)) LinearMap.id = B W hW :=
      TensorProduct.ext' fun _ _ => rfl
    exact (congrArg (contractLeft k (Module.Dual k W.V)) h.symm).trans (LinearMap.congr_fun e _)
  have h₃ := LinearMap.congr_fun (𝓡.ribbon_natural _ _ hT 𝓡.trivial_mem _
    (isRepHom_contractLeft W.ρ)) (𝓡.braiding W W.dual hW hd (𝓡.braiding W.dual W hd hW (f ⊗ₜ[k] w)))
  rw [𝓡.ribbon_trivial] at h₃
  have h₄ := LinearMap.congr_fun (𝓡.ribbon_tensor W.dual W hd hW) (f ⊗ₜ[k] w)
  rw [h₁, h₂]
  refine Eq.trans ?_ h₃
  refine Eq.trans ?_ (congrArg (contractLeft k W.V) h₄).symm
  exact (LinearMap.congr_fun (LinearMap.congr_fun (𝓡.ribbon_dual W hW) f)
    ((𝓡.ribbon W hW).val w)).symm

end DrinfeldElement

section EnoughModules

/-- For the class of all finite-dimensional modules the condition is the one of the source: the
common annihilator of the finite-dimensional modules is zero. -/
theorem hasEnoughModules_iff_of_forall_category {k : Type u} {U : Type v} [Field k] [Ring U]
    [HopfAlgebra k U] (𝓡 : RibbonCompletion k U) (hall : ∀ W, 𝓡.category W) :
    𝓡.HasEnoughModules ↔ ∀ x : U, (∀ W : FDRep k U, W.ρ x = 0) → x = 0 :=
  forall_congr' fun _ => imp_congr_left (forall_congr' fun W => ⟨fun h => h (hall W), fun h _ => h⟩)

/-- For every class the condition implies the one for all finite-dimensional modules. -/
theorem eq_zero_of_hasEnoughModules {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]
    {𝓡 : RibbonCompletion k U} (h : 𝓡.HasEnoughModules) {x : U}
    (hx : ∀ W : FDRep k U, W.ρ x = 0) : x = 0 :=
  h x fun W _ => hx W

/-- There are enough modules exactly when the pairing of `U` with the matrix coefficients of the
modules of the class has no kernel in `U`. -/
theorem hasEnoughModules_iff_coefficients {k : Type u} {U : Type v} [Field k] [Ring U]
    [HopfAlgebra k U] (𝓡 : RibbonCompletion k U) : 𝓡.HasEnoughModules ↔ ∀ x : U,
      (∀ W, 𝓡.category W → ∀ (f : Module.Dual k W.V) (w : W.V), f (W.ρ x w) = 0) → x = 0 :=
  forall_congr' fun _ => imp_congr_left (forall₂_congr fun W _ =>
    ⟨fun h f w => by rw [h]; simp, fun h => LinearMap.ext fun w =>
      (Module.forall_dual_apply_eq_zero_iff k _).1 fun f => h f w⟩)

open QuantumGroup in
/-- If `q` is not a root of unity, the modules of type 1 over `U_t(sl_N)`, `t = q ^ N`, separate its
elements, and they have a ribbon structure with L-operators. -/
theorem exists_hasEnoughModules_slN {k : Type u} [Field k] {m : ℕ} {q : kˣ}
    (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) :
    ∃ 𝓡 : RibbonCompletion k (SlN.Algebra m (q ^ (m + 1))),
      (∀ W, 𝓡.category W ↔ SlN.IsTypeOne m q W) ∧ 𝓡.HasEnoughModules ∧
        Nonempty 𝓡.LOperators := by
  obtain ⟨𝓡, hL, h⟩ := SlN.exists_isStandard (m := m) hq
  exact ⟨𝓡, h.1, fun x hx => FurtherTheory.RibbonCompletion.eq_zero_of_forall_isTypeOne_slN hq
    fun W hW => hx W ((h.1 W).2 hW), hL⟩

/-- The finite-dimensional modules over the group algebra of `ℤ` separate its elements, although
none of them is faithful. -/
theorem exists_hasEnoughModules_not_injective :
    ∃ 𝓡 : RibbonCompletion ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)),
      (∀ W, 𝓡.category W) ∧ 𝓡.HasEnoughModules ∧ ∀ W, 𝓡.category W → ¬ Function.Injective W.ρ := by
  refine ⟨Sanity.trivialCompletion _ _, fun _ => trivial, fun x hx => ?_, fun W _ hW => ?_⟩
  · let b := MonoidAlgebra.basis (Multiplicative ℤ) ℚ
    let f : Multiplicative ℤ → ℚˣ →* ℚ := fun i => (Units.coeHom ℚ).comp (zpowGroupHom i.toAdd)
    let φ (t : ℚˣ) : MonoidAlgebra ℚ (Multiplicative ℤ) →ₐ[ℚ] ℚ :=
      MonoidAlgebra.lift ℚ ℚ _ ((Units.coeHom ℚ).comp (zpowersHom ℚˣ t))
    have hf : Function.Injective f := fun i j hij => by
      have h : (2 : ℚ) ^ i.toAdd = 2 ^ j.toAdd := by
        simpa [f] using DFunLike.congr_fun hij (Units.mk0 2 two_ne_zero)
      exact Multiplicative.toAdd.injective (zpow_right_injective₀ two_pos (by norm_num) h)
    refine b.repr.map_eq_zero_iff.1 (linearIndependent_iff.1
      ((linearIndependent_monoidHom ℚˣ ℚ).comp f hf) _ (funext fun t => ?_))
    have h : φ t x = 0 := by
      simpa using LinearMap.congr_fun (hx ⟨ℚ, (Algebra.lmul ℚ ℚ).comp (φ t)⟩ trivial) (1 : ℚ)
    rw [← b.linearCombination_repr x] at h
    refine (Finsupp.apply_linearCombination ℚ (LinearMap.proj t : (ℚˣ → ℚ) →ₗ[ℚ] ℚ) _ _).trans
      (Eq.trans (congrArg (Finsupp.linearCombination ℚ · _) (funext fun i => ?_))
        ((Finsupp.apply_linearCombination ℚ (φ t).toLinearMap b _).symm.trans h))
    simp [φ, b, f]
  · have := FiniteDimensional.of_injective W.ρ.toLinearMap hW
    have := (MonoidAlgebra.basis (Multiplicative ℤ) ℚ).linearIndependent.finite
    exact not_finite (Multiplicative ℤ)

/-- Over the field with two elements the additive group of the rationals acts trivially on every
finite-dimensional module, because each of its elements has roots of every order. So its group
algebra does not have enough modules, even if the class is that of all finite-dimensional ones. -/
theorem exists_forall_category_not_hasEnoughModules :
    ∃ 𝓡 : RibbonCompletion (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative ℚ)),
      (∀ W, 𝓡.category W) ∧ ¬ 𝓡.HasEnoughModules := by
  refine ⟨Sanity.trivialCompletion _ _, fun _ => trivial, fun h => ?_⟩
  let g := MonoidAlgebra.of (ZMod 2) (Multiplicative ℚ)
  refine one_ne_zero (α := ℚ) (Multiplicative.ofAdd.injective (MonoidAlgebra.of_injective
    (sub_eq_zero.1 (h (g (Multiplicative.ofAdd 1) - g 1) fun W _ => ?_))))
  have := Module.finite_of_finite (ZMod 2) (M := W.V)
  have : Finite (Module.End (ZMod 2) W.V) := DFunLike.finite _
  let φ : Multiplicative ℚ →* (Module.End (ZMod 2) W.V)ˣ := (W.ρ.toMonoidHom.comp g).toHomUnits
  have hN : (Nat.card (Module.End (ZMod 2) W.V)ˣ : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have e : φ (Multiplicative.ofAdd 1) = 1 := by
    rw [show Multiplicative.ofAdd (1 : ℚ) = Multiplicative.ofAdd
      ((Nat.card (Module.End (ZMod 2) W.V)ˣ : ℚ)⁻¹) ^ Nat.card (Module.End (ZMod 2) W.V)ˣ by
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_inv_cancel₀ hN], map_pow, pow_card_eq_one']
  rw [map_sub, map_one g, map_one W.ρ, sub_eq_zero]
  exact congrArg Units.val e

end EnoughModules

section LOperators

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)

/-- If `R` is the action of an invertible element of `U ⊗ U`, there are L-operators exactly when the
modules of the class separate the elements of `U`. -/
theorem nonempty_lOperators_iff (R : (U ⊗[k] U)ˣ)
    (hR : ∀ V W hV hW, (𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) =
      FDRep.tensorAction V W R) : Nonempty 𝓡.LOperators ↔ 𝓡.HasEnoughModules :=
  ⟨fun ⟨_⟩ => LOperators.hasEnoughModules, fun h => ⟨lOperatorsOfActing h
    (fun V _ => Units.map (OfRibbonElement.leg V).toMonoidHom R)
    (fun V _ => Units.map ((OfRibbonElement.leg V).comp
      (Algebra.TensorProduct.comm k U U).toAlgHom).toMonoidHom R)
    (fun V W _ _ => (OfRibbonElement.actOn_leg V W R.val).trans (hR V W _ _).symm)
    fun V W hV hW => (OfRibbonElement.actOn_leg V W _).trans
      ((OfRibbonElement.conj_tensorAction V W R.val).symm.trans
        (congrArg (TensorProduct.comm k W.V V.V).conj (hR W V hW hV)).symm)⟩⟩

/-- On the trivial modules `R = 1` acts as the element `1`, but if some `x ≠ 0` has counit zero, it
also acts as `1 + 1 ⊗ x`. So there are no L-operators. -/
theorem exists_isEmpty_lOperators_of_counit {x : U} (hx : Coalgebra.counit (R := k) x = 0)
    (hx0 : x ≠ 0) : ∃ 𝓡 : RibbonCompletion k U,
      (∀ V W hV hW, (𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) = 1) ∧
      IsEmpty 𝓡.LOperators :=
  ⟨trivialModules k U, fun _ _ _ _ => rfl, ⟨fun _ => hx0 (LOperators.hasEnoughModules
    (𝓡 := trivialModules k U) x fun W hW => by rw [hW x, hx, zero_smul])⟩⟩

variable [𝓡.LOperators] (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)

/-- The axioms of a universal R-matrix for the L-operator `L_V = (ρ_V ⊗ id) R`: `L_V Δ(x) = Δᵒᵖ(x)
L_V`, `L_{V ⊗ W} = L_V L_W` on the two factors, and `(id ⊗ Δ) L_V` is the product of `L_V` in the
last and in the middle factor. -/
theorem lPlus_isUniversal (x : U) :
    (𝓡.lPlus V hV).val * Algebra.TensorProduct.map V.ρ (AlgHom.id k U) (Coalgebra.comul x) =
        Algebra.TensorProduct.map V.ρ (AlgHom.id k U)
          (TensorProduct.comm k U U (Coalgebra.comul x)) * (𝓡.lPlus V hV).val ∧
      (𝓡.lPlus (V.tensor W) (𝓡.tensor_mem V W hV hW)).val =
        firstLeg k V.V W.V U (𝓡.lPlus V hV).val * secondLeg k V.V W.V U (𝓡.lPlus W hW).val ∧
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V)) (Bialgebra.comulAlgHom k U)
          (𝓡.lPlus V hV).val =
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V))
            (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U) (𝓡.lPlus V hV).val *
          Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V))
            (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U) (𝓡.lPlus V hV).val :=
  ⟨𝓡.lPlus_comul V hV x, 𝓡.lPlus_tensor V W hV hW, 𝓡.comul_lPlus V hV⟩

/-- The exchange relation `R₁₂ L₁ L₂ = L₂ L₁ R₁₂` of the L-operators `L = (ρ ⊗ id) R`. -/
theorem rMatrix_mul_lPlus :
    (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] (1 : U) *
        (firstLeg k V.V W.V U (𝓡.lPlus V hV).val * secondLeg k V.V W.V U (𝓡.lPlus W hW).val) =
      secondLeg k V.V W.V U (𝓡.lPlus W hW).val * firstLeg k V.V W.V U (𝓡.lPlus V hV).val *
        (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] (1 : U) :=
  rMatrix_mul_lPlus_mul_lPlus 𝓡 V W hV hW

/-- The inverse of `lMinus V` acts as the inverse of `R₂₁`. -/
theorem actOn_lMinus_inv :
    actOn k V.V U W.ρ ((𝓡.lMinus V hV)⁻¹ : (Module.End k V.V ⊗[k] U)ˣ) =
      ((𝓡.rMatrixSwap V W hV hW)⁻¹ : (Module.End k (V.V ⊗[k] W.V))ˣ) := by
  have h : Units.map (actOn k V.V U W.ρ).toMonoidHom (𝓡.lMinus V hV) = 𝓡.rMatrixSwap V W hV hW :=
    Units.ext (LOperators.actOn_lMinus V W hV hW)
  rw [← h, ← map_inv]
  rfl

end LOperators

section Monodromy

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  [𝓡.LOperators] (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)

/-- `(ρ_V ⊗ id) (R₂₁ R)` is the only element of `End V ⊗ U` that acts on `V ⊗ W` as the double
braiding for every module `W` of the class. -/
theorem eq_monodromy_iff (t : Module.End k V.V ⊗[k] U) : t = 𝓡.monodromy V hV ↔
    ∀ W hW, actOn k V.V U W.ρ t = 𝓡.braiding W V hW hV ∘ₗ 𝓡.braiding V W hV hW := by
  have h := Sanity.actOn_monodromy 𝓡 V
  exact ⟨fun e W hW => e ▸ h W hV hW, fun e => LOperators.hasEnoughModules.ext_of_actOn
    fun W hW => (e W hW).trans (h W hV hW).symm⟩

/-- The matrix `(ρ_V ⊗ id) (R₂₁ R)` does not depend on the ribbon element. -/
theorem monodromy_eq_of_rMatrix_eq (𝓢 : RibbonCompletion k U) [𝓢.LOperators]
    (hc : ∀ W, 𝓡.category W ↔ 𝓢.category W)
    (hR : ∀ V W hV hW, 𝓡.rMatrix V W hV hW = 𝓢.rMatrix V W ((hc V).1 hV) ((hc W).1 hW)) :
    𝓡.monodromy V hV = 𝓢.monodromy V ((hc V).1 hV) :=
  (eq_monodromy_iff 𝓢 V _ _).2 fun W hW => ((eq_monodromy_iff 𝓡 V hV _).1 rfl W ((hc W).2 hW)).trans
    (by simp only [braiding, hR])

/-- For every module `M` over `U`, of any dimension, `(ρ_V ⊗ id) (R₂₁ R)` acts on `V ⊗ M` as an
automorphism of modules. -/
theorem bijective_actOn_monodromy {M : Type*} [AddCommGroup M] [Module k M]
    (ρ : U →ₐ[k] Module.End k M) :
    Function.Bijective (actOn k V.V U ρ (𝓡.monodromy V hV)) ∧
      IsRepHom (tensorRep V.ρ ρ) (tensorRep V.ρ ρ) (actOn k V.V U ρ (𝓡.monodromy V hV)) := by
  refine ⟨(Module.End.isUnit_iff _).1 (((𝓡.lMinus V hV).isUnit.mul (𝓡.lPlus V hV).isUnit).map
    (actOn k V.V U ρ)), fun x => ?_⟩
  have h := (commute_monodromy_comul V hV x).map (actOn k V.V U ρ)
  rw [actOn_map] at h
  exact h.symm

/-- Rosso's map is multiplicative for the braided product of matrix coefficients: the matrix of
`V ⊗ W` is made of those of `V` and `W`. -/
theorem monodromy_fusion :
    firstLeg k V.V W.V U (𝓡.monodromy V hV) * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] (1 : U) *
        secondLeg k V.V W.V U (𝓡.monodromy W hW) =
      (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 *
        𝓡.monodromy (V.tensor W) (𝓡.tensor_mem V W hV hW) :=
  𝓡.isFusionFamily_monodromy.fusion V W hV hW

/-- The matrices `(ρ ⊗ id) (R₂₁ R)` satisfy the reflection equation. -/
theorem monodromy_reflection :
    (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] (1 : U) * firstLeg k V.V W.V U (𝓡.monodromy V hV) *
        (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 * secondLeg k V.V W.V U (𝓡.monodromy W hW) =
      secondLeg k V.V W.V U (𝓡.monodromy W hW) * (𝓡.rMatrixSwap V W hV hW).val ⊗ₜ[k] 1 *
        firstLeg k V.V W.V U (𝓡.monodromy V hV) * (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 :=
  𝓡.isFusionFamily_monodromy.reflection V W hV hW

end Monodromy

section Matrices

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

variable (k U) in
/-- Matrices over `U` as elements of `End V ⊗ U`, for `V = k²`. -/
def matrixEquiv : Matrix (Fin 2) (Fin 2) U ≃ₐ[k] Module.End k (Fin 2 → k) ⊗[k] U :=
  (matrixEquivTensor (Fin 2) k U).trans ((Algebra.TensorProduct.comm k U _).trans
    (Algebra.TensorProduct.congr Matrix.toLinAlgEquiv' AlgEquiv.refl))

private theorem matrixEquiv_symm_tmul (f : Module.End k (Fin 2 → k)) (x : U) (i j : Fin 2) :
    (matrixEquiv k U).symm (f ⊗ₜ[k] x) i j = f (Pi.single j 1) i • x := by
  change (matrixEquivTensor (Fin 2) k U).symm (x ⊗ₜ[k] Matrix.toLinAlgEquiv'.symm f) i j = _
  rw [matrixEquivTensor_apply_symm, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    ← Algebra.commutes, ← Algebra.smul_def]
  rfl

private theorem matrixEquiv_symm_map (ρ : U →ₐ[k] Module.End k (Fin 2 → k)) (a b c d : U)
    (i j : Fin 2) : (matrixEquiv k U).symm (Algebra.TensorProduct.map ρ (AlgHom.id k U)
      (a ⊗ₜ[k] b + c ⊗ₜ[k] d)) i j = ρ a (Pi.single j 1) i • b + ρ c (Pi.single j 1) i • d := by
  rw [map_add, map_add, Matrix.add_apply, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, matrixEquiv_symm_tmul, matrixEquiv_symm_tmul]
  rfl

/-- A column of a matrix over `U`, from its action on the modules of a class that separates the
elements of `U`. -/
private theorem matrixEquiv_symm_apply {𝓡 : RibbonCompletion k U} (h : 𝓡.HasEnoughModules)
    {T : Module.End k (Fin 2 → k) ⊗[k] U} {j : Fin 2} {x : U}
    (hT : ∀ W, 𝓡.category W → ∀ w : W.V, actOn k (Fin 2 → k) U W.ρ T (Pi.single j 1 ⊗ₜ[k] w) =
      Pi.single j 1 ⊗ₜ[k] W.ρ x w) (i : Fin 2) :
    (matrixEquiv k U).symm T i j = if i = j then x else 0 := by
  have e (T : Module.End k (Fin 2 → k) ⊗[k] U) (W : FDRep k U) (w : W.V) :
      W.ρ ((matrixEquiv k U).symm T i j) w = TensorProduct.lid k W.V
        ((LinearMap.proj i : (Fin 2 → k) →ₗ[k] k).rTensor W.V
          (actOn k (Fin 2 → k) U W.ρ T (Pi.single j 1 ⊗ₜ[k] w))) := by
    induction T using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, Matrix.add_apply, LinearMap.add_apply, ha, hb]
    | tmul f x => simp [matrixEquiv_symm_tmul, actOn_tmul]
  refine sub_eq_zero.1 (h _ fun W hW => LinearMap.ext fun w => ?_)
  rw [map_sub, LinearMap.sub_apply, e, hT W hW, LinearMap.rTensor_tmul,
    TensorProduct.lid_tmul, LinearMap.proj_apply, Pi.single_apply]
  split_ifs <;> simp

variable (𝓡 : RibbonCompletion k U) [𝓡.LOperators] (ρ : U →ₐ[k] Module.End k (Fin 2 → k))
  (hV : 𝓡.category ⟨Fin 2 → k, ρ⟩) {s : k}

private theorem lPlus_eq_matrix {F K₁ K₂ : U}
    (hF : Coalgebra.comul (R := k) F = F ⊗ₜ[k] 1 + K₂ ⊗ₜ[k] F)
    (h₀ : ρ F (Pi.single 0 1) = Pi.single 1 1) (h₁ : ρ F (Pi.single 1 1) = 0)
    (h₂ : ρ K₂ (Pi.single 0 1) = s • Pi.single 0 1)
    (hR : ∀ W hW (w : W.V), (𝓡.rMatrix _ W hV hW).val (Pi.single 0 1 ⊗ₜ[k] w) =
      Pi.single 0 1 ⊗ₜ[k] W.ρ K₁ w) :
    (𝓡.lPlus _ hV).val = matrixEquiv k U !![K₁, F * K₁ - s • (K₁ * F); 0, K₂ * K₁] := by
  have hP := matrixEquiv_symm_apply (LOperators.hasEnoughModules (𝓡 := 𝓡))
    (T := (𝓡.lPlus _ hV).val) (j := 0) (x := K₁) fun W hW w =>
      (LinearMap.congr_fun (LOperators.actOn_lPlus _ W hV hW) _).trans (hR W hW w)
  have e := congrArg (matrixEquiv k U).symm (𝓡.lPlus_comul _ hV F)
  rw [hF, map_mul, map_mul, map_add (TensorProduct.comm k U U), TensorProduct.comm_tmul,
    TensorProduct.comm_tmul] at e
  rw [← AlgEquiv.symm_apply_eq]
  have e₀ := congrFun (congrFun e 0) 0
  have e₁ := congrFun (congrFun e 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, matrixEquiv_symm_map] at e₀ e₁
  rw [hP, hP, h₀, h₁, h₂, map_one] at e₀ e₁
  simp at e₀ e₁
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact hP 0
  · exact eq_sub_of_add_eq' e₀
  · exact hP 1
  · exact e₁

private theorem lMinus_eq_matrix {E K₁ K₂ : U}
    (hE : Coalgebra.comul (R := k) E = E ⊗ₜ[k] K₂ + 1 ⊗ₜ[k] E)
    (h₀ : ρ E (Pi.single 0 1) = 0) (h₁ : ρ E (Pi.single 1 1) = Pi.single 0 1)
    (h₂ : ρ K₂ (Pi.single 1 1) = s • Pi.single 1 1)
    (hR : ∀ W hW (w : W.V), (𝓡.rMatrix W _ hW hV).val (w ⊗ₜ[k] Pi.single 1 1) =
      W.ρ K₁ w ⊗ₜ[k] Pi.single 1 1) :
    (𝓡.lMinus _ hV).val = matrixEquiv k U !![K₂ * K₁, 0; E * K₁ - s • (K₁ * E), K₁] := by
  have hP := matrixEquiv_symm_apply (LOperators.hasEnoughModules (𝓡 := 𝓡))
    (T := (𝓡.lMinus _ hV).val) (j := 1) (x := K₁) fun W hW w =>
      (LinearMap.congr_fun (LOperators.actOn_lMinus _ W hV hW) _).trans
        (congrArg (TensorProduct.comm k W.V _) (hR W hW w))
  have e := congrArg (matrixEquiv k U).symm (𝓡.lMinus_comul _ hV E)
  rw [hE, map_mul, map_mul, map_add (TensorProduct.comm k U U), TensorProduct.comm_tmul,
    TensorProduct.comm_tmul] at e
  rw [← AlgEquiv.symm_apply_eq]
  have e₀ := congrFun (congrFun e 0) 1
  have e₁ := congrFun (congrFun e 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, matrixEquiv_symm_map] at e₀ e₁
  rw [hP, hP, h₀, h₁, h₂, map_one] at e₀ e₁
  simp at e₀ e₁
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact e₀
  · exact hP 0
  · exact eq_sub_of_add_eq e₁
  · exact hP 1

end Matrices

section SlTwo

open QuantumGroup QuantumGroup.SlN CartanDatum.simplyConnectedQuantumGroup

variable {k : Type u} [Field k] {q : kˣ} {𝓡 : RibbonCompletion k (SlN.Algebra 1 (q ^ (1 + 1)))}
  [𝓡.LOperators] (h : IsStandard 1 q 𝓡) (hq : (q ^ (1 + 1)) ^ 2 ≠ 1)

private theorem root_eq : (CartanDatum.typeA 1).weightDatum.root 0 = (2 : Fin 1 → ℤ) :=
  funext fun i => by fin_cases i; rfl

private theorem pairing_eq (x : Fin 1 → ℤ) :
    (CartanDatum.typeA 1).weightDatum.pairing 0 x = x 0 := by
  simp [CartanDatum.weightDatum, LatticeDatum.weightLattice, CartanDatum.typeA, CartanDatum.ofSymm]

/-- The L-operator `(ρ_V ⊗ id) R` of the module `V = k²` over `U_t(sl_2)`, `t = q²`, is the matrix
with the rows `K_ω`, `(1 - t⁻²) F K_ω` and `0`, `K_ω⁻¹`, for the fundamental weight `ω`. -/
theorem lPlus_slTwo :
    (𝓡.lPlus (definingRep 1 q hq) (category_definingRep h hq)).val =
      matrixEquiv k (SlN.Algebra 1 (q ^ (1 + 1)))
        !![K _ k _ 1, (1 - ((q : k) ^ 4)⁻¹) • (F _ k _ 0 * K _ k _ 1); 0, K _ k _ (-1)] := by
  have hV := category_definingRep h hq
  have hF : Coalgebra.comul (R := k) (F (CartanDatum.typeA 1) k (q ^ (1 + 1)) 0) =
      F _ k _ 0 ⊗ₜ[k] 1 + K _ k _ (-2) ⊗ₜ[k] F _ k _ 0 :=
    (Uq.comul_F 0 : _).trans (congrArg (fun x => F _ k _ 0 ⊗ₜ[k] 1 + K _ k _ (-x) ⊗ₜ[k] F _ k _ 0)
      root_eq)
  have hv : IsHighestVector 1 q (definingRep 1 q hq) 1 (Pi.single 0 1) := by
    refine ⟨?_, fun i => ((definingRep_ρ_apply 1 q hq 0).1 i).trans
      (if_neg (Fin.succ_ne_zero i).symm)⟩
    have h := isWeightVector_single 1 q hq 0
    rwa [show (fun i : Fin 1 => (if (0 : Fin 2) = i.castSucc then (1 : ℤ) else 0) -
      if (0 : Fin 2) = i.succ then 1 else 0) = 1 by decide] at h
  refine (lPlus_eq_matrix 𝓡 (definingRep 1 q hq).ρ hV hF
    ((definingRep_ρ_apply 1 q hq 0).2.1 0) ((definingRep_ρ_apply 1 q hq 1).2.1 0)
    ((definingRep_ρ_apply 1 q hq 0).2.2 (-2)) fun W hW w =>
      (h.2.1 _ W hV hW (Pi.single 0 1) w).1 1 hv).trans (congrArg _ ?_)
  have hs : ((q ^ TypeAVector.weightExp (0 : Fin 2) (-2) : kˣ) : k) *
      (((q ^ (1 + 1)) ^ (-1 : ℤ) : kˣ) : k) = ((q : k) ^ 4)⁻¹ := by
    rw [← Units.val_mul, ← Units.val_pow_eq_pow_val, ← Units.val_inv_eq_inv_val,
      show TypeAVector.weightExp (0 : Fin 2) (-2) = -2 by simp [TypeAVector.weightExp]]
    congr 1
    group
  rw [Uq.K_mul_F, Uq.K_mul_K, pairing_eq, smul_smul, Pi.one_apply, hs, sub_smul, one_smul]
  rfl

/-- The L-operator `(ρ_V ⊗ id) R₂₁` of the module `V = k²` over `U_t(sl_2)`, `t = q²`, is the matrix
with the rows `K_ω`, `0` and `(1 - t⁻²) E K_ω⁻¹`, `K_ω⁻¹`. -/
theorem lMinus_slTwo :
    (𝓡.lMinus (definingRep 1 q hq) (category_definingRep h hq)).val =
      matrixEquiv k (SlN.Algebra 1 (q ^ (1 + 1)))
        !![K _ k _ 1, 0; (1 - ((q : k) ^ 4)⁻¹) • (E _ k _ 0 * K _ k _ (-1)), K _ k _ (-1)] := by
  have hV := category_definingRep h hq
  have hE : Coalgebra.comul (R := k) (E (CartanDatum.typeA 1) k (q ^ (1 + 1)) 0) =
      E _ k _ 0 ⊗ₜ[k] K _ k _ 2 + 1 ⊗ₜ[k] E _ k _ 0 :=
    (Uq.comul_E 0 : _).trans (congrArg (fun x => E _ k _ 0 ⊗ₜ[k] K _ k _ x + 1 ⊗ₜ[k] E _ k _ 0)
      root_eq)
  have hv : IsLowestVector 1 q (definingRep 1 q hq) (-1) (Pi.single 1 1) := by
    refine ⟨?_, fun i => ((definingRep_ρ_apply 1 q hq 1).2.1 i).trans
      (if_neg (by decide +revert))⟩
    have h := isWeightVector_single 1 q hq 1
    rwa [show (fun i : Fin 1 => (if (1 : Fin 2) = i.castSucc then (1 : ℤ) else 0) -
      if (1 : Fin 2) = i.succ then 1 else 0) = -1 by decide] at h
  refine (lMinus_eq_matrix 𝓡 (definingRep 1 q hq).ρ hV hE
    ((definingRep_ρ_apply 1 q hq 0).1 0) ((definingRep_ρ_apply 1 q hq 1).1 0)
    ((definingRep_ρ_apply 1 q hq 1).2.2 2) fun W hW w =>
      (h.2.1 W _ hW hV w (Pi.single 1 1)).2 (-1) hv).trans (congrArg _ ?_)
  have hs : ((q ^ TypeAVector.weightExp (1 : Fin 2) 2 : kˣ) : k) *
      (((q ^ (1 + 1)) ^ (-1 : ℤ) : kˣ) : k) = ((q : k) ^ 4)⁻¹ := by
    rw [← Units.val_mul, ← Units.val_pow_eq_pow_val, ← Units.val_inv_eq_inv_val,
      show TypeAVector.weightExp (1 : Fin 2) 2 = -2 by simp [TypeAVector.weightExp]]
    congr 1
    group
  rw [Uq.K_mul_E, Uq.K_mul_K, pairing_eq, smul_smul, Pi.neg_apply, Pi.one_apply, hs, sub_smul,
    one_smul]
  rfl

/-- The matrix `(ρ_V ⊗ id) (R₂₁ R)` of the module `V = k²` over `U_t(sl_2)`, `t = q²`, has the rows
`K`, `c t⁻¹ F K` and `c E`, `c² t E F + K⁻¹`, with `c = 1 - t⁻²`. -/
theorem monodromy_slTwo :
    let t : k := (q : k) ^ 2
    let c : k := 1 - (t ^ 2)⁻¹
    𝓡.monodromy (definingRep 1 q hq) (category_definingRep h hq) =
      matrixEquiv k (SlN.Algebra 1 (q ^ (1 + 1)))
        !![K _ k _ 2, (c * t⁻¹) • (F _ k _ 0 * K _ k _ 2);
          c • E _ k _ 0, (c * (c * t)) • (E _ k _ 0 * F _ k _ 0) + K _ k _ (-2)] := by
  rw [monodromy, lPlus_slTwo h hq, lMinus_slTwo h hq]
  refine (map_mul (matrixEquiv k _) _ _).symm.trans (congrArg _ ?_)
  have hF (x y : Fin 1 → ℤ) : K _ k _ x * (F _ k _ 0 * K _ k _ y) =
      (((q ^ (1 + 1)) ^ (-x 0) : kˣ) : k) •
        (F (CartanDatum.typeA 1) k (q ^ (1 + 1)) 0 * K _ k _ (x + y)) := by
    rw [← mul_assoc, Uq.K_mul_F, smul_mul_assoc, mul_assoc, Uq.K_mul_K, pairing_eq]
  have h₀ : K (CartanDatum.typeA 1) k (q ^ (1 + 1)) (-1 + 1) = 1 := by
    rw [neg_add_cancel, K, Uq.K_zero]
  rw [Matrix.mul_fin_two]
  simp only [mul_zero, zero_mul, add_zero, mul_smul_comm, smul_mul_assoc, mul_assoc, hF,
    Uq.K_mul_K, h₀, mul_one, smul_smul]
  have h₁ : (((q ^ (1 + 1)) ^ (-(1 : Fin 1 → ℤ) 0) : kˣ) : k) = ((q : k) ^ 2)⁻¹ := by simp
  have h₂ : (((q ^ (1 + 1)) ^ (-(-1 : Fin 1 → ℤ) 0) : kˣ) : k) = (q : k) ^ 2 := by simp
  rw [h₁, h₂, show (q : k) ^ 4 = ((q : k) ^ 2) ^ 2 by rw [← pow_mul]]
  rfl

end SlTwo

end Supplements.RibbonCompletion

end
