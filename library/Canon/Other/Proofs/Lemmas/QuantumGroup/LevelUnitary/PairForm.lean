import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.SingularSpace
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.UnitaryRMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.WeylLetters
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Braiding
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Ribbon
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixWordIndependence
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylExtension

/-!
# The form of a product of two Weyl modules on singular vectors

At a parameter on the unit circle the product of the contravariant forms of two simple Weyl
modules, composed with the R-matrix, is invariant and nondegenerate. On the singular vectors of a
dominant weight its symmetry is the twist of that weight, and a singular vector seen by a map to
the Weyl module of its weight pairs non-trivially with another one.

## Main definitions

* `Canon.LusztigSpecialisation.weylPairForm`

## Main results

* `Canon.LusztigSpecialisation.exists_singular_apply_ne_zero`
* `Canon.LusztigSpecialisation.weylPairForm_properties`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct ComplexConjugate

namespace Canon.LusztigSpecialisation

open FinDimModule (IsInvariantPairing flipPairing FormObject lin lin_inv_lin_hom braidMap)

variable {I : Type} [Fintype I] {D : CartanDatum I} {ζ : ℂˣ}
  (hζ : conj (ζ : ℂ) = ((ζ⁻¹ : ℂˣ) : ℂ))

omit [Fintype I] in
/-- A vector seen by a map to the Weyl module of its weight pairs non-trivially with a singular
vector, the adjoint image of the highest weight vector. -/
theorem exists_singular_apply_ne_zero (hD : D.IsFiniteType)
    {X : FinDimModule ℂ (LusztigSpecialisation D ζ)} {G : X →ₗ⋆[ℂ] Module.Dual ℂ X}
    (hG : IsInvariantPairing (star hζ) X X G) (hinj : Function.Injective G)
    (hsurj : Function.Surjective G) {n : I → ℕ}
    (f : X →ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n) {v : X}
    (hv : v ∈ singularSpace D ζ X fun i => (n i : ℤ)) (hfv : f v ≠ 0) :
    ∃ w ∈ singularSpace D ζ X fun i => (n i : ℤ), G w v ≠ 0 := by
  cases @nonempty_fintype I hD.1
  obtain ⟨w, hw⟩ := hsurj ((weylForm hζ n (weylVector D ζ n)).comp (f.restrictScalars ℂ))
  have hw' : ∀ x, G w x = weylForm hζ n (weylVector D ζ n) (f x) := LinearMap.congr_fun hw
  have tr : ∀ (a : LusztigSpecialisation D ζ) (c : ℂ),
      a • weylVector D ζ n = c • weylVector D ζ n → a • w = c • w := by
    intro a c h
    refine hinj (LinearMap.ext fun x => ?_)
    have h1 : G (a • w) x = G w (star hζ a • x) := by
      have := hG (star hζ a) w x
      rwa [star_star] at this
    rw [h1, hw', map_smul f, ← (isContravariantForm_weylForm hζ n).apply_smul hζ, h, map_smulₛₗ,
      map_smulₛₗ, LinearMap.smul_apply, LinearMap.smul_apply, hw']
  have htop := mem_weightSpace.1 (weylVector_mem_weightSpace (D := D) (ζ := ζ) (n := n))
  refine ⟨w, mem_singularSpace.2 ⟨mem_weightSpace.2 ⟨fun i => tr _ _ (htop.1 i),
    fun i t => tr _ _ (htop.2 i t)⟩, fun i r hr => ?_⟩, ?_⟩
  · exact (tr _ 0 (by rw [zero_smul, dividedE_smul_weylVector i hr])).trans (zero_smul ℂ w)
  · have hmem := map_mem_weightSpace f (mem_singularSpace.1 hv).1
    rw [weightSpace_weylModule_top ζ hD, Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    rw [hw', ← hc, map_smul, weylForm_weylVector, smul_eq_mul, mul_one]
    rintro rfl
    exact hfv (by rw [← hc, zero_smul])

variable {m n : I → ℕ} [FiniteDimensional ℂ (WeylModule D ζ m)]
  [FiniteDimensional ℂ (WeylModule D ζ n)]

/-- The product of multiples of the forms of two Weyl modules, composed with an operator `R`. -/
def weylPairForm (a b : ℂ)
    (R : WeylModule D ζ m ⊗[ℂ] WeylModule D ζ n →ₗ[ℂ] WeylModule D ζ m ⊗[ℂ] WeylModule D ζ n) :
    WeylModule D ζ m ⊗[ℂ] WeylModule D ζ n →ₗ⋆[ℂ]
      Module.Dual ℂ (WeylModule D ζ m ⊗[ℂ] WeylModule D ζ n) :=
  ((TensorProduct.comm ℂ _ _).toLinearMap ∘ₗ R).dualMap.comp
    (flipPairing (a • weylForm hζ m) (b • weylForm hζ n))

omit [Fintype I] [FiniteDimensional ℂ (WeylModule D ζ m)]
  [FiniteDimensional ℂ (WeylModule D ζ n)] in
lemma weylPairForm_apply (a b : ℂ)
    (R : WeylModule D ζ m ⊗[ℂ] WeylModule D ζ n →ₗ[ℂ] WeylModule D ζ m ⊗[ℂ] WeylModule D ζ n)
    (x y : WeylModule D ζ m ⊗[ℂ] WeylModule D ζ n) :
    weylPairForm hζ a b R x y = flipPairing (a • weylForm hζ m) (b • weylForm hζ n) x
      (TensorProduct.comm ℂ _ _ (R y)) := rfl

/-- The form of two simple Weyl modules with phases squaring to their twists is invariant and
nondegenerate and has the twist as its symmetry on singular vectors. -/
theorem weylPairForm_properties (hD : D.IsFiniteType) {s : ℂˣ}
    (hs : s ^ D.weightDenominator = ζ) (hs1 : conj (s : ℂ) = ((s⁻¹ : ℂˣ) : ℂ)) {word : List I}
    [IsSimpleModule (LusztigSpecialisation D ζ) (WeylModule D ζ m)]
    [IsSimpleModule (LusztigSpecialisation D ζ) (WeylModule D ζ n)] {a b : ℂ}
    (ha : conj a * a = 1) (ha2 : a ^ 2 = ((s ^ weylTwistExponent D m : ℂˣ) : ℂ))
    (hb : conj b * b = 1) (hb2 : b ^ 2 = ((s ^ weylTwistExponent D n : ℂˣ) : ℂ))
    {R : WeylModule D ζ m ⊗[ℂ] WeylModule D ζ n →ₗ[ℂ] WeylModule D ζ m ⊗[ℂ] WeylModule D ζ n}
    (hR : IsRMatrixAction D ζ s word (WeylModule D ζ m) (WeylModule D ζ n) R) :
    let X : FinDimModule ℂ (LusztigSpecialisation D ζ) :=
      FinDimModule.of ℂ (LusztigSpecialisation D ζ) (WeylModule D ζ m) ⊗
        FinDimModule.of ℂ (LusztigSpecialisation D ζ) (WeylModule D ζ n)
    let B : X →ₗ⋆[ℂ] Module.Dual ℂ X := weylPairForm hζ a b R
    IsInvariantPairing (star hζ) X X B ∧ Function.Injective B ∧ Function.Surjective B ∧
      ∀ l : I → ℕ, ∀ v ∈ singularSpace D ζ X (fun i => (l i : ℤ)),
        ∀ w ∈ singularSpace D ζ X (fun i => (l i : ℤ)),
          B w v = ((s ^ weylTwistExponent D l : ℂˣ) : ℂ) * conj (B v w) := by
  intro X B
  have hword : D.IsLongestWord word := hR.2.1
  let := rMatrixBraided hD hword hs (typeOneModules D ζ) fun _ h => h
  have hβ := isRMatrixCommutor_rMatrixBraided hD hword hs (typeOneModules D ζ) fun _ h => h
  let := DualClosed.rightRigidCategory (typeOneModules D ζ)
  obtain ⟨_, hθ⟩ := exists_ribbonCategory_of_isRMatrixCommutor hD hword hs hβ (typeOneModules D ζ)
    (fun _ h => h) hβ
  let Xm : (typeOneModules D ζ).FullSubcategory := weylTypeOneObject ζ hD m
  let Xn : (typeOneModules D ζ).FullSubcategory := weylTypeOneObject ζ hD n
  let em : Xm.obj ≃ₗ[LusztigSpecialisation D ζ] WeylModule D ζ m :=
    { LinearEquiv.refl ℂ (WeylModule D ζ m) with map_smul' := fun _ _ => rfl }
  let en : Xn.obj ≃ₗ[LusztigSpecialisation D ζ] WeylModule D ζ n :=
    { LinearEquiv.refl ℂ (WeylModule D ζ n) with map_smul' := fun _ _ => rfl }
  have hphase : ∀ {c : ℂ} {l : I → ℕ}, conj c * c = 1 →
      c ^ 2 = ((s ^ weylTwistExponent D l : ℂˣ) : ℂ) → c ≠ 0 ∧
        conj c = c * ((s ^ ((D.symmetriserGcd : ℤ) * D.weightExponent (fun i => (l i : ℤ))
          ((fun i => (l i : ℤ)) + (2 : ℤ) • D.weylVector)) : ℂˣ) : ℂ)⁻¹ := by
    intro c l h1 h2
    have hc : c ≠ 0 := by rintro rfl; simp at h1
    refine ⟨hc, ?_⟩
    rw [← zpow_weylTwistExponent hD hs, ← h2, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero 2 hc), pow_two,
      ← mul_assoc, h1, one_mul]
  let A := weylFormObject hζ hD hs1 hβ Xm (hθ Xm) em (hphase ha ha2).1 (hphase ha ha2).2
  let B' := weylFormObject hζ hD hs1 hβ Xn (hθ Xn) en (hphase hb hb2).1 (hphase hb hb2).2
  let T := FormObject.tensor (isCoalgebraStar_star hζ) A B'
  obtain ⟨R', hR', hc⟩ := hβ Xm Xn
  have hT : (T.form : X →ₗ⋆[ℂ] Module.Dual ℂ X) = B := by
    refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
    show flipPairing A.form B'.form x (braidMap Xm Xn y) = _
    rw [show braidMap Xm Xn = _ from hc, hR'.eq_of_isFiniteType hD hR]
    rfl
  refine ⟨hT ▸ T.invariant, hT ▸ T.injective, hT ▸ T.surjective, fun l v hv w hw => ?_⟩
  have hsc : ∀ y ∈ singularSpace D ζ X (fun i => (l i : ℤ)),
      lin (RibbonCategory.twist T.obj).hom y = ((s ^ weylTwistExponent D l : ℂˣ) : ℂ) • y := by
    intro y hy
    obtain ⟨hy, hE⟩ := mem_singularSpace.1 hy
    refine (LinearMap.congr_fun ((hθ T.obj).unique (isInverseRibbonAction_pivotalTwist
      (typeOneModules D ζ) hD hword (fun _ h => h) hβ hs T.obj)) y).trans ?_
    exact pivotalTwist_of_highest (typeOneModules D ζ) hD hword (fun _ h => h) hβ hs T.obj hy hE
  set c : ℂ := ((s ^ weylTwistExponent D l : ℂˣ) : ℂ) with hcdef
  have hc0 : c ≠ 0 := Units.ne_zero _
  let v' : T.obj.obj := v
  let w' : T.obj.obj := w
  let θ' : T.obj.obj →ₗ[ℂ] T.obj.obj := lin (RibbonCategory.twist T.obj).inv
  have h1 : θ' (c • v') = v' :=
    (congrArg θ' (hsc v hv).symm).trans (lin_inv_lin_hom (RibbonCategory.twist T.obj) v')
  have hinv : θ' v' = c⁻¹ • v' := by
    have h2 := θ'.map_smul c⁻¹ (c • v')
    rw [inv_smul_smul₀ hc0, h1] at h2
    exact h2
  have key : conj (T.form v' w') = c⁻¹ * T.form w' v' :=
    (T.conj_form w' v').trans ((congrArg (T.form w') hinv).trans ((T.form w').map_smul c⁻¹ v'))
  rw [← hT]
  show T.form w' v' = c * conj (T.form v' w')
  rw [key, mul_inv_cancel_left₀ hc0]

end Canon.LusztigSpecialisation

end
