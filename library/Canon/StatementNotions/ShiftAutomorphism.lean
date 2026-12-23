/-
The shift automorphisms of the Yangian and of the quantum loop algebra.
-/
import Canon.Lemmas.StatementNotions.MeromorphicTensor.RotationRelations
import Canon.Lemmas.StatementNotions.MeromorphicTensor.ShiftRelations
import Canon.QuantumGroup.QuantumAffineBorel
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Shift automorphisms of the Yangian and of the quantum loop algebra

The translations `τ_a` of the plane act on the Yangian, `y(u) ↦ y(u - a)`, and the dilations on the
quantum loop algebra, `Y(z) ↦ Y(z / α)`.  Modules are pulled back along these automorphisms.

## Main definitions

* `StatementNotions.yangianShift C ħ a`: the shift automorphism `τ_a` of the Yangian.
* `StatementNotions.shiftedModule C ħ a`: the functor that takes a module `V` to `V(a)`.
* `StatementNotions.loopRotation C q α`: the rotation `τ_α` of the quantum loop algebra.
* `StatementNotions.affineRotation C q α`: its lift to the quantum affine algebra.
* `StatementNotions.rotatedModule C q α`: the functor that takes a module `W` to `W(α)`.
-/

noncomputable section

universe u v

namespace StatementNotions

open CategoryTheory QuantumGroup MeromorphicTensor

section Yangian

variable {I : Type u} (C : CartanDatum I) (ħ a : ℂ)

/-- The image of a generator of the Yangian under `y(u) ↦ y(u - a)`: that of `y_r` is
`∑_{k ≤ r} (r choose k) a^(r-k) y_k`, for `y` one of `ξ_i`, `x^±_i`. -/
def shiftGen : Yangian.Gen I → Yangian C ħ
  | .x s i r => Yangian.shiftedOp (Yangian.x C ħ s i) a r
  | .xi i r => Yangian.shiftedOp (Yangian.xi C ħ i) a r

/-- The images of the generators satisfy the relations. -/
theorem lift_shiftGen_rel ⦃u v : FreeAlgebra ℂ (Yangian.Gen I)⦄ (h : Yangian.Rel C ħ u v) :
    FreeAlgebra.lift ℂ (shiftGen C ħ a) u = FreeAlgebra.lift ℂ (shiftGen C ħ a) v := by
  have key : FreeAlgebra.lift ℂ (fun g => RingQuot.mkAlgHom ℂ (Yangian.Rel C ħ) (.ι ℂ g)) =
      RingQuot.mkAlgHom ℂ (Yangian.Rel C ħ) := FreeAlgebra.hom_ext (by ext g; simp)
  exact lift_eq_lift_of_shiftedOp
    (y := fun g => RingQuot.mkAlgHom ℂ (Yangian.Rel C ħ) (.ι ℂ g)) (fun _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ h' => by rw [key, RingQuot.mkAlgHom_rel ℂ h']) h

/-- The endomorphism `y(u) ↦ y(u - a)` of the Yangian. -/
def shiftHom : Yangian C ħ →ₐ[ℂ] Yangian C ħ :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (shiftGen C ħ a), lift_shiftGen_rel C ħ a⟩

variable {C ħ}

/-- `τ_a x^±_{i,r} = ∑_{k ≤ r} (r choose k) a^(r-k) x^±_{i,k}`. -/
theorem shiftHom_x (s : Bool) (i : I) (r : ℕ) :
    shiftHom C ħ a (Yangian.x C ħ s i r) = Yangian.shiftedOp (Yangian.x C ħ s i) a r :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- `τ_a ξ_{i,r} = ∑_{k ≤ r} (r choose k) a^(r-k) ξ_{i,k}`. -/
theorem shiftHom_xi (i : I) (r : ℕ) :
    shiftHom C ħ a (Yangian.xi C ħ i r) = Yangian.shiftedOp (Yangian.xi C ħ i) a r :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- Two endomorphisms of the Yangian are equal if they agree on the `x^±_{i,r}` and `ξ_{i,r}`. -/
theorem yangian_hom_ext {f g : Yangian C ħ →ₐ[ℂ] Yangian C ħ}
    (hx : ∀ s i r, f (Yangian.x C ħ s i r) = g (Yangian.x C ħ s i r))
    (hxi : ∀ i r, f (Yangian.xi C ħ i r) = g (Yangian.xi C ħ i r)) : f = g := by
  refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun y => ?_))
  rcases y with ⟨s, i, r⟩ | ⟨i, r⟩
  exacts [hx s i r, hxi i r]

/-- `τ_a τ_b = τ_{a+b}`. -/
theorem shiftHom_comp (b : ℂ) :
    (shiftHom C ħ a).comp (shiftHom C ħ b) = shiftHom C ħ (a + b) := by
  have key : ∀ y : ℕ → Yangian C ħ, (∀ r, shiftHom C ħ a (y r) = Yangian.shiftedOp y a r) →
      ∀ r, shiftHom C ħ a (Yangian.shiftedOp y b r) = Yangian.shiftedOp y (a + b) r :=
    fun y hy r => by
      rw [← AlgHom.toLinearMap_apply, apply_shiftedOp]
      simp only [AlgHom.toLinearMap_apply, hy]
      exact shiftedOp_shiftedOp y a b r
  refine yangian_hom_ext (fun s i r => ?_) fun i r => ?_
  · rw [AlgHom.comp_apply, shiftHom_x, shiftHom_x, key _ (shiftHom_x a s i)]
  · rw [AlgHom.comp_apply, shiftHom_xi, shiftHom_xi, key _ (shiftHom_xi a i)]

/-- `τ_0` is the identity. -/
theorem shiftHom_zero : shiftHom C ħ 0 = AlgHom.id ℂ (Yangian C ħ) :=
  yangian_hom_ext (fun s i r => (shiftHom_x 0 s i r).trans (shiftedOp_zero _ r))
    fun i r => (shiftHom_xi 0 i r).trans (shiftedOp_zero _ r)

variable (C ħ)

/-- The **shift automorphism** `τ_a` of the Yangian: it takes `y_r` to
`∑_{k ≤ r} (r choose k) a^(r-k) y_k` for `y` one of `ξ_i`, `x^±_i`, that is the series `y(u)` to
`y(u - a)`.

See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.14 -/
def yangianShift : Yangian C ħ ≃ₐ[ℂ] Yangian C ħ :=
  AlgEquiv.ofAlgHom (shiftHom C ħ a) (shiftHom C ħ (-a)) (by simp [shiftHom_comp, shiftHom_zero])
    (by simp [shiftHom_comp, shiftHom_zero])

/-- The functor that takes a module `V` over the Yangian to `V(a)`, its pullback along the shift
automorphism `τ_a`: the same space, on which `y` acts as `τ_a y` does on `V`.

See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.14 -/
def shiftedModule : ModuleCat.{v} (Yangian C ħ) ⥤ ModuleCat.{v} (Yangian C ħ) :=
  ModuleCat.restrictScalars (yangianShift C ħ a : Yangian C ħ →+* Yangian C ħ)

end Yangian

section Loop

open QuantumAffine

variable {I : Type} (C : CartanDatum I) (q α : ℂˣ)

/-- The endomorphism `Y(z) ↦ Y(z / α)` of the quantum affine algebra. -/
def rotationHom : QuantumAffine C q →ₐ[ℂ] QuantumAffine C q :=
  QuantumAffine.lift (rotatedGen C q α) fun _ _ h => lift_rotatedGen_rel h

/-- The central element `c^{1/2}` is fixed. -/
theorem rotationHom_cHalf : rotationHom C q α (cHalf C q 1) = cHalf C q 1 :=
  (lift_mk _ _ _).trans ((freeC_mem 1).trans (by simp [cHalf]))

/-- The endomorphism `Y(z) ↦ Y(z / α)` of the quantum loop algebra. -/
def loopRotationHom : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q :=
  RingQuot.liftAlgHom ℂ ⟨(toLoop C q).comp (rotationHom C q α), by
    rintro _ _ ⟨rfl, rfl⟩
    rw [AlgHom.comp_apply, rotationHom_cHalf, map_one, ← map_one (toLoop C q)]
    exact RingQuot.mkAlgHom_rel ℂ ⟨rfl, rfl⟩⟩

variable {C q}

/-- The two endomorphisms agree along the quotient map. -/
theorem loopRotationHom_toLoop (y : QuantumAffine C q) :
    loopRotationHom C q α (toLoop C q y) = toLoop C q (rotationHom C q α y) :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- `τ_α τ_β = τ_{αβ}`. -/
theorem rotationHom_comp (β : ℂˣ) :
    (rotationHom C q α).comp (rotationHom C q β) = rotationHom C q (α * β) :=
  algHom_ext fun g => by
    simp [rotationHom, rotatedGen, smul_smul, mul_zpow, mul_comm]

/-- `τ_1` is the identity. -/
theorem rotationHom_one : rotationHom C q 1 = AlgHom.id ℂ (QuantumAffine C q) :=
  algHom_ext fun g => by simp [rotationHom, rotatedGen]

/-- Two endomorphisms of the quantum loop algebra are equal if they agree on the image of the
quantum affine algebra. -/
theorem loop_hom_ext {f g : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q}
    (h : ∀ y, f (toLoop C q y) = g (toLoop C q y)) : f = g :=
  RingQuot.ringQuot_ext' _ _ _ (AlgHom.ext h)

/-- `τ_α τ_β = τ_{αβ}` on the quantum loop algebra. -/
theorem loopRotationHom_comp (β : ℂˣ) :
    (loopRotationHom C q α).comp (loopRotationHom C q β) = loopRotationHom C q (α * β) :=
  loop_hom_ext fun y => by
    simp only [AlgHom.comp_apply, loopRotationHom_toLoop, ← rotationHom_comp]

/-- `τ_1` is the identity of the quantum loop algebra. -/
theorem loopRotationHom_one : loopRotationHom C q 1 = AlgHom.id ℂ (QuantumLoop C q) :=
  loop_hom_ext fun y => by rw [loopRotationHom_toLoop, rotationHom_one, AlgHom.id_apply,
    AlgHom.id_apply]

variable (C q)

/-- The **rotation** `τ_α` of the quantum loop algebra: it multiplies the modes `Y_k` by `α^k`,
for `Y` one of `Ψ^±_i`, `X^±_i`, and so takes the series `Y(z)` to `Y(z / α)`.

See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.15
Convention: `Ψ^±_{i,k}` is the image of `φ^±_{i,k}`; the central `c^{1/2}` of the quantum affine algebra is `1` here, as in the source's algebra. -/
def loopRotation : QuantumLoop C q ≃ₐ[ℂ] QuantumLoop C q :=
  AlgEquiv.ofAlgHom (loopRotationHom C q α) (loopRotationHom C q α⁻¹)
    (by simp [loopRotationHom_comp, loopRotationHom_one])
    (by simp [loopRotationHom_comp, loopRotationHom_one])

/-- The automorphism `τ_α` of the quantum affine algebra, a lift of the rotation of the quantum loop
algebra: it multiplies `x^±_{i,r}` and `h_{i,r}` by `α^r` and fixes `k_i^{±1}` and the central
`c^{±1/2}`.

See more: hernandez-leclerc-cluster-algebras-quantum p.9 -/
def affineRotation : {θ : QuantumAffine C q ≃ₐ[ℂ] QuantumAffine C q //
    ∀ y, toLoop C q (θ y) = loopRotation C q α (toLoop C q y)} :=
  ⟨AlgEquiv.ofAlgHom (rotationHom C q α) (rotationHom C q α⁻¹)
    (by simp [rotationHom_comp, rotationHom_one]) (by simp [rotationHom_comp, rotationHom_one]),
    fun y => (loopRotationHom_toLoop α y).symm⟩

/-- The functor that takes a module `W` over the quantum loop algebra to `W(α)`, its pullback
along the rotation `τ_α`: the same space, on which `Y` acts as `τ_α Y` does on `W`.

See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.15
Convention: modules over the source's algebra are the modules over the quantum affine algebra on which the central `c^{1/2}` is `1`; on the others, outside the source's domain, the functor is the pullback along the lift of `τ_α` that fixes `c^{1/2}`. -/
def rotatedModule : ModuleCat.{v} (QuantumAffine C q) ⥤ ModuleCat.{v} (QuantumAffine C q) :=
  ModuleCat.restrictScalars ((affineRotation C q α).1 : QuantumAffine C q →+* QuantumAffine C q)

end Loop

end StatementNotions

end
