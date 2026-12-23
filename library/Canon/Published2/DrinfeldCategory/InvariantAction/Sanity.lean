/-
Tests for the invariant series acting on topologically free modules.
-/
import Canon.DrinfeldCategory.Braiding.Sanity
import Canon.DrinfeldCategory.Constraint
import Canon.Lemmas.DrinfeldCategory.AssociatorTwistPentagon
import Canon.Lemmas.DrinfeldCategory.TwistFunctor
import Canon.Published2.DrinfeldCategory.InvariantAction

/-!
# Tests for the invariant series acting on topologically free modules

The associativity constraint of a series `Φ` is the reassociation followed by the action of `Φ`,
and the braiding of an invariant tensor `t` is the action of `exp(ℏ t / 2)` followed by the flip.
The action is compatible with products, natural in the modules and computed for scalars and for
matrices acting on column vectors; a series that is not invariant need not act by a morphism.  The
comparison maps of a twist make the identity a monoidal functor to the twisted category.
-/

namespace Published2.DrinfeldCategory.Sanity

universe u

open CategoryTheory TopologicallyFreeLieModule UniversalEnvelopingAlgebra
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-! ### The action of `n` factors -/

/-- The associativity constraint of an invertible invariant series `Φ` is the reassociation
followed by the action of `Φ`. -/
theorem associator_hom_eq (X Y Z : TopologicallyFreeLieModule k g)
    (Φ : (PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))ˣ)
    (hΦ : ∀ i, PowerSeries.coeff i
      (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 3) :
    (associator (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) X Y Z).hom =
      (associator 1 X Y Z).hom ≫ (invariantIso (tensorObj X (tensorObj Y Z)) (act₃ X Y Z)
        (fun x => (tensorObj_tensorObj_ρ_apply X Y Z x).symm) Φ hΦ).hom := by
  refine Subtype.ext ?_
  change assocSeries _ X Y Z = FormalHom.comp (FormalHom.ofSeries (actSeries₃ X Y Z Φ))
    (assocSeries 1 X Y Z)
  rw [assocSeries, assocUnit_of_isUnit Φ.isUnit hΦ, assocSeries_one]

section Invariant

variable {n : ℕ} {X : TopologicallyFreeLieModule k g}
  {a : (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) →ₐ[k] PowerSeries (Module.End k X.V)}
  (ha : ∀ x : g, a (diag k g n x) = X.ρ x)

/-- The action of a product is the composite of the actions, the second factor acting first. -/
theorem invariantIso_mul (Ψ Ψ' : (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))ˣ)
    (h : ∀ i, PowerSeries.coeff i
      (Ψ : PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) ∈ invariants k g n)
    (h' : ∀ i, PowerSeries.coeff i
      (Ψ' : PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) ∈ invariants k g n)
    (h'' : ∀ i, PowerSeries.coeff i
      ((Ψ * Ψ' : (PowerSeries _)ˣ) :
        PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) ∈ invariants k g n) :
    invariantIso X a ha (Ψ * Ψ') h'' = invariantIso X a ha Ψ' h' ≪≫ invariantIso X a ha Ψ h := by
  refine Iso.ext (Subtype.ext ?_)
  change FormalHom.ofSeries _ = FormalHom.comp (FormalHom.ofSeries _) (FormalHom.ofSeries _)
  rw [Units.val_mul, map_mul, FormalHom.ofSeries_mul]

private theorem coeff_zero_extend_algebraMap {A V : Type*} [Ring A] [Algebra k A] [AddCommGroup V]
    [Module k V] (a : A →ₐ[k] PowerSeries (Module.End k V)) (c : k) (v : V) :
    PowerSeries.coeff 0 (PowerSeries.extend a.toRingHom (algebraMap k (PowerSeries A) c)) v =
      c • v := by
  have e : algebraMap k (PowerSeries A) c = PowerSeries.map (algebraMap k A) (PowerSeries.C c) := by
    rw [PowerSeries.map_C, PowerSeries.algebraMap_apply]
  rw [e, PowerSeries.extend_map_algebraMap, PowerSeries.map_C]
  simp [Module.algebraMap_end_apply]

/-- An invertible scalar `c` of `k` acts by the multiplication by `c`. -/
theorem invariantIso_scalar (c : kˣ)
    (h : ∀ i, PowerSeries.coeff i
      ((Units.map (algebraMap k
          (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))).toMonoidHom c :
            (PowerSeries _)ˣ) :
        PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) ∈ invariants k g n)
    (v : X.V) :
    (invariantIso X a ha (Units.map (algebraMap k
        (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))).toMonoidHom c) h).hom.1
          0 v = (c : k) • v :=
  coeff_zero_extend_algebraMap a (c : k) v

end Invariant

/-! ### Two factors -/

section Pair

variable (X Y Z : TopologicallyFreeLieModule k g)

/-- The braiding of an invariant tensor `t` is the action of `exp(ℏ t / 2)` followed by the
flip. -/
theorem braidHom_eq [Algebra ℚ k] {t : g ⊗[k] g} (ht : ∀ x : g, ⁅x, t⁆ = 0) :
    braidHom k g t X Y = (pairIso X Y
      ⟨expHalf k g t, expHalf k g (-t), expHalf_mul_neg k g t, expHalf_neg_mul k g t⟩
      (coeff_expHalf_mem_invariants k g ht)).hom ≫ (flipIso X Y).hom := by
  refine Subtype.ext ?_
  change FormalHom.comp _ (FormalHom.ofSeries (actSeries₂ X Y (expHalf k g (braidTensor t)))) =
    FormalHom.comp (FormalHom.const _) (FormalHom.ofSeries (actSeries₂ X Y (expHalf k g t)))
  rw [braidTensor_of_invariant ht]

/-- The flip is the braiding of the tensor `0`. -/
theorem flipIso_hom_eq [Algebra ℚ k] : (flipIso X Y).hom = braidHom k g 0 X Y :=
  Subtype.ext (braidHom_zero_val X Y).symm

/-- The flip exchanges the two factors and has no terms of positive degree in `ℏ`. -/
theorem flipIso_hom_val (v : X.V) (w : Y.V) (n : ℕ) :
    (flipIso X Y).hom.1 n (v ⊗ₜ[k] w) = if n = 0 then w ⊗ₜ[k] v else 0 := by
  change FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap n (v ⊗ₜ[k] w) = _
  cases n <;> simp

/-- Two flips in succession are the identity. -/
theorem flipIso_trans_flipIso : flipIso X Y ≪≫ flipIso Y X = Iso.refl (tensorObj X Y) :=
  Iso.ext (flipIso X Y).hom_inv_id

/-- The action of an invariant series is natural in the first factor. -/
theorem rTensorHom_comp_pairIso {X X' : TopologicallyFreeLieModule k g} (f : X ⟶ X')
    (Ψ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hΨ : ∀ i, PowerSeries.coeff i
      (Ψ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2) :
    rTensorHom f Y ≫ (pairIso X' Y Ψ hΨ).hom = (pairIso X Y Ψ hΨ).hom ≫ rTensorHom f Y :=
  Subtype.ext (comp_rTensor_actSeries₂ f.2 Y Ψ).symm

/-- The action of an invariant series is natural in the second factor. -/
theorem lTensorHom_comp_pairIso {Y Y' : TopologicallyFreeLieModule k g} (f : Y ⟶ Y')
    (Ψ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hΨ : ∀ i, PowerSeries.coeff i
      (Ψ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2) :
    lTensorHom X f ≫ (pairIso X Y' Ψ hΨ).hom = (pairIso X Y Ψ hΨ).hom ≫ lTensorHom X f :=
  Subtype.ext (comp_lTensor_actSeries₂ X f.2 Ψ).symm

private theorem isUnit_twistedAssociator
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)} (hu : IsUnit Φ)
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
    IsUnit (twistedAssociator k g F⁻¹ Φ) := by
  rw [twistedAssociator]
  refine (((IsUnit.mul ?_ ?_).mul hu).mul ?_).mul ?_ <;> exact (Units.isUnit _).map _

private theorem comp_comp_ofSeries_const {V W : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (a b c : PowerSeries (Module.End k W)) (f : V →ₗ[k] W) :
    FormalHom.comp (FormalHom.comp (FormalHom.ofSeries a) (FormalHom.ofSeries b))
      (FormalHom.comp (FormalHom.ofSeries c) (FormalHom.const f)) =
    FormalHom.comp (FormalHom.ofSeries (a * b * c)) (FormalHom.const f) := by
  rw [← FormalHom.ofSeries_mul, ← FormalHom.comp_assoc, ← FormalHom.ofSeries_mul]

/-- With the comparison maps of the twist `F` the identity is a monoidal functor from the category
with the associativity constraint of `Φ` to the one with that of the twisted associator
`F₂₃ (id ⊗ Δ)(F) Φ (Δ ⊗ id)(F)⁻¹ F₁₂⁻¹`. -/
theorem twistIso_associativity
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)} (hu : IsUnit Φ)
    (hΦ : ∀ i, PowerSeries.coeff i Φ ∈ invariants k g 3)
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hF : ∀ i, PowerSeries.coeff i
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2) :
    rTensorHom (twistIso X Y F hF).hom Z ≫ (twistIso (tensorObj X Y) Z F hF).hom ≫
        (associator Φ X Y Z).hom =
      (associator (twistedAssociator k g F⁻¹ Φ) X Y Z).hom ≫
        lTensorHom X (twistIso Y Z F hF).hom ≫ (twistIso X (tensorObj Y Z) F hF).hom := by
  refine Subtype.ext ?_
  change FormalHom.comp
        (FormalHom.comp (assocSeries Φ X Y Z)
          (FormalHom.ofSeries (actSeries₂ (tensorObj X Y) Z (F⁻¹ : (PowerSeries _)ˣ))))
        (FormalHom.rTensor Z.V (FormalHom.ofSeries (actSeries₂ X Y (F⁻¹ : (PowerSeries _)ˣ)))) =
      FormalHom.comp
        (FormalHom.comp
          (FormalHom.ofSeries (actSeries₂ X (tensorObj Y Z) (F⁻¹ : (PowerSeries _)ˣ)))
          (FormalHom.lTensor X.V (FormalHom.ofSeries (actSeries₂ Y Z (F⁻¹ : (PowerSeries _)ˣ)))))
        (assocSeries (twistedAssociator k g F⁻¹ Φ) X Y Z)
  have h := FormalHom.comp_ofSeries_const_comp_comp (actSeries₃ X Y Z Φ)
    (assoc_comp_actSeries₂_tensorObj_left X Y Z (F⁻¹ : (PowerSeries _)ˣ))
    (assoc_comp_rTensor_actSeries₂ X Y Z (F⁻¹ : (PowerSeries _)ˣ))
  have h₁ := congrArg (PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom) F.inv_mul
  have h₂ := congrArg (PowerSeries.map (comulAt k g 1).toRingHom) F.inv_mul
  rw [map_mul, map_one] at h₁ h₂
  rw [assocSeries, assocSeries, assocUnit_of_isUnit hu hΦ,
    assocUnit_of_isUnit (isUnit_twistedAssociator hu F)
      (coeff_twistedAssociator_mem_invariants k g hF hΦ)]
  refine h.trans (Eq.trans ?_ ((comp_comp_ofSeries_const _ _ _ _).symm.trans (congrArg (fun b =>
    FormalHom.comp (FormalHom.comp (FormalHom.ofSeries
      (actSeries₂ X (tensorObj Y Z) (F⁻¹ : (PowerSeries _)ˣ))) b) _)
        (FormalHom.lTensor_ofSeries _).symm)))
  rw [actSeries₂_tensorObj_right, mapAlgHom_lTensor_actSeries₂, ← map_mul, ← map_mul, ← map_mul,
    ← map_mul, twistedAssociator_inv]
  simp only [mul_assoc]
  rw [← mul_assoc (PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom _)
    (PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom _), h₁, one_mul, ← mul_assoc
    (PowerSeries.map (comulAt k g 1).toRingHom _) (PowerSeries.map (comulAt k g 1).toRingHom _),
    h₂, one_mul]

/-- The comparison map of the twist by an invertible scalar `c` is the multiplication by `c⁻¹`. -/
theorem twistIso_scalar (c : kˣ)
    (h : ∀ i, PowerSeries.coeff i
      ((Units.map (algebraMap k
          (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))).toMonoidHom c :
            (PowerSeries _)ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2)
    (z : X.V ⊗[k] Y.V) :
    (twistIso X Y (Units.map (algebraMap k
        (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))).toMonoidHom c) h).hom.1
          0 z = ((c⁻¹ : kˣ) : k) • z :=
  coeff_zero_extend_algebraMap (act₂ X Y) _ z

/-- When the counit in the first factor sends `F` to `1`, the comparison map of the twist on the
unit and `X` is compatible with the identification of `k ⊗ X` with `X`. -/
theorem twistIso_lid (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hF : ∀ i, PowerSeries.coeff i
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2)
    (hF₀ : PowerSeries.map (counitAt k g 0).toRingHom
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1) :
    (twistIso (unit k g) X F hF).hom ≫ (lid X).hom = (lid X).hom :=
  Subtype.ext (lid_comp_actSeries₂_unit X (by
    have h := congrArg (PowerSeries.map (counitAt k g 0).toRingHom) F.inv_mul
    rwa [map_mul, hF₀, mul_one, map_one] at h))

/-- When the counit in the second factor sends `F` to `1`, the comparison map of the twist on `X`
and the unit is compatible with the identification of `X ⊗ k` with `X`. -/
theorem twistIso_rid (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hF : ∀ i, PowerSeries.coeff i
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2)
    (hF₁ : PowerSeries.map (counitAt k g 1).toRingHom
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1) :
    (twistIso X (unit k g) F hF).hom ≫ (rid X).hom = (rid X).hom :=
  Subtype.ext (rid_comp_actSeries₂_unit X (by
    have h := congrArg (PowerSeries.map (counitAt k g 1).toRingHom) F.inv_mul
    rwa [map_mul, hF₁, mul_one, map_one] at h))

end Pair

/-! ### Matrices acting on column vectors -/

section Matrices

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The invariant tensor `∑ i j, E i j ⊗ E j i` of the Lie algebra of all rational matrices. -/
noncomputable def matrixTensor : Matrix n n ℚ ⊗[ℚ] Matrix n n ℚ :=
  ∑ i : n, ∑ j : n, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ)

theorem lie_matrixTensor (x : Matrix n n ℚ) : ⁅x, matrixTensor (n := n)⁆ = 0 :=
  (LieAlgebra.isSymmInvariantTensor_sum_single_tmul_single n ℚ).2 x

/-- On two column vectors `exp(ℏ t / 2)`, for `t = ∑ i j, E i j ⊗ E j i`, acts by `exp(ℏ P / 2)`,
where `P` is the exchange of the two vectors. -/
theorem pairIso_columnModule_val (N : ℕ) (u w : n → ℚ) :
    (pairIso (columnModule n) (columnModule n)
      ⟨expHalf ℚ (Matrix n n ℚ) matrixTensor, expHalf ℚ (Matrix n n ℚ) (-matrixTensor),
        expHalf_mul_neg _ _ _, expHalf_neg_mul _ _ _⟩
      (coeff_expHalf_mem_invariants _ _ lie_matrixTensor)).hom.1 N (u ⊗ₜ[ℚ] w) =
      (2 ^ N * (N.factorial : ℚ))⁻¹ • (if Even N then u ⊗ₜ[ℚ] w else w ⊗ₜ[ℚ] u) := by
  have h := (congrArg (fun f => f.1 N (u ⊗ₜ[ℚ] w))
    (braidHom_eq (columnModule n) (columnModule n) lie_matrixTensor)).symm.trans
      (braidHom_columnModule_val (n := n) N u w)
  apply (TensorProduct.comm ℚ (n → ℚ) (n → ℚ)).injective
  refine Eq.trans (LinearMap.congr_fun (congrFun (FormalHom.const_comp
    (TensorProduct.comm ℚ (n → ℚ) (n → ℚ)).toLinearMap (V := (n → ℚ) ⊗[ℚ] (n → ℚ)) _) N) _).symm
    (h.trans ?_)
  rw [map_smul]
  split_ifs <;> rfl

attribute [local instance] LieAlgebra.ofAssociativeAlgebra in
/-- A series that is not invariant need not act by a morphism: the matrix `E 0 1` acting on the
first of two column vectors does not commute with the action of all matrices on both. -/
theorem not_isEquivariant_actSeries₂ :
    ¬ IsEquivariant (tensorObj (columnModule (Fin 2)) (columnModule (Fin 2)))
      (tensorObj (columnModule (Fin 2)) (columnModule (Fin 2)))
      (FormalHom.ofSeries (actSeries₂ (columnModule (Fin 2)) (columnModule (Fin 2))
        (PowerSeries.C (legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 0 (Matrix.single 0 1 1))))) := by
  let V := Fin 2 → ℚ
  let a : Module.End ℚ V := Matrix.toLin' (Matrix.single 0 1 (1 : ℚ))
  let b : Module.End ℚ V := Matrix.toLin' (Matrix.single 0 0 (1 : ℚ))
  have e₁ : (actSeries₂ (columnModule (Fin 2)) (columnModule (Fin 2))
      (PowerSeries.C (legι ℚ (Matrix (Fin 2) (Fin 2) ℚ) 2 0 (Matrix.single 0 1 1))) :
        PowerSeries (Module.End ℚ (V ⊗[ℚ] V))) = PowerSeries.C (a.rTensor V) := by
    rw [actSeries₂, PowerSeries.extend_C]
    refine (act₂_legι_zero _ _ _).trans ?_
    rw [columnModule_ρ]
    exact PowerSeries.map_C _ _
  have e₂ : ((tensorObj (columnModule (Fin 2)) (columnModule (Fin 2))).ρ (Matrix.single 0 0 1) :
        PowerSeries (Module.End ℚ (V ⊗[ℚ] V))) = PowerSeries.C (b.rTensor V + b.lTensor V) := by
    rw [tensorObj_ρ_apply, columnModule_ρ]
    exact (congrArg₂ (· + ·) (PowerSeries.map_C _ _) (PowerSeries.map_C _ _)).trans
      (map_add PowerSeries.C _ _).symm
  intro h
  have h₀ : FormalHom.comp (FormalHom.ofSeries (PowerSeries.C (a.rTensor V)))
      (FormalHom.ofSeries (PowerSeries.C (b.rTensor V + b.lTensor V))) =
      FormalHom.comp (FormalHom.ofSeries (PowerSeries.C (b.rTensor V + b.lTensor V)))
        (FormalHom.ofSeries (PowerSeries.C (a.rTensor V))) := by
    rw [← e₁, ← e₂]
    exact h (Matrix.single 0 0 1)
  rw [← FormalHom.ofSeries_mul, ← FormalHom.ofSeries_mul, ← map_mul, ← map_mul] at h₀
  have h₂ := congrArg (fun f => (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (LinearMap.proj 0)
    (LinearMap.proj 1)) (f ((Pi.single 1 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ))))
      (PowerSeries.C_injective (FormalHom.ofSeries_injective h₀))
  simp [a, b, V, Matrix.mulVec, dotProduct] at h₂

end Matrices

end Published2.DrinfeldCategory.Sanity
