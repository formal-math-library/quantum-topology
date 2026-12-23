import Canon.Models.SweedlerTriangular
import Canon.RepresentationTheory.QuantumGroup.LusztigForm.FrobeniusBialgebra
import Canon.RingTheory.Bialgebra.RepresentationCategory
import Canon.RingTheory.HopfAlgebra.Drinfeld.Basic
import Canon.RingTheory.HopfAlgebra.Representation.Rigid
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Polynomial.Basic

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace BialgebraRepSanity

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "𝔘" => UniversalEnvelopingAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)

/-- The standard representation of `U(gl₂(ℚ))` on `ℚ²`: `x ∈ gl₂` acts by `v ↦ x v`. -/
noncomputable abbrev std : BialgebraRep ℚ 𝔘 where
  carrier := Fin 2 → ℚ
  ρ := UniversalEnvelopingAlgebra.lift ℚ
    (Matrix.toLinAlgEquiv' (R := ℚ) (n := Fin 2)).toAlgHom.toLieHom

/-- The regular representation of `U(gl₂(ℚ))` on itself, `a ↦ (b ↦ a b)`: infinite-dimensional. -/
noncomputable abbrev regular : BialgebraRep ℚ 𝔘 where
  carrier := 𝔘
  ρ := Algebra.lmul ℚ 𝔘

/-- On the standard representation, `x ∈ gl₂` acts by the matrix `x`. -/
theorem std_ι (x : Matrix (Fin 2) (Fin 2) ℚ) (v : Fin 2 → ℚ) :
    std.ρ (UniversalEnvelopingAlgebra.ι ℚ x) v = x.mulVec v := by
  change (UniversalEnvelopingAlgebra.lift ℚ
    (Matrix.toLinAlgEquiv' (R := ℚ) (n := Fin 2)).toAlgHom.toLieHom
    (UniversalEnvelopingAlgebra.ι ℚ x) : Module.End ℚ (Fin 2 → ℚ)) v = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  exact Matrix.toLin'_apply x v

/-- On `ℚ² ⊗ ℚ²`, `x ∈ gl₂` acts by the Leibniz rule `x v ⊗ w + v ⊗ x w`: the action through
`Δ x = x ⊗ 1 + 1 ⊗ x`. -/
theorem tensor_std_ι (x : Matrix (Fin 2) (Fin 2) ℚ) (v w : Fin 2 → ℚ) :
    (std ⊗ std).ρ (UniversalEnvelopingAlgebra.ι ℚ x) (v ⊗ₜ[ℚ] w) =
      x.mulVec v ⊗ₜ[ℚ] w + v ⊗ₜ[ℚ] x.mulVec w := by
  have hΔ : Coalgebra.comul (R := ℚ) (UniversalEnvelopingAlgebra.ι ℚ x) =
      UniversalEnvelopingAlgebra.ι ℚ x ⊗ₜ[ℚ] 1 + 1 ⊗ₜ[ℚ] UniversalEnvelopingAlgebra.ι ℚ x := by
    show UniversalEnvelopingAlgebra.comulAlgHom ℚ _ (UniversalEnvelopingAlgebra.ι ℚ x) = _
    simp [UniversalEnvelopingAlgebra.comulAlgHom, UniversalEnvelopingAlgebra.primitiveLieHom]
  rw [BialgebraRep.tensorObj_ρ]
  change (Module.endTensorEndAlgHom (R := ℚ) (S := ℚ) (A := ℚ)
    (Algebra.TensorProduct.map std.ρ std.ρ (Coalgebra.comul (UniversalEnvelopingAlgebra.ι ℚ x))) :
      Module.End ℚ (std.carrier ⊗[ℚ] std.carrier)) (v ⊗ₜ[ℚ] w) = _
  rw [hΔ, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one,
    map_add, LinearMap.add_apply, Module.endTensorEndAlgHom_apply,
    Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul,
    TensorProduct.AlgebraTensorModule.map_tmul, std_ι, std_ι]
  rfl

/-- At the raising matrix `E = E₀₁` and `e₁ ⊗ e₁`, the action is `e₀ ⊗ e₁ + e₁ ⊗ e₀`; the functional
`a ⊗ b ↦ a₁ b₀` takes the value `1` there, and `0` at `E e₁ ⊗ E e₁ = e₀ ⊗ e₀` and at
`E e₁ ⊗ e₁ = e₀ ⊗ e₁`. -/
theorem tensor_std_raising :
    TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 0))
        ((std ⊗ std).ρ (UniversalEnvelopingAlgebra.ι ℚ (Matrix.single 0 1 1))
          ((Pi.single 1 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ))) = 1 ∧
      TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 0))
        ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ)) = 0 ∧
      TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj 1) (LinearMap.proj 0))
        ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)) = 0 := by
  have hE : (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ).mulVec (Pi.single 1 1) =
      Pi.single 0 1 := by
    rw [Matrix.single_mulVec]; simp; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [tensor_std_ι, hE]
    simp
  · simp
  · simp

/-- On the unit object `k`, every `x ∈ gl₂` acts by `ε(x) = 0`: the unit is the trivial
representation through the counit, not `k` with `U` acting through some other character. -/
theorem unit_ι (x : Matrix (Fin 2) (Fin 2) ℚ) (c : 𝟙_ (BialgebraRep ℚ 𝔘)) :
    (𝟙_ (BialgebraRep ℚ 𝔘)).ρ (UniversalEnvelopingAlgebra.ι ℚ x) c = 0 := by
  rw [BialgebraRep.tensorUnit_ρ_apply]
  have hε : Coalgebra.counit (R := ℚ) (UniversalEnvelopingAlgebra.ι ℚ x) = 0 := by
    show UniversalEnvelopingAlgebra.counitAlgHom ℚ _ (UniversalEnvelopingAlgebra.ι ℚ x) = 0
    simp [UniversalEnvelopingAlgebra.counitAlgHom]
  rw [hε, zero_smul]

/-- The unit element `1 ∈ U(g)` acts by the identity on the unit object, while `x ∈ g` acts by
zero: at `c = 1` and `x = E₀₁`, the two values `1` and `0` differ. -/
theorem unit_one_ne_ι : ∃ c : 𝟙_ (BialgebraRep ℚ 𝔘), (𝟙_ (BialgebraRep ℚ 𝔘)).ρ 1 c ≠
    (𝟙_ (BialgebraRep ℚ 𝔘)).ρ (UniversalEnvelopingAlgebra.ι ℚ
      (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ)) c := by
  refine ⟨(show (𝟙_ (BialgebraRep ℚ 𝔘)).carrier from (1 : ℚ)), ?_⟩
  rw [unit_ι, map_one, Module.End.one_apply]
  exact one_ne_zero (α := ℚ)

/-- `⊗` multiplies dimensions: the underlying space of `ℚ² ⊗ ℚ³` (the standard representation
with a trivial three-dimensional one) has dimension `6`, not `5` (a direct sum). -/
theorem finrank_forget_tensor :
    Module.finrank ℚ ((BialgebraRep.forget ℚ 𝔘).obj
      (std ⊗ BialgebraRep.trivial 𝔘 (Fin 3 → ℚ))) = 6 := by
  show Module.finrank ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 3 → ℚ)) = 6
  rw [Module.finrank_tensorProduct, Module.finrank_fin_fun, Module.finrank_fin_fun]

/-- The underlying space of `(ℚ² ⊗ ℚ³)` and the tensor product of the underlying spaces have the
same dimension through the monoidal structure `μ` of the fibre functor. -/
theorem finrank_forget_μ :
    Module.finrank ℚ (MonoidalCategory.tensorObj (C := ModuleCat.{0} ℚ)
        ((BialgebraRep.forget ℚ 𝔘).obj std)
        ((BialgebraRep.forget ℚ 𝔘).obj (BialgebraRep.trivial 𝔘 (Fin 3 → ℚ)))) = 6 := by
  rw [(Functor.Monoidal.μIso (BialgebraRep.forget ℚ 𝔘) std
    (BialgebraRep.trivial 𝔘 (Fin 3 → ℚ))).toLinearEquiv.finrank_eq]
  exact finrank_forget_tensor

/-- Right multiplication by `u ∈ U(g)` is an endomorphism of the regular representation: it
commutes with left multiplications. -/
noncomputable def rightMul (u : 𝔘) : regular ⟶ regular where
  toLinearMap := LinearMap.mulRight ℚ u
  comm a := LinearMap.ext fun b => mul_assoc a b u

/-- Composition in `Rep(U)` is composition of maps: right multiplication by `u` then by `u'` sends
`1` to `u u'`. -/
theorem rightMul_comp_one (u u' : 𝔘) :
    (rightMul u ≫ rightMul u').toLinearMap (1 : 𝔘) = u * u' := by
  change (1 * u) * u' = u * u'
  rw [one_mul]

/-- The tensor product of two morphisms: `rightMul u ⊗ rightMul u'` sends `1 ⊗ 1` to `u ⊗ u'`. -/
theorem rightMul_tensor_one (u u' : 𝔘) :
    (rightMul u ⊗ₘ rightMul u').toLinearMap ((1 : 𝔘) ⊗ₜ[ℚ] (1 : 𝔘)) = u ⊗ₜ[ℚ] u' := by
  change (1 * u) ⊗ₜ[ℚ] (1 * u') = u ⊗ₜ[ℚ] u'
  rw [one_mul, one_mul]

/-- Non-example: left multiplication by `E₀₁` on the regular representation is not an
intertwiner, since `E₀₁ F₁₀ ≠ F₁₀ E₀₁` in `U(gl₂)` (seen on `e₀` in the standard
representation: `E F e₀ = e₀`, `F E e₀ = 0`). -/
theorem leftMul_not_mem_intertwiners :
    LinearMap.mulLeft ℚ (UniversalEnvelopingAlgebra.ι ℚ (Matrix.single 0 1 1 :
      Matrix (Fin 2) (Fin 2) ℚ)) ∉ BialgebraRep.intertwiners regular regular := by
  intro h
  have h1 := LinearMap.congr_fun (h (UniversalEnvelopingAlgebra.ι ℚ
    (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ))) 1
  change UniversalEnvelopingAlgebra.ι ℚ (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) *
      (UniversalEnvelopingAlgebra.ι ℚ (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ) * 1) =
    UniversalEnvelopingAlgebra.ι ℚ (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ) *
      (UniversalEnvelopingAlgebra.ι ℚ (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) * 1) at h1
  have h2 := LinearMap.congr_fun (congrArg std.ρ h1) (Pi.single 0 1)
  rw [mul_one, mul_one, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, std_ι,
    std_ι, std_ι, std_ι] at h2
  have h3 := congrFun h2 0
  simp [Matrix.single_mulVec] at h3

/-- Negation, an automorphism of the regular representation built by `isoMk`; its inverse sends
`1` to `-1`. -/
theorem isoMk_neg_inv_one :
    (BialgebraRep.isoMk (X := regular) (Y := regular) (LinearEquiv.neg ℚ)
      fun a => LinearMap.ext fun b => (mul_neg a b).symm).inv.toLinearMap (1 : 𝔘) = -1 := by
  change (LinearEquiv.neg ℚ).symm (1 : 𝔘) = -1
  simp

/-- The flip braiding of `Rep(U(gl₂))` (a cocommutative bialgebra) is not the identity of
`ℚ² ⊗ ℚ²`: it sends `e₀ ⊗ e₁` to `e₁ ⊗ e₀`, on which `a ⊗ b ↦ a₀ b₁` is `0`, not `1`. -/
theorem braiding_ne_id : (β_ std std).hom ≠ 𝟙 (std ⊗ std) := by
  intro h
  have h1 := congrArg (fun f : std ⊗ std ⟶ std ⊗ std =>
    TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 1))
      (f.toLinearMap ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)))) h
  simp only at h1
  rw [BialgebraRep.braiding_hom_tmul] at h1
  change TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 1))
      ((Pi.single 1 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ)) =
    TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 1))
      ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)) at h1
  simp at h1

/-- The flip braiding is symmetric at the standard and the regular representations: its inverse
is the braiding the other way. -/
theorem braiding_inv_std : (β_ std regular).inv = (β_ regular std).hom :=
  (SymmetricCategory.braiding_swap_eq_inv_braiding std regular).symm

/-- The associator of `Rep(U)` at the standard representation is that of vector spaces. -/
theorem associator_std (u v w : Fin 2 → ℚ) :
    (α_ std std std).hom.toLinearMap ((u ⊗ₜ[ℚ] v) ⊗ₜ[ℚ] w) = u ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w) :=
  BialgebraRep.associator_hom_tmul std std std u v w

/-- Restriction along the counit `ε : U(gl₂) → ℚ` (a bialgebra map) turns the `ℚ`-space `ℚ²` into
the trivial representation: `x ∈ gl₂` acts by `ρ(ε x) = 0`. -/
theorem restrict_counit_ι (x : Matrix (Fin 2) (Fin 2) ℚ) (v : Fin 2 → ℚ) :
    ((BialgebraRep.restrict (Bialgebra.counitBialgHom ℚ 𝔘 : 𝔘 →ₐ[ℚ] ℚ)).obj
      (BialgebraRep.trivial ℚ (Fin 2 → ℚ))).ρ (UniversalEnvelopingAlgebra.ι ℚ x) v = 0 := by
  have hε : Coalgebra.counit (R := ℚ) (UniversalEnvelopingAlgebra.ι ℚ x) = 0 := by
    show UniversalEnvelopingAlgebra.counitAlgHom ℚ _ (UniversalEnvelopingAlgebra.ι ℚ x) = 0
    simp [UniversalEnvelopingAlgebra.counitAlgHom]
  change (BialgebraRep.trivial ℚ (Fin 2 → ℚ)).ρ
    (Bialgebra.counitBialgHom ℚ 𝔘 (UniversalEnvelopingAlgebra.ι ℚ x)) v = 0
  rw [Bialgebra.counitBialgHom_apply, hε, map_zero]
  rfl

/-- Restriction along the counit keeps the underlying space (`restrict ε ⋙ Forget = Forget`), so
`ℚ²` keeps its dimension `2` after restriction. -/
theorem finrank_restrict_counit :
    Module.finrank ℚ ((BialgebraRep.forget ℚ 𝔘).obj
      ((BialgebraRep.restrict (Bialgebra.counitBialgHom ℚ 𝔘 : 𝔘 →ₐ[ℚ] ℚ)).obj
        (BialgebraRep.trivial ℚ (Fin 2 → ℚ)))) = 2 := by
  rw [← Functor.comp_obj, BialgebraRep.restrict_comp_forget]
  show Module.finrank ℚ (Fin 2 → ℚ) = 2
  exact Module.finrank_fin_fun ℚ

/-- Restriction along the bialgebra automorphism of `U(gl₂)` induced by the Lie automorphism
`x ↦ -xᵀ`, which keeps `Δ` and `ε` because it keeps them on the primitive generators. Restricting
`ℚ²` along it gives the dual representation. -/
noncomputable abbrev twist : BialgebraRep ℚ 𝔘 ⥤ BialgebraRep ℚ 𝔘 :=
  BialgebraRep.restrict ((BialgHom.ofAlgHom (UniversalEnvelopingAlgebra.lift ℚ
    ({ toFun := fun x => UniversalEnvelopingAlgebra.ι ℚ (-x.transpose)
       map_add' := fun x y => by simp [Matrix.transpose_add, add_comm]
       map_smul' := fun c x => by simp [Matrix.transpose_smul]
       map_lie' := fun {x y} => by
         rw [← LieHom.map_lie]
         congr 1
         simp only [Ring.lie_def, Matrix.transpose_sub, Matrix.transpose_mul, neg_mul_neg,
           neg_sub] } : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ 𝔘))
    (UniversalEnvelopingAlgebra.hom_ext ℚ <| LieHom.ext fun x => by
      have hε (y : Matrix (Fin 2) (Fin 2) ℚ) :
          Bialgebra.counitAlgHom ℚ 𝔘 (UniversalEnvelopingAlgebra.ι ℚ y) = 0 := by
        show UniversalEnvelopingAlgebra.counitAlgHom ℚ _ (UniversalEnvelopingAlgebra.ι ℚ y) = 0
        simp [UniversalEnvelopingAlgebra.counitAlgHom]
      change Bialgebra.counitAlgHom ℚ 𝔘 (UniversalEnvelopingAlgebra.lift ℚ _
        (UniversalEnvelopingAlgebra.ι ℚ x)) =
        Bialgebra.counitAlgHom ℚ 𝔘 (UniversalEnvelopingAlgebra.ι ℚ x)
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      change Bialgebra.counitAlgHom ℚ 𝔘 (UniversalEnvelopingAlgebra.ι ℚ (-x.transpose)) = _
      rw [hε, hε])
    (UniversalEnvelopingAlgebra.hom_ext ℚ <| LieHom.ext fun x => by
      have hΔ (y : Matrix (Fin 2) (Fin 2) ℚ) :
          Bialgebra.comulAlgHom ℚ 𝔘 (UniversalEnvelopingAlgebra.ι ℚ y) =
            UniversalEnvelopingAlgebra.ι ℚ y ⊗ₜ[ℚ] 1 +
              1 ⊗ₜ[ℚ] UniversalEnvelopingAlgebra.ι ℚ y := by
        show UniversalEnvelopingAlgebra.comulAlgHom ℚ _ (UniversalEnvelopingAlgebra.ι ℚ y) = _
        simp [UniversalEnvelopingAlgebra.comulAlgHom, UniversalEnvelopingAlgebra.primitiveLieHom]
      change Algebra.TensorProduct.map (UniversalEnvelopingAlgebra.lift ℚ _)
          (UniversalEnvelopingAlgebra.lift ℚ _)
          (Bialgebra.comulAlgHom ℚ 𝔘 (UniversalEnvelopingAlgebra.ι ℚ x)) =
        Bialgebra.comulAlgHom ℚ 𝔘 (UniversalEnvelopingAlgebra.lift ℚ _
          (UniversalEnvelopingAlgebra.ι ℚ x))
      rw [hΔ, UniversalEnvelopingAlgebra.lift_ι_apply]
      change _ = Bialgebra.comulAlgHom ℚ 𝔘 (UniversalEnvelopingAlgebra.ι ℚ (-x.transpose))
      rw [hΔ, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
        map_one, UniversalEnvelopingAlgebra.lift_ι_apply]
      rfl) : 𝔘 →ₐc[ℚ] 𝔘) : 𝔘 →ₐ[ℚ] 𝔘)

/-- Restricted along the twist, `x ∈ gl₂` acts on `ℚ²` by `-xᵀ` (the dual representation): at the
raising matrix `E₀₁` the action is `-E₁₀`, not `E₀₁` (restriction is not the identity). -/
theorem twist_std_ι (x : Matrix (Fin 2) (Fin 2) ℚ) (v : Fin 2 → ℚ) :
    (twist.obj std).ρ (UniversalEnvelopingAlgebra.ι ℚ x) v = (-x.transpose).mulVec v := by
  change std.ρ (UniversalEnvelopingAlgebra.lift ℚ _ (UniversalEnvelopingAlgebra.ι ℚ x)) v = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  exact std_ι (-x.transpose) v

/-- The monoidal structure of the restriction along the twist: since its `μ` is a morphism of
representations, the action of `x` on `twist ℚ² ⊗ twist ℚ²` is that of
`-xᵀ` on `ℚ² ⊗ ℚ²`, `(-xᵀ) v ⊗ w + v ⊗ (-xᵀ) w`; the value is read off through `μ`. -/
theorem twist_μ (x : Matrix (Fin 2) (Fin 2) ℚ) (v w : Fin 2 → ℚ) :
    (twist.obj std ⊗ twist.obj std).ρ (UniversalEnvelopingAlgebra.ι ℚ x) (v ⊗ₜ[ℚ] w) =
      (-x.transpose).mulVec v ⊗ₜ[ℚ] w + v ⊗ₜ[ℚ] (-x.transpose).mulVec w := by
  have h := LinearMap.congr_fun ((Functor.LaxMonoidal.μ twist std std).comm
    (UniversalEnvelopingAlgebra.ι ℚ x)) (v ⊗ₜ[ℚ] w)
  change (twist.obj std ⊗ twist.obj std).ρ (UniversalEnvelopingAlgebra.ι ℚ x) (v ⊗ₜ[ℚ] w) =
    (std ⊗ std).ρ (UniversalEnvelopingAlgebra.lift ℚ _ (UniversalEnvelopingAlgebra.ι ℚ x))
      (v ⊗ₜ[ℚ] w) at h
  rw [h, UniversalEnvelopingAlgebra.lift_ι_apply]
  exact tensor_std_ι (-x.transpose) v w

/-- Restriction along the twist keeps the underlying space (`restrict f ⋙ Forget = Forget`): the
dual representation of `ℚ²` has dimension `2`. -/
theorem finrank_twist_std :
    Module.finrank ℚ ((BialgebraRep.forget ℚ 𝔘).obj (twist.obj std)) = 2 := by
  rw [← Functor.comp_obj, BialgebraRep.restrict_comp_forget]
  show Module.finrank ℚ (Fin 2 → ℚ) = 2
  exact Module.finrank_fin_fun ℚ

/-- The standard representation is locally finite-dimensional: `ℚ²` itself is a
finite-dimensional stable subspace containing every vector. -/
theorem std_isLocallyFinite : BialgebraRep.IsLocallyFinite std := fun _ =>
  ⟨⊤, inferInstance, Submodule.mem_top, fun _ _ _ => Submodule.mem_top⟩

/-- An infinite-dimensional locally finite representation: the trivial representation on
`ℕ →₀ ℚ` (every vector spans a stable line). -/
theorem trivial_finsupp_isLocallyFinite :
    BialgebraRep.IsLocallyFinite (BialgebraRep.trivial (k := ℚ) 𝔘 (ℕ →₀ ℚ)) := by
  intro x
  refine ⟨ℚ ∙ x, inferInstance, Submodule.mem_span_singleton_self x, fun a w hw => ?_⟩
  change Algebra.ofId ℚ (Module.End ℚ (ℕ →₀ ℚ)) (Bialgebra.counitAlgHom ℚ 𝔘 a) w ∈ ℚ ∙ x
  exact Submodule.smul_mem _ (Bialgebra.counitAlgHom ℚ 𝔘 a) hw

/-- The tensor product `ℚ² ⊗ (ℕ →₀ ℚ)`, infinite-dimensional with `gl₂` acting non-trivially, is
locally finite-dimensional. -/
theorem std_tensor_trivial_isLocallyFinite :
    BialgebraRep.IsLocallyFinite (std ⊗ BialgebraRep.trivial (k := ℚ) 𝔘 (ℕ →₀ ℚ)) :=
  std_isLocallyFinite.tensor trivial_finsupp_isLocallyFinite

/-- The unit object of `Rep(U(gl₂))` is locally finite-dimensional, and so is `𝟙 ⊗ ℚ²`. -/
theorem unit_tensor_std_isLocallyFinite :
    BialgebraRep.IsLocallyFinite (𝟙_ (BialgebraRep ℚ 𝔘) ⊗ std) :=
  (BialgebraRep.isLocallyFinite_tensorUnit (k := ℚ) (U := 𝔘)).tensor std_isLocallyFinite

/-- The tensor product of the monoidal full subcategory of locally finite-dimensional
representations is that of `Rep(U)`. -/
theorem locallyFinite_tensor_obj :
    ((⟨std, std_isLocallyFinite⟩ : (BialgebraRep.IsLocallyFinite (k := ℚ) (U := 𝔘)).FullSubcategory)
      ⊗ ⟨std, std_isLocallyFinite⟩).obj = std ⊗ std :=
  rfl

/-- Non-example: the regular representation of `U(gl₂)` is not locally finite-dimensional. A
stable subspace containing `1` contains `u · 1 = u` for every `u`, so it is all of `U(gl₂)`,
which is infinite-dimensional: it maps onto `ℚ[X]` through `x ↦ tr(x) X`. -/
theorem regular_not_isLocallyFinite : ¬ BialgebraRep.IsLocallyFinite regular := by
  intro h
  obtain ⟨W, _, h1, hs⟩ := h (1 : 𝔘)
  have hall : ∀ u : 𝔘, u ∈ W := fun u => by
    have h2 : u * 1 ∈ W := hs u 1 h1
    rwa [mul_one] at h2
  have hfin : Module.Finite ℚ 𝔘 :=
    Module.Finite.of_surjective W.subtype fun u => ⟨⟨u, hall u⟩, rfl⟩
  let ψ : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ Polynomial ℚ :=
    { toFun := fun x => Polynomial.C x.trace * Polynomial.X
      map_add' := fun x y => by rw [Matrix.trace_add, map_add, add_mul]
      map_smul' := fun c x => by
        change Polynomial.C (c • x).trace * Polynomial.X =
          c • (Polynomial.C x.trace * Polynomial.X)
        rw [Matrix.trace_smul, smul_eq_mul, map_mul, Polynomial.smul_eq_C_mul, mul_assoc]
      map_lie' := fun {x y} => by
        change Polynomial.C (x * y - y * x).trace * Polynomial.X =
          Polynomial.C x.trace * Polynomial.X * (Polynomial.C y.trace * Polynomial.X) -
            Polynomial.C y.trace * Polynomial.X * (Polynomial.C x.trace * Polynomial.X)
        rw [Matrix.trace_sub, Matrix.trace_mul_comm x y, sub_self, map_zero, zero_mul]
        ring }
  let e : 𝔘 := UniversalEnvelopingAlgebra.ι ℚ (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ)
  have hX : UniversalEnvelopingAlgebra.lift ℚ ψ e = Polynomial.X := by
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    change Polynomial.C (Matrix.single 0 0 (1 : ℚ) : Matrix (Fin 2) (Fin 2) ℚ).trace *
      Polynomial.X = Polynomial.X
    rw [Matrix.trace_single_eq_same, map_one, one_mul]
  have hsurj : Function.Surjective (UniversalEnvelopingAlgebra.lift ℚ ψ) := fun p =>
    ⟨Polynomial.aeval e p, by
      rw [← Polynomial.aeval_algHom_apply (UniversalEnvelopingAlgebra.lift ℚ ψ) e p, hX,
        Polynomial.aeval_X_left_apply]⟩
  exact Polynomial.not_finite
    (Module.Finite.of_surjective (UniversalEnvelopingAlgebra.lift ℚ ψ).toLinearMap hsurj)

/-- The monoidal structure of restriction along the counit: its `μ` at `ℚ² ⊗ ℚ²` is the identity
of the underlying space. -/
theorem restrict_counit_μ (v w : Fin 2 → ℚ) :
    (Functor.LaxMonoidal.μ (BialgebraRep.restrict (Bialgebra.counitBialgHom ℚ 𝔘 : 𝔘 →ₐ[ℚ] ℚ))
      (BialgebraRep.trivial ℚ (Fin 2 → ℚ)) (BialgebraRep.trivial ℚ (Fin 2 → ℚ))).toLinearMap
        (v ⊗ₜ[ℚ] w) = v ⊗ₜ[ℚ] w :=
  rfl

/-! ### Modules over the algebra -/

section Modules

universe u v

variable {k : Type u} {U : Type v} [Field k] [Ring U] [Algebra k U]
  {M N : Type u} [AddCommGroup M] [Module k M] [Module U M] [IsScalarTower k U M]
  [AddCommGroup N] [Module k N] [Module U N] [IsScalarTower k U N]

/-- Left `U`-modules are representations, and the morphisms between them are the `U`-linear
maps. -/
theorem exists_hom_iff_smul (f : M →ₗ[k] N) :
    (∃ g : (⟨M, Algebra.lsmul k k M⟩ : BialgebraRep k U) ⟶ ⟨N, Algebra.lsmul k k N⟩,
      g.toLinearMap = f) ↔ ∀ (a : U) (m : M), f (a • m) = a • f m :=
  ⟨fun ⟨g, hg⟩ a m => hg ▸ LinearMap.congr_fun (g.comm a) m,
    fun h => ⟨⟨f, fun a => LinearMap.ext (h a)⟩, rfl⟩⟩

/-- Right modules are the representations of the opposite algebra: `U` acts on itself by right
multiplications. -/
theorem ρ_op_apply (U : Type u) [Ring U] [Algebra k U] (a b : U) :
    (⟨U, Algebra.lsmul k k U⟩ : BialgebraRep k Uᵐᵒᵖ).ρ (MulOpposite.op a) b = b * a :=
  rfl

end Modules

/-- A representation may be infinite-dimensional: the polynomials in one variable act on
themselves. -/
theorem exists_not_finite : ∃ X : BialgebraRep ℚ (Polynomial ℚ), ¬ Module.Finite ℚ X :=
  ⟨⟨Polynomial ℚ, Algebra.lmul ℚ (Polynomial ℚ)⟩, Polynomial.not_finite⟩

/-- Schur's lemma in a case: the endomorphisms of the representation of the `2 × 2` matrices on
column vectors are the scalars, a line in the four-dimensional space of linear maps. -/
theorem finrank_end_column :
    Module.finrank ℚ ((⟨Fin 2 → ℚ, Matrix.toLinAlgEquiv'.toAlgHom⟩ :
        BialgebraRep ℚ (Matrix (Fin 2) (Fin 2) ℚ)) ⟶
      ⟨Fin 2 → ℚ, Matrix.toLinAlgEquiv'.toAlgHom⟩) = 1 := by
  refine finrank_eq_one (𝟙 _) (fun h => ?_) fun f => ?_
  · have h1 := congrFun (LinearMap.congr_fun (congrArg BialgebraRep.Hom.toLinearMap h)
      (Pi.single 0 1)) 0
    exact one_ne_zero h1
  · let φ : (Fin 2 → ℚ) →ₗ[ℚ] Fin 2 → ℚ := f.toLinearMap
    refine ⟨φ (Pi.single 0 1) 0, BialgebraRep.Hom.ext (LinearMap.ext fun (v : Fin 2 → ℚ) => ?_)⟩
    let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.vecMulVec v (Pi.single 0 1)
    have h : φ (A.mulVec (Pi.single 0 1)) = A.mulVec (φ (Pi.single 0 1)) :=
      LinearMap.congr_fun (f.comm A) (Pi.single 0 1 : Fin 2 → ℚ)
    have hA (w : Fin 2 → ℚ) : A.mulVec w = w 0 • v := by
      rw [Matrix.vecMulVec_mulVec]
      simp
    rw [hA, hA, Pi.single_eq_same, one_smul] at h
    exact h.symm

/-- The forgetful functor to vector spaces is exact: with `BialgebraRep.forget_faithful` and its
monoidal structure this makes it a fibre functor. -/
theorem forget_exact (k U : Type) [Field k] [Ring U] [Algebra k U] :
    Limits.PreservesFiniteLimits (BialgebraRep.forget k U) ∧
      Limits.PreservesFiniteColimits (BialgebraRep.forget k U) := by
  constructor
  · have : Limits.PreservesLimitsOfSize.{0, 0} (BialgebraRep.toModuleCat k U) :=
      inferInstanceAs (Limits.PreservesLimitsOfSize (BialgebraRep.equivModuleCat k U).functor)
    have : Limits.PreservesLimitsOfSize.{0, 0} (ModuleCat.restrictScalars.{0} (algebraMap k U)) :=
      ⟨⟨inferInstance⟩⟩
    have : Limits.PreservesLimitsOfSize.{0, 0} (BialgebraRep.forget k U) :=
      Limits.preservesLimits_of_natIso (BialgebraRep.toModuleCatCompRestrictScalarsIso k U)
    infer_instance
  · have := BialgebraRep.forget_preservesColimits U k
    infer_instance

/-! ### The unit -/

section Unitors

universe u v

variable {k : Type u} {U : Type v} [Field k] [Ring U] [Bialgebra k U] (X : BialgebraRep k U)
  (a : U) (c : k) (x : X)

/-- The left unitor `𝟙 ⊗ X ⟶ X` is `c ⊗ x ↦ c x`. -/
theorem leftUnitor_hom_tmul : (λ_ X).hom.toLinearMap (c ⊗ₜ[k] x) = c • x :=
  rfl

/-- The right unitor `X ⊗ 𝟙 ⟶ X` is `x ⊗ c ↦ c x`. -/
theorem rightUnitor_hom_tmul : (ρ_ X).hom.toLinearMap (x ⊗ₜ[k] c) = c • x :=
  rfl

/-- The left unitor is `U`-linear: `∑ ε(a₁) c ⊗ a₂ x` goes to `a (c x)`. -/
theorem leftUnitor_hom_ρ_tmul :
    (λ_ X).hom.toLinearMap ((𝟙_ (BialgebraRep k U) ⊗ X).ρ a (c ⊗ₜ[k] x)) = X.ρ a (c • x) :=
  LinearMap.congr_fun ((λ_ X).hom.comm a) (c ⊗ₜ[k] x)

/-- The right unitor is `U`-linear: `∑ a₁ x ⊗ ε(a₂) c` goes to `a (c x)`. -/
theorem rightUnitor_hom_ρ_tmul :
    (ρ_ X).hom.toLinearMap ((X ⊗ 𝟙_ (BialgebraRep k U)).ρ a (x ⊗ₜ[k] c)) = X.ρ a (c • x) :=
  LinearMap.congr_fun ((ρ_ X).hom.comm a) (x ⊗ₜ[k] c)

end Unitors

/-! ### Finite-dimensional representations and duals -/

section FiniteDimensional

universe u v

variable (k : Type u) (U : Type v) [Field k] [Ring U]

/-- The finite-dimensional representations among all representations. -/
def ofFDRep [Algebra k U] : HopfAlgebra.FDRep k U ⥤ BialgebraRep k U where
  obj X := ⟨X.carrier, X.ρ⟩
  map f := ⟨f.toLinearMap, f.comm⟩

/-- The finite-dimensional representations form a full subcategory. -/
theorem ofFDRep_full_faithful [Algebra k U] : (ofFDRep k U).Full ∧ (ofFDRep k U).Faithful :=
  ⟨⟨fun f => ⟨⟨f.toLinearMap, f.comm⟩, rfl⟩⟩,
    ⟨fun h => HopfAlgebra.FDRep.Hom.ext (congrArg BialgebraRep.Hom.toLinearMap h)⟩⟩

/-- The finite-dimensional representations are those whose space is finite-dimensional. -/
theorem essImage_ofFDRep [Algebra k U] (X : BialgebraRep k U) :
    (ofFDRep k U).essImage X ↔ Module.Finite k X := by
  constructor
  · rintro ⟨Y, ⟨e⟩⟩
    have : Module.Finite k ((BialgebraRep.forget k U).obj ((ofFDRep k U).obj Y)) := Y.instFinite
    exact Module.Finite.equiv ((BialgebraRep.forget k U).mapIso e).toLinearEquiv
  · intro h
    exact ⟨⟨X.carrier, X.ρ⟩, ⟨Iso.refl X⟩⟩

/-- The finite-dimensional representations of a bialgebra form a monoidal subcategory. -/
theorem ofFDRep_tensor [Bialgebra k U] (X Y : HopfAlgebra.FDRep k U) :
    (ofFDRep k U).obj (X ⊗ Y) = (ofFDRep k U).obj X ⊗ (ofFDRep k U).obj Y ∧
      (ofFDRep k U).obj (𝟙_ _) = 𝟙_ _ :=
  ⟨rfl, rfl⟩

variable {k U} [HopfAlgebra k U] (X : HopfAlgebra.FDRep k U)

/-- Over a Hopf algebra a finite-dimensional representation `X` has a dual: `X*`, with evaluation
`X* ⊗ X ⟶ 𝟙` and coevaluation `𝟙 ⟶ X ⊗ X*`. -/
noncomputable abbrev exactPairing :
    ExactPairing ((ofFDRep k U).obj X) ((ofFDRep k U).obj X.dual) where
  coevaluation' := (ofFDRep k U).map (HopfAlgebra.FDRep.coevaluation X)
  evaluation' := (ofFDRep k U).map (HopfAlgebra.FDRep.evaluation X)
  coevaluation_evaluation' := BialgebraRep.Hom.ext (contractLeft_assoc_coevaluation k X)
  evaluation_coevaluation' := BialgebraRep.Hom.ext (contractLeft_assoc_coevaluation' k X)

/-- On the dual, `a` acts through the antipode: `(a φ)(x) = φ(S(a) x)`. -/
theorem dual_ρ_apply (a : U) (φ : Module.Dual k X.carrier) (x : X.carrier) :
    (show Module.Dual k X.carrier from ((ofFDRep k U).obj X.dual).ρ a φ) x =
      φ (X.ρ (HopfAlgebra.antipode k a) x) :=
  rfl

/-- The evaluation is `φ ⊗ x ↦ φ(x)`, and it is `U`-linear: `a` acts on its values by `ε(a)`. -/
theorem evaluation_ρ_tmul (a : U) (φ : Module.Dual k X.carrier) (x : X.carrier) :
    letI := exactPairing X
    (ε_ ((ofFDRep k U).obj X) ((ofFDRep k U).obj X.dual)).toLinearMap
        (((ofFDRep k U).obj X.dual ⊗ (ofFDRep k U).obj X).ρ a (φ ⊗ₜ[k] x)) =
      Coalgebra.counit (R := k) a • φ x :=
  letI := exactPairing X
  LinearMap.congr_fun ((ε_ ((ofFDRep k U).obj X) ((ofFDRep k U).obj X.dual)).comm a) (φ ⊗ₜ[k] x)

end FiniteDimensional

/-! ### A bialgebra that is not cocommutative -/

section Sweedler

open SweedlerTriangularModel

/-- In Sweedler's algebra `Δ x = x ⊗ g + 1 ⊗ x`, so that `x` acts on a tensor product by
`v ⊗ w ↦ x v ⊗ g w + v ⊗ x w`. -/
theorem tensor_ρ_skewPrimitive (V W : BialgebraRep ℚ H4) (v : V) (w : W) :
    (V ⊗ W).ρ H4.X (v ⊗ₜ[ℚ] w) = V.ρ H4.X v ⊗ₜ[ℚ] W.ρ H4.G w + v ⊗ₜ[ℚ] W.ρ H4.X w := by
  rw [BialgebraRep.tensorObj_ρ, H4.comul_eq, H4.comulL_X, map_add, map_add,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one]
  rfl

/-- The flip of the two factors is no morphism there: on the square of the regular representation,
`x (1 ⊗ 1) = x ⊗ g + 1 ⊗ x` is not symmetric. -/
theorem comm_not_hom :
    ¬ ∃ f : (⟨H4, Algebra.lmul ℚ H4⟩ ⊗ ⟨H4, Algebra.lmul ℚ H4⟩ : BialgebraRep ℚ H4) ⟶
        ⟨H4, Algebra.lmul ℚ H4⟩ ⊗ ⟨H4, Algebra.lmul ℚ H4⟩,
      f.toLinearMap = (TensorProduct.comm ℚ H4 H4).toLinearMap := by
  rintro ⟨f, hf⟩
  let V : BialgebraRep ℚ H4 := ⟨H4, Algebra.lmul ℚ H4⟩
  let W : BialgebraRep ℚ H4 := V ⊗ V
  have e : W.ρ H4.X ((1 : H4) ⊗ₜ[ℚ] (1 : H4)) = H4.X ⊗ₜ[ℚ] H4.G + (1 : H4) ⊗ₜ[ℚ] H4.X := by
    refine (tensor_ρ_skewPrimitive V V (1 : H4) (1 : H4)).trans ?_
    change (H4.X * 1) ⊗ₜ[ℚ] (H4.G * 1) + 1 ⊗ₜ[ℚ] (H4.X * 1) = _
    rw [mul_one, mul_one]
    rfl
  have h : TensorProduct.comm ℚ H4 H4 (H4.X ⊗ₜ[ℚ] H4.G + (1 : H4) ⊗ₜ[ℚ] H4.X) =
      H4.X ⊗ₜ[ℚ] H4.G + (1 : H4) ⊗ₜ[ℚ] H4.X :=
    ((congrArg (TensorProduct.comm ℚ H4 H4) e.symm).trans (LinearMap.congr_fun hf _).symm).trans
      ((LinearMap.congr_fun (f.comm H4.X) ((1 : H4) ⊗ₜ[ℚ] (1 : H4))).trans
        ((congrArg (W.ρ H4.X) (LinearMap.congr_fun hf _)).trans e))
  let p : H4 →ₗ[ℚ] ℚ := ⟨⟨H4.a, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let q : H4 →ₗ[ℚ] ℚ := ⟨⟨H4.c, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have h2 := congrArg (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ p q)) h
  simp [p, q, H4.X, H4.G, H4.one_def] at h2

end Sweedler

end BialgebraRepSanity
