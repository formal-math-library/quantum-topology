import Canon.RingTheory.HopfAlgebra.Representation.Pivotal
import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

universe u v

open CategoryTheory MonoidalCategory HopfAlgebra HopfAlgebra.FDRep Module
open scoped TensorProduct

namespace PivotalSanity

section General
variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

/-- The component at `X` is the evaluation `ι` after the action of `g`. -/
theorem pivotalStructure_iso_hom_toLinearMap (g : PivotalElement k U) (X : FDRep k U) :
    ((pivotalStructure g).iso X).hom.toLinearMap = Module.Dual.eval k X ∘ₗ X.ρ g.val :=
  rfl

/-- D2: the component intertwines `ρ_X(a)` with `ρ_X(S²(a))**`, the action of `a` on `X**`. -/
theorem pivotalStructure_iso_hom_comp_ρ (g : PivotalElement k U) (X : FDRep k U) (a : U) :
    ((pivotalStructure g).iso X).hom.toLinearMap ∘ₗ X.ρ a =
      (X.ρ (antipode k (antipode k a))).dualMap.dualMap ∘ₗ
        ((pivotalStructure g).iso X).hom.toLinearMap :=
  ((pivotalStructure g).iso X).hom.comm a

/-- D3: the component sends `a · v` to `ι(S²(a) · (g · v))`, i.e. `g (a v) = S²(a) (g v)`. -/
theorem pivotalStructure_iso_hom_ρ_apply (g : PivotalElement k U) (X : FDRep k U) (a : U)
    (v : X) : ((pivotalStructure g).iso X).hom.toLinearMap (X.ρ a v) =
      Module.Dual.eval k X (X.ρ (antipode k (antipode k a)) (X.ρ g.val v)) :=
  LinearMap.ext fun φ : Module.Dual k X =>
    congrArg (fun Φ : Module.Dual k (Module.Dual k X) => Φ φ)
      (LinearMap.congr_fun (pivotalStructure_iso_hom_comp_ρ g X a) v)

/-- D4: on `X ⊗ Y` the component is `x ⊗ y ↦ ι(g x ⊗ g y)`, because `Δ g = g ⊗ g`. -/
theorem pivotalStructure_iso_tensor_apply (g : PivotalElement k U) (X Y : FDRep k U) (x : X)
    (y : Y) : ((pivotalStructure g).iso (X ⊗ Y)).hom.toLinearMap (x ⊗ₜ y) =
      Module.Dual.eval k ↥(X ⊗ Y) (X.ρ g.val x ⊗ₜ Y.ρ g.val y) := by
  change Module.Dual.eval k ↥(X ⊗ Y) ((X ⊗ Y).ρ g.val (x ⊗ₜ y)) = _
  congr 1
  change Module.endTensorEndAlgHom
    (Algebra.TensorProduct.map X.ρ Y.ρ (Coalgebra.comul (R := k) g.val)) (x ⊗ₜ[k] y) = _
  rw [g.isGroupLikeElem.comul_eq_tmul_self, Algebra.TensorProduct.map_tmul,
    Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul]

/-- The dimension `η ≫ (a_X ▷ X*) ≫ ε` of `X` is `tr ρ_X(g)` times the identity of `𝟙`. -/
theorem dim_pivotalStructure (g : PivotalElement k U) (X : FDRep k U) :
    (pivotalStructure g).dim X = quantumTrace g (𝟙 X) • 𝟙 (𝟙_ (FDRep k U)) := by
  classical
  refine Hom.ext (LinearMap.ext_ring ?_)
  change contractLeft k (Module.Dual k X) (TensorProduct.map
      (Module.Dual.eval k X ∘ₗ X.ρ g.val) LinearMap.id (coevaluation k X 1)) =
    LinearMap.trace k X (X.ρ g.val ∘ₗ LinearMap.id) • (1 : k)
  simp only [coevaluation_apply_one, map_sum, TensorProduct.map_tmul, contractLeft_apply,
    LinearMap.comp_apply, Module.Dual.eval_apply, LinearMap.id_apply, LinearMap.comp_id,
    smul_eq_mul, mul_one, LinearMap.trace_eq_matrix_trace k (Basis.ofVectorSpace k X),
    Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Module.Basis.coord_apply]

/-- The pivotal element `1` of a Hopf algebra with `S² = id` (a test term). -/
def pivotalOne (hS : ∀ x : U, antipode k (antipode k x) = x) : PivotalElement k U where
  val := 1
  isGroupLikeElem := IsGroupLikeElem.one
  antipode_antipode x := by rw [hS, antipode_one, mul_one, one_mul]

/-- With `S² = id` and `g = 1` the component is the evaluation `ι : X → X**`. -/
theorem pivotalStructure_one_iso_hom (hS : ∀ x : U, antipode k (antipode k x) = x)
    (X : FDRep k U) :
    ((pivotalStructure (pivotalOne hS)).iso X).hom.toLinearMap = Module.Dual.eval k X := by
  change Module.Dual.eval k X ∘ₗ X.ρ 1 = _
  rw [map_one]
  rfl

end General

/-- Sweedler's algebra `ℚ⟨g, x⟩/(x² = 0, g² = 1, gx = -xg)`, by its coordinates
`a + b g + c x + d gx` in the basis `1, g, x, gx`. -/
@[ext] structure Sweedler where
  /-- The coefficient of `1`. -/
  a : ℚ
  /-- The coefficient of `g`. -/
  b : ℚ
  /-- The coefficient of `x`. -/
  c : ℚ
  /-- The coefficient of `gx`. -/
  d : ℚ

namespace Sweedler

instance : Zero Sweedler := ⟨⟨0, 0, 0, 0⟩⟩
instance : One Sweedler := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add Sweedler := ⟨fun p q => ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d⟩⟩
instance : Neg Sweedler := ⟨fun p => ⟨-p.a, -p.b, -p.c, -p.d⟩⟩
instance : Mul Sweedler := ⟨fun p q => ⟨p.a * q.a + p.b * q.b, p.a * q.b + p.b * q.a,
  p.a * q.c + p.c * q.a + p.b * q.d - p.d * q.b, p.a * q.d + p.d * q.a + p.b * q.c - p.c * q.b⟩⟩

theorem zero_def : (0 : Sweedler) = ⟨0, 0, 0, 0⟩ := rfl
theorem one_def : (1 : Sweedler) = ⟨1, 0, 0, 0⟩ := rfl
theorem add_def (p q : Sweedler) : p + q = ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d⟩ := rfl
theorem neg_def (p : Sweedler) : -p = ⟨-p.a, -p.b, -p.c, -p.d⟩ := rfl
theorem mul_def (p q : Sweedler) : p * q = ⟨p.a * q.a + p.b * q.b, p.a * q.b + p.b * q.a,
    p.a * q.c + p.c * q.a + p.b * q.d - p.d * q.b,
    p.a * q.d + p.d * q.a + p.b * q.c - p.c * q.b⟩ := rfl

instance : Ring Sweedler where
  add_assoc p q r := by ext <;> simp only [add_def] <;> ring
  zero_add p := by ext <;> simp only [add_def, zero_def] <;> ring
  add_zero p := by ext <;> simp only [add_def, zero_def] <;> ring
  add_comm p q := by ext <;> simp only [add_def] <;> ring
  mul_assoc p q r := by ext <;> simp only [mul_def] <;> ring
  one_mul p := by ext <;> simp only [mul_def, one_def] <;> ring
  mul_one p := by ext <;> simp only [mul_def, one_def] <;> ring
  zero_mul p := by ext <;> simp only [mul_def, zero_def] <;> ring
  mul_zero p := by ext <;> simp only [mul_def, zero_def] <;> ring
  left_distrib p q r := by ext <;> simp only [mul_def, add_def] <;> ring
  right_distrib p q r := by ext <;> simp only [mul_def, add_def] <;> ring
  neg_add_cancel p := by ext <;> simp only [add_def, neg_def, zero_def] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The scalars `c ↦ c · 1`. -/
def ofRat : ℚ →+* Sweedler where
  toFun c := ⟨c, 0, 0, 0⟩
  map_one' := rfl
  map_mul' p q := by ext <;> simp only [mul_def] <;> ring
  map_zero' := rfl
  map_add' p q := by ext <;> simp only [add_def] <;> ring

instance : Algebra ℚ Sweedler :=
  ofRat.toAlgebra' fun c p => by ext <;> simp only [ofRat, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, mul_def] <;> ring

theorem smul_def' (c : ℚ) (p : Sweedler) : c • p = ⟨c * p.a, c * p.b, c * p.c, c * p.d⟩ := by
  rw [Algebra.smul_def]
  change ofRat c * p = _
  ext <;> simp only [ofRat, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_def] <;> ring

/-- The grouplike generator `g`. -/
def sg : Sweedler := ⟨0, 1, 0, 0⟩
/-- The skew-primitive generator `x`. -/
def sx : Sweedler := ⟨0, 0, 1, 0⟩
/-- The product `g x`. -/
def sy : Sweedler := ⟨0, 0, 0, 1⟩

@[simp] theorem sg_mul_sg : sg * sg = 1 := by
  ext <;> norm_num [mul_def, sg, one_def] <;> rfl
@[simp] theorem sg_mul_sx : sg * sx = sy := by ext <;> norm_num [mul_def, sg, sx, sy]
@[simp] theorem sg_mul_sy : sg * sy = sx := by ext <;> norm_num [mul_def, sg, sx, sy]
@[simp] theorem sx_mul_sg : sx * sg = -sy := by ext <;> norm_num [mul_def, sg, sx, sy, neg_def]
@[simp] theorem sx_mul_sx : sx * sx = 0 := by
  ext <;> norm_num [mul_def, sx, zero_def] <;> rfl
@[simp] theorem sx_mul_sy : sx * sy = 0 := by
  ext <;> norm_num [mul_def, sx, sy, zero_def] <;> rfl
@[simp] theorem sy_mul_sg : sy * sg = -sx := by ext <;> norm_num [mul_def, sg, sx, sy, neg_def]
@[simp] theorem sy_mul_sx : sy * sx = 0 := by
  ext <;> norm_num [mul_def, sx, sy, zero_def] <;> rfl
@[simp] theorem sy_mul_sy : sy * sy = 0 := by
  ext <;> norm_num [mul_def, sy, zero_def] <;> rfl

/-- The model is Sweedler's algebra: `g² = 1`, `x² = 0`, `g x = -x g`. -/
theorem relations : sg * sg = 1 ∧ sx * sx = 0 ∧ sg * sx = -(sx * sg) := by
  simp

theorem decomp (p : Sweedler) : p = p.a • (1 : Sweedler) + p.b • sg + p.c • sx + p.d • sy := by
  ext <;> simp [add_def, smul_def', one_def, sg, sx, sy]

/-- The linear map `H₄ → M` with values `v₁, v₂, v₃, v₄` on `1, g, x, gx`. -/
def coordLin {M : Type*} [AddCommGroup M] [Module ℚ M] (v₁ v₂ v₃ v₄ : M) :
    Sweedler →ₗ[ℚ] M where
  toFun p := p.a • v₁ + p.b • v₂ + p.c • v₃ + p.d • v₄
  map_add' p q := by simp only [add_def, add_smul]; abel
  map_smul' c p := by simp only [smul_def', mul_smul, RingHom.id_apply, smul_add]

section coordLin
variable {M : Type*} [AddCommGroup M] [Module ℚ M] (v₁ v₂ v₃ v₄ : M)
@[simp] theorem coordLin_one : coordLin v₁ v₂ v₃ v₄ 1 = v₁ := by simp [coordLin, one_def]
@[simp] theorem coordLin_sg : coordLin v₁ v₂ v₃ v₄ sg = v₂ := by simp [coordLin, sg]
@[simp] theorem coordLin_sx : coordLin v₁ v₂ v₃ v₄ sx = v₃ := by simp [coordLin, sx]
@[simp] theorem coordLin_sy : coordLin v₁ v₂ v₃ v₄ sy = v₄ := by simp [coordLin, sy]
end coordLin

theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module ℚ M] {f f' : Sweedler →ₗ[ℚ] M}
    (h1 : f 1 = f' 1) (hg : f sg = f' sg) (hx : f sx = f' sx) (hy : f sy = f' sy) : f = f' :=
  LinearMap.ext fun p => by rw [decomp p]; simp only [map_add, map_smul, h1, hg, hx, hy]

/-- `Δ(g) = g ⊗ g`, `Δ(x) = 1 ⊗ x + x ⊗ g` (so `Δ(gx) = g ⊗ gx + gx ⊗ 1`), `ε(g) = 1`,
`ε(x) = 0`, as printed in DSPS Example 3.5.6. -/
noncomputable instance : CoalgebraStruct ℚ Sweedler where
  comul := coordLin (1 ⊗ₜ 1) (sg ⊗ₜ sg) (1 ⊗ₜ sx + sx ⊗ₜ sg) (sg ⊗ₜ sy + sy ⊗ₜ 1)
  counit := coordLin 1 1 0 0

@[simp] theorem comul_one_eq : Coalgebra.comul (R := ℚ) (1 : Sweedler) = 1 ⊗ₜ 1 :=
  coordLin_one ..
@[simp] theorem comul_sg : Coalgebra.comul (R := ℚ) sg = sg ⊗ₜ sg := coordLin_sg ..
@[simp] theorem comul_sx : Coalgebra.comul (R := ℚ) sx = 1 ⊗ₜ sx + sx ⊗ₜ sg := coordLin_sx ..
@[simp] theorem comul_sy : Coalgebra.comul (R := ℚ) sy = sg ⊗ₜ sy + sy ⊗ₜ 1 := coordLin_sy ..
@[simp] theorem counit_one_eq : Coalgebra.counit (R := ℚ) (1 : Sweedler) = 1 := coordLin_one ..
@[simp] theorem counit_sg : Coalgebra.counit (R := ℚ) sg = 1 := coordLin_sg ..
@[simp] theorem counit_sx : Coalgebra.counit (R := ℚ) sx = 0 := coordLin_sx ..
@[simp] theorem counit_sy : Coalgebra.counit (R := ℚ) sy = 0 := coordLin_sy ..

theorem counit_apply' (p : Sweedler) : Coalgebra.counit (R := ℚ) p = p.a + p.b := by
  change coordLin (1 : ℚ) 1 0 0 p = _
  simp [coordLin]

noncomputable instance : Coalgebra ℚ Sweedler where
  coassoc := by
    refine linearMap_ext ?_ ?_ ?_ ?_ <;>
      simp [TensorProduct.tmul_add, TensorProduct.add_tmul] <;> abel
  rTensor_counit_comp_comul := by
    refine linearMap_ext ?_ ?_ ?_ ?_ <;> simp
  lTensor_counit_comp_comul := by
    refine linearMap_ext ?_ ?_ ?_ ?_ <;> simp

theorem comul_mul' (p q : Sweedler) : Coalgebra.comul (R := ℚ) (p * q) =
    Coalgebra.comul (R := ℚ) p * Coalgebra.comul (R := ℚ) q := by
  have h : (LinearMap.mul ℚ Sweedler).compr₂ (Coalgebra.comul (R := ℚ) (A := Sweedler)) =
      (LinearMap.mul ℚ (Sweedler ⊗[ℚ] Sweedler)).compl₁₂
        (Coalgebra.comul (R := ℚ) (A := Sweedler)) (Coalgebra.comul (R := ℚ) (A := Sweedler)) := by
    refine linearMap_ext ?_ ?_ ?_ ?_ <;> refine linearMap_ext ?_ ?_ ?_ ?_ <;>
      simp [mul_add, TensorProduct.tmul_neg, TensorProduct.neg_tmul] <;> abel
  simpa using LinearMap.congr_fun₂ h p q

noncomputable instance : Bialgebra ℚ Sweedler :=
  Bialgebra.mk' ℚ Sweedler counit_one_eq
    (by intro p q; simp only [counit_apply', mul_def]; ring)
    (by rw [comul_one_eq, Algebra.TensorProduct.one_def])
    (by intro p q; exact comul_mul' p q)

/-- The antipode `S(g) = g⁻¹ = g`, `S(x) = -x g⁻¹ = gx`, `S(gx) = -x` (DSPS Example 3.5.6). -/
noncomputable instance : HopfAlgebra ℚ Sweedler where
  antipode := coordLin 1 sg sy (-sx)
  mul_antipode_rTensor_comul := by
    refine linearMap_ext ?_ ?_ ?_ ?_
    · simp only [LinearMap.comp_apply, comul_one_eq, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
        coordLin_one, one_mul, counit_one_eq, Algebra.linearMap_apply, map_one]
    all_goals simp
  mul_antipode_lTensor_comul := by
    refine linearMap_ext ?_ ?_ ?_ ?_
    · simp only [LinearMap.comp_apply, comul_one_eq, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
        coordLin_one, one_mul, counit_one_eq, Algebra.linearMap_apply, map_one]
    all_goals simp

theorem antipode_apply' (p : Sweedler) : antipode ℚ p = ⟨p.a, p.b, -p.d, p.c⟩ := by
  change coordLin 1 sg sy (-sx) p = _
  ext <;> simp [coordLin, add_def, smul_def', one_def, sg, sx, sy, neg_def]

/-- `S²(x) = -x ≠ x`: `S²` is not the identity, so `g = 1` is not a pivotal element of `H₄`. -/
theorem antipode_antipode_sx_ne : antipode ℚ (antipode ℚ sx) ≠ sx := by
  intro h
  have := congrArg Sweedler.c h
  simp [antipode_apply', sx] at this
  norm_num at this

/-- The pivotal element `g` of `H₄`: grouplike, and `S²(p) = g p g⁻¹` (`S(g) = g`). -/
noncomputable def pivotalG : PivotalElement ℚ Sweedler where
  val := sg
  isGroupLikeElem := ⟨counit_sg, comul_sg⟩
  antipode_antipode p := by
    simp only [antipode_apply']
    ext <;> simp [mul_def, sg]

/-- The sign character `g ↦ -1`, `x ↦ 0`. -/
def signChar : Sweedler →ₐ[ℚ] ℚ where
  toFun p := p.a - p.b
  map_one' := by simp [one_def]
  map_mul' p q := by simp only [mul_def]; ring
  map_zero' := by simp [zero_def]
  map_add' p q := by simp only [add_def]; ring
  commutes' c := by change c - 0 = c; ring

/-- The one-dimensional representation of `H₄` on `ℚ` by the sign character. -/
noncomputable def signRep : FDRep ℚ Sweedler where
  carrier := ℚ
  ρ := (Algebra.ofId ℚ (Module.End ℚ ℚ)).comp signChar

theorem quantumDimension_signRep : quantumTrace pivotalG (𝟙 signRep) = -1 := by
  have h : signRep.ρ sg ∘ₗ LinearMap.id = (-1 : ℚ) • LinearMap.id :=
    LinearMap.ext fun r => by
      change (sg.a - sg.b) • r = (-1 : ℚ) • r
      norm_num [sg]
  change LinearMap.trace ℚ signRep (signRep.ρ sg ∘ₗ LinearMap.id) = -1
  rw [h, map_smul, LinearMap.trace_id]
  change (-1 : ℚ) • ((Module.finrank ℚ ℚ : ℕ) : ℚ) = -1
  rw [Module.finrank_self]
  norm_num

end Sweedler

open Sweedler

/-- P2, the inhabitant (DSPS Example 3.5.6): the pivotal structure of `g` on finite-dimensional
modules over Sweedler's Hopf algebra, where `S² ≠ id`. -/
noncomputable def sweedlerPivotalStructure : MonoidalCategory.PivotalStructure (FDRep ℚ Sweedler) :=
  pivotalStructure pivotalG

/-- In `Rep(H₄)` with the pivotal structure of `g`, the sign character has
dimension `-1`. Dropping `g`, or using `g²`, gives `+1`. -/
theorem dim_pivotalStructure_sweedler_signRep :
    sweedlerPivotalStructure.dim signRep = (-1 : ℚ) • 𝟙 (𝟙_ (FDRep ℚ Sweedler)) := by
  rw [sweedlerPivotalStructure, dim_pivotalStructure, quantumDimension_signRep]

/-- The character `tⁿ ↦ 2ⁿ` of `ℤ`, as scalars on `ℚ`. -/
noncomputable def twoChar : Multiplicative ℤ →* Module.End ℚ ℚ :=
  (algebraMap ℚ (Module.End ℚ ℚ)).toMonoidHom.comp
    ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)))

/-- The representation of `ℚ[ℤ]` on `ℚ` with the generator acting by `2`. -/
noncomputable def twoRep : FDRep ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)) where
  carrier := ℚ
  ρ := MonoidAlgebra.lift ℚ (Module.End ℚ ℚ) (Multiplicative ℤ) twoChar

/-- The antipode of the commutative `ℚ[ℤ]` squares to the identity. -/
theorem laurent_antipode_antipode (x : MonoidAlgebra ℚ (Multiplicative ℤ)) :
    antipode ℚ (antipode ℚ x) = x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | single m r => simp [MonoidAlgebra.antipode_single]

/-- The pivotal element `t` (the generator) of `ℚ[ℤ]`: grouplike and central, `S² = id`. -/
noncomputable def pivotalT : PivotalElement ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)) where
  val := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1
  isGroupLikeElem := MonoidAlgebra.isGroupLikeElem_single_one _
  antipode_antipode x := by
    rw [laurent_antipode_antipode, mul_comm _ x, mul_assoc,
      (MonoidAlgebra.isGroupLikeElem_single_one _).mul_antipode_cancel, mul_one]

/-- The dimension of `twoRep` at `t` is `2` (not `1/2`, `1` or `4`). -/
theorem dim_pivotalStructure_twoRep :
    (pivotalStructure pivotalT).dim twoRep =
      (2 : ℚ) • 𝟙 (𝟙_ (FDRep ℚ (MonoidAlgebra ℚ (Multiplicative ℤ)))) := by
  have h : twoRep.ρ pivotalT.val ∘ₗ LinearMap.id = (2 : ℚ) • LinearMap.id :=
    LinearMap.ext fun r => by
      change MonoidAlgebra.lift ℚ (Module.End ℚ ℚ) (Multiplicative ℤ) twoChar
        (MonoidAlgebra.single (Multiplicative.ofAdd 1) 1) r = (2 : ℚ) • r
      rw [MonoidAlgebra.lift_single, one_smul]
      simp only [twoChar, MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one,
        Units.coeHom_apply, Units.val_mk0, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
      rfl
  have hq : quantumTrace pivotalT (𝟙 twoRep) = 2 := by
    change LinearMap.trace ℚ twoRep (twoRep.ρ pivotalT.val ∘ₗ LinearMap.id) = 2
    rw [h, map_smul, LinearMap.trace_id]
    change (2 : ℚ) • ((Module.finrank ℚ ℚ : ℕ) : ℚ) = 2
    rw [Module.finrank_self]
    norm_num
  rw [dim_pivotalStructure, hq]

/-- T1 instance: at `g = 1` on `ℚ[ℤ]` (where `S² = id`) the component is the evaluation. -/
theorem pivotalStructure_one_laurent (X : FDRep ℚ (MonoidAlgebra ℚ (Multiplicative ℤ))) :
    ((pivotalStructure (pivotalOne laurent_antipode_antipode)).iso X).hom.toLinearMap =
      Module.Dual.eval ℚ X :=
  pivotalStructure_one_iso_hom _ X

end PivotalSanity
