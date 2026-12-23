import Canon.RepresentationTheory.GeometricLanglands.AffineHecke.FreeMonodromic
import Mathlib.Algebra.DualNumber

noncomputable section

open scoped MonoidAlgebra DualNumber

namespace Representation.FreeProunipotentSanity

open MonoidAlgebra

section general

variable (k : Type*) [CommRing k] (G : Type*) [CommGroup G]

/-- The fibre `k[G] ⧸ I^n` of `E_n`. -/
local notation "𝐐" n => k[G] ⧸ (augmentationIdeal k G ^ n • ⊤ : Submodule k[G] k[G])

/-- `[g] - 1` lies in the augmentation ideal.
Catalogue: rt-def-free-prounipotent-rank-one-local-system-e-t. -/
theorem of_sub_one_mem_augmentationIdeal (g : G) : of k G g - 1 ∈ augmentationIdeal k G := by
  simp [augmentationIdeal, RingHom.mem_ker]

/-- The augmentation ideal is proper: `1 ∉ I` (over a nonzero ring).
Catalogue: rt-def-free-prounipotent-rank-one-local-system-e-t. -/
theorem one_not_mem_augmentationIdeal [Nontrivial k] : (1 : k[G]) ∉ augmentationIdeal k G := by
  simp [augmentationIdeal, RingHom.mem_ker]

/-- `E_0 = 0`: the monodromy of `E_0` is the zero endomorphism (its fibre `k[G] ⧸ I^0` is zero).
Catalogue: rt-def-free-prounipotent-rank-one-local-system-e-t. -/
theorem freeUnipotent_zero_eq_zero (g : G) : freeUnipotent k G 0 g = 0 := by
  have : Subsingleton (𝐐 0) := by
    rw [Submodule.Quotient.subsingleton_iff, pow_zero, Ideal.one_eq_top, Submodule.top_smul]
  exact LinearMap.ext fun _ => Subsingleton.elim _ _

/-- `E_1` is the constant local system: its monodromy is trivial.
Catalogue: rt-def-free-prounipotent-rank-one-local-system-e-t. -/
theorem freeUnipotent_one_apply (g : G) (x : 𝐐 1) : freeUnipotent k G 1 g x = x := by
  induction x using Submodule.Quotient.induction_on with
  | H a =>
    change (Submodule.Quotient.mk (of k G g • a) : 𝐐 1) = Submodule.Quotient.mk a
    rw [Submodule.Quotient.eq,
      show of k G g • a - a = (of k G g - 1) • a by rw [sub_smul, one_smul]]
    exact Submodule.smul_mem_smul (by rw [pow_one]; exact of_sub_one_mem_augmentationIdeal k G g)
      Submodule.mem_top

/-- The monodromy of `E_n` is unipotent of order `n`: `(g - 1)^n = 0` on `E_n`.
Catalogue: rt-def-free-prounipotent-rank-one-local-system-e-t. -/
theorem freeUnipotent_sub_one_pow (n : ℕ) (g : G) : (freeUnipotent k G n g - 1) ^ n = 0 := by
  have key : ∀ (m : ℕ) (a : k[G]), ((freeUnipotent k G n g - 1) ^ m)
      (Submodule.Quotient.mk a : 𝐐 n) = Submodule.Quotient.mk ((of k G g - 1) ^ m * a) := by
    intro m
    induction m with
    | zero => intro a; simp
    | succ m ih =>
      intro a
      rw [pow_succ', Module.End.mul_apply, ih, LinearMap.sub_apply, Module.End.one_apply]
      change (Submodule.Quotient.mk (of k G g • ((of k G g - 1) ^ m * a)) : 𝐐 n) - _ = _
      rw [← Submodule.Quotient.mk_sub, smul_eq_mul]
      congr 1
      ring
  refine LinearMap.ext fun x => ?_
  induction x using Submodule.Quotient.induction_on with
  | H a =>
    rw [key, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul
      (Ideal.pow_mem_pow (of_sub_one_mem_augmentationIdeal k G g) n) Submodule.mem_top

/-- The projection `E → E_n` is `G`-equivariant: `E` is the limit of the `E_n` as local systems.
Catalogue: rt-def-free-prounipotent-rank-one-local-system-e-t. -/
theorem eval_freeProunipotent (n : ℕ) (g : G)
    (x : AdicCompletion (augmentationIdeal k G) k[G]) :
    AdicCompletion.eval (augmentationIdeal k G) k[G] n (freeProunipotent k G g x) =
      freeUnipotent k G n g (AdicCompletion.eval (augmentationIdeal k G) k[G] n x) :=
  (AdicCompletion.eval (augmentationIdeal k G) k[G] n).map_smul (of k G g) x

end general

section integers

/-- The fundamental group `ℤ = X_*(𝔾_m)` of the one-dimensional torus, written multiplicatively. -/
abbrev Z := Multiplicative ℤ

/-- The generator `t` of `Z`. -/
abbrev t : Z := Multiplicative.ofAdd 1

/-- The character `Z → ℚ[ε]ˣ`, `g ↦ 1 + log(g) ε`. -/
def dualChar : Z →* ℚ[ε] where
  toFun g := 1 + ((Multiplicative.toAdd g : ℤ) : ℚ) • DualNumber.eps
  map_one' := by simp
  map_mul' a b := by
    ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, add_comm]

/-- The algebra map `ℚ[Z] → ℚ[ε]` induced by `dualChar`. -/
def dualMap : ℚ[Z] →ₐ[ℚ] ℚ[ε] := lift ℚ ℚ[ε] Z dualChar

/-- On the augmentation ideal, `dualMap` has zero constant part. -/
theorem fst_dualMap_of_mem {x : ℚ[Z]} (hx : x ∈ augmentationIdeal ℚ Z) :
    (dualMap x).fst = 0 := by
  have h : (TrivSqZeroExt.fstHom ℚ ℚ ℚ).comp dualMap = lift ℚ ℚ Z 1 := by
    apply MonoidAlgebra.algHom_ext
    · intro g
      simp [dualMap, dualChar]
    · exact Subsingleton.elim _ _
  have := congrArg (fun f : ℚ[Z] →ₐ[ℚ] ℚ => f x) h
  simp only [AlgHom.comp_apply] at this
  rw [augmentationIdeal, RingHom.mem_ker] at hx
  exact this.trans hx

/-- `dualMap` kills `I² = I² • ⊤`. -/
theorem dualMap_eq_zero_of_mem {x : ℚ[Z]}
    (hx : x ∈ (augmentationIdeal ℚ Z ^ 2 • ⊤ : Submodule ℚ[Z] ℚ[Z])) : dualMap x = 0 := by
  have hII : augmentationIdeal ℚ Z ^ 2 ≤ RingHom.ker (dualMap : ℚ[Z] →+* ℚ[ε]) := by
    rw [pow_two, Ideal.mul_le]
    intro a ha b hb
    rw [RingHom.mem_ker]
    change dualMap (a * b) = 0
    have ha' := fst_dualMap_of_mem ha
    have hb' := fst_dualMap_of_mem hb
    rw [map_mul]
    ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, ha', hb']
  have hle : (augmentationIdeal ℚ Z ^ 2 • ⊤ : Submodule ℚ[Z] ℚ[Z]) ≤
      RingHom.ker (dualMap : ℚ[Z] →+* ℚ[ε]) := by
    refine Submodule.smul_le.2 fun r hr s _ => ?_
    rw [smul_eq_mul]
    exact Ideal.mul_mem_right s _ (hII hr)
  exact hle hx

/-- `t - 1 ∉ I²` in `ℚ[ℤ]`. -/
theorem of_t_sub_one_not_mem :
    of ℚ Z t - 1 ∉ (augmentationIdeal ℚ Z ^ 2 • ⊤ : Submodule ℚ[Z] ℚ[Z]) := by
  intro h
  have := congrArg TrivSqZeroExt.snd (dualMap_eq_zero_of_mem h)
  simp [dualMap, dualChar] at this

/-- `E_2` on `𝔾_m` is not the constant local system: the generator `t` acts nontrivially.
Catalogue: rt-def-free-prounipotent-rank-one-local-system-e-t. -/
theorem freeUnipotent_two_ne_one : freeUnipotent ℚ Z 2 t ≠ 1 := by
  intro h
  have h1 := LinearMap.congr_fun h (Submodule.Quotient.mk (1 : ℚ[Z]) :
    ℚ[Z] ⧸ (augmentationIdeal ℚ Z ^ 2 • ⊤ : Submodule ℚ[Z] ℚ[Z]))
  rw [Module.End.one_apply] at h1
  change (Submodule.Quotient.mk (of ℚ Z t • (1 : ℚ[Z])) :
    ℚ[Z] ⧸ (augmentationIdeal ℚ Z ^ 2 • ⊤ : Submodule ℚ[Z] ℚ[Z])) = _ at h1
  rw [Submodule.Quotient.eq,
    show of ℚ Z t • (1 : ℚ[Z]) - 1 = of ℚ Z t - 1 by rw [smul_eq_mul, mul_one]] at h1
  exact of_t_sub_one_not_mem h1

/-- `E` on `𝔾_m` has nontrivial monodromy: the generator `t` does not act as the identity.
Catalogue: rt-def-free-prounipotent-rank-one-local-system-e-t. -/
theorem freeProunipotent_ne_one : freeProunipotent ℚ Z t ≠ 1 := by
  intro h
  have h1 := LinearMap.congr_fun h (AdicCompletion.of (augmentationIdeal ℚ Z) ℚ[Z] 1)
  rw [Module.End.one_apply] at h1
  change of ℚ Z t • AdicCompletion.of (augmentationIdeal ℚ Z) ℚ[Z] 1 = _ at h1
  rw [← map_smul] at h1
  have h3 := congrArg (AdicCompletion.eval (augmentationIdeal ℚ Z) ℚ[Z] 2) h1
  rw [AdicCompletion.eval_of, AdicCompletion.eval_of, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq,
    show of ℚ Z t • (1 : ℚ[Z]) - 1 = of ℚ Z t - 1 by rw [smul_eq_mul, mul_one]] at h3
  exact of_t_sub_one_not_mem h3

/-- `I² • ⊤`, the submodule defining the fibre of `E_2`. -/
local notation "𝐏" => (augmentationIdeal ℚ Z ^ 2 • ⊤ : Submodule ℚ[Z] ℚ[Z])

theorem mem_sq_smul_top {x : ℚ[Z]} (hx : x ∈ augmentationIdeal ℚ Z ^ 2) : x ∈ 𝐏 := by
  simpa using Submodule.smul_mem_smul hx (Submodule.mem_top (x := (1 : ℚ[Z])))

/-- `g ↦ [g] - 1 mod I²` is additive in `log g`. -/
def logClass : ℤ →+ ℚ[Z] ⧸ 𝐏.restrictScalars ℚ :=
  AddMonoidHom.mk' (fun j => Submodule.Quotient.mk (of ℚ Z (Multiplicative.ofAdd j) - 1))
    fun a b => by
      rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq, ofAdd_add, map_mul]
      have : of ℚ Z (Multiplicative.ofAdd a) * of ℚ Z (Multiplicative.ofAdd b) - 1 -
          (of ℚ Z (Multiplicative.ofAdd a) - 1 + (of ℚ Z (Multiplicative.ofAdd b) - 1)) =
          (of ℚ Z (Multiplicative.ofAdd a) - 1) * (of ℚ Z (Multiplicative.ofAdd b) - 1) := by
        ring
      rw [this]
      exact mem_sq_smul_top (pow_two (augmentationIdeal ℚ Z) ▸ Ideal.mul_mem_mul
        (of_sub_one_mem_augmentationIdeal ℚ Z _) (of_sub_one_mem_augmentationIdeal ℚ Z _))

/-- The pair `(augmentation, log-derivative)`: `ℚ[Z] → ℚ × ℚ`, `[g] ↦ (1, log g)`. -/
def pairMap : ℚ[Z] →ₗ[ℚ] ℚ × ℚ :=
  LinearMap.prod ((TrivSqZeroExt.fstHom ℚ ℚ ℚ).toLinearMap.comp dualMap.toLinearMap)
    ((TrivSqZeroExt.sndHom ℚ ℚ).comp dualMap.toLinearMap)

theorem pairMap_of (g : Z) : pairMap (of ℚ Z g) = (1, ((Multiplicative.toAdd g : ℤ) : ℚ)) := by
  simp [pairMap, dualMap, dualChar]

/-- For `G = ℤ = X_*(𝔾_m)` over `ℚ`, the fibre `ℚ[ℤ] ⧸ I²` of `E_2` has rank `2`.
Catalogue: rt-def-free-prounipotent-rank-one-local-system-e-t. -/
theorem finrank_freeUnipotent_two :
    Module.finrank ℚ (ℚ[Z] ⧸ (augmentationIdeal ℚ Z ^ 2 • ⊤ : Submodule ℚ[Z] ℚ[Z])) = 2 := by
  let P := 𝐏.restrictScalars ℚ
  have hker : P ≤ LinearMap.ker pairMap := fun x hx => by
    have h := dualMap_eq_zero_of_mem (x := x) hx
    simp [pairMap, h]
  let L : ℚ[Z] ⧸ P →ₗ[ℚ] ℚ × ℚ := P.liftQ pairMap hker
  let ψ : ℚ × ℚ →ₗ[ℚ] ℚ[Z] ⧸ P :=
    LinearMap.coprod (LinearMap.toSpanSingleton ℚ _ (P.mkQ 1))
      (LinearMap.toSpanSingleton ℚ _ (P.mkQ (of ℚ Z t - 1)))
  have h1 : L.comp ψ = LinearMap.id := by
    ext <;> simp [L, ψ, pairMap, dualMap, dualChar]
  have h2 : ψ.comp L = LinearMap.id := by
    refine Submodule.linearMap_qext _ (MonoidAlgebra.lhom_ext' fun g => ?_)
    refine LinearMap.ext_ring ?_
    have hlog : logClass (Multiplicative.toAdd g) =
        Multiplicative.toAdd g • logClass 1 := by
      conv_lhs => rw [← mul_one (Multiplicative.toAdd g)]
      exact map_zsmul logClass (Multiplicative.toAdd g) 1
    simp only [LinearMap.comp_apply, lsingle_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
      LinearMap.id_comp, L, ψ, ← of_apply, pairMap_of, LinearMap.coprod_apply,
      LinearMap.toSpanSingleton_apply, one_smul]
    have := congrArg (fun y => Submodule.Quotient.mk (p := P) 1 + y) hlog
    simp only [logClass, AddMonoidHom.mk'_apply, ofAdd_toAdd] at this
    rw [← Submodule.Quotient.mk_add, add_sub_cancel] at this
    rw [this, Int.cast_smul_eq_zsmul]
  let e : (ℚ[Z] ⧸ P) ≃ₗ[ℚ] ℚ × ℚ := LinearEquiv.ofLinearMap L ψ h1 h2
  rw [← (Submodule.Quotient.restrictScalarsEquiv ℚ 𝐏).finrank_eq, e.finrank_eq]
  simp

end integers

end Representation.FreeProunipotentSanity
