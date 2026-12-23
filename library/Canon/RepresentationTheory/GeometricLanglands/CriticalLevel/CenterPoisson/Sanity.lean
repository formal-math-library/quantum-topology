import Canon.Algebra.Vertex.FieldTheory.VertexAlgebra
import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.CenterPoisson
import Canon.RepresentationTheory.GeometricLanglands.Oper.Poisson
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

open Function VertexOperator

noncomputable section

namespace Algebra.DeformationSanity

section General

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {ℏ : R}
  (hℏ : IsSMulRegular M ℏ)

/-- `μ(a, b)/ℏ = c` as soon as `ℏ c = μ(a, b)`. -/
theorem dividedLeft_eq_of_smul {μ : M →ₗ[R] M →ₗ[R] M} (a : LinearMap.centralModSMul ℏ μ)
    {b c : M} (h : ℏ • c = μ a b) : LinearMap.dividedLeft hℏ a b = c :=
  hℏ (by dsimp only; rw [LinearMap.smul_dividedLeft]; exact h.symm)

end General

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {ℏ : R} (hℏ : IsSMulRegular A ℏ)

/-- The derivation `b̄ ↦ [a, b]/ℏ mod ℏ` on a class. -/
theorem fiberDerivation_mk
    (a : LinearMap.centralModSMul ℏ (LinearMap.mul R A - (LinearMap.mul R A).flip)) (b : A) :
    (fiberDerivation hℏ a : Module.End R (A ⧸ deformationIdeal ℏ A)) (Ideal.Quotient.mk _ b) =
      Ideal.Quotient.mk _ (LinearMap.dividedLeft hℏ a b) :=
  rfl

/-- Changing the lift `a` to `a' = a + ℏc` adds `[c, b]` to `[a, b]/ℏ`. -/
theorem dividedLeft_add_smul
    {a a' : LinearMap.centralModSMul ℏ (LinearMap.mul R A - (LinearMap.mul R A).flip)} {c : A}
    (h : ℏ • c = (a' : A) - a) (b : A) :
    LinearMap.dividedLeft hℏ a' b = LinearMap.dividedLeft hℏ a b + (c * b - b * c) :=
  hℏ (by
    dsimp only
    rw [smul_add, LinearMap.smul_dividedLeft, LinearMap.smul_dividedLeft, smul_sub,
      ← smul_mul_assoc, ← mul_smul_comm, h]
    simp only [LinearMap.sub_apply, LinearMap.mul_apply', LinearMap.flip_apply, sub_mul, mul_sub]
    abel)

/-- The bracket does not depend on the deformation of `z`: for ANY lift `a` of `z`,
`{z, w} = [a, w̃]/ℏ mod ℏ`.
Catalogue: rt-con-poisson-bracket-center-via-deformation. -/
theorem deformationPoissonBracket_eq_of_lift
    (z w : Subalgebra.center R (A ⧸ deformationIdeal ℏ A))
    (a : LinearMap.centralModSMul ℏ (LinearMap.mul R A - (LinearMap.mul R A).flip))
    (ha : Ideal.Quotient.mk (deformationIdeal ℏ A) (a : A) = (z : A ⧸ deformationIdeal ℏ A)) :
    (deformationPoissonBracket hℏ z w : A ⧸ deformationIdeal ℏ A) =
      (fiberDerivation hℏ a : Module.End R (A ⧸ deformationIdeal ℏ A)) w := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (w : A ⧸ deformationIdeal ℏ A)
  have hlift : Ideal.Quotient.mk (deformationIdeal ℏ A) ((centralLift z : A)) =
      Ideal.Quotient.mk _ (a : A) :=
    (surjInv_eq Ideal.Quotient.mk_surjective _).trans ha.symm
  obtain ⟨c, hc⟩ := Ideal.Quotient.eq.1 hlift
  change (fiberDerivation hℏ (centralLift z) : Module.End R (A ⧸ deformationIdeal ℏ A)) w = _
  rw [← hb, fiberDerivation_mk, fiberDerivation_mk, dividedLeft_add_smul hℏ hc, map_add, map_sub,
    map_mul, map_mul, hb, Subalgebra.mem_center_iff.1 w.2 (Ideal.Quotient.mk _ c), sub_self,
    add_zero]

/-- The class of `1` (whose lifts differ from the central `1` by `ℏA`) is the zero outer
derivation: `z ↦ [δ_z]` sends genuinely central elements to inner derivations.
Catalogue: rt-con-deformation-critical-pairing-induced-outer-derivation-action. -/
theorem outerDerivationOfCenter_one :
    outerDerivationOfCenter hℏ 1 = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  have hlift : Ideal.Quotient.mk (deformationIdeal ℏ A)
      ((centralLift (1 : Subalgebra.center R (A ⧸ deformationIdeal ℏ A)) : A)) =
      Ideal.Quotient.mk _ 1 :=
    (surjInv_eq Ideal.Quotient.mk_surjective _).trans (map_one _).symm
  obtain ⟨c, hc⟩ := Ideal.Quotient.eq.1 hlift
  refine ⟨Ideal.Quotient.mk _ c, LinearMap.ext fun β ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective β
  rw [fiberDerivation_mk, dividedLeft_eq_of_smul hℏ
    (centralLift (1 : Subalgebra.center R (A ⧸ deformationIdeal ℏ A)))
    (b := b) (c := c * b - b * c) (by
    rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm, hc]
    simp only [LinearMap.sub_apply, LinearMap.mul_apply', LinearMap.flip_apply, sub_mul, mul_sub,
      one_mul, mul_one]
    abel)]
  simp only [LinearMap.sub_apply, LinearMap.mul_apply', LinearMap.flip_apply, map_sub, map_mul]

/-- Two lifts `a, a'` of the same central class give the same outer derivation. -/
theorem mk_fiberDerivation_eq
    {a a' : LinearMap.centralModSMul ℏ (LinearMap.mul R A - (LinearMap.mul R A).flip)} {c : A}
    (h : ℏ • c = (a' : A) - a) :
    (Submodule.Quotient.mk (fiberDerivation hℏ a') : OuterDerivation R (A ⧸ deformationIdeal ℏ A))
      = Submodule.Quotient.mk (fiberDerivation hℏ a) := by
  refine (Submodule.Quotient.eq _).2 ⟨Ideal.Quotient.mk _ c, LinearMap.ext fun β ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective β
  change Ideal.Quotient.mk (deformationIdeal ℏ A) (LinearMap.dividedLeft hℏ a' b) -
    Ideal.Quotient.mk (deformationIdeal ℏ A) (LinearMap.dividedLeft hℏ a b) = _
  rw [dividedLeft_add_smul hℏ h b, map_add, add_sub_cancel_left]
  simp only [LinearMap.sub_apply, LinearMap.mul_apply', LinearMap.flip_apply, map_sub, map_mul]

/-- `δ_{r a + a'} = r δ_a + δ_{a'}` for lifts central modulo `ℏ`. -/
theorem fiberDerivation_smul_add (r : R)
    (a a' : LinearMap.centralModSMul ℏ (LinearMap.mul R A - (LinearMap.mul R A).flip)) :
    fiberDerivation hℏ (r • a + a') = r • fiberDerivation hℏ a + fiberDerivation hℏ a' := by
  refine Subtype.ext (LinearMap.ext fun β ↦ ?_)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective β
  change Ideal.Quotient.mk (deformationIdeal ℏ A) (LinearMap.dividedLeft hℏ (r • a + a') b) =
    r • Ideal.Quotient.mk (deformationIdeal ℏ A) (LinearMap.dividedLeft hℏ a b) +
      Ideal.Quotient.mk (deformationIdeal ℏ A) (LinearMap.dividedLeft hℏ a' b)
  rw [dividedLeft_eq_of_smul hℏ (r • a + a') (b := b)
    (c := r • LinearMap.dividedLeft hℏ a b + LinearMap.dividedLeft hℏ a' b) (by
      rw [smul_add, smul_comm, LinearMap.smul_dividedLeft, LinearMap.smul_dividedLeft]
      simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply]), map_add, ← Ideal.Quotient.mkₐ_eq_mk R, map_smul]

/-- `z ↦ [δ_z]` is `R`-linear: `[δ_{c z + w}] = c [δ_z] + [δ_w]` in the `R`-module `Der^out`.
Catalogue: rt-con-deformation-critical-pairing-induced-outer-derivation-action. -/
theorem outerDerivationOfCenter_smul_add (r : R)
    (z w : Subalgebra.center R (A ⧸ deformationIdeal ℏ A)) :
    outerDerivationOfCenter hℏ (r • z + w) =
      r • outerDerivationOfCenter hℏ z + outerDerivationOfCenter hℏ w := by
  have hlift : Ideal.Quotient.mk (deformationIdeal ℏ A) ((centralLift (r • z + w) : A)) =
      Ideal.Quotient.mk _ ((r • centralLift z + centralLift w :
        LinearMap.centralModSMul ℏ (LinearMap.mul R A - (LinearMap.mul R A).flip)) : A) := by
    rw [Submodule.coe_add, Submodule.coe_smul, map_add, ← Ideal.Quotient.mkₐ_eq_mk R, map_smul]
    simp only [Ideal.Quotient.mkₐ_eq_mk, centralLift, surjInv_eq Ideal.Quotient.mk_surjective]
    rfl
  obtain ⟨c, hc⟩ := Ideal.Quotient.eq.1 hlift
  rw [outerDerivationOfCenter, mk_fiberDerivation_eq hℏ (a := r • centralLift z + centralLift w)
    hc, fiberDerivation_smul_add, Submodule.Quotient.mk_add,
    Submodule.Quotient.mk_smul]
  rfl

/-- For a commutative algebra the bracket vanishes (the degenerate case).
Catalogue: rt-con-poisson-bracket-center-via-deformation. -/
theorem deformationPoissonBracket_comm {C : Type*} [CommRing C] [Algebra R C]
    (hℏ : IsSMulRegular C ℏ) (z w : Subalgebra.center R (C ⧸ deformationIdeal ℏ C)) :
    deformationPoissonBracket hℏ z w = 0 := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (w : C ⧸ deformationIdeal ℏ C)
  refine Subtype.ext ?_
  change (fiberDerivation hℏ (centralLift z) : Module.End R (C ⧸ deformationIdeal ℏ C)) w = 0
  rw [← hb, fiberDerivation_mk, dividedLeft_eq_of_smul hℏ _ (b := b) (c := 0) (by
    simp only [smul_zero, LinearMap.sub_apply, LinearMap.mul_apply', LinearMap.flip_apply,
      mul_comm, sub_self]), map_zero]

/-- An element whose commutators all lie in `ℏA` has central class. -/
theorem mk_mem_center {a : A} (ha : ∀ b, ∃ c, ℏ • c = a * b - b * a) :
    Ideal.Quotient.mk (deformationIdeal ℏ A) a ∈
      Subalgebra.center R (A ⧸ deformationIdeal ℏ A) :=
  Subalgebra.mem_center_iff.2 fun β ↦ by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective β
    rw [← map_mul, ← map_mul]
    exact (Ideal.Quotient.eq.2 (ha b)).symm

/-- The family `(A, ℏ)` as the `FlatDeformation` of Oper.Poisson, with
`h = algebraMap R A ℏ` and `π = Ideal.Quotient.mk`. -/
def toFlatDeformation : FlatDeformation A (A ⧸ deformationIdeal ℏ A) where
  h := algebraMap R A ℏ
  h_mul_comm a := Algebra.commutes ℏ a
  h_mul_eq_zero a ha := hℏ (by
    change ℏ • a = ℏ • (0 : A)
    rw [smul_zero, Algebra.smul_def]; exact ha)
  π := Ideal.Quotient.mk _
  π_surjective := Ideal.Quotient.mk_surjective
  π_eq_zero_iff a := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨y, Algebra.smul_def ℏ y⟩
    · rintro ⟨b, rfl⟩; exact ⟨b, Algebra.smul_def ℏ b⟩

/-- Agreement: `{z, w}` is the `FlatDeformation.hayashiBracket` (Oper.Poisson,
rt-def-hayashi-bracket) of the family `(A, ℏ)`.
Catalogue: rt-con-poisson-bracket-center-via-deformation. -/
theorem deformationPoissonBracket_eq_hayashiBracket
    (z w : Subalgebra.center R (A ⧸ deformationIdeal ℏ A)) :
    (deformationPoissonBracket hℏ z w : A ⧸ deformationIdeal ℏ A) =
      (toFlatDeformation (R := R) hℏ).hayashiBracket
        ⟨z, Subring.mem_center_iff.2 (Subalgebra.mem_center_iff.1 z.2)⟩
        ⟨w, Subring.mem_center_iff.2 (Subalgebra.mem_center_iff.1 w.2)⟩ := by
  unfold FlatDeformation.hayashiBracket FlatDeformation.hayashiDerivation
  generalize_proofs p q r s t
  have hw : Ideal.Quotient.mk (deformationIdeal ℏ A) (surjInv q (w : A ⧸ _)) = w :=
    surjInv_eq q _
  rw [deformationPoissonBracket_eq_of_lift hℏ z w (centralLift z)
    (surjInv_eq Ideal.Quotient.mk_surjective _)]
  conv_lhs => rw [← hw]
  rw [fiberDerivation_mk]
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
  congr 1
  refine dividedLeft_eq_of_smul hℏ _ ?_
  simp only [LinearMap.sub_apply, LinearMap.mul_apply', LinearMap.flip_apply]
  rw [Algebra.smul_def]
  exact t.choose_spec.symm

/-- Agreement: modulo the `FlatDeformation.innerDerivations`, the underlying map of `δ_z`
is `FlatDeformation.outerHayashi z` of the family `(A, ℏ)` (Oper.Poisson,
rt-con-canonical-lie-algebroid-morphism-z-der-int).
Catalogue: rt-con-deformation-critical-pairing-induced-outer-derivation-action. -/
theorem outerDerivationOfCenter_eq_outerHayashi
    (z : Subalgebra.center R (A ⧸ deformationIdeal ℏ A)) :
    (Submodule.Quotient.mk
        (⇑(fiberDerivation hℏ (centralLift z) : Module.End R (A ⧸ deformationIdeal ℏ A))) :
        (A ⧸ deformationIdeal ℏ A → A ⧸ deformationIdeal ℏ A) ⧸
          FlatDeformation.innerDerivations (A ⧸ deformationIdeal ℏ A)) =
      (toFlatDeformation (R := R) hℏ).outerHayashi
        ⟨z, Subring.mem_center_iff.2 (Subalgebra.mem_center_iff.1 z.2)⟩ := by
  unfold FlatDeformation.outerHayashi
  congr 1
  funext a
  unfold FlatDeformation.hayashiDerivation
  have ha : Ideal.Quotient.mk (deformationIdeal ℏ A) (surjInv Ideal.Quotient.mk_surjective a) =
      a :=
    surjInv_eq Ideal.Quotient.mk_surjective _
  conv_lhs => rw [← ha]
  rw [fiberDerivation_mk]
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
  congr 1
  refine dividedLeft_eq_of_smul hℏ _ ?_
  simp only [LinearMap.sub_apply, LinearMap.mul_apply', LinearMap.flip_apply]
  rw [Algebra.smul_def]
  generalize_proofs _ _ hc
  exact hc.choose_spec.symm

/-- `S = {M ∈ M₂(ℤ) : M ≡ scalar mod 3}`. -/
def S : Subring (Matrix (Fin 2) (Fin 2) ℤ) where
  carrier := {M | 3 ∣ M 0 1 ∧ 3 ∣ M 1 0 ∧ 3 ∣ M 0 0 - M 1 1}
  mul_mem' {M N} hM hN := by
    obtain ⟨h1, h2, h3⟩ := hM
    obtain ⟨k1, k2, k3⟩ := hN
    simp only [Set.mem_ofPred_eq, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨dvd_add (dvd_mul_of_dvd_right k1 _) (dvd_mul_of_dvd_left h1 _),
      dvd_add (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_right k2 _), ?_⟩
    have e : M 0 0 * N 0 0 + M 0 1 * N 1 0 - (M 1 0 * N 0 1 + M 1 1 * N 1 1) =
        (M 0 0 - M 1 1) * N 0 0 + M 1 1 * (N 0 0 - N 1 1) + M 0 1 * N 1 0 - M 1 0 * N 0 1 := by
      ring
    rw [e]
    exact dvd_sub (dvd_add (dvd_add (dvd_mul_of_dvd_left h3 _) (dvd_mul_of_dvd_right k3 _))
      (dvd_mul_of_dvd_left h1 _)) (dvd_mul_of_dvd_left h2 _)
  one_mem' := by simp
  add_mem' {M N} hM hN := by
    obtain ⟨h1, h2, h3⟩ := hM
    obtain ⟨k1, k2, k3⟩ := hN
    simp only [Set.mem_ofPred_eq, Matrix.add_apply, add_sub_add_comm]
    exact ⟨dvd_add h1 k1, dvd_add h2 k2, dvd_add h3 k3⟩
  zero_mem' := by simp
  neg_mem' {M} hM := by
    obtain ⟨h1, h2, h3⟩ := hM
    simp only [Set.mem_ofPred_eq, Matrix.neg_apply, dvd_neg, neg_sub_neg]
    exact ⟨h1, h2, dvd_sub_comm.1 h3⟩

/-- Membership in `S`. -/
theorem mem_S {M : Matrix (Fin 2) (Fin 2) ℤ} :
    M ∈ S ↔ 3 ∣ M 0 1 ∧ 3 ∣ M 1 0 ∧ 3 ∣ M 0 0 - M 1 1 :=
  Iff.rfl

/-- `3` is a non-zero-divisor on `S`. -/
theorem regular : IsSMulRegular S (3 : ℤ) := fun a b h ↦ by
  have h' : (3 : ℤ) • (a : Matrix (Fin 2) (Fin 2) ℤ) = (3 : ℤ) • (b : Matrix (Fin 2) (Fin 2) ℤ) :=
    congrArg Subtype.val h
  apply Subtype.ext
  ext i j
  have := congrFun (congrFun h' i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  omega

/-- The `ℤ`-action on `S` is computed in `M₂(ℤ)`. -/
theorem coe_three_smul (c : S) :
    (((3 : ℤ) • c : S) : Matrix (Fin 2) (Fin 2) ℤ) = (3 : ℤ) • (c : Matrix (Fin 2) (Fin 2) ℤ) :=
  rfl

/-- `x = diag(1, -2)`. -/
def x : S := ⟨!![1, 0; 0, -2], mem_S.2 ⟨by norm_num, by norm_num, by norm_num⟩⟩

/-- `y = 3E₁₂`. -/
def y : S := ⟨!![0, 3; 0, 0], mem_S.2 ⟨by norm_num, by norm_num, by norm_num⟩⟩

/-- `[x, b] ∈ 3S` for every `b ∈ S`. -/
theorem x_comm (b : S) : ∃ c : S, (3 : ℤ) • c = x * b - b * x := by
  obtain ⟨h1, h2, -⟩ := mem_S.1 b.2
  refine ⟨⟨!![0, (b : Matrix (Fin 2) (Fin 2) ℤ) 0 1; -(b : Matrix (Fin 2) (Fin 2) ℤ) 1 0, 0],
    mem_S.2 ⟨by simpa using h1, by simpa using h2, by simp⟩⟩, Subtype.ext ?_⟩
  rw [coe_three_smul]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [-zsmul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (try simp [x]) <;> ring

/-- `[y, b] ∈ 3S` for every `b ∈ S`. -/
theorem y_comm (b : S) : ∃ c : S, (3 : ℤ) • c = y * b - b * y := by
  obtain ⟨-, h2, h3⟩ := mem_S.1 b.2
  refine ⟨⟨!![(b : Matrix (Fin 2) (Fin 2) ℤ) 1 0,
      (b : Matrix (Fin 2) (Fin 2) ℤ) 1 1 - (b : Matrix (Fin 2) (Fin 2) ℤ) 0 0;
      0, -(b : Matrix (Fin 2) (Fin 2) ℤ) 1 0],
    mem_S.2 ⟨by simpa using dvd_sub_comm.1 h3, by simp, by simpa using dvd_sub h2 (dvd_neg.2 h2)⟩⟩,
    Subtype.ext ?_⟩
  rw [coe_three_smul]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [-zsmul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (try simp [y]) <;> ring

/-- `x` as a lift central modulo `3`. -/
def xLift : LinearMap.centralModSMul (3 : ℤ) (LinearMap.mul ℤ S - (LinearMap.mul ℤ S).flip) :=
  ⟨x, fun b ↦ LinearMap.mem_range.2 (x_comm b)⟩

/-- `y` as a lift central modulo `3`. -/
def yLift : LinearMap.centralModSMul (3 : ℤ) (LinearMap.mul ℤ S - (LinearMap.mul ℤ S).flip) :=
  ⟨y, fun b ↦ LinearMap.mem_range.2 (y_comm b)⟩

/-- `x̄ ∈ Z(S/3S)`. -/
def xbar : Subalgebra.center ℤ (S ⧸ deformationIdeal (3 : ℤ) S) := ⟨_, mk_mem_center x_comm⟩

/-- `ȳ ∈ Z(S/3S)`. -/
def ybar : Subalgebra.center ℤ (S ⧸ deformationIdeal (3 : ℤ) S) := ⟨_, mk_mem_center y_comm⟩

/-- `ȳ ≠ 0`, since `E₁₂ ∉ S`. -/
theorem ybar_ne_zero : Ideal.Quotient.mk (deformationIdeal (3 : ℤ) S) y ≠ 0 := by
  intro h
  obtain ⟨c, hc⟩ := Ideal.Quotient.eq_zero_iff_mem.1 h
  have h1 := (mem_S.1 c.2).1
  have h' : (3 : ℤ) • (c : Matrix (Fin 2) (Fin 2) ℤ) = (y : Matrix (Fin 2) (Fin 2) ℤ) :=
    congrArg Subtype.val hc
  have := congrFun (congrFun h' 0) 1
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  simp [y] at this
  omega

/-- In the congruence family, `{x̄, ȳ} = ȳ` (`[x, y] = 9E₁₂ = 3y`).
Catalogue: rt-con-poisson-bracket-center-via-deformation. -/
theorem deformationPoissonBracket_xbar_ybar :
    (deformationPoissonBracket regular xbar ybar : S ⧸ deformationIdeal (3 : ℤ) S) =
      Ideal.Quotient.mk _ y := by
  rw [deformationPoissonBracket_eq_of_lift regular xbar ybar xLift rfl]
  change (fiberDerivation regular xLift : Module.End ℤ (S ⧸ deformationIdeal (3 : ℤ) S))
    (Ideal.Quotient.mk (deformationIdeal (3 : ℤ) S) y) = _
  rw [fiberDerivation_mk, dividedLeft_eq_of_smul regular xLift (b := y) (c := y)]
  refine Subtype.ext ?_
  rw [coe_three_smul]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [-zsmul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [x, y, xLift]

/-- Skew-symmetry in the example: `{ȳ, x̄} = -ȳ`.
Catalogue: rt-con-poisson-bracket-center-via-deformation. -/
theorem deformationPoissonBracket_ybar_xbar :
    (deformationPoissonBracket regular ybar xbar : S ⧸ deformationIdeal (3 : ℤ) S) =
      Ideal.Quotient.mk _ (-y) := by
  rw [deformationPoissonBracket_eq_of_lift regular ybar xbar yLift rfl]
  change (fiberDerivation regular yLift : Module.End ℤ (S ⧸ deformationIdeal (3 : ℤ) S))
    (Ideal.Quotient.mk (deformationIdeal (3 : ℤ) S) x) = _
  rw [fiberDerivation_mk, dividedLeft_eq_of_smul regular yLift (b := x) (c := -y)]
  refine Subtype.ext ?_
  rw [coe_three_smul]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [-zsmul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp [x, y, yLift]

/-- `x̄` acts by a non-inner derivation: its outer class is not zero (inner derivations of the
commutative `S/3S` vanish, while `ȳ ↦ ȳ ≠ 0`).
Catalogue: rt-con-deformation-critical-pairing-induced-outer-derivation-action. -/
theorem outerDerivationOfCenter_xbar_ne_zero :
    outerDerivationOfCenter regular xbar ≠ 0 := by
  intro h
  obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
  have h2 : (fiberDerivation regular (centralLift xbar) :
      Module.End ℤ (S ⧸ deformationIdeal (3 : ℤ) S))
      (Ideal.Quotient.mk (deformationIdeal (3 : ℤ) S) y) =
      Ideal.Quotient.mk (deformationIdeal (3 : ℤ) S) y :=
    deformationPoissonBracket_xbar_ybar
  have hc : u * Ideal.Quotient.mk (deformationIdeal (3 : ℤ) S) y =
      Ideal.Quotient.mk _ y * u :=
    Subalgebra.mem_center_iff.1 ybar.2 u
  have := LinearMap.congr_fun hu (Ideal.Quotient.mk _ y)
  rw [h2] at this
  simp only [LinearMap.sub_apply, LinearMap.mul_apply', LinearMap.flip_apply] at this
  rw [hc, sub_self] at this
  exact ybar_ne_zero this

end Algebra.DeformationSanity

namespace VertexAlgebra.DeformationSanity

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (𝒱 : VertexAlgebra R V) {ℏ : R}
  (hℏ : IsSMulRegular V ℏ)

/-- Descent in `A`: for ANY lift `a` of `A`, `{A_(n) B} = (a_(n) b̃)/ℏ mod ℏ`.
Catalogue: rt-con-vertex-poisson-structure-z-beta-0-center. -/
theorem vertexPoissonNProduct_eq_of_lift (n : ℕ) (A B : 𝒱.fiberCenter ℏ) (a c : V)
    (ha : Submodule.Quotient.mk a = (A : V ⧸ LinearMap.range (LinearMap.lsmul R V ℏ)))
    (hc : ℏ • c = ((𝒱.Y a)[[(n : ℤ)]]) (𝒱.fiberCenterLift ℏ B)) :
    𝒱.vertexPoissonNProduct hℏ n A B = Submodule.Quotient.mk c := by
  rw [VertexAlgebra.vertexPoissonNProduct, ← ha, Submodule.mapQ_apply,
    Algebra.DeformationSanity.dividedLeft_eq_of_smul hℏ _ hc]

/-- The `n`-th bracket reads the `n`-th product only: if every `a_(n)` vanishes, so does
`{A_(n) B}`.
Catalogue: rt-con-vertex-poisson-structure-z-beta-0-center. -/
theorem vertexPoissonNProduct_eq_zero_of_ncoeff (n : ℕ) (h : ∀ a : V, (𝒱.Y a)[[(n : ℤ)]] = 0)
    (A B : 𝒱.fiberCenter ℏ) : 𝒱.vertexPoissonNProduct hℏ n A B = 0 := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _
    (A : V ⧸ LinearMap.range (LinearMap.lsmul R V ℏ))
  rw [VertexAlgebra.vertexPoissonNProduct, ← ha, Submodule.mapQ_apply,
    Algebra.DeformationSanity.dividedLeft_eq_of_smul hℏ _ (b := a) (c := 0) (by
      rw [smul_zero]
      exact (LinearMap.congr_fun (h a) _).symm), Submodule.Quotient.mk_zero]

/-- Degenerate: in a commutative vertex algebra every class of `V/ℏV` is central and all brackets
vanish (`a_(n) b = a_(n) b_(-1)|0⟩ = b_(-1) a_(n)|0⟩ = 0` for `n ≥ 0`).
Catalogue: rt-con-vertex-poisson-structure-z-beta-0-center. -/
theorem vertexPoissonNProduct_of_isCommutative (h𝒱 : 𝒱.IsCommutative) :
    𝒱.fiberCenter ℏ = ⊤ ∧
      ∀ (n : ℕ) (A B : 𝒱.fiberCenter ℏ), 𝒱.vertexPoissonNProduct hℏ n A B = 0 := by
  have key : ∀ (a b : V) (n : ℕ), ((𝒱.Y a)[[(n : ℤ)]]) b = 0 := fun a b n ↦ by
    have := LinearMap.congr_fun (h𝒱 a b n (-1)).eq 𝒱.vacuum
    rw [Module.End.mul_apply, Module.End.mul_apply, 𝒱.ncoeff_neg_one_vacuum,
      𝒱.ncoeff_vacuum a n (Int.natCast_nonneg n), map_zero] at this
    exact this
  refine ⟨eq_top_iff.2 fun β _ ↦ ?_, fun n ↦
    vertexPoissonNProduct_eq_zero_of_ncoeff 𝒱 hℏ n fun a ↦ LinearMap.ext fun b ↦ key a b n⟩
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ β
  refine Submodule.mem_map.2 ⟨b, (Submodule.mem_iInf _).2 fun n a ↦ ?_, rfl⟩
  change ((𝒱.Y a)[[(n : ℤ)]]) b ∈ _
  rw [key]
  exact zero_mem _

/-- A lift `a` of a class of the centre `z` has `a_(n) c ∈ ℏV` for ALL `c` and `n ≥ 0`
(over a `ℚ`-algebra; from locality, the vacuum and translation laws). -/
theorem ncoeff_mem_range_of_mem_iInf [Algebra ℚ R] {a : V}
    (ha : a ∈ ⨅ n : ℕ, LinearMap.centralModSMul ℏ (𝒱.nProduct n).flip) (c : V) (n : ℕ) :
    ((𝒱.Y a)[[(n : ℤ)]]) c ∈ LinearMap.range (LinearMap.lsmul R V ℏ) := by
  set P := LinearMap.range (LinearMap.lsmul R V ℏ)
  have hP : ∀ (f : Module.End R V) (v : V), v ∈ P → f v ∈ P := by
    rintro f _ ⟨y, rfl⟩
    exact ⟨f y, by simp only [LinearMap.lsmul_apply, map_smul]⟩
  have hH : ∀ (x : V) (m : ℕ), ((𝒱.Y x)[[(m : ℤ)]]) a ∈ P := fun x m ↦
    (Submodule.mem_iInf _).1 ha m x
  have hdiv : ∀ (k : ℕ) (x : V), ((k : ℤ) + 1) • x ∈ P → x ∈ P := fun k x hx ↦ by
    have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
    have e : x = algebraMap ℚ R ((k : ℚ) + 1)⁻¹ • (((k : ℤ) + 1) • x) := by
      rw [← Int.cast_smul_eq_zsmul R, smul_smul]
      have : ((((k : ℤ) + 1 : ℤ)) : R) = algebraMap ℚ R ((k : ℚ) + 1) := by push_cast; simp
      rw [this, ← map_mul, inv_mul_cancel₀ hk, map_one, one_smul]
    rw [e]
    exact P.smul_mem _ hx
  have hA : ∀ (k j : ℕ) (x : V),
      ((𝒱.Y x)[[(j : ℤ)]]) (((𝒱.Y a)[[-(k : ℤ) - 1]]) 𝒱.vacuum) ∈ P := by
    intro k
    induction k with
    | zero =>
      intro j x
      rw [Nat.cast_zero, neg_zero, zero_sub, 𝒱.ncoeff_neg_one_vacuum]
      exact hH x j
    | succ k ih =>
      intro j x
      have ht := LinearMap.congr_fun (𝒱.lie_translation a (-(k : ℤ) - 1)) 𝒱.vacuum
      change 𝒱.translation (((𝒱.Y a)[[-(k : ℤ) - 1]]) 𝒱.vacuum) -
        ((𝒱.Y a)[[-(k : ℤ) - 1]]) (𝒱.translation 𝒱.vacuum) = _ at ht
      rw [𝒱.translation_vacuum, map_zero, sub_zero, LinearMap.smul_apply, neg_sub, sub_neg_eq_add,
        show (1 : ℤ) + k = k + 1 by ring] at ht
      have hx := LinearMap.congr_fun (𝒱.lie_translation x j) (((𝒱.Y a)[[-(k : ℤ) - 1]]) 𝒱.vacuum)
      change 𝒱.translation (((𝒱.Y x)[[(j : ℤ)]]) (((𝒱.Y a)[[-(k : ℤ) - 1]]) 𝒱.vacuum)) -
        ((𝒱.Y x)[[(j : ℤ)]]) (𝒱.translation (((𝒱.Y a)[[-(k : ℤ) - 1]]) 𝒱.vacuum)) = _ at hx
      rw [ht, map_zsmul, LinearMap.smul_apply] at hx
      apply hdiv k
      have e : -((k + 1 : ℕ) : ℤ) - 1 = -(k : ℤ) - 1 - 1 := by push_cast; ring
      rw [e]
      have e2 : ((k : ℤ) + 1) • ((𝒱.Y x)[[(j : ℤ)]]) (((𝒱.Y a)[[-(k : ℤ) - 1 - 1]]) 𝒱.vacuum) =
          𝒱.translation (((𝒱.Y x)[[(j : ℤ)]]) (((𝒱.Y a)[[-(k : ℤ) - 1]]) 𝒱.vacuum)) -
            (-(j : ℤ)) • ((𝒱.Y x)[[(j : ℤ) - 1]]) (((𝒱.Y a)[[-(k : ℤ) - 1]]) 𝒱.vacuum) := by
        rw [← hx, sub_sub_cancel]
      rw [e2]
      refine P.sub_mem (hP _ _ (ih j x)) ?_
      cases j with
      | zero => rw [Nat.cast_zero, neg_zero, zero_smul]; exact P.zero_mem
      | succ j =>
        rw [show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring]
        exact Submodule.smul_of_tower_mem P _ (ih j x)
  have hA' : ∀ (l : ℤ) (j : ℕ) (x : V),
      ((𝒱.Y x)[[(j : ℤ)]]) (((𝒱.Y a)[[l]]) 𝒱.vacuum) ∈ P := by
    intro l j x
    rcases le_or_gt 0 l with hl | hl
    · rw [𝒱.ncoeff_vacuum a l hl, map_zero]; exact P.zero_mem
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, l = -(k : ℤ) - 1 := ⟨(-l - 1).toNat, by omega⟩
      exact hA k j x
  obtain ⟨N, hN⟩ := 𝒱.locality a c
  have key := LinearMap.congr_fun (hN ((n : ℤ) - N) (-1)) 𝒱.vacuum
  rw [LinearMap.sum_apply, Finset.sum_range_succ', LinearMap.zero_apply] at key
  have h1 : ∑ i ∈ Finset.range N, (((-1 : ℤ) ^ (i + 1) * (N.choose (i + 1) : ℤ)) •
      ⁅(𝒱.Y a)[[(n : ℤ) - N + N - ((i + 1 : ℕ) : ℤ)]],
        (𝒱.Y c)[[-1 + ((i + 1 : ℕ) : ℤ)]]⁆) 𝒱.vacuum ∈ P := by
    refine P.sum_mem fun i _ ↦ ?_
    rw [LinearMap.smul_apply]
    refine Submodule.smul_of_tower_mem P _ ?_
    change ((𝒱.Y a)[[_]]) (((𝒱.Y c)[[-1 + ((i + 1 : ℕ) : ℤ)]]) 𝒱.vacuum) -
      ((𝒱.Y c)[[-1 + ((i + 1 : ℕ) : ℤ)]]) (((𝒱.Y a)[[_]]) 𝒱.vacuum) ∈ P
    rw [show -1 + ((i + 1 : ℕ) : ℤ) = (i : ℤ) by push_cast; ring,
      𝒱.ncoeff_vacuum c i (Int.natCast_nonneg i), map_zero, zero_sub]
    exact P.neg_mem (hA' _ i c)
  have h0 : (((-1 : ℤ) ^ 0 * (N.choose 0 : ℤ)) •
      ⁅(𝒱.Y a)[[(n : ℤ) - N + N - ((0 : ℕ) : ℤ)]], (𝒱.Y c)[[-1 + ((0 : ℕ) : ℤ)]]⁆) 𝒱.vacuum =
      ((𝒱.Y a)[[(n : ℤ)]]) c := by
    rw [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, one_smul, Nat.cast_zero, add_zero,
      sub_zero, sub_add_cancel]
    change ((𝒱.Y a)[[(n : ℤ)]]) (((𝒱.Y c)[[-1]]) 𝒱.vacuum) -
      ((𝒱.Y c)[[-1]]) (((𝒱.Y a)[[(n : ℤ)]]) 𝒱.vacuum) = _
    rw [𝒱.ncoeff_neg_one_vacuum, 𝒱.ncoeff_vacuum a n (Int.natCast_nonneg n), map_zero, sub_zero]
  rw [h0] at key
  rw [eq_neg_of_add_eq_zero_right key]
  exact P.neg_mem h1

/-- Lift independence in `B` (and in `A`): for ANY lifts `a, b` of `A, B ∈ z` and any `c` with
`ℏ c = a_(n) b`, `{A_(n) B} = c mod ℏ` (over a `ℚ`-algebra).
Catalogue: rt-con-vertex-poisson-structure-z-beta-0-center. -/
theorem vertexPoissonNProduct_eq_of_lifts [Algebra ℚ R] (n : ℕ) (A B : 𝒱.fiberCenter ℏ)
    (a b c : V) (ha : Submodule.Quotient.mk a = (A : V ⧸ LinearMap.range (LinearMap.lsmul R V ℏ)))
    (hb : Submodule.Quotient.mk b = (B : V ⧸ LinearMap.range (LinearMap.lsmul R V ℏ)))
    (hc : ℏ • c = ((𝒱.Y a)[[(n : ℤ)]]) b) :
    𝒱.vertexPoissonNProduct hℏ n A B = Submodule.Quotient.mk c := by
  set P := LinearMap.range (LinearMap.lsmul R V ℏ)
  have hb₀ : Submodule.Quotient.mk (𝒱.fiberCenterLift ℏ B : V) = (B : V ⧸ P) :=
    (Submodule.mem_map.1 B.2).choose_spec.2
  obtain ⟨a₀, ha₀, ha₀A⟩ := Submodule.mem_map.1 A.2
  obtain ⟨c₀, hc₀⟩ := LinearMap.mem_range.1
    ((Submodule.mem_iInf _).1 (𝒱.fiberCenterLift ℏ B).2 n a)
  rw [LinearMap.lsmul_apply] at hc₀
  replace hc₀ : ℏ • c₀ = ((𝒱.Y a)[[(n : ℤ)]]) (𝒱.fiberCenterLift ℏ B) := hc₀
  rw [vertexPoissonNProduct_eq_of_lift 𝒱 hℏ n A B a c₀ ha hc₀]
  obtain ⟨d, hd⟩ := (Submodule.Quotient.eq P).1 (hb.trans hb₀.symm)
  obtain ⟨e, he⟩ := (Submodule.Quotient.eq P).1 (ha.trans ha₀A.symm)
  rw [LinearMap.lsmul_apply] at hd he
  have hcc : c - c₀ = ((𝒱.Y a)[[(n : ℤ)]]) d := hℏ (by
    dsimp only
    rw [smul_sub, hc, hc₀, ← map_sub, ← hd, map_smul])
  refine (Submodule.Quotient.eq P).2 ?_
  rw [← neg_sub, hcc, show a = a₀ + ℏ • e by rw [he]; abel]
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, LinearMap.add_apply,
    LinearMap.smul_apply]
  exact P.neg_mem (P.add_mem (ncoeff_mem_range_of_mem_iInf 𝒱 ha₀ d n)
    (LinearMap.mem_range.2 ⟨_, rfl⟩))

end VertexAlgebra.DeformationSanity
