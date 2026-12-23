import Canon.AlgebraicGeometry.Prestack.HomotopyType
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.Polynomial.Derivative

open Polynomial

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.Prestack.HomotopyType

/-- The algebra `ℚ[t] ⊕ ℚ[t] dt` of polynomial forms on `𝔸¹_ℚ`: `f + g dt`, with `dt² = 0`. -/
abbrev Forms := TrivSqZeroExt ℚ[X] ℚ[X]

/-- The functions `f ∈ ℚ[t]`, the degree-`0` forms (the `dt`-component vanishes). -/
def formsDeg0 : Submodule ℚ Forms :=
  LinearMap.ker ((TrivSqZeroExt.sndHom ℚ[X] ℚ[X]).restrictScalars ℚ)

/-- The forms `g dt`, the degree-`1` forms (the function component vanishes). -/
def formsDeg1 : Submodule ℚ Forms :=
  LinearMap.ker ((TrivSqZeroExt.fstHom ℚ ℚ[X] ℚ[X]).toLinearMap)

/-- The grading of `Ω*(𝔸¹_ℚ)`: functions in degree `0`, `ℚ[t] dt` in degree `1`, nothing above. -/
def formsDeg : ℕ → Submodule ℚ Forms
  | 0 => formsDeg0
  | 1 => formsDeg1
  | _ + 2 => ⊥

theorem mem_formsDeg0 {x : Forms} : x ∈ formsDeg 0 ↔ x.snd = 0 := Iff.rfl

theorem mem_formsDeg1 {x : Forms} : x ∈ formsDeg 1 ↔ x.fst = 0 := Iff.rfl

theorem mem_formsDeg_add_two {n : ℕ} {x : Forms} : x ∈ formsDeg (n + 2) ↔ x = 0 :=
  Submodule.mem_bot ℚ

/-- Every form splits as `f + g dt` with `f` of degree `0` and `g dt` of degree `1`. -/
def formsDecompose : Forms →ₗ[ℚ] DirectSum ℕ fun i => formsDeg i :=
  (DirectSum.lof ℚ ℕ (fun i => formsDeg i) 0).comp
      (LinearMap.codRestrict (formsDeg 0)
        ((TrivSqZeroExt.inlAlgHom ℚ ℚ[X] ℚ[X]).toLinearMap.comp
          (TrivSqZeroExt.fstHom ℚ ℚ[X] ℚ[X]).toLinearMap)
        fun x => by simp [mem_formsDeg0]) +
    (DirectSum.lof ℚ ℕ (fun i => formsDeg i) 1).comp
      (LinearMap.codRestrict (formsDeg 1)
        (((TrivSqZeroExt.inrHom ℚ[X] ℚ[X]).restrictScalars ℚ).comp
          ((TrivSqZeroExt.sndHom ℚ[X] ℚ[X]).restrictScalars ℚ))
        fun x => by simp [mem_formsDeg1])

instance formsGradedMonoid : SetLike.GradedMonoid formsDeg where
  one_mem := by simp [mem_formsDeg0]
  mul_mem := fun {i j} a b ha hb => by
    match i, j, ha, hb with
    | 0, 0, ha, hb =>
      rw [mem_formsDeg0] at ha hb ⊢; simp [ha, hb]
    | 0, 1, ha, hb =>
      rw [mem_formsDeg0] at ha; rw [mem_formsDeg1] at hb ⊢; simp [hb]
    | 1, 0, ha, hb =>
      rw [mem_formsDeg1] at ha ⊢; simp [ha]
    | 1, 1, ha, hb =>
      rw [mem_formsDeg1] at ha hb; rw [mem_formsDeg_add_two]
      ext <;> simp [ha, hb]
    | n + 2, _, ha, hb =>
      rw [mem_formsDeg_add_two] at ha; rw [ha, zero_mul]; exact Submodule.zero_mem _
    | 0, n + 2, ha, hb =>
      rw [mem_formsDeg_add_two] at hb; rw [hb, mul_zero]; exact Submodule.zero_mem _
    | 1, n + 2, ha, hb =>
      rw [mem_formsDeg_add_two] at hb; rw [hb, mul_zero]; exact Submodule.zero_mem _

theorem formsDecompose_apply (x : Forms) :
    formsDecompose x =
      DirectSum.of (fun i => formsDeg i) 0 ⟨TrivSqZeroExt.inl x.fst, by simp [mem_formsDeg0]⟩ +
        DirectSum.of (fun i => formsDeg i) 1 ⟨TrivSqZeroExt.inr x.snd, by simp [mem_formsDeg1]⟩ :=
  rfl

theorem coe_formsDecompose (x : Forms) :
    DirectSum.coeLinearMap formsDeg (formsDecompose x) = x := by
  rw [formsDecompose_apply, map_add, DirectSum.coeLinearMap_of, DirectSum.coeLinearMap_of]
  exact TrivSqZeroExt.inl_fst_add_inr_snd_eq x

theorem formsDecompose_coeLinearMap :
    formsDecompose.comp (DirectSum.coeLinearMap formsDeg) = LinearMap.id := by
  refine DirectSum.linearMap_ext ℚ fun i => LinearMap.ext fun ⟨x, hx⟩ => ?_
  simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
  rw [formsDecompose_apply]
  match i, hx with
  | 0, hx =>
    have hx' : x.snd = 0 := hx
    have h1 : (⟨TrivSqZeroExt.inr x.snd, by simp [mem_formsDeg1]⟩ : formsDeg 1) = 0 :=
      Subtype.ext (by simp [hx'])
    have h0 : (⟨TrivSqZeroExt.inl x.fst, by simp [mem_formsDeg0]⟩ : formsDeg 0) = ⟨x, hx⟩ :=
      Subtype.ext (by ext <;> simp [hx'])
    rw [h1, h0, map_zero, add_zero]; rfl
  | 1, hx =>
    have hx' : x.fst = 0 := hx
    have h0 : (⟨TrivSqZeroExt.inl x.fst, by simp [mem_formsDeg0]⟩ : formsDeg 0) = 0 :=
      Subtype.ext (by simp [hx'])
    have h1 : (⟨TrivSqZeroExt.inr x.snd, by simp [mem_formsDeg1]⟩ : formsDeg 1) = ⟨x, hx⟩ :=
      Subtype.ext (by ext <;> simp [hx'])
    rw [h1, h0, map_zero, zero_add]; rfl
  | n + 2, hx =>
    have hx' : x = 0 := (mem_formsDeg_add_two).1 hx
    subst hx'
    have h0 : (⟨TrivSqZeroExt.inl (0 : Forms).fst, by simp⟩ : formsDeg 0) = 0 :=
      Subtype.ext (by simp)
    have h1 : (⟨TrivSqZeroExt.inr (0 : Forms).snd, by simp⟩ : formsDeg 1) = 0 :=
      Subtype.ext (by simp)
    have h2 : (⟨0, hx⟩ : formsDeg (n + 2)) = 0 := rfl
    rw [h0, h1, h2, map_zero, map_zero, map_zero, add_zero]

/-- The grading `Ω* = Ω⁰ ⊕ Ω¹` of the forms on `𝔸¹_ℚ` makes them a graded `ℚ`-algebra. -/
instance formsGradedAlgebra : GradedAlgebra formsDeg where
  decompose' := formsDecompose
  left_inv := coe_formsDecompose
  right_inv y := LinearMap.congr_fun formsDecompose_coeLinearMap y

/-- The exterior derivative `d (f + g dt) = f' dt` on polynomial forms on `𝔸¹_ℚ`. -/
def formsD : Forms →ₗ[ℚ] Forms :=
  ((TrivSqZeroExt.inrHom ℚ[X] ℚ[X]).restrictScalars ℚ).comp
    (derivative.comp (TrivSqZeroExt.fstHom ℚ ℚ[X] ℚ[X]).toLinearMap)

@[simp] theorem fst_formsD (x : Forms) : (formsD x).fst = 0 := rfl

@[simp] theorem snd_formsD (x : Forms) : (formsD x).snd = derivative x.fst := rfl

/-- The commutative dg `ℚ`-algebra `Ω*(𝔸¹_ℚ) = ℚ[t] ⊕ ℚ[t] dt` of polynomial differential
forms on the affine line, `d f = f' dt`, `dt² = 0` (Deligne, La conjecture de Weil II, (5.1.2),
where differential forms on a variety serve as the standard example of a commutative dg
algebra). Its differential is non-zero: `d t = dt`. -/
def formsAffineLine : CommDGAlg.{0} ℚ where
  carrier := Forms
  deg := formsDeg
  d := formsD
  d_mem := fun {i a} ha => by
    match i, ha with
    | 0, _ => exact (mem_formsDeg1).2 (fst_formsD a)
    | 1, ha =>
      have ha' : a.fst = 0 := ha
      refine (mem_formsDeg_add_two).2 ?_
      ext <;> simp [ha']
    | n + 2, ha =>
      rw [(mem_formsDeg_add_two).1 ha, map_zero]; exact Submodule.zero_mem _
  d_d := fun a => by ext <;> simp
  d_mul := fun {i a} b ha => by
    match i, ha with
    | 0, ha =>
      have ha' : a.snd = 0 := ha
      ext
      · simp
      · simp [ha', derivative_mul, mul_comm]
    | 1, ha =>
      have ha' : a.fst = 0 := ha
      ext <;> simp [ha']
    | n + 2, ha =>
      rw [(mem_formsDeg_add_two).1 ha]; simp
  mul_comm_of_mem := fun {i j a b} ha hb => by
    match i, j, ha, hb with
    | 0, _, _, _ => simp [mul_comm]
    | 1, 0, _, _ => simp [mul_comm]
    | 1, 1, ha, hb =>
      have ha' : a.fst = 0 := ha
      have hb' : b.fst = 0 := hb
      ext <;> simp [ha', hb']
    | 1, n + 2, _, hb => rw [(mem_formsDeg_add_two).1 hb]; simp
    | n + 2, _, ha, _ => rw [(mem_formsDeg_add_two).1 ha]; simp

/-- The form `t ∈ Ω⁰(𝔸¹_ℚ)` has `d t = dt ≠ 0`: the differential of `formsAffineLine` is not
zero. -/
theorem formsAffineLine_d_ne_zero :
    formsAffineLine.d (TrivSqZeroExt.inl (X : ℚ[X])) ≠ 0 := by
  intro h
  have := congrArg TrivSqZeroExt.snd h
  change derivative (X : ℚ[X]) = 0 at this
  rw [derivative_X] at this
  exact one_ne_zero this

end RT.Witnesses.AlgebraicGeometry.Prestack.HomotopyType
