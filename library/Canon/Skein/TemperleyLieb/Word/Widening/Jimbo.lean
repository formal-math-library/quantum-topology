import Canon.Skein.TemperleyLieb.Word
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

noncomputable section

namespace JimboWidening

open HeckeAlgebra

variable {Λ : Type*} [CommRing Λ]

/-- The quadratic relation of Jimbo's matrix on any two tensor factors: `Ř² = (s − s⁻¹) Ř + 1`. -/
theorem jimboMatrix_mul_self (s : Λˣ) {N n : ℕ} (p p' : Fin n) :
    jimboMatrix Λ s (N := N) p p' * jimboMatrix Λ s p p' =
      ((s : Λ) - ↑s⁻¹) • jimboMatrix Λ s p p' + 1 := by
  set M := jimboMatrix Λ s (N := N) p p' with hM
  have ττ : ∀ c : Fin n → Fin N, (c ∘ Equiv.swap p p') ∘ Equiv.swap p p' = c := fun c => by
    funext y; simp [Equiv.swap_apply_self]
  ext b a
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rcases lt_trichotomy (a p) (a p') with h | h | h
  · have hcol : ∀ c, M c a = if c = a ∘ Equiv.swap p p' then 1 else 0 := fun c => by
      simp [hM, jimboMatrix, h.ne, not_lt.2 h.le]
    have hcol' : ∀ c, M c (a ∘ Equiv.swap p p') =
        (if c = a then 1 else 0) + if c = a ∘ Equiv.swap p p' then (s : Λ) - ↑s⁻¹ else 0 :=
      fun c => by simp [hM, jimboMatrix, ττ, h.ne', h]
    simp only [hcol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      hcol']
    split_ifs <;> ring
  · have hfix : a ∘ Equiv.swap p p' = a := by
      funext y
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs with h1 h2
      · rw [h1]; exact h.symm
      · rw [h2]; exact h
      · rfl
    have hcol : ∀ c, M c a = if c = a then (s : Λ) else 0 := fun c => by
      simp [hM, jimboMatrix, h]
    simp only [hcol, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    split_ifs
    · linear_combination s.mul_inv
    · ring
  · have hcol : ∀ c, M c a =
        (if c = a ∘ Equiv.swap p p' then 1 else 0) + if c = a then (s : Λ) - ↑s⁻¹ else 0 :=
      fun c => by simp [hM, jimboMatrix, h.ne', h]
    have hcol' : ∀ c, M c (a ∘ Equiv.swap p p') = if c = a then 1 else 0 := fun c => by
      simp [hM, jimboMatrix, ττ, h.ne, not_lt.2 h.le]
    simp only [hcol, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hcol']
    split_ifs <;> ring

/-- The quadratic relation `Ř_i² = (s − s⁻¹) Ř_i + 1` in `End(V^{⊗n})`. -/
theorem jimboR_mul_self (s : Λˣ) (N n : ℕ) (i : Fin (n - 1)) :
    jimboR Λ s N n i * jimboR Λ s N n i = ((s : Λ) - ↑s⁻¹) • jimboR Λ s N n i + 1 := by
  rw [jimboR, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, jimboMatrix_mul_self, map_add,
    map_smul, Matrix.toLin'_one, Module.End.one_eq_id]

/-- The braid group maps to any group by `σ_i ↦ u` (the braid relations are
length-homogeneous). -/
def unitBraidHom {G : Type*} [Group G] (n : ℕ) (u : G) : BraidGroup n →* G :=
  PresentedGroup.toGroup (f := fun _ : Fin (n - 1) => u) <| by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have key : ∀ l : List (Fin (n - 1)),
        FreeGroup.lift (fun _ : Fin (n - 1) => u) (l.map FreeGroup.of).prod = u ^ l.length := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.prod_cons, map_mul, ih, FreeGroup.lift_apply_of,
          List.length_cons, pow_succ']
    simp only [Function.uncurry_apply_pair, CoxeterMatrix.braidRelation, map_mul, map_inv, key,
      CoxeterSystem.braidWord, CoxeterSystem.length_alternatingWord]
    rw [(CoxeterMatrix.A (n - 1)).symmetric j i, mul_inv_cancel]

/-- `x Ř_i` is a unit of `End(V^{⊗n})`, with inverse `x⁻¹ (Ř_i − (s − s⁻¹))`. -/
def jimboRUnit (x s : Λˣ) (N n : ℕ) (i : Fin (n - 1)) :
    (Module.End Λ ((Fin n → Fin N) → Λ))ˣ where
  val := (x : Λ) • jimboR Λ s N n i
  inv := (↑x⁻¹ : Λ) • (jimboR Λ s N n i - ((s : Λ) - ↑s⁻¹) • 1)
  val_inv := by
    rw [smul_mul_smul_comm, x.mul_inv, one_smul, mul_sub, mul_smul_comm, mul_one,
      jimboR_mul_self, add_sub_cancel_left]
  inv_val := by
    rw [smul_mul_smul_comm, x.inv_mul, one_smul, sub_mul, smul_mul_assoc, one_mul,
      jimboR_mul_self, add_sub_cancel_left]

/-- At `n = 2` an algebra map `Φ : H_2(x, s − s⁻¹) → End(V^{⊗2})` with `Φ(σ_1) = x Ř_1` exists for
all units `x`, `s` and every rank `N`: no relation between `x` and `s` is used. -/
theorem exists_jimboRep_two (x s : Λˣ) (N : ℕ) :
    ∃ Φ : HeckeAlgebra Λ x ((s : Λ) - ↑s⁻¹) 2 →ₐ[Λ] Module.End Λ ((Fin 2 → Fin N) → Λ),
      ∀ i, Φ (T i) = (x : Λ) • jimboR Λ s N 2 i := by
  set u := jimboRUnit x s N 2 ⟨0, by decide⟩
  let F : MonoidAlgebra Λ (BraidGroup 2) →ₐ[Λ] Module.End Λ ((Fin 2 → Fin N) → Λ) :=
    MonoidAlgebra.lift Λ _ (BraidGroup 2) ((Units.coeHom _).comp (unitBraidHom 2 u))
  have hF : ∀ b, F (MonoidAlgebra.of Λ _ b) = (unitBraidHom 2 u b : Module.End Λ _) :=
    fun b => by simp only [F, MonoidAlgebra.lift_of, MonoidHom.comp_apply, Units.coeHom_apply]
  have hσ : ∀ i : Fin (2 - 1), unitBraidHom 2 u (BraidGroup.sigma i) = u := fun i =>
    PresentedGroup.toGroup.of _
  have h0 : ∀ i : Fin (2 - 1), i = ⟨0, by decide⟩ := fun i => Fin.ext (by have := i.isLt; omega)
  refine ⟨RingQuot.liftAlgHom Λ ⟨F, ?_⟩, fun i => ?_⟩
  · rintro _ _ ⟨i⟩
    rw [map_sub, map_smul, map_smul, hF, hF, map_inv, hσ, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one]
    change (↑x⁻¹ : Λ) • ((x : Λ) • jimboR Λ s N 2 _) -
      (x : Λ) • ((↑x⁻¹ : Λ) • (jimboR Λ s N 2 _ - ((s : Λ) - ↑s⁻¹) • 1)) = _
    rw [smul_smul, smul_smul, x.inv_mul, x.mul_inv, one_smul, one_smul, sub_sub_cancel]
  · change RingQuot.liftAlgHom Λ ⟨F, _⟩ (RingQuot.mkAlgHom Λ _ (MonoidAlgebra.of Λ _ _)) = _
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, hF, hσ, h0 i]
    rfl

/-- At `n = 2`, for all units `x`, `s` and every rank `N`, `jimboRep` takes its existence branch:
`Φ(σ_1) = x Ř_1`. -/
theorem jimboRep_two_T (x s : Λˣ) (N : ℕ) :
    jimboRep Λ x s N 2 (T ⟨0, by decide⟩) = (x : Λ) • jimboR Λ s N 2 ⟨0, by decide⟩ := by
  unfold jimboRep
  rw [dif_pos (exists_jimboRep_two x s N)]
  exact (exists_jimboRep_two x s N).choose_spec _

/-- The unit `2` of `ℚ`. -/
def twoUnit : ℚˣ := Units.mk0 2 two_ne_zero

/-- The witness, first fact: over `ℚ` at `x = s = 2`, rank `N = 2`, `n = 2`, the declaration is
evaluated: `Φ(σ_1) = 2 Ř_1` (the existence branch is taken). -/
theorem jimboRep_witness :
    jimboRep ℚ twoUnit twoUnit 2 2 (T ⟨0, by decide⟩) =
      (2 : ℚ) • jimboR ℚ twoUnit 2 2 ⟨0, by decide⟩ :=
  jimboRep_two_T twoUnit twoUnit 2

/-- The witness, first fact continued: at the same instance `Φ(σ_1)` acts on `e_0 ⊗ e_0` by
`x s = 4` (at the source's normalisation `x = s^{-1/N}` this eigenvalue would be `s^{1 − 1/N}`). -/
theorem jimboRep_witness_single :
    jimboRep ℚ twoUnit twoUnit 2 2 (T ⟨0, by decide⟩)
        (Pi.single (fun _ : Fin 2 => (0 : Fin 2)) 1) =
      (4 : ℚ) • Pi.single (fun _ : Fin 2 => (0 : Fin 2)) 1 := by
  rw [jimboRep_witness, LinearMap.smul_apply]
  have hR : jimboR ℚ twoUnit 2 2 ⟨0, by decide⟩ (Pi.single (fun _ : Fin 2 => (0 : Fin 2)) 1) =
      (2 : ℚ) • Pi.single (fun _ : Fin 2 => (0 : Fin 2)) 1 := by
    change Matrix.toLin' (jimboMatrix ℚ twoUnit (0 : Fin 2) 1)
      (Pi.single (fun _ : Fin 2 => (0 : Fin 2)) 1) = _
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
    funext b
    change jimboMatrix ℚ twoUnit (0 : Fin 2) 1 b (fun _ : Fin 2 => (0 : Fin 2)) = _
    simp [jimboMatrix, Pi.single_apply, twoUnit]
  rw [hR, smul_smul]
  norm_num

/-- The witness, second fact: at the same instance the source's normalisation `x^N = s⁻¹` fails:
`x^N = 2² = 4`, while `s⁻¹ = 1/2`. -/
theorem witness_pow_ne_inv : (twoUnit : ℚ) ^ 2 ≠ ((twoUnit⁻¹ : ℚˣ) : ℚ) := by
  simp only [Units.val_inv_eq_inv_val, twoUnit, Units.val_mk0]
  norm_num

/-- The unit `1/2` of `ℚ`. -/
def halfUnit : ℚˣ := Units.mk0 (1 / 2) (by norm_num)

/-- The unit `4` of `ℚ`. -/
def fourUnit : ℚˣ := Units.mk0 4 (by norm_num)

/-- The printed case comes back: at `x = 1/2`, `s = 4`, rank `N = 2`, `n = 2` one has `x^N = s⁻¹`
(the
source's `x = s^{-1/N}`), and `Φ(σ_1) = x Ř_1` there. -/
theorem jimboRep_printed :
    (halfUnit : ℚ) ^ 2 = ((fourUnit⁻¹ : ℚˣ) : ℚ) ∧
      jimboRep ℚ halfUnit fourUnit 2 2 (T ⟨0, by decide⟩) =
        (1 / 2 : ℚ) • jimboR ℚ fourUnit 2 2 ⟨0, by decide⟩ := by
  refine ⟨?_, jimboRep_two_T halfUnit fourUnit 2⟩
  simp only [Units.val_inv_eq_inv_val, halfUnit, fourUnit, Units.val_mk0]
  norm_num

end JimboWidening

end
