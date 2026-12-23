import Canon.Topology.Knot.Kontsevich.ChenExpansion
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Tactic.FinCases

noncomputable section

open scoped Manifold ContDiff
open TrivSqZeroExt DirectSum

namespace ChenExpansionSanity

section OneForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {m : ℕ}

/-- Degenerate case: the series `η ∑_w X_w` with every coefficient equal to the 1-form `η` is an
`ℝ⟨⟨X⟩⟩`-valued 1-form only for `η = 0`, since the constant term must vanish.
Catalogue: qt-def-rhhx1-xmii-valued-1-form. -/
theorem const_mem_oneForms_iff (η : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯) :
    (fun _ => η : FreeMonoid (Fin m) → _) ∈ NoncommPowerSeries.oneForms I M m ↔ η = 0 := by
  simp [NoncommPowerSeries.oneForms]

/-- The linear part keeps the coefficient `αᵢ` of each letter `Xᵢ`.
Catalogue: qt-def-rhhx1-xmii-valued-1-form. -/
theorem linearPart_apply_of (α : NoncommPowerSeries.oneForms I M m) (i : Fin m) :
    (NoncommPowerSeries.linearPart α).1 (FreeMonoid.of i) = α.1 (FreeMonoid.of i) := by
  simp [NoncommPowerSeries.linearPart, FreeMonoid.length_of]

/-- A form with no terms of degree one (only `XᵢXⱼ`, `XᵢXⱼXₖ`, … terms) has linear part `0`.
Catalogue: qt-def-rhhx1-xmii-valued-1-form. -/
theorem linearPart_eq_zero_of_forall (α : NoncommPowerSeries.oneForms I M m)
    (h : ∀ w : FreeMonoid (Fin m), w.length = 1 → α.1 w = 0) :
    NoncommPowerSeries.linearPart α = 0 := by
  refine Subtype.ext <| funext fun w => ?_
  by_cases hw : w.length = 1
  · simp [NoncommPowerSeries.linearPart, hw, h w hw]
  · simp [NoncommPowerSeries.linearPart, hw]

end OneForms

/-- Characterisation 1 (`A/A''` has zero differential): `d` maps `A` into `A''`, since `A = H + A''`
with `H` closed and `A''` stable under `d`.
Catalogue: qt-def-admissible-dga-subalgebra-for-the-chen-expansion. -/
theorem d_mem_complement_of_mem {Λ : Type*} [Ring Λ] [Algebra ℝ Λ] {𝒜 : ℕ → Submodule ℝ Λ}
    {d : Λ →ₗ[ℝ] Λ} (S : ChenAdmissibleSubalgebra 𝒜 d) :
    ∀ a ∈ S.toSubalgebra, d a ∈ S.complement := by
  intro a ha
  have ha' : a ∈ S.harmonic ⊔ S.complement := by
    rw [S.sup_eq]; exact (Subalgebra.mem_toSubmodule _).mpr ha
  obtain ⟨h, hh, c, hc, rfl⟩ := Submodule.mem_sup.mp ha'
  rw [map_add, LinearMap.mem_ker.mp (S.harmonic_le_ker hh), zero_add]
  exact S.d_mem_complement c hc

/-- The model algebra `ℝ ⊕ ℝ³`. -/
abbrev Model : Type := TrivSqZeroExt ℝ (Fin 3 → ℝ)

/-- The coefficient of `1`. -/
def fstL : Model →ₗ[ℝ] ℝ := (fstHom ℝ ℝ (Fin 3 → ℝ)).toLinearMap

/-- The coefficient of `eᵢ`. -/
def coordL (i : Fin 3) : Model →ₗ[ℝ] ℝ := (LinearMap.proj i).comp (sndHom ℝ (Fin 3 → ℝ))

@[simp] lemma fstL_apply (x : Model) : fstL x = x.fst := rfl

@[simp] lemma coordL_apply (x : Model) (i : Fin 3) : coordL i x = x.snd i := rfl

lemma vec3_eq_zero : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by
  ext i; fin_cases i <;> rfl

/-- The grading: `1` in degree `0`, `a, b` in degree `1`, `c` in degree `2`. -/
def modelDeg : ℕ → Submodule ℝ Model
  | 0 => LinearMap.ker (coordL 0) ⊓ LinearMap.ker (coordL 1) ⊓ LinearMap.ker (coordL 2)
  | 1 => LinearMap.ker fstL ⊓ LinearMap.ker (coordL 2)
  | 2 => LinearMap.ker fstL ⊓ LinearMap.ker (coordL 0) ⊓ LinearMap.ker (coordL 1)
  | _ + 3 => ⊥

/-- The differential `d b = c`. -/
def modelD : Model →ₗ[ℝ] Model where
  toFun x := inr ![0, 0, x.snd 1]
  map_add' x y := by ext i <;> [simp; fin_cases i <;> simp]
  map_smul' r x := by ext i <;> [simp; fin_cases i <;> simp]

@[simp] lemma modelD_apply (x : Model) : modelD x = inr ![0, 0, x.snd 1] := rfl

lemma mem_range_modelD {y : Model} :
    y ∈ LinearMap.range modelD ↔ y.fst = 0 ∧ y.snd 0 = 0 ∧ y.snd 1 = 0 := by
  refine ⟨?_, fun ⟨h0, h1, h2⟩ => ⟨inr ![0, y.snd 2, 0], ?_⟩⟩
  · rintro ⟨x, rfl⟩; simp
  · ext i
    · simp [h0]
    · fin_cases i <;> simp [h1, h2]

/-- An element of the model in coordinates. -/
lemma model_eq (x : Model) :
    x = inl x.fst + inr ![x.snd 0, 0, 0] + inr ![0, x.snd 1, 0] + inr ![0, 0, x.snd 2] := by
  ext i
  · simp
  · fin_cases i <;> simp

/-- The representatives `H = ℝ 1 ⊕ ℝ a`. -/
def modelHarmonic : Submodule ℝ Model := LinearMap.ker (coordL 1) ⊓ LinearMap.ker (coordL 2)

/-- The ideal `A'' = ℝ b ⊕ ℝ c`. -/
def modelComplement : Submodule ℝ Model := LinearMap.ker fstL ⊓ LinearMap.ker (coordL 0)

@[simp] lemma mem_modelHarmonic {x : Model} : x ∈ modelHarmonic ↔ x.snd 1 = 0 ∧ x.snd 2 = 0 :=
  Iff.rfl

@[simp] lemma mem_modelComplement {x : Model} : x ∈ modelComplement ↔ x.fst = 0 ∧ x.snd 0 = 0 :=
  Iff.rfl

lemma model_mem_iSup (x : Model) :
    x ∈ ⨆ k, Subalgebra.toSubmodule (⊤ : Subalgebra ℝ Model) ⊓ modelDeg k := by
  rw [model_eq x]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
  · exact Submodule.mem_iSup_of_mem 0 ⟨Algebra.mem_top (R := ℝ), by simp [modelDeg]⟩
  · exact Submodule.mem_iSup_of_mem 1 ⟨Algebra.mem_top (R := ℝ), by simp [modelDeg]⟩
  · exact Submodule.mem_iSup_of_mem 1 ⟨Algebra.mem_top (R := ℝ), by simp [modelDeg]⟩
  · exact Submodule.mem_iSup_of_mem 2 ⟨Algebra.mem_top (R := ℝ), by simp [modelDeg]⟩

lemma modelHarmonic_le_ker : modelHarmonic ≤ LinearMap.ker modelD := fun x hx => by
  rw [mem_modelHarmonic] at hx
  rw [LinearMap.mem_ker, modelD_apply, hx.1, vec3_eq_zero, inr_zero]

lemma modelHarmonic_le_iSup : modelHarmonic ≤ ⨆ k, modelHarmonic ⊓ modelDeg k := fun x hx => by
  rw [mem_modelHarmonic] at hx
  rw [model_eq x, hx.1, hx.2]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
  · exact Submodule.mem_iSup_of_mem 0 ⟨by simp, by simp [modelDeg]⟩
  · exact Submodule.mem_iSup_of_mem 1 ⟨by simp, by simp [modelDeg]⟩
  · exact Submodule.mem_iSup_of_mem 1 ⟨by simp, by simp [modelDeg]⟩
  · exact Submodule.mem_iSup_of_mem 2 ⟨by simp, by simp [modelDeg]⟩

lemma model_exists_harmonic (k : ℕ) (x : Model) (hx : x ∈ modelDeg k) (hdx : modelD x = 0) :
    ∃ h ∈ modelHarmonic ⊓ modelDeg k, x - h ∈ LinearMap.range modelD :=
  match k, hx with
  | 0, hx => by
    simp only [modelDeg, Submodule.mem_inf, LinearMap.mem_ker, coordL_apply] at hx
    exact ⟨x, ⟨by simp [hx.1.2, hx.2], by simp [modelDeg, hx.1.1, hx.1.2, hx.2]⟩, by simp⟩
  | 1, hx => by
    simp only [modelDeg, Submodule.mem_inf, LinearMap.mem_ker, coordL_apply, fstL_apply] at hx
    have h1 : x.snd 1 = 0 := by simpa using congrArg (fun y : Model => y.snd 2) hdx
    exact ⟨x, ⟨by simp [h1, hx.2], by simp [modelDeg, hx.1, hx.2]⟩, by simp⟩
  | 2, hx => by
    simp only [modelDeg, Submodule.mem_inf, LinearMap.mem_ker, coordL_apply, fstL_apply] at hx
    exact ⟨0, zero_mem _, by rw [sub_zero, mem_range_modelD]; exact ⟨hx.1.1, hx.1.2, hx.2⟩⟩
  | _ + 3, hx => by
    simp only [modelDeg, Submodule.mem_bot] at hx
    exact ⟨0, zero_mem _, by simp [hx]⟩

lemma modelHarmonic_eq_zero (h : Model) (hh : h ∈ modelHarmonic)
    (hr : h ∈ LinearMap.range modelD) : h = 0 := by
  rw [mem_modelHarmonic] at hh
  rw [mem_range_modelD] at hr
  rw [model_eq h, hr.1, hr.2.1, hh.1, hh.2, vec3_eq_zero]
  simp

lemma model_sup_eq :
    modelHarmonic ⊔ modelComplement = Subalgebra.toSubmodule (⊤ : Subalgebra ℝ Model) := by
  rw [Algebra.top_toSubmodule, eq_top_iff]
  intro x _
  refine Submodule.mem_sup.mpr ⟨inl x.fst + inr ![x.snd 0, 0, 0], by simp,
    inr ![0, x.snd 1, x.snd 2], by simp, ?_⟩
  ext i
  · simp
  · fin_cases i <;> simp

lemma model_disjoint : Disjoint modelHarmonic modelComplement := by
  rw [Submodule.disjoint_def]
  intro x hx hx'
  rw [mem_modelHarmonic] at hx
  rw [mem_modelComplement] at hx'
  rw [model_eq x, hx.1, hx.2, hx'.1, hx'.2, vec3_eq_zero]
  simp

lemma modelComplement_le_iSup :
    modelComplement ≤ ⨆ k, modelComplement ⊓ modelDeg k := fun x hx => by
  rw [mem_modelComplement] at hx
  rw [model_eq x, hx.1, hx.2, vec3_eq_zero, inr_zero, add_zero, inl_zero, zero_add]
  refine add_mem ?_ ?_
  · exact Submodule.mem_iSup_of_mem 1 ⟨by simp, by simp [modelDeg]⟩
  · exact Submodule.mem_iSup_of_mem 2 ⟨by simp, by simp [modelDeg]⟩

lemma model_mul_mem_left (a b : Model) (hb : b ∈ modelComplement) :
    a * b ∈ modelComplement := by
  rw [mem_modelComplement] at hb ⊢
  simp [hb.1, hb.2]

lemma model_mul_mem_right (a b : Model) (hb : b ∈ modelComplement) :
    b * a ∈ modelComplement := by
  rw [mem_modelComplement] at hb ⊢
  simp [hb.1, hb.2]

/-- Characterisation (an instance with `d ≠ 0` and `A'' ≠ 0`): in the model, `A = Λ`,
`H = ℝ 1 ⊕ ℝ a`, `A'' = ℝ b ⊕ ℝ c` is an admissible subalgebra.
Catalogue: qt-def-admissible-dga-subalgebra-for-the-chen-expansion. -/
theorem exists_chenAdmissibleSubalgebra_model :
    ∃ S : ChenAdmissibleSubalgebra modelDeg modelD, S.toSubalgebra = ⊤ ∧ S.complement ≠ ⊥ := by
  refine ⟨{
    toSubalgebra := ⊤
    harmonic := modelHarmonic
    complement := modelComplement
    d_mem := fun _ _ => Algebra.mem_top (R := ℝ)
    le_iSup_inf := fun x _ => model_mem_iSup x
    exists_primitive := fun _ _ ⟨y, hy⟩ => ⟨y, Algebra.mem_top (R := ℝ), hy⟩
    harmonic_le_ker := modelHarmonic_le_ker
    harmonic_le_iSup_inf := modelHarmonic_le_iSup
    exists_harmonic := model_exists_harmonic
    eq_zero_of_mem_range := modelHarmonic_eq_zero
    sup_eq := model_sup_eq
    disjoint := model_disjoint
    complement_le_iSup_inf := modelComplement_le_iSup
    d_mem_complement := fun x _ => by simp
    mul_mem_left := fun a _ b hb => model_mul_mem_left a b hb
    mul_mem_right := fun a _ b hb => model_mul_mem_right a b hb }, rfl, ?_⟩
  refine (Submodule.ne_bot_iff _).mpr ⟨inr ![0, 1, 0], by simp, fun h => ?_⟩
  simpa using congrArg (fun y : Model => y.snd 1) h

/-- The inhabitant of `exists_chenAdmissibleSubalgebra_model`. -/
def modelAdmissible : ChenAdmissibleSubalgebra modelDeg modelD :=
  exists_chenAdmissibleSubalgebra_model.choose

/-- Non-instance: the complement `ℝ b ⊕ ℝ (a + c)` of `H = ℝ 1 ⊕ ℝ a` (an ideal, as all
products of `a, b, c` vanish) is not graded, so it is the `A''` of no admissible subalgebra. Were it
allowed, `A/A''` would carry no differential (`d b = c ∉ A''`) and the projection onto `H` would
send the degree-`2` element `c = (a + c) - a` to the degree-`1` class `-a`.
Catalogue: qt-def-admissible-dga-subalgebra-for-the-chen-expansion. -/
theorem complement_ne_of_not_graded (S : ChenAdmissibleSubalgebra modelDeg modelD) :
    S.complement ≠ LinearMap.ker fstL ⊓ LinearMap.ker (coordL 0 - coordL 2) := by
  intro h
  have hle := S.complement_le_iSup_inf
  rw [h] at hle
  have hN : (⨆ k, LinearMap.ker fstL ⊓ LinearMap.ker (coordL 0 - coordL 2) ⊓ modelDeg k) ≤
      LinearMap.ker (coordL 0) := by
    refine iSup_le fun k x hx => ?_
    rcases k with _ | _ | _ | k <;>
      simp only [modelDeg, Submodule.mem_inf, Submodule.mem_bot, LinearMap.mem_ker,
        LinearMap.sub_apply, coordL_apply, fstL_apply] at hx ⊢
    · exact hx.2.1.1
    · linarith [hx.1.2, hx.2.2]
    · exact hx.2.1.2
    · simp [hx.2]
  have hac : (inr ![1, 0, 1] : Model) ∈
      LinearMap.ker fstL ⊓ LinearMap.ker (coordL 0 - coordL 2) := by
    simp
  simpa using hN (hle hac)

/-- Non-instance of injectivity on cohomology: if the exact element `c = d b` lies in `A`, then
`A` contains an element with a nonzero `b`-coordinate (a primitive of `c` in `A`); so the closed
subalgebra `ℝ 1 ⊕ ℝ a ⊕ ℝ c` is not admissible although it carries representatives of all of
`H*(Λ)`.
Catalogue: qt-def-admissible-dga-subalgebra-for-the-chen-expansion. -/
theorem exists_mem_snd_one_ne_zero (S : ChenAdmissibleSubalgebra modelDeg modelD)
    (hc : (inr ![0, 0, 1] : Model) ∈ S.toSubalgebra) :
    ∃ y ∈ S.toSubalgebra, y.snd 1 ≠ 0 := by
  obtain ⟨y, hy, hdy⟩ := S.exists_primitive _ hc (mem_range_modelD.mpr (by simp))
  refine ⟨y, hy, fun h => ?_⟩
  simpa [h] using congrArg (fun z : Model => z.snd 2) hdy

/-- Non-instance: `b` is not closed (`d b = c ≠ 0`), so it never lies in the space `H` of
representatives, even though `H = ℝ 1 ⊕ ℝ a ⊕ ℝ b` would map injectively to `H*(Λ)`.
Catalogue: qt-def-admissible-dga-subalgebra-for-the-chen-expansion. -/
theorem inr_b_notMem_harmonic (S : ChenAdmissibleSubalgebra modelDeg modelD) :
    (inr ![0, 1, 0] : Model) ∉ S.harmonic := by
  intro hb
  have := S.harmonic_le_ker hb
  rw [LinearMap.mem_ker, modelD_apply] at this
  simpa using congrArg (fun z : Model => z.snd 2) this

/-- The entry `(i, j)` of a `2 × 2` matrix. -/
abbrev entryL (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ := Matrix.entryLinearMap ℝ ℝ i j

/-- The grading of `T₂ ⊆ M₂(ℝ)` by `j - i`: the diagonal in degree `0`, `ℝ E₁₂` in degree `1`. -/
def triDeg : ℕ → Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)
  | 0 => LinearMap.ker (entryL 0 1) ⊓ LinearMap.ker (entryL 1 0)
  | 1 => LinearMap.ker (entryL 0 0) ⊓ LinearMap.ker (entryL 1 1) ⊓ LinearMap.ker (entryL 1 0)
  | _ + 2 => ⊥

/-- The differential of `T₂`: the graded commutator with `E₁₂`, `d (x E₁₁ + y E₁₂ + z E₂₂) =
(z - x) E₁₂` (a derivation of degree `1` with `d² = 0`). Its cohomology is `ℝ 1`, in degree `0`. -/
def triD : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun M := !![0, M 1 1 - M 0 0; 0, 0]
  map_add' M N := by ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  map_smul' r M := by ext i j; fin_cases i <;> fin_cases j <;> simp; ring

/-- The complement `ℝ (E₁₁ - E₂₂) ⊕ ℝ E₁₂` of `H = ℝ 1` in `T₂`: graded and `d`-stable
(`d (E₁₁ - E₂₂) = -2 E₁₂`), but not an ideal. -/
def triComplement : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) :=
  LinearMap.ker (entryL 1 0) ⊓ LinearMap.ker (entryL 0 0 + entryL 1 1)

@[simp] lemma mem_triComplement {M : Matrix (Fin 2) (Fin 2) ℝ} :
    M ∈ triComplement ↔ M 1 0 = 0 ∧ M 0 0 + M 1 1 = 0 :=
  Iff.rfl

/-- Non-instance: in `T₂` (with `H = ℝ 1`), the complement `ℝ (E₁₁ - E₂₂) ⊕ ℝ E₁₂` is graded and
`d`-stable but not an ideal (`(E₁₁ - E₂₂)² = 1`), so it is the `A''` of no admissible subalgebra.
Catalogue: qt-def-admissible-dga-subalgebra-for-the-chen-expansion. -/
theorem complement_ne_of_not_ideal (S : ChenAdmissibleSubalgebra triDeg triD) :
    S.complement ≠ triComplement := by
  intro h
  have hu : !![(1 : ℝ), 0; 0, -1] ∈ S.complement := by
    rw [h]; simp
  have huA : !![(1 : ℝ), 0; 0, -1] ∈ S.toSubalgebra :=
    (Subalgebra.mem_toSubmodule _).mp (S.sup_eq ▸ Submodule.mem_sup_right hu)
  have huu := S.mul_mem_left _ huA _ hu
  rw [h, Matrix.mul_fin_two] at huu
  norm_num at huu

section DDC

variable {Λ : Type*} [Ring Λ] [Algebra ℝ Λ] {𝒜 : ℕ → Submodule ℝ Λ} [GradedAlgebra 𝒜]

/-- A map of degree one shifts homogeneous components by one. -/
lemma decompose_map_succ {f : Λ →ₗ[ℝ] Λ} (hf : ∀ k, ∀ x ∈ 𝒜 k, f x ∈ 𝒜 (k + 1)) (x : Λ)
    (i : ℕ) : (decompose 𝒜 (f x) (i + 1) : Λ) = f (decompose 𝒜 x i) := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous j m =>
    by_cases hji : j = i
    · subst hji
      rw [decompose_of_mem_same _ (hf _ _ m.2), decompose_of_mem_same _ m.2]
    · rw [decompose_of_mem_ne _ (hf _ _ m.2) (by omega), decompose_of_mem_ne _ m.2 hji,
        map_zero]
  | add x y hx hy =>
    rw [map_add, decompose_add, decompose_add, DirectSum.add_apply, DirectSum.add_apply,
      Submodule.coe_add, Submodule.coe_add, hx, hy, map_add]

/-- A map of degree one has no component in degree `0`. -/
lemma decompose_map_zero {f : Λ →ₗ[ℝ] Λ} (hf : ∀ k, ∀ x ∈ 𝒜 k, f x ∈ 𝒜 (k + 1)) (x : Λ) :
    (decompose 𝒜 (f x) 0 : Λ) = 0 := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous j m => exact decompose_of_mem_ne _ (hf _ _ m.2) (by omega)
  | add x y hx hy =>
    rw [map_add, decompose_add, DirectSum.add_apply, Submodule.coe_add, hx, hy, add_zero]

/-- The homogeneous components of an element of the kernel of a map of degree one lie in the
kernel. -/
lemma decompose_mem_ker {f : Λ →ₗ[ℝ] Λ} (hf : ∀ k, ∀ x ∈ 𝒜 k, f x ∈ 𝒜 (k + 1)) {x : Λ}
    (hx : x ∈ LinearMap.ker f) (i : ℕ) : (decompose 𝒜 x i : Λ) ∈ LinearMap.ker f := by
  rw [LinearMap.mem_ker, ← decompose_map_succ hf, LinearMap.mem_ker.mp hx, decompose_zero,
    DirectSum.zero_apply, ZeroMemClass.coe_zero]

/-- The homogeneous components of an element of the range of a map of degree one lie in the
range. -/
lemma decompose_mem_range {f : Λ →ₗ[ℝ] Λ} (hf : ∀ k, ∀ x ∈ 𝒜 k, f x ∈ 𝒜 (k + 1)) {x : Λ}
    (hx : x ∈ LinearMap.range f) (i : ℕ) : (decompose 𝒜 x i : Λ) ∈ LinearMap.range f := by
  obtain ⟨y, rfl⟩ := hx
  cases i with
  | zero => rw [decompose_map_zero hf]; exact zero_mem _
  | succ i => rw [decompose_map_succ hf]; exact ⟨_, rfl⟩

/-- A subspace containing the homogeneous components of its elements is graded. -/
lemma le_iSup_inf_of_decompose_mem (P : Submodule ℝ Λ)
    (hP : ∀ x ∈ P, ∀ i, (decompose 𝒜 x i : Λ) ∈ P) : P ≤ ⨆ k, P ⊓ 𝒜 k := by
  classical
  intro x hx
  rw [← sum_support_decompose 𝒜 x]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.mem_iSup_of_mem i ⟨hP x hx i, (decompose 𝒜 x i).2⟩

/-- Test, algebraic `dd^c` form (the algebra behind Deligne–Griffiths–Morgan–Sullivan for
compact Kähler manifolds): for a graded algebra `Λ` with differentials `d`, `d^c` of degree one,
`d² = (d^c)² = 0` and `d d^c = -d^c d`, such that `A = ker d^c` is a subalgebra, `im d^c` is an
ideal of `A`, and the `dd^c`-lemma `ker d ∩ ker d^c ∩ (im d + im d^c) ⊆ im d d^c` holds, there is
an admissible subalgebra with `A = ker d^c` and `A'' = im d^c`. `H` is a degreewise complement
of `ker d ∩ im d^c` in `ker d ∩ ker d^c`.
Catalogue: qt-def-admissible-dga-subalgebra-for-the-chen-expansion. -/
theorem exists_chenAdmissibleSubalgebra_of_ddc (d dc : Λ →ₗ[ℝ] Λ)
    (hd : ∀ k, ∀ x ∈ 𝒜 k, d x ∈ 𝒜 (k + 1)) (hc : ∀ k, ∀ x ∈ 𝒜 k, dc x ∈ 𝒜 (k + 1))
    (hdd : d ∘ₗ d = 0) (hcc : dc ∘ₗ dc = 0) (hanti : d ∘ₗ dc = -(dc ∘ₗ d))
    (A : Subalgebra ℝ Λ) (hA : Subalgebra.toSubmodule A = LinearMap.ker dc)
    (hideal : ∀ a ∈ A, ∀ b ∈ LinearMap.range dc,
      a * b ∈ LinearMap.range dc ∧ b * a ∈ LinearMap.range dc)
    (hddc : LinearMap.ker d ⊓ LinearMap.ker dc ⊓ (LinearMap.range d ⊔ LinearMap.range dc) ≤
      LinearMap.range (d ∘ₗ dc)) :
    ∃ S : ChenAdmissibleSubalgebra 𝒜 d, S.toSubalgebra = A ∧
      S.complement = LinearMap.range dc := by
  classical
  have hdd' : ∀ x, d (d x) = 0 := fun x => by simpa using LinearMap.congr_fun hdd x
  have hcc' : ∀ x, dc (dc x) = 0 := fun x => by simpa using LinearMap.congr_fun hcc x
  have hanti' : ∀ x, d (dc x) = -dc (d x) := fun x => by simpa using LinearMap.congr_fun hanti x
  have hcd : ∀ x, dc x = 0 → dc (d x) = 0 := fun x hx => by
    have := hanti' x
    rwa [hx, map_zero, eq_comm, neg_eq_zero] at this
  have hdc : ∀ x, d x = 0 → d (dc x) = 0 := fun x hx => by rw [hanti', hx, map_zero, neg_zero]
  have hddc' : ∀ x, d x = 0 → dc x = 0 → x ∈ LinearMap.range d ⊔ LinearMap.range dc →
      ∃ y, d (dc y) = x := fun x h1 h2 h3 => by
    obtain ⟨y, hy⟩ := hddc ⟨⟨h1, h2⟩, h3⟩
    exact ⟨y, hy⟩
  set Z := LinearMap.ker d ⊓ LinearMap.ker dc with hZdef
  set B := Z ⊓ LinearMap.range dc with hBdef
  have hZ : ∀ x ∈ Z, ∀ i, (decompose 𝒜 x i : Λ) ∈ Z := fun x hx i =>
    ⟨decompose_mem_ker hd hx.1 i, decompose_mem_ker hc hx.2 i⟩
  have hB : ∀ x ∈ B, ∀ i, (decompose 𝒜 x i : Λ) ∈ B := fun x hx i =>
    ⟨hZ x hx.1 i, decompose_mem_range hc hx.2 i⟩
  choose C hC using fun k => Submodule.exists_isCompl (B ⊓ 𝒜 k)
  set Hk : ℕ → Submodule ℝ Λ := fun k => C k ⊓ (Z ⊓ 𝒜 k) with hHkdef
  have hHk_sup : ∀ k, B ⊓ 𝒜 k ⊔ Hk k = Z ⊓ 𝒜 k := fun k => by
    rw [hHkdef, ← sup_inf_assoc_of_le _ (inf_le_inf_right _ inf_le_left), (hC k).sup_eq_top,
      top_inf_eq]
  have hHk_disj : ∀ k, Disjoint (B ⊓ 𝒜 k) (Hk k) := fun k =>
    (hC k).disjoint.mono_right inf_le_left
  set H := ⨆ k, Hk k with hHdef
  have hHZ : H ≤ Z := iSup_le fun k => inf_le_right.trans inf_le_left
  have hHdec : ∀ x ∈ H, ∀ i, (decompose 𝒜 x i : Λ) ∈ Hk i := fun x hx =>
    Submodule.iSup_induction (motive := fun x => ∀ i, (decompose 𝒜 x i : Λ) ∈ Hk i) Hk hx
      (fun j x hx i => by
        by_cases hji : j = i
        · subst hji
          rwa [decompose_of_mem_same _ hx.2.2]
        · rw [decompose_of_mem_ne _ hx.2.2 hji]
          exact zero_mem _)
      (fun i => by simp)
      (fun x y hx hy i => by
        rw [decompose_add, DirectSum.add_apply, Submodule.coe_add]
        exact add_mem (hx i) (hy i))
  have hdisj : Disjoint H (LinearMap.range dc) := by
    rw [Submodule.disjoint_def]
    intro x hxH hxr
    have hxB : x ∈ B := ⟨hHZ hxH, hxr⟩
    have h0 : ∀ i, (decompose 𝒜 x i : Λ) = 0 := fun i =>
      Submodule.disjoint_def.mp (hHk_disj i) _ ⟨hB x hxB i, (decompose 𝒜 x i).2⟩ (hHdec x hxH i)
    have := sum_support_decompose 𝒜 x
    rw [Finset.sum_eq_zero fun i _ => h0 i] at this
    exact this.symm
  have hZle : Z ≤ H ⊔ LinearMap.range dc := by
    refine (le_iSup_inf_of_decompose_mem Z hZ).trans (iSup_le fun k => ?_)
    rw [← hHk_sup k]
    exact sup_le ((inf_le_left.trans inf_le_right).trans le_sup_right)
      ((le_iSup Hk k).trans le_sup_left)
  have hmemA : ∀ x, x ∈ A ↔ dc x = 0 := fun x => by
    rw [← Subalgebra.mem_toSubmodule, hA, LinearMap.mem_ker]
  refine ⟨{
    toSubalgebra := A
    harmonic := H
    complement := LinearMap.range dc
    d_mem := fun a ha => (hmemA _).2 (hcd a ((hmemA a).1 ha))
    le_iSup_inf := by
      rw [hA]
      exact le_iSup_inf_of_decompose_mem _ fun x hx i => decompose_mem_ker hc hx i
    exists_primitive := fun a ha ⟨y, hy⟩ => by
      obtain ⟨z, hz⟩ := hddc' a (by rw [← hy]; exact hdd' y) ((hmemA a).1 ha)
        (Submodule.mem_sup_left ⟨y, hy⟩)
      exact ⟨dc z, (hmemA _).2 (hcc' z), hz⟩
    harmonic_le_ker := hHZ.trans inf_le_left
    harmonic_le_iSup_inf :=
      iSup_mono fun k => le_inf (le_iSup Hk k) (inf_le_right.trans inf_le_right)
    exists_harmonic := fun k x hx hdx => by
      obtain ⟨y, hy⟩ := hddc' (dc x) (hdc x hdx) (hcc' x) (Submodule.mem_sup_right ⟨x, rfl⟩)
      have hy' := hanti' y
      rw [hy] at hy'
      have hz : x + d y ∈ Z :=
        ⟨LinearMap.mem_ker.mpr (by rw [map_add, hdx, hdd', add_zero]),
          LinearMap.mem_ker.mpr (by rw [map_add, hy', neg_add_cancel])⟩
      have hzk : (decompose 𝒜 (x + d y) k : Λ) ∈ Z ⊓ 𝒜 k := ⟨hZ _ hz k, (decompose _ _ k).2⟩
      have hzkx : (decompose 𝒜 (x + d y) k : Λ) - x ∈ LinearMap.range d := by
        rw [decompose_add, DirectSum.add_apply, Submodule.coe_add, decompose_of_mem_same _ hx,
          add_sub_cancel_left]
        exact decompose_mem_range hd ⟨y, rfl⟩ k
      rw [← hHk_sup k] at hzk
      obtain ⟨b, hb, h, hh, hbh⟩ := Submodule.mem_sup.mp hzk
      refine ⟨h, ⟨le_iSup Hk k hh, hh.2.2⟩, ?_⟩
      have hb' : b ∈ LinearMap.range d := by
        obtain ⟨w, hw⟩ := hddc' b hb.1.1.1 hb.1.1.2 (Submodule.mem_sup_right hb.1.2)
        exact ⟨dc w, hw⟩
      have : x - h = b - ((decompose 𝒜 (x + d y) k : Λ) - x) := by rw [← hbh]; abel
      rw [this]
      exact sub_mem hb' hzkx
    eq_zero_of_mem_range := fun h hh ⟨y, hy⟩ => by
      have hZh := hHZ hh
      obtain ⟨w, hw⟩ := hddc' h hZh.1 hZh.2 (Submodule.mem_sup_left ⟨y, hy⟩)
      exact Submodule.disjoint_def.mp hdisj h hh ⟨-d w, by rw [map_neg, ← hw, hanti']⟩
    sup_eq := by
      rw [hA]
      refine le_antisymm (sup_le (hHZ.trans inf_le_right) ?_) fun x hx => ?_
      · rintro _ ⟨y, rfl⟩
        exact hcc' y
      · have hx' : dc x = 0 := hx
        obtain ⟨y, hy⟩ := hddc' (d x) (hdd' x) (hcd x hx') (Submodule.mem_sup_left ⟨x, rfl⟩)
        have hxy : x - dc y ∈ Z :=
          ⟨LinearMap.mem_ker.mpr (by rw [map_sub, hy, sub_self]),
            LinearMap.mem_ker.mpr (by rw [map_sub, hcc', hx', sub_zero])⟩
        rw [show x = (x - dc y) + dc y by abel]
        exact add_mem (hZle hxy) (Submodule.mem_sup_right ⟨y, rfl⟩)
    disjoint := hdisj
    complement_le_iSup_inf :=
      le_iSup_inf_of_decompose_mem _ fun x hx i => decompose_mem_range hc hx i
    d_mem_complement := by
      rintro _ ⟨y, rfl⟩
      exact ⟨-d y, by rw [map_neg, hanti']⟩
    mul_mem_left := fun a ha b hb => (hideal a ha b hb).1
    mul_mem_right := fun a ha b hb => (hideal a ha b hb).2 }, rfl, rfl⟩

end DDC

/-- `ℝ` concentrated in degree `0` (the de Rham algebra of a point). -/
def gradeR : ℕ → Submodule ℝ ℝ := fun k => if k = 0 then ⊤ else ⊥

/-- Degenerate case (the point, `Λ = ℝ` in degree `0`, `d = 0`): an admissible subalgebra exists
(`A = ℝ`, `H = ℝ`, `A'' = 0`).
Catalogue: qt-def-admissible-dga-subalgebra-for-the-chen-expansion. -/
theorem nonempty_gradeR_zero : Nonempty (ChenAdmissibleSubalgebra gradeR (0 : ℝ →ₗ[ℝ] ℝ)) :=
  ⟨{ toSubalgebra := ⊤
     harmonic := ⊤
     complement := ⊥
     le_iSup_inf := le_iSup_of_le 0 (by simp [gradeR])
     harmonic_le_iSup_inf := le_iSup_of_le 0 (by simp [gradeR])
     complement_le_iSup_inf := bot_le
     d_mem := by simp
     exists_primitive := by
       intro a _ ha
       refine ⟨0, by simp, ?_⟩
       simp at ha
       simp [ha]
     harmonic_le_ker := by simp
     exists_harmonic := fun k x hx _ => ⟨x, ⟨trivial, hx⟩, by simp⟩
     eq_zero_of_mem_range := by simp
     sup_eq := by simp
     disjoint := disjoint_bot_right
     mul_mem_left := by simp
     mul_mem_right := by simp
     d_mem_complement := by simp }⟩

/-- Degenerate case (the point): the class of `1 ∈ H⁰` is represented, so `1 ∈ H`.
Catalogue: qt-def-admissible-dga-subalgebra-for-the-chen-expansion. -/
theorem one_mem_harmonic_gradeR (S : ChenAdmissibleSubalgebra gradeR (0 : ℝ →ₗ[ℝ] ℝ)) :
    (1 : ℝ) ∈ S.harmonic := by
  obtain ⟨h, hh, h1⟩ := S.exists_harmonic 0 1 (by simp [gradeR]) rfl
  simp only [LinearMap.range_zero, Submodule.mem_bot, sub_eq_zero] at h1
  exact h1 ▸ (Submodule.mem_inf.1 hh).1

/-- Degenerate case (the point): every admissible subalgebra has `H = ℝ`.
Catalogue: qt-def-admissible-dga-subalgebra-for-the-chen-expansion. -/
theorem harmonic_gradeR_eq_top (S : ChenAdmissibleSubalgebra gradeR (0 : ℝ →ₗ[ℝ] ℝ)) :
    S.harmonic = ⊤ := by
  rw [eq_top_iff]
  intro x _
  simpa using S.harmonic.smul_mem x (one_mem_harmonic_gradeR S)

/-- Degenerate case (the point): every admissible subalgebra has `A'' = 0`.
Catalogue: qt-def-admissible-dga-subalgebra-for-the-chen-expansion. -/
theorem complement_gradeR_eq_bot (S : ChenAdmissibleSubalgebra gradeR (0 : ℝ →ₗ[ℝ] ℝ)) :
    S.complement = ⊥ := by
  have := S.disjoint
  rwa [harmonic_gradeR_eq_top S, top_disjoint] at this

end ChenExpansionSanity
