import Canon.RepresentationTheory.Modular.GradedForm.GradedAlgebra
import Canon.RepresentationTheory.Modular.GradedForm.GradedAlgebra.Sanity
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

namespace RT.Witnesses.RepresentationTheory.Modular.GradedForm.GradedAlgebra

open MvPolynomial

section Koszul

/-- A homogeneous element of negative degree of `ℚ[x]` (`deg x = 1`) vanishes. -/
theorem eq_zero_of_mem_neg {i : ℤ} (hi : i < 0) {p : S1} (hp : p ∈ 𝒮 i) : p = 0 := by
  rw [mem_weightedHomogeneousSubmodule] at hp
  ext e
  by_contra he
  have h := hp he
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
  simp only [Finset.univ_unique, Finset.sum_singleton, nsmul_eq_mul, mul_one] at h
  have : (0 : ℤ) ≤ (e default : ℤ) := Nat.cast_nonneg _
  simp only [coeff_zero] at *
  omega

/-- A homogeneous element of positive degree of `ℚ[x]` is divisible by `x`. -/
theorem X_dvd_of_mem_pos {i : ℤ} (hi : 0 < i) {p : S1} (hp : p ∈ 𝒮 i) : X () ∣ p := by
  rw [mem_weightedHomogeneousSubmodule] at hp
  rw [X_dvd_iff_modMonomial_eq_zero]
  ext s
  by_cases hs : Finsupp.single () 1 ≤ s
  · rw [coeff_modMonomial_of_le _ hs, coeff_zero]
  · rw [coeff_modMonomial_of_not_le _ hs, coeff_zero]
    have hs0 : s = 0 := by
      ext
      show s () = 0
      by_contra h0
      exact hs (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h0))
    subst hs0
    by_contra h
    have := hp h
    simp only [map_zero] at this
    omega

/-- `S_{>0} = (x)` for `S = ℚ[x]`. -/
theorem positivePart_eq : GradedRing.positivePart 𝒮 = Ideal.span {X ()} := by
  refine le_antisymm (Ideal.span_le.2 fun p hp => ?_) (Ideal.span_le.2 ?_)
  · simp only [Set.mem_iUnion] at hp
    obtain ⟨i, hi, hp⟩ := hp
    exact Ideal.mem_span_singleton.2 (X_dvd_of_mem_pos hi hp)
  · rw [Set.singleton_subset_iff]
    exact Ideal.subset_span (Set.mem_iUnion₂.2 ⟨1, one_pos, (X_mem_weighted_iff 1 1).2 rfl⟩)

/-- Reindexing an internal grading by a bijection of `ℤ` keeps it internal. -/
theorem isInternal_comp {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (A : ℤ → Submodule R M) (e : ℤ ≃ ℤ) (h : DirectSum.IsInternal A) :
    DirectSum.IsInternal (A ∘ e) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
  exact ⟨h.1.comp e.injective, by rw [← h.2]; exact e.iSup_comp⟩

/-- The standard grading of `ℚ[x]` is internal. -/
theorem isInternal_𝒮 : DirectSum.IsInternal 𝒮 := by
  have := weightedDecomposition ℚ (fun _ : Unit => (1 : ℤ))
  exact DirectSum.Decomposition.isInternal 𝒮

/-- The differential `d_0 = x · -` on `S`. -/
noncomputable def d0 : S1 →ₗ[S1] S1 := LinearMap.mulLeft S1 (X ())

/-- `d_0` raises degree by one. -/
theorem d0_degree (i : ℤ) (p : S1) (hp : p ∈ 𝒮 (i - 1)) : d0 p ∈ 𝒮 i := by
  have := SetLike.mul_mem_graded ((X_mem_weighted_iff 1 1).2 rfl) hp
  rwa [add_sub_cancel] at this

/-- `d_0` is injective. -/
theorem ker_d0 : LinearMap.ker d0 = ⊥ :=
  LinearMap.ker_eq_bot'.2 fun _ hp => (mul_eq_zero.1 hp).resolve_left (X_ne_zero ())

/-- Exactness at `P_0`. -/
theorem range_d0 : LinearMap.range d0 = LinearMap.ker (GradedRing.positivePart 𝒮).mkQ := by
  rw [Submodule.ker_mkQ, positivePart_eq]
  ext p
  rw [LinearMap.mem_range, Ideal.mem_span_singleton']
  exact ⟨fun ⟨q, hq⟩ => ⟨q, by rw [mul_comm]; exact hq⟩,
    fun ⟨q, hq⟩ => ⟨q, by rw [← hq, mul_comm]; rfl⟩⟩

/-- The augmentation kills the nonzero degrees. -/
theorem mkQ_degree (i : ℤ) (hi : i ≠ 0) (p : S1) (hp : p ∈ 𝒮 i) :
    (GradedRing.positivePart 𝒮).mkQ p = 0 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  rcases lt_or_gt_of_ne hi with h | h
  · rw [eq_zero_of_mem_neg h hp]; exact zero_mem _
  · exact Ideal.subset_span (Set.mem_iUnion₂.2 ⟨i, h, hp⟩)

/-- The shifted grading `i ↦ S_{i-1}` is an `S`-graded module. -/
theorem smul_mem_shift {i j : ℤ} {a b : S1} (ha : a ∈ 𝒮 i) (hb : b ∈ 𝒮 (j - 1)) :
    a * b ∈ 𝒮 (i + j - 1) := by
  rw [add_sub_assoc]
  exact SetLike.mul_mem_graded ha hb

/-- `1 ∈ S_{1-1}`. -/
theorem one_mem_shift : (1 : S1) ∈ 𝒮 (1 - 1) := by
  rw [sub_self]; exact SetLike.one_mem_graded 𝒮

/-- The modules `P_0 = S`, `P_1 = S⟨-1⟩`, `P_n = 0` (`n ≥ 2`). -/
abbrev KP : ℕ → Type
  | 0 => S1
  | 1 => S1
  | _ + 2 => PUnit

/-- The additive groups of `KP`. -/
noncomputable instance KP.addCommGroup : ∀ n, AddCommGroup (KP n)
  | 0 => inferInstanceAs (AddCommGroup S1)
  | 1 => inferInstanceAs (AddCommGroup S1)
  | _ + 2 => inferInstanceAs (AddCommGroup PUnit)

/-- The `S`-modules `KP`. -/
noncomputable instance KP.module : ∀ n, Module S1 (KP n)
  | 0 => inferInstanceAs (Module S1 S1)
  | 1 => inferInstanceAs (Module S1 S1)
  | _ + 2 => inferInstanceAs (Module S1 PUnit)

/-- `P_n = 0` for `n ≥ 2`. -/
instance KP.subsingleton (n : ℕ) : Subsingleton (KP (n + 2)) :=
  inferInstanceAs (Subsingleton PUnit)

/-- The gradings: `(P_0)_i = S_i`, `(P_1)_i = S_{i-1}`. -/
noncomputable def KG : ∀ n, ℤ → AddSubgroup (KP n)
  | 0 => fun i => (𝒮 i).toAddSubgroup
  | 1 => fun i => (𝒮 (i - 1)).toAddSubgroup
  | _ + 2 => fun i => (singleGrading ℤ PUnit 0 i).toAddSubgroup

/-- The differentials; `d_0` is multiplication by `x`. -/
noncomputable def Kd : ∀ n, KP (n + 1) →ₗ[S1] KP n
  | 0 => d0
  | _ + 1 => 0

/-- The Koszul resolution `0 → S⟨-1⟩ --x--> S → ℚ → 0` of `ℚ = S/S_{>0}` over `S = ℚ[x]`
(`deg x = 1`): a linear graded projective resolution, so `ℚ[x]` is Koszul.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §F.1, Definition 1 (polynomial rings are the
basic Koszul rings). -/
noncomputable def koszulResolution : GradedRing.LinearResolution 𝒮 where
  P := KP
  addCommGroup := KP.addCommGroup
  module := KP.module
  grading := KG
  isInternal
    | 0 => isInternal_𝒮
    | 1 => isInternal_comp 𝒮 (Equiv.subRight 1) isInternal_𝒮
    | _ + 2 => singleGrading_isInternal ℤ PUnit 0
  gradedSMul
    | 0 => ⟨fun {_ _ _ _} ha hb => SetLike.mul_mem_graded (A := 𝒮) ha hb⟩
    | 1 => ⟨fun {_ _ _ _} ha hb => smul_mem_shift ha hb⟩
    | _ + 2 => ⟨fun {_ _ _ b} _ _ => by
        rw [Subsingleton.elim b 0, smul_zero]; exact zero_mem _⟩
  projective
    | 0 => inferInstanceAs (Module.Projective S1 S1)
    | 1 => inferInstanceAs (Module.Projective S1 S1)
    | _ + 2 => inferInstanceAs (Module.Projective S1 PUnit)
  d := Kd
  ε := (GradedRing.positivePart 𝒮).mkQ
  d_degree
    | 0, i, p, hp => d0_degree i p hp
    | _ + 1, _, _, _ => zero_mem _
  ε_degree := mkQ_degree
  ε_surjective := Submodule.mkQ_surjective _
  exact_zero := range_d0
  exact_succ
    | 0 => by
        show LinearMap.range (0 : KP 2 →ₗ[S1] S1) = LinearMap.ker d0
        rw [ker_d0, LinearMap.range_zero]
    | n + 1 => by
        ext x
        simp [Kd, Subsingleton.elim x 0]
  linear
    | 0 => (Ideal.eq_top_iff_one _).2 (Submodule.subset_span (SetLike.one_mem_graded 𝒮))
    | 1 => (Ideal.eq_top_iff_one _).2 (Submodule.subset_span one_mem_shift)
    | _ + 2 => Subsingleton.elim _ _

end Koszul

section Omega

/-- The generators `v, v⁻¹, E, F, K, K⁻¹` of `U_v(sl₂)` over `ℤ`. -/
inductive Gen
  | v | vi | E | F | K | Ki
  deriving DecidableEq

/-- `Ω` on generators: `v ↔ v⁻¹`, `E ↔ F`, `K ↔ K⁻¹`. -/
def Gen.swap : Gen → Gen
  | .v => .vi | .vi => .v | .E => .F | .F => .E | .K => .Ki | .Ki => .K

/-- The free `ℤ`-algebra on the generators. -/
abbrev Fr : Type := FreeAlgebra ℤ Gen

/-- A generator in the free algebra. -/
abbrev g (x : Gen) : Fr := FreeAlgebra.ι ℤ x

/-- The antiautomorphism `Ω` of the free algebra. -/
noncomputable def ωF : Fr →ₐ[ℤ] Frᵐᵒᵖ := FreeAlgebra.lift ℤ fun x => MulOpposite.op (g x.swap)

/-- `Ω` on a generator. -/
theorem ωF_g (x : Gen) : ωF (g x) = MulOpposite.op (g x.swap) := FreeAlgebra.lift_ι_apply _ _

/-- `Ω² = id` on the free algebra. -/
theorem ωF_invol (c : Fr) : (ωF (ωF c).unop).unop = c := by
  have h : (AlgEquiv.opOp ℤ Fr).symm.toAlgHom.comp ((AlgHom.op ωF).comp ωF) = AlgHom.id ℤ Fr :=
    FreeAlgebra.hom_ext (funext fun x => by cases x <;> simp [ωF_g, Gen.swap])
  simpa using DFunLike.congr_fun h c

/-- The defining relations of `U_v(sl₂)` (`v` central, `v`, `K` invertible). -/
inductive R0 : Fr → Fr → Prop
  | v_vi : R0 (g .v * g .vi) 1
  | vi_v : R0 (g .vi * g .v) 1
  | K_Ki : R0 (g .K * g .Ki) 1
  | Ki_K : R0 (g .Ki * g .K) 1
  | v_comm (x : Gen) : R0 (g .v * g x) (g x * g .v)
  | KE : R0 (g .K * g .E) (g .v * g .v * g .E * g .K)
  | KF : R0 (g .K * g .F) (g .vi * g .vi * g .F * g .K)
  | EF : R0 ((g .v - g .vi) * (g .E * g .F - g .F * g .E)) (g .K - g .Ki)

/-- The relations together with their `Ω`-images (consequences of them in `U_v(sl₂)`),
so that `Ω` visibly descends. -/
def Rel (a b : Fr) : Prop := R0 a b ∨ ∃ c d, R0 c d ∧ a = (ωF c).unop ∧ b = (ωF d).unop

/-- The quantized enveloping algebra `U_v(sl₂)` over `ℤ` (with `v` a central unit). -/
abbrev Uq : Type := RingQuot Rel

/-- The quotient map. -/
noncomputable abbrev π : Fr →ₐ[ℤ] Uq := RingQuot.mkAlgHom ℤ Rel

/-- `Ω` on `U_v(sl₂)` as an algebra map to the opposite. -/
noncomputable def ΩA : Uq →ₐ[ℤ] Uqᵐᵒᵖ :=
  RingQuot.liftAlgHom ℤ ⟨(AlgHom.op π).comp ωF, fun a b h => by
    show MulOpposite.op (π (ωF a).unop) = MulOpposite.op (π (ωF b).unop)
    congr 1
    apply RingQuot.mkAlgHom_rel
    rcases h with r | ⟨c, d, r, rfl, rfl⟩
    · exact Or.inr ⟨a, b, r, rfl, rfl⟩
    · rw [ωF_invol, ωF_invol]; exact Or.inl r⟩

/-- `Ω` on the image of the free algebra. -/
theorem ΩA_π (a : Fr) : ΩA (π a) = MulOpposite.op (π (ωF a).unop) := by
  rw [ΩA, RingQuot.liftAlgHom_mkAlgHom_apply]; rfl

/-- `Ω² = id` on `U_v(sl₂)`. -/
theorem ΩA_invol (u : Uq) : (ΩA (ΩA u).unop).unop = u := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℤ Rel u
  rw [ΩA_π, MulOpposite.unop_op, ΩA_π, MulOpposite.unop_op, ωF_invol]

/-- A relation of `R0` holds in `U_v(sl₂)`. -/
theorem π_rel {a b : Fr} (r : R0 a b) : π a = π b := RingQuot.mkAlgHom_rel ℤ (Or.inl r)

/-- The unit `v` of `U_v(sl₂)`. -/
noncomputable def vU : Uqˣ :=
  ⟨π (g .v), π (g .vi), by rw [← map_mul, π_rel .v_vi, map_one],
    by rw [← map_mul, π_rel .vi_v, map_one]⟩

/-- The unit `K` of `U_v(sl₂)`. -/
noncomputable def KU : Uqˣ :=
  ⟨π (g .K), π (g .Ki), by rw [← map_mul, π_rel .K_Ki, map_one],
    by rw [← map_mul, π_rel .Ki_K, map_one]⟩

/-- Lusztig's involutory antiautomorphism `Ω` of `U_v(sl₂)` (one simple root): `Ω(E) = F`,
`Ω(K) = K⁻¹`, `Ω(v) = v⁻¹`, `Ω² = id`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §C.3 (citing Lusztig [Lu7], 1.1). -/
noncomputable def lusztigOmega_sl2 :
    LusztigOmega Uq vU (fun _ : Unit => π (g .E)) (fun _ => π (g .F)) (fun _ => KU) where
  toFun := ΩA
  invFun y := (ΩA y.unop).unop
  left_inv := ΩA_invol
  right_inv y := by
    rw [← MulOpposite.op_unop (ΩA _), ΩA_invol, MulOpposite.op_unop]
  map_mul' := map_mul ΩA
  map_add' := map_add ΩA
  involutive := ΩA_invol
  map_E _ := by rw [ΩA_π, ωF_g]; rfl
  map_K _ := by
    show ΩA (π (g .K)) = MulOpposite.op (π (g .Ki))
    rw [ΩA_π, ωF_g]; rfl
  map_v := by
    show ΩA (π (g .v)) = MulOpposite.op (π (g .vi))
    rw [ΩA_π, ωF_g]; rfl

open LaurentPolynomial in
/-- The natural representation on generators: `E ↦ e₁₂`, `F ↦ e₂₁`,
`K ↦ diag(v, v⁻¹)`, `v ↦ v`. -/
noncomputable def ρimg : Gen → Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)
  | .v => !![T 1, 0; 0, T 1]
  | .vi => !![T (-1), 0; 0, T (-1)]
  | .E => !![0, 1; 0, 0]
  | .F => !![0, 0; 1, 0]
  | .K => !![T 1, 0; 0, T (-1)]
  | .Ki => !![T (-1), 0; 0, T 1]

/-- The natural representation of the free algebra. -/
noncomputable def ρF : Fr →ₐ[ℤ] Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ) :=
  FreeAlgebra.lift ℤ ρimg

/-- The representation on a generator. -/
theorem ρF_g (x : Gen) : ρF (g x) = ρimg x := FreeAlgebra.lift_ι_apply _ _

/-- Transpose composed with `v ↦ v⁻¹`, an antiautomorphism of `2 × 2` matrices. -/
noncomputable def θ :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ) →ₐ[ℤ]
      (Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ))ᵐᵒᵖ :=
  (Matrix.transposeAlgEquiv (Fin 2) ℤ (LaurentPolynomial ℤ)).toAlgHom.comp
    (LaurentPolynomial.invert.mapMatrix).toAlgHom

/-- `θ` realises `Ω` on generators. -/
theorem θ_ρimg (x : Gen) : θ (ρimg x) = MulOpposite.op (ρimg x.swap) := by
  apply MulOpposite.unop_injective
  cases x <;> (ext i j; fin_cases i <;> fin_cases j <;>
    simp [θ, Gen.swap, AlgEquiv.mapMatrix_apply, ρimg.eq_1, ρimg.eq_2, ρimg.eq_3, ρimg.eq_4,
      ρimg.eq_5, ρimg.eq_6])

/-- The representation intertwines `Ω` and `θ`. -/
theorem ρF_ωF (c : Fr) : ρF (ωF c).unop = (θ (ρF c)).unop := by
  have h : (AlgHom.op ρF).comp ωF = θ.comp ρF :=
    FreeAlgebra.hom_ext (funext fun x => by simp [ωF_g, ρF_g, θ_ρimg])
  simpa using congrArg MulOpposite.unop (DFunLike.congr_fun h c)

/-- The representation respects the defining relations. -/
theorem ρF_R0 {a b : Fr} (r : R0 a b) : ρF a = ρF b := by
  cases r
  case v_comm x =>
    cases x <;> simp only [map_mul, ρF_g, ρimg.eq_1, ρimg.eq_2, ρimg.eq_3, ρimg.eq_4,
      ρimg.eq_5, ρimg.eq_6, Matrix.mul_fin_two, mul_zero,
      add_zero, zero_add, mul_one, mul_comm]
  all_goals
    simp only [map_mul, map_sub, map_one, ρF_g, ρimg.eq_1, ρimg.eq_2, ρimg.eq_3, ρimg.eq_4,
      ρimg.eq_5, ρimg.eq_6, Matrix.mul_fin_two, Matrix.one_fin_two,
      mul_zero, zero_mul, add_zero, zero_add, mul_one]
    first
      | (simp only [← LaurentPolynomial.T_add]; norm_num)
      | simp

/-- The natural representation of `U_v(sl₂)`. -/
noncomputable def ρ : Uq →ₐ[ℤ] Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ) :=
  RingQuot.liftAlgHom ℤ ⟨ρF, fun a b h => by
    rcases h with r | ⟨c, d, r, rfl, rfl⟩
    · exact ρF_R0 r
    · rw [ρF_ωF, ρF_ωF, ρF_R0 r]⟩

/-- `ρ` on generators. -/
theorem ρ_π (x : Gen) : ρ (π (g x)) = ρimg x := by
  rw [ρ, RingQuot.liftAlgHom_mkAlgHom_apply, ρF_g]

/-- Non-degeneracy of the model: in `U_v(sl₂)`, `E ≠ 0`, `E ≠ F` and `v ≠ 1`. -/
theorem Uq_nondegenerate : π (g .E) ≠ 0 ∧ π (g .E) ≠ π (g .F) ∧ (vU : Uq) ≠ 1 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := congrArg (fun u => ρ u 0 1) h
    simp [ρ_π, ρimg.eq_1, ρimg.eq_2, ρimg.eq_3, ρimg.eq_4,
      ρimg.eq_5, ρimg.eq_6] at this
  · have := congrArg (fun u => ρ u 0 1) h
    simp [ρ_π, ρimg.eq_1, ρimg.eq_2, ρimg.eq_3, ρimg.eq_4,
      ρimg.eq_5, ρimg.eq_6] at this
  · have := congrArg (fun u => ρ u 0 0) h
    have hv : (vU : Uq) = π (g .v) := rfl
    simp only [hv, ρ_π, map_one] at this
    have := congrArg (fun f : LaurentPolynomial ℤ => f.coeff 1) this
    simp [← LaurentPolynomial.T_zero, ρimg.eq_1, ρimg.eq_2, ρimg.eq_3, ρimg.eq_4,
      ρimg.eq_5, ρimg.eq_6] at this

end Omega

end RT.Witnesses.RepresentationTheory.Modular.GradedForm.GradedAlgebra
