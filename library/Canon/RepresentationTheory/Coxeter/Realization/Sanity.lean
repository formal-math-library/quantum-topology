import Canon.RepresentationTheory.Coxeter.Realization
import Canon.RepresentationTheory.Coxeter.Realization.Widening.Agreement
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open Module CoxeterMatrix CoxeterMatrix.Realization

namespace CoxeterMatrix.Realization.Sanity

/-- The Coxeter matrix of the infinite dihedral group: `m₀₁ = ∞`, stored as `0`. -/
def infDihedral : CoxeterMatrix (Fin 2) where
  M := Matrix.of fun i j ↦ if i = j then 1 else 0
  isSymm := Matrix.IsSymm.ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij]
  diagonal i := by simp
  off_diagonal i j h := by simp [h]

lemma infDihedral_apply (i j : Fin 2) : infDihedral i j = if i = j then 1 else 0 := rfl

lemma preReflection_mul_self {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h] {x : h}
    {f : Dual k h} (hf : f x = 2) : preReflection x f * preReflection x f = 1 :=
  LinearMap.ext fun v ↦ involutive_preReflection hf v

/-- The realization of `A₁` on `𝔥 = k`: `α^∨ = 1`, `α = 2·id`. -/
def a1 (k : Type*) [CommRing k] : (CoxeterMatrix.A 1).Realization k k where
  coroot _ := 1
  root _ := 2 • LinearMap.id
  root_coroot _ := by simp
  isLiftable i i' := by
    rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
    exact preReflection_mul_self (by simp)
  twoColorQuantum_eq_zero s t hst := (hst (Subsingleton.elim s t)).elim

lemma a1_root (k : Type*) [CommRing k] (s : Fin 1) : (a1 k).root s = 2 • LinearMap.id := rfl

lemma a1_coroot (k : Type*) [CommRing k] (s : Fin 1) : (a1 k).coroot s = 1 := rfl

/-- The realization of `infDihedral` on `Fin 2 →₀ ℚ` with `α_s^∨ = e_s`, `⟨α_s^∨, α_t⟩ = A s t`. -/
noncomputable def infReal (A : Matrix (Fin 2) (Fin 2) ℚ) (hA : ∀ s, A s s = 2) :
    infDihedral.Realization ℚ (Fin 2 →₀ ℚ) where
  coroot s := Finsupp.single s 1
  root t := Finsupp.linearCombination ℚ fun r ↦ A r t
  root_coroot s := by simp [hA]
  isLiftable s t := by
    by_cases hst : s = t
    · subst hst
      rw [infDihedral_apply, if_pos rfl, pow_one]
      exact preReflection_mul_self (by simp [hA])
    · rw [infDihedral_apply, if_neg hst, pow_zero]
  twoColorQuantum_eq_zero s t hst hm := (hm (by rw [infDihedral_apply, if_neg hst])).elim

lemma infReal_root_coroot (A : Matrix (Fin 2) (Fin 2) ℚ) (hA : ∀ s, A s s = 2) (s t : Fin 2) :
    (infReal A hA).root t ((infReal A hA).coroot s) = A s t := by
  simp [infReal]

/-- A non-symmetric Cartan datum for the infinite dihedral group (type `A₂⁽²⁾`). -/
def twisted : Matrix (Fin 2) (Fin 2) ℚ := !![2, -1; -4, 2]

lemma twisted_diag (s : Fin 2) : twisted s s = 2 := by fin_cases s <;> rfl

/-- The affine `A₁` Cartan matrix (geometric for `m = ∞`). -/
def affine : Matrix (Fin 2) (Fin 2) ℚ := !![2, -2; -2, 2]

lemma affine_diag (s : Fin 2) : affine s s = 2 := by fin_cases s <;> rfl

abbrev csA1 := (CoxeterMatrix.A 1).toCoxeterSystem

lemma a1_cases (w : (CoxeterMatrix.A 1).Group) : w = 1 ∨ w = csA1.simple 0 := by
  obtain ⟨ω, rfl⟩ := csA1.wordProd_surjective w
  induction ω with
  | nil => left; simp
  | cons i ω ih =>
    rw [csA1.wordProd_cons, Subsingleton.elim i 0]
    rcases ih with hω | hω <;> rw [hω]
    · right; simp
    · left; exact csA1.simple_mul_simple_self 0

lemma a1_simple_apply (k : Type*) [CommRing k] (v : k) :
    (a1 k).representation csA1 (csA1.simple 0) v = -v := by
  rw [representation_simple, preReflection_apply, a1_root, a1_coroot]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]
  ring

lemma simple_ne_one : csA1.simple 0 ≠ 1 := fun h ↦ by
  have hl := csA1.length_simple 0
  rw [h, csA1.length_one] at hl
  exact absurd hl (by decide)

lemma not_isReflection_one : ¬ csA1.IsReflection 1 := by
  rintro ⟨u, i, hu⟩
  have h' := congrArg (fun x ↦ u⁻¹ * x * u) hu
  simp only [mul_one, inv_mul_cancel, mul_assoc, inv_mul_cancel_left] at h'
  exact simple_ne_one (Subsingleton.elim i 0 ▸ h'.symm)

lemma a1_isFaithful (k : Type*) [Field k] (h2 : (2 : k) ≠ 0) : (a1 k).IsFaithful csA1 := by
  have key : ¬ (a1 k).representation csA1 1 = (a1 k).representation csA1 (csA1.simple 0) := by
    intro hab
    rw [map_one] at hab
    have h1 := LinearMap.congr_fun hab 1
    rw [Module.End.one_apply, a1_simple_apply] at h1
    exact h2 (by linear_combination h1)
  intro a b hab
  rcases a1_cases a with rfl | rfl <;> rcases a1_cases b with rfl | rfl
  · rfl
  · exact (key hab).elim
  · exact (key hab.symm).elim
  · rfl

/-- `[3]_x = xy - 1` and `[3]_y = yx - 1`. -/
theorem twoColorQuantum_three {k : Type*} [CommRing k] (x y : k) :
    twoColorQuantum x y 3 = (x * y - 1, y * x - 1) := by
  simp [twoColorQuantum]

/-- `[4]_x = x²y - 2x` and `[4]_y = y²x - 2y`. -/
theorem twoColorQuantum_four {k : Type*} [CommRing k] (x y : k) :
    twoColorQuantum x y 4 = (x ^ 2 * y - 2 * x, y ^ 2 * x - 2 * y) := by
  simp only [twoColorQuantum]
  ext <;> ring

/-- `A₁` has a realization over `ℚ` on `𝔥 = ℚ` whose simple reflection acts by `-1`. -/
theorem exists_a1_realization_neg : ∃ P : (CoxeterMatrix.A 1).Realization ℚ ℚ,
    ∀ v, P.representation csA1 (csA1.simple 0) v = -v :=
  ⟨{ coroot := fun _ ↦ 1
     root := fun _ ↦ 2 • LinearMap.id
     root_coroot := fun _ ↦ by simp
     isLiftable := fun i i' ↦ by
       rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
       exact preReflection_mul_self (by simp)
     twoColorQuantum_eq_zero := fun s t hst ↦ (hst (Subsingleton.elim s t)).elim },
   fun v ↦ by
     rw [representation_simple, preReflection_apply]
     simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]
     ring⟩

/-- Over `ZMod 4`, coroots/roots of `I₂(2)` with `⟨α_0^∨, α_1⟩ = 0`, `⟨α_1^∨, α_0⟩ = 2` satisfy
the Coxeter relations but not condition (3.3): they form no realization. -/
theorem not_realization_zmod4 : ¬ ∃ P : (CoxeterMatrix.I 0).Realization (ZMod 4) (Fin 2 →₀ ZMod 4),
    P.root 1 (P.coroot 0) = 0 ∧ P.root 0 (P.coroot 1) = 2 := by
  rintro ⟨P, h10, h01⟩
  have hq := congrArg Prod.snd (P.twoColorQuantum_eq_zero 0 1 (by decide) (by decide))
  rw [h10, h01, show (CoxeterMatrix.I 0) 0 1 = 2 by decide] at hq
  change (-(2 : ZMod 4)) * 1 - 0 = 0 at hq
  exact absurd hq (by decide)

/-- Over `ZMod 2` the `A₁` realization `α = 2·id = 0` is not faithful. -/
theorem not_isFaithful_zmod2 : ¬ (a1 (ZMod 2)).IsFaithful csA1 := by
  intro hf
  apply simple_ne_one
  apply hf
  rw [map_one]
  refine LinearMap.ext fun v ↦ ?_
  rw [a1_simple_apply, Module.End.one_apply]
  exact ZModModule.neg_eq_self v

/-- The Cartan matrix is `(⟨α_s^∨, α_t⟩)_{s,t}`, row `s`: for `A₂⁽²⁾`, `a₀₁ = -1`, `a₁₀ = -4`. -/
theorem cartanMatrix_twisted :
    (infReal twisted twisted_diag).cartanMatrix 0 1 = -1 ∧
      (infReal twisted twisted_diag).cartanMatrix 1 0 = -4 := by
  simp [cartanMatrix, infReal_root_coroot, twisted]

/-- `!![2, -1; -4, 2]` is a Cartan matrix for the infinite dihedral group over `ℚ`. -/
theorem isCartanMatrix_twisted : infDihedral.IsCartanMatrix twisted :=
  ⟨infReal twisted twisted_diag, fun _ ↦ rfl, by
    ext s t
    simp [cartanMatrix, infReal_root_coroot]⟩

/-- `2·1` (orthogonal coroots) is not a Cartan matrix for `A₂` (`m = 3`): `[3] = -1 ≠ 0`. -/
theorem not_isCartanMatrix_A2 :
    ¬ (CoxeterMatrix.A 2).IsCartanMatrix (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℚ) := by
  rintro ⟨P, -, hA⟩
  have h01 : P.root 1 (P.coroot 0) = 0 := by
    simpa [cartanMatrix] using congrFun (congrFun hA 0) 1
  have h10 : P.root 0 (P.coroot 1) = 0 := by
    simpa [cartanMatrix] using congrFun (congrFun hA 1) 0
  have hq := congrArg Prod.fst (P.twoColorQuantum_eq_zero 0 1 (by decide) (by decide))
  rw [h01, h10, show (CoxeterMatrix.A 2) 0 1 = 3 by decide, twoColorQuantum_three] at hq
  norm_num at hq

/-- The affine `A₁` realization is symmetric. -/
theorem isSymmetric_affine : (infReal affine affine_diag).IsSymmetric := by
  intro s t
  rw [infReal_root_coroot, infReal_root_coroot]
  fin_cases s <;> fin_cases t <;> rfl

/-- The `A₂⁽²⁾` realization is not symmetric. -/
theorem not_isSymmetric_twisted : ¬ (infReal twisted twisted_diag).IsSymmetric := by
  intro h
  have h01 := h 0 1
  rw [infReal_root_coroot, infReal_root_coroot] at h01
  norm_num [twisted] at h01

/-- The affine `A₁` realization on `Fin 2 →₀ ℚ` is minimal (its roots are linearly dependent). -/
theorem isMinimal_affine : (infReal affine affine_diag).IsMinimal := by
  show LinearIndependent ℚ (fun s : Fin 2 ↦ Finsupp.single s (1 : ℚ)) ∧
    Submodule.span ℚ (Set.range fun s : Fin 2 ↦ Finsupp.single s (1 : ℚ)) = ⊤
  rw [← Finsupp.coe_basisSingleOne]
  exact ⟨Finsupp.basisSingleOne.linearIndependent, Finsupp.basisSingleOne.span_eq⟩

/-- A realization of the infinite dihedral group on `Fin 3 →₀ ℚ` with coroots `e₀, e₁`. -/
noncomputable def fin3Real : infDihedral.Realization ℚ (Fin 3 →₀ ℚ) where
  coroot s := Finsupp.single s.castSucc 1
  root t := 2 • Finsupp.lapply t.castSucc
  root_coroot s := by simp
  isLiftable s t := by
    by_cases hst : s = t
    · subst hst
      rw [infDihedral_apply, if_pos rfl, pow_one]
      exact preReflection_mul_self (by simp)
    · rw [infDihedral_apply, if_neg hst, pow_zero]
  twoColorQuantum_eq_zero s t hst hm := (hm (by rw [infDihedral_apply, if_neg hst])).elim

/-- Linearly independent coroots that do not span `𝔥` do not make a minimal realization. -/
theorem not_isMinimal_fin3 : ¬ fin3Real.IsMinimal := by
  rintro ⟨-, hspan⟩
  have hle : Submodule.span ℚ (Set.range fin3Real.coroot) ≤
      LinearMap.ker (Finsupp.lapply (2 : Fin 3) : (Fin 3 →₀ ℚ) →ₗ[ℚ] ℚ) := by
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    fin_cases s <;> simp [fin3Real]
  have h2 : Finsupp.single (2 : Fin 3) (1 : ℚ) ∈ LinearMap.ker (Finsupp.lapply (2 : Fin 3)) :=
    hle (by rw [hspan]; exact Submodule.mem_top)
  simp at h2

/-- The diagonal of the geometric Cartan matrix is `-2 cos π = 2`. -/
theorem geometricCartanMatrix_diag {B : Type*} (M : CoxeterMatrix B) (s : B) :
    M.geometricCartanMatrix s s = 2 := by
  simp [geometricCartanMatrix]

/-- For `A₂` (`m = 3`): `a₀₁ = -2 cos(π/3) = -1`. -/
theorem geometricCartanMatrix_A2 : (CoxeterMatrix.A 2).geometricCartanMatrix 0 1 = -1 := by
  simp only [geometricCartanMatrix, Matrix.of_apply, show (CoxeterMatrix.A 2) 0 1 = 3 by decide]
  norm_num [Real.cos_pi_div_three]

/-- For `m = ∞` (convention `π/∞ = 0`): `a₀₁ = -2`. -/
theorem geometricCartanMatrix_inf : infDihedral.geometricCartanMatrix 0 1 = -2 := by
  simp [geometricCartanMatrix, infDihedral_apply]

/-- In `A₂`, `s₀ · e₁ = e₁ + 2 cos(π/3) e₀ = e₁ + e₀`. -/
theorem geometricReflection_A2 :
    (CoxeterMatrix.A 2).geometricReflection 0 (Finsupp.single 1 1) =
      Finsupp.single 1 1 + Finsupp.single 0 1 := by
  have h10 : (CoxeterMatrix.A 2).geometricCartanMatrix 1 0 = -1 := by
    rw [← geometricCartanMatrix_A2]
    simp only [geometricCartanMatrix, Matrix.of_apply, (CoxeterMatrix.A 2).symmetric 1 0]
  simp [geometricReflection, geometricRoot, preReflection_apply, h10]

/-- The geometric maps of the infinite dihedral group are involutions: they define a
representation. -/
theorem isLiftable_geometric_inf : infDihedral.IsLiftable infDihedral.geometricReflection := by
  intro s t
  by_cases hst : s = t
  · subst hst
    rw [infDihedral_apply, if_pos rfl, pow_one]
    exact preReflection_mul_self (by simp [geometricRoot, geometricCartanMatrix_diag])
  · rw [infDihedral_apply, if_neg hst, pow_zero]

/-- In the geometric representation of the infinite dihedral group, `s₀ s₁ · e₀ = 3 e₀ + 2 e₁`. -/
theorem geometricRepresentation_inf :
    infDihedral.geometricRepresentation infDihedral.toCoxeterSystem isLiftable_geometric_inf
      (infDihedral.toCoxeterSystem.simple 0 * infDihedral.toCoxeterSystem.simple 1)
      (Finsupp.single 0 1) = Finsupp.single 0 3 + Finsupp.single 1 2 := by
  have hg (i j : Fin 2) : infDihedral.geometricCartanMatrix i j = if i = j then 2 else -2 := by
    by_cases hij : i = j
    · subst hij; simp [geometricCartanMatrix_diag]
    · simp [geometricCartanMatrix, infDihedral_apply, hij]
  rw [map_mul, Module.End.mul_apply, geometricRepresentation, CoxeterSystem.lift_apply_simple,
    CoxeterSystem.lift_apply_simple]
  ext i
  fin_cases i <;> simp [geometricReflection, geometricRoot, preReflection_apply, hg]
  norm_num

/-- The geometric Cartan matrix of `A₂` is `!![2, -1; -1, 2]`. -/
lemma geometricCartanMatrix_A2_eq :
    (CoxeterMatrix.A 2).geometricCartanMatrix = !![2, -1; -1, 2] := by
  ext s t
  fin_cases s <;> fin_cases t
  all_goals
    simp only [geometricCartanMatrix, Matrix.of_apply]
    norm_num [show (CoxeterMatrix.A 2) 0 1 = 3 by decide,
      show (CoxeterMatrix.A 2) 1 0 = 3 by decide, show (CoxeterMatrix.A 2) 0 0 = 1 by decide,
      show (CoxeterMatrix.A 2) 1 1 = 1 by decide, Real.cos_pi_div_three]

lemma A2_apply_of_ne {s t : Fin 2} (hst : s ≠ t) : (CoxeterMatrix.A 2) s t = 3 := by
  fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | decide

lemma geometricRoot_A2_self (s : Fin 2) :
    (CoxeterMatrix.A 2).geometricRoot s (Finsupp.single s 1) = 2 := by
  fin_cases s <;> simp [geometricRoot, geometricCartanMatrix_A2_eq]

/-- The geometric realization of `A₂` on `Fin 2 →₀ ℝ`: `α_s^∨ = e_s`, `a₀₁ = a₁₀ = -1`. -/
noncomputable def a2Geom : (CoxeterMatrix.A 2).Realization ℝ (Fin 2 →₀ ℝ) where
  coroot s := Finsupp.single s 1
  root := (CoxeterMatrix.A 2).geometricRoot
  root_coroot := geometricRoot_A2_self
  isLiftable s t := by
    by_cases hst : s = t
    · subst hst
      rw [(CoxeterMatrix.A 2).diagonal s, pow_one]
      exact preReflection_mul_self (geometricRoot_A2_self s)
    · rw [A2_apply_of_ne hst]
      apply Finsupp.lhom_ext
      intro a b
      fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | skip
      all_goals
        fin_cases a <;>
          simp [pow_succ, preReflection_apply, geometricRoot, geometricCartanMatrix_A2_eq] <;>
          ext i <;> fin_cases i <;> simp <;> ring
  twoColorQuantum_eq_zero s t hst _ := by
    rw [A2_apply_of_ne hst]
    fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | skip
    all_goals simp [twoColorQuantum, geometricRoot, geometricCartanMatrix_A2_eq]

/-- Test (EW Ex. 3.2(1)) at a finite `m_st = 3`: the geometric Cartan matrix of `A₂` is a Cartan
matrix, i.e. the geometric representation on `Fin 2 →₀ ℝ` is a realization
((3.3): `[3] = 1·1 - 1 = 0`; Coxeter relation `(s₀ s₁)³ = 1`). -/
theorem isCartanMatrix_geometric_A2 :
    (CoxeterMatrix.A 2).IsCartanMatrix (CoxeterMatrix.A 2).geometricCartanMatrix :=
  ⟨a2Geom, fun _ ↦ rfl, by
    ext s t
    simp [cartanMatrix, a2Geom, geometricRoot]⟩

/-- The `A₁` realization `𝔥 = ℝ` is Soergel's datum. -/
theorem isSoergelGeometric_a1 : (a1 ℝ).IsSoergelGeometric := by
  refine ⟨linearIndependent_unique_iff.2 ?_, linearIndependent_unique_iff.2 ?_, ?_, ?_⟩
  · intro h
    have := LinearMap.congr_fun h 1
    simp [a1_root] at this
  · simp [a1_coroot]
  · ext s t
    rw [Subsingleton.elim s 0, Subsingleton.elim t 0, geometricCartanMatrix_diag]
    simp [cartanMatrix, a1_root, a1_coroot]
  · intro n r c _ hc _
    rw [Module.finrank_self]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (Subsingleton.elim _ _) (hc.ne_zero 0)
    · exact hn

/-- The `A₁` realization on the plane `Fin 2 → ℝ`, `α^∨ = e₀`, `α = 2 e₀^*`. -/
noncomputable def a1Plane : (CoxeterMatrix.A 1).Realization ℝ (Fin 2 → ℝ) where
  coroot _ := Pi.single 0 1
  root _ := 2 • LinearMap.proj 0
  root_coroot _ := by simp
  isLiftable i i' := by
    rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
    exact preReflection_mul_self (by simp)
  twoColorQuantum_eq_zero s t hst := (hst (Subsingleton.elim s t)).elim

/-- Soergel's datum has minimal dimension: the `A₁` plane realization is not one. -/
theorem not_isSoergelGeometric_a1Plane : ¬ a1Plane.IsSoergelGeometric := by
  rintro ⟨-, -, -, hmin⟩
  have := hmin 1 (fun _ ↦ 2 • LinearMap.proj 0) (fun _ ↦ fun _ ↦ 1)
    (linearIndependent_unique_iff.2 fun h ↦ by simpa using LinearMap.congr_fun h (fun _ ↦ 1))
    (linearIndependent_unique_iff.2 fun h ↦ by simpa using congrFun h 0)
    (fun s t ↦ by
      rw [Subsingleton.elim s 0, Subsingleton.elim t 0, geometricCartanMatrix_diag]
      simp)
  rw [Module.finrank_fin_fun] at this
  omega

/-- The `A₁` realization over `ℚ` is a Soergel realization (faithful, reflection faithful). -/
theorem isSoergel_a1_rat : (a1 ℚ).IsSoergel csA1 := by
  refine ⟨a1_isFaithful ℚ two_ne_zero, Or.inl ⟨inferInstance, by simp [ringChar.eq_zero], ?_⟩⟩
  intro w
  rcases a1_cases w with rfl | rfl
  · rw [map_one, sub_self, LinearMap.range_zero, finrank_bot]
    simp only [zero_ne_one, false_iff]
    exact not_isReflection_one
  · have htop : LinearMap.range ((a1 ℚ).representation csA1 (csA1.simple 0) - 1) = ⊤ :=
      LinearMap.range_eq_top.2 fun y ↦ ⟨-y / 2, by
        rw [LinearMap.sub_apply, a1_simple_apply, Module.End.one_apply]
        ring⟩
    rw [htop, finrank_top, Module.finrank_self]
    simp only [true_iff]
    exact csA1.isReflection_simple 0

/-- Over the finite field `ZMod 3` the faithful `A₁` realization is not a Soergel realization. -/
theorem not_isSoergel_zmod3 : ¬ (a1 (ZMod 3)).IsSoergel csA1 := by
  rintro ⟨-, ⟨hinf, -, -⟩ | ⟨f, hf, -⟩⟩
  · exact not_finite (ZMod 3)
  · have : Finite ℝ := Finite.of_injective f hf.1
    exact not_finite ℝ

end CoxeterMatrix.Realization.Sanity

open Module CoxeterMatrix CoxeterMatrix.Realization

namespace CoxeterRealizationRouteModels

/-- The geometric representation of `A₂` over `ℝ`: `𝔥 = ⊕_s ℝ α_s^∨` with `α_s^∨ = e_s` and
`⟨α_t^∨, α_s⟩ = -2 cos(π / 3) = -1` for `s ≠ t`.
See more: Elias–Williamson, *Soergel calculus*, Example 3.2(1), p. 18. -/
noncomputable def a2Geom : (CoxeterMatrix.A 2).Realization ℝ (Fin 2 →₀ ℝ) :=
  CoxeterMatrix.Realization.Sanity.a2Geom

/-- The Coxeter system of `A₂` used to act on `𝔥`. -/
abbrev csA2 := (CoxeterMatrix.A 2).toCoxeterSystem

/-- The coroots of `a2Geom` are the standard basis vectors `α_s^∨ = e_s`. -/
theorem a2Geom_coroot (s : Fin 2) : a2Geom.coroot s = Finsupp.single s 1 := rfl

/-- The pairings of `a2Geom`: `⟨α_s^∨, α_t⟩ = 2` if `s = t` and `-1` otherwise. -/
theorem a2Geom_root_coroot (s t : Fin 2) :
    a2Geom.root t (a2Geom.coroot s) = if s = t then 2 else -1 := by
  fin_cases s <;> fin_cases t <;>
    simp [a2Geom, Sanity.a2Geom, geometricRoot, Sanity.geometricCartanMatrix_A2_eq]

/-- The source's first statement at the witness (EW (3.1) and Example 3.2(1)): the pairing is
`⟨α_t^∨, α_s⟩ = -2 cos(π / m_st)`, i.e. the Cartan matrix is the geometric one
`[[2, -1], [-1, 2]]`, and the realization is symmetric. -/
theorem a2Geom_first :
    a2Geom.cartanMatrix = (CoxeterMatrix.A 2).geometricCartanMatrix ∧
      a2Geom.cartanMatrix = !![2, -1; -1, 2] ∧ a2Geom.IsSymmetric := by
  have hc : a2Geom.cartanMatrix = !![2, -1; -1, 2] := by
    ext s t
    rw [cartanMatrix, Matrix.of_apply, a2Geom_root_coroot]
    fin_cases s <;> fin_cases t <;> simp
  refine ⟨hc.trans Sanity.geometricCartanMatrix_A2_eq.symm, hc, fun s t ↦ ?_⟩
  rw [a2Geom_root_coroot, a2Geom_root_coroot]
  by_cases h : s = t
  · simp [h]
  · simp [h, Ne.symm h]

/-- Conditions (2) and (3.3) at the witness: `(st)³ = 1` on `𝔥`, and `[3]_x = [3]_y = 0` at
`x = -⟨α_0^∨, α_1⟩ = 1`, `y = -⟨α_1^∨, α_0⟩ = 1`. -/
theorem a2Geom_first_relations :
    (a2Geom.representation csA2 (csA2.simple 0 * csA2.simple 1)) ^ 3 = 1 ∧
      -a2Geom.root 1 (a2Geom.coroot 0) = 1 ∧ -a2Geom.root 0 (a2Geom.coroot 1) = 1 ∧
      twoColorQuantum (-a2Geom.root 1 (a2Geom.coroot 0)) (-a2Geom.root 0 (a2Geom.coroot 1)) 3
        = (0, 0) := by
  refine ⟨?_, by simp [a2Geom_root_coroot], by simp [a2Geom_root_coroot], ?_⟩
  · rw [← map_pow, show (3 : ℕ) = (CoxeterMatrix.A 2) 0 1 by decide,
      csA2.simple_mul_simple_pow, map_one]
  · simp [a2Geom_root_coroot, Sanity.twoColorQuantum_three]

/-- `s₀ s₁ · e₀ = e₁` in the geometric representation of `A₂`. -/
theorem a2Geom_st_apply :
    a2Geom.representation csA2 (csA2.simple 0 * csA2.simple 1) (Finsupp.single 0 1) =
      Finsupp.single 1 1 := by
  rw [map_mul, Module.End.mul_apply, representation_simple, representation_simple]
  ext i
  have h (s t : Fin 2) : a2Geom.root t (Finsupp.single s 1) = if s = t then 2 else -1 :=
    a2Geom_root_coroot s t
  fin_cases i <;> simp [preReflection_apply, a2Geom_coroot, h]
  norm_num

/-- Separation: `s₀ s₁` does not act trivially on `𝔥`, so it has order exactly `3` there
(the rank-two action is not the trivial quotient through `I₂(1)` or `m_st = 1`). -/
theorem a2Geom_sep_st_ne_one :
    a2Geom.representation csA2 (csA2.simple 0 * csA2.simple 1) ≠ 1 := by
  intro h
  have h1 := a2Geom_st_apply
  rw [h, Module.End.one_apply] at h1
  have := congrArg (fun f ↦ f 0) h1
  simp at this

/-- Separation from the nearest degenerate datum, orthogonal coroots (`I₂(2)`, `m_st = 2`): the
off-diagonal pairings are `-1 ≠ 0`, and the orthogonal Cartan matrix is not one for `A₂`. -/
theorem a2Geom_sep_not_orthogonal :
    a2Geom.root 1 (a2Geom.coroot 0) ≠ 0 ∧ a2Geom.root 0 (a2Geom.coroot 1) ≠ 0 ∧
      ¬ (CoxeterMatrix.A 2).IsCartanMatrix (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℚ) :=
  ⟨by simp [a2Geom_root_coroot], by simp [a2Geom_root_coroot], Sanity.not_isCartanMatrix_A2⟩

/-- Separation: the coroots form a basis of `𝔥` and the roots are linearly independent, as
Example 3.2(1) says they are exactly when `W` is finite (here `W = S₃`). -/
theorem a2Geom_sep_independent : a2Geom.IsMinimal ∧ LinearIndependent ℝ a2Geom.root := by
  refine ⟨?_, ?_⟩
  · show LinearIndependent ℝ (fun s : Fin 2 ↦ Finsupp.single s (1 : ℝ)) ∧
      Submodule.span ℝ (Set.range fun s : Fin 2 ↦ Finsupp.single s (1 : ℝ)) = ⊤
    rw [← Finsupp.coe_basisSingleOne]
    exact ⟨Finsupp.basisSingleOne.linearIndependent, Finsupp.basisSingleOne.span_eq⟩
  · have he : a2Geom.root = ![a2Geom.root 0, a2Geom.root 1] := by
      funext s; fin_cases s <;> rfl
    rw [he, LinearIndependent.pair_iff]
    intro a b hab
    have h0 := LinearMap.congr_fun hab (Finsupp.single 0 1)
    have h1 := LinearMap.congr_fun hab (Finsupp.single 1 1)
    have hr (s t : Fin 2) : a2Geom.root t (Finsupp.single s 1) = if s = t then 2 else -1 :=
      a2Geom_root_coroot s t
    simp [hr] at h0 h1
    constructor <;> linarith

/-- The `B₂` Cartan matrix `(⟨α_s^∨, α_t⟩)_{s,t} = [[2, -2], [-1, 2]]`. -/
def cartanB2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -2; -1, 2]

/-- The root `α_t = Σ_r a_rt e_r^*` of the `B₂` realization over `ℤ`. -/
noncomputable def rootB2 (t : Fin 2) : Dual ℤ (Fin 2 →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun r ↦ cartanB2 r t

/-- Pairings of the `B₂` roots against the basis vectors. -/
theorem rootB2_single (s t : Fin 2) : rootB2 t (Finsupp.single s 1) = cartanB2 s t := by
  simp [rootB2]

/-- In `B₂`, `m_st = 4` for `s ≠ t`. -/
lemma B2_apply_of_ne {s t : Fin 2} (hst : s ≠ t) : (CoxeterMatrix.B 2) s t = 4 := by
  fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | decide

/-- The realization of `B₂` over `ℤ` on `𝔥 = ℤα_0^∨ ⊕ ℤα_1^∨` from the Cartan matrix
`[[2, -2], [-1, 2]]` (the first case with `m_st = 4` and `x = 2 ≠ y = 1`).
See more: Elias–Williamson, *Soergel calculus*, Example 3.2(4), p. 19. -/
noncomputable def b2Int : (CoxeterMatrix.B 2).Realization ℤ (Fin 2 →₀ ℤ) where
  coroot s := Finsupp.single s 1
  root := rootB2
  root_coroot s := by rw [rootB2_single]; fin_cases s <;> rfl
  isLiftable s t := by
    by_cases hst : s = t
    · subst hst
      rw [(CoxeterMatrix.B 2).diagonal s, pow_one]
      exact Sanity.preReflection_mul_self (by rw [rootB2_single]; fin_cases s <;> rfl)
    · rw [B2_apply_of_ne hst]
      apply Finsupp.lhom_ext
      intro a b
      fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | skip
      all_goals
        fin_cases a <;>
          simp [pow_succ, preReflection_apply, rootB2, cartanB2] <;>
          ext i <;> fin_cases i <;> simp <;> ring
  twoColorQuantum_eq_zero s t hst _ := by
    rw [B2_apply_of_ne hst]
    fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst | skip
    all_goals simp [Sanity.twoColorQuantum_four, rootB2, cartanB2]

/-- The Coxeter system of `B₂`. -/
abbrev csB2 := (CoxeterMatrix.B 2).toCoxeterSystem

/-- First statement at the `B₂` witness: its Cartan matrix is `[[2, -2], [-1, 2]]`, `(s₀s₁)⁴ = 1`
on `𝔥`, and (3.3) holds with `x = 2 ≠ y = 1`: `[4]_x = x²y - 2x = 0`, `[4]_y = y²x - 2y = 0`. -/
theorem b2Int_first :
    b2Int.cartanMatrix = cartanB2 ∧
      (b2Int.representation csB2 (csB2.simple 0 * csB2.simple 1)) ^ 4 = 1 ∧
      -b2Int.root 1 (b2Int.coroot 0) = 2 ∧ -b2Int.root 0 (b2Int.coroot 1) = 1 ∧
      twoColorQuantum (-b2Int.root 1 (b2Int.coroot 0)) (-b2Int.root 0 (b2Int.coroot 1)) 4
        = (0, 0) := by
  have h (s t : Fin 2) : b2Int.root t (b2Int.coroot s) = cartanB2 s t := rootB2_single s t
  refine ⟨?_, ?_, by simp [h, cartanB2], by simp [h, cartanB2], ?_⟩
  · ext s t
    exact h s t
  · rw [← map_pow, show (4 : ℕ) = (CoxeterMatrix.B 2) 0 1 by decide,
      csB2.simple_mul_simple_pow, map_one]
  · simp [h, cartanB2, Sanity.twoColorQuantum_four]

/-- `(s₀ s₁)² · e₀ = -e₀` in the `B₂` realization over `ℤ`. -/
theorem b2Int_st_sq_apply :
    ((b2Int.representation csB2 (csB2.simple 0 * csB2.simple 1)) ^ 2)
      (Finsupp.single 0 1 : Fin 2 →₀ ℤ) = -Finsupp.single 0 1 := by
  have h (s t : Fin 2) : b2Int.root t (Finsupp.single s 1) = cartanB2 s t := rootB2_single s t
  rw [pow_two, map_mul, Module.End.mul_apply, Module.End.mul_apply, representation_simple,
    representation_simple]
  ext i
  fin_cases i <;> simp [preReflection_apply, b2Int, rootB2, cartanB2]

/-- Separation at the `B₂` witness: it is not symmetric (`x = 2 ≠ y = 1`), and `s₀s₁` has order
exactly `4` on `𝔥` (its square is not `1`). -/
theorem b2Int_sep :
    ¬ b2Int.IsSymmetric ∧
      (b2Int.representation csB2 (csB2.simple 0 * csB2.simple 1)) ^ 2 ≠ 1 := by
  refine ⟨fun hs ↦ ?_, fun h1 ↦ ?_⟩
  · have := hs 0 1
    simp [b2Int, rootB2_single, cartanB2] at this
  · have h2 := b2Int_st_sq_apply
    rw [h1, Module.End.one_apply] at h2
    have := congrArg (fun f ↦ f 0) h2
    simp at this

end CoxeterRealizationRouteModels

namespace CoxeterMatrix.Realization.Sanity

section QuantumNumbers

variable {k : Type*} [CommRing k]

/-- `[2]_x = x` and `[2]_y = y`. -/
theorem twoColorQuantum_two (x y : k) : twoColorQuantum x y 2 = (x, y) := by
  simp [twoColorQuantum]

/-- The recursion as the source prints it: `[2]_x [n + 1]_y = [n + 2]_x + [n]_x` and
`[2]_y [n + 1]_x = [n + 2]_y + [n]_y`. -/
theorem twoColorQuantum_two_mul (x y : k) (n : ℕ) :
    (twoColorQuantum x y 2).1 * (twoColorQuantum x y (n + 1)).2 =
        (twoColorQuantum x y (n + 2)).1 + (twoColorQuantum x y n).1 ∧
      (twoColorQuantum x y 2).2 * (twoColorQuantum x y (n + 1)).1 =
        (twoColorQuantum x y (n + 2)).2 + (twoColorQuantum x y n).2 := by
  rw [twoColorQuantum_two]
  simp only [twoColorQuantum]
  constructor <;> ring

/-- Exchanging `x` and `y` exchanges the two families: `[n]_y(x, y) = [n]_x(y, x)`. -/
theorem twoColorQuantum_swap (x y : k) (n : ℕ) :
    twoColorQuantum y x n = (twoColorQuantum x y n).swap := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih0 ih1 =>
    simp only [twoColorQuantum, ih0, ih1, Prod.swap]

/-- For odd `n` the two families agree, `[n]_x = [n]_y`, and for even `n` they are proportional:
`y [n]_x = x [n]_y`. -/
theorem twoColorQuantum_parity (x y : k) (n : ℕ) :
    (Odd n → (twoColorQuantum x y n).1 = (twoColorQuantum x y n).2) ∧
      (Even n → y * (twoColorQuantum x y n).1 = x * (twoColorQuantum x y n).2) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [twoColorQuantum]
  | one => simp [twoColorQuantum]
  | more n ih0 ih1 =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hn : Odd n := by
        rcases Nat.even_or_odd n with hn | hn
        · exact absurd (hn.add (even_two)) (Nat.not_even_iff_odd.2 h)
        · exact hn
      have h0 := ih0.1 hn
      have h1 := ih1.2 (by simpa using hn.add_one)
      simp only [twoColorQuantum]
      linear_combination -h1 - h0
    · have hn : Even n := by
        rcases Nat.even_or_odd n with hn | hn
        · exact hn
        · exact absurd h (Nat.not_even_iff_odd.2 (hn.add_even even_two))
      have h0 := ih0.2 hn
      have h1 := ih1.1 (hn.add_one)
      simp only [twoColorQuantum]
      linear_combination (-(x * y)) * h1 - h0

/-- At `x = y = 2` both families are the natural numbers: `[n] = n`. -/
theorem twoColorQuantum_two_two (n : ℕ) : twoColorQuantum (2 : ℤ) 2 n = ((n : ℤ), (n : ℤ)) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih0 ih1 =>
    simp only [twoColorQuantum, ih0, ih1]
    ext <;> push_cast <;> ring

/-- `[n](-x, -y) = (-1)^(n + 1) [n](x, y)`: changing the signs of both variables changes both
quantum numbers by the same sign. -/
theorem twoColorQuantum_neg_neg (x y : k) (n : ℕ) :
    twoColorQuantum (-x) (-y) n = (-1 : k) ^ (n + 1) • twoColorQuantum x y n :=
  twoColorQuantum_neg x y n

end QuantumNumbers

section General

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {W : Type*} [Group W]

/-- Condition (3) in the source's variables `x = ⟨α_s^∨, α_t⟩` and `y = ⟨α_t^∨, α_s⟩`: the
two-coloured quantum numbers `[m_st]_x` and `[m_st]_y` vanish there. -/
theorem twoColorQuantum_pairing (P : M.Realization k h) {s t : B} (hst : s ≠ t)
    (hm : M s t ≠ 0) :
    twoColorQuantum (P.root t (P.coroot s)) (P.root s (P.coroot t)) (M s t) = (0, 0) :=
  twoColorQuantum_root_coroot_eq_zero P s t hst hm

/-- The structure is the source's definition: families `α_s^∨ ∈ 𝔥` and `α_s ∈ 𝔥*` are the coroots
and roots of a realization exactly when (1) `⟨α_s^∨, α_s⟩ = 2`, (2) the maps
`v ↦ v - ⟨v, α_s⟩ α_s^∨` extend to a group homomorphism `W → GL(𝔥)`, and (3) for `s ≠ t` with
`m_st` finite, `[m_st]_x = [m_st]_y = 0` at `x = ⟨α_s^∨, α_t⟩`, `y = ⟨α_t^∨, α_s⟩`. -/
theorem exists_realization_iff (cs : CoxeterSystem M W) (c : B → h) (r : B → Dual k h) :
    (∃ P : M.Realization k h, P.coroot = c ∧ P.root = r) ↔
      (∀ s, r s (c s) = 2) ∧
      (∃ ρ : W →* LinearMap.GeneralLinearGroup k h,
        ∀ s v, (ρ (cs.simple s) : h →ₗ[k] h) v = v - r s v • c s) ∧
      ∀ s t, s ≠ t → M s t ≠ 0 → twoColorQuantum (r t (c s)) (r s (c t)) (M s t) = (0, 0) := by
  constructor
  · rintro ⟨P, rfl, rfl⟩
    refine ⟨P.root_coroot, ⟨(P.representation cs).toHomUnits, fun s v ↦ ?_⟩,
      fun s t hst hm ↦ twoColorQuantum_pairing P hst hm⟩
    rw [MonoidHom.coe_toHomUnits, representation_simple, preReflection_apply]
  · rintro ⟨h1, ⟨ρ, hρ⟩, h3⟩
    have hL : M.IsLiftable fun s ↦ preReflection (c s) (r s) := by
      intro s t
      have hs : ∀ s, preReflection (c s) (r s) = (ρ (cs.simple s) : h →ₗ[k] h) := fun s ↦
        LinearMap.ext fun v ↦ by rw [preReflection_apply, hρ]
      show (preReflection (c s) (r s) * preReflection (c t) (r t)) ^ M s t = 1
      rw [hs, hs, ← Units.val_mul, ← Units.val_pow_eq_pow_val, ← map_mul, ← map_pow,
        cs.simple_mul_simple_pow, map_one, Units.val_one]
    exact ⟨⟨c, r, h1, hL, fun s t hst hm ↦
      (twoColorQuantum_neg_eq_zero_iff _ _ _).2 (h3 s t hst hm)⟩, rfl, rfl⟩

variable (P : M.Realization k h) (cs : CoxeterSystem M W)

/-- The simple reflection `s` acts on `𝔥` by `v ↦ v - ⟨v, α_s⟩ α_s^∨`. -/
theorem representation_simple_apply (s : B) (v : h) :
    P.representation cs (cs.simple s) v = v - P.root s v • P.coroot s := by
  rw [representation_simple, preReflection_apply]

/-- The simple reflection `s` negates its coroot. -/
theorem representation_simple_coroot (s : B) :
    P.representation cs (cs.simple s) (P.coroot s) = -P.coroot s := by
  rw [representation_simple_apply, P.root_coroot, two_smul]
  abel

/-- The simple reflection `s` fixes the kernel of its root. -/
theorem representation_simple_of_root_eq_zero (s : B) {v : h} (hv : P.root s v = 0) :
    P.representation cs (cs.simple s) v = v := by
  rw [representation_simple_apply, hv, zero_smul, sub_zero]

/-- The root `α_s` changes sign under `s`: `⟨s v, α_s⟩ = -⟨v, α_s⟩`. -/
theorem root_representation_simple (s : B) (v : h) :
    P.root s (P.representation cs (cs.simple s) v) = -P.root s v := by
  rw [representation_simple_apply, map_sub, map_smul, P.root_coroot, smul_eq_mul]
  ring

/-- A product of simple reflections acts by the composite of the maps of its letters, the last
letter acting first. -/
theorem representation_wordProd (ω : List B) :
    P.representation cs (cs.wordProd ω) =
      (ω.map fun s ↦ preReflection (P.coroot s) (P.root s)).prod := by
  induction ω with
  | nil => simp
  | cons s ω ih => rw [cs.wordProd_cons, map_mul, ih, representation_simple, List.map_cons,
      List.prod_cons]

/-- The representation is the only one in which every simple reflection `s` acts by
`v ↦ v - ⟨v, α_s⟩ α_s^∨`. -/
theorem eq_representation_of_simple (ρ : Representation k W h)
    (hρ : ∀ s v, ρ (cs.simple s) v = v - P.root s v • P.coroot s) : ρ = P.representation cs :=
  cs.ext_simple fun s ↦ LinearMap.ext fun v ↦ by rw [hρ, representation_simple_apply]

/-- Every element of `W` acts invertibly: `w⁻¹` acts by the inverse map. -/
theorem representation_inv_apply (w : W) (v : h) :
    P.representation cs w⁻¹ (P.representation cs w v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

/-- A realization is faithful exactly when only the identity of `W` acts trivially on `𝔥`. -/
theorem isFaithful_iff_eq_one :
    P.IsFaithful cs ↔ ∀ w, P.representation cs w = 1 → w = 1 := by
  constructor
  · intro hf w hw
    exact hf (by rw [hw, map_one])
  · intro hk a b hab
    have : P.representation cs (a⁻¹ * b) = 1 := by
      apply LinearMap.ext
      intro v
      rw [map_mul, Module.End.mul_apply, ← hab, representation_inv_apply, Module.End.one_apply]
    exact inv_mul_eq_one.1 (hk _ this)

end General

section Examples

/-- `B₂` has a realization over `ℤ` with `⟨α_0^∨, α_1⟩ = -2` and `⟨α_1^∨, α_0⟩ = -1`: the two
variables of the quantum numbers are different, `x = 2` and `y = 1`, and `[4]_x = [4]_y = 0`. -/
theorem exists_b2_realization :
    ∃ P : (CoxeterMatrix.B 2).Realization ℤ (Fin 2 →₀ ℤ),
      P.root 1 (P.coroot 0) = -2 ∧ P.root 0 (P.coroot 1) = -1 :=
  ⟨CoxeterRealizationRouteModels.b2Int,
    by simp [CoxeterRealizationRouteModels.b2Int, CoxeterRealizationRouteModels.rootB2_single,
      CoxeterRealizationRouteModels.cartanB2],
    by simp [CoxeterRealizationRouteModels.b2Int, CoxeterRealizationRouteModels.rootB2_single,
      CoxeterRealizationRouteModels.cartanB2]⟩

/-- Conditions (1) and (2) do not give (3). On `𝔥 = ℚ` take `α_s^∨ = 1` and `α_s = 2` for both
simple reflections of `A₂`: each acts by `-1`, which is the sign representation of `S₃`, but
`[3] = 2 · 2 - 1 ≠ 0`, so these are not the coroots and roots of a realization. -/
theorem not_realization_sign :
    (2 • LinearMap.id : Dual ℚ ℚ) 1 = 2 ∧
      (CoxeterMatrix.A 2).IsLiftable
        (fun _ : Fin 2 ↦ preReflection (1 : ℚ) (2 • LinearMap.id : Dual ℚ ℚ)) ∧
      ¬ ∃ P : (CoxeterMatrix.A 2).Realization ℚ ℚ,
        ∀ s, P.coroot s = 1 ∧ P.root s = 2 • LinearMap.id := by
  have hneg : preReflection (1 : ℚ) (2 • LinearMap.id : Dual ℚ ℚ) = -1 := by
    ext
    simp [preReflection_apply]
    norm_num
  refine ⟨by simp, fun s t ↦ ?_, ?_⟩
  · show (preReflection (1 : ℚ) (2 • LinearMap.id : Dual ℚ ℚ) *
      preReflection (1 : ℚ) (2 • LinearMap.id : Dual ℚ ℚ)) ^ (CoxeterMatrix.A 2) s t = 1
    rw [hneg, neg_mul_neg, one_mul, one_pow]
  · rintro ⟨P, hP⟩
    have hq := P.twoColorQuantum_eq_zero 0 1 (by decide) (by decide)
    rw [(hP 0).1, (hP 1).1, (hP 0).2, (hP 1).2, show (CoxeterMatrix.A 2) 0 1 = 3 by decide,
      twoColorQuantum_three] at hq
    norm_num at hq

/-- The realization of the infinite dihedral group on the line `𝔥 = ℚ`: both coroots are `1` and
both roots are `2`, so both simple reflections act by `-1`. -/
def infLine : infDihedral.Realization ℚ ℚ where
  coroot _ := 1
  root _ := 2 • LinearMap.id
  root_coroot _ := by simp
  isLiftable s t := by
    by_cases hst : s = t
    · subst hst
      rw [infDihedral_apply, if_pos rfl, pow_one]
      exact preReflection_mul_self (by simp)
    · rw [infDihedral_apply, if_neg hst, pow_zero]
  twoColorQuantum_eq_zero s t hst hm := (hm (by rw [infDihedral_apply, if_neg hst])).elim

/-- The Coxeter system of the infinite dihedral group. -/
abbrev csInf := infDihedral.toCoxeterSystem

/-- On the line both simple reflections of the infinite dihedral group act by `-1`. -/
theorem infLine_simple_apply (s : Fin 2) (v : ℚ) :
    infLine.representation csInf (csInf.simple s) v = -v := by
  rw [representation_simple, preReflection_apply]
  simp only [infLine, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]
  ring

/-- In the infinite dihedral group `s₀ s₁ ≠ 1`: it moves `e₀` in the affine realization. -/
theorem simple_mul_simple_ne_one_inf : csInf.simple 0 * csInf.simple 1 ≠ 1 := by
  intro h1
  have h := congrArg (fun w ↦ (infReal affine affine_diag).representation csInf w
    (Finsupp.single 0 1) 1) h1
  simp only [map_mul, Module.End.mul_apply, map_one, Module.End.one_apply,
    representation_simple, preReflection_apply] at h
  simp [infReal, affine] at h

/-- Faithfulness is more than non-trivial action of the simple reflections: on the line each
simple reflection of the infinite dihedral group acts by `-1 ≠ 1`, but `s₀ s₁ ≠ 1` acts
trivially, so this realization is not faithful. -/
theorem not_isFaithful_infLine :
    (∀ s, infLine.representation csInf (csInf.simple s) ≠ 1) ∧ ¬ infLine.IsFaithful csInf := by
  refine ⟨fun s hs ↦ ?_, fun hf ↦ simple_mul_simple_ne_one_inf (hf ?_)⟩
  · have h1 := LinearMap.congr_fun hs 1
    rw [infLine_simple_apply, Module.End.one_apply] at h1
    norm_num at h1
  · rw [map_one]
    refine LinearMap.ext fun v ↦ ?_
    rw [map_mul, Module.End.mul_apply, infLine_simple_apply, infLine_simple_apply,
      Module.End.one_apply, neg_neg]

end Examples

section BaseChange

open TensorProduct

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h]
  (k' : Type*) [CommRing k'] [Algebra k k']

omit [Module.Free k h] [Module.Finite k h] in
/-- The reflection of `1 ⊗ x` and the induced functional on `k' ⊗ 𝔥` is the base change of the
reflection of `x` and the functional on `𝔥`. -/
lemma preReflection_baseChange (x : h) (f : Dual k h) :
    preReflection ((1 : k') ⊗ₜ[k] x) (f.baseChange k') = (preReflection x f).baseChange k' := by
  ext v
  simp [preReflection_apply, TensorProduct.tmul_sub, TensorProduct.smul_tmul']

/-- Base change of a realization along `k → k'`: the module `k' ⊗ 𝔥` with the coroots `1 ⊗ α_s^∨`
and the functionals induced by the roots. -/
noncomputable def baseChange (P : M.Realization k h) : M.Realization k' (k' ⊗[k] h) where
  coroot s := 1 ⊗ₜ P.coroot s
  root s := (P.root s).baseChange k'
  root_coroot s := by
    rw [Module.Dual.baseChange_apply_tmul, P.root_coroot, ofNat_smul_eq_nsmul, nsmul_eq_mul,
      mul_one, Nat.cast_ofNat]
  isLiftable s t := by
    show (preReflection ((1 : k') ⊗ₜ[k] P.coroot s) ((P.root s).baseChange k') *
      preReflection ((1 : k') ⊗ₜ[k] P.coroot t) ((P.root t).baseChange k')) ^ M s t = 1
    rw [preReflection_baseChange, preReflection_baseChange, ← LinearMap.baseChange_mul,
      ← LinearMap.baseChange_pow]
    have h1 : (preReflection (P.coroot s) (P.root s) * preReflection (P.coroot t) (P.root t)) ^
        M s t = 1 := P.isLiftable s t
    rw [h1, LinearMap.baseChange_one]
  twoColorQuantum_eq_zero s t hst hm := by
    have hp (a b : B) : (P.root a).baseChange k' ((1 : k') ⊗ₜ[k] P.coroot b) =
        algebraMap k k' (P.root a (P.coroot b)) := by
      rw [Module.Dual.baseChange_apply_tmul, Algebra.algebraMap_eq_smul_one]
    have hq := twoColorQuantum_map (algebraMap k k') (-P.root t (P.coroot s))
      (-P.root s (P.coroot t)) (M s t)
    rw [map_neg, map_neg] at hq
    rw [hp, hp, hq, P.twoColorQuantum_eq_zero s t hst hm]
    simp

/-- The coroots of the base change are `1 ⊗ α_s^∨`. -/
theorem baseChange_coroot (P : M.Realization k h) (s : B) :
    (baseChange k' P).coroot s = 1 ⊗ₜ P.coroot s := rfl

/-- The roots of the base change are the induced functionals: `⟨a ⊗ v, α_s⟩ = ⟨v, α_s⟩ a`. -/
theorem baseChange_root_tmul (P : M.Realization k h) (s : B) (a : k') (v : h) :
    (baseChange k' P).root s (a ⊗ₜ v) = P.root s v • a := rfl

/-- The pairings of the base change are the images of the pairings under `k → k'`. -/
theorem baseChange_root_coroot (P : M.Realization k h) (s t : B) :
    (baseChange k' P).root t ((baseChange k' P).coroot s) =
      algebraMap k k' (P.root t (P.coroot s)) := by
  rw [baseChange_coroot, baseChange_root_tmul, Algebra.algebraMap_eq_smul_one]

/-- The group acts on the base change by the base change of its action: `w (a ⊗ v) = a ⊗ w v`. -/
theorem baseChange_representation_tmul {W : Type*} [Group W] (cs : CoxeterSystem M W)
    (P : M.Realization k h) (w : W) (a : k') (v : h) :
    (baseChange k' P).representation cs w (a ⊗ₜ v) = a ⊗ₜ P.representation cs w v := by
  have h : (baseChange k' P).representation cs =
      (Module.End.baseChangeHom k k' h : Module.End k h →* _).comp (P.representation cs) :=
    cs.ext_simple fun s ↦ by
      rw [MonoidHom.comp_apply, representation_simple, representation_simple]
      exact preReflection_baseChange k' _ _
  rw [h]
  rfl

/-- Base change does not preserve faithfulness: the realization of `A₁` on `ℤ` is faithful, and
its base change to `ZMod 2` is not. -/
theorem not_isFaithful_baseChange :
    (a1 ℤ).IsFaithful csA1 ∧ ¬ (baseChange (ZMod 2) (a1 ℤ)).IsFaithful csA1 := by
  constructor
  · rw [isFaithful_iff_eq_one]
    intro w hw
    rcases a1_cases w with rfl | rfl
    · rfl
    · have h1 := LinearMap.congr_fun hw 1
      rw [a1_simple_apply, Module.End.one_apply] at h1
      norm_num at h1
  · intro hf
    refine simple_ne_one (hf ?_)
    rw [map_one]
    ext
    show (baseChange (ZMod 2) (a1 ℤ)).representation csA1 (csA1.simple 0)
      ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)) = (1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)
    rw [baseChange_representation_tmul, a1_simple_apply, TensorProduct.tmul_neg]
    exact ZModModule.neg_eq_self _

end BaseChange

end CoxeterMatrix.Realization.Sanity

namespace CoxeterRealizationRouteModels

/-- The braid relation `s₀ s₁ s₀ = s₁ s₀ s₁` of `A₂`. -/
lemma a2_braid : csA2.simple 0 * csA2.simple 1 * csA2.simple 0 =
    csA2.simple 1 * csA2.simple 0 * csA2.simple 1 := by
  have h := csA2.simple_mul_simple_pow 0 1
  rw [show (CoxeterMatrix.A 2) 0 1 = 3 by decide, pow_succ, pow_succ, pow_one] at h
  have h2 : csA2.simple 0 * csA2.simple 1 * csA2.simple 0 =
      csA2.simple 0 * csA2.simple 1 * (csA2.simple 0 * csA2.simple 1) *
        (csA2.simple 0 * csA2.simple 1) * (csA2.simple 1 * csA2.simple 0 * csA2.simple 1) := by
    simp only [mul_assoc, csA2.simple_mul_simple_cancel_left, csA2.simple_mul_simple_self,
      mul_one]
  rw [h2, h, one_mul]

/-- The six elements of the Coxeter group of `A₂`. -/
lemma a2_cases (w : (CoxeterMatrix.A 2).Group) :
    w = 1 ∨ w = csA2.simple 0 ∨ w = csA2.simple 1 ∨ w = csA2.simple 0 * csA2.simple 1 ∨
      w = csA2.simple 1 * csA2.simple 0 ∨ w = csA2.simple 0 * csA2.simple 1 * csA2.simple 0 := by
  induction w using csA2.simple_induction_left with
  | one => exact Or.inl rfl
  | mul_simple_left w i ih =>
    have h00 := csA2.simple_mul_simple_self 0
    have h11 := csA2.simple_mul_simple_self 1
    fin_cases i
    · rcases ih with rfl | rfl | rfl | rfl | rfl | rfl
      · right; left; exact mul_one _
      · left; exact h00
      · right; right; right; left; rfl
      · right; right; left
        exact csA2.simple_mul_simple_cancel_left 0
      · right; right; right; right; right
        exact (mul_assoc _ _ _).symm
      · right; right; right; right; left
        show csA2.simple 0 * (csA2.simple 0 * csA2.simple 1 * csA2.simple 0) = _
        rw [mul_assoc, csA2.simple_mul_simple_cancel_left]
    · rcases ih with rfl | rfl | rfl | rfl | rfl | rfl
      · right; right; left; exact mul_one _
      · right; right; right; right; left; rfl
      · left; exact h11
      · right; right; right; right; right
        show csA2.simple 1 * (csA2.simple 0 * csA2.simple 1) = _
        rw [a2_braid, mul_assoc]
      · right; left
        exact csA2.simple_mul_simple_cancel_left 1
      · right; right; right; left
        show csA2.simple 1 * (csA2.simple 0 * csA2.simple 1 * csA2.simple 0) = _
        rw [a2_braid, mul_assoc, csA2.simple_mul_simple_cancel_left]

/-- The simple reflections of `A₂` on the basis of coroots: `s_i e_i = -e_i` and
`s_i e_j = e_j + e_i` for `j ≠ i`. -/
theorem a2Geom_simple_single (i j : Fin 2) :
    a2Geom.representation csA2 (csA2.simple i) (Finsupp.single j 1) =
      if i = j then -Finsupp.single j 1 else Finsupp.single j 1 + Finsupp.single i 1 := by
  have h := a2Geom_root_coroot j i
  rw [a2Geom_coroot] at h
  rw [representation_simple, preReflection_apply, h, a2Geom_coroot]
  fin_cases i <;> fin_cases j <;> simp [two_smul]

/-- The geometric realization of `A₂` is faithful: the six elements of the group act by six
different maps on the plane spanned by the two coroots. -/
theorem isFaithful_a2Geom : a2Geom.IsFaithful csA2 := by
  rw [Sanity.isFaithful_iff_eq_one]
  intro w hw
  have e01 : (Finsupp.single (0 : Fin 2) (1 : ℝ)) ≠ Finsupp.single 1 1 := fun h ↦ by
    have := congrArg (fun f ↦ f 0) h
    simp at this
  rcases a2_cases w with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exfalso
    have h := LinearMap.congr_fun hw (Finsupp.single 0 1)
    rw [a2Geom_simple_single, if_pos rfl, Module.End.one_apply] at h
    have := congrArg (fun f ↦ f 0) h
    simp at this
    linarith
  · exfalso
    have h := LinearMap.congr_fun hw (Finsupp.single 1 1)
    rw [a2Geom_simple_single, if_pos rfl, Module.End.one_apply] at h
    have := congrArg (fun f ↦ f 1) h
    simp at this
    linarith
  · exfalso
    have h := LinearMap.congr_fun hw (Finsupp.single 0 1)
    rw [a2Geom_st_apply, Module.End.one_apply] at h
    exact e01 h.symm
  · exfalso
    have h := LinearMap.congr_fun hw (Finsupp.single 1 1)
    rw [map_mul, Module.End.mul_apply, a2Geom_simple_single, if_neg (by decide), map_add,
      a2Geom_simple_single, a2Geom_simple_single, if_pos rfl, if_neg (by decide),
      Module.End.one_apply] at h
    refine e01 ?_
    rw [← h]
    abel
  · exfalso
    have h := LinearMap.congr_fun hw (Finsupp.single 0 1)
    rw [map_mul, Module.End.mul_apply, a2Geom_simple_single, if_pos rfl, map_neg,
      a2Geom_st_apply, Module.End.one_apply] at h
    have := congrArg (fun f ↦ f 0) h
    simp at this

end CoxeterRealizationRouteModels
