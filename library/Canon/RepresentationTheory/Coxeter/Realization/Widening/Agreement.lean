import Canon.RepresentationTheory.Coxeter.Realization
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module


namespace CoxeterMatrix.Realization

open Module

theorem twoColorQuantum_printed {k : Type*} [CommRing k] (x y : k) :
    twoColorQuantum x y 0 = (0, 0) ∧ twoColorQuantum x y 1 = (1, 1) ∧
      twoColorQuantum x y 2 = (x, y) ∧
      ∀ n : ℕ, x * (twoColorQuantum x y (n + 1)).2 =
          (twoColorQuantum x y (n + 2)).1 + (twoColorQuantum x y n).1 ∧
        y * (twoColorQuantum x y (n + 1)).1 =
          (twoColorQuantum x y (n + 2)).2 + (twoColorQuantum x y n).2 := by
  refine ⟨rfl, rfl, ?_, fun n ↦ ?_⟩
  · simp [twoColorQuantum]
  · simp only [twoColorQuantum]
    constructor <;> ring

theorem twoColorQuantum_map {k k' : Type*} [CommRing k] [CommRing k'] (f : k →+* k')
    (x y : k) (n : ℕ) :
    twoColorQuantum (f x) (f y) n = Prod.map f f (twoColorQuantum x y n) := by
  have key : ∀ n : ℕ, twoColorQuantum (f x) (f y) n = Prod.map f f (twoColorQuantum x y n) ∧
      twoColorQuantum (f x) (f y) (n + 1) = Prod.map f f (twoColorQuantum x y (n + 1)) := by
    intro n
    induction n with
    | zero => exact ⟨by simp [twoColorQuantum], by simp [twoColorQuantum]⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show twoColorQuantum (f x) (f y) (n + 2) = Prod.map f f (twoColorQuantum x y (n + 2))
      simp only [twoColorQuantum, ih.1, ih.2, Prod.map_fst, Prod.map_snd, Prod.map_apply,
        map_sub, map_mul]
  exact (key n).1

theorem twoColorQuantum_eq_map_polynomial {k : Type*} [CommRing k]
    (φ : MvPolynomial (Fin 2) ℤ →+* k) (x y : k) (hx : φ (MvPolynomial.X 0) = x)
    (hy : φ (MvPolynomial.X 1) = y) (n : ℕ) :
    twoColorQuantum x y n =
      Prod.map φ φ (twoColorQuantum (MvPolynomial.X 0) (MvPolynomial.X 1) n) := by
  rw [← twoColorQuantum_map, hx, hy]

theorem twoColorQuantum_neg {k : Type*} [CommRing k] (x y : k) (n : ℕ) :
    twoColorQuantum (-x) (-y) n = (-1 : k) ^ (n + 1) • twoColorQuantum x y n := by
  have key : ∀ n : ℕ,
      twoColorQuantum (-x) (-y) n = (-1 : k) ^ (n + 1) • twoColorQuantum x y n ∧
      twoColorQuantum (-x) (-y) (n + 1) = (-1 : k) ^ (n + 2) • twoColorQuantum x y (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by simp [twoColorQuantum], by simp [twoColorQuantum]⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      show twoColorQuantum (-x) (-y) (n + 2) = (-1 : k) ^ (n + 3) • twoColorQuantum x y (n + 2)
      simp only [twoColorQuantum, ih.1, ih.2, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk,
        smul_eq_mul]
      ext <;> simp only [pow_succ] <;> ring
  exact (key n).1

theorem twoColorQuantum_neg_eq_zero_iff {k : Type*} [CommRing k] (x y : k) (n : ℕ) :
    twoColorQuantum (-x) (-y) n = (0, 0) ↔ twoColorQuantum x y n = (0, 0) := by
  rw [twoColorQuantum_neg]
  have hu : (-1 : k) ^ (n + 1) * (-1) ^ (n + 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  constructor
  · intro h
    calc twoColorQuantum x y n
        = ((-1 : k) ^ (n + 1) * (-1) ^ (n + 1)) • twoColorQuantum x y n := by rw [hu, one_smul]
      _ = (0, 0) := by rw [mul_smul, h, Prod.smul_mk, smul_zero]
  · intro h
    rw [h, Prod.smul_mk, smul_zero]

theorem twoColorQuantum_root_coroot_eq_zero {B : Type*} {M : CoxeterMatrix B} {k h : Type*}
    [CommRing k] [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h]
    (P : M.Realization k h) (s t : B) (hst : s ≠ t) (hm : M s t ≠ 0) :
    twoColorQuantum (P.root t (P.coroot s)) (P.root s (P.coroot t)) (M s t) = (0, 0) :=
  (twoColorQuantum_neg_eq_zero_iff _ _ _).1 (P.twoColorQuantum_eq_zero s t hst hm)

theorem isLiftable_iff_exists_representation {B : Type*} {M : CoxeterMatrix B} {k h W : Type*}
    [CommRing k] [AddCommGroup h] [Module k h] [Group W] (cs : CoxeterSystem M W) (c : B → h)
    (r : B → Dual k h) :
    M.IsLiftable (fun s ↦ preReflection (c s) (r s)) ↔
      ∃ ρ : Representation k W h, ∀ s, ρ (cs.simple s) = preReflection (c s) (r s) := by
  constructor
  · intro hL
    exact ⟨cs.lift ⟨_, hL⟩, fun s ↦ cs.lift_apply_simple hL s⟩
  · rintro ⟨ρ, hρ⟩ i i'
    show (preReflection (c i) (r i) * preReflection (c i') (r i')) ^ M i i' = 1
    rw [← hρ i, ← hρ i', ← map_mul, ← map_pow, cs.simple_mul_simple_pow, map_one]

theorem root_ne_zero_and_ker_root_eq {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [Field k]
    [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
    {W : Type*} [Group W] (cs : CoxeterSystem M W) (h2 : (2 : k) ≠ 0) (s : B) :
    P.root s ≠ 0 ∧
      (LinearMap.ker (P.root s) : Set h) = {v | P.representation cs (cs.simple s) v = v} := by
  have hc : P.coroot s ≠ 0 := fun hc ↦ h2 (by rw [← P.root_coroot s, hc, map_zero])
  refine ⟨fun h0 ↦ h2 (by rw [← P.root_coroot s, h0, LinearMap.zero_apply]), ?_⟩
  ext v
  simp only [SetLike.mem_coe, LinearMap.mem_ker, Set.mem_ofPred_eq, representation_simple,
    preReflection_apply, sub_eq_self, smul_eq_zero, hc, or_false]

theorem existsUnique_coroot_of_ker_eq {k h : Type*} [Field k] [AddCommGroup h] [Module k h]
    (σ : Module.End k h) (hσ : σ * σ = 1) (α : Dual k h) (hα : α ≠ 0)
    (hker : (LinearMap.ker α : Set h) = {v | σ v = v}) :
    ∃! c : h, α c = 2 ∧ σ = preReflection c α := by
  obtain ⟨v0, hv0⟩ := DFunLike.ne_iff.1 hα
  rw [LinearMap.zero_apply] at hv0
  set c : h := (α v0)⁻¹ • (v0 - σ v0) with hcdef
  have hform : ∀ v, σ v = v - α v • c := by
    intro v
    have hmem : v - (α v / α v0) • v0 ∈ (LinearMap.ker α : Set h) := by
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
      rw [div_mul_cancel₀ _ hv0, sub_self]
    rw [hker] at hmem
    have hw : σ (v - (α v / α v0) • v0) = v - (α v / α v0) • v0 := hmem
    rw [map_sub, map_smul] at hw
    have hσv : σ v = v - (α v / α v0) • v0 + (α v / α v0) • σ v0 := by
      rw [← hw]
      abel
    rw [hσv, hcdef, smul_smul, smul_sub, div_eq_mul_inv]
    abel
  have hc0 : c ≠ 0 := by
    intro hc
    apply hα
    ext v
    have hv : v ∈ (LinearMap.ker α : Set h) := by
      rw [hker]
      show σ v = v
      rw [hform v, hc, smul_zero, sub_zero]
    simpa using hv
  have hαc : α c = 2 := by
    have hσσ := LinearMap.congr_fun hσ v0
    rw [Module.End.mul_apply, Module.End.one_apply, hform (σ v0), hform v0] at hσσ
    simp only [map_sub, map_smul, smul_eq_mul] at hσσ
    have hz : (α v0 * (2 - α c)) • c = 0 := by
      rw [← sub_eq_zero] at hσσ
      rw [← neg_eq_zero, ← hσσ]
      module
    have h1 : α v0 * (2 - α c) = 0 := (smul_eq_zero.1 hz).resolve_right hc0
    exact (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hv0)).symm
  refine ⟨c, ⟨hαc, LinearMap.ext fun v ↦ by rw [preReflection_apply]; exact hform v⟩, ?_⟩
  rintro c' ⟨-, hc'⟩
  have h1 := LinearMap.congr_fun hc' v0
  rw [preReflection_apply, hform v0] at h1
  exact (smul_right_injective h hv0 (sub_right_injective h1)).symm

theorem eq_of_root_eq_of_representation_eq {B : Type*} {M : CoxeterMatrix B} {k h : Type*}
    [Field k] [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h]
    {W : Type*} [Group W] (cs : CoxeterSystem M W) (P Q : M.Realization k h)
    (hroot : P.root = Q.root) (hne : ∀ s, P.root s ≠ 0)
    (hrep : P.representation cs = Q.representation cs) : P = Q := by
  have hc : P.coroot = Q.coroot := by
    funext s
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (hne s)
    rw [LinearMap.zero_apply, hroot] at hv
    have h1 := LinearMap.congr_fun (congrArg (fun ρ ↦ ρ (cs.simple s)) hrep) v
    simp only [representation_simple, preReflection_apply, hroot] at h1
    exact smul_right_injective h hv (sub_right_injective h1)
  cases P
  cases Q
  dsimp only at hroot hc
  subst hroot hc
  rfl

theorem existsUnique_realization_iff {B : Type*} {M : CoxeterMatrix B} {k h : Type*}
    [Field k] [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h]
    {W : Type*} [Group W] (cs : CoxeterSystem M W) (ρ : Representation k W h)
    (α : B → Dual k h) (hα : ∀ s, α s ≠ 0)
    (hker : ∀ s, (LinearMap.ker (α s) : Set h) = {v | ρ (cs.simple s) v = v}) :
    (∃! P : M.Realization k h, P.root = α ∧ P.representation cs = ρ) ↔
      ∀ c : B → h, (∀ s, α s (c s) = 2 ∧ ρ (cs.simple s) = preReflection (c s) (α s)) →
        ∀ s t, s ≠ t → M s t ≠ 0 →
          twoColorQuantum (-α t (c s)) (-α s (c t)) (M s t) = (0, 0) := by
  have hex : ∀ s, ∃! c : h, α s c = 2 ∧ ρ (cs.simple s) = preReflection c (α s) := by
    intro s
    refine existsUnique_coroot_of_ker_eq _ ?_ _ (hα s) (hker s)
    rw [← map_mul, cs.simple_mul_simple_self, map_one]
  constructor
  · rintro ⟨P, ⟨hr, hρ⟩, -⟩ c hc s t hst hm
    have hcP : c = P.coroot := by
      funext s
      refine (hex s).unique (hc s) ⟨?_, ?_⟩
      · rw [← hr]
        exact P.root_coroot s
      · rw [← hρ, representation_simple, hr]
    rw [hcP, ← hr]
    exact P.twoColorQuantum_eq_zero s t hst hm
  · intro h33
    choose c hc using fun s ↦ (hex s).exists
    have hL : M.IsLiftable fun s ↦ preReflection (c s) (α s) :=
      (isLiftable_iff_exists_representation cs c α).2 ⟨ρ, fun s ↦ (hc s).2⟩
    let P : M.Realization k h := ⟨c, α, fun s ↦ (hc s).1, hL, h33 c hc⟩
    have hP : P.representation cs = ρ := by
      refine cs.ext_simple fun s ↦ ?_
      rw [representation_simple]
      exact (hc s).2.symm
    refine ⟨P, ⟨rfl, hP⟩, ?_⟩
    rintro Q ⟨hQr, hQρ⟩
    exact eq_of_root_eq_of_representation_eq cs Q P hQr (fun s ↦ hQr ▸ hα s) (hQρ.trans hP.symm)

end CoxeterMatrix.Realization
