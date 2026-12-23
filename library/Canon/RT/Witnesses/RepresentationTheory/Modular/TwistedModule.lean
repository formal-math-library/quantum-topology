import Canon.RepresentationTheory.Modular.TwistedModule
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic

noncomputable section

open Polynomial

namespace RT.Witnesses.RepresentationTheory.Modular.TwistedModule

variable (p : ℕ) [Fact p.Prime]

/-- The polynomial `H^p - H` cutting out `Dist(T₁)` for a rank-one torus. -/
abbrev distPoly : (ZMod p)[X] := X ^ p - X

/-- `Dist(T₁) = 𝔽_p[H]/(H^p - H)`, the `U⁰` of AJS Case 1 for `SL₂`. -/
abbrev Dist : Type := AdjoinRoot (distPoly p)

/-- The generator `H` of `Dist(T₁)`. -/
abbrev H : Dist p := AdjoinRoot.root (distPoly p)

instance : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩

theorem distPoly_natDegree : (distPoly p).natDegree = p := by
  have h1 : (X : (ZMod p)[X]).natDegree < (X ^ p : (ZMod p)[X]).natDegree := by
    rw [natDegree_X, natDegree_X_pow]; exact (Fact.out : p.Prime).one_lt
  rw [distPoly, natDegree_sub_eq_left_of_natDegree_lt h1, natDegree_X_pow]

instance : Nontrivial (Dist p) :=
  AdjoinRoot.nontrivial _ (by
    rw [degree_eq_natDegree, distPoly_natDegree]
    · exact_mod_cast (Fact.out : p.Prime).ne_zero
    · intro h
      have := congrArg natDegree h
      rw [distPoly_natDegree, natDegree_zero] at this
      exact (Fact.out : p.Prime).ne_zero this)

instance : CharP (Dist p) p :=
  charP_of_injective_algebraMap (algebraMap (ZMod p) (Dist p)).injective p

theorem H_pow : H p ^ p = H p := by
  have h := AdjoinRoot.eval₂_root (distPoly p)
  simp only [distPoly, eval₂_sub, eval₂_X_pow, eval₂_X] at h
  exact sub_eq_zero.1 h

/-- `x ↦ x^p - x` vanishes on `x` iff `x` is a root of `H^p - H`. -/
theorem eval₂_distPoly {T : Type*} [CommRing T] [Algebra (ZMod p) T] (x : T) :
    (distPoly p).eval₂ (Algebra.ofId (ZMod p) T) x = x ^ p - x := by
  simp [distPoly]

/-- `μ̃ : H ↦ H + μ`, the automorphism of `U⁰` of AJS 2.1(D) for the weight `μ ∈ ℤ`. -/
def tilde (μ : ℤ) : Dist p →ₐ[ZMod p] Dist p :=
  AdjoinRoot.liftAlgHom (distPoly p) (Algebra.ofId _ _)
    (H p + algebraMap (ZMod p) _ (μ : ZMod p)) (by
      rw [eval₂_distPoly, add_pow_char, H_pow, ← map_pow, ZMod.pow_card]
      abel)

theorem tilde_H (μ : ℤ) : tilde p μ (H p) = H p + algebraMap (ZMod p) _ (μ : ZMod p) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The augmentation `π : U⁰ → k`, `H ↦ 0`. -/
def aug : Dist p →ₐ[ZMod p] ZMod p :=
  AdjoinRoot.liftAlgHom (distPoly p) (Algebra.ofId _ _) 0 (by
    rw [eval₂_distPoly, zero_pow (Fact.out : p.Prime).ne_zero, sub_zero])

/-- The `X`-grading of `U = U⁰`: everything in degree `0`. -/
def grading (ν : ℤ) : Submodule (ZMod p) (Dist p) := if ν = 0 then ⊤ else ⊥

theorem eq_zero_of_mem_grading {ν : ℤ} (hν : ν ≠ 0) {u : Dist p} (hu : u ∈ grading p ν) :
    (AlgHom.id (ZMod p) (Dist p)) u = 0 := by
  simpa [grading, hν] using hu

/-- The one-dimensional module `k^μ` (`A^μ` of AJS §2.11, `A = k = 𝔽_p`) in `C''_k`. -/
def kMu (μ : ℤ) : WeightModuleCat.{0} (grading p) (AlgHom.id (ZMod p) (Dist p)) (tilde p)
    (aug p) :=
  WeightModuleCat.oneDim (AlgHom.id _ _) (fun _ hν _ hu => eq_zero_of_mem_grading p hν hu)
    (fun _ => rfl) μ

/-- Multiplication by `a ∈ A` is an endomorphism of any object of `C_A`. -/
def smulHom {k B U₀ X A : Type*} [CommRing k] [Ring B] [Algebra k B] [Ring U₀] [Algebra k U₀]
    [CommRing A] [Algebra k A] [AddCommGroup X] [DecidableEq X] {𝒜 : X → Submodule k B}
    {j : U₀ →ₐ[k] B} {τ : X → U₀ →ₐ[k] U₀} {π : U₀ →ₐ[k] A} (M : WeightModuleCat 𝒜 j τ π)
    (a : A) : WeightModuleCat.Hom M M where
  hom :=
    { toFun := fun m => a • m
      map_add' := smul_add a
      map_smul' := fun b m => (smul_comm b a m).symm }
  map_smul_A c m := smul_comm a c m
  map_grading _ _ hm := Submodule.smul_mem _ a hm

/-- The reflection `s : H ↦ -H` of `U⁰ = Dist(T₁)` (the Weyl group of `SL₂` acting on `T`). -/
def reflHom : Dist p →ₐ[ZMod p] Dist p :=
  AdjoinRoot.liftAlgHom (distPoly p) (Algebra.ofId _ _) (-H p) (by
    rw [eval₂_distPoly, neg_pow, neg_one_pow_char, H_pow]
    ring)

theorem reflHom_H : reflHom p (H p) = -H p := AdjoinRoot.liftAlgHom_root _ _ _ _

theorem reflHom_comp : (reflHom p).comp (reflHom p) = AlgHom.id _ _ :=
  AdjoinRoot.algHom_ext (by simp [reflHom_H])

/-- `T_s = θ_s : H ↦ -H` as an automorphism of `U⁰`. -/
def refl : Dist p ≃ₐ[ZMod p] Dist p :=
  AlgEquiv.ofAlgHom (reflHom p) (reflHom p) (reflHom_comp p) (reflHom_comp p)

theorem refl_apply (x : Dist p) : refl p x = reflHom p x := rfl

theorem refl_symm_apply (x : Dist p) : (refl p).symm x = reflHom p x := rfl

theorem conj_tilde (μ : ℤ) :
    (reflHom p).comp ((tilde p μ).comp (reflHom p)) = tilde p (-μ) :=
  AdjoinRoot.algHom_ext (by simp [reflHom_H, tilde_H]; ring)

/-- The twist datum of the simple reflection `s` of `SL₂` on `C''_k`: `T_s = θ_s : H ↦ -H`,
`φ = -1` on `X = ℤ`. -/
def reflDatum :
    WeightModuleCat.TwistDatum (grading p) (AlgHom.id (ZMod p) (Dist p)) (tilde p) where
  T := refl p
  φ := AddEquiv.neg ℤ
  θ := refl p
  map_grading ν := by
    by_cases hν : ν = 0
    · subst hν
      simp only [grading, AddEquiv.neg_apply, neg_zero, if_true, Submodule.map_top]
      exact LinearMap.range_eq_top.2 (refl p).surjective
    · simp [grading, hν]
  map_j _ := rfl
  conj_τ μ s := by
    rw [refl_apply, refl_symm_apply, AddEquiv.neg_apply, ← conj_tilde p μ]
    rfl

/-- A genuine object of `C_A`: `k^1` for `Dist(T₁) ⊂ Dist(SL₂)` over `k = A = 𝔽₃`, the
one-dimensional module of weight `1` on which `H` acts by `1` (AJS §2.11, Case 1 of §2.4). -/
def weightModule : WeightModuleCat.{0} (grading 3) (AlgHom.id (ZMod 3) (Dist 3)) (tilde 3)
    (aug 3) :=
  kMu 3 1

/-- A genuine morphism of `C_A`: multiplication by `-1` on `k^1` (AJS §2.3, Case 1). -/
def weightModuleHom : WeightModuleCat.Hom weightModule weightModule :=
  smulHom weightModule (-1)

/-- A genuine twist datum (AJS §4.4): the simple reflection `s` of `SL₂` over `𝔽₃`,
`T_s(H) = -H`, `s μ = -μ`. -/
def twistDatum : WeightModuleCat.TwistDatum (grading 3) (AlgHom.id (ZMod 3) (Dist 3))
    (tilde 3) :=
  reflDatum 3

/-- Evaluation `H ↦ 1`, a second character of `U⁰` (used to separate `H` from `-H`). -/
def evalOne : Dist p →ₐ[ZMod p] ZMod p :=
  AdjoinRoot.liftAlgHom (distPoly p) (Algebra.ofId _ _) 1 (by
    rw [eval₂_distPoly, one_pow, sub_self])

/-- Non-degeneracy of `twistDatum`: `T_s` is not the identity of `U⁰`. -/
theorem twistDatum_T_ne_refl : twistDatum.T ≠ AlgEquiv.refl := by
  intro h
  have h1 := congrArg (evalOne 3) (congrArg (fun e : Dist 3 ≃ₐ[ZMod 3] Dist 3 => e (H 3)) h)
  have h2 : evalOne 3 (H 3) = 1 := AdjoinRoot.liftAlgHom_root _ _ _ _
  simp only [twistDatum, reflDatum, refl_apply, reflHom_H, AlgEquiv.coe_refl, id, map_neg,
    h2] at h1
  exact absurd h1 (by decide)

/-- Non-degeneracy of `weightModuleHom`: it sends `1` to `-1 ≠ 1`, so it is neither `id` nor `0`. -/
theorem weightModuleHom_one :
    weightModuleHom.hom (show weightModule.carrier from (1 : ZMod 3)) = (-1 : ZMod 3) :=
  show (-1 : ZMod 3) * 1 = -1 from mul_one _

/-- Non-degeneracy of `weightModule`: its weight-`1` space is all of `k = 𝔽₃`. -/
theorem weightModule_grading_one : weightModule.grading 1 = ⊤ :=
  show (if (1 : ℤ) = 1 then ⊤ else ⊥ : Submodule (ZMod 3) (ZMod 3)) = ⊤ from if_pos rfl

end RT.Witnesses.RepresentationTheory.Modular.TwistedModule
