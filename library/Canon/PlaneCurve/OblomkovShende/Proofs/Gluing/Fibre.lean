/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ComplexFamily
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.PiecewiseRational
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Evaluation.Blocks
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.TypeCuts
import Canon.PlaneCurve.OblomkovShende.Proofs.Gluing.ModuleType

/-!
# The covectors over one frame

Over a frame `(a, η)` the glued ideals of order `t` are given by the covectors `θ` with
`θ ∘ a ^ t = η`.  Those with one Jordan type of `(c, h) ↦ (a c, θ c e₀ + T h)` form a constructible
set of coordinates; the types weighted by the Euler characteristics of these sets make a function
of the pair that is invariant under conjugation.

## Main definitions

* `SkeinStructure.PlaneCurve.Gluing.covectorOfCoord`: the covector with given coordinates.
* `SkeinStructure.PlaneCurve.Gluing.covectorStratum`: the covectors of one type.
* `SkeinStructure.PlaneCurve.Gluing.fibreValue`: the weighted sum of the types.

## Main results

* `SkeinStructure.PlaneCurve.Gluing.isConstructible_covectorStratum`.
* `SkeinStructure.PlaneCurve.Gluing.nilFibreValue_conj`.
-/

open Set Module
open SkeinStructure.Constructible
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve.Gluing

variable {n : ℕ}

/-- The covector with the complex coordinates of `z`. -/
def covectorOfCoord (z : Fin n × Bool → ℝ) : Dual ℂ (Fin n → ℂ) :=
  Fintype.linearCombination ℂ (complexCoord z)

/-- The coordinates of a covector. -/
def coordOfCovector (θ : Dual ℂ (Fin n → ℂ)) : Fin n × Bool → ℝ :=
  realCoord fun k => θ (Pi.single k 1)

/-- The covector with coordinates `z` on a vector. -/
theorem covectorOfCoord_apply (z : Fin n × Bool → ℝ) (c : Fin n → ℂ) :
    covectorOfCoord z c = ∑ k, c k * complexCoord z k := by
  simp [covectorOfCoord, Fintype.linearCombination_apply]

/-- A covector has its own coordinates. -/
theorem covectorOfCoord_coordOfCovector (θ : Dual ℂ (Fin n → ℂ)) :
    covectorOfCoord (coordOfCovector θ) = θ := LinearMap.ext fun c => by
  rw [covectorOfCoord_apply, coordOfCovector, complexCoord_realCoord]
  conv_rhs => rw [pi_eq_sum_univ' c, map_sum]
  simp

/-- The coordinates of the covector of `z` are `z`. -/
theorem coordOfCovector_covectorOfCoord (z : Fin n × Bool → ℝ) :
    coordOfCovector (covectorOfCoord z) = z := by
  refine (congrArg realCoord (funext fun k => ?_)).trans (realCoord_complexCoord z)
  simp [covectorOfCoord_apply, Pi.single_apply]

/-- The covectors restricting to `η` with the given type of the extension, in coordinates. -/
def covectorStratum (a : End ℂ (Fin n → ℂ)) (η : Dual ℂ (Fin n → ℂ)) (N t : ℕ)
    (x : MvPolynomial ℕ ℤ) : Set (Fin n × Bool → ℝ) :=
  {z | covectorOfCoord z ∘ₗ (a ^ t) = η ∧
    blockProd (fun k => complete ℤ k) (extensionOp a (covectorOfCoord z) N) = x}

/-- The extension operator is nilpotent with the pair. -/
theorem extensionOp_pow_eq_zero {a : End ℂ (Fin n → ℂ)} (ha : a ^ n = 0)
    (θ : Dual ℂ (Fin n → ℂ)) (N : ℕ) : extensionOp a θ N ^ (N + n) = 0 := by
  have hfst : ∀ j v, ((extensionOp a θ N ^ j) v).1 = (a ^ j) v.1 := fun j v => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, ← ih]
      rfl
  have hsnd : ∀ j v, v.1 = 0 → ∀ s : Fin N, (s : ℕ) < j →
      ((extensionOp a θ N ^ j) v).2 s = 0 := by
    intro j
    induction j with
    | zero => intro v _ s hs; omega
    | succ j ih =>
      intro v hv s hs
      have h1 : ((extensionOp a θ N ^ j) v).1 = 0 := by rw [hfst, hv, map_zero]
      have h2 := ih v hv
      rw [pow_succ', End.mul_apply]
      generalize (extensionOp a θ N ^ j) v = w at h1 h2 ⊢
      simp only [extensionOp, LinearMap.prod_apply, Function.prod_apply, LinearMap.pi_apply]
      split
      · exact h2 _ (show (s : ℕ) - 1 < j by omega)
      · rw [LinearMap.comp_apply, LinearMap.fst_apply, h1, map_zero]
  refine LinearMap.ext fun v => ?_
  rw [pow_add, End.mul_apply, LinearMap.zero_apply]
  have h0 : ((extensionOp a θ N ^ n) v).1 = 0 := by rw [hfst, ha, LinearMap.zero_apply]
  exact Prod.ext (by rw [hfst, h0, map_zero]; rfl) (funext fun s => hsnd N _ h0 s s.isLt)

/-- The type of an extension is one of the types of dimension `n + N`. -/
theorem blockProd_extensionOp_mem (a : End ℂ (Fin n → ℂ)) (θ : Dual ℂ (Fin n → ℂ)) (N : ℕ) :
    blockProd (fun k => complete ℤ k) (extensionOp a θ N) ∈ typeSet (n + N) := by
  let e : ((Fin n → ℂ) × (Fin N → ℂ)) ≃ₗ[ℂ] (Fin (n + N) → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by simp)
  set b : End ℂ (Fin (n + N) → ℂ) := e.conj (extensionOp a θ N) with hb
  have hst : (⊤ : Submodule ℂ (Fin (n + N) → ℂ)) ≤ (⊤ : Submodule ℂ _).comap b := le_top
  have h := (types_mem_typeSet hst).1
  rw [Fintype.card_fin, blockProd_of_linearEquiv _
    (a := extensionOp a θ N) (e ≪≫ₗ Submodule.topEquiv.symm) fun v => Subtype.ext (by
      simp [hb])] at h
  exact h

/-- The covectors of one type form a constructible set. -/
theorem isConstructible_covectorStratum {a : End ℂ (Fin n → ℂ)} (ha : a ^ n = 0)
    (η : Dual ℂ (Fin n → ℂ)) (N t : ℕ) (x : MvPolynomial ℕ ℤ) :
    IsConstructible (covectorStratum a η N t x) := by
  classical
  set univ' : Set (Fin n × Bool → ℝ) := univ
  -- the restriction equation
  have heq : IsConstructible {z : Fin n × Bool → ℝ | covectorOfCoord z ∘ₗ (a ^ t) = η} := by
    have h : ∀ i : Fin n, IsConstructible (univ' ∩
        {z | covectorOfCoord z ((a ^ t) (Pi.single i 1)) - η (Pi.single i 1) = 0}) := fun i => by
      refine IsRationalOn.isConstructible_zeros (IsRationalOn.sub ?_ (IsRationalOn.const _ _))
        isConstructible_univ
      simp only [covectorOfCoord_apply]
      exact IsRationalOn.sum _ fun k _ =>
        (IsRationalOn.const _ _).mul (isRationalOn_complexCoord _ k)
    convert IsConstructible.iInter_fintype h using 1
    ext z
    simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, mem_univ, true_and, sub_eq_zero, univ']
    exact ⟨fun e i => LinearMap.congr_fun e _,
      fun e => (Pi.basisFun ℂ (Fin n)).ext fun i => by simpa using e i⟩
  -- the ranks of the powers of the matrix, which is affine in the covector
  let b := (Pi.basisFun ℂ (Fin n)).prod (Pi.basisFun ℂ (Fin N))
  let M : Fin (N + n + 1) → (Fin n × Bool → ℝ) → Matrix _ _ ℂ := fun j z =>
    LinearMap.toMatrix b b (extensionOp a (covectorOfCoord z) N) ^ (j : ℕ)
  have hM : ∀ j i k, IsRationalOn (fun z => M j z i k) univ' := by
    have h1 : ∀ i k, IsRationalOn
        (fun z => LinearMap.toMatrix b b (extensionOp a (covectorOfCoord z) N) i k) univ' := by
      intro i k
      rcases i with i | s
      · exact IsRationalOn.const ((Pi.basisFun ℂ (Fin n)).repr (a (b k).1) i) univ' |>.congr
          fun z _ => by simp [LinearMap.toMatrix_apply, b, extensionOp]
      by_cases hs : 0 < (s : ℕ)
      · exact IsRationalOn.const ((b k).2 ⟨s - 1, by omega⟩) univ' |>.congr
          fun z _ => by simp [LinearMap.toMatrix_apply, b, extensionOp, hs]
      · have h2 : IsRationalOn (fun z => ∑ l, (b k).1 l * complexCoord z l) univ' :=
          IsRationalOn.sum _ fun l _ =>
            (IsRationalOn.const _ _).mul (isRationalOn_complexCoord _ l)
        exact h2.congr fun z _ => by
          simp [LinearMap.toMatrix_apply, b, extensionOp, hs, covectorOfCoord_apply]
    intro j
    show ∀ i k, IsRationalOn (fun z =>
      (LinearMap.toMatrix b b (extensionOp a (covectorOfCoord z) N) ^ (j : ℕ)) i k) univ'
    induction (j : ℕ) with
    | zero => intro i k; simp only [pow_zero]; exact IsRationalOn.const _ _
    | succ p ih => intro i k; simp only [pow_succ]; exact IsRationalOn.matrix_mul ih h1 i k
  -- the type depends on these ranks alone
  have hrank : ∀ z (j : Fin (N + n + 1)), (M j z).rank =
      finrank ℂ (LinearMap.range (extensionOp a (covectorOfCoord z) N ^ (j : ℕ))) := fun z j => by
    have hpow : ∀ k : ℕ, LinearMap.toMatrix b b (extensionOp a (covectorOfCoord z) N) ^ k =
        LinearMap.toMatrix b b (extensionOp a (covectorOfCoord z) N ^ k) := fun k => by
      induction k with
      | zero => simp [LinearMap.toMatrix_one]
      | succ k ih => rw [pow_succ, pow_succ, LinearMap.toMatrix_mul, ih]
    show (LinearMap.toMatrix b b (extensionOp a (covectorOfCoord z) N) ^ (j : ℕ)).rank = _
    rw [hpow, Matrix.rank_eq_finrank_range_toLin _ b b, Matrix.toLin_toMatrix]
  let Q : (Fin (N + n + 1) → ℕ) → Prop := fun r => ∃ z, (∀ j, r j = (M j z).rank) ∧
    blockProd (fun k => complete ℤ k) (extensionOp a (covectorOfCoord z) N) = x
  convert heq.inter (isConstructible_setOf_ranks isConstructible_univ M hM Q) using 1
  ext z
  refine and_congr_right fun _ => ?_
  refine ⟨fun h => ⟨mem_univ z, z, fun j => rfl, h⟩, fun ⟨_, z', hr, h'⟩ => ?_⟩
  rw [← h']
  refine blockProd_eq_of_finrank_range_eq _ ⟨_, extensionOp_pow_eq_zero ha _ N⟩
    ⟨_, extensionOp_pow_eq_zero ha _ N⟩ rfl fun j => ?_
  by_cases hj : j < N + n + 1
  · rw [← hrank z ⟨j, hj⟩, ← hrank z' ⟨j, hj⟩]
    exact hr ⟨j, hj⟩
  · have hz : ∀ w, extensionOp a (covectorOfCoord w) N ^ j = 0 := fun w =>
      pow_eq_zero_of_le (by omega) (extensionOp_pow_eq_zero ha _ N)
    rw [hz, hz]

/-- The types weighted by the Euler characteristics of their covectors. -/
def fibreValue (N t d : ℕ) (a : End ℂ (Fin d → ℂ)) (η : Dual ℂ (Fin d → ℂ)) :
    MvPolynomial ℕ ℤ :=
  ∑ x ∈ typeSet (d + N), chi (covectorStratum a η N t x) • x

open scoped Classical in
/-- The weighted sum for nilpotent pairs, zero for the others. -/
def nilFibreValue (N t d : ℕ) (a : End ℂ (Fin d → ℂ)) (η : Dual ℂ (Fin d → ℂ)) :
    MvPolynomial ℕ ℤ :=
  if a ^ d = 0 then fibreValue N t d a η else 0

/-- The weighted sum is invariant under conjugation. -/
theorem nilFibreValue_conj (N t d : ℕ) (e : (Fin d → ℂ) ≃ₗ[ℂ] Fin d → ℂ)
    (a : End ℂ (Fin d → ℂ)) (η : Dual ℂ (Fin d → ℂ)) :
    nilFibreValue N t d (e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap) (η ∘ₗ e.symm.toLinearMap) =
      nilFibreValue N t d a η := by
  set a' := e.toLinearMap ∘ₗ a ∘ₗ e.symm.toLinearMap with ha'
  have hpow : ∀ j v, (a' ^ j) (e v) = e ((a ^ j) v) := fun j v => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, ih]; simp [ha']
  have hiff : a' ^ d = 0 ↔ a ^ d = 0 :=
    ⟨fun h => LinearMap.ext fun v => e.injective (by rw [← hpow, h]; simp),
      fun h => LinearMap.ext fun v => by rw [← e.apply_symm_apply v, hpow, h]; simp⟩
  by_cases hd : a ^ d = 0
  · rw [nilFibreValue, nilFibreValue, if_pos (hiff.2 hd), if_pos hd, fibreValue, fibreValue]
    refine Finset.sum_congr rfl fun x _ => congrArg (· • x) ?_
    let f : (Fin d → ℂ) → Fin d → ℂ := fun v k => ∑ l, e (Pi.single k 1) l * v l
    let g : (Fin d → ℂ) → Fin d → ℂ := fun v k => ∑ l, e.symm (Pi.single k 1) l * v l
    have hf : ∀ z, realCoord (f (complexCoord z)) =
        coordOfCovector (covectorOfCoord z ∘ₗ e.toLinearMap) := fun z =>
      congrArg realCoord (funext fun k => by simp [f, covectorOfCoord_apply])
    have hg : ∀ z, realCoord (g (complexCoord z)) =
        coordOfCovector (covectorOfCoord z ∘ₗ e.symm.toLinearMap) := fun z =>
      congrArg realCoord (funext fun k => by simp [g, covectorOfCoord_apply])
    have hval : ∀ θ : Dual ℂ (Fin d → ℂ), blockProd (fun k => complete ℤ k) (extensionOp a' θ N) =
        blockProd (fun k => complete ℤ k) (extensionOp a (θ ∘ₗ e.toLinearMap) N) := fun θ =>
      blockProd_of_linearEquiv _ (e.prodCongr (LinearEquiv.refl ℂ (Fin N → ℂ))) fun v => by
        refine Prod.ext (by simp [extensionOp, ha']) (funext fun s => ?_)
        by_cases hs : 0 < (s : ℕ) <;> simp [extensionOp, hs]
    refine chi_eq_of_rational_bijOn (f := f) (g := g)
      (isConstructible_covectorStratum (hiff.2 hd) _ N t x)
      (isConstructible_covectorStratum hd η N t x) (fun k => ?_) (fun k => ?_)
      (fun z hz => ?_) (fun z hz => ?_) (fun z _ => ?_) fun z _ => ?_
    · exact IsRationalOn.sum _ fun l _ =>
        (IsRationalOn.const _ _).mul (isRationalOn_complexCoord _ l)
    · exact IsRationalOn.sum _ fun l _ =>
        (IsRationalOn.const _ _).mul (isRationalOn_complexCoord _ l)
    · rw [hf, covectorStratum, mem_ofPred_eq, covectorOfCoord_coordOfCovector, ← hval]
      refine ⟨LinearMap.ext fun v => ?_, hz.2⟩
      simpa [hpow] using LinearMap.congr_fun hz.1 (e v)
    · rw [hg, covectorStratum, mem_ofPred_eq, covectorOfCoord_coordOfCovector, hval]
      refine ⟨LinearMap.ext fun v => ?_, ?_⟩
      · have hv := LinearMap.congr_fun hz.1 (e.symm v)
        have he := hpow t (e.symm v)
        rw [e.apply_symm_apply] at he
        simpa [he] using hv
      · rw [← hz.2]
        congr 2
        ext v
        simp
    · refine (complexCoord_realCoord (g (f (complexCoord z)))).symm.trans ?_
      rw [← complexCoord_realCoord (f (complexCoord z)), hg, hf, covectorOfCoord_coordOfCovector]
      refine (congrArg complexCoord ?_).trans rfl
      rw [LinearMap.comp_assoc, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self]
      exact coordOfCovector_covectorOfCoord z
    · refine (complexCoord_realCoord (f (g (complexCoord z)))).symm.trans ?_
      rw [← complexCoord_realCoord (g (complexCoord z)), hf, hg, covectorOfCoord_coordOfCovector]
      refine (congrArg complexCoord ?_).trans rfl
      rw [LinearMap.comp_assoc, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm]
      exact coordOfCovector_covectorOfCoord z
  · rw [nilFibreValue, nilFibreValue, if_neg (hiff.not.2 hd), if_neg hd]

end SkeinStructure.PlaneCurve.Gluing

end
