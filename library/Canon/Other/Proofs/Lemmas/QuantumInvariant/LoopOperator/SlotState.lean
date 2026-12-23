import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Operators on slots and the product state

Matrices on labellings of sites by two letters: the operator of one slot, and, on the product with
a space of constants `κ`, the isometry that appends a product of unit vectors. Compressing by
this isometry takes an operator of one site out as its expectation, past anything that commutes
with the operators of that site.
-/

noncomputable section

open Matrix Finset
open scoped Kronecker ComplexConjugate

namespace Canon.LoopOperator

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The operator `E` at the slot `s`. -/
def slotMap (R : Type*) [CommRing R] (s : σ) (E : Matrix Bool Bool R) :
    Matrix (σ → Bool) (σ → Bool) R :=
  Matrix.of fun f g => if Function.update f s (g s) = g then E (f s) (g s) else 0

omit [Fintype σ] in
/-- A labelling that agrees with another off a slot is its update there. -/
theorem update_eq_iff {f g : σ → Bool} {s : σ} :
    Function.update f s (g s) = g ↔ ∀ r, r ≠ s → f r = g r := by
  rw [Function.update_eq_iff]; simp

/-- The sum over labellings of a function supported on the updates of `f` at a slot. -/
theorem sum_ite_update {R : Type*} [AddCommMonoid R] (f : σ → Bool) (s : σ)
    (F : (σ → Bool) → R) :
    ∑ g, (if Function.update f s (g s) = g then F g else 0) =
      ∑ b, F (Function.update f s b) := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_nbij' (fun b => Function.update f s b) (fun g => g s) ?_ ?_ ?_ ?_ ?_).symm <;>
    simp +contextual

/-- A product starting with a slot operator. -/
theorem slotMap_mul_apply {R : Type*} [CommRing R] (s : σ) (E : Matrix Bool Bool R)
    (M : Matrix (σ → Bool) (σ → Bool) R) (f g : σ → Bool) :
    (slotMap R s E * M) f g = ∑ b, E (f s) b * M (Function.update f s b) g := by
  simp only [Matrix.mul_apply, slotMap, Matrix.of_apply, ite_mul, zero_mul]
  rw [sum_ite_update]
  simp

/-- Slot operators of one slot multiply as the matrices do. -/
theorem slotMap_mul {R : Type*} [CommRing R] (s : σ) (E E' : Matrix Bool Bool R) :
    slotMap R s (E * E') = slotMap R s E * slotMap R s E' := by
  ext f g
  rw [slotMap_mul_apply]
  by_cases h : Function.update f s (g s) = g
  · simp [slotMap, h, Matrix.mul_apply]
  · simp [slotMap, h]

/-- Slot operators of different slots commute. -/
theorem commute_slotMap {R : Type*} [CommRing R] {s t : σ} (h : s ≠ t) (E E' : Matrix Bool Bool R) :
    Commute (slotMap R s E) (slotMap R t E') := by
  ext f g
  rw [slotMap_mul_apply, slotMap_mul_apply]
  simp only [slotMap, Matrix.of_apply, Function.update_of_ne h, Function.update_of_ne h.symm]
  by_cases hr : ∀ r, r ≠ s → r ≠ t → f r = g r
  · rw [Finset.sum_eq_single (g s), Finset.sum_eq_single (g t), if_pos, if_pos, mul_comm]
    · exact update_eq_iff.2 fun r hs => by
        by_cases ht : r = t
        · subst ht; simp
        · simp [Function.update_of_ne ht, hr r hs ht]
    · exact update_eq_iff.2 fun r ht => by
        by_cases hs : r = s
        · subst hs; simp
        · simp [Function.update_of_ne hs, hr r hs ht]
    · intro b _ hb
      rw [if_neg, mul_zero]
      intro e
      exact hb (by simpa [Function.update_of_ne h.symm] using congrFun e t)
    · simp
    · intro b _ hb
      rw [if_neg, mul_zero]
      intro e
      exact hb (by simpa [Function.update_of_ne h] using congrFun e s)
    · simp
  · have : ∀ (a b : σ) (c : Bool), ({a, b} : Set σ) = {s, t} →
        ¬ Function.update (Function.update f a c) b (g b) = g := by
      intro a b c hab e
      refine hr fun r hrs hrt => ?_
      have ha : r ≠ a := fun e' => by
        have : r ∈ ({s, t} : Set σ) := hab ▸ Or.inl e'
        rcases this with h' | h' <;> contradiction
      have hb : r ≠ b := fun e' => by
        have : r ∈ ({s, t} : Set σ) := hab ▸ Or.inr e'
        rcases this with h' | h' <;> contradiction
      simpa [Function.update_of_ne ha, Function.update_of_ne hb] using congrFun e r
    rw [Finset.sum_eq_zero fun b _ => by rw [if_neg (this s t b rfl), mul_zero],
      Finset.sum_eq_zero fun b _ => by rw [if_neg (this t s b (Set.pair_comm t s)), mul_zero]]

/-- The operators of a slot, as a star algebra map. -/
def slotHom (s : σ) : Matrix Bool Bool ℂ →⋆ₐ[ℂ] Matrix (σ → Bool) (σ → Bool) ℂ where
  toFun := slotMap ℂ s
  map_one' := by
    ext f g
    by_cases h : f = g
    · subst h; simp [slotMap]
    · rw [Matrix.one_apply_ne h, slotMap, Matrix.of_apply]
      split_ifs with h'
      · rw [Matrix.one_apply_ne]
        exact fun e => h (by rw [← h', ← e, Function.update_eq_self])
      · rfl
  map_mul' := slotMap_mul s
  map_zero' := by ext; simp [slotMap]
  map_add' E E' := by ext f g; by_cases h : Function.update f s (g s) = g <;> simp [slotMap, h]
  commutes' r := by
    ext f g
    simp only [slotMap, Matrix.of_apply, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply,
      Pi.algebraMap_apply]
    by_cases h : f = g
    · subst h; simp
    · rw [if_neg h]
      split_ifs with h' e
      · exact absurd (by rw [← h', ← e, Function.update_eq_self]) h
      · rfl
      · rfl
  map_star' E := by
    ext f g
    simp only [Matrix.star_apply, slotMap, Matrix.of_apply, apply_ite star, star_zero]
    have : Function.update f s (g s) = g ↔ Function.update g s (f s) = f :=
      update_eq_iff.trans ((forall₂_congr fun _ _ => eq_comm).trans update_eq_iff.symm)
    simp only [this]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The operators of a site on the product with the constants. -/
def siteHom (κ : Type*) [Fintype κ] [DecidableEq κ] (s : σ) :
    Matrix Bool Bool ℂ →⋆ₐ[ℂ] Matrix (κ × (σ → Bool)) (κ × (σ → Bool)) ℂ where
  toFun E := (1 : Matrix κ κ ℂ) ⊗ₖ slotHom s E
  map_one' := by rw [map_one, one_kronecker_one]
  map_mul' E E' := by rw [map_mul, ← mul_kronecker_mul, one_mul]
  map_zero' := by rw [map_zero, kronecker_zero]
  map_add' E E' := by rw [map_add, kronecker_add]
  commutes' r := by
    rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      kronecker_smul, one_kronecker_one]
  map_star' E := by
    rw [map_star, Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
      conjTranspose_kronecker, conjTranspose_one]

/-- The constants on the product with the sites. -/
def constHom (σ : Type*) [Fintype σ] [DecidableEq σ] :
    Matrix κ κ ℂ →⋆ₐ[ℂ] Matrix (κ × (σ → Bool)) (κ × (σ → Bool)) ℂ where
  toFun a := a ⊗ₖ (1 : Matrix (σ → Bool) (σ → Bool) ℂ)
  map_one' := one_kronecker_one
  map_mul' a b := by rw [← mul_kronecker_mul, one_mul]
  map_zero' := zero_kronecker _
  map_add' a b := add_kronecker a b _
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_kronecker,
      one_kronecker_one]
  map_star' a := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, conjTranspose_kronecker,
      conjTranspose_one]

/-- Constants commute with the operators of the sites. -/
theorem commute_constHom_siteHom (a : Matrix κ κ ℂ) (s : σ) (E : Matrix Bool Bool ℂ) :
    Commute (constHom σ a) (siteHom κ s E) := by
  show _ ⊗ₖ _ * (_ ⊗ₖ _) = _ ⊗ₖ _ * (_ ⊗ₖ _)
  simp [← mul_kronecker_mul]

/-- Operators of different sites commute. -/
theorem commute_siteHom {s t : σ} (h : s ≠ t) (E E' : Matrix Bool Bool ℂ) :
    Commute (siteHom κ s E) (siteHom κ t E') := by
  show _ ⊗ₖ _ * (_ ⊗ₖ _) = _ ⊗ₖ _ * (_ ⊗ₖ _)
  rw [← mul_kronecker_mul, ← mul_kronecker_mul]
  exact congrArg _ (commute_slotMap h E E').eq

/-- The expectation of an operator at a site in a state. -/
def expectation (v : Bool → ℂ) (E : Matrix Bool Bool ℂ) : ℂ :=
  star v ⬝ᵥ E *ᵥ v

/-- The projection to a unit vector. -/
def vectorProj (v : Bool → ℂ) : Matrix Bool Bool ℂ := vecMulVec v (star v)

variable (v : σ → Bool → ℂ)

/-- The map that appends the product of the vectors of the sites. -/
def appendState (κ : Type*) [DecidableEq κ] : Matrix (κ × (σ → Bool)) κ ℂ :=
  Matrix.of fun x b => if x.1 = b then ∏ s, v s (x.2 s) else 0

/-- The product of unit vectors is appended isometrically. -/
theorem conjTranspose_appendState_mul_self (hv : ∀ s, star (v s) ⬝ᵥ v s = 1) :
    (appendState v κ)ᴴ * appendState v κ = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, appendState, Matrix.conjTranspose_apply,
    Matrix.of_apply]
  by_cases h : a = b
  · subst h
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [hc]) (by simp)]
    simp only [if_pos, star_prod, ← prod_mul_distrib, Matrix.one_apply_eq]
    rw [← Fintype.prod_sum (f := fun s x => star (v s x) * v s x)]
    exact Finset.prod_eq_one fun s _ => hv s
  · rw [Matrix.one_apply_ne h]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun x _ => ?_
    by_cases hc : c = a <;> simp [hc, h]

/-- Constants pass through the appending map. -/
theorem constHom_mul_appendState (a : Matrix κ κ ℂ) :
    constHom σ a * appendState v κ = appendState v κ * a := by
  ext ⟨c, f⟩ b
  show ((a ⊗ₖ (1 : Matrix (σ → Bool) (σ → Bool) ℂ)) * appendState v κ) (c, f) b = _
  simp [Matrix.mul_apply, Fintype.sum_prod_type, appendState, Matrix.one_apply, mul_comm]

/-- The projection to the vector of a site fixes the appended product. -/
theorem siteHom_vectorProj_mul_appendState {s : σ} (hv : star (v s) ⬝ᵥ v s = 1) :
    siteHom κ s (vectorProj (v s)) * appendState v κ = appendState v κ := by
  ext ⟨c, f⟩ b
  show (((1 : Matrix κ κ ℂ) ⊗ₖ slotMap ℂ s (vectorProj (v s))) * appendState v κ) (c, f) b = _
  by_cases h : c = b
  · subst h
    rw [Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single c (fun x _ hx => by simp [appendState, hx]) (by simp)]
    simp only [kronecker_apply, Matrix.one_apply_eq, one_mul, appendState, Matrix.of_apply,
      if_pos, slotMap, ite_mul, zero_mul]
    rw [sum_ite_update]
    have hP : ∀ b, ∏ r, v r (Function.update f s b r) =
        v s b * ∏ r ∈ univ.erase s, v r (f r) := fun b => by
      rw [← Finset.mul_prod_erase univ _ (mem_univ s), Function.update_self]
      exact congrArg _
          (prod_congr rfl fun r hr => by rw [Function.update_of_ne (ne_of_mem_erase hr)])
    simp only [hP, vectorProj, vecMulVec_apply, Function.update_self,
      ← Finset.mul_prod_erase univ _ (mem_univ s)]
    rw [show (∑ x, v s (f s) * star (v s) x * (v s x * ∏ r ∈ univ.erase s, v r (f r))) =
      v s (f s) * (∏ r ∈ univ.erase s, v r (f r)) * (star (v s) ⬝ᵥ v s) by
        rw [dotProduct, Finset.mul_sum]; exact sum_congr rfl fun x _ => by ring, hv, mul_one]
  · simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply]
    rw [show appendState v κ (c, f) b = 0 by simp [appendState, h]]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases hx : c = x
    · subst hx; simp [appendState, h]
    · simp [hx]

/-- The compression by the appended product. -/
def compress (x : Matrix (κ × (σ → Bool)) (κ × (σ → Bool)) ℂ) : Matrix κ κ ℂ :=
  (appendState v κ)ᴴ * x * appendState v κ

/-- Constants come out of the compression on the left. -/
theorem compress_constHom_mul (a : Matrix κ κ ℂ)
    (x : Matrix (κ × (σ → Bool)) (κ × (σ → Bool)) ℂ) :
    compress v (constHom σ a * x) = a * compress v x := by
  have hca : (appendState v κ)ᴴ * constHom σ a = a * (appendState v κ)ᴴ := by
    have := congrArg Matrix.conjTranspose (constHom_mul_appendState v aᴴ)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.star_eq_conjTranspose, ← map_star] at this
    simpa [Matrix.star_eq_conjTranspose] using this
  rw [compress, ← Matrix.mul_assoc, hca]
  simp only [compress, Matrix.mul_assoc]

/-- The compression of one is one. -/
theorem compress_one (hv : ∀ s, star (v s) ⬝ᵥ v s = 1) :
    compress (κ := κ) v 1 = 1 := by
  rw [compress, Matrix.mul_one, conjTranspose_appendState_mul_self v hv]

/-- An operator of a site comes out of the compression as its expectation, past whatever commutes
with the operators of that site. -/
theorem compress_const_mul_site_mul (hv : ∀ s, star (v s) ⬝ᵥ v s = 1) (a : Matrix κ κ ℂ) (s : σ)
    (E : Matrix Bool Bool ℂ) {y : Matrix (κ × (σ → Bool)) (κ × (σ → Bool)) ℂ}
    (hy : ∀ E', Commute (siteHom κ s E') y) :
    compress v (constHom σ a * siteHom κ s E * y) =
      (expectation (v s) E • a) * compress v y := by
  set V := appendState v κ
  set P := siteHom κ s (vectorProj (v s))
  have hPV : P * V = V := siteHom_vectorProj_mul_appendState v (hv s)
  have hVP : Vᴴ * P = Vᴴ := by
    have hP : star P = P := by
      rw [← map_star, vectorProj, Matrix.star_eq_conjTranspose, conjTranspose_vecMulVec,
        star_star]
      rfl
    conv_rhs => rw [← hPV, Matrix.conjTranspose_mul, ← Matrix.star_eq_conjTranspose, hP]
  have hPEP : P * siteHom κ s E * P = expectation (v s) E • P := by
    rw [← map_mul, ← map_mul, ← map_smul]
    congr 1
    rw [vectorProj, vecMulVec_mul, vecMulVec_mul_vecMulVec, ← dotProduct_mulVec, vecMulVec_smul]
    rfl
  calc compress v (constHom σ a * siteHom κ s E * y)
      = a * (Vᴴ * (siteHom κ s E * y) * V) := by
        rw [Matrix.mul_assoc (constHom σ a), compress_constHom_mul, compress]
    _ = a * (Vᴴ * (P * siteHom κ s E * P * y) * V) := by
        rw [show Vᴴ * (siteHom κ s E * y) * V = Vᴴ * P * (siteHom κ s E * y) * (P * V) by
          rw [hVP, hPV], mul_assoc (P * siteHom κ s E) P y, (hy (vectorProj (v s))).eq]
        simp only [Matrix.mul_assoc, P]
    _ = expectation (v s) E • (a * (Vᴴ * (P * y) * V)) := by
        rw [hPEP]; simp
    _ = _ := by
        rw [← Matrix.mul_assoc Vᴴ, hVP, compress, smul_mul_assoc]

end Canon.LoopOperator
