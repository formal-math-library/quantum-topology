import Canon.Published2.Orthosymplectic.Frame
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination

/-!
# Tests for hyperbolic frames

Every list of degrees belongs to a hyperbolic frame: the standard one on two copies of `k^r`.  A
definite form has no hyperbolic frame of rank one.  The vectors of a frame are linearly
independent.  For a supersymmetric form the torus element of index `l` has the eigenvalues `1` at
`p l` and `-1` at `q l` and kills the other vectors of the frame, the torus elements commute, and
the root vector of indices `l` and `m` is an eigenvector of the commutators with them, with the
difference of the two coordinates as its root.  On an odd plane the torus element is the diagonal
matrix with entries `1` and `-1`.
-/

namespace Published2.Orthosymplectic.FrameTest

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The supersymmetric bilinear forms on a super vector space. -/
def IsSupersymmetric (S : SuperVectorSpace k V) (B : LinearMap.BilinForm k V) : Prop :=
  ∀ i j, ∀ u ∈ S.part i, ∀ v ∈ S.part j, B u v = (-1 : k) ^ (i.val * j.val) * B v u

/-- The sign of an odd vector squares to one. -/
private theorem sign_self (i : ZMod 2) :
    (-1 : k) ^ (i.val * i.val) = (-1) ^ i.val ∧ (-1 : k) ^ i.val * (-1) ^ i.val = 1 := by
  obtain rfl | rfl := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i <;> simp [ZMod.val_one]

section Properties

variable {S : SuperVectorSpace k V} {B : LinearMap.BilinForm k V} {r : ℕ}
  (H : HyperbolicFrame S B r)

/-- For a supersymmetric form the opposite order in the duality gives a sign for odd vectors. -/
theorem form_p_q (hB : IsSupersymmetric S B) (l m : Fin r) :
    B (H.p l) (H.q m) = if l = m then (-1 : k) ^ (H.degree l).val else 0 := by
  rw [hB _ _ _ (H.p_mem l) _ (H.q_mem m), H.form_q_p]
  by_cases h : l = m
  · subst h
    simp [(sign_self _).1]
  · simp [h, Ne.symm h]

/-- The vectors of a hyperbolic frame are linearly independent. -/
theorem linearIndependent (hB : IsSupersymmetric S B) : LinearIndependent k (Sum.elim H.p H.q) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
  rw [Fintype.sum_sum_type] at hg
  rintro (m | m)
  · have h := congrArg (B (H.q m)) hg
    simpa [H.form_q_p, H.form_q_q] using h
  · have h := congrArg (B (H.p m)) hg
    simpa [form_p_q H hB, H.form_p_p] using h

/-- The value of a torus element. -/
private theorem torusElement_apply (l : Fin r) (w : V) :
    H.torusElement l w =
      B (H.q l) w • H.p l - ((-1 : k) ^ (H.degree l).val * B (H.p l) w) • H.q l := by
  rw [← (sign_self _).1, mul_smul]
  rfl

/-- The value of a root vector. -/
private theorem rootVector_apply (l m : Fin r) (w : V) :
    H.rootVector l m w = B (H.q m) w • H.p l -
      ((-1 : k) ^ ((H.degree l).val * (H.degree m).val) * B (H.p l) w) • H.q m := by
  rw [mul_smul]
  rfl

/-- The torus element of index `l` has the eigenvalue `1` at `p l` and kills the other vectors of
the first family. -/
theorem torusElement_p (l m : Fin r) :
    H.torusElement l (H.p m) = if l = m then H.p l else 0 := by
  simp [torusElement_apply, H.form_q_p, H.form_p_p]

/-- The torus element of index `l` has the eigenvalue `-1` at `q l` and kills the other vectors of
the second family. -/
theorem torusElement_q (hB : IsSupersymmetric S B) (l m : Fin r) :
    H.torusElement l (H.q m) = if l = m then -H.q l else 0 := by
  by_cases h : l = m
  · simp [torusElement_apply, form_p_q H hB, H.form_q_q, h, (sign_self _).2]
  · simp [torusElement_apply, form_p_q H hB, H.form_q_q, h]

/-- The torus elements commute. -/
theorem torusElement_commute (hB : IsSupersymmetric S B) (l m : Fin r) :
    Commute (H.torusElement l) (H.torusElement m) := by
  by_cases h : l = m
  · rw [h]
  · refine LinearMap.ext fun w => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, torusElement_apply H m w,
      torusElement_apply H l w]
    simp [torusElement_p, torusElement_q H hB, h, Ne.symm h]

/-- The root vector of indices `l` and `m` sends `p m` to `p l`. -/
theorem rootVector_p (l m : Fin r) : H.rootVector l m (H.p m) = H.p l := by
  simp [rootVector_apply, H.form_q_p, H.form_p_p]

/-- The root of the root vector of indices `m` and `n` is the difference of the `m`-th and the
`n`-th coordinate of the torus. -/
theorem torusElement_rootVector (hB : IsSupersymmetric S B) (l m n : Fin r) :
    H.torusElement l * H.rootVector m n - H.rootVector m n * H.torusElement l =
      ((if l = m then 1 else 0 : k) - if l = n then 1 else 0) • H.rootVector m n := by
  refine LinearMap.ext fun w => ?_
  have h1 : B (H.q n) (H.torusElement l w) = if l = n then B (H.q n) w else 0 := by
    rw [torusElement_apply]
    by_cases h : l = n
    · simp [H.form_q_p, H.form_q_q, h]
    · simp [H.form_q_p, H.form_q_q, h, Ne.symm h]
  have h2 : B (H.p m) (H.torusElement l w) = if l = m then -B (H.p m) w else 0 := by
    rw [torusElement_apply]
    by_cases h : l = m
    · subst h
      simp [form_p_q H hB, H.form_p_p, mul_right_comm, (sign_self _).2]
    · simp [form_p_q H hB, H.form_p_p, h, Ne.symm h]
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, rootVector_apply H m n w,
    rootVector_apply H m n (H.torusElement l w), h1, h2, LinearMap.smul_apply, rootVector_apply,
    map_sub, map_smul, map_smul, torusElement_p, torusElement_q H hB]
  obtain rfl | hm := eq_or_ne l m <;> obtain rfl | hn := eq_or_ne l n
  · simp
  · simp [hn]
  · simp [hm, add_comm, sub_eq_add_neg]
  · simp [hm, hn]

end Properties

/-! ### Examples -/

section Standard

variable {r : ℕ} (d : Fin r → ZMod 2)

/-- The super vector space with two basis vectors of degree `d l` for every index `l`. -/
def standardSpace (k : Type*) [Field k] : SuperVectorSpace k (Fin r ⊕ Fin r → k) where
  part i :=
    { carrier := {x | ∀ l, d l ≠ i → x (Sum.inl l) = 0 ∧ x (Sum.inr l) = 0}
      add_mem' := fun {x y} hx hy l h => by simp [hx l h, hy l h]
      zero_mem' := fun l _ => ⟨rfl, rfl⟩
      smul_mem' := fun c x hx l h => by simp [hx l h] }
  isCompl := by
    refine ⟨Submodule.disjoint_def.mpr fun x h0 h1 => ?_,
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ => ?_)⟩
    · have h : ∀ l, x (Sum.inl l) = 0 ∧ x (Sum.inr l) = 0 := fun l => by
        by_cases h : d l = 0
        · exact h1 l (by rw [h]; exact zero_ne_one)
        · exact h0 l h
      funext a
      rcases a with l | l
      exacts [(h l).1, (h l).2]
    · refine Submodule.mem_sup.mpr ⟨fun a => if Sum.elim d d a = 0 then x a else 0, fun l h => ?_,
        fun a => if Sum.elim d d a = 0 then 0 else x a, fun l h => ?_, ?_⟩
      · simp [h]
      · have h : d l = 0 := ((by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) (d l)).resolve_right h
        simp [h]
      · funext a
        simp only [Pi.add_apply]
        split_ifs <;> simp

/-- The supersymmetric form for which the two basis vectors of an index are dual. -/
def standardForm (k : Type*) [Field k] : LinearMap.BilinForm k (Fin r ⊕ Fin r → k) :=
  ∑ l, ((LinearMap.proj (Sum.inr l)).smulRight (LinearMap.proj (Sum.inl l)) +
    (-1 : k) ^ (d l).val • (LinearMap.proj (Sum.inl l)).smulRight (LinearMap.proj (Sum.inr l)))

/-- The standard hyperbolic frame. -/
def standardFrame (k : Type*) [Field k] :
    HyperbolicFrame (standardSpace d k) (standardForm d k) r where
  degree := d
  p l := Pi.single (Sum.inl l) 1
  q l := Pi.single (Sum.inr l) 1
  p_mem l m h := by
    have : m ≠ l := fun e => h (congrArg d e)
    simp [this]
  q_mem l m h := by
    have : m ≠ l := fun e => h (congrArg d e)
    simp [this]
  form_p_p l m := by simp [standardForm]
  form_q_q l m := by simp [standardForm]
  form_q_p l m := by simp [standardForm, Pi.single_apply]

/-- The standard form is supersymmetric. -/
theorem isSupersymmetric_standardForm :
    IsSupersymmetric (standardSpace d k) (standardForm d k) := by
  intro i j u hu v hv
  simp only [standardForm, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hi : d l = i
  · by_cases hj : d l = j
    · subst hi hj
      have h := sign_self (k := k) (d l)
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
        LinearMap.proj_apply, smul_eq_mul, h.1]
      linear_combination (-u (Sum.inr l) * v (Sum.inl l)) * h.2
    · simp [hv l hj]
  · simp [hu l hi]

end Standard

/-- On an odd plane the torus element is the diagonal matrix with entries `1` and `-1`. -/
theorem torusElement_plane (d : Fin 1 → ZMod 2) (x : Fin 1 ⊕ Fin 1 → ℚ) :
    (standardFrame d ℚ).torusElement 0 x =
      Sum.elim (fun _ => x (Sum.inl 0)) fun _ => -x (Sum.inr 0) := by
  have h := sign_self (k := ℚ) (d 0)
  rw [torusElement_apply]
  ext (a | a) <;> fin_cases a <;> simp [standardFrame, standardForm, ← mul_assoc, h.2]

/-- The dot product of rational vectors has no hyperbolic frame of rank one: no vector but zero is
isotropic. -/
theorem isEmpty_dotProduct (n : ℕ) (S : SuperVectorSpace ℚ (Fin n → ℚ)) :
    IsEmpty (HyperbolicFrame S (dotProductBilin ℚ ℚ) 1) := by
  refine ⟨fun H => ?_⟩
  have h : H.p 0 = 0 := dotProduct_self_eq_zero.mp (H.form_p_p 0 0)
  have h1 := H.form_q_p 0 0
  rw [h, map_zero] at h1
  simp at h1

end Published2.Orthosymplectic.FrameTest
