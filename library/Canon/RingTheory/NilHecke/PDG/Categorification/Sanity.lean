import Canon.Lemmas.NilHecke.SmallPlus.BlockHom
import Canon.Lemmas.NilHecke.SmallPlus.Flip
import Canon.Lemmas.NilHecke.SmallPlus.Twist
import Canon.Lemmas.PDG.Derived.Acyclic
import Canon.RingTheory.NilHecke.PDG.Categorification
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Tests for the p-DG nilHecke algebras, their juxtapositions and polynomial modules

* The derivation with `∂ δ = -x δ - δ y` has parameter `1`, the same read from right to left has
  parameter `-1`; the parameter and the derivation are determined.
* The polynomials carry the module of the coefficients `i + 1 - n`, read backwards that of `-i`;
  the coefficients are determined, a crossing kills `1` and lowers a variable to `1`, and `1` has
  degree `-n(n-1)/2`.
* Two blocks side by side are a juxtaposition; in the other order they are none.
* Every parameter of the prime field gives a p-DG algebra and none other does; the coefficients lie
  in the prime field and neighbouring ones differ by the parameter: over `F_2(t)` the parameter `t`
  gives no p-DG algebra, and the coefficients `0` no module over the parameter `1`.
* From `p` strands on a balanced coefficient is `1` and the polynomials are contractible; with all
  coefficients zero they are not.
* A module `P_n(α)` over `(NH_n, ∂_a)` exists exactly when `α` lies in the prime field and rises
  by `a` from strand to strand; on one strand it is contractible exactly when `α = 1`.
* A homomorphism of algebras with the values of a juxtaposition on generators respects degrees and
  differentials.
* Non-examples: the derivation zero; an automorphism that keeps the derivation and moves the
  degrees; a map that forgets the dot of the first factor; blocks with the derivation zero.
-/

noncomputable section

open scoped TensorProduct
open MvPolynomial

namespace NilHeckePDGSanity

open NilHecke

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

/-- The algebra with `∂ δ = -x δ - δ y` has parameter `1`. -/
theorem dotSquare_isNilHeckePDG (n : ℕ) :
    IsNilHeckePDG (1 : k) (dotSquareAlg k p n) AlgEquiv.refl where
  grading_eq d := (Submodule.map_id _).symm
  d_dot := dotSquareD_dot
  d_crossing j := by
    refine (dotSquareD_crossing' j).trans ?_
    simp only [AlgEquiv.coe_refl, id_eq, sub_self, zero_smul, add_zero, map_one,
      one_add_one_eq_two, ofNat_smul_eq_nsmul]

/-- Read from right to left it has parameter `-1`. -/
theorem flip_isNilHeckePDG (n : ℕ) :
    IsNilHeckePDG (-1 : k) (dotSquareAlg k p n) (strandFlip k n) where
  grading_eq d := (map_strandFlip_strandGrading k n d).symm
  d_dot i := by
    show dotSquareD k p n (strandFlip k n (dot k i)) = _
    rw [map_pow, strandFlip_dot, dotSquareD_dot]
  d_crossing j := by
    show dotSquareD k p n (strandFlip k n (crossing k j)) = _
    rw [strandFlip_crossing, map_neg, dotSquareD_crossing',
      leftStrand_rev]
    simp only [map_neg, map_one, map_add, map_smul, map_mul, neg_add_cancel, zero_smul,
      sub_zero, strandFlip_dot, strandFlip_crossing]
    rw [show (-1 - 1 : k) = -((2 : ℕ) : k) by push_cast; ring]
    have key : ∀ x c : StrandAlgebra k n,
        -(1 - (2 : ℕ) • (x * c)) = -1 + -((2 : ℕ) : k) • (x * -c) := fun x c => by
      have e : ∀ w : StrandAlgebra k n, -((2 : ℕ) : k) • w = -((2 : ℕ) • w) := fun w =>
        (neg_smul _ w).trans (congrArg Neg.neg (Nat.cast_smul_eq_nsmul k 2 w))
      erw [e]
      exact (show ∀ {S : Type u} [Ring S] (u v : S),
        -(1 - 2 • (u * v)) = -1 + -(2 • (u * -v)) from fun u v => by simp; abel) x c
    exact key _ _

/-- The crossing kills the constant `1`. -/
theorem rep_crossing_one (n : ℕ) (j : Fin (n - 1)) :
    strandRepHom k n (crossing k j) 1 = 0 := by
  have hne : (X (leftStrand j) - X (rightStrand j) : MvPolynomial (Fin n) k) ≠ 0 :=
    sub_ne_zero.2 fun h => by
      have := congrArg Fin.val (X_injective h)
      simp [leftStrand, rightStrand] at this
  refine (mul_eq_zero.1 ?_).resolve_left hne
  rw [strandRepHom_crossing, map_one, sub_self]

omit [Fact p.Prime] [CharP k p] in
/-- The parameter is determined by the algebra on two or more strands. -/
theorem param_unique {n : ℕ} (j : Fin (n - 1)) {a b : k} {A : PDG.Alg k p 2}
    {φ : StrandAlgebra k n ≃ₐ[k] A.carrier} (ha : IsNilHeckePDG a A φ)
    (hb : IsNilHeckePDG b A φ) : a = b := by
  have h := φ.injective ((ha.d_crossing j).symm.trans (hb.d_crossing j))
  have h1 := congrArg (fun x => strandRepHom k n x 1) h
  simp only [map_add, map_sub, map_smul, map_mul, AlgHom.commutes, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, rep_crossing_one, map_zero,
    smul_zero, sub_zero, add_zero, Module.algebraMap_end_apply] at h1
  simpa [Algebra.smul_def] using h1

omit [Fact p.Prime] [CharP k p] in
/-- By the Leibniz rule the values on the generators fix the differential. -/
theorem d_unique {n : ℕ} {a : k} {A B : PDG.Alg k p 2}
    {φ : StrandAlgebra k n ≃ₐ[k] A.carrier} {ψ : StrandAlgebra k n ≃ₐ[k] B.carrier}
    (hA : IsNilHeckePDG a A φ) (hB : IsNilHeckePDG a B ψ) (x : StrandAlgebra k n) :
    φ.symm (A.d (φ x)) = ψ.symm (B.d (ψ x)) := by
  refine LinearMap.congr_fun (linearMap_leibniz_ext (adjoin_range_dot_union_range_crossing k n)
    (D₁ := φ.symm.toLinearMap ∘ₗ A.d ∘ₗ φ.toLinearMap)
    (D₂ := ψ.symm.toLinearMap ∘ₗ B.d ∘ₗ ψ.toLinearMap) (fun u v => ?_) (fun u v => ?_) ?_) x
  · simp [A.isPDGAlgebra.leibniz (φ u) (φ v)]
  · simp [B.isPDGAlgebra.leibniz (ψ u) (ψ v)]
  · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · simp [hA.d_dot i, hB.d_dot i]
    · simp [hA.d_crossing j, hB.d_crossing j]

omit [Fact p.Prime] [CharP k p] in
/-- A dot has degree `2`. -/
theorem dot_mem_grading {n : ℕ} {a : k} {A : PDG.Alg k p 2}
    {φ : StrandAlgebra k n ≃ₐ[k] A.carrier} (hA : IsNilHeckePDG a A φ) (i : Fin n) :
    φ (dot k i) ∈ A.grading 2 := by
  rw [hA.grading_eq]
  exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨[.inl i], by simp⟩)

omit [Fact p.Prime] [CharP k p] in
/-- A crossing has degree `-2`. -/
theorem crossing_mem_grading {n : ℕ} {a : k} {A : PDG.Alg k p 2}
    {φ : StrandAlgebra k n ≃ₐ[k] A.carrier} (hA : IsNilHeckePDG a A φ) (j : Fin (n - 1)) :
    φ (crossing k j) ∈ A.grading (-2) := by
  rw [hA.grading_eq]
  exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨[.inr j], by simp⟩)

/-- The polynomials are the module of the coefficients `i + 1 - n`. -/
theorem balanced_isPolynomialModule (n : ℕ) :
    IsPolynomialModule (A := dotSquareAlg k p n) AlgEquiv.refl
      (fun i : Fin n => ((i : ℕ) : k) + 1 - (n : k)) (balancedPoly k p n)
      (LinearEquiv.refl k _) where
  dot_smul i v := by
    show strandRepHom k n (dot k i) v = X i * v
    rw [strandRepHom_dot]
    rfl
  crossing_smul j v := strandRepHom_crossing j v
  d_eq v := rfl
  mem_grading d v := balancedPoly_grading_iff k n d v

/-- Read from right to left the polynomials are the module of the coefficients `-i`, over the
parameter `-1`. -/
theorem reversed_isPolynomialModule (n : ℕ) :
    IsPolynomialModule (A := dotSquareAlg k p n) (strandFlip k n)
      (fun i : Fin n => -((i : ℕ) : k)) (balancedPoly k p n)
      (renameEquiv k Fin.revPerm).toLinearEquiv where
  dot_smul i (v : MvPolynomial (Fin n) k) := by
    show rename Fin.rev (strandRepHom k n (strandFlip k n (dot k i)) v) = X i * rename Fin.rev v
    rw [rename_rev_strandRep_strandFlip (strandRepHom_dot (k := k) (n := n))
      strandRepHom_crossing, strandRepHom_dot]
    rfl
  crossing_smul j (v : MvPolynomial (Fin n) k) := by
    show _ * rename Fin.rev (strandRepHom k n (strandFlip k n (crossing k j)) v) =
      rename Fin.rev v - rename _ (rename Fin.rev v)
    rw [rename_rev_strandRep_strandFlip (strandRepHom_dot (k := k) (n := n))
      strandRepHom_crossing, strandRepHom_crossing]
  d_eq (v : MvPolynomial (Fin n) k) := by
    show rename Fin.rev (balancedD k n v) =
      mkDerivation k (fun i => X i ^ 2) (rename Fin.rev v) +
        (∑ i : Fin n, C (-((i : ℕ) : k)) * X i) * rename Fin.rev v
    rw [balancedD, LinearMap.add_apply, map_add, LinearMap.mulLeft_apply, map_mul,
      rename_rev_weight, Derivation.coeFn_coe, rename_rev_mkDerivation]
  mem_grading d (v : MvPolynomial (Fin n) k) := by
    refine (balancedPoly_grading_iff k n d v).trans ?_
    exact (forall_mem_support_rename_rev (fun z => 2 * z - (n.choose 2 : ℤ) = d) v).symm

omit [Fact p.Prime] [CharP k p] in
/-- The coefficients are determined by the module. -/
theorem coeff_unique {n : ℕ} {A : PDG.Alg k p 2} {φ : StrandAlgebra k n ≃ₐ[k] A.carrier}
    {α β : Fin n → k} {P : PDG.Mod A} {e : P.carrier ≃ₗ[k] MvPolynomial (Fin n) k}
    (hα : IsPolynomialModule φ α P e) (hβ : IsPolynomialModule φ β P e) : α = β := by
  funext i
  have h := (hα.d_eq (e.symm 1)).symm.trans (hβ.d_eq (e.symm 1))
  simp only [LinearEquiv.apply_symm_apply, mul_one, add_right_inj] at h
  classical
  simpa [coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff] using
    congrArg (coeff (Finsupp.single i 1)) h

omit [Fact p.Prime] [CharP k p] in
/-- The generator `1` is sent to `∑ α_i x_i`, and has degree `-n(n-1)/2`. -/
theorem d_one {n : ℕ} {A : PDG.Alg k p 2} {φ : StrandAlgebra k n ≃ₐ[k] A.carrier}
    {α : Fin n → k} {P : PDG.Mod A} {e : P.carrier ≃ₗ[k] MvPolynomial (Fin n) k}
    (h : IsPolynomialModule φ α P e) :
    e (P.d (e.symm 1)) = ∑ i, C (α i) * X i ∧
      e.symm 1 ∈ P.grading (-(n.choose 2 : ℤ)) := by
  refine ⟨?_, (h.mem_grading _ _).2 fun b hb => ?_⟩
  · simpa using h.d_eq (e.symm 1)
  · rw [LinearEquiv.apply_symm_apply] at hb
    obtain rfl : b = 0 := by simpa [mem_support_iff, coeff_one, eq_comm] using hb
    simp

omit [Fact p.Prime] [CharP k p] in
/-- A crossing lowers the variable of its left strand to `1`. -/
theorem crossing_smul_X {n : ℕ} {A : PDG.Alg k p 2} {φ : StrandAlgebra k n ≃ₐ[k] A.carrier}
    {α : Fin n → k} {P : PDG.Mod A} {e : P.carrier ≃ₗ[k] MvPolynomial (Fin n) k}
    (h : IsPolynomialModule φ α P e) (j : Fin (n - 1)) :
    e (φ (crossing k j) • e.symm (X (leftStrand j))) = 1 := by
  have hne : (X (leftStrand j) - X (rightStrand j) : MvPolynomial (Fin n) k) ≠ 0 :=
    sub_ne_zero.2 fun h => by
      have := congrArg Fin.val (X_injective h)
      simp [leftStrand, rightStrand] at this
  refine mul_left_cancel₀ hne ?_
  rw [h.crossing_smul, LinearEquiv.apply_symm_apply, rename_X, Equiv.swap_apply_left, mul_one]

/-- Blocks side by side are a juxtaposition. -/
theorem exists_isJuxtaposition (n m : ℕ) :
    ∃ ι : PDG.AlgHom (PDG.Alg.tensor (dotSquareAlg k p n)
        (dotSquareAlg k p m)) (dotSquareAlg k p (n + m)),
      IsJuxtaposition AlgEquiv.refl AlgEquiv.refl AlgEquiv.refl ι := by
  obtain ⟨ι, hι⟩ := exists_blockHom k p (n := n) (m := m) (N := n + m) (o := 0)
    (o' := n) (by omega) le_rfl (Or.inl (by omega))
  refine ⟨ι, ⟨⟨1, dotSquare_isNilHeckePDG n, dotSquare_isNilHeckePDG m,
    dotSquare_isNilHeckePDG (n + m)⟩, fun i => ?_, fun j j' h => ?_, fun i => ?_,
    fun j j' h => ?_, ?_⟩⟩
  · refine (hι (dot k i) 1).trans ?_
    rw [map_one, mul_one, strandShift_dot]
    exact congrArg _ (Fin.ext (by simp [blockStrand]))
  · refine (hι (crossing k j) 1).trans ?_
    rw [map_one, mul_one, strandShift_crossing]
    exact congrArg _ (Fin.ext (by simp [blockCrossing, h]))
  · refine (hι 1 (dot k i)).trans ?_
    rw [map_one, one_mul, strandShift_dot]
    exact congrArg _ (Fin.ext (by simp [blockStrand]))
  · refine (hι 1 (crossing k j)).trans ?_
    rw [map_one, one_mul, strandShift_crossing]
    exact congrArg _ (Fin.ext (by simp [blockCrossing, h]))
  · refine (hι 1 1).trans ?_
    rw [map_one, map_one, one_mul]

/-- Two single strands in the other order are no juxtaposition. -/
theorem exists_not_isJuxtaposition :
    ∃ ι : PDG.AlgHom (PDG.Alg.tensor (dotSquareAlg k p 1)
        (dotSquareAlg k p 1)) (dotSquareAlg k p (1 + 1)),
      ¬ IsJuxtaposition AlgEquiv.refl AlgEquiv.refl AlgEquiv.refl ι := by
  obtain ⟨ι, hι⟩ := exists_blockHom k p (n := 1) (m := 1) (N := 1 + 1) (o := 1)
    (o' := 0) le_rfl (by omega) (Or.inr (by omega))
  refine ⟨ι, fun h => ?_⟩
  have h0 := (hι (dot k (0 : Fin 1)) 1).symm.trans (h.dot_left 0)
  rw [map_one, mul_one, strandShift_dot] at h0
  have h1 := congrArg (fun x => strandRepHom k 2 x 1) h0
  simp only [AlgEquiv.coe_refl, id_eq, strandRepHom_dot, LinearMap.mulLeft_apply,
    mul_one] at h1
  have := congrArg Fin.val (X_injective h1)
  simp [blockStrand] at this

/-- `NH_n` with the derivation zero. -/
def zeroAlg (K : Type u) [Field K] (q n : ℕ) [Fact q.Prime] : PDG.Alg K q 2 :=
  ⟨StrandAlgebra K n, strandGrading K n, 0,
    { graded := gradedMonoid_strandGrading K n
      isInternal := isInternal_strandGrading K n
      leibniz := fun a b => by simp
      map_mem := fun _ _ _ => by simp
      pow_eq_zero := zero_pow (Fact.out : q.Prime).ne_zero }⟩

/-- With the derivation zero one strand is no p-DG nilHecke algebra. -/
theorem zeroAlg_not_isNilHeckePDG :
    ¬ IsNilHeckePDG (1 : ZMod 2) (zeroAlg (ZMod 2) 2 1) AlgEquiv.refl := by
  intro h
  have h0 : (0 : StrandAlgebra (ZMod 2) 1) = dot (ZMod 2) 0 ^ 2 := h.d_dot 0
  have h1 := congrArg (fun x => strandRepHom (ZMod 2) 1 x 1) h0
  simp [strandRepHom_dot, pow_two] at h1

/-- The element `x (1 - x δ)` of two strands over `ℤ/2`, killed by the derivation. -/
def shearNilpotent : StrandAlgebra (ZMod 2) 2 :=
  dot (ZMod 2) 0 * (1 + dot (ZMod 2) 0 * crossing (ZMod 2) 0)

/-- The unit `1 + z` for `z = x (1 - x δ)`. -/
def shearUnit : StrandAlgebra (ZMod 2) 2 :=
  1 + shearNilpotent

theorem shearUnit_mul_self : shearUnit * shearUnit = 1 := by
  have h2 : ∀ a : StrandAlgebra (ZMod 2) 2, a + a = 0 := fun a => by
    rw [← two_smul (ZMod 2) a, show (2 : ZMod 2) = 0 from rfl, zero_smul]
  have hr : crossing (ZMod 2) 0 * dot (ZMod 2) (0 : Fin 2) =
      dot (ZMod 2) 1 * crossing (ZMod 2) 0 + 1 := by
    simpa [dot, crossing, leftStrand, rightStrand] using
      RingQuot.mkAlgHom_rel (ZMod 2) (StrandRel.crossing_dot (k := ZMod 2) (n := 2) 0)
  have hc : crossing (ZMod 2) (0 : Fin 1) * crossing (n := 2) (ZMod 2) 0 = 0 := by
    simpa [dot, crossing] using
      RingQuot.mkAlgHom_rel (ZMod 2) (StrandRel.crossing_sq (k := ZMod 2) (n := 2) 0)
  have hz : shearNilpotent * shearNilpotent = 0 := by
    refine strandRepHom_injective (ZMod 2) 2 (LinearMap.ext fun P => ?_)
    have h1 : strandRepHom (ZMod 2) 2 (crossing (ZMod 2) 0 * dot (ZMod 2) (0 : Fin 2)) =
        strandRepHom (ZMod 2) 2 (dot (ZMod 2) 1 * crossing (ZMod 2) 0 + 1) := congrArg _ hr
    have hd : ∀ Q, strandRepHom (ZMod 2) 2 (crossing (ZMod 2) 0) (X 0 * Q) =
        X 1 * strandRepHom (ZMod 2) 2 (crossing (ZMod 2) 0) Q + Q := fun Q => by
      simpa [strandRepHom_dot] using LinearMap.congr_fun h1 Q
    have hdd : ∀ Q, strandRepHom (ZMod 2) 2 (crossing (ZMod 2) 0)
        (strandRepHom (ZMod 2) 2 (crossing (ZMod 2) 0) Q) = 0 := fun Q => by
      simpa using LinearMap.congr_fun (congrArg (strandRepHom (ZMod 2) 2) hc) Q
    simp only [shearNilpotent, map_mul, map_add, map_one, map_zero, strandRepHom_dot,
      Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply, LinearMap.mulLeft_apply,
      LinearMap.zero_apply, hd, hdd, mul_add, mul_zero, zero_add]
    ring_nf
    simp [show (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 from CharP.cast_eq_zero _ 2]
  rw [shearUnit, mul_add, add_mul, add_mul, one_mul, one_mul, mul_one, hz, add_zero, add_assoc,
    h2, add_zero]

/-- Conjugation by `1 + z`. -/
def shear : StrandAlgebra (ZMod 2) 2 ≃ₐ[ZMod 2] StrandAlgebra (ZMod 2) 2 :=
  let f : StrandAlgebra (ZMod 2) 2 →ₐ[ZMod 2] StrandAlgebra (ZMod 2) 2 :=
    AlgHom.ofLinearMap (LinearMap.mulLeft _ shearUnit ∘ₗ LinearMap.mulRight _ shearUnit)
      (by simp [shearUnit_mul_self]) fun a b => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
          mul_assoc]
        rw [← mul_assoc shearUnit shearUnit, shearUnit_mul_self, one_mul]
  have hf : ∀ a, f (f a) = a := fun a => by
    show shearUnit * ((shearUnit * (a * shearUnit)) * shearUnit) = a
    rw [mul_assoc, mul_assoc, shearUnit_mul_self, mul_one, ← mul_assoc, shearUnit_mul_self,
      one_mul]
  AlgEquiv.ofAlgHom f f (AlgHom.ext hf) (AlgHom.ext hf)

/-- The shear keeps the values of the derivation and moves the degree of a crossing. -/
theorem shear_not_isNilHeckePDG :
    ¬ IsNilHeckePDG (1 : ZMod 2) (dotSquareAlg (ZMod 2) 2 2) shear := by
  intro h
  have hm : crossing (n := 2) (ZMod 2) 0 ∈ strandGrading (ZMod 2) 2 (-2) :=
    Submodule.subset_span ⟨[.inr 0], by simp⟩
  have hs : shear (crossing (ZMod 2) 0) ∈ strandGrading (ZMod 2) 2 (-2) := by
    show shear (crossing (ZMod 2) 0) ∈ (dotSquareAlg (ZMod 2) 2 2).grading (-2)
    rw [h.grading_eq]
    exact Submodule.mem_map_of_mem hm
  have hb : ∀ P, P ∈ balancedGrading (ZMod 2) 2 (-1) →
      strandRepHom (ZMod 2) 2 (shear (crossing (ZMod 2) 0)) P ∈
        balancedGrading (ZMod 2) 2 (-2 + -1) := fun P hP => strandRepHom_mem (ZMod 2) 2 hs hP
  have h1 := hb 1 ((balancedPoly_grading_iff _ _ _ _).2 fun b hb' => by
    obtain rfl : b = 0 := by simpa [mem_support_iff, coeff_one, eq_comm] using hb'
    simp)
  have hd : strandRepHom (ZMod 2) 2 (crossing (ZMod 2) (0 : Fin 1)) (X 0) = 1 := by
    refine mul_left_cancel₀ (sub_ne_zero.2 fun e => ?_)
      ((strandRepHom_crossing 0 (X 0)).trans ?_)
    · exact absurd (congrArg Fin.val (X_injective e)) (by simp [leftStrand, rightStrand])
    · rw [rename_X, mul_one]
      simp [leftStrand, rightStrand]
  have hd1 : strandRepHom (ZMod 2) 2 (crossing (ZMod 2) (0 : Fin 1)) 1 = 0 :=
    rep_crossing_one 2 0
  have hv : strandRepHom (ZMod 2) 2 (shear (crossing (ZMod 2) 0)) 1 = 1 + X 0 := by
    show strandRepHom (ZMod 2) 2 (shearUnit * (crossing (ZMod 2) 0 * shearUnit)) 1 = _
    simp [shearUnit, shearNilpotent, strandRepHom_dot, hd, hd1]
  rw [hv, balancedPoly_grading_iff] at h1
  have := h1 0 (by simp [mem_support_iff, coeff_X])
  simp at this

/-- The map to the ground ring that sends the dots of one strand and the generators of none to
zero. -/
def augment (n : ℕ) (hn : n ≤ 1) : StrandAlgebra (ZMod 2) n →ₐ[ZMod 2] ZMod 2 :=
  RingQuot.liftAlgHom (ZMod 2) ⟨FreeAlgebra.lift (ZMod 2) (fun _ => 0), fun a b h => by
    cases h <;> first | (simp; done) | exact absurd (Fin.isLt ‹Fin (n - 1)›) (by omega)⟩

theorem augment_eq_zero {n : ℕ} (hn : n ≤ 1) {d : ℤ} (hd : d ≠ 0)
    {a : StrandAlgebra (ZMod 2) n} (ha : a ∈ strandGrading (ZMod 2) n d) : augment n hn a = 0 := by
  induction ha using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]
  | mem a ha =>
    obtain ⟨l, hl, rfl⟩ := ha
    cases l with
    | nil => exact absurd hl.symm (by simpa using hd)
    | cons g l => cases g <;> simp [augment, dot, crossing]

/-- The augmentation kills derivatives of one strand or none. -/
theorem augment_dotSquareD {n : ℕ} (hn : n ≤ 1) (a : StrandAlgebra (ZMod 2) n) :
    augment n hn (dotSquareD (ZMod 2) 2 n a) = 0 := by
  have hL := (dotSquareAlg (ZMod 2) 2 n).isPDGAlgebra.leibniz
  have ha : a ∈ Algebra.adjoin (ZMod 2)
      (Set.range (dot (n := n) (ZMod 2)) ∪ Set.range (crossing (n := n) (ZMod 2))) := by
    rw [adjoin_range_dot_union_range_crossing]
    trivial
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [dotSquareD_dot, map_pow, show augment n hn (dot (ZMod 2) i) = 0 by simp [augment, dot]]
      simp
    · exact absurd j.isLt (by omega)
  | algebraMap r =>
    have h1 : dotSquareD (ZMod 2) 2 n 1 = 0 := by simpa using hL 1 1
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul a b _ _ ha hb => rw [hL, map_add, map_mul, map_mul, ha, hb, zero_mul, mul_zero, add_zero]

/-- One strand and none, all dots forgotten. -/
def forget : PDG.AlgHom (PDG.Alg.tensor (dotSquareAlg (ZMod 2) 2 1) (dotSquareAlg (ZMod 2) 2 0))
    (dotSquareAlg (ZMod 2) 2 (1 + 0)) where
  toNonUnitalAlgHom := ((Algebra.ofId (ZMod 2) (StrandAlgebra (ZMod 2) (1 + 0))).comp
    (Algebra.TensorProduct.lift (augment 1 le_rfl) (augment 0 zero_le_one)
      fun _ _ => Commute.all _ _)).toNonUnitalAlgHom
  map_mem i t ht := by
    let F : StrandAlgebra (ZMod 2) 1 ⊗[ZMod 2] StrandAlgebra (ZMod 2) 0 →ₐ[ZMod 2]
        StrandAlgebra (ZMod 2) (1 + 0) :=
      (Algebra.ofId (ZMod 2) _).comp (Algebra.TensorProduct.lift (augment 1 le_rfl)
        (augment 0 zero_le_one) fun _ _ => Commute.all _ _)
    refine Submodule.tensorGrading_induction
      (p := fun t => F t ∈ strandGrading (ZMod 2) (1 + 0) i)
      (by simp) (fun a b hab v hv w hw => ?_)
      (fun s t hs ht => by simpa using add_mem hs ht)
      (fun c t ht => by simpa using Submodule.smul_mem _ c ht) ht
    have hF : F (v ⊗ₜ w) = algebraMap (ZMod 2) (StrandAlgebra (ZMod 2) (1 + 0))
        (augment 1 le_rfl v * augment 0 zero_le_one w) :=
      congrArg (⇑(algebraMap (ZMod 2) (StrandAlgebra (ZMod 2) (1 + 0))))
        (Algebra.TensorProduct.lift_tmul (augment 1 le_rfl) (augment 0 zero_le_one)
          (fun _ _ => Commute.all _ _) v w)
    rw [hF]
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · rw [show i = 0 by omega, Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ _ (gradedMonoid_strandGrading _ _).one_mem
      · rw [augment_eq_zero _ hb hw]
        simp
    · rw [augment_eq_zero _ ha hv]
      simp
  map_d t := by
    let F : StrandAlgebra (ZMod 2) 1 ⊗[ZMod 2] StrandAlgebra (ZMod 2) 0 →ₐ[ZMod 2]
        StrandAlgebra (ZMod 2) (1 + 0) :=
      (Algebra.ofId (ZMod 2) _).comp (Algebra.TensorProduct.lift (augment 1 le_rfl)
        (augment 0 zero_le_one) fun _ _ => Commute.all _ _)
    let D : StrandAlgebra (ZMod 2) 1 ⊗[ZMod 2] StrandAlgebra (ZMod 2) 0 →ₗ[ZMod 2]
        StrandAlgebra (ZMod 2) 1 ⊗[ZMod 2] StrandAlgebra (ZMod 2) 0 :=
      TensorProduct.map (dotSquareD (ZMod 2) 2 1) LinearMap.id +
        TensorProduct.map LinearMap.id (dotSquareD (ZMod 2) 2 0)
    have hd : ∀ x : StrandAlgebra (ZMod 2) 1 ⊗[ZMod 2] StrandAlgebra (ZMod 2) 0,
        F (D x) =
        dotSquareD (ZMod 2) 2 (1 + 0) (F x) := fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul v w =>
        have h1 : dotSquareD (ZMod 2) 2 (1 + 0) 1 = 0 := by
          simpa using (dotSquareAlg (ZMod 2) 2 (1 + 0)).isPDGAlgebra.leibniz 1 1
        simp [F, D, augment_dotSquareD, Algebra.TensorProduct.lift_tmul,
          Algebra.algebraMap_eq_smul_one, h1]
      | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
    exact hd t

/-- Forgetting the dot is no juxtaposition. -/
theorem forget_not_isJuxtaposition :
    ¬ IsJuxtaposition AlgEquiv.refl AlgEquiv.refl AlgEquiv.refl forget := by
  intro h
  have h0 : algebraMap (ZMod 2) (StrandAlgebra (ZMod 2) (1 + 0))
      (Algebra.TensorProduct.lift (augment 1 le_rfl) (augment 0 zero_le_one)
        (fun _ _ => Commute.all _ _) (dot (ZMod 2) (0 : Fin 1) ⊗ₜ[ZMod 2] 1)) =
      dot (ZMod 2) (Fin.castAdd 0 0) := h.dot_left 0
  rw [Algebra.TensorProduct.lift_tmul, augment_eq_zero le_rfl (d := 2) (by norm_num)
    (Submodule.subset_span ⟨[.inl 0], by simp⟩), zero_mul, map_zero] at h0
  have h1 := congrArg (fun x => strandRepHom (ZMod 2) (1 + 0) x 1) h0
  simp [strandRepHom_dot] at h1
  exact X_ne_zero _ h1.symm

/-- The zero map of no strands, which the generators cannot see, is no juxtaposition. -/
theorem zero_not_isJuxtaposition :
    ∀ ι : PDG.AlgHom (PDG.Alg.tensor (dotSquareAlg k p 0) (dotSquareAlg k p 0))
        (dotSquareAlg k p (0 + 0)),
      ι.toNonUnitalAlgHom = 0 → ¬ IsJuxtaposition AlgEquiv.refl AlgEquiv.refl AlgEquiv.refl ι := by
  intro ι h0 h
  have h1 := h.map_one
  rw [h0] at h1
  have h2 : (0 : StrandAlgebra k (0 + 0)) = 1 := h1
  have := congrArg (fun x => strandRepHom k (0 + 0) x 1) h2
  simp at this

/-- With the derivation zero, blocks side by side are no juxtaposition. -/
theorem zeroAlg_not_isJuxtaposition
    (ι : PDG.AlgHom (PDG.Alg.tensor (zeroAlg (ZMod 2) 2 1) (zeroAlg (ZMod 2) 2 0))
      (zeroAlg (ZMod 2) 2 (1 + 0))) :
    ¬ IsJuxtaposition AlgEquiv.refl AlgEquiv.refl AlgEquiv.refl ι := fun h => by
  obtain ⟨a, hA, -⟩ := h.exists_param
  exact zeroAlg_not_isNilHeckePDG ⟨hA.grading_eq, hA.d_dot, fun j => j.elim0⟩

/-- Every parameter of the prime field gives a p-DG algebra on any number of strands: for
`a = e + 1` the differential is that of parameter `1` plus the bracket with `e ∑ i x_i`. -/
theorem exists_isNilHeckePDG (n e : ℕ) :
    ∃ (A : PDG.Alg k p 2) (φ : StrandAlgebra k n ≃ₐ[k] A.carrier),
      IsNilHeckePDG ((e : k) + 1) A φ := by
  obtain ⟨φ, hφ⟩ := exists_dotAlgHom (k := k) n
  have hρ : ∀ g P, strandRepHom k n (φ g) P = g * P := rep_dotAlgHom hφ strandRepHom_dot
  set f : MvPolynomial (Fin n) k := ∑ i : Fin n, (e * (i : ℕ)) • X i with hf
  have hfm : φ f ∈ strandGrading k n 2 := by
    simp only [hf, map_sum, map_nsmul, hφ]
    exact sum_mem fun i _ => nsmul_mem (Submodule.subset_span
      ⟨[(Sum.inl i : Fin n ⊕ Fin (n - 1))], by simp, by simp⟩ :
        dot k i ∈ strandGrading k n 2) _
  let ad : StrandAlgebra k n →ₗ[k] StrandAlgebra k n :=
    LinearMap.mulLeft k (φ f) - LinearMap.mulRight k (φ f)
  let E : Module.End k (MvPolynomial (Fin n) k) := balancedD k n + LinearMap.mulLeft k f
  let Lm : Module.End k (Module.End k (MvPolynomial (Fin n) k)) := LinearMap.mulLeft k E
  let Rm : Module.End k (Module.End k (MvPolynomial (Fin n) k)) := LinearMap.mulRight k E
  have hρd : ∀ w, strandRepHom k n ((dotSquareD k p n + ad) w) =
      (Lm - Rm) (strandRepHom k n w) := fun w =>
    LinearMap.ext fun P => by
      simp only [ad, E, Lm, Rm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, map_add, map_sub, map_mul, Module.End.mul_apply, hρ,
        balancedD_strandRepHom k p n w P]
      ring
  have hE : E ^ p = 0 := by
    let D := mkDerivation k fun i : Fin n => (X i ^ 2 : MvPolynomial (Fin n) k)
    set y : MvPolynomial (Fin n) k := ∏ i : Fin n, X i ^ (e * (i : ℕ))
    have hy : D y = f * y := by
      simp only [y, hf]
      generalize (Finset.univ : Finset (Fin n)) = s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, Derivation.leibniz, ih]
        have h := derivation_prod_X_pow (D := D) (fun i => mkDerivation_X k _ i) id {i}
          (e * (i : ℕ))
        rw [Finset.prod_singleton, Finset.sum_singleton, id] at h
        rw [h, smul_eq_mul, smul_eq_mul]
        ring
    have hstep : ∀ m P, (balancedD k n ^ m) (y * P) = y * (E ^ m) P := fun m => by
      induction m with
      | zero => exact fun _ => rfl
      | succ m ih =>
        intro P
        have h1 : balancedD k n (y * P) = y * E P := by
          simp only [E, balancedD, LinearMap.add_apply, Derivation.coeFn_coe,
            LinearMap.mulLeft_apply, Derivation.leibniz, smul_eq_mul]
          rw [show mkDerivation k (fun i : Fin n => X i ^ 2) y = f * y from hy]
          ring
        rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, h1, ih]
    refine LinearMap.ext fun P => ?_
    have h0 := hstep p P
    rw [show balancedD k n ^ p = 0 from (balancedPoly k p n).pow_eq_zero, LinearMap.zero_apply,
      eq_comm, mul_eq_zero] at h0
    exact h0.resolve_left (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (X_ne_zero i))
  have hnil : (dotSquareD k p n + ad) ^ p = 0 := LinearMap.ext fun w => by
    have hpow : ∀ m w, strandRepHom k n (((dotSquareD k p n + ad) ^ m) w) =
        ((Lm - Rm) ^ m) (strandRepHom k n w) := by
      intro m
      induction m with
      | zero => exact fun _ => rfl
      | succ m ih =>
        intro w
        rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hρd]
    have : Nontrivial (Module.End k (Module.End k (MvPolynomial (Fin n) k))) :=
      ⟨1, 0, fun h => one_ne_zero (LinearMap.congr_fun h 1)⟩
    have : CharP (Module.End k (Module.End k (MvPolynomial (Fin n) k))) p :=
      charP_of_injective_ringHom (RingHom.injective
        (algebraMap k (Module.End k (Module.End k (MvPolynomial (Fin n) k))))) p
    refine strandRepHom_injective k n ((hpow p w).trans ?_)
    refine (LinearMap.congr_fun (sub_pow_char_of_commute
      (R := Module.End k (Module.End k (MvPolynomial (Fin n) k))) p
      (show Commute Lm Rm from LinearMap.commute_mulLeft_right E E)) _).trans ?_
    rw [show Lm ^ p = 0 by simp [Lm, LinearMap.pow_mulLeft, hE],
      show Rm ^ p = 0 by simp [Rm, LinearMap.pow_mulRight, hE]]
    simp
  let A : PDG.Alg k p 2 := ⟨StrandAlgebra k n, strandGrading k n, dotSquareD k p n + ad,
    { graded := gradedMonoid_strandGrading k n
      isInternal := isInternal_strandGrading k n
      leibniz := fun a b => by
        simp only [ad, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
          LinearMap.mulRight_apply, (dotSquareAlg k p n).isPDGAlgebra.leibniz a b]
        simp only [mul_add, mul_sub, add_mul, sub_mul, mul_assoc]
        abel
      map_mem := fun i a ha => add_mem ((dotSquareAlg k p n).isPDGAlgebra.map_mem i a ha)
        (sub_mem (add_comm 2 i ▸ (gradedMonoid_strandGrading k n).mul_mem hfm ha)
          ((gradedMonoid_strandGrading k n).mul_mem ha hfm))
      pow_eq_zero := hnil }⟩
  refine ⟨A, AlgEquiv.refl, ⟨fun d => (Submodule.map_id _).symm, fun i => ?_, fun j => ?_⟩⟩
  · show (dotSquareD k p n + ad) (dot k i) = dot k i ^ 2
    rw [LinearMap.add_apply, dotSquareD_dot, add_eq_left, ← hφ i]
    simp [ad, ← map_mul, mul_comm]
  · show (dotSquareD k p n + ad) (crossing k j) = _
    have hne : leftStrand j ≠ rightStrand j := by simp [leftStrand, rightStrand, Fin.ext_iff]
    have hX : (X (leftStrand j) - X (rightStrand j) : MvPolynomial (Fin n) k) ≠ 0 :=
      sub_ne_zero.2 fun h' => hne (X_injective h')
    have hswap : rename (Equiv.swap (leftStrand j) (rightStrand j)) f =
        f + (e : MvPolynomial (Fin n) k) * (X (leftStrand j) - X (rightStrand j)) := by
      rw [← sub_eq_iff_eq_add', hf, map_sum, ← Finset.sum_sub_distrib,
        Finset.sum_eq_add (leftStrand j) (rightStrand j) hne]
      · simp only [map_nsmul, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]
        simp only [nsmul_eq_mul, Nat.cast_mul]
        simp only [leftStrand, rightStrand]
        push_cast
        ring
      · intro i _ hi
        rw [map_nsmul, rename_X, Equiv.swap_apply_of_ne_of_ne hi.1 hi.2, sub_self]
      all_goals exact fun h' => absurd (Finset.mem_univ _) h'
    refine strandRepHom_injective k n (LinearMap.ext fun P => mul_left_cancel₀ hX ?_)
    have h2 := strandRepHom_crossing j (f * P)
    have h1 := strandRepHom_crossing j P
    rw [map_mul (rename (Equiv.swap (leftStrand j) (rightStrand j))) f P, hswap] at h2
    rw [LinearMap.add_apply, dotSquareD_crossing']
    simp only [ad, AlgEquiv.coe_refl, id_eq, map_add, map_sub, map_mul, map_one,
      map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Module.End.mul_apply, Module.End.one_apply,
      Module.End.natCast_apply, hρ, strandRepHom_dot, smul_eq_C_mul, nsmul_eq_mul, map_natCast]
    push_cast
    linear_combination (-2 * X (leftStrand j) + f + ((e : MvPolynomial (Fin n) k) + 2) *
      X (leftStrand j) - (e : MvPolynomial (Fin n) k) * X (rightStrand j)) * h1 - h2

/-- The parameter lies in the prime field when there is a crossing: as `∂ ^ p` kills a crossing,
`a ^ p = a`, so the condition that `a` is a residue modulo `p` comes back from the notion. -/
theorem param_pow_eq {n : ℕ} (j : Fin (n - 1)) {a : k} {A : PDG.Alg k p 2}
    {φ : StrandAlgebra k n ≃ₐ[k] A.carrier} (hA : IsNilHeckePDG a A φ) : a ^ p = a := by
  set x := φ (dot k (leftStrand j)) with hx
  set y := φ (dot k (rightStrand j)) with hy
  set δ := φ (crossing k j) with hδ
  have hxy : x * y = y * x := by
    rw [hx, hy, ← map_mul, ← map_mul]
    congr 1
    simp only [dot, ← map_mul]
    exact RingQuot.mkAlgHom_rel k (StrandRel.dot_comm _ _)
  have hL := A.isPDGAlgebra.leibniz
  have hd1 : A.d 1 = 0 := by simpa using hL 1 1
  have hdx : ∀ m : ℕ, A.d (x ^ m) = (m : k) • x ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp [hd1]
    | succ m ih =>
      rw [pow_succ, hL, ih, hx, hA.d_dot, map_pow, ← hx, smul_mul_assoc, ← pow_succ,
        ← pow_add, Nat.cast_succ, add_smul, one_smul]
  have hdδ : A.d δ = a • (1 : A.carrier) - (a + 1) • (x * δ) + (a - 1) • (y * δ) := by
    rw [hδ, hA.d_crossing]
    simp [map_add, map_sub, map_mul, Algebra.smul_def, hx, hy]
  have hdy : ∀ w, A.d (y * w) = y * (y * w + A.d w) := fun w => by
    rw [hL, hy, hA.d_dot, map_pow, ← hy, pow_two, mul_add, mul_assoc]
  have hyx : ∀ m : ℕ, x ^ m * y = y * x ^ m := fun m => (Commute.pow_left hxy m).eq
  have hdxδ : ∀ m : ℕ, A.d (x ^ m * δ) =
      ((m : k) - a - 1) • (x ^ (m + 1) * δ) + a • x ^ m + y * ((a - 1) • (x ^ m * δ)) := by
    intro m
    rw [hL, hdx, hdδ, mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_one,
      ← mul_assoc, ← pow_succ, ← mul_assoc, hyx, mul_assoc, smul_mul_assoc, mul_smul_comm]
    module
  let F : ℕ → k := fun m => ∏ i ∈ Finset.range m, ((i : k) - a - 1)
  have hF : ∀ m, F (m + 1) = F m * ((m : k) - a - 1) := fun m => Finset.prod_range_succ _ m
  have key : ∀ m : ℕ, ∃ w, (A.d ^ (m + 2)) δ =
      F (m + 2) • (x ^ (m + 2) * δ) - F (m + 2) • x ^ (m + 1) + y * w := by
    intro m
    induction m with
    | zero =>
      refine ⟨-(a + 1) • ((a - 1) • (x * δ)) + (a - 1) • (y * δ + A.d δ), ?_⟩
      have h1 := hdxδ 1
      rw [pow_one] at h1
      rw [zero_add, pow_two (A.d : Module.End k A.carrier), Module.End.mul_apply, hdδ, map_add,
        map_sub, map_smul, map_smul, map_smul, hd1, h1, hdy]
      have hF2 : F 2 = a * (a + 1) := by
        simp only [F, Finset.prod_range_succ, Finset.prod_range_zero]
        push_cast
        ring
      rw [hF2, hdδ]
      simp only [mul_add, mul_sub, mul_smul_comm, smul_add, smul_sub, smul_zero, zero_add, pow_one,
        Nat.cast_one, pow_two x]
      module
    | succ m ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨F (m + 2) • ((a - 1) • (x ^ (m + 2) * δ)) + (y * w + A.d w), ?_⟩
      rw [pow_succ', Module.End.mul_apply, hw, map_add, map_sub, map_smul, map_smul, hdxδ, hdx,
        hdy, hF (m + 2)]
      simp only [mul_add, mul_smul_comm, smul_add]
      push_cast
      module
  obtain ⟨w, hw⟩ := key (p - 2)
  have hp : p - 2 + 2 = p := by have := (Fact.out : p.Prime).two_le; omega
  have hp' : p - 2 + 1 = p - 1 := by omega
  rw [hp, hp', A.isPDGAlgebra.pow_eq_zero, LinearMap.zero_apply] at hw
  have h0 := congrArg (fun z => coeff (Finsupp.single (leftStrand j) (p - 1))
    (strandRepHom k n (φ.symm z) 1)) hw
  simp only [map_zero, LinearMap.zero_apply, map_add, map_sub, map_smul, map_mul, map_pow,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply,
    hx, hy, hδ, AlgEquiv.symm_apply_apply, rep_crossing_one, smul_zero, zero_sub,
    strandRepHom_dot, LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, mul_one,
    coeff_zero, coeff_add, coeff_neg, coeff_smul, coeff_X_mul'] at h0
  classical
  have hne : leftStrand j ≠ rightStrand j := by simp [leftStrand, rightStrand, Fin.ext_iff]
  rw [if_neg (by simp [hne]), add_zero, coeff_X_pow, if_pos rfl,
    smul_eq_mul, mul_one, eq_comm, neg_eq_zero, Finset.prod_eq_zero_iff] at h0
  obtain ⟨i, -, hi⟩ := h0
  have ha : a = ((i : ℤ) - 1 : ℤ) := by push_cast; linear_combination -hi
  rw [ha, ← map_intCast (ZMod.castHom dvd_rfl k), ← map_pow, ZMod.pow_card]

/-- A parameter outside the prime field gives no p-DG nilHecke algebra. -/
theorem not_exists_isNilHeckePDG {n : ℕ} (j : Fin (n - 1)) {a : k} (ha : a ^ p ≠ a) :
    ¬ ∃ (A : PDG.Alg k p 2) (φ : StrandAlgebra k n ≃ₐ[k] A.carrier), IsNilHeckePDG a A φ :=
  fun ⟨_, _, h⟩ => ha (param_pow_eq j h)

omit [Fact p.Prime] [CharP k p] in
/-- Neighbouring coefficients differ by the parameter, as the generator `1` is killed by every
crossing. -/
theorem coeff_succ {n : ℕ} (j : Fin (n - 1)) {a : k} {A : PDG.Alg k p 2}
    {φ : StrandAlgebra k n ≃ₐ[k] A.carrier} (hA : IsNilHeckePDG a A φ) {α : Fin n → k}
    {P : PDG.Mod A} {e : P.carrier ≃ₗ[k] MvPolynomial (Fin n) k}
    (h : IsPolynomialModule φ α P e) : α (rightStrand j) = α (leftStrand j) + a := by
  have hne : leftStrand j ≠ rightStrand j := by simp [leftStrand, rightStrand, Fin.ext_iff]
  have hX : (X (leftStrand j) - X (rightStrand j) : MvPolynomial (Fin n) k) ≠ 0 :=
    sub_ne_zero.2 fun h' => hne (X_injective h')
  set v := e.symm 1 with hv
  have hev : e v = 1 := e.apply_symm_apply 1
  have h1 : e (φ (crossing k j) • v) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hX
    rw [h.crossing_smul, hev, map_one, sub_self]
  have hl := congrArg e (P.leibniz (φ (crossing k j)) v)
  rw [map_add, h.d_eq, h1, map_zero, mul_zero, add_zero, hA.d_crossing] at hl
  have h2 : (X (leftStrand j) - X (rightStrand j)) * e (φ (crossing k j) • P.d v) =
      C (α (leftStrand j) - α (rightStrand j)) *
        (X (leftStrand j) - X (rightStrand j)) := by
    classical
    rw [h.crossing_smul, h.d_eq, hev, map_add, map_mul, map_sum]
    simp only [Derivation.map_one_eq_zero, map_zero, map_one, zero_add, mul_one, map_mul, rename_C,
      rename_X]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_add (leftStrand j) (rightStrand j) hne]
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, map_sub]
      ring
    · intro i _ hi
      rw [Equiv.swap_apply_of_ne_of_ne hi.1 hi.2, sub_self]
    all_goals exact fun h' => absurd (Finset.mem_univ _) h'
  rw [mul_comm (C _) (X _ - X _)] at h2
  rw [mul_left_cancel₀ hX h2] at hl
  simp only [map_add, map_sub, map_smul, map_mul, AlgEquiv.commutes, add_smul, sub_smul, mul_smul,
    smul_assoc, h1, h.dot_smul, mul_zero, smul_zero, sub_zero, add_zero, algebraMap_smul,
    hev] at hl
  have := congrArg (coeff 0) hl
  simp at this
  linear_combination this

/-- The coefficients lie in the prime field, as `∂ ^ p` kills the generator `1`. -/
theorem coeff_pow_eq {n : ℕ} {A : PDG.Alg k p 2} {φ : StrandAlgebra k n ≃ₐ[k] A.carrier}
    {α : Fin n → k} {P : PDG.Mod A} {e : P.carrier ≃ₗ[k] MvPolynomial (Fin n) k}
    (h : IsPolynomialModule φ α P e) (i : Fin n) : α i ^ p = α i := by
  classical
  let ψ : MvPolynomial (Fin n) k →ₐ[k] Polynomial k :=
    aeval fun i' => if i' = i then Polynomial.X else 0
  have hψX : ∀ i', ψ (X i') = if i' = i then Polynomial.X else 0 := fun i' => aeval_X _ _
  have hψC : ∀ c, ψ (C c) = Polynomial.C c := fun c => aeval_C _ _
  have hψD : ∀ f, ψ (mkDerivation k (fun i : Fin n => (X i : MvPolynomial (Fin n) k) ^ 2) f) =
      Polynomial.X ^ 2 * Polynomial.derivative (ψ f) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c => simp [hψC]
    | add f g hf hg => simp [hf, hg, mul_add]
    | mul_X f i' hf =>
      simp only [Derivation.leibniz, smul_eq_mul, mkDerivation_X, map_add, map_mul, map_pow, hf,
        Polynomial.derivative_mul, hψX]
      split_ifs <;> simp
      ring
  have hψL : ψ (∑ i' : Fin n, C (α i') * X i') = Polynomial.C (α i) * Polynomial.X := by
    simp [hψC, hψX, map_sum]
  have key : ∀ m : ℕ, ψ (e ((P.d ^ m) (e.symm 1))) =
      Polynomial.C (∏ r ∈ Finset.range m, ((r : k) + α i)) * Polynomial.X ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, h.d_eq, map_add, map_mul, hψD, hψL, ih,
        Finset.prod_range_succ, Polynomial.derivative_C_mul_X_pow]
      simp only [map_mul, map_add]
      cases m with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Polynomial.C_eq_natCast]
        ring
  have h0 := key p
  rw [P.pow_eq_zero, LinearMap.zero_apply, map_zero, map_zero, eq_comm, mul_eq_zero,
    Polynomial.C_eq_zero, Finset.prod_eq_zero_iff] at h0
  obtain ⟨r, -, hr⟩ := h0.resolve_right (pow_ne_zero _ Polynomial.X_ne_zero)
  rw [eq_neg_of_add_eq_zero_right hr, ← Int.cast_natCast, ← Int.cast_neg,
    ← map_intCast (ZMod.castHom dvd_rfl k), ← map_pow, ZMod.pow_card]

omit [Fact p.Prime] [CharP k p] in
/-- The coefficients are not free: those that vanish on two neighbouring strands make no polynomial
module over the parameter `1`. -/
theorem not_isPolynomialModule_zero {n : ℕ} (j : Fin (n - 1)) {A : PDG.Alg k p 2}
    {φ : StrandAlgebra k n ≃ₐ[k] A.carrier} (hA : IsNilHeckePDG 1 A φ) (P : PDG.Mod A)
    (e : P.carrier ≃ₗ[k] MvPolynomial (Fin n) k) : ¬ IsPolynomialModule φ 0 P e := fun h => by
  simpa using coeff_succ j hA h

/-- On two strands over `F_2(t)` the parameter `t` gives no p-DG algebra. -/
theorem ratFunc_not_exists_isNilHeckePDG :
    ¬ ∃ (A : PDG.Alg (RatFunc (ZMod 2)) 2 2)
      (φ : StrandAlgebra (RatFunc (ZMod 2)) 2 ≃ₐ[RatFunc (ZMod 2)] A.carrier),
      IsNilHeckePDG RatFunc.X A φ := by
  have : CharP (RatFunc (ZMod 2)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (RatFunc (ZMod 2))).injective 2
  refine not_exists_isNilHeckePDG (0 : Fin 1) fun h => ?_
  rw [← RatFunc.algebraMap_X, ← map_pow] at h
  have h' := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective _ h)
  simp at h'

/-- From `p` strands on some balanced coefficient is `1` and the polynomials are contractible as a
`p`-complex. -/
theorem balanced_contractible {n : ℕ} (hn : p ≤ n) :
    (∃ t : Fin n, ((t : ℕ) : k) + 1 - (n : k) = 1) ∧
      PDG.IsNullHomotopic k (M := balancedPoly k p n) (N := balancedPoly k p n) fun v => v := by
  obtain ⟨b, hb, hb1⟩ := exists_dotSquareD_eq_one k p n hn
  refine ⟨⟨⟨n - p, by have := (Fact.out : p.Prime).pos; omega⟩, ?_⟩,
    PDG.isNullHomotopic_id_of_d_eq_one hb hb1 _⟩
  simp [Nat.cast_sub hn]

omit [CharP k p] in
/-- With all coefficients zero the polynomials are not contractible: `1` is a cycle with nothing
below it. -/
theorem not_contractible_of_coeff_zero {n : ℕ} {A : PDG.Alg k p 2}
    {φ : StrandAlgebra k n ≃ₐ[k] A.carrier} {P : PDG.Mod A}
    {e : P.carrier ≃ₗ[k] MvPolynomial (Fin n) k} (h : IsPolynomialModule φ 0 P e) :
    ¬ PDG.IsNullHomotopic k (M := P) (N := P) fun v => v := by
  rintro ⟨f, hf, hs⟩
  have hd : P.d (e.symm 1) = 0 := e.injective (by rw [h.d_eq]; simp)
  have hp : ∀ m, 0 < m → (P.d ^ m) (e.symm 1) = 0 := fun m hm => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [pow_succ, Module.End.mul_apply, hd, map_zero]
  have hdeg : e.symm 1 ∈ P.grading (-(n.choose 2 : ℤ)) := (h.mem_grading _ _).2 fun b hb => by
    rw [LinearEquiv.apply_symm_apply] at hb
    obtain rfl : b = 0 := by simpa [mem_support_iff, coeff_one, eq_comm] using hb
    simp
  have hf0 : e (f (e.symm 1)) = 0 := by
    ext b
    by_contra hb
    have := (h.mem_grading _ _).1 (hf _ _ hdeg) b (by simpa [mem_support_iff] using hb)
    have h2 : (0 : ℤ) ≤ b.sum fun _ r => (r : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
    have := (Fact.out : p.Prime).two_le
    omega
  have h1 := hs (e.symm 1)
  rw [Finset.sum_eq_zero fun i hi => ?_] at h1
  · simpa using congrArg e h1
  · rcases (p - 1 - i).eq_zero_or_pos with h0 | h0
    · rw [h0, pow_zero, Module.End.one_apply,
        show f (e.symm 1) = 0 from e.map_eq_zero_iff.1 hf0, map_zero]
    · rw [hp _ h0, map_zero, map_zero]
omit [Fact p.Prime] [CharP k p] in
/-- With coefficients that rise by `a` the differential of the algebra is the commutator with the
twisted derivation. -/
theorem commutator_eq {n : ℕ} {a : k} {A : PDG.Alg k p 2}
    {φ : StrandAlgebra k n ≃ₐ[k] A.carrier} (hA : IsNilHeckePDG a A φ) {α : Fin n → k}
    (h : ∀ j : Fin (n - 1), α (rightStrand j) = α (leftStrand j) + a) (x : StrandAlgebra k n) :
    twistOp α * strandRepHom k n x - strandRepHom k n x * twistOp α =
      strandRepHom k n ((φ.symm.toLinearMap ∘ₗ A.d ∘ₗ φ.toLinearMap) x) := by
  refine twistOp_commutator_strandRepHom h (fun u v => ?_) (fun i => ?_) (fun j => ?_) x
  · simp [A.isPDGAlgebra.leibniz (φ u) (φ v)]
  · simp [hA.d_dot i]
  · simp [hA.d_crossing j]

omit [Fact p.Prime] [CharP k p] in
/-- The iterates of the differential are those of the twisted derivation. -/
theorem e_d_pow {n : ℕ} {A : PDG.Alg k p 2} {φ : StrandAlgebra k n ≃ₐ[k] A.carrier}
    {α : Fin n → k} {P : PDG.Mod A} {e : P.carrier ≃ₗ[k] MvPolynomial (Fin n) k}
    (hP : IsPolynomialModule φ α P e) (j : ℕ) (v : P.carrier) :
    e ((P.d ^ j) v) = (twistOp α ^ j) (e v) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, hP.d_eq, ← twistOp_apply, ih, pow_succ',
      Module.End.mul_apply]

omit [Fact p.Prime] in
/-- The coefficients of a polynomial module are in the prime field. -/
theorem coeff_natCast {n : ℕ} {A : PDG.Alg k p 2} {φ : StrandAlgebra k n ≃ₐ[k] A.carrier}
    {α : Fin n → k} {P : PDG.Mod A} {e : P.carrier ≃ₗ[k] MvPolynomial (Fin n) k}
    (hP : IsPolynomialModule φ α P e) (i : Fin n) : ∃ c : ℕ, α i = c := by
  exact exists_natCast_eq_of_twistOp_pow p
    (LinearMap.ext fun Q => by simpa [P.pow_eq_zero] using (e_d_pow hP p (e.symm Q)).symm) i

omit [Fact p.Prime] [CharP k p] in
/-- The twisted derivation has degree `2`. -/
theorem twistOp_mem {n : ℕ} (α : Fin n → k) {i : ℤ}
    {Q : MvPolynomial (Fin n) k} (hQ : Q ∈ balancedGrading k n i) :
    twistOp α Q ∈ balancedGrading k n (i + 2) := by
  have h : twistOp α Q = balancedD k n Q +
      (∑ l, C (α l - (((l : ℕ) : k) + 1 - (n : k))) * X l) * Q := by
    simp only [twistOp_apply, balancedD, LinearMap.add_apply, LinearMap.mulLeft_apply,
      Derivation.coeFn_coe, map_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [h]
  refine add_mem (balancedD_mem k n hQ) ?_
  change IsWeightedHomogeneous (fun _ : Fin n => (2 : ℤ)) _ _
  rw [show i + 2 + (n.choose 2 : ℤ) = 2 + (i + n.choose 2) by ring]
  exact IsWeightedHomogeneous.mul
    (IsWeightedHomogeneous.sum (Finset.univ : Finset (Fin n))
      (fun l => C (α l - (((l : ℕ) : k) + 1 - (n : k))) * X l) 2 fun l _ => by
        have := (isWeightedHomogeneous_C (fun _ : Fin n => (2 : ℤ))
          (α l - (((l : ℕ) : k) + 1 - (n : k)))).mul
          (isWeightedHomogeneous_X k (fun _ : Fin n => (2 : ℤ)) l)
        rwa [zero_add] at this) hQ

/-- The polynomials with twisted differential as a module over `(NH_n, ∂_a)`. -/
abbrev twistPoly {n : ℕ} {a : k} {A : PDG.Alg k p 2} {φ : StrandAlgebra k n ≃ₐ[k] A.carrier}
    (hA : IsNilHeckePDG a A φ) (α : Fin n → k)
    (ha : ∀ j : Fin (n - 1), α (rightStrand j) = α (leftStrand j) + a)
    (hc : ∀ i, ∃ c : ℕ, α i = c) : PDG.Mod A :=
  letI : Module A.carrier (MvPolynomial (Fin n) k) :=
    Module.compHom _ ((strandRepHom k n).comp φ.symm.toAlgHom).toRingHom
  haveI : IsScalarTower k A.carrier (MvPolynomial (Fin n) k) :=
    ⟨fun c x Q => LinearMap.congr_fun
      (map_smul ((strandRepHom k n).comp φ.symm.toAlgHom) c x) Q⟩
  { carrier := MvPolynomial (Fin n) k
    grading := balancedGrading k n
    d := twistOp α
    isInternal := isInternal_balancedGrading k n
    smul_mem := fun _ _ x Q hx hQ => by
      show strandRepHom k n (φ.symm x) Q ∈ _
      refine strandRepHom_mem k n ?_ hQ
      rw [hA.grading_eq] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      simpa using hy
    map_mem := fun _ _ hQ => twistOp_mem α hQ
    leibniz := fun x Q => by
      have h := LinearMap.congr_fun (commutator_eq hA ha (φ.symm x)) Q
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.comp_apply,
        AlgEquiv.toLinearMap_apply, AlgEquiv.apply_symm_apply] at h
      show twistOp α (strandRepHom k n (φ.symm x) Q) =
        strandRepHom k n (φ.symm (A.d x)) Q + strandRepHom k n (φ.symm x) (twistOp α Q)
      rw [← h, sub_add_cancel]
    pow_eq_zero := twistOp_pow_eq_zero p α hc }

/-- A module `P_n(α)` over `(NH_n, ∂_a)` exists exactly when `α` rises by `a` from strand to strand
and lies in the prime field. -/
theorem exists_isPolynomialModule_iff {n : ℕ} {a : k} {A : PDG.Alg k p 2}
    {φ : StrandAlgebra k n ≃ₐ[k] A.carrier} (hA : IsNilHeckePDG a A φ) (α : Fin n → k) :
    (∃ (P : PDG.Mod A) (e : P.carrier ≃ₗ[k] MvPolynomial (Fin n) k),
        IsPolynomialModule φ α P e) ↔
      (∀ j : Fin (n - 1), α (rightStrand j) = α (leftStrand j) + a) ∧ ∀ i, ∃ c : ℕ, α i = c := by
  refine ⟨fun ⟨P, e, hP⟩ => ⟨fun j => coeff_succ j hA hP, coeff_natCast hP⟩, fun ⟨ha, hc⟩ => ?_⟩
  refine ⟨twistPoly hA α ha hc, LinearEquiv.refl k _, fun i (v : MvPolynomial (Fin n) k) => ?_,
    fun j (v : MvPolynomial (Fin n) k) => ?_, fun (v : MvPolynomial (Fin n) k) => ?_,
    fun d (v : MvPolynomial (Fin n) k) => balancedPoly_grading_iff k n d v⟩
  · show strandRepHom k n (φ.symm (φ (dot k i))) v = X i * v
    rw [AlgEquiv.symm_apply_apply, strandRepHom_dot]
    rfl
  · show _ * strandRepHom k n (φ.symm (φ (crossing k j))) v = v - _
    rw [AlgEquiv.symm_apply_apply]
    exact strandRepHom_crossing j v
  · show twistOp α v = _
    exact twistOp_apply α v

omit [Fact p.Prime] [CharP k p] in
/-- With coefficient `1` the powers of the twisted derivation on the monomials of one variable. -/
theorem twistOp_one_pow_X (j m : ℕ) :
    (twistOp (fun _ : Fin 1 => (1 : k)) ^ j) (X 0 ^ m) =
      C (∏ r ∈ Finset.range j, ((m : k) + 1 + r)) * X 0 ^ (m + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, twistOp_apply, Fin.sum_univ_one, Derivation.leibniz,
      Derivation.leibniz_pow, mkDerivation_X, derivation_C, smul_zero, add_zero, smul_eq_mul,
      smul_eq_mul, nsmul_eq_mul, Finset.prod_range_succ, map_mul, map_add, map_add, map_natCast,
      map_natCast, map_one]
    rcases Nat.eq_zero_or_pos (m + j) with h | h
    · obtain ⟨rfl, rfl⟩ : m = 0 ∧ j = 0 := by omega
      simp
    · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le h
      rw [← add_assoc m j 1, hi]
      simp only [Nat.succ_eq_add_one, zero_add, Nat.add_sub_cancel_left, Nat.cast_add, Nat.cast_one]
      have hc : (m : MvPolynomial (Fin 1) k) + j = 1 + i := by
        exact_mod_cast congrArg (Nat.cast : ℕ → MvPolynomial (Fin 1) k) hi
      linear_combination (-(C (∏ r ∈ Finset.range j, ((m : k) + 1 + r)) * X 0 ^ (1 + i + 1))) * hc

/-- On one strand the module of coefficient `α` is contractible as a p-complex exactly when
`α = 1`. -/
theorem contractible_iff {A : PDG.Alg k p 2} {φ : StrandAlgebra k 1 ≃ₐ[k] A.carrier}
    {α : Fin 1 → k} {P : PDG.Mod A} {e : P.carrier ≃ₗ[k] MvPolynomial (Fin 1) k}
    (hP : IsPolynomialModule φ α P e) :
    PDG.IsNullHomotopic k (M := P) (N := P) (fun v => v) ↔ α 0 = 1 := by
  have hp : p.Prime := Fact.out
  have hα : α = fun _ => α 0 := funext fun i => by rw [Subsingleton.elim i 0]
  have hneg : ∀ d < 0, ∀ v ∈ P.grading d, v = 0 := fun d hd v hv => e.injective (by
    rw [map_zero, ← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro b hb
    have := (hP.mem_grading d v).1 hv b hb
    simp [Finsupp.sum_fintype] at this
    omega)
  constructor
  · rintro ⟨h, hdeg, hh⟩
    obtain ⟨c, hc⟩ := coeff_natCast hP 0
    have h0 : e.symm 1 ∈ P.grading 0 := (hP.mem_grading _ _).2 fun b hb => by
      rw [LinearEquiv.apply_symm_apply] at hb
      obtain rfl : b = 0 := by simpa [mem_support_iff, coeff_one, eq_comm] using hb
      simp
    have hmem : ∀ j : ℕ, (P.d ^ j) (e.symm 1) ∈ P.grading (2 * j) := by
      intro j
      induction j with
      | zero => simpa using h0
      | succ j ih =>
        rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, mul_add, mul_one]
        exact P.map_mem _ _ ih
    have hd1 : (P.d ^ (p - 1)) (e.symm 1) ≠ 0 := fun hz => by
      have h1 := hh (e.symm 1)
      rw [Finset.sum_eq_single 0] at h1
      · simp only [pow_zero, Nat.sub_zero, hz, map_zero] at h1
        simpa using congrArg e h1
      · intro i hi h0
        rw [hneg _ _ _ (hdeg _ _ (hmem (p - 1 - i))), map_zero]
        have := Finset.mem_range.1 hi
        have : 0 < i := Nat.pos_of_ne_zero h0
        push_cast [show i ≤ p - 1 by omega, show 1 ≤ p by omega]
        omega
      · exact fun h => absurd (Finset.mem_range.2 hp.pos) h
    have hprod : ∏ r ∈ Finset.range (p - 1), (α 0 + r) ≠ 0 := fun hz => hd1 (e.injective (by
      rw [e_d_pow hP, LinearEquiv.apply_symm_apply, hα, twistOp_pow_one_fin_one, hz, map_zero,
        zero_mul, map_zero]))
    let r := (p - c % p) % p
    have hr : α 0 + (r : k) = 0 := by
      rw [hc, ← Nat.cast_add, CharP.cast_eq_zero_iff k p, Nat.dvd_iff_mod_eq_zero, Nat.add_mod,
        Nat.mod_mod, Nat.add_mod_mod, Nat.add_sub_cancel' (Nat.mod_lt _ hp.pos).le, Nat.mod_self]
    have : r = p - 1 := by
      by_contra hne
      refine hprod (Finset.prod_eq_zero (Finset.mem_range.2 ?_) hr)
      have := Nat.mod_lt (p - c % p) hp.pos
      omega
    rw [this, Nat.cast_sub hp.one_le, CharP.cast_eq_zero k p, Nat.cast_one, zero_sub,
      ← sub_eq_add_neg, sub_eq_zero] at hr
    exact hr
  · intro h1
    rw [h1] at hα
    let B := basisMonomials (Fin 1) k
    let g : MvPolynomial (Fin 1) k →ₗ[k] MvPolynomial (Fin 1) k :=
      B.constr k fun b => if p ∣ b 0 + 1 then -(X 0 ^ (b 0 + 1 - p)) else 0
    have hB : ∀ b, B b = X 0 ^ b 0 := fun b => by
      rw [X_pow_eq_monomial, coe_basisMonomials]
      exact congrArg (fun x => monomial x (1 : k)) (Finsupp.unique_single b)
    have hg : ∀ m : ℕ, g (X 0 ^ m) = if p ∣ m + 1 then -(X 0 ^ (m + 1 - p)) else 0 := fun m => by
      have h := hB (Finsupp.single 0 m)
      rw [Finsupp.single_eq_same] at h
      rw [← h, Module.Basis.constr_basis, Finsupp.single_eq_same]
    have hw : -(((p - 1).factorial : k)) = 1 := by
      have := congrArg (ZMod.castHom dvd_rfl k) (ZMod.wilsons_lemma p)
      rw [map_natCast, map_neg, map_one] at this
      rw [this, neg_neg]
    have key : (∑ i ∈ Finset.range p, twistOp (fun _ : Fin 1 => (1 : k)) ^ i * g *
        twistOp (fun _ : Fin 1 => (1 : k)) ^ (p - 1 - i)) = 1 := by
      refine B.ext fun b => ?_
      generalize hm : b 0 = m
      rw [hB, hm, LinearMap.sum_apply, Module.End.one_apply]
      have hs := Nat.mod_lt m hp.pos
      have hm' := Nat.div_add_mod m p
      rw [Finset.sum_eq_single (m % p)]
      · rw [Module.End.mul_apply, Module.End.mul_apply, twistOp_one_pow_X, ← smul_eq_C_mul,
          map_smul, hg, if_pos ⟨m / p + 1, by rw [mul_add, mul_one]; omega⟩, map_smul, map_neg,
          twistOp_one_pow_X, ← smul_eq_C_mul, smul_neg, smul_smul, ← neg_smul,
          show m + (p - 1 - m % p) + 1 - p + m % p = m by omega]
        convert one_smul k (X 0 ^ m : MvPolynomial (Fin 1) k) using 2
        have hcast : ((m + (p - 1 - m % p) + 1 - p : ℕ) : k) = 0 := by
          rw [show m + (p - 1 - m % p) + 1 - p = p * (m / p) by omega, Nat.cast_mul,
            CharP.cast_eq_zero k p, zero_mul]
        have hcm : (m : k) = ((m % p : ℕ) : k) := by
          conv_lhs => rw [← hm', Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero k p, zero_mul,
            zero_add]
        refine Eq.trans ?_ hw
        rw [hcast, ← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod, hcm,
          show p - 1 = m % p + (p - 1 - m % p) by omega, Finset.prod_range_add,
          Nat.add_sub_cancel_left, mul_comm]
        refine congrArg Neg.neg (congrArg₂ (· * ·) ?_ ?_) <;>
          exact Finset.prod_congr rfl fun r _ => by push_cast; ring
      · intro i hi hne
        rw [Module.End.mul_apply, Module.End.mul_apply, twistOp_one_pow_X, ← smul_eq_C_mul,
          map_smul, hg, if_neg, smul_zero, map_zero]
        intro hdvd
        have hi' := Finset.mem_range.1 hi
        have hd : (m + p - i) % p = 0 :=
          Nat.mod_eq_zero_of_dvd ((show m + (p - 1 - i) + 1 = m + p - i by omega) ▸ hdvd)
        rcases lt_or_gt_of_ne hne with h | h
        · rw [show m + p - i = (m % p - i) + p * (m / p + 1) by rw [mul_add, mul_one]; omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hd
          omega
        · rw [show m + p - i = (m % p + p - i) + p * (m / p) by omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hd
          omega
      · exact fun h => absurd (Finset.mem_range.2 hs) h
    refine ⟨(e.symm.toLinearMap ∘ₗ g) ∘ₗ e.toLinearMap, fun d v hv => ?_, fun v => e.injective ?_⟩
    · have hv' := (hP.mem_grading d v).1 hv
      show e.symm (g (e v)) ∈ _
      rw [← support_sum_monomial_coeff (e v), map_sum, map_sum]
      refine sum_mem fun b hb => ?_
      have hd := hv' b hb
      rw [show monomial b (coeff b (e v)) = coeff b (e v) • monomial b (1 : k) by
        rw [smul_monomial, smul_eq_mul, mul_one], map_smul, map_smul]
      refine Submodule.smul_mem _ _ ?_
      rw [show monomial b (1 : k) = X 0 ^ b 0 from hB b, hg]
      split_ifs with hdvd
      · rw [map_neg]
        refine neg_mem ((hP.mem_grading _ _).2 fun b' hb' => ?_)
        classical
        rw [LinearEquiv.apply_symm_apply, X_pow_eq_monomial, support_monomial,
          if_neg one_ne_zero, Finset.mem_singleton] at hb'
        subst hb'
        have := Nat.le_of_dvd (by omega) hdvd
        simp [Finsupp.sum_fintype] at hd ⊢
        omega
      · simp
    · have h := LinearMap.congr_fun key (e v)
      rw [map_sum]
      simp only [LinearMap.sum_apply, Module.End.mul_apply, Module.End.one_apply] at h
      refine h.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
      simp [e_d_pow hP, hα]

omit [Fact p.Prime] [CharP k p] in
/-- By locality a homomorphism of algebras that sends the generators of `NH_n` to those that lie
`o` strands to the right in a larger p-DG nilHecke algebra respects differentials and degrees. -/
theorem shift_respects {n N o : ℕ} {a : k} {A C : PDG.Alg k p 2}
    {φA : StrandAlgebra k n ≃ₐ[k] A.carrier} {φC : StrandAlgebra k N ≃ₐ[k] C.carrier}
    (hA : IsNilHeckePDG a A φA) (hC : IsNilHeckePDG a C φC) (F : A.carrier →ₐ[k] C.carrier)
    (hd : ∀ i : Fin n, ∀ i' : Fin N, (i' : ℕ) = o + i → F (φA (dot k i)) = φC (dot k i'))
    (hc : ∀ j : Fin (n - 1), ∀ j' : Fin (N - 1), (j' : ℕ) = o + j →
      F (φA (crossing k j)) = φC (crossing k j')) (h : o + n ≤ N) :
    (∀ x, C.d (F x) = F (A.d x)) ∧ ∀ d, ∀ x ∈ A.grading d, F x ∈ C.grading d := by
  let G := φC.symm.toAlgHom.comp (F.comp φA.toAlgHom)
  have hG : G = strandShift k n N o h := by
    refine AlgHom.ext_of_adjoin_eq_top (adjoin_range_dot_union_range_crossing k n) ?_
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · simp [G, strandShift_dot, hd i (blockStrand n N o h i) rfl]
    · simp [G, strandShift_crossing, hc j (blockCrossing n N o h j) rfl]
  have hF : ∀ y, F (φA y) = φC (strandShift k n N o h y) := fun y => by
    rw [← hG]
    simp [G]
  refine ⟨fun x => ?_, fun d x hx => ?_⟩
  · obtain ⟨y, rfl⟩ := φA.surjective x
    have hgen : ∀ g ∈ Set.range (dot k) ∪ Set.range (crossing k (n := n)),
        C.d ((F.comp φA.toAlgHom) g) =
          (F.comp φA.toAlgHom) ((φA.symm.toLinearMap ∘ₗ A.d ∘ₗ φA.toLinearMap) g) := by
      rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · simp [hF, strandShift_dot, hA.d_dot, hC.d_dot]
      · simp [hF, strandShift_crossing, strandShift_dot, hA.d_crossing, hC.d_crossing,
          leftStrand_blockCrossing, rightStrand_blockCrossing]
    simpa using Algebra.map_derivation_eq_of_adjoin_eq_top
      (adjoin_range_dot_union_range_crossing k n)
      (DA := φA.symm.toLinearMap ∘ₗ A.d ∘ₗ φA.toLinearMap)
      (fun u v => by simp [A.isPDGAlgebra.leibniz (φA u) (φA v)]) C.isPDGAlgebra.leibniz
      (F.comp φA.toAlgHom) hgen y
  · rw [hA.grading_eq] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    show F (φA y) ∈ _
    rw [hF, hC.grading_eq]
    exact Submodule.mem_map_of_mem (strandShift_mem k h hy)

omit [Fact p.Prime] [CharP k p] in
/-- The values on generators and locality give the juxtaposition: a homomorphism of algebras with
those values respects the differentials and the degrees. -/
theorem juxtaposition_respects {n m : ℕ} {a : k} {A B C : PDG.Alg k p 2}
    {φA : StrandAlgebra k n ≃ₐ[k] A.carrier} {φB : StrandAlgebra k m ≃ₐ[k] B.carrier}
    {φC : StrandAlgebra k (n + m) ≃ₐ[k] C.carrier} (hA : IsNilHeckePDG a A φA)
    (hB : IsNilHeckePDG a B φB) (hC : IsNilHeckePDG a C φC)
    (F : A.carrier ⊗[k] B.carrier →ₐ[k] C.carrier)
    (hdl : ∀ i, F (φA (dot k i) ⊗ₜ 1) = φC (dot k (Fin.castAdd m i)))
    (hcl : ∀ j : Fin (n - 1), ∀ j' : Fin (n + m - 1), (j' : ℕ) = j →
      F (φA (crossing k j) ⊗ₜ 1) = φC (crossing k j'))
    (hdr : ∀ i, F (1 ⊗ₜ φB (dot k i)) = φC (dot k (Fin.natAdd n i)))
    (hcr : ∀ j : Fin (m - 1), ∀ j' : Fin (n + m - 1), (j' : ℕ) = n + j →
      F (1 ⊗ₜ φB (crossing k j)) = φC (crossing k j')) :
    (∀ x y, C.d (F (x ⊗ₜ y)) = F (A.d x ⊗ₜ y + x ⊗ₜ B.d y)) ∧
      ∀ i j, ∀ x ∈ A.grading i, ∀ y ∈ B.grading j, F (x ⊗ₜ y) ∈ C.grading (i + j) := by
  have hl := shift_respects (o := 0) hA hC (F.comp Algebra.TensorProduct.includeLeft)
    (fun i i' h => (hdl i).trans (congrArg (fun l => φC (dot k l)) (Fin.ext (by simp [h]))))
    (fun j j' h => hcl j j' (by omega)) (by omega)
  have hr := shift_respects (o := n) hB hC (F.comp Algebra.TensorProduct.includeRight)
    (fun i i' h => (hdr i).trans (congrArg (fun l => φC (dot k l)) (Fin.ext (by simp [h]))))
    (fun j j' h => hcr j j' h) le_rfl
  have e : ∀ x y, F (x ⊗ₜ[k] y) = F (x ⊗ₜ 1) * F (1 ⊗ₜ y) := fun x y => by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  refine ⟨fun x y => ?_, fun i j x hx y hy => ?_⟩
  · have h1 : C.d (F (x ⊗ₜ 1)) = F (A.d x ⊗ₜ 1) := hl.1 x
    have h2 : C.d (F (1 ⊗ₜ y)) = F (1 ⊗ₜ B.d y) := hr.1 y
    rw [e, C.isPDGAlgebra.leibniz, h1, h2, map_add, e (A.d x) y, e x (B.d y)]
  · rw [e]
    exact C.isPDGAlgebra.graded.mul_mem (hl.2 i x hx) (hr.2 j y hy)

end NilHeckePDGSanity

end
