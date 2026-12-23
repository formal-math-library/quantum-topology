import Canon.Lemmas.Soergel.Singular.PiPiece
import Canon.Lemmas.Soergel.Singular.PolynomialAction
import Canon.Soergel.Singular.Basic
import Canon.Soergel.Tensor
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.TensorProduct.Quotient

/-!
# Tests for complexes of graded bimodules over weighted polynomial rings

With all weights two the notion is the complexes of bimodules over a polynomial ring, with the
same tensor product and the same regular bimodule; the weights, the pieces, the two actions, the
differential and the balance of the tensor product are tested on examples. The two-term complex of
multiplication by a variable has a differential that is not zero, the ring tensored with itself is
the ring, and in the product of two copies of the two-term complex the sign is computed.  The
tensor product of two bimodules is Mathlib's over the middle ring.
-/

noncomputable section

namespace Soergel.SingularBasicSanity

open TensorProduct

variable {k : Type} [CommRing k] {n : ℕ}

/-- A complex of bimodules over the polynomial ring, with all weights two. -/
def ofBimodule (M : BimoduleComplex k n) :
    GradedBimoduleComplex k (fun _ : Fin n => (2 : ℤ)) (fun _ : Fin n => (2 : ℤ)) :=
  { M with }

/-- A complex with all weights two as a complex of bimodules over the polynomial ring. -/
def toBimodule (M : GradedBimoduleComplex k (fun _ : Fin n => (2 : ℤ)) (fun _ : Fin n => (2 : ℤ))) :
    BimoduleComplex k n :=
  { M with }

/-- With all weights two the two notions are the same. -/
theorem toBimodule_ofBimodule (M : BimoduleComplex k n) :
    toBimodule (ofBimodule M) = M ∧
      ∀ N : GradedBimoduleComplex k (fun _ : Fin n => (2 : ℤ)) (fun _ : Fin n => (2 : ℤ)),
        ofBimodule (toBimodule N) = N :=
  ⟨rfl, fun _ => rfl⟩

/-- With all weights two the regular bimodules agree. -/
theorem regularGraded_eq_regular :
    regularGraded k (fun _ : Fin n => (2 : ℤ)) = ofBimodule (regular k n) := rfl

/-- With all weights two the tensor products agree: the same pieces, actions and differential. -/
theorem tensor_eq_tensor (M N : BimoduleComplex k n) (a b : ℤ) (i : Fin n)
    (t : (M.tensor N).carrier) :
    ((ofBimodule M).tensor (ofBimodule N)).piece a b = (M.tensor N).piece a b ∧
      ((ofBimodule M).tensor (ofBimodule N)).xl i t = (M.tensor N).xl i t ∧
      ((ofBimodule M).tensor (ofBimodule N)).xr i t = (M.tensor N).xr i t ∧
      ((ofBimodule M).tensor (ofBimodule N)).d t = (M.tensor N).d t :=
  ⟨(BimoduleComplex.tensorPiece_eq_map M N a b).symm, rfl, rfl, rfl⟩

/-- In the regular bimodule the unit has bidegree `(0, 0)` and a variable the degree of its
weight. -/
theorem regularGraded_degrees {ι : Type} (w : ι → ℤ) (i : ι) :
    (1 : MvPolynomial ι k) ∈ (regularGraded k w).piece 0 0 ∧
      (MvPolynomial.X i : MvPolynomial ι k) ∈ (regularGraded k w).piece (w i) 0 := by
  refine ⟨?_, ?_⟩
  · change (1 : MvPolynomial ι k) ∈
      if (0 : ℤ) = 0 then MvPolynomial.weightedHomogeneousSubmodule k w 0 else ⊥
    rw [if_pos rfl, MvPolynomial.mem_weightedHomogeneousSubmodule]
    exact MvPolynomial.isWeightedHomogeneous_one k w
  · change (MvPolynomial.X i : MvPolynomial ι k) ∈
      if (0 : ℤ) = 0 then MvPolynomial.weightedHomogeneousSubmodule k w (w i) else ⊥
    rw [if_pos rfl, MvPolynomial.mem_weightedHomogeneousSubmodule]
    exact MvPolynomial.isWeightedHomogeneous_X k w i

/-- A variable of weight three is not of degree two, and nothing but zero lies outside homological
degree zero. -/
theorem regularGraded_not_mem :
    (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ∉
        (regularGraded ℚ (fun _ : Fin 1 => (3 : ℤ))).piece 2 0 ∧
      (1 : MvPolynomial (Fin 1) ℚ) ∉ (regularGraded ℚ (fun _ : Fin 1 => (3 : ℤ))).piece 0 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · change (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ∈
      if (0 : ℤ) = 0 then MvPolynomial.weightedHomogeneousSubmodule ℚ _ 2 else ⊥ at h
    rw [if_pos rfl, MvPolynomial.mem_weightedHomogeneousSubmodule] at h
    have := h.inj_right (MvPolynomial.X_ne_zero (0 : Fin 1))
      (MvPolynomial.isWeightedHomogeneous_X ℚ (fun _ : Fin 1 => (3 : ℤ)) 0)
    norm_num at this
  · change (1 : MvPolynomial (Fin 1) ℚ) ∈ if (1 : ℤ) = 0 then
      MvPolynomial.weightedHomogeneousSubmodule ℚ (fun _ : Fin 1 => (3 : ℤ)) 0 else ⊥ at h
    rw [if_neg one_ne_zero, Submodule.mem_bot] at h
    exact one_ne_zero h

/-- A variable acts on the regular bimodule by multiplication from both sides, without
differential. -/
theorem regularGraded_actions {ι : Type} (w : ι → ℤ) (i : ι) (f : MvPolynomial ι k) :
    (regularGraded k w).xl i f = MvPolynomial.X i * f ∧
      (regularGraded k w).xr i f = MvPolynomial.X i * f ∧ (regularGraded k w).d f = (0 : MvPolynomial ι k) :=
  ⟨rfl, rfl, rfl⟩

/-- No complex on the polynomial ring in one variable with its grading by the weight three has
multiplication by the variable as an action of weight two: the weight is part of the notion. -/
theorem not_weight_two :
    ¬ ∀ a : ℤ, ∀ f ∈ (regularGraded ℚ (fun _ : Fin 1 => (3 : ℤ))).piece a 0,
        (regularGraded ℚ (fun _ : Fin 1 => (3 : ℤ))).xl 0 f ∈
          (regularGraded ℚ (fun _ : Fin 1 => (3 : ℤ))).piece (a + 2) 0 := fun h => by
  have h1 := h 0 (1 : MvPolynomial (Fin 1) ℚ) (regularGraded_degrees (k := ℚ) _ (0 : Fin 1)).1
  have h2 : (regularGraded ℚ (fun _ : Fin 1 => (3 : ℤ))).xl 0 (1 : MvPolynomial (Fin 1) ℚ) =
      (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) :=
    mul_one (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ)
  rw [h2, zero_add] at h1
  exact regularGraded_not_mem.1 h1

section Tensor

variable {ι κ μ : Type} {wl : ι → ℤ} {wm : κ → ℤ} {wr : μ → ℤ}
  (M : GradedBimoduleComplex k wl wm) (N : GradedBimoduleComplex k wm wr)

/-- A variable of the middle ring moves across the tensor sign. -/
theorem mkQ_xr_tmul (j : κ) (m : M.carrier) (m' : N.carrier) :
    (GradedBimoduleComplex.tensorKer M N).mkQ (M.xr j m ⊗ₜ[k] m') =
      (GradedBimoduleComplex.tensorKer M N).mkQ (m ⊗ₜ[k] N.xl j m') := by
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨j, m, m', rfl⟩

/-- The outer rings act on the outer factors. -/
theorem tensor_actions (i : ι) (j : μ) (m : M.carrier) (m' : N.carrier) :
    (M.tensor N).xl i ((GradedBimoduleComplex.tensorKer M N).mkQ (m ⊗ₜ[k] m')) =
        (GradedBimoduleComplex.tensorKer M N).mkQ (M.xl i m ⊗ₜ[k] m') ∧
      (M.tensor N).xr j ((GradedBimoduleComplex.tensorKer M N).mkQ (m ⊗ₜ[k] m')) =
        (GradedBimoduleComplex.tensorKer M N).mkQ (m ⊗ₜ[k] N.xr j m') :=
  ⟨rfl, rfl⟩

/-- Both degrees add up. -/
theorem tensor_degrees {a b a' b' : ℤ} {m : M.carrier} {m' : N.carrier} (hm : m ∈ M.piece a b)
    (hm' : m' ∈ N.piece a' b') :
    (GradedBimoduleComplex.tensorKer M N).mkQ (m ⊗ₜ[k] m') ∈
      (M.tensor N).piece (a + a') (b + b') :=
  ⟨_, GradedBimoduleComplex.tmul_mem_internalPiece M N hm hm' rfl rfl, rfl⟩

/-- The Leibniz rule with the sign of the homological degree of the first factor. -/
theorem tensor_leibniz {a b : ℤ} {m : M.carrier} (hm : m ∈ M.piece a b) (m' : N.carrier) :
    (M.tensor N).d ((GradedBimoduleComplex.tensorKer M N).mkQ (m ⊗ₜ[k] m')) =
      (GradedBimoduleComplex.tensorKer M N).mkQ (M.d m ⊗ₜ[k] m') +
        ((b.negOnePow : ℤ) : k) •
          (GradedBimoduleComplex.tensorKer M N).mkQ (m ⊗ₜ[k] N.d m') := by
  change (GradedBimoduleComplex.tensorKer M N).mkQ (M.d m ⊗ₜ[k] m' + M.sign m ⊗ₜ[k] N.d m') = _
  rw [map_add, M.sign_of_mem hm, ← TensorProduct.smul_tmul', map_smul]

/-- The rings are units of the tensor product: `m ↦ 1 ⊗ m` and `m ↦ m ⊗ 1` are bijective. -/
theorem unit_bijective :
    Function.Bijective (fun m : M.carrier => (GradedBimoduleComplex.tensorKer
        (regularGraded k wl) M).mkQ ((1 : MvPolynomial ι k) ⊗ₜ[k] m)) ∧
      Function.Bijective fun m : M.carrier => (GradedBimoduleComplex.tensorKer
        M (regularGraded k wm)).mkQ (m ⊗ₜ[k] (1 : MvPolynomial κ k)) :=
  ⟨(GradedBimoduleComplex.leftUnitEquiv M).bijective,
    (GradedBimoduleComplex.rightUnitEquiv M).bijective⟩

/-- The tensor product is associative: `(m ⊗ m') ⊗ p ↦ m ⊗ (m' ⊗ p)` is an isomorphism. -/
theorem exists_assoc_equiv {ν : Type} {wp : ν → ℤ} (P : GradedBimoduleComplex k wr wp) :
    ∃ e : ((M.tensor N).tensor P).carrier ≃ₗ[k] (M.tensor (N.tensor P)).carrier,
      ∀ (m : M.carrier) (m' : N.carrier) (p : P.carrier),
        e ((GradedBimoduleComplex.tensorKer (M.tensor N) P).mkQ
            ((GradedBimoduleComplex.tensorKer M N).mkQ (m ⊗ₜ[k] m') ⊗ₜ[k] p)) =
          (GradedBimoduleComplex.tensorKer M (N.tensor P)).mkQ
            (m ⊗ₜ[k] (GradedBimoduleComplex.tensorKer N P).mkQ (m' ⊗ₜ[k] p)) :=
  ⟨GradedBimoduleComplex.assocEquiv M N P, fun _ _ _ => rfl⟩

end Tensor

/-- Over a ring with a variable the balance is a proper relation: `x ⊗ 1 = 1 ⊗ x` in the square
of the regular bimodule although the tensors differ over the coefficients. -/
theorem tensor_balanced_square (w : Fin 1 → ℤ) :
    (GradedBimoduleComplex.tensorKer (regularGraded ℚ w) (regularGraded ℚ w)).mkQ
        ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ⊗ₜ[ℚ] (1 : MvPolynomial (Fin 1) ℚ)) =
      (GradedBimoduleComplex.tensorKer (regularGraded ℚ w) (regularGraded ℚ w)).mkQ
        ((1 : MvPolynomial (Fin 1) ℚ) ⊗ₜ[ℚ] (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ)) := by
  have h := mkQ_xr_tmul (regularGraded ℚ w) (regularGraded ℚ w) 0
    (1 : MvPolynomial (Fin 1) ℚ) (1 : MvPolynomial (Fin 1) ℚ)
  have h1 : (regularGraded ℚ w).xr 0 (1 : MvPolynomial (Fin 1) ℚ) =
      (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) :=
    mul_one (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ)
  have h2 : (regularGraded ℚ w).xl 0 (1 : MvPolynomial (Fin 1) ℚ) =
      (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) :=
    mul_one (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ)
  rwa [h1, h2] at h

section Examples

open MvPolynomial

variable {ι κ : Type}

/-! ### What the laws exclude -/

/-- A piece of a complex meets another one only in zero. -/
theorem eq_zero_of_mem_piece {wl : ι → ℤ} {wr : κ → ℤ} (M : GradedBimoduleComplex k wl wr)
    {p q : ℤ × ℤ} (hpq : p ≠ q) {m : M.carrier} (h : m ∈ M.piece p.1 p.2)
    (h' : m ∈ M.piece q.1 q.2) : m = 0 :=
  Submodule.disjoint_def.mp (M.isInternal.submodule_iSupIndep.pairwiseDisjoint hpq) m h h'

/-- **Non-example**: the differential raises the homological degree, so the identity is the
differential of the zero complex alone. -/
theorem subsingleton_of_d_eq_id {wl : ι → ℤ} {wr : κ → ℤ} (M : GradedBimoduleComplex k wl wr)
    (h : M.d = LinearMap.id) : Subsingleton M.carrier := by
  refine ⟨fun x y => ?_⟩
  have hz : ∀ z : M.carrier, z = 0 := fun z => by
    have := LinearMap.congr_fun M.d_comp_d z
    simpa [h] using this
  rw [hz x, hz y]

/-- **Non-example**: a variable of non-zero degree acts as the identity only on the zero
complex, from either side. -/
theorem eq_zero_of_action_eq {wl : ι → ℤ} {wr : κ → ℤ} (M : GradedBimoduleComplex k wl wr)
    {a b : ℤ} {m : M.carrier} (hm : m ∈ M.piece a b) :
    (∀ i, wl i ≠ 0 → M.xl i m = m → m = 0) ∧ ∀ j, wr j ≠ 0 → M.xr j m = m → m = 0 := by
  constructor
  · intro i hi h
    refine eq_zero_of_mem_piece M (p := (a, b)) (q := (a + wl i, b)) (by simpa using hi) hm ?_
    simpa [h] using M.xl_mem i a b m hm
  · intro j hj h
    refine eq_zero_of_mem_piece M (p := (a, b)) (q := (a + wr j, b)) (by simpa using hj) hm ?_
    simpa [h] using M.xr_mem j a b m hm

/-! ### An example with a differential -/

/-- The two-term complex `R → R(w i)` given by multiplication by the variable `i`, in homological
degrees zero and one. -/
def cone (w : ι → ℤ) (i : ι) : GradedBimoduleComplex k w w where
  carrier := Fin 2 → MvPolynomial ι k
  xl j := LinearMap.pi fun t => LinearMap.mulLeft k (X j) ∘ₗ LinearMap.proj t
  xr j := LinearMap.pi fun t => LinearMap.mulLeft k (X j) ∘ₗ LinearMap.proj t
  xl_comm a b := LinearMap.ext fun f => funext fun t => by simp [mul_left_comm]
  xr_comm a b := LinearMap.ext fun f => funext fun t => by simp [mul_left_comm]
  xl_xr_comm a b := LinearMap.ext fun f => funext fun t => by simp [mul_left_comm]
  piece := Internal.placedPiece (![0, 1] : Fin 2 → ℤ) ![0, w i]
    fun _ => weightedHomogeneousSubmodule k w
  isInternal := Internal.isInternal_placedPiece fun _ => (weightedDecomposition k w).isInternal
  xl_mem j a b m hm := Internal.pi_comp_proj_mem (fun _ => LinearMap.mulLeft k (X j))
    (fun _ c x hx => by
      rw [mem_weightedHomogeneousSubmodule] at hx ⊢
      simpa [add_comm] using (isWeightedHomogeneous_X k w j).mul hx) hm
  xr_mem j a b m hm := Internal.pi_comp_proj_mem (fun _ => LinearMap.mulLeft k (X j))
    (fun _ c x hx => by
      rw [mem_weightedHomogeneousSubmodule] at hx ⊢
      simpa [add_comm] using (isWeightedHomogeneous_X k w j).mul hx) hm
  d := LinearMap.pi ![0, LinearMap.mulLeft k (X i) ∘ₗ LinearMap.proj 0]
  d_xl j := LinearMap.ext fun f => funext fun t => by
    fin_cases t <;> simp [LinearMap.pi_apply, mul_left_comm]
  d_xr j := LinearMap.ext fun f => funext fun t => by
    fin_cases t <;> simp [LinearMap.pi_apply, mul_left_comm]
  d_mem a b m hm := by
    have h := Internal.mem_placedPiece.mp hm 0
    refine Internal.mem_placedPiece.mpr fun t => ?_
    fin_cases t
    · exact ⟨fun _ => by simp, fun _ => by simp⟩
    · refine ⟨fun hb => ?_, fun hb => ?_⟩
      · have h0 := h.1 (by simpa using hb)
        rw [mem_weightedHomogeneousSubmodule] at h0
        simpa [mem_weightedHomogeneousSubmodule, add_comm] using
          (isWeightedHomogeneous_X k w i).mul h0
      · have h0 := h.2 (by simpa using hb)
        simp [h0]
  d_comp_d := LinearMap.ext fun f => funext fun t => by fin_cases t <;> simp [LinearMap.pi_apply]

/-- The source of the two-term complex. -/
def bottom (w : ι → ℤ) (i : ι) : (cone (k := k) w i).carrier :=
  (![1, 0] : Fin 2 → MvPolynomial ι k)

/-- The target of the two-term complex. -/
def top (w : ι → ℤ) (i : ι) : (cone (k := k) w i).carrier :=
  (![0, 1] : Fin 2 → MvPolynomial ι k)

/-- The source is generated in bidegree `(0, 0)`. -/
theorem bottom_mem (w : ι → ℤ) (i : ι) : bottom (k := k) w i ∈ (cone w i).piece 0 0 := by
  refine Internal.mem_placedPiece.mpr fun t => ?_
  fin_cases t
  · simpa [bottom, mem_weightedHomogeneousSubmodule] using isWeightedHomogeneous_one k w
  · simp [bottom]

/-- The target is generated in bidegree `(-w i, 1)`. -/
theorem top_mem (w : ι → ℤ) (i : ι) : top (k := k) w i ∈ (cone w i).piece (-w i) 1 := by
  refine Internal.mem_placedPiece.mpr fun t => ?_
  fin_cases t
  · simp [top]
  · simpa [top, mem_weightedHomogeneousSubmodule] using isWeightedHomogeneous_one k w

/-- **Example**: the differential goes from homological degree zero to one and is not zero. -/
theorem d_bottom [Nontrivial k] (w : ι → ℤ) (i : ι) :
    (cone (k := k) w i).d (bottom w i) = (cone w i).xl i (top w i) ∧
      (cone (k := k) w i).d (bottom w i) ≠ 0 := by
  refine ⟨funext fun t => ?_, fun h => ?_⟩
  · change (![0, LinearMap.mulLeft k (X i) ∘ₗ LinearMap.proj 0] : Fin 2 →
      (Fin 2 → MvPolynomial ι k) →ₗ[k] MvPolynomial ι k) t ![1, 0] =
      X i * (![0, 1] : Fin 2 → MvPolynomial ι k) t
    fin_cases t <;> simp
  · have h1 : (X i : MvPolynomial ι k) * 1 = 0 := congrFun h (1 : Fin 2)
    rw [mul_one] at h1
    exact X_ne_zero (R := k) i h1

/-- **Example**: over any ring there is a complex with a differential from homological degree
zero to one that is not zero. -/
theorem exists_d_ne_zero (k : Type) [CommRing k] [Nontrivial k] {ι : Type} (w : ι → ℤ) (i : ι) :
    ∃ (M : GradedBimoduleComplex k w w) (m : M.carrier),
      m ∈ M.piece 0 0 ∧ M.d m ≠ 0 ∧ M.d m ∈ M.piece 0 1 :=
  ⟨cone w i, bottom w i, bottom_mem w i, (d_bottom w i).2, (cone w i).d_mem 0 0 _ (bottom_mem w i)⟩

/-- The differential vanishes on the target. -/
theorem d_top (w : ι → ℤ) (i : ι) : (cone (k := k) w i).d (top w i) = 0 := by
  funext t
  change (![0, LinearMap.mulLeft k (X i) ∘ₗ LinearMap.proj 0] : Fin 2 →
    (Fin 2 → MvPolynomial ι k) →ₗ[k] MvPolynomial ι k) t ![0, 1] = 0
  fin_cases t <;> simp

/-! ### Computations in the tensor product -/

/-- A pure tensor in the product over the middle ring. -/
abbrev tmulClass {ι κ μ : Type} {wl : ι → ℤ} {wm : κ → ℤ} {wr : μ → ℤ}
    (M : GradedBimoduleComplex k wl wm) (N : GradedBimoduleComplex k wm wr)
    (m : M.carrier) (m' : N.carrier) :
    (M.carrier ⊗[k] N.carrier) ⧸ GradedBimoduleComplex.tensorKer M N :=
  (GradedBimoduleComplex.tensorKer M N).mkQ (m ⊗ₜ[k] m')

/-- The product of two members of pieces of the ring over itself, in the sum of the bidegrees. -/
theorem mul_mem_of_mem {w : ι → ℤ} {a b : ℤ} (p q : ℤ) (f g : MvPolynomial ι k)
    (hf : f ∈ if q = 0 then weightedHomogeneousSubmodule k w p else ⊥)
    (hg : g ∈ if b - q = 0 then weightedHomogeneousSubmodule k w (a - p) else ⊥) :
    LinearMap.mul' k (MvPolynomial ι k) (f ⊗ₜ[k] g) ∈
      if b = 0 then weightedHomogeneousSubmodule k w a else ⊥ := by
  rw [LinearMap.mul'_apply]
  by_cases hq : q = 0
  · by_cases hb : b = 0
    · simp only [hq, hb, if_true, sub_zero, mem_weightedHomogeneousSubmodule] at hf hg ⊢
      simpa using hf.mul hg
    · simp only [hq, hb, if_false, sub_zero, Submodule.mem_bot] at hg ⊢
      simp [hg]
  · simp only [hq, if_false, Submodule.mem_bot] at hf
    simp [hf]

/-- **The ring tensored with itself over itself is the ring**, with its actions, its bidegrees
and its differential. -/
theorem exists_tensor_regularGraded_equiv (w : ι → ℤ) :
    ∃ e : ((regularGraded k w).tensor (regularGraded k w)).carrier ≃ₗ[k] MvPolynomial ι k,
      (∀ f g : MvPolynomial ι k,
        e (tmulClass (regularGraded k w) (regularGraded k w) f g) = f * g) ∧
      (∀ i t, e (((regularGraded k w).tensor (regularGraded k w)).xl i t) = X i * e t) ∧
      ∀ a b t, t ∈ ((regularGraded k w).tensor (regularGraded k w)).piece a b →
        e t ∈ (regularGraded k w).piece a b := by
  let K : Submodule k (MvPolynomial ι k ⊗[k] MvPolynomial ι k) :=
    Submodule.span k {t | ∃ (j : ι) (f g : MvPolynomial ι k),
      (X j * f) ⊗ₜ[k] g - f ⊗ₜ[k] (X j * g) = t}
  let mul : MvPolynomial ι k ⊗[k] MvPolynomial ι k →ₗ[k] MvPolynomial ι k :=
    LinearMap.mul' k (MvPolynomial ι k)
  have hK : K ≤ LinearMap.ker mul := by
    rw [Submodule.span_le]
    rintro _ ⟨j, f, g, rfl⟩
    simp [mul, mul_assoc, mul_left_comm]
  have hinv : ∀ f g : MvPolynomial ι k, K.mkQ (1 ⊗ₜ[k] (f * g)) = K.mkQ (f ⊗ₜ[k] g) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c => intro g; rw [← smul_eq_C_mul, C_eq_smul_one, smul_tmul]
    | add p q hp hq => intro g; simp only [add_mul, tmul_add, add_tmul, map_add, hp, hq]
    | mul_X p j hp =>
      intro g
      rw [mul_assoc, hp (X j * g), mul_comm p]
      refine ((Submodule.Quotient.eq _).mpr ?_).symm
      exact Submodule.subset_span ⟨j, p, g, rfl⟩
  let e : ((MvPolynomial ι k ⊗[k] MvPolynomial ι k) ⧸ K) ≃ₗ[k] MvPolynomial ι k :=
    LinearEquiv.ofLinearMap (K.liftQ mul hK) (K.mkQ ∘ₗ TensorProduct.mk k _ _ 1)
      (LinearMap.ext fun f => by simp [mul])
      (Submodule.linearMap_qext _ (TensorProduct.ext' fun f g => by simpa [mul] using hinv f g))
  refine ⟨e, fun f g => LinearMap.mul'_apply (R := k), fun i t => ?_, fun a b t ht => ?_⟩
  · obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective K t
    change mul (TensorProduct.map (LinearMap.mulLeft k (X i)) LinearMap.id u) = X i * mul u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
    | tmul f g => simp [mul, mul_assoc]
  · obtain ⟨u, hu, rfl⟩ := ht
    change mul u ∈ if b = 0 then weightedHomogeneousSubmodule k w a else ⊥
    induction hu using Submodule.span_induction with
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact (map_add mul x y).symm ▸ add_mem hx hy
    | smul c x _ hx => exact (map_smul mul c x).symm ▸ Submodule.smul_mem _ c hx
    | mem x hx =>
      obtain ⟨p, f, g, hf, hg, rfl⟩ := hx
      exact mul_mem_of_mem p.1 p.2 f g hf hg

/-- In the ring tensored with itself a variable is the same on both sides and is not zero. -/
theorem pure_X_one [Nontrivial k] (w : ι → ℤ) (i : ι) :
    tmulClass (regularGraded k w) (regularGraded k w) (X i : MvPolynomial ι k) (1 : MvPolynomial ι k) =
        tmulClass (regularGraded k w) (regularGraded k w) (1 : MvPolynomial ι k) (X i : MvPolynomial ι k) ∧
      tmulClass (regularGraded k w) (regularGraded k w) (X i : MvPolynomial ι k)
        (1 : MvPolynomial ι k) ≠ 0 := by
  obtain ⟨e, he, -, -⟩ := exists_tensor_regularGraded_equiv (k := k) w
  refine ⟨e.injective (((he _ _).trans (mul_comm _ _)).trans (he _ _).symm), fun h => ?_⟩
  exact X_ne_zero (R := k) i
    (((mul_one _).symm.trans ((he _ _).symm.trans (congrArg e h))).trans (map_zero e))

/-- **Computation of the sign**: in the product of two copies of the two-term complex the
differential sends `top ⊗ bottom` to minus the variable times `top ⊗ top`, which is not zero. -/
theorem tensor_d_cone [Nontrivial k] (w : ι → ℤ) (i : ι) :
    ((cone (k := k) w i).tensor (cone w i)).d (tmulClass _ _ (top w i) (bottom w i)) =
        -tmulClass _ _ (top w i) ((cone w i).xl i (top w i)) ∧
      tmulClass (cone (k := k) w i) (cone w i) (top w i) ((cone w i).xl i (top w i)) ≠ 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [tensor_leibniz _ _ (top_mem w i), (d_bottom w i).1,
      show (cone (k := k) w i).d (top w i) = 0 from d_top w i]
    simp [tmulClass]
    rfl
  · let φ : (Fin 2 → MvPolynomial ι k) ⊗[k] (Fin 2 → MvPolynomial ι k) →ₗ[k] MvPolynomial ι k :=
      LinearMap.mul' k (MvPolynomial ι k) ∘ₗ
        TensorProduct.map (LinearMap.proj 1) (LinearMap.proj 1)
    have hφ : GradedBimoduleComplex.tensorKer (cone (k := k) w i) (cone w i) ≤
        (show Submodule k ((cone (k := k) w i).carrier ⊗[k] (cone (k := k) w i).carrier) from
          LinearMap.ker φ) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, (f : Fin 2 → MvPolynomial ι k), (g : Fin 2 → MvPolynomial ι k), rfl⟩
      refine (map_sub φ _ _).trans (sub_eq_zero.mpr ?_)
      exact (mul_assoc (X j) (f 1) (g 1)).trans (mul_left_comm (X j) (f 1) (g 1))
    have h1 : (1 : MvPolynomial ι k) * (X i * 1) = 0 :=
      hφ ((Submodule.Quotient.mk_eq_zero _).mp h)
    simp only [one_mul, mul_one] at h1
    exact X_ne_zero (R := k) i h1

end Examples

section Mathlib

open MvPolynomial

variable {ι κ μ : Type} {wl : ι → ℤ} {wm : κ → ℤ} {wr : μ → ℤ}

open scoped IsMulCommutative in
/-- Commuting operators make a module a module over the polynomial ring. -/
theorem exists_module_mvPolynomial {M : Type} [AddCommGroup M] [Module k M] (f : κ → M →ₗ[k] M)
    (hf : ∀ i j, f i ∘ₗ f j = f j ∘ₗ f i) : ∃ _ : Module (MvPolynomial κ k) M,
      IsScalarTower k (MvPolynomial κ k) M ∧ ∀ j m, (X j : MvPolynomial κ k) • m = f j m := by
  let S : Subalgebra k (Module.End k M) := Algebra.adjoin k (Set.range f)
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin k (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hf i j)
  let F : MvPolynomial κ k →ₐ[k] S := aeval fun j => ⟨f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let _ : Module (MvPolynomial κ k) M := Module.compHom M (S.val.comp F).toRingHom
  refine ⟨inferInstance, .of_algebraMap_smul fun c m => ?_, fun j m => ?_⟩
  · exact congrArg (fun g : Module.End k M => g m) ((S.val.comp F).commutes c)
  · exact congrArg (fun g : S => g.1 m) (aeval_X _ j)

/-- An operator that commutes with the variables is linear over the polynomial ring. -/
theorem map_smul_of_map_X_smul {M : Type} [AddCommGroup M] [Module k M]
    [Module (MvPolynomial κ k) M] [IsScalarTower k (MvPolynomial κ k) M] (g : M →ₗ[k] M)
    (hg : ∀ j m, g ((X j : MvPolynomial κ k) • m) = (X j : MvPolynomial κ k) • g m)
    (p : MvPolynomial κ k) (m : M) : g (p • m) = p • g m := by
  induction p using MvPolynomial.induction_on generalizing m with
  | C c => rw [← algebraMap_eq, algebraMap_smul, algebraMap_smul, map_smul]
  | add p q hp hq => rw [add_smul, add_smul, map_add, hp, hq]
  | mul_X p j hp => rw [mul_smul, mul_smul, hp, hg]

/-- The notion of the source: the module is a bimodule over the two polynomial rings, the variables
acting by the given operators, and the differential is linear over both and squares to zero. -/
theorem exists_bimodule (M : GradedBimoduleComplex k wl wr) :
    ∃ (_ : Module (MvPolynomial ι k) M.carrier) (_ : Module (MvPolynomial μ k) M.carrier),
      (∀ i m, (X i : MvPolynomial ι k) • m = M.xl i m) ∧
      (∀ j m, (X j : MvPolynomial μ k) • m = M.xr j m) ∧
      (∀ (p : MvPolynomial ι k) (q : MvPolynomial μ k) (m : M.carrier), p • q • m = q • p • m) ∧
      (∀ (p : MvPolynomial ι k) m, M.d (p • m) = p • M.d m) ∧
      (∀ (q : MvPolynomial μ k) m, M.d (q • m) = q • M.d m) ∧ ∀ m, M.d (M.d m) = 0 := by
  obtain ⟨il, hl, hxl⟩ := exists_module_mvPolynomial M.xl M.xl_comm
  obtain ⟨ir, hr, hxr⟩ := exists_module_mvPolynomial M.xr M.xr_comm
  have hlr : ∀ (q : MvPolynomial μ k) i m, M.xl i (q • m) = q • M.xl i m := fun q i m =>
    map_smul_of_map_X_smul (M.xl i) (fun j m => by
      rw [hxr, hxr]
      exact LinearMap.congr_fun (M.xl_xr_comm i j) m) q m
  refine ⟨il, ir, hxl, hxr, fun p q m => ?_, fun p m => ?_, fun q m => ?_,
    fun m => LinearMap.congr_fun M.d_comp_d m⟩
  · induction p using MvPolynomial.induction_on generalizing m with
    | C c =>
      rw [← algebraMap_eq, algebraMap_smul, algebraMap_smul]
      exact smul_comm c q m
    | add p p' hp hp' => rw [add_smul, add_smul, smul_add, hp, hp']
    | mul_X p i hp => rw [mul_smul, mul_smul, hxl, hxl, hlr, hp]
  · exact map_smul_of_map_X_smul M.d (fun i m => by
      rw [hxl, hxl]
      exact LinearMap.congr_fun (M.d_xl i) m) p m
  · exact map_smul_of_map_X_smul M.d (fun j m => by
      rw [hxr, hxr]
      exact LinearMap.congr_fun (M.d_xr j) m) q m

/-- The tensor product of bimodules is Mathlib's, over the polynomial ring in the middle
variables. -/
theorem exists_equiv_tensorProduct (M : GradedBimoduleComplex k wl wm)
    (N : GradedBimoduleComplex k wm wr) [Module (MvPolynomial κ k) M.carrier]
    [Module (MvPolynomial κ k) N.carrier] [IsScalarTower k (MvPolynomial κ k) M.carrier]
    [IsScalarTower k (MvPolynomial κ k) N.carrier]
    (hM : ∀ j (m : M.carrier), (X j : MvPolynomial κ k) • m = M.xr j m)
    (hN : ∀ j (n : N.carrier), (X j : MvPolynomial κ k) • n = N.xl j n) :
    ∃ e : (M.tensor N).carrier ≃+ M.carrier ⊗[MvPolynomial κ k] N.carrier,
      ∀ (m : M.carrier) (n : N.carrier), e (Submodule.Quotient.mk (m ⊗ₜ[k] n)) = m ⊗ₜ n := by
  let q : M.carrier ⊗[k] N.carrier → (M.tensor N).carrier := Submodule.Quotient.mk
  have hq : ∀ j m n, q (M.xr j m ⊗ₜ n) = q (m ⊗ₜ N.xl j n) := fun j m n =>
    (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨j, m, n, rfl⟩)
  have hp : ∀ (p : MvPolynomial κ k) m n, q ((p • m) ⊗ₜ n) = q (m ⊗ₜ (p • n)) := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c =>
      intro m n
      rw [← algebraMap_eq, algebraMap_smul, algebraMap_smul, TensorProduct.smul_tmul]
    | add p p' h h' =>
      intro m n
      rw [add_smul, add_smul, add_tmul, tmul_add]
      exact congrArg₂ (· + ·) (h m n) (h' m n)
    | mul_X p j h =>
      intro m n
      rw [mul_smul, h, hM, hq, ← hN, ← mul_smul, mul_comm]
  let g : M.carrier ⊗[MvPolynomial κ k] N.carrier →+ (M.tensor N).carrier :=
    liftAddHom (.mk' (fun m => .mk' (fun n => q (m ⊗ₜ n)) fun n n' => congrArg q (tmul_add m n n'))
      fun m m' => AddMonoidHom.ext fun n => congrArg q (add_tmul m m' n)) hp
  let f : (M.tensor N).carrier →ₗ[k] M.carrier ⊗[MvPolynomial κ k] N.carrier :=
    (GradedBimoduleComplex.tensorKer M N).liftQ (mapOfCompatibleSMul (MvPolynomial κ k) k k _ _)
      (Submodule.span_le.2 (by
        rintro _ ⟨j, m, n, rfl⟩
        simp [← hM, ← hN, smul_tmul]))
  have hgf : ∀ x, g (f (q x)) = q x := fun x => by
    induction x with
    | zero => exact (congrArg g (map_zero f)).trans (map_zero g)
    | add x y hx hy => rw [show q (x + y) = q x + q y from rfl, map_add, map_add, hx, hy]
    | tmul m n => rfl
  have hfg : ∀ x, f (g x) = x := fun x => by
    induction x with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul m n => rfl
  refine ⟨{ f.toAddMonoidHom with invFun := g, left_inv := fun x => ?_, right_inv := hfg },
    fun m n => rfl⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact hgf x

end Mathlib

end Soergel.SingularBasicSanity

end
