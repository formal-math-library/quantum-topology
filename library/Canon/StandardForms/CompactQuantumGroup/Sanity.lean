import Canon.Lemmas.QuantumGroup.FinitePoints
import Canon.Lemmas.QuantumGroup.Haar.Cancellation
import Canon.QuantumGroup.SUq
import Canon.QuantumGroup.Woronowicz
import Canon.StandardForms.CompactQuantumGroup
import Mathlib.Analysis.CStarAlgebra.ContinuousMap

/-!
# Tests of compact quantum groups

Compact matrix quantum groups and the functions on finite groups are compact quantum groups.  For
a binary operation on a finite set coassociativity is associativity, and operations with one
property missing are not compact quantum groups.
-/

noncomputable section

open scoped TensorProduct CStarAlgebra
open CStarMinTensor

universe u

namespace StandardForms.CompactQuantumGroupSanity

open StandardForms.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A]

/-- The re-bracketing keeps the three legs in their order. -/
theorem assoc_elementary {B C : Type u} [CStarAlgebra B] [CStarAlgebra C] (a : A) (b : B) (c : C) :
    assoc A B C (tmul (tmul a b) c) = tmul a (tmul b c) := assoc_tmul a b c

/-- The first leg alone is mapped by `φ ⊗ id`. -/
theorem mapLeft_elementary {B C : Type u} [CStarAlgebra B] [CStarAlgebra C] (φ : A →⋆ₐ[ℂ] B)
    (a : A) (c : C) : mapLeft φ C (tmul a c) = tmul (φ a) c := mapLeft_tmul φ a c

/-- Elementary tensors are additive in the second factor. -/
theorem tmul_sum {B : Type u} [CStarAlgebra B] {ι : Type*} (s : Finset ι) (a : A) (f : ι → B) :
    tmul a (∑ i ∈ s, f i) = ∑ i ∈ s, tmul a (f i) := by
  simp only [tmul, TensorProduct.tmul_sum, map_sum]

/-- Elementary tensors are additive in the first factor. -/
theorem sum_tmul {B : Type u} [CStarAlgebra B] {ι : Type*} (s : Finset ι) (f : ι → A) (b : B) :
    tmul (∑ i ∈ s, f i) b = ∑ i ∈ s, tmul (f i) b := by
  simp only [tmul, TensorProduct.sum_tmul, map_sum]

/-- The span of products `Δ a * θ b` is dense when that of products `θ b * Δ a` is. -/
theorem dense_span_comul_mul (Δ θ : A →⋆ₐ[ℂ] CStarMinTensor A A)
    (h : Dense (Submodule.span ℂ (Set.range fun p : A × A => θ p.1 * Δ p.2) :
      Set (CStarMinTensor A A))) :
    Dense (Submodule.span ℂ (Set.range fun p : A × A => Δ p.1 * θ p.2) :
      Set (CStarMinTensor A A)) := by
  intro z
  refine star_star z ▸ map_mem_closure continuous_star (h (star z)) fun x hx => ?_
  refine Submodule.span_induction (p := fun x _ => star x ∈
    Submodule.span ℂ (Set.range fun p : A × A => Δ p.1 * θ p.2)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    exact Submodule.subset_span ⟨(star b, star a), by
      simp only [star_mul, StarHomClass.map_star θ, StarHomClass.map_star Δ]⟩
  · simp
  · intro x y _ _ hx hy
    rw [star_add]
    exact add_mem hx hy
  · intro r x _ hx
    rw [star_smul]
    exact Submodule.smul_mem _ _ hx

/-- A compact matrix quantum group is a compact quantum group. -/
theorem of_isCompactMatrixQuantumGroup {n : ℕ} {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
    {u : Matrix (Fin n) (Fin n) A} (h : IsCompactMatrixQuantumGroup Δ u) :
    IsCompactQuantumGroup Δ := by
  have hbar := QuantumHaar.isUnit_map_star_of_transpose h.isUnit_transpose
  refine ⟨h.nontrivial, ?_, dense_span_comul_mul Δ (inl A A) (QuantumHaar.dense_span_inl_mul_comul
    h.comul_apply h.isUnit hbar h.dense_adjoin), dense_span_comul_mul Δ (inr A A)
    (QuantumHaar.dense_span_inr_mul_comul h.comul_apply h.isUnit hbar h.dense_adjoin)⟩
  set F := (StarAlgHomClass.toStarAlgHom (assoc A A A)).comp ((mapLeft Δ A).comp Δ)
  set G := (mapRight A Δ).comp Δ
  have hu : ∀ i j, F (u i j) = G (u i j) := fun i j => by
    change assoc A A A (mapLeft Δ A (Δ (u i j))) = mapRight A Δ (Δ (u i j))
    simp only [h.comul_apply, map_sum, mapLeft_tmul, mapRight_tmul, sum_tmul, tmul_sum,
      assoc_tmul]
    exact Finset.sum_comm
  intro a
  refine Dense.induction h.dense_adjoin (P := fun x => F x = G x) (fun x hx => ?_)
    (isClosed_eq (map_continuous F) (map_continuous G)) a
  refine StarAlgebra.adjoin_induction (R := ℂ) (p := fun x _ => F x = G x) ?_
    (fun r => by simp only [AlgHomClass.commutes])
    (fun x y _ _ hx hy => by rw [map_add, map_add, hx, hy])
    (fun x y _ _ hx hy => by rw [map_mul, map_mul, hx, hy])
    (fun x _ hx => by rw [map_star, map_star, hx]) hx
  rintro _ ⟨p, rfl⟩
  exact hu p.1 p.2

/-- Example: the quantum group `SU_q(2)` for every non-zero real `q`. -/
theorem isCompactQuantumGroup_SUq (q : ℝ) (h₀ : q ≠ 0) :
    IsCompactQuantumGroup (CompactMatrixQuantumGroup.SUq q h₀).comul :=
  of_isCompactMatrixQuantumGroup (u := (CompactMatrixQuantumGroup.SUq q h₀).fund)
    ⟨two_pos, inferInstance, (CompactMatrixQuantumGroup.SUq q h₀).dense_adjoin,
      (CompactMatrixQuantumGroup.SUq q h₀).comul_fund,
      Unitary.isUnit_coe (U := ⟨_, (CompactMatrixQuantumGroup.SUq q h₀).fund_mem_unitary⟩),
      (CompactMatrixQuantumGroup.SUq q h₀).isUnit_transpose⟩

/-- Every compact matrix quantum group with a unitary fundamental matrix of positive size, such as
the universal orthogonal and unitary quantum groups, is a compact quantum group. -/
theorem of_compactMatrixQuantumGroup {n : ℕ} (hn : 0 < n) (G : CompactMatrixQuantumGroup.{u} n) :
    IsCompactQuantumGroup G.comul :=
  of_isCompactMatrixQuantumGroup (u := G.fund) ⟨hn, inferInstance, G.dense_adjoin, G.comul_fund,
    Unitary.isUnit_coe (U := ⟨G.fund, G.fund_mem_unitary⟩), G.isUnit_transpose⟩

/-- Non-example: the zero algebra, which has no state. -/
theorem not_isCompactQuantumGroup_of_subsingleton [Subsingleton A]
    (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) : ¬IsCompactQuantumGroup Δ := fun h =>
  have := h.nontrivial
  false_of_nontrivial_of_subsingleton A

/-! ## Binary operations on finite sets -/

open FinitePoints

variable {M : Type} [Fintype M] [DecidableEq M]

/-- The two iterates of the comultiplication of an operation. -/
theorem comul_iterates (op : M → M → M) (f : M → ℂ) :
    assoc _ _ _ (mapLeft (comul op) (M → ℂ) (comul op f)) =
        ∑ x, ∑ y, ∑ w, f (op (op x y) w) • tmul (e x) (tmul (e y) (e w)) ∧
      mapRight (M → ℂ) (comul op) (comul op f) =
        ∑ x, ∑ y, ∑ w, f (op x (op y w)) • tmul (e x) (tmul (e y) (e w)) := by
  have hc : ∀ g : M → ℂ, comul op g = ∑ x, ∑ y, g (op x y) • tmul (e x) (e y) := fun g => rfl
  constructor
  · have h1 : comul op f = ∑ w, tmul (fun p => f (op p w)) (e w) := by
      rw [hc, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      conv_rhs => rw [eq_sum_smul_e fun p => f (op p w)]
      simp only [sum_tmul, smul_tmul]
    simp only [h1, map_sum, mapLeft_tmul]
    simp only [hc, sum_tmul, smul_tmul, map_sum, map_smul, assoc_tmul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  · have h1 : comul op f = ∑ x, tmul (e x) (fun p => f (op x p)) := by
      rw [hc]
      refine Finset.sum_congr rfl fun x _ => ?_
      conv_rhs => rw [eq_sum_smul_e fun p => f (op x p)]
      simp only [tmul_sum, tmul_smul]
    simp only [h1, map_sum, mapRight_tmul]
    simp only [hc, tmul_sum, tmul_smul]

/-- An associative operation gives a coassociative comultiplication. -/
theorem coassoc_of_assoc {op : M → M → M} (h : ∀ x y z, op (op x y) z = op x (op y z))
    (f : M → ℂ) :
    assoc _ _ _ (mapLeft (comul op) (M → ℂ) (comul op f)) =
      mapRight (M → ℂ) (comul op) (comul op f) := by
  simp only [(comul_iterates op f).1, (comul_iterates op f).2, h]

/-- The evaluation at a point. -/
def point (x : M) : StrongDual ℂ (M → ℂ) := ContinuousLinearMap.proj x

omit [DecidableEq M] in
/-- An evaluation is a state. -/
theorem isState_point (x : M) : CStarAlgebra.IsState (point x).toLinearMap :=
  .of_norm_le (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul]; exact norm_le_pi_norm f x) rfl

/-- The product of evaluations at a pair of indicators. -/
theorem prodState_point (a b x y : M) :
    prodState (point a) (point b) (tmul (e x) (e y)) =
      if x = a ∧ y = b then 1 else 0 := by
  rw [prodState_tmul (isState_point a)]
  change e x a * e y b = _
  by_cases hx : x = a <;> by_cases hy : y = b <;> simp [e, hx, hy, Ne.symm]

/-- The functional of a pair of points on the comultiplication is the value at the product. -/
theorem prodState_comul (op : M → M → M) (f : M → ℂ) (a b : M) :
    prodState (point a) (point b) (comul op f) = f (op a b) := by
  change prodState (point a) (point b) (∑ x, ∑ y, f (op x y) • tmul (e x) (e y)) = _
  simp [map_sum, map_smul, prodState_point, ite_and, Finset.sum_ite_eq']

/-- A coassociative comultiplication comes only from an associative operation. -/
theorem assoc_of_coassoc {op : M → M → M} (h : IsCompactQuantumGroup (comul op)) (a b c : M) :
    op (op a b) c = op a (op b c) := by
  have key : ∀ g : M → M → M → ℂ,
      prodState (point a) (prodState (point b) (point c))
        (∑ x, ∑ y, ∑ w, g x y w • tmul (e x) (tmul (e y) (e w))) = g a b c := by
    intro g
    simp only [map_sum, map_smul, prodState_tmul (isState_point a), prodState_point]
    simp [point, e, Pi.single_apply, ite_and, Finset.sum_ite_eq]
  have h' := congrArg (prodState (point a) (prodState (point b) (point c)))
    (h.coassoc (e (op a (op b c))))
  rw [(comul_iterates op _).1, (comul_iterates op _).2, key, key] at h'
  by_contra hne
  simp [e, hne] at h'

omit [DecidableEq M] in
/-- The elementary tensors of points span a dense subspace. -/
theorem dense_of_pairs_mem [DecidableEq M] (S : Submodule ℂ (CStarMinTensor (M → ℂ) (M → ℂ)))
    (h : ∀ a b, tmul (e a) (e b) ∈ S) : Dense (S : Set (CStarMinTensor (M → ℂ) (M → ℂ))) := by
  refine denseRange_ofAlgTensor.mono ?_
  rintro _ ⟨x, rfl⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => rw [map_add]; exact add_mem hy hz
  | tmul f g =>
    change tmul f g ∈ S
    rw [eq_sum_smul_e f, eq_sum_smul_e g]
    simp only [sum_tmul, tmul_sum, smul_tmul, tmul_smul]
    exact sum_mem fun i _ => S.smul_mem _ (sum_mem fun j _ => S.smul_mem _ (h _ _))

/-- An operation with both cancellation laws gives both cancellation properties, so an
associative one gives a compact quantum group: the functions on a finite group. -/
theorem isCompactQuantumGroup_of_group {op : M → M → M}
    (hassoc : ∀ x y z, op (op x y) z = op x (op y z)) (hl : ∀ x, Function.Injective (op x))
    (hr : ∀ y, Function.Injective fun x => op x y) [Nonempty M] :
    IsCompactQuantumGroup (comul op) := by
  have hc : ∀ g : M → ℂ, comul op g = ∑ x, ∑ y, g (op x y) • tmul (e x) (e y) := fun g => rfl
  refine ⟨inferInstance, coassoc_of_assoc hassoc, dense_of_pairs_mem _ fun a b => ?_,
    dense_of_pairs_mem _ fun a b => ?_⟩
  · refine Submodule.subset_span ⟨(e (op a b), e a), ?_⟩
    simp only [hc, Finset.sum_mul, smul_mul_assoc, tmul_mul_tmul, mul_one, e_mul_e]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp [e]
    · intro y _ hy
      simp [e, (hl a).ne hy]
    · simp
    · intro x _ hx
      simp [hx, tmul]
    · simp
  · refine Submodule.subset_span ⟨(e (op a b), e b), ?_⟩
    simp only [hc, Finset.sum_mul, smul_mul_assoc, tmul_mul_tmul, mul_one, e_mul_e]
    rw [Finset.sum_comm, Finset.sum_eq_single b, Finset.sum_eq_single a]
    · simp [e]
    · intro x _ hx
      simp [e, (hr b).ne hx]
    · simp
    · intro y _ hy
      simp [hy, tmul]
    · simp

/-- Example: a non-abelian group, the permutations of three points. -/
theorem isCompactQuantumGroup_perm :
    IsCompactQuantumGroup (comul fun x y : Equiv.Perm (Fin 3) => x * y) :=
  isCompactQuantumGroup_of_group mul_assoc mul_right_injective mul_left_injective

/-- Non-example: subtraction on three points has both cancellation properties and is not
associative. -/
theorem not_isCompactQuantumGroup_sub :
    ¬IsCompactQuantumGroup (comul fun x y : Fin 3 => x - y) := fun h =>
  absurd (assoc_of_coassoc h 0 0 1) (by decide)

/-- A linear functional that vanishes on a spanning set of a dense subspace vanishes. -/
theorem false_of_dense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E}
    (hd : Dense (Submodule.span ℂ s : Set E)) (T : E →L[ℂ] ℂ) (hs : ∀ x ∈ s, T x = 0) {z : E}
    (hz : T z ≠ 0) : False :=
  hz (DFunLike.congr_fun (ContinuousLinearMap.ext_on hd (g := 0) hs) z)

/-- Non-example: `x y = x` is associative and has one cancellation property only, the span of the
`Δ a (b ⊗ 1)` not being dense. -/
theorem not_isCompactQuantumGroup_left :
    ¬IsCompactQuantumGroup (comul fun x _ : Fin 2 => x) := fun h => by
  refine false_of_dense h.dense_left
    (prodState (point 0) (point 0) - prodState (point 0) (point 1)) ?_
    (z := tmul (e 0) (e 0)) (by simp [prodState_point])
  rintro _ ⟨⟨f, g⟩, rfl⟩
  rw [sub_apply]
  change prodState _ _ ((∑ x, ∑ y, f x • tmul (e x) (e y)) * tmul g 1) -
    prodState _ _ ((∑ x, ∑ y, f x • tmul (e x) (e y)) * tmul g 1) = 0
  simp only [Fin.sum_univ_two, add_mul, smul_mul_assoc, tmul_mul_tmul, map_add, map_smul,
    prodState_tmul (isState_point _)]
  simp [point, e]

/-- Non-example: `x y = y` lacks the other cancellation property. -/
theorem not_isCompactQuantumGroup_right :
    ¬IsCompactQuantumGroup (comul fun _ y : Fin 2 => y) := fun h => by
  refine false_of_dense h.dense_right
    (prodState (point 0) (point 0) - prodState (point 1) (point 0)) ?_
    (z := tmul (e 0) (e 0)) (by simp [prodState_point])
  rintro _ ⟨⟨f, g⟩, rfl⟩
  rw [sub_apply]
  change prodState _ _ ((∑ x, ∑ y, f y • tmul (e x) (e y)) * tmul 1 g) -
    prodState _ _ ((∑ x, ∑ y, f y • tmul (e x) (e y)) * tmul 1 g) = 0
  simp only [Fin.sum_univ_two, add_mul, smul_mul_assoc, tmul_mul_tmul, map_add, map_smul,
    prodState_tmul (isState_point _)]
  simp [point, e]

end StandardForms.CompactQuantumGroupSanity

end
