/-
Tests of the index chain and of the Euler chains of a vector field.
-/
import Canon.Lemmas.EulerStructure.DifferenceClass.CapResidue
import Canon.Published2.VectorField.Index.Sanity
import Canon.Published2.VectorField.IndexChain

/-!
# Tests: index chains and Euler chains

* The index chain of a vector field is unique, its coefficient at a point is the index there, and it
  is zero for a field without zeros.
* The fields `x - p` and `p - x` on `ℝⁿ` have the index chains `p` and `(-1)ⁿ p`.
* The Euler chains of a field differ by cycles; `x - p` has none; for a field on `ℝⁿ⁺¹` with two
  zeros the segment between them is one.
-/

namespace Published2.VectorField.IndexChainSanity

open AlgebraicTopology SingularSimplex
open scoped Manifold

section Manifold

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {V : ∀ x : M, TangentSpace I x} {z z' : singularChain M 0}

/-- Property: a vector field has at most one index chain. -/
theorem indexChain_unique (h : IsIndexChain I V z) (h' : IsIndexChain I V z') : z = z' := by
  obtain ⟨-, -, h, rfl⟩ := h
  obtain ⟨-, -, h', rfl⟩ := h'
  rfl

/-- Value: the index chain of a vector field without zeros is zero. -/
theorem isIndexChain_iff_of_ne (hV : Continuous fun x => (⟨x, V x⟩ : TangentBundle I M))
    (h : ∀ p, V p ≠ 0) : IsIndexChain I V z ↔ z = 0 := by
  have h0 : {p | V p = 0} = ∅ := Set.eq_empty_iff_forall_notMem.2 h
  have hf : {p | V p = 0}.Finite := h0 ▸ Set.finite_empty
  have e : hf.toFinset = ∅ := by simpa using h0
  constructor
  · rintro ⟨-, -, hf', rfl⟩
    rw [e, Finset.sum_empty]
  · rintro rfl
    exact ⟨hV, fun p hp => absurd hp (h p), hf, by rw [e, Finset.sum_empty]⟩

private theorem vertexAt_injective : Function.Injective (vertexAt (X := M)) := fun p q h => by
  have h := congrArg (fun s => toMap s (stdSimplex.vertex 0)) h
  simpa only [vertexAt, toMap_ofMap, ContinuousMap.const_apply] using h

/-- Value: the coefficient of the index chain at a point is the index of the vector field there,
also at the points where the field has no zero. -/
theorem indexChain_apply [I.Boundaryless] (h : IsIndexChain I V z) (p : M) :
    z (vertexAt p) = index I V p := by
  classical
  obtain ⟨hV, -, hf, rfl⟩ := h
  have e : ∀ q : M, (Finsupp.single (vertexAt q) (index I V q) : singularChain M 0) (vertexAt p) =
      if q = p then index I V q else 0 := fun q => by
    rw [Finsupp.single_apply]
    simp only [vertexAt_injective.eq_iff]
  rw [Finsupp.finsetSum_apply]
  refine (Finset.sum_congr rfl fun q _ => e q).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (IndexSanity.index_eq_zero_of_ne (by simpa using h)
      (.of_forall fun x => hV.continuousAt)).symm

variable {A : Set M} {c c' : singularChain M 1}

/-- Property: the Euler chains of a vector field are those that differ from one of them by a cycle
outside the subset. -/
theorem isEulerChain_iff (h : IsEulerChain I A V c) : IsEulerChain I A V c' ↔
    c' - c ∈ singularChainsIn M Aᶜ 1 ∧ singularChainBoundary M 1 (c' - c) = 0 := by
  rw [map_sub, sub_eq_zero]
  refine ⟨fun h' => ⟨sub_mem h'.2.1 h.2.1, indexChain_unique h'.2.2 h.2.2⟩, fun h' => ⟨h.1, ?_, ?_⟩⟩
  · simpa using add_mem h'.1 h.2.1
  · rw [h'.2]
    exact h.2.2

/-- Link: for a vector field without zeros, which represents an Euler structure by itself, the Euler
chains are the cycles. -/
theorem isEulerChain_iff_of_ne (hV : Continuous fun x => (⟨x, V x⟩ : TangentBundle I M))
    (h : ∀ p, V p ≠ 0) : IsEulerChain I A V c ↔
      c ∈ singularChainsIn M Aᶜ 1 ∧ singularChainBoundary M 1 c = 0 :=
  ⟨fun h' => ⟨h'.2.1, (isIndexChain_iff_of_ne hV h).1 h'.2.2⟩,
    fun h' => ⟨fun p _ => h p, h'.1, (isIndexChain_iff_of_ne hV h).2 h'.2⟩⟩

end Manifold

section Euclidean

variable {n : ℕ} {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

private theorem continuous_section (hv : Continuous v) : Continuous fun x =>
    (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))) :=
  (contMDiff_vectorSpace_iff_contDiff (n := 0).2 (contDiff_zero.2 hv)).continuous

private theorem isIndexChain_of_finset (hv : Continuous v) (s : Finset (EuclideanSpace ℝ (Fin n)))
    (k : EuclideanSpace ℝ (Fin n) → ℤ) (hs : ∀ p, v p = 0 ↔ p ∈ s)
    (hk : ∀ p ∈ s, HasIndexAt v p (k p)) :
    IsIndexChain 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) v (∑ p ∈ s, Finsupp.single (vertexAt p) (k p)) := by
  have e : {p | v p = 0} = s := Set.ext hs
  have hf : {p | v p = 0}.Finite := e ▸ s.finite_toSet
  refine ⟨continuous_section hv, fun p _ => BoundarylessManifold.isInteriorPoint, hf, ?_⟩
  have e' : hf.toFinset = s := Finset.ext fun p => (Set.Finite.mem_toFinset hf).trans (hs p)
  exact Finset.sum_congr e'.symm fun p hp =>
    congrArg (Finsupp.single (vertexAt p)) (index_eq (hk p (e' ▸ hp))).symm

/-- Value: the index chain of the field `x - p` on `ℝⁿ` is the point `p`. -/
theorem isIndexChain_sub (p : EuclideanSpace ℝ (Fin n)) :
    IsIndexChain 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun x => x - p)
      (Finsupp.single (vertexAt p) 1) := by
  simpa using isIndexChain_of_finset (by fun_prop) {p} (fun _ => 1) (fun x => by simp [sub_eq_zero])
    fun x hx => by
      obtain rfl := Finset.mem_singleton.1 hx
      exact IndexSanity.hasIndexAt_sub x

/-- Value: the index chain of the field `p - x` on `ℝⁿ` is `(-1)ⁿ` times the point `p`. -/
theorem isIndexChain_sub' (p : EuclideanSpace ℝ (Fin n)) :
    IsIndexChain 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun x => p - x)
      (Finsupp.single (vertexAt p) ((-1) ^ n)) := by
  simpa using isIndexChain_of_finset (by fun_prop) {p} (fun _ => (-1) ^ n)
    (fun x => by simp [sub_eq_zero, eq_comm]) fun x hx => by
      obtain rfl := Finset.mem_singleton.1 hx
      exact IndexSanity.hasIndexAt_sub' x

/-- The first basis vector of `ℝⁿ⁺¹`. -/
private noncomputable abbrev e₀ (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single 0 1

private theorem continuous_coord :
    Continuous fun x : EuclideanSpace ℝ (Fin (n + 1)) => x 0 := by
  fun_prop

/-- A vector field on `ℝⁿ⁺¹` with a zero of index one at `e₀` and a zero of index minus one at
`-e₀`. -/
private noncomputable def twoZeros (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  x + (|x 0| - 1 - x 0) • e₀ n

private theorem twoZeros_eq_zero {x : EuclideanSpace ℝ (Fin (n + 1))} :
    twoZeros n x = 0 ↔ x = e₀ n ∨ x = -e₀ n := by
  constructor
  · intro h
    have h0 : |x 0| = 1 := by
      have := congrArg (fun y : EuclideanSpace ℝ (Fin (n + 1)) => y 0) h
      simp [twoZeros] at this
      linarith
    have hx : x = x 0 • e₀ n := by
      rwa [twoZeros, h0, sub_self, zero_sub, neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h
    rcases eq_or_eq_neg_of_abs_eq h0 with h1 | h1
    · left
      rw [hx, h1, one_smul]
    · right
      rw [hx, h1, neg_smul, one_smul]
  · rintro (rfl | rfl) <;> simp [twoZeros]

private theorem hasIndexAt_twoZeros : HasIndexAt (twoZeros n) (e₀ n) 1 := by
  refine (IndexSanity.hasIndexAt_sub (e₀ n)).congr ?_
  have h : ∀ᶠ x : EuclideanSpace ℝ (Fin (n + 1)) in nhds (e₀ n), 0 < x 0 :=
    continuous_coord.continuousAt.eventually (lt_mem_nhds (by simp))
  filter_upwards [h] with x hx
  rw [twoZeros, abs_of_pos hx]
  module

private theorem hasIndexAt_twoZeros' : HasIndexAt (twoZeros n) (-e₀ n) (-1) := by
  let K := (Submodule.span ℝ {e₀ n})ᗮ
  have hK : ∀ y, K.reflection y = y - (2 * y 0) • e₀ n := by
    intro y
    have h : inner ℝ (e₀ n) y = y 0 := by simp [EuclideanSpace.inner_single_left]
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, h]
    simp
    module
  have h := IndexSanity.hasIndexAt_linear K.reflection.toContinuousLinearEquiv (-e₀ n)
  have hd : LinearMap.det K.reflection.toLinearMap = -1 := by
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp)]
    simp
  have h1 : SignType.sign (LinearMap.det (K.reflection.toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))) = -1 :=
    (congrArg SignType.sign hd).trans (by simp)
  rw [h1, SignType.coe_neg_one] at h
  refine h.congr ?_
  have h2 : ∀ᶠ x : EuclideanSpace ℝ (Fin (n + 1)) in nhds (-e₀ n), x 0 < 0 :=
    continuous_coord.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [h2] with x hx
  change K.reflection (x - -e₀ n) = _
  rw [hK, twoZeros, abs_of_neg hx]
  simp
  module

/-- Example: the vector field `(|x₀| - 1, x₁, …, xₙ)` on `ℝⁿ⁺¹` has the zeros `e₀` and `-e₀`, with
the indices `1` and `-1`.  The segment from `-e₀` to `e₀` is an Euler chain, outside the set of the
vectors that are longer than one. -/
theorem isEulerChain_segment
    (γ : Path (-EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1)))
      (EuclideanSpace.single 0 1))
    (hγ : ∀ t, γ t = (2 * (t : ℝ) - 1) • EuclideanSpace.single 0 1) :
    IsEulerChain 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) {x | 1 < ‖x‖}
      (fun x => x + (|x 0| - 1 - x 0) • EuclideanSpace.single 0 1)
      (Finsupp.single (ofPath γ) 1) := by
  have ne : e₀ n ≠ -e₀ n := fun h => by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x 0) h
    simp at this
    norm_num at this
  refine ⟨fun x hx h => ?_, single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) 1, ?_⟩
  · rcases twoZeros_eq_zero.1 h with rfl | rfl <;> simp at hx
  · obtain ⟨h0, h1⟩ := coord_one_mem t
    rw [toMap_ofPath, hγ, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, norm_smul,
      PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · rw [singularChainBoundary_single_ofPath]
    have h := isIndexChain_of_finset (v := twoZeros n) (by unfold twoZeros; fun_prop)
      {e₀ n, -e₀ n} (fun x => if x = e₀ n then 1 else -1) (fun x => by simp [twoZeros_eq_zero])
      fun x hx => by
        obtain rfl | rfl : x = e₀ n ∨ x = -e₀ n := by simpa using hx
        · rw [if_pos rfl]
          exact hasIndexAt_twoZeros
        · rw [if_neg ne.symm]
          exact hasIndexAt_twoZeros'
    rw [Finset.sum_pair ne, if_pos rfl, if_neg ne.symm, Finsupp.single_neg, ← sub_eq_add_neg] at h
    exact h

/-- Non-example: the vector field `x - p` on `ℝⁿ` has no Euler chain, as its index is not zero. -/
theorem not_isEulerChain_sub (p : EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin n)))
    (c : singularChain (EuclideanSpace ℝ (Fin n)) 1) :
    ¬IsEulerChain 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) A (fun x => x - p) c := fun h => by
  have h1 := indexChain_unique h.2.2 (isIndexChain_sub p)
  have h2 := pointValue_boundary_eq_zero (f := fun _ : EuclideanSpace ℝ (Fin n) => 1) (c := c)
    fun _ _ => rfl
  rw [h1] at h2
  simp [pointValue] at h2

end Euclidean

end Published2.VectorField.IndexChainSanity
