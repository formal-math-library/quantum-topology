import Canon.Subfactor.Amenable
import Canon.Subfactor.PrincipalGraph.Sanity
import Canon.Subfactor.Index.Sanity
import Canon.PrincipalGraph.Norm.Sanity
import Canon.LambdaLattice.PrincipalGraph.Sanity
import Canon.PrincipalGraph.Pointed.Sanity
import Canon.Lemmas.Subfactor.TensorJonesTower
import Canon.Subfactor.Extremal
import Canon.Subfactor.Witnesses.EvenPermutations
import Canon.Subfactor.Witnesses.GraphNormIndex
import Canon.VonNeumann.Hyperfinite

/-!
# Tests for amenable subfactors

`Subfactor.GraphNormSqEqIndex`, the equality `‖Γ‖² = [M : N]` for arbitrary von Neumann algebras:

* The principal graph is unique up to isomorphism and isomorphic graphs have the same norm, so
  the equality may be read off any principal graph.
* In finite dimension it holds for the scalars in the operators on a space of dimension `d` (`d`
  edges, `d² = d²`).
* It fails when the smaller algebra is not a simple ring, as for the diagonal operators on `ℂ²`
  in themselves, since there is then no principal graph; with the half-line `A_∞` as principal
  graph it holds only at index `4`.
* It holds when the two algebras are given in the wrong order, a factor of type II₁ coming before
  a subfactor, which is why an amenable inclusion is asked to be an inclusion.

`Subfactor.IsAmenable`, for inclusions of factors of type II₁ of finite index:

* For factors of type II₁ with `N ≤ M` of finite index, amenability may be read off any principal
  graph: `‖Γ‖² = [M : N]`.
* Examples: a factor of type II₁ in itself (one edge, `1 = 1`) and a subfactor of index two
  (three vertices on a line, `(√2)² = 2`).
* What fails: the scalars in the matrices, where the equality holds (in the `2 × 2` matrices:
  norm `2`, index `4`) but the algebras are not of type II₁; a subfactor of type II₁ of infinite
  index; a factor of type II₁ and a proper subfactor in the wrong order; a subfactor with the
  half-line `A_∞` as principal graph and index other than `4`.
* The inequality: `‖Γ‖² ≤ [M : N]` for every subfactor of finite index, so that amenability is
  the case of equality in it; a subfactor of finite depth is amenable.
* The irreducible subfactors of the hyperfinite factor: there amenability says `‖Γ‖² = [M : N]`
  of every principal graph, and one of index two is amenable.
* Link with amenable λ-lattices: when the principal graph of a λ-lattice is a principal graph of
  the inclusion and `[M : N] = d²`, the inclusion is amenable exactly when the lattice is.
* The values: the squared norm of the principal graph of the scalars in `M_n(ℂ)` is the square `n²`
  of the modulus of the tensor λ-lattice; a subfactor of index two and the λ-lattice of index two
  are both amenable.
-/

namespace Subfactor

namespace AmenableSanity

open scoped ENNReal
open VonNeumannAlgebra PointedGraph

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-! ### Any principal graph may be used -/

/-- The equality of the squared norm and the index gives `‖Γ‖² = [M : N]` for every principal
graph `Γ`, on vertices of any universe. -/
theorem GraphNormSqEqIndex.graphNorm_sq_eq {V : Type v} {Γ : PointedGraph V}
    (h : GraphNormSqEqIndex N M)
    (hΓ : IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ) :
    Γ.graphNorm ^ 2 = jonesIndex N M := by
  obtain ⟨W, Γ', hΓ', h'⟩ := h
  rw [← h', (hΓ.isomorphic hΓ').graphNorm_eq]

/-- The equality of the squared norm and the index does not depend on the principal graph that
is chosen, nor on the universe of its vertices as long as the vertex type is small: for any
principal graph `Γ` on a small type it holds exactly when `‖Γ‖² = [M : N]`. -/
theorem graphNormSqEqIndex_iff_of_isPrincipalGraph {V : Type v} [Small.{0} V]
    {Γ : PointedGraph V}
    (hΓ : IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ) :
    GraphNormSqEqIndex N M ↔ Γ.graphNorm ^ 2 = jonesIndex N M := by
  refine ⟨fun h => GraphNormSqEqIndex.graphNorm_sq_eq h hΓ, fun h => ?_⟩
  have hiso : Γ.Isomorphic
      (⟨fun v w => Γ.adj ((equivShrink V).symm v) ((equivShrink V).symm w),
        fun v w => Γ.adj_comm _ _, equivShrink V Γ.base⟩ : PointedGraph (Shrink.{0} V)) :=
    ⟨equivShrink V, rfl, fun v w => by simp⟩
  exact ⟨_, _, hΓ.of_isomorphic hiso, by rw [← hiso.graphNorm_eq, h]⟩

/-- When the squared norm of the principal graph is the index there is a principal graph, so
the smaller algebra is a simple ring. -/
theorem GraphNormSqEqIndex.isSimpleRing (h : GraphNormSqEqIndex N M) :
    IsSimpleRing (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) := by
  obtain ⟨V, Γ, hΓ, -⟩ := h
  exact hΓ.isSimpleRing

/-- Amenability gives `‖Γ‖² = [M : N]` for every principal graph `Γ`, on vertices of any
universe. -/
theorem IsAmenable.graphNorm_sq_eq {V : Type v} {Γ : PointedGraph V} (h : IsAmenable N M)
    (hΓ : IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ) :
    Γ.graphNorm ^ 2 = jonesIndex N M :=
  GraphNormSqEqIndex.graphNorm_sq_eq h.2.2.2.2 hΓ

/-- Amenability does not depend on the principal graph that is chosen, nor on the universe of
its vertices as long as the vertex type is small: for factors `N ≤ M` of type II₁ of finite
index and any principal graph `Γ` on a small type, the inclusion is amenable exactly when
`‖Γ‖² = [M : N]`. -/
theorem isAmenable_iff_of_isPrincipalGraph (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hidx : jonesIndex N M ≠ ⊤) {V : Type v} [Small.{0} V] {Γ : PointedGraph V}
    (hΓ : IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ) :
    IsAmenable N M ↔ Γ.graphNorm ^ 2 = jonesIndex N M :=
  ⟨fun h => IsAmenable.graphNorm_sq_eq h hΓ, fun h =>
    ⟨hN, hM, hNM, hidx, (graphNormSqEqIndex_iff_of_isPrincipalGraph hΓ).2 h⟩⟩

/-! ### Examples -/

/-- The norm of a single edge is `1`. -/
theorem graphNorm_edge :
    (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0).graphNorm = 1 := by
  rw [← ENNReal.ofReal_one]
  refine graphNorm_eq_of_pos_eigenvector _ (fun _ => 1) (fun _ => one_pos) fun v => ?_
  fin_cases v <;> simp [PointedGraph.ofSimpleGraph, Fin.sum_univ_two]

/-- The norm of three vertices on a line is `√2`. -/
theorem graphNorm_line :
    (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
      fun v w => by rw [Nat.add_comm], 0⟩ : PointedGraph (Fin 3)).graphNorm =
      ENNReal.ofReal (Real.sqrt 2) := by
  refine graphNorm_eq_of_pos_eigenvector _ ![1, Real.sqrt 2, 1] (fun v => ?_) fun v => ?_
  · fin_cases v <;> simp
  · fin_cases v <;> simp [Fin.sum_univ_three]
    norm_num

/-- A factor of type II₁ is amenable as a subfactor of itself: the principal graph is a single
edge, of norm `1`, and the index is `1`. -/
theorem isAmenable_self (R : VonNeumannAlgebra H) (hR : R.IsIIOneFactor) : IsAmenable R R := by
  have hidx : jonesIndex R R = 1 := IndexSanity.jonesIndex_self hR.2.2
  refine (isAmenable_iff_of_isPrincipalGraph hR hR le_rfl (by rw [hidx]; exact ENNReal.one_ne_top)
    (isPrincipalGraph_self_of_isIIOneFactor R hR)).2 ?_
  rw [graphNorm_edge, hidx, one_pow]

/-- A subfactor of index two is amenable. In the von Neumann algebra of the affine group of the
rational line, the fixed points of the automorphism that changes the sign of the translations
by orientation-reversing maps form a subfactor of type II₁ whose principal graph has three
vertices on a line; the square of its norm `√2` is the index `2`. -/
theorem isAmenable_fixedVN_posAffine :
    IsAmenable (GroupVonNeumann.fixedVN GroupVonNeumann.posAffine)
      (GroupVonNeumann.groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))) := by
  obtain ⟨u, h1, h2, h3, h4, h5⟩ := GroupVonNeumann.exists_unit_comap_fixedVN_posAffine
  have hidx := IndexSanity.jonesIndex_fixedVN_posAffine.2.2
  refine (isAmenable_iff_of_isPrincipalGraph IndexSanity.jonesIndex_fixedVN_posAffine.1
    IndexSanity.jonesIndex_fixedVN_posAffine.2.1 (GroupVonNeumann.fixedVN_le _)
    (by rw [hidx]; exact ENNReal.ofNat_ne_top) (isPrincipalGraph_of_normalizing_unit _
    GroupVonNeumann.isSimpleRing_comap_fixedVN_posAffine u h1 h2 h3 h4 h5)).2 ?_
  rw [graphNorm_line, hidx, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- There is an amenable subfactor of type II₁ that is not trivial: its index is `2`. -/
theorem exists_isIIOneFactor_isAmenable :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        jonesIndex N M = 2 ∧ IsAmenable N M :=
  ⟨_, _, _, _, _, _, IndexSanity.jonesIndex_fixedVN_posAffine.1,
    IndexSanity.jonesIndex_fixedVN_posAffine.2.1, GroupVonNeumann.fixedVN_le _,
    IndexSanity.jonesIndex_fixedVN_posAffine.2.2, isAmenable_fixedVN_posAffine⟩

/-- The norm of two vertices joined by `n` edges is `n`. -/
theorem graphNorm_edges (n : ℕ) :
    (⟨fun v w : Fin 2 => if v = w then 0 else n, fun v w => by simp only [eq_comm], 0⟩ :
      PointedGraph (Fin 2)).graphNorm = n := by
  rw [← ENNReal.ofReal_natCast]
  refine graphNorm_eq_of_pos_eigenvector _ (fun _ => 1) (fun _ => one_pos) fun v => ?_
  fin_cases v <;> simp [Fin.sum_univ_two]

/-- For the scalars in the algebra of all operators on a Hilbert space of finite dimension `d`
the squared norm of the principal graph is the index: the principal graph has two vertices
joined by `d` edges, so the square of its norm is `d²`. -/
theorem graphNormSqEqIndex_scalarOperators_allOperators [FiniteDimensional ℂ H] [Nontrivial H] :
    GraphNormSqEqIndex (scalarOperators H) (allOperators H) := by
  have hpos : 0 < Module.finrank ℂ H := Module.finrank_pos
  have : Nonempty (Fin (Module.finrank ℂ H)) := ⟨⟨0, hpos⟩⟩
  refine (graphNormSqEqIndex_iff_of_isPrincipalGraph
    (isPrincipalGraph_scalarOperators_allOperators (stdOrthonormalBasis ℂ H))).2 ?_
  rw [graphNorm_edges, Fintype.card_fin, IndexSanity.jonesIndex_scalarOperators_allOperators]

/-- For the scalars in the algebra of the `2 × 2` matrices the squared norm of the principal
graph is the index: two edges, index `4`. -/
theorem graphNormSqEqIndex_scalarOperators_allOperators_two :
    GraphNormSqEqIndex (scalarOperators (EuclideanSpace ℂ (Fin 2)))
      (allOperators (EuclideanSpace ℂ (Fin 2))) :=
  graphNormSqEqIndex_scalarOperators_allOperators

/-! ### What fails -/

/-- The scalars are not an amenable inclusion in the algebra of all operators on a Hilbert space,
although in finite dimension the squared norm of the principal graph is the index: the algebras
are not factors of type II₁. -/
theorem not_isAmenable_scalarOperators_allOperators :
    ¬ IsAmenable (scalarOperators H) (allOperators H) := fun h =>
  VonNeumannAlgebra.not_isIIOneFactor_allOperators h.2.1

/-- The scalars in the algebra of the `2 × 2` matrices are not an amenable inclusion although the
equality of the squared norm of the principal graph and the index holds (norm `2`, index `4`),
because the algebras are not of type II₁. -/
theorem not_isAmenable_and_graphNormSqEqIndex_scalarOperators_two :
    ¬ IsAmenable (scalarOperators (EuclideanSpace ℂ (Fin 2)))
        (allOperators (EuclideanSpace ℂ (Fin 2))) ∧
      GraphNormSqEqIndex (scalarOperators (EuclideanSpace ℂ (Fin 2)))
        (allOperators (EuclideanSpace ℂ (Fin 2))) :=
  ⟨not_isAmenable_scalarOperators_allOperators,
    graphNormSqEqIndex_scalarOperators_allOperators_two⟩

/-- A subfactor of type II₁ of infinite index is not amenable: the group von Neumann algebra of
the stabiliser of a point inside that of all the permutations of `ℕ`. -/
theorem not_isAmenable_groupVN_stabilizer_perm_nat :
    ¬ IsAmenable (GroupVonNeumann.groupVN (MulAction.stabilizer (Equiv.Perm ℕ) (0 : ℕ)))
      (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))) := fun h =>
  h.2.2.2.1 IndexSanity.jonesIndex_groupVN_stabilizer_perm_nat.2.2

/-- The index of `N` over a subalgebra `M ≤ N`, the two given in the wrong order, is `1` when
`N` has a trace: the unit is a basis. -/
theorem jonesIndex_eq_one_of_ge (hN : ∃ τ, N.IsTrace τ) (hMN : M ≤ N) : jonesIndex N M = 1 := by
  obtain ⟨τ₀, hτ₀⟩ := hN
  have hd : IsDualBasis N M (fun _ : Fin 1 => (1 : H →L[ℂ] H)) (fun _ x => x) :=
    ⟨fun _ => one_mem M, fun _ x hx => hMN hx, fun _ x _ y _ => rfl, fun _ a _ x _ => rfl,
      fun x _ => by simp⟩
  unfold jonesIndex
  refine le_antisymm ?_ ?_
  · refine iInf_le_of_le 1 (iInf_le_of_le _ (iInf_le_of_le _ (iInf_le_of_le τ₀
      (iInf_le_of_le hd (iInf_le_of_le hτ₀ ?_)))))
    simp [hτ₀.map_one]
  · refine le_iInf fun n => le_iInf fun c => le_iInf fun g => le_iInf fun τ =>
      le_iInf fun hcg => le_iInf fun hτ => ?_
    have h1 : ∀ j, τ (g j (c j)) = τ (g j 1 * c j) := fun j => by
      have h := hcg.2.2.2.1 j (c j) (hMN (hcg.1 j)) 1 (one_mem M)
      rw [mul_one] at h
      rw [h, hτ.mul_comm (hMN (hcg.1 j)) (hcg.2.1 j 1 (one_mem M))]
    have h2 : ∑ j, τ (g j (c j)) = 1 := by
      rw [Finset.sum_congr rfl fun j _ => h1 j, ← hτ.map_sum Finset.univ _
        (fun j _ => mul_mem (hcg.2.1 j 1 (one_mem M)) (hMN (hcg.1 j))),
        hcg.2.2.2.2 1 (one_mem M), hτ.map_one]
    rw [h2]
    simp

/-- The squared norm of the principal graph is the index when the two algebras are given in the
wrong order, an algebra `N` with a trace coming before a factor `M ≤ N` of type II₁: the
intersection of `N` with `M` is `M`, with a single edge as principal graph, and the index is
`1`. This is why an amenable inclusion is asked to be an inclusion. -/
theorem graphNormSqEqIndex_of_ge (hM : M.IsIIOneFactor) (hN : ∃ τ, N.IsTrace τ) (hMN : M ≤ N) :
    GraphNormSqEqIndex N M := by
  have h : Subalgebra.comap M.toSubalgebra.val N.toSubalgebra =
      Subalgebra.comap M.toSubalgebra.val M.toSubalgebra := by
    ext x
    exact ⟨fun _ => x.2, fun _ => hMN x.2⟩
  have hΓ := isPrincipalGraph_self_of_isIIOneFactor M hM
  rw [← h] at hΓ
  refine (graphNormSqEqIndex_iff_of_isPrincipalGraph hΓ).2 ?_
  rw [graphNorm_edge, jonesIndex_eq_one_of_ge hN hMN, one_pow]

/-- In the wrong order, the group von Neumann algebra of the affine group of the rational line
before its subfactor of index two, the squared norm of the principal graph is the index. -/
theorem graphNormSqEqIndex_groupVN_fixedVN_posAffine :
    GraphNormSqEqIndex (GroupVonNeumann.groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ)))
      (GroupVonNeumann.fixedVN GroupVonNeumann.posAffine) :=
  graphNormSqEqIndex_of_ge IndexSanity.jonesIndex_fixedVN_posAffine.1
    IndexSanity.jonesIndex_fixedVN_posAffine.2.1.2.2 (GroupVonNeumann.fixedVN_le _)

/-- The order of the two algebras matters: the group von Neumann algebra of the affine group of
the rational line is not an amenable inclusion in its subfactor of index two, although the
squared norm of the principal graph is the index. -/
theorem not_isAmenable_groupVN_fixedVN_posAffine :
    ¬ IsAmenable (GroupVonNeumann.groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ)))
      (GroupVonNeumann.fixedVN GroupVonNeumann.posAffine) := by
  intro h
  have heq := le_antisymm (GroupVonNeumann.fixedVN_le GroupVonNeumann.posAffine) h.2.2.1
  have h2 := IndexSanity.jonesIndex_fixedVN_posAffine.2.2
  rw [heq, IndexSanity.jonesIndex_self h.1.2.2] at h2
  norm_num at h2

/-- A central idempotent of a simple ring is `0` or `1`. -/
theorem eq_zero_or_eq_one_of_mul_comm {A : Type*} [Ring A] [IsSimpleRing A] {q : A}
    (hq : q * q = q) (hc : ∀ x, x * q = q * x) : q = 0 ∨ q = 1 := by
  have hqc : q ∈ Subring.center A := Subring.mem_center_iff.2 hc
  have hF := IsSimpleRing.isField_center A
  by_cases h0 : (⟨q, hqc⟩ : Subring.center A) = 0
  · exact Or.inl (congrArg Subtype.val h0)
  · obtain ⟨w, hw⟩ := hF.mul_inv_cancel h0
    have h2 : (⟨q, hqc⟩ : Subring.center A) * ⟨q, hqc⟩ = ⟨q, hqc⟩ := Subtype.ext hq
    have h1 : (⟨q, hqc⟩ : Subring.center A) = 1 := by
      calc (⟨q, hqc⟩ : Subring.center A) = ⟨q, hqc⟩ * (⟨q, hqc⟩ * w) := by rw [hw, mul_one]
        _ = ⟨q, hqc⟩ * w := by rw [← mul_assoc, h2]
        _ = 1 := hw
    exact Or.inr (congrArg Subtype.val h1)

/-- When the squared norm of the principal graph of `N` in `M` is the index, the algebra `N` has
no central idempotent besides `0` and `1`. -/
theorem GraphNormSqEqIndex.eq_zero_or_eq_one_of_central (h : GraphNormSqEqIndex N M)
    {p : H →L[ℂ] H} (hpN : p ∈ N) (hpM : p ∈ M) (hp : p * p = p)
    (hc : ∀ x ∈ N, x ∈ M → p * x = x * p) : p = 0 ∨ p = 1 := by
  have hS := GraphNormSqEqIndex.isSimpleRing h
  have key := eq_zero_or_eq_one_of_mul_comm
    (A := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) (q := ⟨⟨p, hpM⟩, hpN⟩)
    (Subtype.ext (Subtype.ext hp))
    (fun x => Subtype.ext (Subtype.ext (hc x.1.1 x.2 x.1.2).symm))
  rcases key with h0 | h1
  · exact Or.inl (congrArg (fun x : Subalgebra.comap M.toSubalgebra.val N.toSubalgebra =>
      (x.1.1 : H →L[ℂ] H)) h0)
  · exact Or.inr (congrArg (fun x : Subalgebra.comap M.toSubalgebra.val N.toSubalgebra =>
      (x.1.1 : H →L[ℂ] H)) h1)

/-- For the algebra of the diagonal operators on `ℂ²` as a subalgebra of itself the squared norm
of the principal graph is not the index: the algebra is not a factor, and has no principal
graph. -/
theorem not_graphNormSqEqIndex_diagonal :
    ¬ GraphNormSqEqIndex
      (ofCommutant {InnerProductSpace.rankOne ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))})
      (ofCommutant {InnerProductSpace.rankOne ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))}) := by
  intro h
  set p := InnerProductSpace.rankOne ℂ (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
        (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) with hp
  have hstar : star p = p := by
    rw [ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
  have hS : ∀ g ∈ ({p} : Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
      star g ∈ ({p} : Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := by
    intro g hg
    rw [Set.mem_singleton_iff] at hg ⊢
    rw [hg, hstar]
  have hmem : p ∈ ofCommutant {p} := by
    rw [mem_ofCommutant_of_star_mem hS]
    intro g hg
    rw [Set.mem_singleton_iff.1 hg]
  have hpp : p * p = p := by
    ext v
    simp [hp, InnerProductSpace.rankOne_apply]
  rcases GraphNormSqEqIndex.eq_zero_or_eq_one_of_central h hmem hmem hpp (fun x hx _ => by
      rw [mem_ofCommutant_of_star_mem hS] at hx
      exact (hx p rfl)) with h0 | h1
  · have := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) =>
      (T (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))).ofLp 0) h0
    simp [hp, InnerProductSpace.rankOne_apply] at this
  · have := congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) =>
      (T (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))).ofLp 1) h1
    simp [hp, InnerProductSpace.rankOne_apply, EuclideanSpace.inner_single_left] at this

/-- With the half-line `A_∞`, of norm `2`, as principal graph, the squared norm of the principal
graph is the index exactly when the index is `4`. -/
theorem graphNormSqEqIndex_iff_of_isPrincipalGraph_halfLine
    (hΓ : IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
      (ofSimpleGraph (SimpleGraph.fromRel fun v w : ℕ => v + 1 = w) 0)) :
    GraphNormSqEqIndex N M ↔ jonesIndex N M = 4 := by
  rw [graphNormSqEqIndex_iff_of_isPrincipalGraph hΓ, graphNorm_halfLine_sq, eq_comm]

/-- With the half-line `A_∞`, of norm `2`, as principal graph, an inclusion of factors of type
II₁ is amenable exactly when its index is `4`. -/
theorem isAmenable_iff_of_isPrincipalGraph_halfLine (hN : N.IsIIOneFactor)
    (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hΓ : IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
      (ofSimpleGraph (SimpleGraph.fromRel fun v w : ℕ => v + 1 = w) 0)) :
    IsAmenable N M ↔ jonesIndex N M = 4 := by
  refine ⟨fun h => (graphNormSqEqIndex_iff_of_isPrincipalGraph_halfLine hΓ).1 h.2.2.2.2,
    fun h => ⟨hN, hM, hNM, ?_, (graphNormSqEqIndex_iff_of_isPrincipalGraph_halfLine hΓ).2 h⟩⟩
  rw [h]
  exact ENNReal.ofNat_ne_top

/-- An inclusion of index above `4` with the half-line `A_∞` as principal graph is not
amenable. -/
theorem not_isAmenable_of_isPrincipalGraph_halfLine
    (hΓ : IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)
      (ofSimpleGraph (SimpleGraph.fromRel fun v w : ℕ => v + 1 = w) 0))
    (h : 4 < jonesIndex N M) : ¬ IsAmenable N M := fun ha =>
  h.ne' ((graphNormSqEqIndex_iff_of_isPrincipalGraph_halfLine hΓ).1 ha.2.2.2.2)

/-! ### The inequality -/

/-- The squared norm of every principal graph of a subfactor of finite index is at most the
index. -/
theorem graphNorm_sq_le_jonesIndex (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hidx : jonesIndex N M ≠ ⊤) {V : Type v} {Γ : PointedGraph V}
    (hΓ : IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ) :
    Γ.graphNorm ^ 2 ≤ jonesIndex N M :=
  (sq_graphNorm_le_jonesIndex_of_isPrincipalGraph hN hM hNM hidx hΓ).1

/-- Amenability is equality in the inequality: a subfactor of finite index is amenable exactly
when the index is at most the squared norm of its principal graph. -/
theorem isAmenable_iff_jonesIndex_le (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hidx : jonesIndex N M ≠ ⊤) {V : Type v} [Small.{0} V] {Γ : PointedGraph V}
    (hΓ : IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ) :
    IsAmenable N M ↔ jonesIndex N M ≤ Γ.graphNorm ^ 2 :=
  (isAmenable_iff_of_isPrincipalGraph hN hM hNM hidx hΓ).trans
    ⟨fun h => h.ge, fun h => le_antisymm (graphNorm_sq_le_jonesIndex hN hM hNM hidx hΓ) h⟩

/-- A subfactor of finite index and finite depth is amenable. -/
theorem isAmenable_of_isFiniteDepth (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hidx : jonesIndex N M ≠ ⊤)
    (hfd : IsFiniteDepth (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)) :
    IsAmenable N M := by
  obtain ⟨V, -, Γ, hΓ⟩ := id hfd
  exact ((sq_graphNorm_le_jonesIndex_of_isPrincipalGraph hN hM hNM hidx hΓ).2 hfd).2

/-! ### Irreducible subfactors of the hyperfinite factor -/

/-- An amenable irreducible subfactor of index two of the hyperfinite factor of type II₁: the
fixed points of the sign automorphism of the von Neumann algebra of the finitary permutations of
`ℕ`. The square of the norm of each of its principal graphs is `2`. -/
theorem exists_isIrreducible_isHyperfinite_isAmenable :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsIrreducible N M ∧ M.IsIIOneFactor ∧ M.IsHyperfiniteB ∧
        jonesIndex N M = 2 ∧ IsAmenable N M ∧
        ∀ (V : Type) (Γ : PointedGraph V),
          IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ →
          Γ.graphNorm ^ 2 = 2 := by
  have hidx : jonesIndex (GroupVonNeumann.fixedVN GroupVonNeumann.evenFinitaryPerm)
      (GroupVonNeumann.groupVN (⊤ : Subgroup ↥GroupVonNeumann.finitaryPerm)) = 2 :=
    IndexSanity.jonesIndex_fixedVN _
      (fun _ _ ha hb => GroupVonNeumann.mul_mem_evenFinitaryPerm_of_notMem ha hb)
      (GroupVonNeumann.swap_notMem_evenFinitaryPerm (a := 0) (b := 1) (by decide))
  obtain ⟨hΓ, -⟩ := isPrincipalGraph_fixedVN GroupVonNeumann.evenFinitaryPerm
    (fun _ _ ha hb => GroupVonNeumann.mul_mem_evenFinitaryPerm_of_notMem ha hb)
    (GroupVonNeumann.swap_notMem_evenFinitaryPerm (a := 0) (b := 1) (by decide))
    GroupVonNeumann.exists_mem_evenFinitaryPerm_ne_one
    GroupVonNeumann.infinite_conj_evenFinitaryPerm
  have ha : IsAmenable (GroupVonNeumann.fixedVN GroupVonNeumann.evenFinitaryPerm)
      (GroupVonNeumann.groupVN (⊤ : Subgroup ↥GroupVonNeumann.finitaryPerm)) :=
    isAmenable_of_isFiniteDepth GroupVonNeumann.isIIOneFactor_fixedVN_evenFinitaryPerm
      GroupVonNeumann.isIIOneFactor_groupVN_top_finitaryPerm (GroupVonNeumann.fixedVN_le _)
      (by rw [hidx]; exact ENNReal.ofNat_ne_top) ⟨Fin 3, inferInstance, _, hΓ⟩
  exact ⟨GroupVonNeumann.GroupL2 ↥GroupVonNeumann.finitaryPerm, inferInstance, inferInstance,
    inferInstance, _, _,
    ⟨GroupVonNeumann.fixedVN_le _, fun x hx hxN =>
      GroupVonNeumann.exists_eq_smul_one_of_comm _ GroupVonNeumann.infinite_conj_evenFinitaryPerm
        (GroupVonNeumann.mul_rightRegular_of_mem_groupVN hx)
        (fun _ hh => mem_commutant_iff.mp hxN _ (GroupVonNeumann.leftRegular_mem_fixedVN _ hh))⟩,
    GroupVonNeumann.isIIOneFactor_groupVN_top_finitaryPerm,
    ⟨fun n => GroupVonNeumann.groupSpan
        ((GroupVonNeumann.permBelow n).subgroupOf GroupVonNeumann.finitaryPerm),
      GroupVonNeumann.groupSpan_subgroupOf_permBelow_mono,
      GroupVonNeumann.finiteDimensional_groupSpan_subgroupOf_permBelow,
      GroupVonNeumann.image_ofCLM_groupVN_top_finitaryPerm⟩,
    hidx, ha, fun V Γ h => (IsAmenable.graphNorm_sq_eq ha h).trans hidx⟩

/-- For an irreducible subfactor `N` of the hyperfinite factor `M`, of finite index, amenability
is the equality `‖Γ‖² = [M : N]` of every principal graph, and there is one. -/
theorem isAmenable_iff_of_isIrreducible_of_isHyperfinite {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H}
    (hirr : IsIrreducible N M) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (_hR : M.IsHyperfiniteB) (hidx : jonesIndex N M ≠ ⊤) :
    IsAmenable N M ↔ ∀ (V : Type) (Γ : PointedGraph V),
      IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ →
        Γ.graphNorm ^ 2 = jonesIndex N M := by
  refine ⟨fun h V Γ hΓ => IsAmenable.graphNorm_sq_eq h hΓ, fun h => ?_⟩
  obtain ⟨⟨V, Γ, hΓ⟩, -⟩ := exists_isPrincipalGraph_of_isIIOneFactor N M hN hM hirr.1 hidx
  exact (isAmenable_iff_of_isPrincipalGraph hN hM hirr.1 hidx hΓ).2 (h V Γ hΓ)

/-! ### Amenable λ-lattices -/

/-- Link with amenable λ-lattices. If a principal graph of the inclusion `N ≤ M` of factors of
type II₁ is isomorphic to the principal graph of a λ-lattice `L` and the index is the square of
the modulus of `L`, as is the case when `L` is the standard invariant of a subfactor, then the
inclusion is amenable exactly when `L` is. -/
theorem isAmenable_iff_lambdaLattice_isAmenable {𝔄 : Type w} [Ring 𝔄] [StarRing 𝔄]
    [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] (L : LambdaLattice 𝔄) {V : Type v} [Small.{0} V]
    {Γ : PointedGraph V}
    (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hΓ : IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ)
    (hiso : Γ.Isomorphic L.principalGraph)
    (hindex : jonesIndex N M = ENNReal.ofReal (L.modulus ^ 2)) :
    IsAmenable N M ↔ L.IsAmenable := by
  rw [isAmenable_iff_of_isPrincipalGraph hN hM hNM (by rw [hindex]; exact ENNReal.ofReal_ne_top)
    hΓ, hiso.graphNorm_eq, hindex]
  rfl

/-! ### Subfactors and λ-lattices at the values -/

section Values

open LambdaLattice TensorTower

/-- Every principal graph of the scalars in the level `1` of the tower of matrix algebras has
the squared norm `n²`, the square of the modulus of the tensor λ-lattice and the dimension of
the level `1` over the scalars. -/
theorem graphNorm_sq_of_isPrincipalGraph_bot_level_one (n : ℕ) [NeZero n] {V : Type v}
    {Γ : PointedGraph V} (hΓ : IsPrincipalGraph (⊥ : Subalgebra ℂ ↥(level n 1)) Γ) :
    Γ.graphNorm ^ 2 = ENNReal.ofReal ((tensorLattice n).modulus ^ 2) := by
  rw [(hΓ.isomorphic (isPrincipalGraph_bot_level_one n)).graphNorm_eq]
  exact tensorLattice_isAmenable n

/-- The index of the subfactor of index two is the square of the modulus `√2` of the λ-lattice
of index two. -/
theorem jonesIndex_fixedVN_posAffine_eq_modulus_sq :
    jonesIndex (GroupVonNeumann.fixedVN GroupVonNeumann.posAffine)
      (GroupVonNeumann.groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))) =
      ENNReal.ofReal (indexTwo.modulus ^ 2) := by
  rw [IndexSanity.jonesIndex_fixedVN_posAffine.2.2]
  show (2 : ℝ≥0∞) = ENNReal.ofReal (√2 ^ 2)
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

/-- The two notions of amenability agree on the subfactor of index two and the λ-lattice of
index two, and both hold. -/
theorem isAmenable_fixedVN_posAffine_iff_indexTwo :
    (IsAmenable (GroupVonNeumann.fixedVN GroupVonNeumann.posAffine)
      (GroupVonNeumann.groupVN (⊤ : Subgroup (ℚ ≃ᵃ[ℚ] ℚ))) ↔ indexTwo.IsAmenable) ∧
      indexTwo.IsAmenable :=
  ⟨isAmenable_iff_lambdaLattice_isAmenable indexTwo IndexSanity.jonesIndex_fixedVN_posAffine.1
    IndexSanity.jonesIndex_fixedVN_posAffine.2.1 (GroupVonNeumann.fixedVN_le _)
    isPrincipalGraph_fixedVN_posAffine_indexTwo (isomorphic_refl _)
    jonesIndex_fixedVN_posAffine_eq_modulus_sq, indexTwo_isAmenable⟩

end Values

end AmenableSanity

end Subfactor
