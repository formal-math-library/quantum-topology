import Canon.Other.Proofs.Lemmas.Subfactor.HyperfiniteUniqueness.MatrixApproximation
import Canon.Other.Proofs.Lemmas.Subfactor.HyperfiniteGroup

/-!
# Uniqueness of the hyperfinite II₁ factor

Two hyperfinite II₁ factors have increasing sequences of unital matrix subalgebras of the same
sizes, dense in the norm of the trace. The isometry of the L² spaces matching them conjugates
one standard representation onto the other, so the factors are isomorphic.

## Main results

* `Canon.FiniteVonNeumannAlgebra.exists_starAlgEquiv_of_isHyperfinite`
-/

open Filter Topology Matrix
open scoped InnerProductSpace ComplexOrder Kronecker

universe u v

namespace Canon.FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {Q : Type v} [CStarAlgebra Q] [FiniteVonNeumannAlgebra Q] [IIOneFactor Q]

omit [IIOneFactor M] in
/-- A hyperfinite algebra has an increasing sequence of finite sets whose spans are dense. -/
theorem exists_finset_span_dense (hM : IsHyperfinite M) :
    ∃ F : ℕ → Finset M, Monotone F ∧ ∀ x : M, ∀ ε > (0 : ℝ), ∃ n,
      ∃ y ∈ Submodule.span ℂ (F n : Set M), ‖toL2 (x - y)‖ < ε := by
  classical
  obtain ⟨A, hmono, hfd, hA⟩ := hM
  have hB : ∀ n, ((A n).comap (leftMul (M := M))).toSubalgebra.toSubmodule.FG := fun n => by
    have := hfd n
    let f : (A n).comap (leftMul (M := M)) →ₗ[ℂ] A n :=
      { toFun := fun a => ⟨leftMul (a : M), a.2⟩
        map_add' := fun a b => Subtype.ext (map_add leftMul (a : M) b)
        map_smul' := fun c a => Subtype.ext (map_smul leftMul c (a : M)) }
    have : FiniteDimensional ℂ ((A n).comap (leftMul (M := M))).toSubalgebra.toSubmodule :=
      FiniteDimensional.of_injective f fun a b hab =>
        Subtype.ext (leftMul_injective (congrArg Subtype.val hab))
    exact (Submodule.fg_iff_finiteDimensional _).2 this
  choose s hs using hB
  refine ⟨fun n => (Finset.range (n + 1)).biUnion s,
    fun m n h => Finset.biUnion_subset_biUnion_of_subset_left _
      (Finset.range_subset_range.2 (by omega)), fun x ε hε => ?_⟩
  have hx : leftMul x ∈ Set.centralizer (Set.centralizer (⋃ n, (A n : Set (L2 M →L[ℂ] L2 M)))) :=
    hA ▸ (⟨x, rfl⟩ : leftMul x ∈ ((leftMul (M := M)).range : Set (L2 M →L[ℂ] L2 M)))
  obtain ⟨_, hv, hlt⟩ := Metric.mem_closure_iff.1
    (apply_mem_closure_of_mem_centralizer_centralizer hmono hx (toL2 1)) ε hε
  obtain ⟨n, T, hT, rfl⟩ := Set.mem_iUnion.1 hv
  obtain ⟨y, rfl⟩ : T ∈ ((leftMul (M := M)).range : Set (L2 M →L[ℂ] L2 M)) :=
    hA ▸ Set.subset_centralizer_centralizer (Set.mem_iUnion.2 ⟨n, hT⟩)
  change dist (leftMul x (toL2 1)) (leftMul y (toL2 1)) < ε at hlt
  rw [leftMul_toL2, leftMul_toL2, mul_one, mul_one, dist_eq_norm, ← map_sub] at hlt
  refine ⟨n, y, Submodule.span_mono ?_ (hs n ▸ hT : y ∈ Submodule.span ℂ (s n : Set M)), hlt⟩
  exact Finset.coe_subset.2 (Finset.subset_biUnion_of_mem s (Finset.self_mem_range_succ n))

omit [IIOneFactor M] in
/-- Subalgebras near ever larger spanning sets, with errors tending to zero, are dense. -/
theorem exists_near_of_finset_span {F : ℕ → Finset M} (hF : Monotone F)
    (hd : ∀ x : M, ∀ ε > (0 : ℝ), ∃ n, ∃ y ∈ Submodule.span ℂ (F n : Set M), ‖toL2 (x - y)‖ < ε)
    (S : ℕ → Submodule ℂ M)
    (hS : ∀ n, ∀ x ∈ F n, ∃ a ∈ S n, ‖toL2 (x - a)‖ < 1 / ((n : ℝ) + 1))
    (x : M) {ε : ℝ} (hε : 0 < ε) : ∃ n, ∃ a ∈ S n, ‖toL2 (x - a)‖ < ε := by
  classical
  obtain ⟨n₀, y, hy, hlt⟩ := hd x (ε / 2) (half_pos hε)
  suffices ∀ᶠ n in atTop, ∃ a ∈ S n, ‖toL2 (y - a)‖ < ε / 2 by
    obtain ⟨n, a, ha, hlt'⟩ := this.exists
    refine ⟨n, a, ha, ?_⟩
    rw [← sub_add_sub_cancel x y a, map_add]
    exact (norm_add_le _ _).trans_lt (by linarith)
  revert hy
  suffices ∀ δ > (0 : ℝ), y ∈ Submodule.span ℂ (F n₀ : Set M) →
      ∀ᶠ n in atTop, ∃ a ∈ S n, ‖toL2 (y - a)‖ < δ from this _ (half_pos hε)
  intro δ hδ hy
  clear hlt
  induction hy using Submodule.span_induction generalizing δ with
  | mem z hz =>
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
    refine eventually_atTop.2 ⟨max n₀ K, fun n hn => ?_⟩
    obtain ⟨a, ha, hlt⟩ := hS n z (hF (le_of_max_le_left hn) hz)
    refine ⟨a, ha, hlt.trans (lt_of_le_of_lt ?_ hK)⟩
    have : (K : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
    gcongr
  | zero => exact Eventually.of_forall fun n => ⟨0, zero_mem _, by simpa using hδ⟩
  | add z z' _ _ h h' =>
    filter_upwards [h _ (half_pos hδ), h' _ (half_pos hδ)] with n ⟨a, ha, hla⟩ ⟨b, hb, hlb⟩
    refine ⟨a + b, add_mem ha hb, ?_⟩
    rw [add_sub_add_comm, map_add]
    exact (norm_add_le _ _).trans_lt (by linarith)
  | smul c z _ h =>
    filter_upwards [h (δ / (‖c‖ + 1)) (by positivity)] with n ⟨a, ha, hla⟩
    refine ⟨c • a, Submodule.smul_mem _ c ha, ?_⟩
    rw [← smul_sub, map_smul, norm_smul]
    have h1 := mul_le_mul_of_nonneg_left hla.le (norm_nonneg c)
    have h2 : ‖c‖ * (δ / (‖c‖ + 1)) < δ := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
    linarith

/-- A pair of unital embeddings of one matrix algebra in the two factors. -/
structure MatrixPair (M : Type u) [CStarAlgebra M] (Q : Type v) [CStarAlgebra Q] where
  /-- The size of the matrices. -/
  size : ℕ
  /-- The size is positive. -/
  size_ne : size ≠ 0
  /-- The embedding in the first algebra. -/
  left : Matrix (Fin size) (Fin size) ℂ →⋆ₐ[ℂ] M
  /-- The embedding in the second algebra. -/
  right : Matrix (Fin size) (Fin size) ℂ →⋆ₐ[ℂ] Q

/-- One pair extends another if every matrix of the first has an image in the second with the
same two values. -/
def MatrixPair.Extends (q p : MatrixPair M Q) : Prop :=
  ∀ X, ∃ Y, q.left Y = p.left X ∧ q.right Y = p.right X

/-- Two hyperfinite II₁ factors contain matrix algebras of a common size near given elements and
extending given ones. -/
theorem exists_matrixPair_extends (hM : IsHyperfinite M) (hQ : IsHyperfinite Q)
    (p : MatrixPair M Q) (F : Finset M) (F' : Finset Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : MatrixPair M Q, q.Extends p ∧ (∀ x ∈ F, ∃ X, ‖toL2 (x - q.left X)‖ < ε) ∧
      ∀ x ∈ F', ∃ X, ‖toL2 (x - q.right X)‖ < ε := by
  obtain ⟨K, hK⟩ := exists_matrix_refinement hM p.size_ne p.left F hε
  obtain ⟨K', hK'⟩ := exists_matrix_refinement hQ p.size_ne p.right F' hε
  set m := K + K' + 1
  obtain ⟨ψ, hψ, hF⟩ := hK m (by omega) (by omega)
  obtain ⟨ψ', hψ', hF'⟩ := hK' m (by omega) (by omega)
  let c := StarAlgEquiv.ofAlgEquiv (reindexAlgEquiv ℂ ℂ (finProdFinEquiv (m := p.size) (n := m)))
    fun X => by simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix]
  refine ⟨⟨p.size * m, mul_ne_zero p.size_ne (by omega), ψ.comp c.symm.toStarAlgHom,
    ψ'.comp c.symm.toStarAlgHom⟩, fun X => ⟨c (X ⊗ₖ 1), ?_, ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [StarAlgHom.comp_apply]
    exact (congrArg ψ (c.symm_apply_apply _)).trans (hψ X)
  · simp only [StarAlgHom.comp_apply]
    exact (congrArg ψ' (c.symm_apply_apply _)).trans (hψ' X)
  · obtain ⟨X, hX⟩ := hF x hx
    refine ⟨c X, ?_⟩
    show ‖toL2 (x - ψ (c.symm (c X)))‖ < ε
    rwa [StarAlgEquiv.symm_apply_apply]
  · obtain ⟨X, hX⟩ := hF' x hx
    refine ⟨c X, ?_⟩
    show ‖toL2 (x - ψ' (c.symm (c X)))‖ < ε
    rwa [StarAlgEquiv.symm_apply_apply]

/-- Two hyperfinite II₁ factors have dense increasing sequences of matrix algebras of the same
sizes. -/
theorem exists_dense_matrixPairs (hM : IsHyperfinite M) (hQ : IsHyperfinite Q) :
    ∃ P : ℕ → MatrixPair M Q, (∀ m n, m ≤ n → (P n).Extends (P m)) ∧
      (∀ x : M, ∀ ε > (0 : ℝ), ∃ n X, ‖toL2 (x - (P n).left X)‖ < ε) ∧
      ∀ x : Q, ∀ ε > (0 : ℝ), ∃ n X, ‖toL2 (x - (P n).right X)‖ < ε := by
  obtain ⟨F, hF, hFd⟩ := exists_finset_span_dense hM
  obtain ⟨F', hF', hFd'⟩ := exists_finset_span_dense hQ
  choose next hext hnext hnext' using fun (n : ℕ) (p : MatrixPair M Q) =>
    exists_matrixPair_extends hM hQ p (F n) (F' n) (ε := 1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  let t : Matrix (Fin 1) (Fin 1) ℂ →⋆ₐ[ℂ] M := matrixHom (fun _ => 1) 1
    (fun i j => by simp [Subsingleton.elim i j]) (by simp) (by simp)
  let t' : Matrix (Fin 1) (Fin 1) ℂ →⋆ₐ[ℂ] Q := matrixHom (fun _ => 1) 1
    (fun i j => by simp [Subsingleton.elim i j]) (by simp) (by simp)
  let P : ℕ → MatrixPair M Q := fun n => Nat.rec (next 0 ⟨1, one_ne_zero, t, t'⟩)
    (fun k p => next (k + 1) p) n
  have hP : ∀ n, ∃ p, P n = next n p := fun n => Nat.casesOn n ⟨_, rfl⟩ fun k => ⟨P k, rfl⟩
  refine ⟨P, fun m n h => ?_, fun x ε hε => ?_, fun x ε hε => ?_⟩
  · induction n, h using Nat.le_induction with
    | base => exact fun X => ⟨X, rfl, rfl⟩
    | succ n _ ih =>
      intro X
      obtain ⟨Y, h1, h2⟩ := ih X
      obtain ⟨Z, h3, h4⟩ := hext (n + 1) (P n) Y
      exact ⟨Z, h3.trans h1, h4.trans h2⟩
  · obtain ⟨n, a, ⟨X, rfl⟩, hlt⟩ := exists_near_of_finset_span hF hFd
      (fun n => (P n).left.toAlgHom.toLinearMap.range) (fun n y hy => by
        obtain ⟨p, hp⟩ := hP n
        obtain ⟨X, hX⟩ := hnext n p y hy
        rw [hp]
        exact ⟨_, ⟨X, rfl⟩, hX⟩) x hε
    exact ⟨n, X, hlt⟩
  · obtain ⟨n, a, ⟨X, rfl⟩, hlt⟩ := exists_near_of_finset_span hF' hFd'
      (fun n => (P n).right.toAlgHom.toLinearMap.range) (fun n y hy => by
        obtain ⟨p, hp⟩ := hP n
        obtain ⟨X, hX⟩ := hnext' n p y hy
        rw [hp]
        exact ⟨_, ⟨X, rfl⟩, hX⟩) x hε
    exact ⟨n, X, hlt⟩

/-- Any two hyperfinite II₁ factors are isomorphic by a trace-preserving ⋆-isomorphism. -/
theorem exists_starAlgEquiv_of_isHyperfinite (hM : IsHyperfinite M) (hQ : IsHyperfinite Q) :
    ∃ θ : M ≃⋆ₐ[ℂ] Q, ∀ x, tr (θ x) = tr x := by
  obtain ⟨P, hP, hd, hd'⟩ := exists_dense_matrixPairs hM hQ
  let S : Submodule ℂ (M × Q) :=
    { carrier := {z | ∃ n X, (P n).left X = z.1 ∧ (P n).right X = z.2}
      add_mem' := fun {a b} ⟨m, X, h1, h2⟩ ⟨n, Y, h3, h4⟩ => by
        obtain ⟨X', h5, h6⟩ := hP m _ (le_max_left m n) X
        obtain ⟨Y', h7, h8⟩ := hP n _ (le_max_right m n) Y
        exact ⟨_, X' + Y', by simp [h5, h7, h1, h3], by simp [h6, h8, h2, h4]⟩
      zero_mem' := ⟨0, 0, by simp, by simp⟩
      smul_mem' := fun c a ⟨m, X, h1, h2⟩ => ⟨m, c • X, by simp [h1], by simp [h2]⟩ }
  let f : S →ₗ[ℂ] L2 M := toL2.comp ((LinearMap.fst ℂ M Q).comp S.subtype)
  let g : S →ₗ[ℂ] L2 Q := toL2.comp ((LinearMap.snd ℂ M Q).comp S.subtype)
  have hfg : ∀ z, ‖g z‖ = ‖f z‖ := fun ⟨z, n, X, h1, h2⟩ => by
    show ‖toL2 z.2‖ = ‖toL2 z.1‖
    have : Nonempty (Fin (P n).size) := ⟨⟨0, Nat.pos_of_ne_zero (P n).size_ne⟩⟩
    rw [← h1, ← h2, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toL2_map_matrix_sq,
      norm_toL2_map_matrix_sq]
  have hdf : DenseRange f := fun ξ => Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨x, hx⟩ := (denseRange_toL2 (M := M)).exists_dist_lt ξ (half_pos hε)
    obtain ⟨n, X, hX⟩ := hd x (ε / 2) (half_pos hε)
    refine ⟨f ⟨((P n).left X, (P n).right X), n, X, rfl, rfl⟩, ⟨_, rfl⟩, ?_⟩
    refine (dist_triangle _ (toL2 x) _).trans_lt ?_
    have h : dist (toL2 x) (toL2 ((P n).left X)) < ε / 2 := by
      rwa [dist_eq_norm, ← map_sub]
    show dist ξ (toL2 x) + dist (toL2 x) (toL2 ((P n).left X)) < ε
    linarith
  have hdg : DenseRange g := fun ξ => Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨x, hx⟩ := (denseRange_toL2 (M := Q)).exists_dist_lt ξ (half_pos hε)
    obtain ⟨n, X, hX⟩ := hd' x (ε / 2) (half_pos hε)
    refine ⟨g ⟨((P n).left X, (P n).right X), n, X, rfl, rfl⟩, ⟨_, rfl⟩, ?_⟩
    refine (dist_triangle _ (toL2 x) _).trans_lt ?_
    have h : dist (toL2 x) (toL2 ((P n).right X)) < ε / 2 := by
      rwa [dist_eq_norm, ← map_sub]
    show dist ξ (toL2 x) + dist (toL2 x) (toL2 ((P n).right X)) < ε
    linarith
  let U : L2 M →L[ℂ] L2 Q := g.extendOfNorm f
  let U' : L2 Q →L[ℂ] L2 M := f.extendOfNorm g
  have hU : ∀ z, U (f z) = g z :=
    LinearMap.extendOfNorm_eq hdf ⟨1, fun z => by rw [one_mul, hfg]⟩
  have hU' : ∀ z, U' (g z) = f z :=
    LinearMap.extendOfNorm_eq hdg ⟨1, fun z => by rw [one_mul, hfg]⟩
  have hUU : ∀ ξ, U' (U ξ) = ξ := congrFun (hdf.equalizer (U'.continuous.comp U.continuous)
    continuous_id (funext fun z => by simp [hU, hU']))
  have hUU' : ∀ ξ, U (U' ξ) = ξ := congrFun (hdg.equalizer (U.continuous.comp U'.continuous)
    continuous_id (funext fun z => by simp [hU, hU']))
  have hnorm : ∀ ξ, ‖U ξ‖ = ‖ξ‖ := congrFun (hdf.equalizer (U.continuous.norm) continuous_norm
    (funext fun z => by simp [hU, hfg]))
  let W : L2 M ≃ₗᵢ[ℂ] L2 Q :=
    { toFun := U, invFun := U', left_inv := hUU, right_inv := hUU'
      map_add' := map_add U, map_smul' := map_smul U, norm_map' := hnorm }
  let C := W.conjStarAlgEquiv
  have hC : ∀ n X, C (leftMul ((P n).left X)) = leftMul ((P n).right X) := fun n X => by
    refine ContinuousLinearMap.ext fun ξ => congrFun (hdg.equalizer
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (funext ?_)) ξ
    rintro ⟨z, m, Y, h1, h2⟩
    show U (leftMul ((P n).left X) (U' (g ⟨z, m, Y, h1, h2⟩))) =
      leftMul ((P n).right X) (g ⟨z, m, Y, h1, h2⟩)
    rw [hU']
    obtain ⟨X', h5, h6⟩ := hP n _ (le_max_left n m) X
    obtain ⟨Y', h7, h8⟩ := hP m _ (le_max_right n m) Y
    have h := hU ⟨((P n).left X * z.1, (P n).right X * z.2), _, X' * Y',
      by simp [h5, h7, h1], by simp [h6, h8, h2]⟩
    show U (leftMul ((P n).left X) (toL2 z.1)) = leftMul ((P n).right X) (toL2 z.2)
    rw [leftMul_toL2, leftMul_toL2]
    exact h
  have hfwd : ∀ x, ∃ b : Q, C (leftMul x) = leftMul b := fun x => by
    obtain ⟨b, hb⟩ := exists_leftMul_eq (T := C (leftMul x)) fun c => by
      have h := leftMul_mem_centralizer_centralizer (U := ⋃ n, Set.range (P n).left)
        (fun x ε hε => by
          obtain ⟨n, X, hX⟩ := hd x ε hε
          exact ⟨_, Set.mem_iUnion.2 ⟨n, X, rfl⟩, by rwa [← norm_toL2]⟩) x
        (C.symm (rightMul c)) (by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨n, X, rfl⟩ := Set.mem_iUnion.1 hz
        apply EquivLike.injective C
        rw [map_mul, map_mul, StarAlgEquiv.apply_symm_apply, hC, leftMul_comp_rightMul])
      have h' := congrArg C h
      rw [map_mul, map_mul, StarAlgEquiv.apply_symm_apply] at h'
      exact h'.symm
    exact ⟨b, hb.symm⟩
  have hbwd : ∀ y : Q, ∃ b : M, C.symm (leftMul y) = leftMul b := by
    intro y
    obtain ⟨b, hb⟩ := exists_leftMul_eq (T := C.symm (leftMul y)) fun c => by
      have h := leftMul_mem_centralizer_centralizer (U := ⋃ n, Set.range (P n).right)
        (fun x ε hε => by
          obtain ⟨n, X, hX⟩ := hd' x ε hε
          exact ⟨_, Set.mem_iUnion.2 ⟨n, X, rfl⟩, by rwa [← norm_toL2]⟩) y (C (rightMul c)) (by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨n, X, rfl⟩ := Set.mem_iUnion.1 hz
        rw [← hC, ← map_mul, ← map_mul, leftMul_comp_rightMul])
      have h' := congrArg C.symm h
      rw [map_mul, map_mul, StarAlgEquiv.symm_apply_apply] at h'
      exact h'.symm
    exact ⟨b, hb.symm⟩
  choose θ hθ using hfwd
  have hinj : ∀ {a b : Q}, leftMul a = leftMul b → a = b := fun h => leftMul_injective h
  let φ : M →⋆ₐ[ℂ] Q :=
    { toFun := θ
      map_one' := hinj (by rw [← hθ, map_one, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [map_mul, ← hθ, ← hθ, ← hθ, map_mul, map_mul])
      map_zero' := hinj (by rw [← hθ, map_zero, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [map_add, ← hθ, ← hθ, ← hθ, map_add, map_add])
      commutes' := fun c => hinj (by
        rw [← hθ]
        simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one])
      map_star' := fun a => hinj (by rw [map_star, ← hθ, ← hθ, map_star, map_star]) }
  have hφ : Function.Bijective φ := by
    refine ⟨fun a b h => ?_, fun y => ?_⟩
    · apply leftMul_injective
      apply EquivLike.injective C
      rw [hθ, hθ]
      exact congrArg leftMul h
    · obtain ⟨b, hb⟩ := hbwd y
      refine ⟨b, hinj ?_⟩
      show leftMul (θ b) = leftMul y
      rw [← hθ, ← hb, StarAlgEquiv.apply_symm_apply]
  refine ⟨StarAlgEquiv.ofBijective φ hφ, fun x => ?_⟩
  have h1 : U (toL2 1) = toL2 1 := by
    have h := hU ⟨((P 0).left 1, (P 0).right 1), 0, 1, rfl, rfl⟩
    simpa [f, g] using h
  have h1' : U' (toL2 1) = toL2 1 := by rw [← h1, hUU]
  show tr (θ x) = tr x
  have h := congrArg (fun T : L2 Q →L[ℂ] L2 Q => ⟪toL2 (1 : Q), T (toL2 1)⟫_ℂ) (hθ x)
  simp only [leftMul_toL2, mul_one, inner_toL2, star_one, one_mul] at h
  rw [← h]
  show ⟪toL2 (1 : Q), W (leftMul x (U' (toL2 1)))⟫_ℂ = tr x
  rw [h1', show toL2 (1 : Q) = W (toL2 1) from h1.symm, W.inner_map_map, leftMul_toL2,
    inner_toL2]
  simp

end Canon.FiniteVonNeumannAlgebra
