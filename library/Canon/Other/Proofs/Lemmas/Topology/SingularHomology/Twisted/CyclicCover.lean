import Canon.Other.Proofs.Lemmas.Topology.PuncturedBox
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.GermLocal
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.Convex
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.Localization

/-!
# Twisted chains of a cyclic cover

Potentials glue along the union of two open sets, and so does the vanishing of the homology they
detect. On four convex pieces in cyclic order the product of the units along a loop through the
pieces decides: if it is `1` the twist has a potential on the union, and if it differs from `1` by
a unit the twisted chains of the union are acyclic.

## Main results

* `Canon.EdgeTwist.exists_potential_of_prod_eq_one`
* `Canon.EdgeTwist.isRelAcyclic_of_isUnit_sub_one`
* `Canon.EdgeTwist.finite_homology_of_isCyclicCover`
-/

noncomputable section

open Finsupp Set Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {A B P Q : Set X}
  {w w' : X → Rˣ} {k : ℕ}

/-- The chains within two disjoint open sets split. -/
lemma twistedWithin_union_le_of_disjoint (hA : IsOpen A) (hB : IsOpen B) (h : Disjoint A B) :
    twistedWithin R (A ∪ B) k ≤ twistedWithin R A k ⊔ twistedWithin R B k := by
  rw [← EdgeTwist.twistedSmall_cond]
  intro z hz σ hσ
  have : PreconnectedSpace (ClosedSimplex k) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  rcases (isPreconnected_range σ.continuous).subset_or_subset hA hB h (hz hσ) with h' | h'
  exacts [⟨true, h'⟩, ⟨false, h'⟩]

/-- A chain within each of two disjoint sets vanishes. -/
lemma eq_zero_of_mem_within_disjoint (h : Disjoint A B) {c : TwistedChains X R k}
    (hA : c ∈ twistedWithin R A k) (hB : c ∈ twistedWithin R B k) : c = 0 := by
  have hc : c ∈ twistedWithin R (A ∩ B) k := by rw [twistedWithin_inter]; exact ⟨hA, hB⟩
  rwa [h.inter_eq, twistedWithin_empty, Submodule.mem_bot] at hc

/-- Proportional weights give proportional weighted numbers of points. -/
lemma weightSum_eq_mul {a : Rˣ} (h : ∀ p ∈ A, w p = a * w' p) {z : TwistedChains X R 0}
    (hz : z ∈ twistedWithin R A 0) : weightSum w z = (a : R) * weightSum w' z := by
  simp only [weightSum, linearCombination_apply, Finsupp.sum, Finset.mul_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [h _ (hz hσ ⟨_, rfl⟩), Units.val_mul, mul_left_comm]

omit [TopologicalSpace X] in
/-- The union of four sets. -/
lemma iUnion_fin_four (U : Fin 4 → Set X) : ⋃ i, U i = U 0 ∪ U 1 ∪ U 2 ∪ U 3 := by
  ext x
  simp only [mem_iUnion, mem_union, Fin.exists_fin_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    IsEmpty.exists_iff, or_false, or_assoc]
  rfl

/-- In a cyclic cover the third piece meets the others in its two neighbours. -/
lemma IsCyclicCover.inter_last {U : Fin 4 → Set X} (hU : IsCyclicCover U) :
    (U 0 ∪ U 1 ∪ U 2) ∩ U 3 = U 2 ∩ U 3 ∪ U 3 ∩ U 0 ∧ (U 0 ∪ U 1) ∩ U 2 = U 1 ∩ U 2 ∧
      Disjoint (U 2 ∩ U 3) (U 3 ∩ U 0) := by
  refine ⟨?_, ?_, (hU.disjoint 0).symm.mono inter_subset_left inter_subset_right⟩
  · rw [union_inter_distrib_right, union_inter_distrib_right,
      show U 1 ∩ U 3 = ∅ from (hU.disjoint 1).inter_eq, union_empty, inter_comm (U 0), union_comm]
  · rw [union_inter_distrib_right, show U 0 ∩ U 2 = ∅ from (hU.disjoint 0).inter_eq, empty_union]

namespace EdgeTwist

variable (θ : EdgeTwist X R)

/-- The weighted boundary of a path. -/
lemma weightSum_boundary_path (w : X → Rˣ) (γ : SingularSimplex X 1) :
    weightSum w (θ.boundary 0 (single γ 1)) =
      (θ.val γ : R) * w (γ (simplexVertex 1)) - w (γ (simplexVertex 0)) := by
  rw [boundary_single_one, map_sub, map_smul, height_vertex_one]
  have hv : ∀ i : Fin 2, γ.face i (simplexVertex 0) = γ (simplexVertex (i.succAbove 0)) :=
    fun i ↦ congrArg γ (stdSimplex.map_vertex _ _)
  simp only [weightSum, linearCombination_single, hv, smul_eq_mul, one_mul]
  rfl

/-- A potential on a set on which the cycles of positive degree, and the chains of points of
weight zero, bound. -/
structure IsAcyclicPotential (A : Set X) (w : X → Rˣ) : Prop where
  isPotential : θ.IsPotential A w
  bounds : ∀ k, ∀ z ∈ twistedWithin R A (k + 1), θ.boundary k z = 0 →
    ∃ c ∈ twistedWithin R A (k + 2), θ.boundary (k + 1) c = z
  bounds_zero : ∀ z ∈ twistedWithin R A 0, weightSum w z = 0 →
    ∃ c ∈ twistedWithin R A 1, θ.boundary 0 c = z

variable {θ}

/-- Convex pieces have acyclic potentials. -/
lemma exists_isAcyclicPotential (hA : IsConvexPiece A) : ∃ w, θ.IsAcyclicPotential A w := by
  obtain ⟨w, h, h', h''⟩ := exists_potential_of_isConvexPiece (θ := θ) hA
  exact ⟨w, h, h', h''⟩

/-- A potential of a set is one of its subsets. -/
lemma IsPotential.mono (h : A ⊆ B) (hw : θ.IsPotential B w) : θ.IsPotential A w :=
  fun γ hγ ↦ hw γ (hγ.trans h)

/-- A multiple of a potential is one. -/
lemma IsPotential.of_mul {a : Rˣ} (hw : θ.IsPotential A w') (h : ∀ p ∈ A, w p = a * w' p) :
    θ.IsPotential A w := fun γ hγ ↦ by
  rw [hw γ hγ, h _ (hγ ⟨_, rfl⟩), h _ (hγ ⟨_, rfl⟩), mul_div_mul_left_eq_div]

/-- A multiple of an acyclic potential is one. -/
lemma IsAcyclicPotential.of_mul {a : Rˣ} (hA : θ.IsAcyclicPotential A w')
    (h : ∀ p ∈ A, w p = a * w' p) : θ.IsAcyclicPotential A w :=
  ⟨hA.isPotential.of_mul h, hA.bounds, fun z hz hs ↦ hA.bounds_zero z hz <| by
    rw [weightSum_eq_mul h hz] at hs
    exact (Units.mul_right_eq_zero a).1 hs⟩

/-- Two potentials on a set carrying an acyclic one are proportional. -/
lemma IsPotential.exists_eq_mul (hA : IsConvexPiece A) (hne : A.Nonempty)
    (hw : θ.IsPotential A w) (hw' : θ.IsPotential A w') :
    ∃ a : Rˣ, ∀ p ∈ A, w p = a * w' p := by
  obtain ⟨q, hq⟩ := hne
  exact ⟨w q / w' q, fun p hp ↦ by rw [← hw.div_eq hA hw' hp hq, div_mul_cancel]⟩

/-- Potentials agree on the union of two open sets. -/
theorem IsPotential.union (hA : IsOpen A) (hB : IsOpen B) (hwA : θ.IsPotential A w)
    (hwB : θ.IsPotential B w) : θ.IsPotential (A ∪ B) w := by
  intro γ hγ
  have hc : single γ (1 : R) ∈ twistedWithin R (A ∪ B) 1 := single_mem_supported R _ hγ
  obtain ⟨u, hu, v, hv, e, -, he⟩ := θ.exists_add_boundary_eq hA hB hc
    (twistedWithin_union_zero A B (θ.boundary_mem_within hc))
  have h0 : weightSum w (θ.boundary 0 (single γ 1)) = 0 := by
    simp only [← he, map_add, θ.boundary_boundary,
      hwA.weightSum_boundary hu, hwB.weightSum_boundary hv, add_zero]
  rw [θ.weightSum_boundary_path, sub_eq_zero, ← Units.val_mul] at h0
  rw [eq_div_iff_mul_eq', Units.ext h0]

/-- An acyclic potential on two open sets and on their nonempty intersection is one on their
union. -/
theorem IsAcyclicPotential.union (hA : IsOpen A) (hB : IsOpen B)
    (hwA : θ.IsAcyclicPotential A w) (hwB : θ.IsAcyclicPotential B w)
    (hwI : θ.IsAcyclicPotential (A ∩ B) w) (hne : (A ∩ B).Nonempty) :
    θ.IsAcyclicPotential (A ∪ B) w := by
  refine ⟨hwA.isPotential.union hA hB hwB.isPotential, fun k z hz hdz ↦ ?_, fun z hz hs ↦ ?_⟩
  · obtain ⟨u, hu, v, hv, e, he, rfl⟩ := θ.exists_add_boundary_eq hA hB hz
      (by rw [hdz]; exact zero_mem _)
    simp only [map_add, boundary_boundary, add_zero] at hdz
    have hmem : θ.boundary k u ∈ twistedWithin R (A ∩ B) k := by
      rw [twistedWithin_inter]
      exact ⟨θ.boundary_mem_within hu,
        by rw [eq_neg_of_add_eq_zero_left hdz]; exact neg_mem (θ.boundary_mem_within hv)⟩
    obtain ⟨c, hc, hcu⟩ : ∃ c ∈ twistedWithin R (A ∩ B) (k + 1),
        θ.boundary k c = θ.boundary k u := by
      cases k with
      | zero => exact hwI.bounds_zero _ hmem (hwA.isPotential.weightSum_boundary hu)
      | succ k => exact hwI.bounds k _ hmem (θ.boundary_boundary u)
    rw [twistedWithin_inter] at hc
    obtain ⟨p, hp, hpu⟩ := hwA.bounds k (u - c) (sub_mem hu hc.1) (by rw [map_sub, hcu, sub_self])
    obtain ⟨q, hq, hqv⟩ := hwB.bounds k (v + c) (add_mem hv hc.2)
      (by rw [map_add, hcu, add_comm, hdz])
    refine ⟨p + q + e, add_mem (add_mem (twistedWithin_mono subset_union_left hp)
      (twistedWithin_mono subset_union_right hq)) he, ?_⟩
    rw [map_add, map_add, hpu, hqv]
    abel
  · obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 (twistedWithin_union_zero A B hz)
    obtain ⟨q, hqA, hqB⟩ := hne
    set c : TwistedChains X R 0 :=
      single (ContinuousMap.const _ q) (weightSum w u * ((w q)⁻¹ : Rˣ)) with hc
    have hcw : weightSum w c = weightSum w u := by
      simp [hc, weightSum, mul_assoc]
    have hmem : ∀ S : Set X, q ∈ S → c ∈ twistedWithin R S 0 := fun S hS ↦
      single_mem_supported R _ (by rintro _ ⟨t, rfl⟩; exact hS)
    obtain ⟨p, hp, hpu⟩ := hwA.bounds_zero (u - c) (sub_mem hu (hmem A hqA))
      (by rw [map_sub, hcw, sub_self])
    obtain ⟨r, hr, hrv⟩ := hwB.bounds_zero (v + c) (add_mem hv (hmem B hqB))
      (by rw [map_add, hcw, add_comm, ← map_add, hs])
    refine ⟨p + r, add_mem (twistedWithin_mono subset_union_left hp)
      (twistedWithin_mono subset_union_right hr), ?_⟩
    rw [map_add, hpu, hrv]
    abel

/-- If two acyclic potentials differ by factors on two separate parts of the intersection, and
these differ by a unit, the twisted chains of the union are acyclic. -/
theorem isRelAcyclic_union_of_two (hA : IsOpen A) (hB : IsOpen B) (hP : IsOpen P) (hQ : IsOpen Q)
    (hwA : θ.IsAcyclicPotential A w) (hwB : θ.IsAcyclicPotential B w')
    (hwP : θ.IsAcyclicPotential P w') (hwQ : θ.IsAcyclicPotential Q w') (hAB : A ∩ B = P ∪ Q)
    (hPQ : Disjoint P Q) (hPne : P.Nonempty) (hQne : Q.Nonempty) {a b : Rˣ}
    (ha : ∀ p ∈ P, w p = a * w' p) (hb : ∀ p ∈ Q, w p = b * w' p) (hu : IsUnit ((a : R) - b)) :
    θ.IsRelAcyclic (A ∪ B) ∅ := by
  have hPA : P ⊆ A ∧ P ⊆ B := subset_inter_iff.1 (subset_union_left.trans hAB.symm.subset)
  have hQA : Q ⊆ A ∧ Q ⊆ B := subset_inter_iff.1 (subset_union_right.trans hAB.symm.subset)
  obtain ⟨i, hi⟩ := hu.exists_left_inv
  refine ⟨fun z hz ↦ ?_, fun k z hz hdz ↦ ?_⟩
  · obtain ⟨u, hu', v, hv, rfl⟩ := Submodule.mem_sup.1 (twistedWithin_union_zero A B hz)
    obtain ⟨p, hp⟩ := hPne
    obtain ⟨q, hq⟩ := hQne
    set s := weightSum w u
    set t := weightSum w' v
    set α : R := i * (s + b * t)
    let point : X → R → TwistedChains X R 0 := fun y x ↦
      single (ContinuousMap.const _ y) (x * ((w' y)⁻¹ : Rˣ))
    have hW : ∀ y x, weightSum w' (point y x) = x := fun y x ↦ by
      simp [point, weightSum, mul_assoc]
    have hW' : ∀ y x (r : Rˣ), w y = r * w' y → weightSum w (point y x) = r * x := fun y x r h ↦ by
      simp only [point, weightSum, linearCombination_single, smul_eq_mul, ContinuousMap.const_apply,
        h, Units.val_mul]
      rw [mul_assoc, mul_left_comm (((w' y)⁻¹ : Rˣ) : R) (r : R), ← Units.val_mul, inv_mul_cancel,
        Units.val_one, mul_one, mul_comm]
    have hmem : ∀ y x (S : Set X), y ∈ S → point y x ∈ twistedWithin R S 0 := fun y x S hS ↦
      single_mem_supported R _ (by rintro _ ⟨_, rfl⟩; exact hS)
    set c := point p α + point q (-t - α)
    have hcA : c ∈ twistedWithin R A 0 := add_mem (hmem _ _ _ (hPA.1 hp)) (hmem _ _ _ (hQA.1 hq))
    have hcB : c ∈ twistedWithin R B 0 := add_mem (hmem _ _ _ (hPA.2 hp)) (hmem _ _ _ (hQA.2 hq))
    have hcw' : weightSum w' c = -t := by
      rw [map_add, hW, hW]; abel
    have hcw : weightSum w c = s := by
      rw [map_add, hW' p α a (ha p hp), hW' q _ b (hb q hq)]
      linear_combination (s + (b : R) * t) * hi
    obtain ⟨x, hx, hxu⟩ := hwA.bounds_zero (u - c) (sub_mem hu' hcA)
      (by rw [map_sub, hcw, sub_self])
    obtain ⟨y, hy, hyv⟩ := hwB.bounds_zero (v + c) (add_mem hv hcB)
      (by rw [map_add, hcw', add_neg_cancel])
    refine ⟨x + y, add_mem (twistedWithin_mono subset_union_left hx)
      (twistedWithin_mono subset_union_right hy), ?_⟩
    rw [map_add, hxu, hyv, show u + v - (u - c + (v + c)) = 0 by abel]
    exact zero_mem _
  · rw [twistedWithin_empty, Submodule.mem_bot] at hdz
    obtain ⟨u, hu', v, hv, e, he, rfl⟩ := θ.exists_add_boundary_eq hA hB hz
      (by rw [hdz]; exact zero_mem _)
    simp only [map_add, boundary_boundary, add_zero] at hdz
    have hmem : θ.boundary k u ∈ twistedWithin R (P ∪ Q) k := by
      rw [← hAB, twistedWithin_inter]
      exact ⟨θ.boundary_mem_within hu',
        by rw [eq_neg_of_add_eq_zero_left hdz]; exact neg_mem (θ.boundary_mem_within hv)⟩
    obtain ⟨p, hp, q, hq, hpq⟩ :=
      Submodule.mem_sup.1 (twistedWithin_union_le_of_disjoint hP hQ hPQ hmem)
    obtain ⟨cp, hcp, hcpe⟩ : ∃ c ∈ twistedWithin R P (k + 1), θ.boundary k c = p := by
      cases k with
      | zero =>
        have h1 := hwA.isPotential.weightSum_boundary hu'
        have h2 := hwB.isPotential.weightSum_boundary hv
        rw [← hpq, map_add, weightSum_eq_mul ha hp, weightSum_eq_mul hb hq] at h1
        rw [eq_neg_of_add_eq_zero_right hdz, map_neg, neg_eq_zero, ← hpq, map_add] at h2
        refine hwP.bounds_zero p hp ?_
        linear_combination i * h1 - i * (b : R) * h2 - (weightSum w' p) * hi
      | succ k =>
        refine hwP.bounds k p hp (eq_zero_of_mem_within_disjoint hPQ
          (θ.boundary_mem_within hp) ?_)
        have h := congrArg (θ.boundary k) hpq
        rw [map_add, boundary_boundary] at h
        rw [eq_neg_of_add_eq_zero_left h]
        exact neg_mem (θ.boundary_mem_within hq)
    obtain ⟨cq, hcq, hcqe⟩ : ∃ c ∈ twistedWithin R Q (k + 1), θ.boundary k c = q := by
      cases k with
      | zero =>
        have h1 := hwA.isPotential.weightSum_boundary hu'
        have h2 := hwB.isPotential.weightSum_boundary hv
        rw [← hpq, map_add, weightSum_eq_mul ha hp, weightSum_eq_mul hb hq] at h1
        rw [eq_neg_of_add_eq_zero_right hdz, map_neg, neg_eq_zero, ← hpq, map_add] at h2
        refine hwQ.bounds_zero q hq ?_
        linear_combination -i * h1 + i * (a : R) * h2 - (weightSum w' q) * hi
      | succ k =>
        refine hwQ.bounds k q hq (eq_zero_of_mem_within_disjoint hPQ ?_
          (θ.boundary_mem_within hq))
        have h := congrArg (θ.boundary k) hpq
        rw [map_add, boundary_boundary] at h
        rw [eq_neg_of_add_eq_zero_right h]
        exact neg_mem (θ.boundary_mem_within hp)
    have hcA : cp + cq ∈ twistedWithin R A (k + 1) :=
      add_mem (twistedWithin_mono hPA.1 hcp) (twistedWithin_mono hQA.1 hcq)
    have hcB : cp + cq ∈ twistedWithin R B (k + 1) :=
      add_mem (twistedWithin_mono hPA.2 hcp) (twistedWithin_mono hQA.2 hcq)
    have hce : θ.boundary k (cp + cq) = θ.boundary k u := by rw [map_add, hcpe, hcqe, hpq]
    obtain ⟨x, hx, hxu⟩ := hwA.bounds k (u - (cp + cq)) (sub_mem hu' hcA)
      (by rw [map_sub, hce, sub_self])
    obtain ⟨y, hy, hyv⟩ := hwB.bounds k (v + (cp + cq)) (add_mem hv hcB)
      (by rw [map_add, hce, add_comm, hdz])
    refine ⟨x + y + e, add_mem (add_mem (twistedWithin_mono subset_union_left hx)
      (twistedWithin_mono subset_union_right hy)) he, ?_⟩
    rw [map_add, map_add, hxu, hyv, show u + v + θ.boundary (k + 1) e -
      (u - (cp + cq) + (v + (cp + cq)) + θ.boundary (k + 1) e) = 0 by abel]
    exact zero_mem _

variable {U : Fin 4 → Set X} {γ : Fin 4 → SingularSimplex X 1}

/-- Potentials on three pieces and on the fourth, with the factors on its two intersections. -/
lemma exists_potentials (hU : IsCyclicCover U) :
    ∃ (w w' : X → Rˣ) (a b : Rˣ), θ.IsAcyclicPotential (U 0 ∪ U 1 ∪ U 2) w ∧
      θ.IsAcyclicPotential (U 3) w' ∧ θ.IsAcyclicPotential (U 2 ∩ U 3) w' ∧
      θ.IsAcyclicPotential (U 3 ∩ U 0) w' ∧ (∀ p ∈ U 2 ∩ U 3, w p = a * w' p) ∧
      (∀ p ∈ U 3 ∩ U 0, w p = b * w' p) ∧
      ∀ γ, IsCyclicLoop U γ → ∏ i, θ.val (γ i) = b / a := by
  classical
  have hpiece : ∀ {A : Set X} {w : X → Rˣ}, IsConvexPiece A → A.Nonempty → θ.IsPotential A w →
      θ.IsAcyclicPotential A w := fun hA hne hw ↦ by
    obtain ⟨w₀, h₀⟩ := exists_isAcyclicPotential (θ := θ) hA
    obtain ⟨a, ha⟩ := hw.exists_eq_mul hA hne h₀.isPotential
    exact h₀.of_mul ha
  -- glue an acyclic potential to one of a piece
  have hglue : ∀ {A B : Set X} {w : X → Rˣ}, IsOpen A → IsOpen B → IsConvexPiece B →
      IsConvexPiece (A ∩ B) → (A ∩ B).Nonempty → θ.IsAcyclicPotential A w →
      ∃ w', θ.IsAcyclicPotential (A ∪ B) w' := fun {A B w} hA hB hBc hIc hne hw ↦ by
    obtain ⟨v, hv⟩ := exists_isAcyclicPotential (θ := θ) hBc
    obtain ⟨a, ha⟩ := (hw.isPotential.mono inter_subset_left).exists_eq_mul hIc hne
      (hv.isPotential.mono inter_subset_right)
    let w' : X → Rˣ := fun p ↦ if p ∈ A then w p else a * v p
    have h1 : ∀ p ∈ A, w' p = 1 * w p := fun p hp ↦ by simp [w', hp]
    have h2 : ∀ p ∈ B, w' p = a * v p := fun p hp ↦ by
      by_cases hpA : p ∈ A
      · simp [w', hpA, ha p ⟨hpA, hp⟩]
      · simp [w', hpA]
    exact ⟨w', (hw.of_mul h1).union hA hB (hv.of_mul h2)
      (hpiece hIc hne ((hw.of_mul h1).isPotential.mono inter_subset_left)) hne⟩
  obtain ⟨h3, h12, -⟩ := hU.inter_last
  obtain ⟨w₀, hw₀⟩ := exists_isAcyclicPotential (θ := θ) (hU.isConvexPiece 0)
  obtain ⟨w₁, hw₁⟩ := hglue (hU.isOpen 0) (hU.isOpen 1) (hU.isConvexPiece 1)
    (hU.isConvexPiece_inter 0) (hU.inter_nonempty 0) hw₀
  obtain ⟨w, hw⟩ := hglue ((hU.isOpen 0).union (hU.isOpen 1)) (hU.isOpen 2) (hU.isConvexPiece 2)
    (h12.symm ▸ hU.isConvexPiece_inter 1) (h12.symm ▸ hU.inter_nonempty 1) hw₁
  obtain ⟨w', hw'⟩ := exists_isAcyclicPotential (θ := θ) (hU.isConvexPiece 3)
  have hP : θ.IsPotential (U 2 ∩ U 3) w' := hw'.isPotential.mono inter_subset_right
  have hQ : θ.IsPotential (U 3 ∩ U 0) w' := hw'.isPotential.mono inter_subset_left
  obtain ⟨a, ha⟩ := (hw.isPotential.mono (inter_subset_left.trans subset_union_right)).exists_eq_mul
    (hU.isConvexPiece_inter 2) (hU.inter_nonempty 2) hP
  obtain ⟨b, hb⟩ := (hw.isPotential.mono (inter_subset_right.trans
    (subset_union_left.trans subset_union_left))).exists_eq_mul
    (hU.isConvexPiece_inter 3) (hU.inter_nonempty 3) hQ
  refine ⟨w, w', a, b, hw, hw', hpiece (hU.isConvexPiece_inter 2) (hU.inter_nonempty 2) hP,
    hpiece (hU.isConvexPiece_inter 3) (hU.inter_nonempty 3) hQ, ha, hb, fun γ hγ ↦ ?_⟩
  have hmem : ∀ i, γ (i + 1) (simplexVertex 0) ∈ U i ∩ U (i + 1) := fun i ↦
    ⟨(hγ i).2 ▸ (hγ i).1 ⟨_, rfl⟩, (hγ (i + 1)).1 ⟨_, rfl⟩⟩
  rw [Fin.prod_univ_four, hw.isPotential _ ((hγ 0).1.trans
    (subset_union_left.trans subset_union_left)), hw.isPotential _ ((hγ 1).1.trans
    (subset_union_right.trans subset_union_left)), hw.isPotential _ ((hγ 2).1.trans
    subset_union_right), hw'.isPotential _ (hγ 3).1, (hγ 0).2, (hγ 1).2, (hγ 2).2, (hγ 3).2]
  have e0 := hb _ (hmem 3)
  have e3 := ha _ (hmem 2)
  simp only [show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
    show (2 : Fin 4) + 1 = 3 from rfl, show (3 : Fin 4) + 1 = 0 from rfl] at e0 e3 ⊢
  rw [div_mul_div_cancel, div_mul_div_cancel, e0, e3, div_mul_div_comm,
    mul_assoc, mul_assoc, mul_comm (w' (γ 3 _)) (w' (γ 0 _)), mul_div_mul_right_eq_div]

/-- If some loop through the pieces has unit `1`, the twist has a potential on their union. -/
theorem exists_potential_of_prod_eq_one (hU : IsCyclicCover U) (hγ : IsCyclicLoop U γ)
    (h : ∏ i, θ.val (γ i) = 1) : ∃ w, θ.IsPotential (⋃ i, U i) w := by
  classical
  obtain ⟨w, w', a, b, hw, hw', -, -, ha, hb, hprod⟩ := exists_potentials (θ := θ) hU
  obtain rfl : b = a := div_eq_one.1 ((hprod γ hγ).symm.trans h)
  let v : X → Rˣ := fun p ↦ if p ∈ U 0 ∪ U 1 ∪ U 2 then w p else b * w' p
  have h1 : ∀ p ∈ U 0 ∪ U 1 ∪ U 2, v p = 1 * w p := fun p hp ↦ by rw [one_mul]; exact if_pos hp
  have h2 : ∀ p ∈ U 3, v p = b * w' p := fun p hp ↦ by
    by_cases hpA : p ∈ U 0 ∪ U 1 ∪ U 2
    · rw [h1 p hpA, one_mul]
      rcases hU.inter_last.1 ▸ (show p ∈ (U 0 ∪ U 1 ∪ U 2) ∩ U 3 from ⟨hpA, hp⟩) with h | h
      exacts [ha p h, hb p h]
    · exact if_neg hpA
  rw [iUnion_fin_four]
  exact ⟨v, (hw.isPotential.of_mul h1).union (((hU.isOpen 0).union (hU.isOpen 1)).union
    (hU.isOpen 2)) (hU.isOpen 3) (hw'.isPotential.of_mul h2)⟩

/-- If the unit of some loop through the pieces differs from `1` by a unit, the twisted chains of
their union are acyclic. -/
theorem isRelAcyclic_of_isUnit_sub_one (hU : IsCyclicCover U) (hγ : IsCyclicLoop U γ)
    (h : IsUnit (((∏ i, θ.val (γ i) : Rˣ) : R) - 1)) : θ.IsRelAcyclic (⋃ i, U i) ∅ := by
  obtain ⟨w, w', a, b, hw, hw', hP, hQ, ha, hb, hprod⟩ := exists_potentials (θ := θ) hU
  obtain ⟨h3, -, hdis⟩ := hU.inter_last
  rw [iUnion_fin_four]
  refine isRelAcyclic_union_of_two (((hU.isOpen 0).union (hU.isOpen 1)).union (hU.isOpen 2))
    (hU.isOpen 3) ((hU.isOpen 2).inter (hU.isOpen 3)) ((hU.isOpen 3).inter (hU.isOpen 0)) hw hw'
    hP hQ h3 hdis (hU.inter_nonempty 2) (hU.inter_nonempty 3) ha hb ?_
  rw [hprod γ hγ] at h
  have : ((b / a : Rˣ) : R) * a = b := by rw [← Units.val_mul, div_mul_cancel]
  rw [show (a : R) - b = -((((b / a : Rˣ) : R) - 1) * a) by rw [sub_mul, this]; ring]
  exact (h.mul a.isUnit).neg

/-- Over a Noetherian ring a cyclic cover has finitely generated twisted homology. -/
theorem finite_homology_of_isCyclicCover [IsNoetherianRing R] (hU : IsCyclicCover U) :
    ∀ k, Module.Finite R (θ.Homology (⋃ i, U i) k) := by
  obtain ⟨h3, h12, hdis⟩ := hU.inter_last
  have hc := fun i ↦ θ.finite_homology_of_isConvexPiece (hU.isConvexPiece i)
  have hI := fun i ↦ θ.finite_homology_of_isConvexPiece (hU.isConvexPiece_inter i)
  have he : ∀ k, Module.Finite R (θ.Homology (∅ : Set X) k) :=
    θ.finite_homology_of_isConvexPiece ⟨0, ∅, convex_empty, ⟨Homeomorph.empty⟩⟩
  rw [iUnion_fin_four]
  refine θ.finite_homology_union (((hU.isOpen 0).union (hU.isOpen 1)).union (hU.isOpen 2))
    (hU.isOpen 3) (θ.finite_homology_union ((hU.isOpen 0).union (hU.isOpen 1)) (hU.isOpen 2)
      (θ.finite_homology_union (hU.isOpen 0) (hU.isOpen 1) (hc 0) (hc 1) (hI 0)) (hc 2)
      (by rw [h12]; exact hI 1)) (hc 3) ?_
  rw [h3]
  exact θ.finite_homology_union ((hU.isOpen 2).inter (hU.isOpen 3))
    ((hU.isOpen 3).inter (hU.isOpen 0)) (hI 2) (hI 3) (by rw [hdis.inter_eq]; exact he)

end EdgeTwist

end Canon
