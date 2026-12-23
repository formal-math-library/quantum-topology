import Canon.Lemmas.Brouwer.Sphere
import Canon.Published2.BallExhaustion
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Tests for sets exhausted by balls

Euclidean space is exhausted by balls, and so is every subset homeomorphic to it, such as the open
unit ball; the complement of the origin is not. A compact set is exhausted by balls only if it is
a ball. An increasing union of open sets exhausted by balls is exhausted by balls, which is how
Brown's theorem on monotone unions of open cells enters. For open subsets of a locally compact
space with a countable basis the notion means that the set is the union of a sequence of closed
balls, each in the interior of the next.
-/

namespace Published2.BallExhaustionTests

open BallExhaustion Metric Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ} {U : Set X}

/-- Euclidean space is exhausted by balls. -/
theorem isExhausted_univ (n : ℕ) :
    IsExhaustedByBalls n (univ : Set (EuclideanSpace ℝ (Fin n))) := by
  intro K _ hK
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.subset_closedBall_lt 0 0
  refine ⟨fun x => r • (x : EuclideanSpace ℝ (Fin n)),
    (Homeomorph.smulOfNeZero r hr.ne').isEmbedding.comp IsEmbedding.subtypeVal, fun y hy => ?_,
    subset_univ _⟩
  refine ⟨⟨r⁻¹ • y, ?_⟩, smul_inv_smul₀ hr.ne' y⟩
  have := mem_closedBall_zero_iff.1 (hKr hy)
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
  exact inv_mul_le_one_of_le₀ this hr.le

/-- The image of a set exhausted by balls under a topological embedding is exhausted by balls. -/
theorem isExhausted_image {f : X → Y} (hf : IsEmbedding f) (hU : IsExhaustedByBalls n U) :
    IsExhaustedByBalls n (f '' U) := by
  intro K hKU hK
  have hK' : f '' (f ⁻¹' K ∩ U) = K := by rw [image_preimage_inter, inter_eq_left.2 hKU]
  obtain ⟨g, hg, hKg, hgU⟩ := hU (f ⁻¹' K ∩ U) inter_subset_right
    (hf.isCompact_iff.2 (by rwa [hK']))
  refine ⟨f ∘ g, hf.comp hg, ?_, ?_⟩
  · rw [range_comp, ← hK']
    exact image_mono hKg
  · rw [range_comp]
    exact image_mono hgU

/-- The open unit ball is exhausted by closed balls. -/
theorem isExhausted_ball (n : ℕ) :
    IsExhaustedByBalls n (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have h := isExhausted_image (IsEmbedding.subtypeVal.comp
    (Homeomorph.unitBall (E := EuclideanSpace ℝ (Fin n))).isEmbedding) (isExhausted_univ n)
  rwa [image_comp, image_univ, EquivLike.range_eq_univ, image_univ, Subtype.range_coe] at h

/-- A compact set is exhausted by balls exactly when it is itself an embedded closed ball. -/
theorem isExhausted_iff_of_isCompact (hU : IsCompact U) :
    IsExhaustedByBalls n U ↔
      ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → X, IsEmbedding f ∧ range f = U := by
  constructor
  · intro h
    obtain ⟨f, hf, h₁, h₂⟩ := h U subset_rfl hU
    exact ⟨f, hf, h₂.antisymm h₁⟩
  · rintro ⟨f, hf, rfl⟩ K hK _
    exact ⟨f, hf, hK, subset_rfl⟩

/-- The complement of the origin in Euclidean space is not exhausted by balls: the unit sphere
does not lie in a ball that misses the origin. -/
theorem not_isExhausted_compl_zero (n : ℕ) :
    ¬ IsExhaustedByBalls n ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := by
  intro h
  obtain ⟨f, hf, hS, h0⟩ := h (sphere 0 1)
    (fun x hx => by rintro rfl; simp at hx) (isCompact_sphere 0 1)
  let e := hf.toHomeomorph
  let i : C(closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) :=
    ⟨fun x => ⟨f x, h0 ⟨x, rfl⟩⟩, hf.continuous.subtype_mk _⟩
  let j : C(sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ⟨fun x => e.symm ⟨x, hS x.2⟩,
      e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  have hij : i.comp j = Brouwer.sphereToComplZero := by
    refine ContinuousMap.ext fun x => Subtype.ext ?_
    exact congrArg (Subtype.val : range f → _) (e.apply_symm_apply ⟨x, hS x.2⟩)
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  refine Brouwer.not_nullhomotopic_sphereToComplZero (E := EuclideanSpace ℝ (Fin n)) ?_
  rw [← hij]
  have h1 := (id_nullhomotopic (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
  simpa using (h1.comp_right i).comp_left j

/-- A set exhausted by balls is connected. -/
theorem isConnected_of_isExhausted (h : IsExhaustedByBalls n U) : IsConnected U := by
  have hb : ∀ f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → X, IsEmbedding f →
      IsPreconnected (range f) := fun f hf => by
    have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
    exact isPreconnected_range hf.continuous
  refine ⟨?_, isPreconnected_of_forall_pair fun x hx y hy => ?_⟩
  · obtain ⟨f, -, -, hf⟩ := h ∅ (empty_subset U) isCompact_empty
    exact ⟨f ⟨0, by simp⟩, hf ⟨_, rfl⟩⟩
  · obtain ⟨f, hf, hxy, hfU⟩ := h {x, y} (pair_subset hx hy) (toFinite _).isCompact
    exact ⟨range f, hfU, hxy (by simp), hxy (by simp), hb f hf⟩

/-- **Monotone unions.** The union of an increasing sequence of open sets exhausted by balls, open
cells for instance, is exhausted by balls. -/
theorem isExhausted_iUnion {V : ℕ → Set X} (hV : Monotone V) (ho : ∀ i, IsOpen (V i))
    (h : ∀ i, IsExhaustedByBalls n (V i)) : IsExhaustedByBalls n (⋃ i, V i) := by
  intro K hKV hK
  obtain ⟨i, hi⟩ := hK.elim_directed_cover V ho hKV hV.directed_le
  obtain ⟨f, hf, hKf, hfV⟩ := h i K hi hK
  exact ⟨f, hf, hKf, hfV.trans (subset_iUnion V i)⟩

/-- In an open subset of a locally compact space exhausted by balls, every compact subset lies in
the interior of a ball. -/
theorem exists_subset_interior [LocallyCompactSpace X] (hU : IsOpen U) (h : IsExhaustedByBalls n U)
    {K : Set X} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → X,
      IsEmbedding f ∧ K ⊆ interior (range f) ∧ range f ⊆ U := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨f, hf, hLf, hfU⟩ := h L hLU hL
  exact ⟨f, hf, hKL.trans (interior_mono hLf), hfU⟩

/-- **Exhausting sequences.** An open subset of a locally compact space with a countable basis is
exhausted by balls exactly when it is the union of a sequence of closed balls, each of which lies
in the interior of the next. -/
theorem isExhausted_iff_exists_sequence [LocallyCompactSpace X] [SecondCountableTopology X]
    (hU : IsOpen U) :
    IsExhaustedByBalls n U ↔ ∃ f : ℕ → closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → X,
      (∀ i, IsEmbedding (f i)) ∧ (∀ i, range (f i) ⊆ interior (range (f (i + 1)))) ∧
        ⋃ i, range (f i) = U := by
  constructor
  · intro h
    have := hU.locallyCompactSpace
    let C : CompactExhaustion U := default
    have hC : ∀ i, IsCompact (Subtype.val '' C i) := fun i =>
      (C.isCompact i).image continuous_subtype_val
    have hCU : ∀ i, Subtype.val '' C i ⊆ U := fun i => by simp
    let P := {f : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 → X //
      IsEmbedding f ∧ range f ⊆ U}
    have step : ∀ (i : ℕ) (g : P), ∃ f : P,
        range g.1 ∪ Subtype.val '' C i ⊆ interior (range f.1) := fun i g => by
      obtain ⟨f, hf, h₁, h₂⟩ := exists_subset_interior hU h
        ((isCompact_range g.2.1.continuous).union (hC i)) (union_subset g.2.2 (hCU i))
      exact ⟨⟨f, hf, h₂⟩, h₁⟩
    choose F hF using step
    obtain ⟨f₀, hf₀, -, hf₀U⟩ := h ∅ (empty_subset U) isCompact_empty
    let f : ℕ → P := fun i => Nat.rec ⟨f₀, hf₀, hf₀U⟩ F i
    refine ⟨fun i => (f i).1, fun i => (f i).2.1,
      fun i => subset_union_left.trans (hF i (f i)), ?_⟩
    refine (iUnion_subset fun i => (f i).2.2).antisymm fun x hx => ?_
    obtain ⟨i, hi⟩ := C.exists_mem ⟨x, hx⟩
    exact mem_iUnion.2 ⟨i + 1, interior_subset (hF i (f i) (Or.inr ⟨⟨x, hx⟩, hi, rfl⟩))⟩
  · rintro ⟨f, hf, hi, rfl⟩ K hKU hK
    have hm : Monotone fun i => interior (range (f i)) :=
      monotone_nat_of_le_succ fun i => interior_subset.trans (hi i)
    obtain ⟨i, hi'⟩ := hK.elim_directed_cover _ (fun i => isOpen_interior)
      (fun x hx => by
        obtain ⟨i, hxi⟩ := mem_iUnion.1 (hKU hx)
        exact mem_iUnion.2 ⟨i + 1, hi i hxi⟩) hm.directed_le
    exact ⟨f i, hf i, hi'.trans interior_subset, subset_iUnion (fun i => range (f i)) i⟩

end Published2.BallExhaustionTests
