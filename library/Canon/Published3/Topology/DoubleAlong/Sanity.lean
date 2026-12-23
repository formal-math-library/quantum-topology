/-
Tests for the double of a space along a subset.
-/
import Canon.Lemmas.Manifold.DoubleModels
import Canon.Lemmas.TopManifold.Double
import Canon.Manifold.Double
import Canon.Published3.Topology.DoubleAlong
import Canon.TopManifold.Double
import Mathlib.Topology.MetricSpace.Basic

/-!
# Tests for `Published3.IsDoubleAlong`

* Every closed subset has a double, a quotient of two copies of the space, and it is unique.
* The double folds onto the space, and its two copies can be exchanged.  The fixed points of the
  exchange are those of the seam.
* For a manifold with boundary the doubles `Manifold.IsGluedDouble` and `TopManifold.IsGluedDouble`
  are those along the boundary.
* Two half-lines make a line, two arcs make a circle, and two disjoint copies are the double along
  the empty set.  The two copies must be closed.
-/

namespace Published3.DoubleAlongSanity

open Set Topology

variable {X D D' : Type*} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace D']
  {A : Set X} {j₀ j₁ : X → D}

/-- The quotient of two disjoint copies in which the copies of each point of `A` are identified. -/
theorem isDoubleAlong_quotient (hA : IsClosed A) :
    IsDoubleAlong A (fun x => Quotient.mk (GluedCopies.setoid A) (.inl x))
      fun x => Quotient.mk (GluedCopies.setoid A) (.inr x) :=
  let ⟨h₀, h₁, h, hA⟩ := GluedCopies.isGlued_quotient hA
  ⟨h₀, h₁, h, hA⟩

/-- The double is unique. -/
theorem exists_homeomorph (h : IsDoubleAlong A j₀ j₁) {k₀ k₁ : X → D'}
    (h' : IsDoubleAlong A k₀ k₁) : ∃ e : D ≃ₜ D', e ∘ j₀ = k₀ ∧ e ∘ j₁ = k₁ :=
  GluedCopies.exists_homeomorph h.1 h.2 h.3 h.4 h'.1 h'.2 h'.3 h'.4

/-- The seam is closed. -/
theorem isClosed_seam (h : IsDoubleAlong A j₀ j₁) : IsClosed A := by
  convert h.isClosedEmbedding_right.isClosed_range.preimage h.isClosedEmbedding_left.continuous
  ext x
  exact ⟨fun hx => ⟨x, ((h.eq_iff x x).2 ⟨rfl, hx⟩).symm⟩,
    fun ⟨y, hy⟩ => ((h.eq_iff x y).1 hy.symm).2⟩

/-- The double in the other order. -/
theorem isDoubleAlong_symm (h : IsDoubleAlong A j₀ j₁) : IsDoubleAlong A j₁ j₀ where
  isClosedEmbedding_left := h.2
  isClosedEmbedding_right := h.1
  range_union_range := by rw [union_comm, h.3]
  eq_iff x y := by
    rw [eq_comm, h.eq_iff]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h1 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h1 ▸ h2⟩⟩

/-- The double folds onto the space. -/
theorem exists_fold (h : IsDoubleAlong A j₀ j₁) :
    ∃ r : C(D, X), (∀ x, r (j₀ x) = x) ∧ ∀ x, r (j₁ x) = x := by
  have hq : IsQuotientMap (Sum.elim j₀ j₁) :=
    (h.1.isClosedMap.sumElim h.2.isClosedMap).isQuotientMap
      (h.1.continuous.sumElim h.2.continuous) fun p =>
        (h.3.symm ▸ mem_univ p : p ∈ range j₀ ∪ range j₁).elim (fun ⟨x, hx⟩ => ⟨.inl x, hx⟩)
          fun ⟨x, hx⟩ => ⟨.inr x, hx⟩
  let q : C(X ⊕ X, D) := ⟨_, hq.continuous⟩
  let g : C(X ⊕ X, X) := ⟨Sum.elim id id, continuous_id.sumElim continuous_id⟩
  have hg : ∀ a b, q a = q b → g a = g b := by
    rintro (x | x) (y | y) hxy
    · exact h.1.injective hxy
    · exact ((h.eq_iff x y).1 hxy).1
    · exact ((h.eq_iff y x).1 hxy.symm).1.symm
    · exact h.2.injective hxy
  have hl := DFunLike.congr_fun (IsQuotientMap.lift_comp (f := q) hq g hg)
  exact ⟨IsQuotientMap.lift (f := q) hq g hg, fun x => hl (.inl x), fun x => hl (.inr x)⟩

/-- The two copies can be exchanged. -/
theorem exists_exchange (h : IsDoubleAlong A j₀ j₁) :
    ∃ τ : D ≃ₜ D, (∀ x, τ (j₀ x) = j₁ x) ∧ (∀ p, τ (τ p) = p) ∧ ∀ p, τ p = p ↔ p ∈ j₀ '' A := by
  obtain ⟨τ, h₀, h₁⟩ := exists_homeomorph h (isDoubleAlong_symm h)
  have h₀ : ∀ x, τ (j₀ x) = j₁ x := congrFun h₀
  have h₁ : ∀ x, τ (j₁ x) = j₀ x := congrFun h₁
  have hc : ∀ p, (∃ x, j₀ x = p) ∨ ∃ x, j₁ x = p := fun p => (h.3.symm ▸ mem_univ p :)
  refine ⟨τ, h₀, fun p => ?_, fun p => ?_⟩
  · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hc p
    · rw [h₀, h₁]
    · rw [h₁, h₀]
  · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hc p
    · rw [h₀, eq_comm, h.eq_iff, h.1.injective.mem_set_image]
      exact ⟨And.right, .intro rfl⟩
    · rw [h₁, h.eq_iff]
      exact ⟨fun hx => ⟨x, hx.2, (h.eq_iff x x).2 hx⟩, fun ⟨y, hy, hyx⟩ =>
        have := (h.eq_iff y x).1 hyx
        ⟨rfl, this.1 ▸ hy⟩⟩

/-- The two copies of a manifold with boundary are glued along the boundary. -/
theorem isGluedDouble_iff {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    {j₀ j₁ : M → D} : Manifold.IsGluedDouble I j₀ j₁ ↔ IsDoubleAlong (I.boundary M) j₀ j₁ :=
  ⟨fun ⟨h₀, h₁, h, hA⟩ => ⟨h₀, h₁, h, hA⟩, fun ⟨h₀, h₁, h, hA⟩ => ⟨h₀, h₁, h, hA⟩⟩

/-- The same for topological manifolds. -/
theorem topManifold_isGluedDouble_iff (n : ℕ) [NeZero n] :
    TopManifold.IsGluedDouble n j₀ j₁ ↔ IsDoubleAlong (TopManifold.boundary n X) j₀ j₁ :=
  ⟨fun ⟨h₀, h₁, h, hA⟩ => ⟨h₀, h₁, h, hA⟩, fun ⟨h₀, h₁, h, hA⟩ => ⟨h₀, h₁, h, hA⟩⟩

/-- Two disjoint copies are the double along the empty set. -/
theorem isDoubleAlong_sum : IsDoubleAlong ∅ (Sum.inl : X → X ⊕ X) Sum.inr :=
  ⟨.inl, .inr, range_inl_union_range_inr, fun _ _ => ⟨nofun, nofun⟩⟩

/-- Two half-lines make a line. -/
theorem isDoubleAlong_halfLines :
    IsDoubleAlong {0} (fun x : NNReal => (x : ℝ)) fun x => -(x : ℝ) where
  isClosedEmbedding_left := NNReal.isClosedEmbedding_coe
  isClosedEmbedding_right := (Homeomorph.neg ℝ).isClosedEmbedding.comp NNReal.isClosedEmbedding_coe
  range_union_range := eq_univ_of_forall fun x => (le_total 0 x).imp (fun hx => ⟨⟨x, hx⟩, rfl⟩)
    fun hx => ⟨⟨-x, neg_nonneg.2 hx⟩, neg_neg x⟩
  eq_iff x y := by
    refine ⟨fun h => ?_, ?_⟩
    · have hx : (x : ℝ) = 0 := le_antisymm (h.trans_le (neg_nonpos.2 y.2)) x.2
      have hy : (y : ℝ) = 0 := neg_eq_zero.1 (h.symm.trans hx)
      exact ⟨NNReal.eq (hx.trans hy.symm), NNReal.eq hx⟩
    · rintro ⟨rfl, rfl⟩
      simp

/-- Two arcs with common ends make a circle. -/
theorem isDoubleAlong_circle :
    IsDoubleAlong {⊥, ⊤} (fun t : Icc (0 : ℝ) 1 => Circle.exp (Real.pi * t))
      fun t => Circle.exp (-(Real.pi * t)) where
  isClosedEmbedding_left :=
    (by fun_prop : Continuous fun t : Icc (0 : ℝ) 1 => Circle.exp (Real.pi * t)).isClosedEmbedding
      DoubleModels.injective_exp_pi_mul
  isClosedEmbedding_right :=
    (by fun_prop : Continuous fun t : Icc (0 : ℝ) 1 =>
      Circle.exp (-(Real.pi * t))).isClosedEmbedding DoubleModels.injective_exp_neg_pi_mul
  range_union_range := DoubleModels.range_exp_pi_mul_union_range_exp_neg_pi_mul
  eq_iff := DoubleModels.exp_pi_mul_eq_exp_neg_pi_mul_iff

/-- Two half-lines do not make a plane. -/
theorem not_isDoubleAlong_plane :
    ¬ IsDoubleAlong {0} (fun x : NNReal => ((x : ℝ), (0 : ℝ))) fun x => (-(x : ℝ), 0) := fun h => by
  have h1 : ((0 : ℝ), (1 : ℝ)) ∈ univ := trivial
  rw [← h.range_union_range] at h1
  obtain ⟨x, hx⟩ | ⟨x, hx⟩ := h1 <;> exact zero_ne_one (Prod.mk.inj hx).2

/-- A line is not the double of itself along a point. -/
theorem not_isDoubleAlong_id : ¬ IsDoubleAlong {0} (id : ℝ → ℝ) id := fun h =>
  one_ne_zero ((h.eq_iff 1 1).1 rfl).2

/-- In the space of truth values the point `True` is not closed. -/
theorem not_isClosed_range_true : ¬ IsClosed (range fun _ : Unit => True) := fun h => by
  have h1 : (range fun _ : Unit => True)ᶜ ∈ 𝓝 False :=
    h.isOpen_compl.mem_nhds fun ⟨_, hx⟩ => true_ne_false hx
  rw [nhds_false, Filter.mem_top] at h1
  exact (h1.symm ▸ mem_univ True : True ∈ (range fun _ : Unit => True)ᶜ) ⟨(), rfl⟩

/-- So it is not the first copy of a point in a double. -/
theorem not_isDoubleAlong_true_false :
    ¬ IsDoubleAlong ∅ (fun _ : Unit => True) fun _ => False := fun h =>
  not_isClosed_range_true h.isClosedEmbedding_left.isClosed_range

/-- Nor is it the second one. -/
theorem not_isDoubleAlong_false_true :
    ¬ IsDoubleAlong ∅ (fun _ : Unit => False) fun _ => True := fun h =>
  not_isClosed_range_true h.isClosedEmbedding_right.isClosed_range

end Published3.DoubleAlongSanity
