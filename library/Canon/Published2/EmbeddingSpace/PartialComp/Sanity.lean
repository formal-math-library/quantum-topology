import Canon.Lemmas.Links2.EmbeddingSpace.LocalSign
import Canon.Published2.EmbeddingSpace.PartialComp

/-!
# Tests of the partial composition of embedded discs
-/

namespace Published2.EmbeddingSpace.PartialCompTest

open Topology
open Manifold (Orientation)

variable {n : ℕ} {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
  {I₁ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₁}
  {I₂ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₂}
  {N M : Type*} [TopologicalSpace N] [ChartedSpace H₁ N] [IsManifold I₁ 1 N]
  [TopologicalSpace M] [ChartedSpace H₂ M] [IsManifold I₂ 1 M]
  {oN : Orientation I₁ N} {oM : Orientation I₂ M}
  {K J L : Type*} [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace J]
  [DiscreteTopology J] [TopologicalSpace L] [DiscreteTopology L]

/-- The copies other than `k` stay. -/
theorem partialComp_inl (k : K) (e : EmbeddingSpace K oN oM) (c : EmbeddingSpace J oN oN)
    (i : {i : K // i ≠ k}) (x : N) : (partialComp k (e, c)).1 (.inl i, x) = e.1 (i, x) :=
  rfl

/-- The new copies lie in the copy `k`. -/
theorem range_partialComp_inr (k : K) (e : EmbeddingSpace K oN oM) (c : EmbeddingSpace J oN oN)
    (j : J) : (Set.range fun x => (partialComp k (e, c)).1 (.inr j, x)) ⊆
      Set.range fun x => e.1 (k, x) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨c.1 (j, x), rfl⟩

/-- The partial composition is the composition of the operad with the identity in all copies other
than `k`. -/
theorem partialComp_eq_substitute (k : K) (e : EmbeddingSpace K oN oM) (c : EmbeddingSpace J oN oN)
    {F : K → Type*} [∀ i, TopologicalSpace (F i)] [∀ i, DiscreteTopology (F i)]
    (d : ∀ i, EmbeddingSpace (F i) oN oN) (f : J ≃ F k) (hk : select f.toEmbedding (d k) = c)
    (u : ∀ i, i ≠ k → F i) (hu : ∀ i h x, (d i).1 (u i h, x) = x) :
    (∀ i x, (partialComp k (e, c)).1 (.inl i, x) = (substitute (e, d)).1 (⟨i, u i i.2⟩, x)) ∧
      ∀ j x, (partialComp k (e, c)).1 (.inr j, x) = (substitute (e, d)).1 (⟨k, f j⟩, x) := by
  subst hk
  exact ⟨fun i x => congrArg (fun y => e.1 (i.1, y)) (hu i i.2 x).symm, fun j x => rfl⟩

/-- Sequential composition: to put copies in a new copy is to put them in before. -/
theorem partialComp_partialComp_inr (k : K) (j : J) (e : EmbeddingSpace K oN oM)
    (c : EmbeddingSpace J oN oN) (d : EmbeddingSpace L oN oN) :
    ∃ f : {i : K // i ≠ k} ⊕ ({i : J // i ≠ j} ⊕ L) ≃
        {a : {i : K // i ≠ k} ⊕ J // a ≠ .inr j} ⊕ L,
      select f.toEmbedding (partialComp (.inr j) (partialComp k (e, c), d)) =
        partialComp k (e, partialComp j (c, d)) := by
  refine ⟨⟨Sum.elim (fun i => .inl ⟨.inl i, Sum.inl_ne_inr⟩)
    (Sum.elim (fun i => .inl ⟨.inr i, fun h => i.2 (Sum.inr_injective h)⟩) .inr),
    fun a => a.elim (fun b => match b with
      | ⟨.inl i, _⟩ => .inl i
      | ⟨.inr i, h⟩ => .inr (.inl ⟨i, fun h' => h (congrArg Sum.inr h')⟩)) fun l => .inr (.inr l),
    ?_, ?_⟩, ?_⟩
  · rintro (i | i | l) <;> rfl
  · rintro (⟨i | i, h⟩ | l) <;> rfl
  · refine Subtype.ext (ContinuousMap.ext ?_)
    rintro ⟨i | i | l, x⟩ <;> rfl

/-- Parallel composition: copies are put in two different copies in either order. -/
theorem partialComp_partialComp_inl (k l : K) (h : l ≠ k) (e : EmbeddingSpace K oN oM)
    (c : EmbeddingSpace J oN oN) (d : EmbeddingSpace L oN oN) :
    (∀ j x, (partialComp (.inl ⟨l, h⟩) (partialComp k (e, c), d)).1
        (.inl ⟨.inr j, Sum.inr_ne_inl⟩, x) =
      (partialComp (.inl ⟨k, h.symm⟩) (partialComp l (e, d), c)).1 (.inr j, x)) ∧
    ∀ j x, (partialComp (.inl ⟨l, h⟩) (partialComp k (e, c), d)).1 (.inr j, x) =
      (partialComp (.inl ⟨k, h.symm⟩) (partialComp l (e, d), c)).1
        (.inl ⟨.inr j, Sum.inr_ne_inl⟩, x) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The translation of `ℝⁿ` by `v`, as an embedding of one copy. -/
def translation (v : EuclideanSpace ℝ (Fin n)) :
    EmbeddingSpace Unit (Orientation.euclidean n) (Orientation.euclidean n) :=
  ⟨⟨fun p => v + p.2, (translation_spec v).1.continuous⟩, translation_spec v⟩

/-- The partial composition of two translations is the translation by the sum. -/
theorem partialComp_translation (v w x : EuclideanSpace ℝ (Fin n)) :
    (partialComp () (translation v, translation w)).1 (.inr (), x) = v + w + x :=
  (add_assoc v w x).symm

/-- The identity is a unit for the partial composition, on both sides. -/
theorem partialComp_unit (k : K) (e : EmbeddingSpace K (Orientation.euclidean n) oM)
    (c : EmbeddingSpace J (Orientation.euclidean n) (Orientation.euclidean n))
    (x : EuclideanSpace ℝ (Fin n)) :
    (partialComp k (e, translation 0)).1 (.inr (), x) = e.1 (k, x) ∧
      ∀ j, (partialComp () (translation 0, c)).1 (.inr j, x) = c.1 (j, x) :=
  ⟨congrArg (fun y => e.1 (k, y)) (zero_add x), fun _ => zero_add _⟩

/-- The open unit ball of `ℝⁿ`. -/
def ball (n : ℕ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- The two discs of radius `1/2` in the unit ball with centres `v/2` and `-v/2`, for a unit vector
`v`. -/
theorem exists_twoDiscs {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    ∃ e : EmbeddingSpace Bool ((Orientation.euclidean n).restrictOpens (ball n))
        ((Orientation.euclidean n).restrictOpens (ball n)),
      ∀ b x, ((e.1 (b, x) : ball n) : EuclideanSpace ℝ (Fin n)) =
        (if b then (1 / 2 : ℝ) else -(1 / 2)) • v + (1 / 2 : ℝ) • x.1 := by
  let c : Bool → EuclideanSpace ℝ (Fin n) := fun b => (if b then (1 / 2 : ℝ) else -(1 / 2)) • v
  have hc : ∀ b, ‖c b‖ = 1 / 2 := by
    rintro (_ | _) <;> simp [c, norm_smul, hv]
  have hmem : ∀ p : Bool × ball n, c p.1 + (1 / 2 : ℝ) • p.2.1 ∈ ball n := fun p => by
    have h1 : ‖p.2.1‖ < 1 := mem_ball_zero_iff.1 p.2.2
    refine mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt ?_)
    rw [hc, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hcont : Continuous fun p : Bool × ball n => c p.1 + (1 / 2 : ℝ) • p.2.1 := by fun_prop
  have hopen : IsOpenEmbedding fun p : Bool × ball n => c p.1 + (1 / 2 : ℝ) • p.2.1 := by
    refine .of_continuous_injective_isOpenMap hcont ?_ (isOpenMap_prod_of_discrete_left.2 fun b =>
      (Homeomorph.addLeft (c b)).isOpenMap.comp ((Homeomorph.smulOfNeZero (1 / 2 : ℝ)
        (by norm_num)).isOpenMap.comp (ball n).isOpen.isOpenMap_subtype_val))
    rintro ⟨b, x⟩ ⟨b', x'⟩ h
    have h' : c b + (1 / 2 : ℝ) • x.1 = c b' + (1 / 2 : ℝ) • x'.1 := h
    obtain rfl : b = b' := by
      by_contra hb
      have h1 : ‖c b - c b'‖ = 1 := by
        have h2 : c b - c b' = (if b then (1 : ℝ) else -1) • v := by
          obtain _ | _ := b <;> obtain _ | _ := b' <;> first
            | exact absurd rfl hb
            | simp only [c, if_true, if_false, Bool.false_eq_true]; module
        rw [h2]
        obtain _ | _ := b <;> simp [hv]
      have h2 : c b - c b' = (1 / 2 : ℝ) • (x'.1 - x.1) := by
        rw [smul_sub, sub_eq_sub_iff_add_eq_add, h', add_comm]
      have h3 : ‖x'.1 - x.1‖ < 1 + 1 := (norm_sub_le _ _).trans_lt
        (add_lt_add (mem_ball_zero_iff.1 x'.2) (mem_ball_zero_iff.1 x.2))
      rw [h2, norm_smul, Real.norm_of_nonneg (by norm_num)] at h1
      linarith
    exact Prod.ext rfl (Subtype.ext (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (add_left_cancel h')))
  refine ⟨⟨⟨fun p => ⟨_, hmem p⟩, hcont.subtype_mk hmem⟩, .of_comp _
    (ball n).isOpen.isOpenEmbedding_subtypeVal hopen, fun b f y hf hs => ?_⟩, fun b x => rfl⟩
  exact hasLocalSign_comp (f := fun z => (f z : EuclideanSpace ℝ (Fin n)))
    (continuous_subtype_val.continuousAt.comp hf) hs (hasLocalSign_homothety (by norm_num) (c b) _)

/-- Two discs, of which the first is replaced by two: the disc that stays has centre `-v/2` and
radius `1/2`, the new discs have centres `3v/4` and `v/4` and radius `1/4`. -/
theorem partialComp_twoDiscs {v : EuclideanSpace ℝ (Fin n)}
    {e : EmbeddingSpace Bool ((Orientation.euclidean n).restrictOpens (ball n))
      ((Orientation.euclidean n).restrictOpens (ball n))}
    (he : ∀ b x, ((e.1 (b, x) : ball n) : EuclideanSpace ℝ (Fin n)) =
      (if b then (1 / 2 : ℝ) else -(1 / 2)) • v + (1 / 2 : ℝ) • x.1) (x : ball n) :
    ((partialComp true (e, e)).1 (.inl ⟨false, Bool.false_ne_true⟩, x)).1 =
        -(1 / 2 : ℝ) • v + (1 / 2 : ℝ) • x.1 ∧
      ((partialComp true (e, e)).1 (.inr true, x)).1 = (3 / 4 : ℝ) • v + (1 / 4 : ℝ) • x.1 ∧
      ((partialComp true (e, e)).1 (.inr false, x)).1 = (1 / 4 : ℝ) • v + (1 / 4 : ℝ) • x.1 := by
  have h (b : Bool) : ((partialComp true (e, e)).1 (.inr b, x)).1 =
      (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • ((if b then (1 / 2 : ℝ) else -(1 / 2)) • v +
        (1 / 2 : ℝ) • x.1) := by
    rw [← he b x]
    exact he true (e.1 (b, x))
  refine ⟨he false x, (h true).trans ?_, (h false).trans ?_⟩ <;> simp only [if_true, if_false,
    Bool.false_eq_true] <;> module

end Published2.EmbeddingSpace.PartialCompTest
