/-
Tests for the filtration of the skein module of a marked surface by an arc and its degree.
-/
import Canon.Skein.ArcFiltration
import Canon.Skein.TangleAlgebra
import Canon.Skein.TangleRelations.Sanity
import Canon.Lemmas.Skein.ArcCrossing
import Canon.Lemmas.Skein.TangleAlgebra
import Canon.Lemmas.Skein.TangleStack

/-!
# Tests for the filtration by an arc and its degree

* An example over the Laurent polynomials `ℂ[t, t⁻¹]`, at `t`: in the half-plane with the two
  marked points `(0, 0)` and `(0, 1)`, filtered by the arc `u ↦ (u (1 - u), u + 1/2)` around the
  second marked point, the framed arc joining the marked points has degree exactly `1`: it
  crosses the disc over the arc once, and its class is not a combination of classes of tangles
  that avoid the disc.  The unit has degree `0`, and zero has degree `-∞`.
* The arc of the example is properly embedded in the half-plane, with its end points on the
  boundary line away from the marked points.
* The points counted are points of the thickened surface: the stack of the framed arc above
  itself meets the disc in two points, which lie over one point of the arc.
* The degree and the filtration: the degree is `-∞` exactly for zero, it is at most `k` exactly
  on `F_k^α`, and it is `k` exactly on `F_k^α \ F_{k-1}^α`; it is `⊤` exactly for the non-zero
  elements outside every `F_k^α`.
* The filtration grows with `k`, contains the class of every tangle with a core meeting the disc
  in at most `k` points, and is multiplicative: `F_k^α F_l^α ⊆ F_{k+l}^α`, so the degree of a
  product is at most the sum of the degrees.
* Cores: every tangle has a core, a core lies in the bands of the tangle, the empty tangle has
  the empty core, and a core of a stack is made of cores of the two tangles, moved up and down.
* The arc: the filtration shrinks when the arc grows, and for the empty arc every term is the
  whole skein module.
-/

namespace Skein.ArcFiltrationSanity

open scoped Manifold ContDiff LaurentPolynomial
open Set arcFiltrationDegree

/-! ### The degree and the filtration -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S) (P : Set S)
  (R : Type*) [CommRing R] (A : Rˣ) (α : Set S)

/-- The least element of a non-empty set of natural numbers, as an infimum in `ℕ∞`. -/
theorem iInf_natCast_eq_find (p : ℕ → Prop) [DecidablePred p] (h : ∃ k, p k) :
    (⨅ k : ℕ, ⨅ _ : p k, (k : ℕ∞)) = (Nat.find h : ℕ∞) :=
  le_antisymm (iInf₂_le _ (Nat.find_spec h))
    (le_iInf₂ fun k hk => by exact_mod_cast Nat.find_min' h hk)

/-- The infimum in `ℕ∞` of the empty set of natural numbers is `⊤`. -/
theorem iInf_natCast_eq_top (p : ℕ → Prop) (h : ¬∃ k, p k) :
    (⨅ k : ℕ, ⨅ _ : p k, (k : ℕ∞)) = ⊤ := by
  refine eq_top_iff.2 (le_iInf₂ fun k hk => absurd ⟨k, hk⟩ h)

/-- The filtration grows with `k`. -/
theorem filtration_mono {k l : ℕ} (h : k ≤ l) :
    filtration o P R A α k ≤ filtration o P R A α l :=
  Submodule.span_mono fun _ ⟨T, K, hK, hk, hx⟩ =>
    ⟨T, K, hK, hk.trans (by exact_mod_cast h), hx⟩

/-- The degree of zero is `-∞`. -/
theorem arcFiltrationDegree_zero : arcFiltrationDegree o P R A α 0 = ⊥ :=
  if_pos rfl

/-- The degree of a non-zero element is the infimum of the `k` such that it lies in `F_k^α`. -/
theorem arcFiltrationDegree_of_ne_zero {x : TangleSkein o P Unit R A} (hx : x ≠ 0) :
    arcFiltrationDegree o P R A α x =
      ((⨅ k : ℕ, ⨅ _ : x ∈ filtration o P R A α k, (k : ℕ∞) : ℕ∞) : WithBot ℕ∞) :=
  if_neg hx

/-- Only zero has the degree `-∞`. -/
theorem arcFiltrationDegree_eq_bot_iff (x : TangleSkein o P Unit R A) :
    arcFiltrationDegree o P R A α x = ⊥ ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    rw [arcFiltrationDegree_of_ne_zero o P R A α hx] at h
    exact WithBot.coe_ne_bot h
  · rintro rfl
    exact arcFiltrationDegree_zero o P R A α

/-- The degree is at most `k` exactly on the submodule `F_k^α`. -/
theorem arcFiltrationDegree_le_iff (x : TangleSkein o P Unit R A) (k : ℕ) :
    arcFiltrationDegree o P R A α x ≤ ((k : ℕ∞) : WithBot ℕ∞) ↔
      x ∈ filtration o P R A α k := by
  classical
  by_cases hx : x = 0
  · rw [hx, arcFiltrationDegree_zero]
    exact ⟨fun _ => zero_mem _, fun _ => bot_le⟩
  rw [arcFiltrationDegree_of_ne_zero o P R A α hx, WithBot.coe_le_coe]
  constructor
  · intro h
    by_cases hex : ∃ j, x ∈ filtration o P R A α j
    · rw [iInf_natCast_eq_find _ hex] at h
      exact filtration_mono o P R A α (by exact_mod_cast h) (Nat.find_spec hex)
    · rw [iInf_natCast_eq_top _ hex] at h
      exact absurd (top_le_iff.1 h) (ENat.natCast_ne_top k)
  · exact fun h => iInf₂_le k h

/-- The degree is `0` exactly for the non-zero elements of `F_0^α`. -/
theorem arcFiltrationDegree_eq_zero_iff (x : TangleSkein o P Unit R A) :
    arcFiltrationDegree o P R A α x = 0 ↔ x ≠ 0 ∧ x ∈ filtration o P R A α 0 := by
  have h0 : (0 : WithBot ℕ∞) = (((0 : ℕ) : ℕ∞) : WithBot ℕ∞) := rfl
  constructor
  · intro h
    refine ⟨fun hx => ?_, (arcFiltrationDegree_le_iff o P R A α x 0).1 (h0 ▸ h.le)⟩
    rw [hx, arcFiltrationDegree_zero] at h
    exact WithBot.bot_ne_zero h
  · rintro ⟨hx, hmem⟩
    refine le_antisymm (h0 ▸ (arcFiltrationDegree_le_iff o P R A α x 0).2 hmem) ?_
    rw [arcFiltrationDegree_of_ne_zero o P R A α hx, h0, WithBot.coe_le_coe]
    simp

/-- The degree is `k + 1` exactly on `F_{k+1}^α \ F_k^α`. -/
theorem arcFiltrationDegree_eq_succ_iff (x : TangleSkein o P Unit R A) (k : ℕ) :
    arcFiltrationDegree o P R A α x = (((k + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ↔
      x ∈ filtration o P R A α (k + 1) ∧ x ∉ filtration o P R A α k := by
  constructor
  · intro h
    refine ⟨(arcFiltrationDegree_le_iff o P R A α x (k + 1)).1 h.le, fun hk => ?_⟩
    have := (arcFiltrationDegree_le_iff o P R A α x k).2 hk
    rw [h, WithBot.coe_le_coe] at this
    exact absurd (by exact_mod_cast this : k + 1 ≤ k) (by omega)
  · rintro ⟨h1, hk⟩
    refine le_antisymm ((arcFiltrationDegree_le_iff o P R A α x (k + 1)).2 h1) ?_
    have hx : x ≠ 0 := fun hx => hk (hx ▸ zero_mem _)
    rw [arcFiltrationDegree_of_ne_zero o P R A α hx, WithBot.coe_le_coe]
    refine le_iInf₂ fun j hj => ?_
    have : ¬j ≤ k := fun hjk => hk (filtration_mono o P R A α hjk hj)
    exact_mod_cast (by omega : k + 1 ≤ j)

/-- The degree is `⊤` exactly for the non-zero elements that lie in no `F_k^α`. -/
theorem arcFiltrationDegree_eq_top_iff (x : TangleSkein o P Unit R A) :
    arcFiltrationDegree o P R A α x = ⊤ ↔ x ≠ 0 ∧ ∀ k, x ∉ filtration o P R A α k := by
  classical
  constructor
  · intro h
    have hx : x ≠ 0 := by
      rintro rfl
      rw [arcFiltrationDegree_zero] at h
      exact bot_ne_top h
    refine ⟨hx, fun k hk => ?_⟩
    have := (arcFiltrationDegree_le_iff o P R A α x k).2 hk
    rw [h, ← WithBot.coe_top, WithBot.coe_le_coe, top_le_iff] at this
    exact ENat.natCast_ne_top k this
  · rintro ⟨hx, hk⟩
    rw [arcFiltrationDegree_of_ne_zero o P R A α hx,
      iInf_natCast_eq_top _ (fun ⟨k, h⟩ => hk k h)]
    rfl

end General

/-! ### Cores of tangles -/

section Cores

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- The centre lines of a system of bands lie in the bands. -/
theorem bandCore_subset {M : Type*} {n m : ℕ} (c : Fin n → ℝ × ℝ → M)
    (a : Fin m → ℝ × ℝ → M) : bandCore c a ⊆ bandSystemSet c a := by
  rintro p (⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩)
  · exact Or.inl ⟨i, t, 0, by norm_num, rfl⟩
  · exact Or.inr (mem_iUnion.2 ⟨j, (t, 0), ⟨ht, by norm_num, by norm_num⟩, rfl⟩)

/-- The centre lines of a system of bands composed with a map are the images of the centre
lines. -/
theorem bandCore_comp {M M' : Type*} {n m : ℕ} (g : M → M') (c : Fin n → ℝ × ℝ → M)
    (a : Fin m → ℝ × ℝ → M) :
    bandCore (fun i => g ∘ c i) (fun j => g ∘ a j) = g '' bandCore c a := by
  ext p
  constructor
  · rintro (⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩)
    · exact ⟨c i (t, 0), Or.inl ⟨i, t, rfl⟩, rfl⟩
    · exact ⟨a j (t, 0), Or.inr ⟨j, t, ht, rfl⟩, rfl⟩
  · rintro ⟨q, ⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, t, rfl⟩
    · exact Or.inr ⟨j, t, ht, rfl⟩

/-- The centre lines of two systems of bands put side by side are the centre lines of the
two. -/
theorem bandCore_append {M : Type*} {n m n' m' : ℕ} (c : Fin n → ℝ × ℝ → M)
    (a : Fin m → ℝ × ℝ → M) (c' : Fin n' → ℝ × ℝ → M) (a' : Fin m' → ℝ × ℝ → M) :
    bandCore (Fin.append c c') (Fin.append a a') =
      bandCore c a ∪ bandCore c' a' := by
  ext p
  constructor
  · rintro (⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩)
    · induction i using Fin.addCases with
      | left i => exact Or.inl (Or.inl ⟨i, t, by rw [Fin.append_left]⟩)
      | right i => exact Or.inr (Or.inl ⟨i, t, by rw [Fin.append_right]⟩)
    · induction j using Fin.addCases with
      | left j => exact Or.inl (Or.inr ⟨j, t, ht, by rw [Fin.append_left]⟩)
      | right j => exact Or.inr (Or.inr ⟨j, t, ht, by rw [Fin.append_right]⟩)
  · rintro ((⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩) | (⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩))
    · exact Or.inl ⟨Fin.castAdd n' i, t, by rw [Fin.append_left]⟩
    · exact Or.inr ⟨Fin.castAdd m' j, t, ht, by rw [Fin.append_left]⟩
    · exact Or.inl ⟨Fin.natAdd n i, t, by rw [Fin.append_right]⟩
    · exact Or.inr ⟨Fin.natAdd m j, t, ht, by rw [Fin.append_right]⟩

/-- Every tangle has a core. -/
theorem exists_isCore (T : StatedTangle I X L) : ∃ K, IsCore T K := by
  obtain ⟨n, m, c, a, σ, h, hB, -⟩ := T.2
  exact ⟨_, n, m, c, a, h, hB, rfl⟩

/-- A core of a tangle lies in its bands. -/
theorem isCore_subset {T : StatedTangle I X L} {K : Set (S × ℝ)} (h : IsCore T K) :
    K ⊆ T.1.1 := by
  obtain ⟨n, m, c, a, -, hB, rfl⟩ := h
  rw [hB]
  exact bandCore_subset c a

/-- The empty tangle has the empty core. -/
theorem isCore_empty : IsCore (StatedTangle.empty I X L) ∅ := by
  refine ⟨0, 0, fun i => i.elim0, fun j => j.elim0, TangleStack.isTangleParam_empty, ?_, ?_⟩
  · refine (Subset.antisymm (empty_subset _) ?_)
    rintro p (⟨i, -⟩ | hp)
    · exact i.elim0
    · obtain ⟨j, -⟩ := mem_iUnion.1 hp
      exact j.elim0
  · refine (Subset.antisymm (empty_subset _) ?_)
    rintro p (⟨i, -⟩ | ⟨j, -⟩)
    · exact i.elim0
    · exact j.elim0

/-- **A core of a stack.**  If `K₁` is a core of `T₁` and `K₂` a core of `T₂`, the stack of
`T₁` above `T₂` has the core made of `K₁` pushed to the positive heights and `K₂` pushed to the
negative heights: stacking moves the points of a core along the vertical lines. -/
theorem isCore_stack {T₁ T₂ : StatedTangle I X L} {K₁ K₂ : Set (S × ℝ)} (h₁ : IsCore T₁ K₁)
    (h₂ : IsCore T₂ K₂) :
    IsCore (T₁.stack T₂)
      (Prod.map id Height.up '' K₁ ∪ Prod.map id Height.down '' K₂) := by
  obtain ⟨n₁, m₁, c₁, a₁, hp₁, hB₁, rfl⟩ := h₁
  obtain ⟨n₂, m₂, c₂, a₂, hp₂, hB₂, rfl⟩ := h₂
  refine ⟨n₁ + n₂, m₁ + m₂, _, _,
    TangleStack.isTangleParam_layers hp₁ hp₂ Height.contDiff_up Height.deriv_up_pos
      Height.contDiff_down Height.deriv_down_pos fun p _ q _ => Height.up_ne_down p.2 q.2,
    ?_, ?_⟩
  · rw [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp,
      TangleStack.bandSystemSet_comp, ← hB₁, ← hB₂]
    rfl
  · rw [bandCore_append, bandCore_comp, bandCore_comp]

/-- Pushing a set along the vertical lines does not change which of its points lie over a
subset of the surface. -/
theorem image_prodMap_inter_preimage {F : Type*} (g : ℝ → ℝ) (K : Set (F × ℝ)) (α : Set F) :
    Prod.map id g '' K ∩ Prod.fst ⁻¹' α = Prod.map id g '' (K ∩ Prod.fst ⁻¹' α) := by
  ext p
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hp⟩
    exact ⟨q, ⟨hq, hp⟩, rfl⟩
  · rintro ⟨q, ⟨hq, hqα⟩, rfl⟩
    exact ⟨⟨q, hq, rfl⟩, hqα⟩

end Cores

/-! ### Tangles in the filtration, products and the arc -/

section Filtration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] (o : Manifold.Orientation I S) (P : Set S)
  (R : Type*) [CommRing R] (A : Rˣ) (α : Set S)

/-- The class of a tangle with a core that meets the disc over the arc in at most `k` points
lies in `F_k^α`. -/
theorem mk_mem_filtration {T : StatedTangle I P Unit} {K : Set (S × ℝ)} (hK : IsCore T K)
    {k : ℕ} (hk : (K ∩ Prod.fst ⁻¹' α).encard ≤ k) :
    TangleSkein.mk o P Unit R A T ∈ filtration o P R A α k :=
  Submodule.subset_span ⟨T, K, hK, hk, rfl⟩

/-- The degree of the class of a tangle is at most the number of points in which a core of the
tangle meets the disc over the arc. -/
theorem arcFiltrationDegree_mk_le {T : StatedTangle I P Unit} {K : Set (S × ℝ)}
    (hK : IsCore T K) {k : ℕ} (hk : (K ∩ Prod.fst ⁻¹' α).encard ≤ k) :
    arcFiltrationDegree o P R A α (TangleSkein.mk o P Unit R A T) ≤ ((k : ℕ∞) : WithBot ℕ∞) :=
  (arcFiltrationDegree_le_iff o P R A α _ k).2 (mk_mem_filtration o P R A α hK hk)

/-- The unit of the skein algebra, the class of the empty tangle, lies in every term of the
filtration. -/
theorem one_mem_filtration (k : ℕ) :
    (1 : TangleSkein o P Unit R A) ∈ filtration o P R A α k := by
  rw [TangleSkein.one_def]
  refine mk_mem_filtration o P R A α isCore_empty ?_
  rw [empty_inter, encard_empty]
  exact zero_le

/-- **The filtration is multiplicative**: `F_k^α F_l^α ⊆ F_{k+l}^α`.  The stack of two tangles
meets the disc over the arc in the points of the two tangles, moved along the vertical lines. -/
theorem mul_mem_filtration {x y : TangleSkein o P Unit R A} {k l : ℕ}
    (hx : x ∈ filtration o P R A α k) (hy : y ∈ filtration o P R A α l) :
    x * y ∈ filtration o P R A α (k + l) := by
  have key : filtration o P R A α k * filtration o P R A α l ≤
      filtration o P R A α (k + l) := by
    unfold filtration
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨T₁, K₁, h₁, hk₁, rfl⟩, _, ⟨T₂, K₂, h₂, hk₂, rfl⟩, rfl⟩
    refine ⟨T₁.stack T₂, _, isCore_stack h₁ h₂, ?_, TangleSkein.mk_mul_mk o P Unit R A T₁ T₂⟩
    rw [union_inter_distrib_right, image_prodMap_inter_preimage, image_prodMap_inter_preimage]
    refine (encard_union_le _ _).trans ?_
    rw [Nat.cast_add]
    exact add_le_add ((encard_image_le _ _).trans hk₁) ((encard_image_le _ _).trans hk₂)
  exact key (Submodule.mul_mem_mul hx hy)

/-- **The degree of a product is at most the sum of the degrees**:
`fil_α(x y) ≤ fil_α(x) + fil_α(y)`, also when a factor or the product is zero. -/
theorem arcFiltrationDegree_mul_le (x y : TangleSkein o P Unit R A) :
    arcFiltrationDegree o P R A α (x * y) ≤
      arcFiltrationDegree o P R A α x + arcFiltrationDegree o P R A α y := by
  classical
  by_cases hx : x = 0
  · rw [hx, zero_mul, arcFiltrationDegree_zero]
    exact bot_le
  by_cases hy : y = 0
  · rw [hy, mul_zero, arcFiltrationDegree_zero]
    exact bot_le
  rw [arcFiltrationDegree_of_ne_zero o P R A α hx, arcFiltrationDegree_of_ne_zero o P R A α hy,
    ← WithBot.coe_add]
  by_cases hex : ∃ k, x ∈ filtration o P R A α k
  · by_cases hey : ∃ l, y ∈ filtration o P R A α l
    · rw [iInf_natCast_eq_find _ hex, iInf_natCast_eq_find _ hey, ← Nat.cast_add]
      exact (arcFiltrationDegree_le_iff o P R A α _ _).2
        (mul_mem_filtration o P R A α (Nat.find_spec hex) (Nat.find_spec hey))
    · rw [iInf_natCast_eq_top _ hey, add_top, WithBot.coe_top]
      exact le_top
  · rw [iInf_natCast_eq_top _ hex, top_add, WithBot.coe_top]
    exact le_top

/-- The filtration shrinks when the arc grows: a curve meets the disc over a smaller set in
fewer points. -/
theorem filtration_anti {α β : Set S} (h : α ⊆ β) (k : ℕ) :
    filtration o P R A β k ≤ filtration o P R A α k :=
  Submodule.span_mono fun _ ⟨T, K, hK, hk, hx⟩ =>
    ⟨T, K, hK, (encard_le_encard (inter_subset_inter_right K (preimage_mono h))).trans hk, hx⟩

/-- For the empty arc every term of the filtration is the whole skein module. -/
theorem filtration_empty (k : ℕ) : filtration o P R A ∅ k = ⊤ := by
  refine eq_top_iff.2 ((TangleRelationsSanity.span_range_mk o R A).ge.trans
    (Submodule.span_le.2 ?_))
  rintro _ ⟨T, rfl⟩
  obtain ⟨K, hK⟩ := exists_isCore T
  refine mk_mem_filtration o P R A ∅ hK ?_
  rw [preimage_empty, inter_empty, encard_empty]
  exact zero_le

end Filtration

/-! ### The half-plane with two marked points, filtered by an arc -/

section HalfPlane

open HalfPlaneBand ArcCrossing

/-- The two marked points `(0, 0)` and `(0, 1)`, on the boundary line `x = 0` of the half-plane
`x ≥ 0`. -/
def twoPoints : Set (EuclideanHalfSpace 2) :=
  {x | x.val 0 = 0 ∧ (x.val 1 = 0 ∨ x.val 1 = 1)}

/-- The arc `α` of the example, the curve `u ↦ (u (1 - u), u + 1/2)`, `0 ≤ u ≤ 1`: it is properly
embedded in the half-plane, it runs from the boundary point `(0, 1/2)` to the boundary point
`(0, 3/2)`, which are not marked, and it separates the two marked points. -/
def crossArc : Set (EuclideanHalfSpace 2) :=
  {x | ∃ u ∈ Icc (0 : ℝ) 1, x.val 0 = u * (1 - u) ∧ x.val 1 = u + 1 / 2}

/-- The bands of the framed arc joining the two marked points: the points of the thickened
half-plane over the curve `t ↦ (t (1 - t), t)`, `0 ≤ t ≤ 1`, whose height differs from `2 t` by
at most `1/2`. -/
def arcBand : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | ∃ t ∈ Icc (0 : ℝ) 1, p.1.val 0 = t * (1 - t) ∧ p.1.val 1 = t ∧ |p.2 - 2 * t| ≤ 1 / 2}

/-- The centre line of these bands: the curve `t ↦ ((t (1 - t), t), 2 t)`, `0 ≤ t ≤ 1`. -/
def arcCore : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | ∃ t ∈ Icc (0 : ℝ) 1, p.1.val 0 = t * (1 - t) ∧ p.1.val 1 = t ∧ p.2 = 2 * t}

/-- The arc of the example is the parabolic arc `x = 1/4 - (y - 1)²` of the half-plane. -/
theorem crossArc_eq : crossArc = parabola :=
  parabola_eq.symm

/-- **The arc of the example is a properly embedded arc.**  It is the image of the unit interval
under the injective continuous curve `u ↦ (u (1 - u), u + 1/2)`, whose two end points
`(0, 1/2)` and `(0, 3/2)` lie on the boundary line and are not marked points, and whose other
points lie in the open half-plane. -/
theorem crossArc_eq_image :
    crossArc = arch (fun u => u + 1 / 2) '' Icc (0 : ℝ) 1 ∧
      InjOn (arch fun u => u + 1 / 2) (Icc (0 : ℝ) 1) ∧
      ContinuousOn (arch fun u => u + 1 / 2) (Icc (0 : ℝ) 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (arch (fun u => u + 1 / 2) u ∈
        (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ u = 0 ∨ u = 1)) ∧
      arch (fun u => u + 1 / 2) 0 ∉ twoPoints ∧ arch (fun u => u + 1 / 2) 1 ∉ twoPoints := by
  have hval : ∀ u ∈ Icc (0 : ℝ) 1, (arch (fun u => u + 1 / 2) u).val 0 = u * (1 - u) ∧
      (arch (fun u => u + 1 / 2) u).val 1 = u + 1 / 2 := fun u hu =>
    ⟨(arch_val_zero _ u).trans (max_eq_left (mul_nonneg hu.1 (by linarith [hu.2]))),
      arch_val_one _ u⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨u, hu, e0, e1⟩
      refine ⟨u, hu, Subtype.ext ?_⟩
      ext i
      fin_cases i
      · exact (hval u hu).1.trans e0.symm
      · exact (hval u hu).2.trans e1.symm
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, (hval u hu).1, (hval u hu).2⟩
  · intro u hu v hv h
    have := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) h
    simp only [(hval u hu).2, (hval v hv).2] at this
    linarith
  · refine Continuous.continuousOn (Continuous.subtype_mk ?_ _)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact ((continuous_id.mul (continuous_const.sub continuous_id)).max continuous_const)
    · exact continuous_id.add continuous_const
  · intro u hu
    rw [Manifold.mem_boundary_euclideanHalfSpace_iff, (hval u hu).1]
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    · rintro (rfl | rfl) <;> ring
  · rintro ⟨-, h | h⟩ <;> rw [(hval 0 h0).2] at h <;> norm_num at h
  · rintro ⟨-, h | h⟩ <;> rw [(hval 1 h1).2] at h <;> norm_num at h

/-- The framed arc of the example is a tangle of the half-plane with its ends over the two
marked points. -/
theorem exists_arcBand : ∃ T : StatedTangle (𝓡∂ 2) twoPoints Unit, T.1.1 = arcBand :=
  ⟨uTurn, uTurn_bands_coord⟩

/-- The centre line of the framed arc meets the disc over the arc `α` in the single point
`((3/16, 3/4), 3/2)`, the point of parameter `t = 3/4`. -/
theorem arcCore_inter :
    arcCore ∩ Prod.fst ⁻¹' crossArc = {(arch id (3 / 4), 3 / 2)} := by
  have h34 : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  ext p
  constructor
  · rintro ⟨⟨t, ht, h0, h1, h2⟩, hp⟩
    have hp' : p.1 ∈ parabola := crossArc_eq ▸ hp
    have e : p.1 = arch id t := (eq_arch_iff id ht p.1).2 ⟨h0, h1⟩
    rw [e] at hp'
    have et : t = 3 / 4 := (arch_mem_parabola_iff ht).1 hp'
    refine Prod.ext (e.trans (by rw [et])) ?_
    rw [h2, et]
    norm_num
  · rintro rfl
    refine ⟨⟨3 / 4, h34, (arch_id_val h34).1, (arch_id_val h34).2, by norm_num⟩, ?_⟩
    change arch id (3 / 4) ∈ crossArc
    rw [crossArc_eq]
    exact (arch_mem_parabola_iff h34).2 rfl

/-- **A core of the framed arc.**  The centre line `t ↦ ((t (1 - t), t), 2 t)` is a core of the
tangle whose bands are those of the framed arc. -/
theorem isCore_arcCore (T : StatedTangle (𝓡∂ 2) twoPoints Unit) (hT : T.1.1 = arcBand) :
    IsCore T arcCore := by
  obtain rfl : T = uTurn := eq_uTurn_of_bands hT
  refine ⟨0, 1, fun i => i.elim0, fun _ => verticalBand (arch id) (fun t => 2 * t) (1 / 2),
    ArcCrossing.isTangleParam_uTurn, rfl, ?_⟩
  ext p
  constructor
  · intro hp
    exact Or.inr ⟨0, (uTurn_centre_coord p).2 hp⟩
  · rintro (⟨i, -⟩ | ⟨j, h⟩)
    · exact i.elim0
    · exact (uTurn_centre_coord p).1 h

/-- **The framed arc crosses the disc over the arc `α` once.**  It has a core, its centre line,
which meets the disc in exactly one point, the point `((3/16, 3/4), 3/2)`. -/
theorem exists_isCore_arcBand :
    ∃ (T : StatedTangle (𝓡∂ 2) twoPoints Unit) (K : Set (EuclideanHalfSpace 2 × ℝ)),
      T.1.1 = arcBand ∧ IsCore T K ∧ (K ∩ Prod.fst ⁻¹' crossArc).encard = 1 ∧
      ∀ p ∈ K ∩ Prod.fst ⁻¹' crossArc,
        p.1.val 0 = 3 / 16 ∧ p.1.val 1 = 3 / 4 ∧ p.2 = 3 / 2 := by
  obtain ⟨T, hT⟩ := exists_arcBand
  refine ⟨T, arcCore, hT, isCore_arcCore T hT, ?_, ?_⟩
  · rw [arcCore_inter, encard_singleton]
  · rw [arcCore_inter]
    rintro p rfl
    have h34 : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    refine ⟨(arch_id_val h34).1.trans (by norm_num), (arch_id_val h34).2, rfl⟩

/-- **The framed arc lies in `F_1^α` and not in `F_0^α`.**  Over the Laurent polynomials
`ℂ[t, t⁻¹]`, at `t`, the class of the framed arc joining the two marked points lies in `F_1^α`,
and it is not a combination of classes of tangles with a core that does not meet the disc over
the arc `α`: in such a tangle every arc has both ends over one marked point. -/
theorem mk_arcBand_mem_filtration (A : ℂ[T;T⁻¹]ˣ)
    (hA : (A : ℂ[T;T⁻¹]) = LaurentPolynomial.T 1) :
    ∃ T : StatedTangle (𝓡∂ 2) twoPoints Unit, T.1.1 = arcBand ∧
      TangleSkein.mk halfPlaneOrientation twoPoints Unit ℂ[T;T⁻¹] A T ∈
        filtration halfPlaneOrientation twoPoints ℂ[T;T⁻¹] A crossArc 1 ∧
      TangleSkein.mk halfPlaneOrientation twoPoints Unit ℂ[T;T⁻¹] A T ∉
        filtration halfPlaneOrientation twoPoints ℂ[T;T⁻¹] A crossArc 0 := by
  obtain rfl := eq_tUnit hA
  obtain ⟨T, hT⟩ := exists_arcBand
  refine ⟨T, hT, ?_, ?_⟩
  · refine mk_mem_filtration _ _ _ _ _ (isCore_arcCore T hT) ?_
    rw [arcCore_inter, encard_singleton]
    rfl
  · obtain rfl : T = uTurn := eq_uTurn_of_bands hT
    rw [crossArc_eq]
    intro h
    refine mk_uTurn_notMem_span_laurent (Submodule.span_mono ?_ h)
    rintro _ ⟨T, K, ⟨n, m, c, a, hp, hB, rfl⟩, hk, rfl⟩
    refine ⟨T, n, m, c, a, hp, hB, fun j => ⟨0, ⟨by norm_num, by norm_num⟩, fun t ht hmem => ?_⟩,
      rfl⟩
    have hempty : bandCore c a ∩ Prod.fst ⁻¹' parabola = ∅ :=
      encard_eq_zero.1 (nonpos_iff_eq_zero.1 hk)
    exact (hempty ▸ (⟨Or.inr ⟨j, t, ht, rfl⟩, hmem⟩ :
      a j (t, 0) ∈ bandCore c a ∩ Prod.fst ⁻¹' parabola) : a j (t, 0) ∈ (∅ : Set _))

/-- **The degree of the framed arc is `1`.**  In the skein module over `ℂ[t, t⁻¹]`, at `t`, of
the half-plane with the two marked points `(0, 0)` and `(0, 1)`, the framed arc joining the
marked points has degree exactly `1` with respect to the arc `α`, which separates the two
marked points: it crosses the disc over `α` once, and it is not a combination of tangles that
avoid the disc. -/
theorem arcFiltrationDegree_mk_arcBand (A : ℂ[T;T⁻¹]ˣ)
    (hA : (A : ℂ[T;T⁻¹]) = LaurentPolynomial.T 1) :
    ∃ T : StatedTangle (𝓡∂ 2) twoPoints Unit, T.1.1 = arcBand ∧
      arcFiltrationDegree halfPlaneOrientation twoPoints ℂ[T;T⁻¹] A crossArc
        (TangleSkein.mk halfPlaneOrientation twoPoints Unit ℂ[T;T⁻¹] A T) = 1 := by
  obtain ⟨T, hT, h1, h0⟩ := mk_arcBand_mem_filtration A hA
  exact ⟨T, hT, (arcFiltrationDegree_eq_succ_iff _ _ _ _ _ _ 0).2 ⟨h1, h0⟩⟩

/-- **The degree of the unit is `0`.**  In the same skein module the unit, the class of the
empty link, is not zero, and it has degree `0` with respect to the arc `α`. -/
theorem arcFiltrationDegree_one (A : ℂ[T;T⁻¹]ˣ) (hA : (A : ℂ[T;T⁻¹]) = LaurentPolynomial.T 1) :
    arcFiltrationDegree halfPlaneOrientation twoPoints ℂ[T;T⁻¹] A crossArc
      (1 : TangleSkein halfPlaneOrientation twoPoints Unit ℂ[T;T⁻¹] A) = 0 := by
  refine (arcFiltrationDegree_eq_zero_iff _ _ _ _ _ _).2
    ⟨fun h => ?_, one_mem_filtration _ _ _ _ _ 0⟩
  obtain ⟨T, -, -, h0⟩ := mk_arcBand_mem_filtration A hA
  refine h0 ?_
  rw [← mul_one (TangleSkein.mk halfPlaneOrientation twoPoints Unit ℂ[T;T⁻¹] A T), h, mul_zero]
  exact zero_mem _

/-- **Zero has a smaller degree than the unit.**  In the same skein module the degree `-∞` of
zero is strictly below the degree `0` of the unit. -/
theorem arcFiltrationDegree_zero_lt_one (A : ℂ[T;T⁻¹]ˣ)
    (hA : (A : ℂ[T;T⁻¹]) = LaurentPolynomial.T 1) :
    arcFiltrationDegree halfPlaneOrientation twoPoints ℂ[T;T⁻¹] A crossArc 0 <
      arcFiltrationDegree halfPlaneOrientation twoPoints ℂ[T;T⁻¹] A crossArc
        (1 : TangleSkein halfPlaneOrientation twoPoints Unit ℂ[T;T⁻¹] A) := by
  rw [arcFiltrationDegree_one A hA, arcFiltrationDegree_zero]
  exact WithBot.bot_lt_coe 0

/-- **A point of the arc under two strands counts twice.**  The stack of the framed arc above
itself has a core which meets the disc over the arc `α` in exactly two points; they lie over
one point of `α`, at different heights. -/
theorem exists_isCore_stack_arcBand :
    ∃ (T : StatedTangle (𝓡∂ 2) twoPoints Unit) (K : Set (EuclideanHalfSpace 2 × ℝ)),
      T.1.1 = arcBand ∧ IsCore (T.stack T) K ∧ (K ∩ Prod.fst ⁻¹' crossArc).encard = 2 ∧
      (Prod.fst '' (K ∩ Prod.fst ⁻¹' crossArc)).encard = 1 := by
  obtain ⟨T, hT⟩ := exists_arcBand
  refine ⟨T, _, hT, isCore_stack (isCore_arcCore T hT) (isCore_arcCore T hT), ?_, ?_⟩
  · rw [union_inter_distrib_right, image_prodMap_inter_preimage, image_prodMap_inter_preimage,
      arcCore_inter, image_singleton, image_singleton, singleton_union]
    refine encard_pair fun h => ?_
    exact Height.up_ne_down _ _ (congrArg Prod.snd h)
  · rw [union_inter_distrib_right, image_prodMap_inter_preimage, image_prodMap_inter_preimage,
      arcCore_inter, image_singleton, image_singleton, singleton_union, image_pair]
    change ({arch id (3 / 4), arch id (3 / 4)} : Set (EuclideanHalfSpace 2)).encard = 1
    rw [pair_eq_singleton, encard_singleton]

/-- **The degree `⊤`.**  The degree is `⊤` when the set `α` is too big to be an arc: for the
whole half-plane in the place of the arc, a tangle with an arc has no core meeting the disc in
finitely many points, and the framed arc joining the two marked points lies in no term of the
filtration. -/
theorem arcFiltrationDegree_univ_mk_arcBand (A : ℂ[T;T⁻¹]ˣ)
    (hA : (A : ℂ[T;T⁻¹]) = LaurentPolynomial.T 1) :
    ∃ T : StatedTangle (𝓡∂ 2) twoPoints Unit, T.1.1 = arcBand ∧
      arcFiltrationDegree halfPlaneOrientation twoPoints ℂ[T;T⁻¹] A univ
        (TangleSkein.mk halfPlaneOrientation twoPoints Unit ℂ[T;T⁻¹] A T) = ⊤ := by
  obtain ⟨T, hT, -, h0⟩ := mk_arcBand_mem_filtration A hA
  have hne : TangleSkein.mk halfPlaneOrientation twoPoints Unit ℂ[T;T⁻¹] A T ≠ 0 :=
    fun h => h0 (h ▸ zero_mem _)
  refine ⟨T, hT, (arcFiltrationDegree_eq_top_iff _ _ _ _ _ _).2 ⟨hne, fun k hk => ?_⟩⟩
  obtain rfl := eq_tUnit hA
  obtain rfl : T = uTurn := eq_uTurn_of_bands hT
  refine mk_uTurn_notMem_span_laurent (Submodule.span_mono ?_ hk)
  rintro _ ⟨T, K, ⟨n, m, c, a, hp, hB, rfl⟩, hcard, rfl⟩
  refine ⟨T, n, m, c, a, hp, hB, fun j => ?_, rfl⟩
  exfalso
  have hinf : (bandCore c a ∩ Prod.fst ⁻¹' (univ : Set (EuclideanHalfSpace 2))).Infinite := by
    refine ((Icc_infinite (zero_lt_one' ℝ)).image (f := fun t => a j (t, 0)) ?_).mono ?_
    · intro t ht t' ht' h
      exact congrArg Prod.fst (hp.1.2.2.2.1 j j (t, 0) ⟨ht, by norm_num, by norm_num⟩ (t', 0)
        ⟨ht', by norm_num, by norm_num⟩ h).2
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨Or.inr ⟨j, t, ht, rfl⟩, mem_univ _⟩
  rw [hinf.encard_eq] at hcard
  exact ENat.natCast_ne_top k (top_le_iff.1 hcard)

end HalfPlane

end Skein.ArcFiltrationSanity
