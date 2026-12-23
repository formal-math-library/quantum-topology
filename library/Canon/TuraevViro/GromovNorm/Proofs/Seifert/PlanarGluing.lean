/-
A closed surface with marked discs as a glued planar surface.
-/
import Canon.Lemmas.Surface.ClosedSurfaceGluing
import Canon.Lemmas.Surface.ClosedTypes.Replace
import Canon.Lemmas.Surface.ClosedTypes.SmallGluings
import Canon.Lemmas.Surface.Homogeneous
import Canon.Lemmas.Surface.UnionDisc

/-!
# Planar gluings avoiding marked discs

A closed surface is a planar surface with glued boundary circles; handles are traded for tubes,
and by homogeneity finitely many given points, with small discs round them, may be taken among
the images of the planar points.

## Main results

* `Surface.exists_planar_gluing`
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold

namespace Surface

variable {X : Type} [TopologicalSpace X]

/-- The points of a space charted over the plane are planar. -/
theorem isPlanarAt_of_chartedSpace_complex [ChartedSpace ℂ X] (x : X) : IsPlanarAt x :=
  ⟨(chartAt ℂ x).transHomeomorph Complex.orthonormalBasisOneI.repr.toHomeomorph,
    mem_chart_source ℂ x⟩

/-- Handles are tubes. -/
theorem IsClosedGluing.exists_no_handles [T2Space X] :
    ∀ {g a b : ℕ}, IsClosedGluing X g a b → IsClosedGluing X 0 a (g + b)
  | 0, a, b, h => by rwa [zero_add]
  | g + 1, a, b, h => by
    have h' : IsClosedGluing X (1 + g) (0 + a) (0 + b) := by rwa [zero_add, zero_add, add_comm 1 g]
    have h₁ := h'.replace (g₀' := 0) (a₀' := 0) (b₀' := 1) fun Y _ _ _ hY => hY.tube_of_handle
    rw [zero_add, zero_add] at h₁
    have h₂ := IsClosedGluing.exists_no_handles h₁
    rwa [← add_assoc] at h₂

/-- Over the planar points a gluing of a whole surface is an open embedding, and it identifies
them with no other point. -/
theorem IsCircleGluing.isOpenEmbedding_planar [T2Space X] {P : Type} [TopologicalSpace P]
    [CompactSpace P] {a b : ℕ} {γf : Fin a → Circle → P} {γt : Fin b → Bool → Circle → P}
    {q : P → X} (hq : IsCircleGluing γf γt (fun i : Fin 0 => i.elim0) q) (hs : Surjective q) :
    IsOpenEmbedding (fun x : {x : P // IsPlanarAt x} => q x) ∧
      ∀ x y, IsPlanarAt x → q x = q y → x = y := by
  have hone : ∀ x y, IsPlanarAt x → q x = q y → x = y := by
    intro x y hx hxy
    rcases (hq.eq_iff x y).1 hxy with h | ⟨i, z, rfl, -⟩ | ⟨i, t, z, rfl, -⟩
    · exact h
    · exact absurd hx (hq.not_isPlanarAt (Sum.inl i) z)
    · exact absurd hx (hq.not_isPlanarAt (Sum.inr (Sum.inl (i, t))) z)
  refine ⟨.of_continuous_injective_isOpenMap (hq.continuous.comp continuous_subtype_val)
    (fun x y h => Subtype.ext (hone _ _ x.2 h)) fun W hW => ?_, hone⟩
  have hW' : IsOpen (Subtype.val '' W) :=
    (isOpen_setOf_isPlanarAt (X := P)).isOpenEmbedding_subtypeVal.isOpenMap _ hW
  have heq : (fun x : {x : P // IsPlanarAt x} => q x) '' W =
      (q '' (Subtype.val '' W)ᶜ)ᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨x', hx', h⟩
      exact hx' ⟨x, hx, hone x x' x.2 h.symm⟩
    · intro hy
      obtain ⟨x, rfl⟩ := hs y
      obtain ⟨x', hx', rfl⟩ : x ∈ Subtype.val '' W := by_contra fun hx => hy ⟨x, hx, rfl⟩
      exact ⟨x', hx', rfl⟩
  rw [heq]
  exact ((hW'.isClosed_compl.isCompact).image hq.continuous).isClosed.isOpen_compl

/-- The image of the planar points under a gluing of a whole surface is open. -/
theorem IsCircleGluing.isOpen_image_planar [T2Space X] {P : Type} [TopologicalSpace P]
    [CompactSpace P] {a b : ℕ} {γf : Fin a → Circle → P} {γt : Fin b → Bool → Circle → P}
    {q : P → X} (hq : IsCircleGluing γf γt (fun i : Fin 0 => i.elim0) q) (hs : Surjective q) :
    IsOpen (q '' {x | IsPlanarAt x}) := by
  rw [image_eq_range]
  exact (hq.isOpenEmbedding_planar hs).1.isOpen_range

/-- **A planar gluing avoiding marked discs.** -/
theorem exists_planar_gluing [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace ℂ X]
    {m : ℕ} {ψ : Fin m → ℂ → X} (hψ : ∀ i, IsOpenEmbedding (ψ i))
    (hinj : Injective fun i => ψ i 0) :
    ∃ (a b : ℕ) (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P) (_ : T2Space P)
      (γf : Fin a → Circle → P) (γt : Fin b → Bool → Circle → P) (q : P → X) (s : ℝ),
      IsOfType P 0 (a + 2 * b) 0 ∧ IsCircleGluing γf γt (fun i : Fin 0 => i.elim0) q ∧
      Surjective q ∧ 0 < s ∧
      (Pairwise fun i j => Disjoint (ψ i '' closedBall 0 s) (ψ j '' closedBall 0 s)) ∧
      ∀ i, ψ i '' closedBall 0 s ⊆ q '' {x | IsPlanarAt x} := by
  obtain ⟨g, a, b, hg⟩ := exists_isClosedGluing_of_chartedSpace (X := X)
  obtain ⟨P, _, _, _, γf, γt, q, hP, hq, hs⟩ := hg.exists_no_handles
  have hO := hq.isOpen_image_planar hs
  set O := q '' {x | IsPlanarAt x}
  have hX : ∀ x : X, IsPlanarAt x := isPlanarAt_of_chartedSpace_complex
  -- as many points in the image of the planar points as there are marked points
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨p₀, -⟩ := hs x₀
  obtain ⟨p, -, hp⟩ := hP.exists_isPlanarAt_mem isOpen_univ ⟨p₀, mem_univ _⟩
  obtain ⟨D, hD, hD0⟩ := (hX (q p)).exists_isOpenEmbedding
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 (hO.preimage hD.continuous) 0
    (show D 0 ∈ O from hD0 ▸ mem_image_of_mem q hp)
  let v : Fin m → EuclideanSpace ℝ (Fin 2) := fun i =>
    EuclideanSpace.single 0 (δ * (i + 1) / (m + 2))
  have hv : Injective v := fun i j h => by
    have h' := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
    simp only [v, PiLp.single_apply, if_true] at h'
    rw [div_left_inj' (by positivity), mul_right_inj' hδ.ne', add_left_inj, Nat.cast_inj] at h'
    exact Fin.ext h'
  have hvO : ∀ i, D (v i) ∈ O := fun i => hδO <| by
    have hi : ((i : ℕ) : ℝ) + 1 < m + 2 := by
      have : ((i : ℕ) : ℝ) < m := by exact_mod_cast i.2
      linarith
    rw [mem_ball_zero_iff, PiLp.norm_single, Real.norm_of_nonneg (by positivity),
      div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left hi hδ
  obtain ⟨h, hh⟩ := exists_homeomorph_map_family hX (Fin m) (fun i => ψ i 0) (fun i => D (v i))
    hinj (hD.injective.comp hv)
  let q' : P → X := h.symm ∘ q
  have hq' : IsCircleGluing γf γt (fun i : Fin 0 => i.elim0) q' :=
    { hq with
      continuous := h.symm.continuous.comp hq.continuous
      eq_iff := fun x y => h.symm.injective.eq_iff.trans (hq.eq_iff x y) }
  have hO' := hq'.isOpen_image_planar (h.symm.surjective.comp hs)
  have hf : ∀ i, ψ i 0 ∈ q' '' {x | IsPlanarAt x} := fun i => by
    obtain ⟨x, hx, hxe⟩ := hvO i
    exact ⟨x, hx, by simp only [q', comp_apply, hxe, ← hh i, Homeomorph.symm_apply_apply]⟩
  -- small discs
  have hev : ∀ᶠ r : ℝ in 𝓝 0, ∀ i j, ψ i '' closedBall 0 r ⊆ q' '' {x | IsPlanarAt x} ∧
      (i ≠ j → Disjoint (ψ i '' closedBall 0 r) (ψ j '' closedBall 0 r)) := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    have hmem : ∀ {k : Fin m} {U : Set X}, IsOpen U → ψ k 0 ∈ U →
        ∀ᶠ r : ℝ in 𝓝 0, ψ k '' closedBall 0 r ⊆ U := fun {k U} hU hk => by
      obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1
        ((hU.preimage (hψ k).continuous).mem_nhds hk)
      exact (eventually_le_nhds hε).mono fun r hr =>
        image_subset_iff.2 ((closedBall_subset_closedBall hr).trans hεU)
    rcases eq_or_ne i j with rfl | hij
    · exact (hmem hO' (hf i)).mono fun r hr => ⟨hr, fun h => absurd rfl h⟩
    · obtain ⟨U, V, hU, hV, hiU, hjV, hUV⟩ := t2_separation (hinj.ne hij)
      exact ((hmem hO' (hf i)).and ((hmem hU hiU).and (hmem hV hjV))).mono
        fun r hr => ⟨hr.1, fun _ => hUV.mono hr.2.1 hr.2.2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hs2 : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith
  exact ⟨a, g + b, P, ‹_›, ‹_›, ‹_›, γf, γt, q', ε / 2, hP, hq', h.symm.surjective.comp hs,
    by positivity, fun i j hij => (hball hs2 i j).2 hij, fun i => (hball hs2 i i).1⟩

end Surface

end
