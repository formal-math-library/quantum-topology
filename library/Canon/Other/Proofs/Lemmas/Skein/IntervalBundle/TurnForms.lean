import Canon.Other.Proofs.Manifold.Orientation
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Compactness.Paracompact

/-!
# Forms that measure the turning of a framing

An inner product on each tangent space of an oriented three-manifold and a volume form that is
positive on positive frames, both varying continuously. Such pairs exist.
-/

noncomputable section

open Filter Function Module Set
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- An inner product and a positive volume form on the tangent spaces of an oriented
three-manifold, each continuous in the point. -/
structure TurnForms (o : ManifoldOrientation I M) where
  /-- The inner product. -/
  gram : M → E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  /-- The volume form. -/
  vol : M → E [⋀^Fin 3]→ₗ[ℝ] ℝ
  finrank_eq : finrank ℝ E = 3
  gram_comm : ∀ x a b, gram x a b = gram x b a
  gram_pos : ∀ x a, a ≠ 0 → 0 < gram x a a
  vol_pos : ∀ x v, IsPositiveFrame (o.orient x) v → 0 < vol x fun i => v (i.cast finrank_eq.symm)
  continuousAt_gram : ∀ x a b, ContinuousAt
    (fun y => gram y (tangentCoordChange I x y y a) (tangentCoordChange I x y y b)) x
  continuousAt_vol : ∀ x (a : Fin 3 → E), ContinuousAt
    (fun y => vol y fun i => tangentCoordChange I x y y (a i)) x

namespace TurnForms

variable {o : ManifoldOrientation I M} (w : TurnForms o)

/-- The volume form vanishes on dependent vectors only. -/
lemma vol_ne_zero (x : M) {v : Fin 3 → E} (hv : LinearIndependent ℝ v) : w.vol x v ≠ 0 := by
  set b := (basisOfLinearIndependentOfCardEqFinrank hv (by simp [w.finrank_eq]))
  intro h0
  have hb : ∀ u : Fin 3 → E, w.vol x u = 0 := fun u => by
    rw [(w.vol x).eq_smul_basis_det b, coe_basisOfLinearIndependentOfCardEqFinrank, h0]
    simp
  have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, by rw [w.finrank_eq]; norm_num⟩⟩
  set c := (finBasis ℝ E).adjustToOrientation (o.orient x)
  have := w.vol_pos x c (by
    rw [← show c.orientation = o.orient x from Basis.orientation_adjustToOrientation _ _]
    exact isPositiveFrame_orientation_self c)
  linarith [hb fun i => c (i.cast w.finrank_eq.symm)]

end TurnForms

/-- The inner product in which a basis is orthonormal. -/
private def basisGram {n : ℕ} (b : Basis (Fin n) ℝ E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  ∑ k, (b.coord k).smulRight (b.coord k)

omit [FiniteDimensional ℝ E] in
/-- The Gram form of a basis in coordinates. -/
private lemma basisGram_apply {n : ℕ} (b : Basis (Fin n) ℝ E) (u v : E) :
    basisGram b u v = ∑ k, b.coord k u * b.coord k v := by
  simp [basisGram, LinearMap.sum_apply]

/-- On an oriented three-manifold the forms that measure turning exist. -/
theorem nonempty_turnForms [T2Space M] [SecondCountableTopology M]
    (hE : finrank ℝ E = 3) (o : ManifoldOrientation I M) : Nonempty (TurnForms o) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hn : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, by rw [hE]; norm_num⟩⟩
  let b : M → Basis (Fin (finrank ℝ E)) ℝ E := fun i =>
    (finBasis ℝ E).adjustToOrientation (o.orient i)
  have hb : ∀ i, (b i).orientation = o.orient i := fun i =>
    Basis.orientation_adjustToOrientation _ _
  have hloc : ∀ i, ∃ U ⊆ (chartAt H i).source, IsOpen U ∧ i ∈ U ∧ ∀ y ∈ U,
      PreservesOrientation (tangentCoordChange I y i y).toLinearMap (o.orient y) (o.orient i) :=
    fun i => by
      obtain ⟨U, hU, hUo, hiU⟩ := eventually_nhds_iff.1 ((o.eventually_preserves i).and
        ((chartAt H i).open_source.eventually_mem (mem_chart_source H i)))
      exact ⟨U, fun y hy => (hU y hy).2, hUo, hiU, fun y hy => (hU y hy).1⟩
  choose U hUs hUo hiU hUp using hloc
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hUo
    fun y _ => mem_iUnion.2 ⟨y, hiU y⟩
  let T : M → M → E →ₗ[ℝ] E := fun y i => (tangentCoordChange I y i y).toLinearMap
  let D : M → E [⋀^Fin 3]→ₗ[ℝ] ℝ := fun i => (b i).det.domDomCongr (finCongr hE)
  let g : M → M → E →ₗ[ℝ] E →ₗ[ℝ] ℝ := fun y i => (basisGram (b i)).compl₁₂ (T y i) (T y i)
  let f : M → M → E [⋀^Fin 3]→ₗ[ℝ] ℝ := fun y i => (D i).compLinearMap (T y i)
  have hfin : ∀ y, (support fun i => ρ i y).Finite := fun y => ρ.locallyFinite.point_finite y
  have hgfin : ∀ y, (support fun i => ρ i y • g y i).Finite := fun y =>
    (hfin y).subset (support_smul_subset_left (fun i => ρ i y) _)
  have hffin : ∀ y, (support fun i => ρ i y • f y i).Finite := fun y =>
    (hfin y).subset (support_smul_subset_left (fun i => ρ i y) _)
  have hgram : ∀ y a c, (∑ᶠ i, ρ i y • g y i) a c =
      ∑ᶠ i, ρ i y * ∑ k, (b i).coord k (T y i a) * (b i).coord k (T y i c) := fun y a c => by
    rw [finsum_eq_sum _ (hgfin y), finsum_eq_sum_of_support_subset _ (s := (hgfin y).toFinset)]
    · simp [g, basisGram_apply]
    · intro i hi
      rw [Finite.coe_toFinset]
      refine fun h0 => hi ?_
      have := congrArg (fun q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ => q a c) h0
      simpa [g, basisGram_apply] using this
  have hvol : ∀ y (a : Fin 3 → E), (∑ᶠ i, ρ i y • f y i) a =
      ∑ᶠ i, ρ i y * D i fun j => T y i (a j) := fun y a => by
    rw [finsum_eq_sum _ (hffin y), finsum_eq_sum_of_support_subset _ (s := (hffin y).toFinset)]
    · exact map_sum (AddMonoidHom.mk' (fun q : E [⋀^Fin 3]→ₗ[ℝ] ℝ => q a) fun _ _ => rfl) _ _
    · intro i hi
      rw [Finite.coe_toFinset]
      refine fun h0 => hi ?_
      exact congrArg (fun q : E [⋀^Fin 3]→ₗ[ℝ] ℝ => q a) h0
  have hpos : ∀ y (φ : M → ℝ), (∀ i, y ∈ U i → 0 < φ i) → 0 < ∑ᶠ i, ρ i y * φ i := by
    intro y φ hφ
    obtain ⟨j, hj⟩ := ρ.exists_pos (mem_univ y)
    have hsub : ∀ i, 0 < ρ i y → y ∈ U i := fun i hi =>
      hρ i (subset_closure (show y ∈ support (ρ i) from hi.ne'))
    refine finsum_pos (fun i => ?_) ⟨j, mul_pos hj (hφ j (hsub j hj))⟩
      ((hfin y).subset (support_mul_subset_left (fun i => ρ i y) _))
    rcases (ρ.nonneg i y).eq_or_lt with h0 | h0
    · simp [← h0]
    · exact (mul_pos h0 (hφ i (hsub i h0))).le
  have hcomp : ∀ (x y i : M) (a : E), y ∈ (chartAt H x).source → y ∈ (chartAt H i).source →
      tangentCoordChange I y i y (tangentCoordChange I x y y a) =
        tangentCoordChange I x i y a := fun x y i a hx hi => by
    simp only [← extChartAt_source I] at hx hi
    exact tangentCoordChange_comp ⟨⟨hx, mem_extChartAt_source y⟩, hi⟩
  have hcont : ∀ x (φ : M → M → ℝ),
      (∀ i, x ∈ U i → ContinuousAt (φ i) x) → ContinuousAt (fun y => ∑ᶠ i, ρ i y * φ i y) x := by
    intro x φ hφ
    obtain ⟨K, hKfin⟩ := ρ.exists_finset_nhds x
    refine ContinuousAt.congr (f := fun y => ∑ i ∈ K, ρ i y * φ i y) ?_ ?_
    swap
    · filter_upwards [hKfin] with y hy
      exact (finsum_eq_sum_of_support_subset _ ((support_mul_subset_left (fun i => ρ i y)
          _).trans hy.2)).symm
    · exact tendsto_finsetSum _ fun i _ => by
        by_cases hx : x ∈ tsupport (ρ i)
        · exact ((ρ i).continuous.continuousAt).mul (hφ i (hρ i hx))
        · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
  have hT : ∀ x i a, x ∈ U i → ContinuousAt (fun y => T y i (tangentCoordChange I x y y a)) x := by
    intro x i a hx
    have hopen := ((chartAt H x).open_source.inter (chartAt H i).open_source).mem_nhds
      ⟨mem_chart_source H x, hUs i hx⟩
    refine (((continuousOn_tangentCoordChange x i).continuousAt ?_).clm_apply
      continuousAt_const).congr ?_ (f := fun y => tangentCoordChange I x i y a)
    · simpa only [extChartAt_source] using hopen
    · filter_upwards [hopen] with y hy
      exact (hcomp x y i a hy.1 hy.2).symm
  refine ⟨{
    gram := fun y => ∑ᶠ i, ρ i y • g y i
    vol := fun y => ∑ᶠ i, ρ i y • f y i
    finrank_eq := hE
    gram_comm := fun y a c => by simp only [hgram, mul_comm]
    gram_pos := fun y a ha => ?_
    vol_pos := fun y v hv => ?_
    continuousAt_gram := fun x a c => ?_
    continuousAt_vol := fun x a => ?_ }⟩
  · rw [hgram]
    refine hpos y _ fun i hi => ?_
    have h0 : T y i a ≠ 0 := fun h0 => ha <| (hUp i y hi).bijective.1 (by simpa [T] using h0)
    obtain ⟨k, hk⟩ : ∃ k, (b i).coord k (T y i a) ≠ 0 := by
      by_contra hn
      push Not at hn
      exact h0 ((b i).forall_coord_eq_zero_iff.1 hn)
    exact Finset.sum_pos' (fun k _ => mul_self_nonneg _)
      ⟨k, Finset.mem_univ k, mul_self_pos.2 hk⟩
  · rw [hvol]
    refine hpos y _ fun i hi => ?_
    obtain ⟨h, hiff⟩ := hUp i y hi
    have h1 := (hiff v).1 hv
    rw [← hb i, Basis.isPositiveFrame_orientation] at h1
    exact lt_of_lt_of_eq h1 (congrArg (b i).det (funext fun j => by simp [T, frameMap]))
  · simp only [hgram]
    exact hcont x _ fun i hi => tendsto_finsetSum _ fun k _ =>
      (((b i).coord k).continuous_of_finiteDimensional.continuousAt.comp (hT x i a hi)).mul
        (((b i).coord k).continuous_of_finiteDimensional.continuousAt.comp (hT x i c hi))
  · simp only [hvol]
    refine hcont x _ fun i hi => ?_
    have hc : Continuous fun a : Fin 3 → E => D i a := by
      simp only [D, AlternatingMap.domDomCongr_apply, Basis.det_apply]
      refine Continuous.matrix_det (continuous_matrix fun r j => ?_)
      exact ((b i).coord r).continuous_of_finiteDimensional.comp (continuous_apply _)
    exact hc.continuousAt.comp (tendsto_pi_nhds.2 fun j => hT x i (a j) hi)

end Canon.Skein
