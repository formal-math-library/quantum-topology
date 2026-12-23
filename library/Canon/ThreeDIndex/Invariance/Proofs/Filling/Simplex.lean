/-
Positions as functions on a numbered simplex.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Filling.Slim

/-!
# Positions on a simplex

For a numbering of the vertices of a tetrahedron the position is a function of the barycentric
coordinates. It is built from linear functions by maxima and minima, so it is continuous,
positively homogeneous and straight at every point, in particular it goes straight into the
corners. The group carries positions along.

## Main definitions

* `SpineCalculus.Filling.weightsOf`: the weights of coordinates in a numbering.

## Main results

* `SpineCalculus.Filling.Layout.IsEquivariant.position_rep`: positions move along.
* `SpineCalculus.Filling.Layout.continuous_and_isStraightAt_position`: continuity, straightness.
* `SpineCalculus.Filling.Layout.exists_corner`: the straight corners of one simplex.
-/

noncomputable section

open Set Hyperbolic Hyperbolic.SiteCells
open Finsupp (linearCombination)
open scoped Topology

namespace SpineCalculus.Filling

variable {ι : Type*}

/-- The weights of barycentric coordinates in the numbering `v` of the vertices. -/
def weightsOf (v : Fin 4 → ι) : (Fin 4 → ℝ) →ₗ[ℝ] ι →₀ ℝ :=
  ∑ i, Finsupp.lsingle (v i) ∘ₗ LinearMap.proj i

/-- The weights as a sum over the vertices. -/
theorem weightsOf_eq_sum (v : Fin 4 → ι) (x : Fin 4 → ℝ) :
    weightsOf v x = ∑ i, Finsupp.single (v i) (x i) := by
  simp [weightsOf, LinearMap.sum_apply]

/-- The weights at the vertices are the coordinates. -/
theorem weightsOf_apply {v : Fin 4 → ι} (hv : Function.Injective v) (x : Fin 4 → ℝ) (i : Fin 4) :
    weightsOf v x (v i) = x i := by
  classical
  simp [weightsOf_eq_sum, Finsupp.finsetSum_apply, Finsupp.single_apply, hv.eq_iff]

/-- Coordinates that are not negative give weights on the vertices. -/
theorem isWeights_weightsOf [DecidableEq ι] (v : Fin 4 → ι) {x : Fin 4 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    IsWeights (Finset.univ.image v) (weightsOf v x) := by
  rw [weightsOf_eq_sum]
  exact Finset.sum_induction _ (IsWeights _) (fun _ _ => IsWeights.add) ⟨fun _ => le_rfl, by simp⟩
    fun i _ => isWeights_single (Finset.mem_image_of_mem v (Finset.mem_univ i)) (hx i)

/-- The weights of a vertex. -/
theorem weightsOf_single (v : Fin 4 → ι) (i : Fin 4) (r : ℝ) :
    weightsOf v (Pi.single i r) = Finsupp.single (v i) r := by
  rw [weightsOf_eq_sum, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- Permuted numberings and coordinates give the same weights. -/
theorem weightsOf_comp_perm (v : Fin 4 → ι) (π : Equiv.Perm (Fin 4)) (x : Fin 4 → ℝ) :
    weightsOf (v ∘ π) (x ∘ π) = weightsOf v x := by
  rw [weightsOf_eq_sum, weightsOf_eq_sum]
  exact Equiv.sum_comp π fun i => Finsupp.single (v i) (x i)

/-- Numberings moved by a group give moved weights. -/
theorem mapDomain_weightsOf {G : Type*} [SMul G ι] (g : G) (v : Fin 4 → ι) (x : Fin 4 → ℝ) :
    (weightsOf v x).mapDomain (g • ·) = weightsOf (fun i => g • v i) x := by
  rw [weightsOf_eq_sum, weightsOf_eq_sum, Finsupp.mapDomain_finsetSum]
  simp [Finsupp.mapDomain_single]

namespace Layout.IsEquivariant

variable {G : Type*} [DecidableEq ι] [Group G] [MulAction G ι] {S : Sites ι} {ρ : S.Action G}
  {L : Layout ι} (hE : L.IsEquivariant ρ) (hL : IsLayout S L)

include hE hL

/-- **Positions move along.** -/
theorem position_rep (κ : ℝ) {u : Node ι} (hu : L.IsTet S u) (c : ι →₀ ℝ) (g : G) :
    L.position S κ (moveNode g u) (c.mapDomain (g • ·)) = ρ.rep g (L.position S κ u c) := by
  classical
  have hz := linearCombination_mapDomain_smul ρ g c
  rcases u with ⟨A, s⟩ | ⟨F, j⟩
  · have hb : L.bottoms S (A.image (g • ·)) = (L.bottoms S A).image (Finset.image (g • ·)) := by
      ext F
      rw [hL.mem_bottoms, Finset.mem_image]
      constructor
      · rintro ⟨hF, hFA⟩
        refine ⟨F.image (g⁻¹ • ·), hL.mem_bottoms.2 ⟨isTwoCell_image ρ hF _, ?_⟩, ?_⟩
        · rw [(hE.twoCell g⁻¹ F hF).1, hFA]
          simp [Finset.image_image, Function.comp_def]
        · simp [Finset.image_image, Function.comp_def]
      · rintro ⟨F₀, hF₀, rfl⟩
        obtain ⟨h1, rfl⟩ := hL.mem_bottoms.1 hF₀
        exact ⟨isTwoCell_image ρ h1 g, (hE.twoCell g F₀ h1).1⟩
    simp only [moveNode, Sum.map_inl, Prod.map, Layout.position, hz, hb, map_add, map_sum]
    rw [Finset.sum_image (Finset.image_injective (MulAction.injective g)).injOn]
    congr 1
    refine Finset.sum_congr rfl fun F hF => ?_
    obtain ⟨h1, -⟩ := hL.mem_bottoms.1 hF
    obtain ⟨hf, hd⟩ := hE.form_rep hL h1 g
    rw [Layout.push, Layout.push, map_smul, (hE.twoCell g F h1).2.2.1,
      hE.stackHeight_rep hL h1 g, hf, hd]
  · obtain ⟨-, -, h3, h4, -⟩ := hE.twoCell g F hu.1
    obtain ⟨-, hd⟩ := hE.form_rep hL hu.1 g
    have hh : flipHeight S.site frameBasis.det (L.flip (F.image (g • ·)) j)
        (L.dir S (F.image (g • ·))) (c.mapDomain (g • ·)) =
        flipHeight S.site frameBasis.det (L.flip F j) (L.dir S F) c := by
      rw [flipHeight, flipHeight, flipRatio_map (q := L.flip F j)
        (q' := L.flip (F.image (g • ·)) j) (hE.det_pos g).ne' (coneDet_map (ρ.rep g))
        (fun i => by rw [h4, ρ.rep_site]) hd, h4, h4,
        Finsupp.mapDomain_apply (MulAction.injective g),
        Finsupp.mapDomain_apply (MulAction.injective g)]
    show linearCombination ℝ S.site (c.mapDomain (g • ·)) + _ • L.dir S (F.image (g • ·)) = _
    simp only [id]
    rw [hz, h3, hh, hE.stackHeight_rep hL hu.1 g, hE.stackHeight_rep hL hu.1 g, hd]
    simp [Layout.position]

end Layout.IsEquivariant

namespace Layout

variable [DecidableEq ι] (L : Layout ι) (S : Sites ι)

/-- Positions are positively homogeneous. -/
theorem position_smul (κ : ℝ) (u : Node ι) (c : ι →₀ ℝ) {r : ℝ} (hr : 0 ≤ r) :
    L.position S κ u (r • c) = r • L.position S κ u c := by
  have hh : ∀ F k (z : Space), L.stackHeight S F k (r • z) = r * L.stackHeight S F k z :=
      fun F k z => by
    unfold Layout.stackHeight offset
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [thickness, highEnd, lowEnd, map_smul, smul_eq_mul, mul_div_assoc]
    rw [mul_max_of_nonneg _ _ hr, mul_zero, mul_sub, mul_max_of_nonneg _ _ hr, mul_zero,
      mul_min_of_nonneg _ _ hr, mul_neg]
  rcases u with ⟨A, s⟩ | ⟨F, j⟩
  · simp only [Layout.position, map_smul, smul_add, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [smul_smul, Layout.push, Layout.push, hh, map_smul, mul_max_of_nonneg _ _ hr, mul_zero,
      smul_eq_mul]
    congr 2
    ring
  · simp only [Layout.position, map_smul, smul_add, smul_smul, hh, flipHeight, Finsupp.smul_apply,
      smul_eq_mul, mul_div_assoc]
    rw [← mul_min_of_nonneg _ _ hr]
    congr 2
    ring

omit [DecidableEq ι] in
/-- The height of a stack is continuous. -/
theorem continuous_stackHeight (F : Finset ι) (k : ℕ) : Continuous (L.stackHeight S F k) := by
  unfold Layout.stackHeight offset
  exact continuous_finsetSum _ fun _ _ => continuous_thickness _ _ _ _

omit [DecidableEq ι] in
/-- The height of a stack is straight everywhere. -/
theorem isStraightAt_stackHeight (F : Finset ι) (k : ℕ) (p : Space) :
    IsStraightAt (L.stackHeight S F k) p := by
  unfold Layout.stackHeight offset
  exact IsStraightAt.finset_sum _ fun _ _ => isStraightAt_thickness _ _ _ _ _

/-- **Positions on a simplex are continuous and straight everywhere.** -/
theorem continuous_and_isStraightAt_position (κ : ℝ) (u : Node ι) (v : Fin 4 → ι) :
    Continuous (fun x => L.position S κ u (weightsOf v x)) ∧
      ∀ p, IsStraightAt (fun x => L.position S κ u (weightsOf v x)) p := by
  classical
  set Z : (Fin 4 → ℝ) →L[ℝ] Space :=
    LinearMap.toContinuousLinearMap (linearCombination ℝ S.site ∘ₗ weightsOf v) with hZ
  have hZ' : ∀ x, linearCombination ℝ S.site (weightsOf v x) = Z x := fun _ => rfl
  have hcoord : ∀ a : ι, ∃ P : (Fin 4 → ℝ) →ₗ[ℝ] ℝ, ∀ x, weightsOf v x a = P x := fun a =>
    ⟨Finsupp.lapply a ∘ₗ weightsOf v, fun _ => rfl⟩
  choose P hP using hcoord
  have hPc : ∀ a, Continuous (P a) := fun a => (P a).continuous_of_finiteDimensional
  have hheight : ∀ F k, Continuous (fun x => L.stackHeight S F k (Z x)) ∧
      ∀ p, IsStraightAt (fun x => L.stackHeight S F k (Z x)) p := fun F k =>
    ⟨(L.continuous_stackHeight S F k).comp Z.continuous,
      fun p => (L.isStraightAt_stackHeight S F k (Z p)).comp_linearMap⟩
  rcases u with ⟨A, s⟩ | ⟨F, j⟩
  · let N : Finset ι → (Fin 4 → ℝ) →ₗ[ℝ] ℝ := fun F =>
      (-(1 / 2) : ℝ) • (L.form S F ∘ₗ (Z : (Fin 4 → ℝ) →ₗ[ℝ] Space))
    have hpush : ∀ F, Continuous (fun x => L.push S κ F (Z x)) ∧
        ∀ p, IsStraightAt (fun x => L.push S κ F (Z x)) p := fun F => by
      have e : (fun x => L.push S κ F (Z x)) =
          fun x => max 0 (κ • L.stackHeight S F (L.len F) (Z x) + N F x) := by
        funext x
        simp [N, Layout.push, div_eq_inv_mul, sub_eq_add_neg]
      rw [e]
      have hc : Continuous fun x => κ • L.stackHeight S F (L.len F) (Z x) + N F x := by
        have h1 := (hheight F (L.len F)).1
        have h2 := (N F).continuous_of_finiteDimensional
        fun_prop
      exact ⟨continuous_const.max hc, fun p => (isStraightAt_const 0 p).max
        (((hheight F _).2 p).const_smul κ |>.add (isStraightAt_linearMap (N F) p))
        continuousAt_const hc.continuousAt⟩
    simp only [Layout.position, hZ']
    refine ⟨Z.continuous.add (continuous_finsetSum _ fun F _ => (hpush F).1.smul continuous_const),
      fun p => (isStraightAt_linearMap (Z : (Fin 4 → ℝ) →ₗ[ℝ] Space) p).add
        (IsStraightAt.finset_sum _ fun F _ => ?_)⟩
    exact ((hpush F).2 p).map (LinearMap.toSpanSingleton ℝ Space (L.dir S F))
  · have hflip : Continuous (fun x => flipHeight S.site frameBasis.det (L.flip F j) (L.dir S F)
        (weightsOf v x)) ∧ ∀ p, IsStraightAt (fun x => flipHeight S.site frameBasis.det (L.flip F j)
          (L.dir S F) (weightsOf v x)) p := by
      set r := (flipRatio S.site frameBasis.det (L.flip F j) (L.dir S F) 1)⁻¹
      have e : (fun x => flipHeight S.site frameBasis.det (L.flip F j) (L.dir S F) (weightsOf v x))
        =
          fun x => min (P (L.flip F j 3) x) ((r • P (L.flip F j 1)) x) := by
        funext x
        simp [flipHeight, hP, r, div_eq_inv_mul]
      rw [e]
      have hc := (r • P (L.flip F j 1)).continuous_of_finiteDimensional
      exact ⟨(hPc _).min hc, fun p => (isStraightAt_linearMap _ p).min
        (isStraightAt_linearMap _ p) (hPc _).continuousAt hc.continuousAt⟩
    have e : (fun x => L.position S κ (Sum.inr (F, j)) (weightsOf v x)) = fun x => Z x +
        (κ • (L.stackHeight S F (L.len F) (Z x) + (-1 : ℝ) • (L.stackHeight S F j (Z x) +
          flipHeight S.site frameBasis.det (L.flip F j) (L.dir S F) (weightsOf v x)))) •
            L.dir S F := by
      funext x
      simp [Layout.position, hZ', sub_eq_add_neg, add_comm]
    rw [e]
    have hc : Continuous fun x => κ • (L.stackHeight S F (L.len F) (Z x) + (-1 : ℝ) •
        (L.stackHeight S F j (Z x) +
          flipHeight S.site frameBasis.det (L.flip F j) (L.dir S F) (weightsOf v x))) := by
      have h1 := (hheight F (L.len F)).1
      have h2 := (hheight F j).1
      have h3 := hflip.1
      fun_prop
    refine ⟨Z.continuous.add (hc.smul continuous_const), fun p =>
      (isStraightAt_linearMap (Z : (Fin 4 → ℝ) →ₗ[ℝ] Space) p).add ?_⟩
    exact ((((hheight F _).2 p).add ((((hheight F j).2 p).add (hflip.2 p)).const_smul
      (-1 : ℝ))).const_smul κ).map (LinearMap.toSpanSingleton ℝ Space (L.dir S F))

variable {L S}

/-- **The straight corners of one simplex.** -/
theorem exists_corner (κ : ℝ) (u : Node ι) (v : Fin 4 → ι) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ a, ∀ x ∈ stdSimplex ℝ (Fin 4), 1 - θ ≤ x a → ∀ l ∈ Icc (0 : ℝ) 1,
      L.position S κ u (weightsOf v (l • x + (1 - l) • Pi.single a 1)) =
        l • L.position S κ u (weightsOf v x) +
          (1 - l) • L.position S κ u (weightsOf v (Pi.single a 1)) := by
  refine Filter.eventually_all.2 fun a => ?_
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((L.continuous_and_isStraightAt_position S κ u v).2 (Pi.single a 1))
  filter_upwards [Ioo_mem_nhdsGT hδ] with θ hθ x hx hxa l hl
  have hd : dist (x - Pi.single a 1) (0 : Fin 4 → ℝ) < δ := by
    rw [dist_zero_right]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hθ.1.le).2 fun b => ?_) hθ.2
    have hb1 : x b ≤ 1 := hx.2 ▸ Finset.single_le_sum (fun i _ => hx.1 i) (Finset.mem_univ b)
    rw [Real.norm_eq_abs, abs_le]
    rcases eq_or_ne b a with rfl | hb
    · rw [Pi.sub_apply, Pi.single_eq_same]
      constructor <;> linarith
    · have hsum := Finset.add_le_sum (fun i _ => hx.1 i) (Finset.mem_univ a) (Finset.mem_univ b)
        (Ne.symm hb)
      rw [hx.2] at hsum
      simp only [Pi.sub_apply, Pi.single_eq_of_ne hb, sub_zero]
      exact ⟨by linarith [hx.1 b, hθ.1], by linarith⟩
  have h := hball hd l hl
  simp only [add_sub_cancel] at h
  rw [show l • x + (1 - l) • Pi.single a (1 : ℝ) =
    Pi.single a 1 + l • (x - Pi.single a 1) by module, h]
  module

end Layout

end SpineCalculus.Filling
