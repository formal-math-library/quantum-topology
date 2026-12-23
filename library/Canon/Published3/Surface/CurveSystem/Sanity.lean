/-
Tests of curve systems, their complementary regions and their height functions.
-/
import Canon.Published3.Surface.CurveSystem
import Canon.Lemmas.Jordan.Eilenberg
import Canon.Lemmas.Surface.Curve

/-!
# Tests of curve systems, regions and height functions

The unit circle of the plane is a curve system, though no multicurve without trivial curves; it has
two complementary regions and a height function.  A figure eight is no curve system, and the
meridian of a torus has no height function.
-/

namespace Published3.CurveSystemSanity

open Set Filter Metric Surface
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {C D : Set X}

/-! ### Curve systems -/

/-- The empty set is a curve system. -/
theorem isCurveSystem_empty : IsCurveSystem (∅ : Set X) :=
  ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

/-- A simple closed curve is a curve system. -/
theorem isCurveSystem_of_isSimpleClosedCurve (h : IsSimpleClosedCurve C) : IsCurveSystem C :=
  ⟨1, fun _ => C, fun _ => h, fun _ _ h => absurd (Subsingleton.elim _ _) h,
    (iUnion_const C).symm⟩

/-- Two disjoint curve systems form a curve system. -/
theorem isCurveSystem_union (hC : IsCurveSystem C) (hD : IsCurveSystem D) (h : Disjoint C D) :
    IsCurveSystem (C ∪ D) := by
  obtain ⟨m, c, hc, hcc, rfl⟩ := hC
  obtain ⟨n, d, hd, hdd, rfl⟩ := hD
  have hcd (i j) : Disjoint (c i) (d j) := h.mono (subset_iUnion c i) (subset_iUnion d j)
  refine ⟨m + n, Fin.append c d, Fin.addCases (fun i => by simpa using hc i)
    fun i => by simpa using hd i, fun i j hij => ?_, ?_⟩
  · induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Function.onFun, Fin.append_left, Fin.append_right]
    · exact hcc fun e => hij (congrArg _ e)
    · exact hcd _ _
    · exact (hcd _ _).symm
    · exact hdd fun e => hij (congrArg _ e)
  · rw [← finSumFinEquiv.surjective.iUnion_comp, iUnion_sum]
    simp

/-- The multicurves of skein theory, none of whose curves bounds a disc, are curve systems. -/
theorem isCurveSystem_of_isMulticurve (h : IsMulticurve C) : IsCurveSystem C := by
  obtain ⟨n, c, hc, hcc, rfl⟩ := h
  exact ⟨n, c, fun i => (hc i).1, hcc, rfl⟩

/-- The unit circle of the plane bounds a disc.  It is a curve system, but no multicurve in the
sense of skein theory. -/
theorem isCurveSystem_circle :
    IsCurveSystem (sphere (0 : ℂ) 1) ∧ ¬ IsMulticurve (sphere (0 : ℂ) 1) :=
  ⟨isCurveSystem_of_isSimpleClosedCurve isSimpleClosedCurve_unit_circle,
    not_isMulticurve_unit_circle⟩

/-- A connected curve system is a single simple closed curve. -/
theorem isSimpleClosedCurve_of_isConnected [T2Space X] (h : IsCurveSystem C) (hC : IsConnected C) :
    IsSimpleClosedCurve C := by
  obtain ⟨n, c, hc, hcc, rfl⟩ := h
  obtain ⟨x, hx⟩ := hC.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  have hcl (j) : IsClosed (c j) := (hc j).isCompact.isClosed
  have hd : Disjoint (c i) (⋃ j : {j // j ≠ i}, c j) :=
    disjoint_iUnion_right.2 fun j => hcc j.2.symm
  have hu : (⋃ j, c j) = c i ∪ ⋃ j : {j // j ≠ i}, c j := by
    ext y
    simp only [mem_iUnion, mem_union, Subtype.exists, exists_prop]
    refine ⟨?_, fun h => h.elim (fun h => ⟨i, h⟩) fun ⟨j, _, hj⟩ => ⟨j, hj⟩⟩
    rintro ⟨j, hj⟩
    rcases eq_or_ne j i with rfl | e
    exacts [Or.inl hj, Or.inr ⟨j, e, hj⟩]
  have hs : (⋃ j, c j) ⊆ c i := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hC.isPreconnected _ _ (hcl i)
      (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => hcl j) hu.subset
      (by rw [hd.inter_eq, inter_empty]) with h | h
    · exact h
    · exact absurd (h hx) (disjoint_left.1 hd hi)
  rw [hs.antisymm (subset_iUnion c i)]
  exact hc i

/-- The union of a meridian and a longitude of the torus, a figure eight, is no curve system. -/
theorem not_isCurveSystem_figureEight :
    ¬ IsCurveSystem {p : Circle × Circle | p.1 = 1 ∨ p.2 = 1} := fun h =>
  not_isSimpleClosedCurve_torus_figure_eight <| isSimpleClosedCurve_of_isConnected h <|
    IsConnected.union ⟨(1, 1), rfl, rfl⟩ isSimpleClosedCurve_torus_longitude.isConnected
      isSimpleClosedCurve_torus_meridian.isConnected

/-! ### Complementary regions -/

/-- The regions cover the complement. -/
theorem sUnion_complementaryRegions (C : Set X) : ⋃₀ complementaryRegions C = Cᶜ := by
  refine Subset.antisymm ?_ fun x hx => ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩
  rintro x ⟨_, ⟨y, -, rfl⟩, hx⟩
  exact connectedComponentIn_subset _ _ hx

/-- Distinct regions are disjoint. -/
theorem pairwiseDisjoint_complementaryRegions (C : Set X) :
    (complementaryRegions C).PairwiseDisjoint id := by
  rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ h
  exact disjoint_left.2 fun z hx hy =>
    h ((connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm)

/-- Every region is connected. -/
theorem isConnected_of_mem_complementaryRegions {R : Set X} (h : R ∈ complementaryRegions C) :
    IsConnected R := by
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩

/-- A connected open piece of the complement whose rest is open is a region. -/
theorem connectedComponentIn_eq_of_isOpen {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : Disjoint U V) (hC : Cᶜ = U ∪ V) (hc : IsPreconnected U) {x : X} (hx : x ∈ U) :
    connectedComponentIn Cᶜ x = U := by
  have hxC : x ∈ Cᶜ := hC ▸ Or.inl hx
  refine Subset.antisymm ?_ (hc.subset_connectedComponentIn hx (hC ▸ subset_union_left))
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV hUV
    (hC ▸ connectedComponentIn_subset _ _) ⟨x, mem_connectedComponentIn hxC, hx⟩

/-- The complement of the unit circle of the plane is made of the two sides. -/
theorem compl_circle : (sphere (0 : ℂ) 1)ᶜ = ball 0 1 ∪ (closedBall 0 1)ᶜ := by
  ext z
  simp only [mem_compl_iff, mem_sphere, mem_union, mem_ball, mem_closedBall, not_le]
  exact ne_iff_lt_or_gt

/-- The unit circle of the plane has two complementary regions, the open disc and the outside. -/
theorem complementaryRegions_circle :
    complementaryRegions (sphere (0 : ℂ) 1) = {ball 0 1, (closedBall 0 1)ᶜ} := by
  have hd : Disjoint (ball (0 : ℂ) 1) (closedBall 0 1)ᶜ :=
    disjoint_compl_right.mono_left ball_subset_closedBall
  have h₁ {x : ℂ} (hx : x ∈ ball 0 1) := connectedComponentIn_eq_of_isOpen isOpen_ball
    isClosed_closedBall.isOpen_compl hd compl_circle (convex_ball 0 1).isPreconnected hx
  have h₂ {x : ℂ} (hx : x ∈ (closedBall 0 1)ᶜ) := connectedComponentIn_eq_of_isOpen
    isClosed_closedBall.isOpen_compl isOpen_ball hd.symm (compl_circle.trans (union_comm _ _))
    (Jordan.isPreconnected_compl_closedBall 0 1) hx
  ext R
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [compl_circle] at hx
    exact hx.imp h₁ h₂
  · rintro (rfl | rfl)
    · exact ⟨0, by simp, h₁ (by simp)⟩
    · exact ⟨2, by simp, h₂ (by simp)⟩

/-! ### Height functions -/

/-- The image of a filter under a function `h` is the principal filter of a pair when `h` eventually
takes these two values only, and takes each of them frequently. -/
theorem map_eq_principal_iff {Y : Type*} {F : Filter Y} {h : Y → ℤ} {a b : ℤ} :
    map h F = 𝓟 {a, b} ↔
      (∀ᶠ y in F, h y = a ∨ h y = b) ∧ (∃ᶠ y in F, h y = a) ∧ ∃ᶠ y in F, h y = b := by
  refine ⟨fun e => ?_, fun ⟨h₁, h₂, h₃⟩ => le_antisymm (le_principal_iff.2 h₁) fun s hs => ?_⟩
  · have h₁ : ∀ᶠ y in F, h y = a ∨ h y = b := mem_map.1 (e ▸ mem_principal_self _)
    have h₂ (c : ℤ) (hc : c ∈ ({a, b} : Set ℤ)) : ∃ᶠ y in F, h y = c := fun hf => by
      have : ({c}ᶜ : Set ℤ) ∈ map h F := hf
      rw [e, mem_principal] at this
      exact this hc rfl
    exact ⟨h₁, h₂ a (by simp), h₂ b (by simp)⟩
  · rintro c (rfl | rfl)
    · obtain ⟨y, hy, hs⟩ := (h₂.and_eventually hs).exists
      exact hy ▸ hs
    · obtain ⟨y, hy, hs⟩ := (h₃.and_eventually hs).exists
      exact hy ▸ hs

/-- A height function is constant on every region. -/
theorem eq_of_isHeightFunction {h : ↥Cᶜ → ℤ} (hh : IsHeightFunction C h) {R : Set X}
    (hR : R ∈ complementaryRegions C) {x y : ↥Cᶜ} (hx : (x : X) ∈ R) (hy : (y : X) ∈ R) :
    h x = h y := by
  have hc : IsPreconnected (Subtype.val ⁻¹' R : Set ↥Cᶜ) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_of_subset]
    · exact (isConnected_of_mem_complementaryRegions hR).isPreconnected
    · rw [Subtype.range_coe]
      exact (subset_sUnion_of_mem hR).trans (sUnion_complementaryRegions C).subset
  exact hh.1.apply_eq_of_isPreconnected hc hx hy

/-- A constant function is no height function, unless there are no curves. -/
theorem not_isHeightFunction_const (hC : C.Nonempty) (k : ℤ) :
    ¬ IsHeightFunction C fun _ => k := by
  rintro ⟨-, h⟩
  obtain ⟨x, hx⟩ := hC
  obtain ⟨n, hn⟩ := h x hx
  obtain ⟨-, h₁, h₂⟩ := map_eq_principal_iff.1 hn
  obtain ⟨-, e₁⟩ := h₁.exists
  obtain ⟨-, e₂⟩ := h₂.exists
  omega

/-- The function that is one on the open unit disc and zero outside is a height function of the unit
circle. -/
theorem isHeightFunction_circle :
    IsHeightFunction (sphere (0 : ℂ) 1) fun z => if ‖(z : ℂ)‖ < 1 then 1 else 0 := by
  constructor
  · refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun z => ?_
    have hz : ‖(z : ℂ)‖ ≠ 1 := fun e => z.2 (by simpa using e)
    have hc : Continuous fun z : ↥(sphere (0 : ℂ) 1)ᶜ => ‖(z : ℂ)‖ :=
      continuous_norm.comp continuous_subtype_val
    rcases hz.lt_or_gt with h | h
    · filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h] with y hy
      simp [h, hy]
    · filter_upwards [continuousAt_const.eventually_lt hc.continuousAt h] with y hy
      simp [h.le, hy.le, not_lt.2]
  · intro x hx
    have hx' : ‖x‖ = 1 := by simpa using hx
    refine ⟨0, map_eq_principal_iff.2 ⟨.of_forall fun y => ?_, ?_, ?_⟩⟩
    · split_ifs <;> simp
    · have : x ∈ closure (closedBall (0 : ℂ) 1)ᶜ := by
        rw [closure_compl, interior_closedBall _ one_ne_zero]
        simp [hx']
      refine frequently_comap.2 ((mem_closure_iff_frequently.1 this).mono fun y hy => ?_)
      have hy' : 1 < ‖y‖ := by simpa using hy
      exact ⟨⟨y, by simpa using hy'.ne'⟩, rfl, if_neg hy'.not_gt⟩
    · have : x ∈ closure (ball (0 : ℂ) 1) := by
        rw [closure_ball _ one_ne_zero]
        simp [hx']
      refine frequently_comap.2 ((mem_closure_iff_frequently.1 this).mono fun y hy => ?_)
      have hy' : ‖y‖ < 1 := by simpa using hy
      exact ⟨⟨y, by simpa using hy'.ne⟩, rfl, if_pos hy'⟩

/-- The double of a height function is no height function, unless there are no curves. -/
theorem not_isHeightFunction_two_mul (hC : C.Nonempty) (h : ↥Cᶜ → ℤ) :
    ¬ IsHeightFunction C fun x => 2 * h x := by
  rintro ⟨-, hh⟩
  obtain ⟨x, hx⟩ := hC
  obtain ⟨n, hn⟩ := hh x hx
  obtain ⟨-, h₁, h₂⟩ := map_eq_principal_iff.1 hn
  obtain ⟨y, e₁⟩ := h₁.exists
  obtain ⟨z, e₂⟩ := h₂.exists
  have e₁ : 2 * h y = n := e₁
  have e₂ : 2 * h z = n + 1 := e₂
  omega

/-- The meridian of the torus does not separate it, so it has no height function. -/
theorem not_isHeightFunction_meridian (h : ↥{p : Circle × Circle | p.2 = 1}ᶜ → ℤ) :
    ¬ IsHeightFunction {p : Circle × Circle | p.2 = 1} h := by
  intro hh
  have hc : IsSimpleClosedCurve (univ : Set Circle) := ⟨id, .id, range_id⟩
  have hp : IsPreconnected ({p : Circle × Circle | p.2 = 1}ᶜ) := by
    convert hc.isConnected.isPreconnected.prod
      (hc.isConnected_diff_singleton (mem_univ 1)).isPreconnected
    ext p
    simp
  have : PreconnectedSpace ↥{p : Circle × Circle | p.2 = 1}ᶜ :=
    Subtype.preconnectedSpace hp
  have hk : h = fun _ => h ⟨(1, -1), Circle.neg_ne_self 1⟩ :=
    funext fun _ => hh.1.apply_eq_of_preconnectedSpace _ _
  rw [hk] at hh
  exact not_isHeightFunction_const (C := {p : Circle × Circle | p.2 = 1}) ⟨(1, 1), rfl⟩ _ hh

end Published3.CurveSystemSanity
