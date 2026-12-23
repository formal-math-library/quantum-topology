/-
The components of the doubly cut surface lying in one of the original sides.
-/
import Canon.Bridge.Proofs.CassonGordon.Dichotomy
import Canon.Bridge.Proofs.Waldhausen.SphereScars
import Canon.Bridge.Proofs.Waldhausen.Sweep.SurfaceClasses
import Canon.StandardForms.CassonGordon.Proofs.CutSigns

/-!
# The components in one original side

A component of the doubly cut surface of a splitting lies in an original side exactly when it misses
the slabs of the system of the other side.  Such a component lies in the edge of a side cut along
one system, whose fundamental groups are free, so it is a sphere when the doubly cut surface
injects; conversely, unless the splitting is reducible, a sphere component has caps of one system
only.

## Main results

* `StandardForms.CassonGordon.disjoint_slabs_right_iff`,
  `StandardForms.CassonGordon.disjoint_slabs_left_iff`
* `StandardForms.CassonGordon.subset_side_iff_sphere`
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise WaldhausenSphere
open scoped Manifold ContDiff

noncomputable section

namespace StandardForms.CassonGordon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h f₀ : N → ℝ}

/-- A cap has a point on the open side. -/
theorem exists_mem_cap_pos (D : DiscSystem h) (i : Fin D.card) (b : Bool) :
    ∃ x ∈ D.cap i b, 0 < h x := by
  set τ := D.height i
  obtain ⟨σ, ⟨hσ0, hστ⟩, hσ1, -⟩ := exists_capCentre (D.height_pos i)
  set t : ℝ := bif b then σ else -σ
  have ht : |t| = σ := by cases b <;> simp [t, abs_of_pos hσ0]
  have hdrop : capDrop τ t = 1 := by cases b <;> simp [t, τ, hσ1, capDrop_neg]
  have hslab : ((0 : ℂ), t) ∈ slab τ := by
    refine ⟨mem_closedBall_self ?_, abs_le.1 (ht.trans_le hστ.le)⟩
    linarith [D.height_pos i]
  refine ⟨D.chart i ((0 : ℂ), t), ⟨_, ⟨hslab, ?_, ?_⟩, rfl⟩, ?_⟩
  · rw [handleModel_eq_capDrop, hdrop, norm_zero]
    ring
  · cases b <;> simp [sheet, t, hσ0]
  · exact ((D.isMeridianChart i).pos_iff _ (D.slab_subset i hslab)).2 (by simp)

variable {P : SystemPair f₀ h} (C : PairCut P)

/-- A point of the doubly cut surface off the second slabs lies above or on the surface, and the
first cut vanishes at it. -/
theorem nonneg_of_notMem_right {x : N} (hx : C.g x = 0) (hR : x ∉ P.right.slabs) :
    0 ≤ h x ∧ C.g₁ x = 0 := by
  refine ⟨?_, (C.eq_zero_iff x hR).1 hx⟩
  rcases C.zeros_eq.subset hx with (h' | h') | h'
  · exact (show h x = 0 from h'.1).ge
  · obtain ⟨i, b, hib⟩ := mem_iUnion₂.1 (P.left.iUnion_cap.ge h')
    exact P.left.cap_subset_nonneg i b hib
  · exact absurd h'.2 hR

/-- A point of the doubly cut surface off the first slabs lies below or on the surface, and the
second cut vanishes at it. -/
theorem nonpos_of_notMem_left {x : N} (hx : C.g x = 0) (hL : x ∉ P.left.slabs) :
    h x ≤ 0 ∧ C.g₂ x = 0 := by
  refine ⟨?_, neg_eq_zero.1
    ((C.isCut_left'.eq_zero_iff x (C.left'_slabs.symm ▸ hL)).1 hx)⟩
  rcases C.zeros_eq.subset hx with (h' | h') | h'
  · exact (show h x = 0 from h'.1).le
  · exact absurd h'.2 hL
  · obtain ⟨i, b, hib⟩ := mem_iUnion₂.1 (P.right.iUnion_cap.ge h')
    exact neg_nonneg.1 (P.right.cap_subset_nonneg i b hib)

variable [T2Space N]

/-- A component of the doubly cut surface meeting the second slabs contains one of their caps. -/
theorem exists_cap_right {x₀ : N} (hR : ¬ Disjoint (connectedComponentIn {x | C.g x = 0} x₀)
    P.right.slabs) :
    ∃ i b, P.right.cap i b ⊆ connectedComponentIn {x | C.g x = 0} x₀ := by
  set T := {x | C.g x = 0}
  obtain ⟨x, hx, hxs⟩ := not_disjoint_iff.1 hR
  have hz : x ∈ P.right.zeros ∩ P.right.slabs := by
    rcases C.zeros_eq.subset (connectedComponentIn_subset T x₀ hx) with (h' | h') | h'
    exacts [absurd (Or.inr hxs) h'.2, absurd hxs (disjoint_left.1 C.disjoint_slabs h'.2), h']
  obtain ⟨i, b, hib⟩ := mem_iUnion₂.1 (P.right.iUnion_cap.ge hz)
  refine ⟨i, b, ?_⟩
  rw [connectedComponentIn_eq hx]
  exact (P.right.isPreconnected_cap i b).subset_connectedComponentIn hib fun y hy =>
    C.zeros_eq.superset (Or.inr (P.right.iUnion_cap.le (mem_iUnion₂.2 ⟨i, b, hy⟩)))

/-- A component of the doubly cut surface meeting the first slabs contains one of their caps. -/
theorem exists_cap_left {x₀ : N} (hL : ¬ Disjoint (connectedComponentIn {x | C.g x = 0} x₀)
    P.left.slabs) :
    ∃ i b, P.left.cap i b ⊆ connectedComponentIn {x | C.g x = 0} x₀ := by
  set T := {x | C.g x = 0}
  obtain ⟨x, hx, hxs⟩ := not_disjoint_iff.1 hL
  have hz : x ∈ P.left.zeros ∩ P.left.slabs := by
    rcases C.zeros_eq.subset (connectedComponentIn_subset T x₀ hx) with (h' | h') | h'
    exacts [absurd (Or.inl hxs) h'.2, h', absurd h'.2 (disjoint_left.1 C.disjoint_slabs hxs)]
  obtain ⟨i, b, hib⟩ := mem_iUnion₂.1 (P.left.iUnion_cap.ge hz)
  refine ⟨i, b, ?_⟩
  rw [connectedComponentIn_eq hx]
  exact (P.left.isPreconnected_cap i b).subset_connectedComponentIn hib fun y hy =>
    C.zeros_eq.superset (Or.inl (Or.inr (P.left.iUnion_cap.le (mem_iUnion₂.2 ⟨i, b, hy⟩))))

/-- **A component lies in the upper side** exactly when it misses the slabs of the lower one. -/
theorem disjoint_slabs_right_iff {x₀ : N} :
    Disjoint (connectedComponentIn {x | C.g x = 0} x₀) P.right.slabs ↔
      connectedComponentIn {x | C.g x = 0} x₀ ⊆ {x | 0 ≤ h x} := by
  constructor
  · exact fun hd x hx => (nonneg_of_notMem_right C (connectedComponentIn_subset _ _ hx :)
      (disjoint_left.1 hd hx)).1
  · intro hsub
    by_contra hR
    obtain ⟨i, b, hcap⟩ := exists_cap_right C hR
    obtain ⟨y, hy, hy0⟩ := exists_mem_cap_pos P.right i b
    exact (hsub (hcap hy) : 0 ≤ h y).not_gt (neg_pos.1 hy0)

/-- **A component lies in the lower side** exactly when it misses the slabs of the upper one. -/
theorem disjoint_slabs_left_iff {x₀ : N} :
    Disjoint (connectedComponentIn {x | C.g x = 0} x₀) P.left.slabs ↔
      connectedComponentIn {x | C.g x = 0} x₀ ⊆ {x | h x ≤ 0} := by
  constructor
  · exact fun hd x hx => (nonpos_of_notMem_left C (connectedComponentIn_subset _ _ hx :)
      (disjoint_left.1 hd hx)).1
  · intro hsub
    by_contra hL
    obtain ⟨i, b, hcap⟩ := exists_cap_left C hL
    obtain ⟨y, hy, hy0⟩ := exists_mem_cap_pos P.left i b
    exact (hsub (hcap hy) : h y ≤ 0).not_gt hy0

variable [CompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- A component of an injecting regular level on which a function with free groups above its zero
level vanishes is a sphere. -/
theorem nonempty_homeomorph_sphere_of_free {g k : N → ℝ} (o : ManifoldOrientation (𝓡 3) N)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) (hin : InjectsIn g univ)
    (hfree : ∀ x : {x // 0 ≤ k x}, IsFreeGroup (FundamentalGroup {x // 0 ≤ k x} x))
    {x₀ : N} (hx₀ : g x₀ = 0)
    (hk : ∀ x ∈ connectedComponentIn {y | g y = 0} x₀, k x = 0) :
    Nonempty (connectedComponentIn {y | g y = 0} x₀ ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  set Z := {y | g y = 0}
  set K := connectedComponentIn Z x₀
  have hKZ : K ⊆ Z := connectedComponentIn_subset _ _
  obtain ⟨n, hn⟩ := CassonGordon.exists_isOfType_component o hg hreg hx₀
  obtain ⟨D, Q, -, -, -, hQ, ⟨e⟩⟩ := hn
  obtain rfl := Finset.card_eq_zero.1 hQ
  let e' : ↥K ≃ₜ ↥(Surface.standard n) :=
    e.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))
  by_contra hns
  have hn1 : 1 ≤ n := by
    by_contra hn0
    obtain rfl : n = 0 := by omega
    exact hns ⟨e'.trans (Homeomorph.setCongr Surface.standard_zero_eq_sphere)⟩
  obtain ⟨s⟩ := Surface.nonempty_homeomorph_closedModel_standard n
  obtain ⟨γ, hγ, hjγ⟩ := Sweep.exists_essential_loop hn1 (e'.trans s.symm) hfree
    ⟨fun y : ↥K => ⟨y.1, (hk y.1 y.2).ge⟩, continuous_subtype_val.subtype_mk _⟩
  -- the singular disc of the side gives one in the level
  obtain ⟨F, hF, -, hFγ⟩ := (nullhomotopic_iff_exists_disc (Z := {x | 0 ≤ k x}) _).1 hjγ
  let δ : C(Circle, {x // g x = 0}) :=
    ⟨fun u => ⟨(γ u).1, hKZ (γ u).2⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  obtain ⟨G, hG, hGZ, hGδ⟩ := (nullhomotopic_iff_exists_disc (Z := Z) δ).1
    (hin F δ hF (mapsTo_univ _ _) fun u => (hFγ u).symm)
  refine hγ ((nullhomotopic_iff_exists_disc (Z := K) γ).2 ⟨G, hG, fun z hz => ?_, hGδ⟩)
  have h1 : ((1 : Circle) : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  rw [show K = connectedComponentIn Z (G (1 : Circle)) from
    connectedComponentIn_eq ((hGδ 1).symm ▸ (γ 1).2)]
  exact ((convex_closedBall (0 : ℂ) 1).isPreconnected.image G hG).subset_connectedComponentIn
    (mem_image_of_mem G h1) (hGZ.image_subset) (mem_image_of_mem G hz)

/-- **The removed components are the spheres.**  When the doubly cut surface injects and the
splitting is not reducible, a component of it lies in one of the two sides exactly when it is a
sphere. -/
theorem subset_side_iff_sphere (o : ManifoldOrientation (𝓡 3) N) (hh : IsFreeSplitting h)
    (hr : ¬ IsReducible h) (hE₁ : CassonGordon.EssentialRims P.left)
    (hE₂ : CassonGordon.EssentialRims P.right) (hin : InjectsIn C.g univ) {x₀ : N}
    (hx₀ : C.g x₀ = 0) :
    (connectedComponentIn {x | C.g x = 0} x₀ ⊆ {x | 0 ≤ h x} ∨
        connectedComponentIn {x | C.g x = 0} x₀ ⊆ {x | h x ≤ 0}) ↔
      Nonempty (connectedComponentIn {x | C.g x = 0} x₀ ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [← disjoint_slabs_right_iff C, ← disjoint_slabs_left_iff C]
  constructor
  · rintro (hd | hd)
    · exact nonempty_homeomorph_sphere_of_free o C.isCut_left'.contMDiff C.isCut_left'.regular hin
        (P.left.isFreeGroup_of_isCut hh.contMDiff hh.regular hh.isFreeGroup_nonneg C.isCut_left)
        hx₀ fun x hx => (nonneg_of_notMem_right C (connectedComponentIn_subset _ _ hx :)
          (disjoint_left.1 hd hx)).2
    · exact nonempty_homeomorph_sphere_of_free o C.isCut_left'.contMDiff C.isCut_left'.regular hin
        (P.right.isFreeGroup_of_isCut hh.neg.contMDiff hh.neg.regular hh.neg.isFreeGroup_nonneg
          C.isCut_right)
        hx₀ fun x hx => (nonpos_of_notMem_left C (connectedComponentIn_subset _ _ hx :)
          (disjoint_left.1 hd hx)).2
  · rintro ⟨φ⟩
    by_contra hc
    rw [not_or] at hc
    obtain ⟨i, b, hi⟩ := exists_cap_left C hc.2
    obtain ⟨j, c, hj⟩ := exists_cap_right C hc.1
    obtain ⟨β, hβ, hβA, hβB⟩ := exists_band_of_mixed_sphere hh.contMDiff hh.regular P.left P.right
      C.disjoint_slabs C.isCut_left'.contMDiff C.isCut_left'.regular C.zeros_eq hx₀ φ hi hj
      (hE₁ i) (hE₂ j)
    exact hr ⟨β, hβ, hβA.mono fun y hy => hy.2, hβB⟩

end StandardForms.CassonGordon
