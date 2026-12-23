/-
The dual spine of the doubled tetrahedron in its truncation.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Connected
import Canon.Lemmas.SimplicialComplex.LinearBijOn
import Canon.Lemmas.Topology.SpineModels.TruncatedDoubleCollapse
import Canon.Lemmas.Topology.SpineModels.TruncatedDoubleManifold
import Canon.Models.SuspendedTetrahedronGraph
import Canon.Topology.PiecewiseLinear.Spine
import Canon.Topology.PiecewiseLinear.Spine.Witnesses.SpecialHomeomorph

/-!
# A special spine

The subcomplex on the barycentres in the truncated double of a tetrahedron is homeomorphic to the
suspended edge graph of a tetrahedron, and the truncated double collapses onto it.  So it is a
special spine with two vertices.

This file contains lemmas and one example.
-/

noncomputable section

open Set Topology SpineModel Geometry

namespace SpineModels.TruncatedDouble

/-- The two corners off an edge cell. -/
def offCorners : Fin 12 → Fin 4 × Fin 4 :=
  ![(2, 3), (1, 3), (1, 2), (0, 3), (0, 2), (0, 1), (0, 0), (1, 1), (2, 2), (3, 3), (0, 0), (0, 0)]

/-- The edge cell off two corners. -/
def edgeCell (a b : Fin 4) : Fin 12 :=
  ![![0, 5, 4, 3], ![5, 0, 2, 1], ![4, 2, 0, 0], ![3, 1, 0, 0]] a b

/-- The triangle cell without a corner. -/
def triangleCell (a : Fin 4) : Fin 12 :=
  ![6, 7, 8, 9] a

/-- The tetrahedra. -/
def topCell (u : Bool) : Fin 12 :=
  if u then 10 else 11

/-- Where the barycentre of a cell goes in the suspension. -/
def spot (S : Fin 12) : (Fin 3 → ℝ) × ℝ :=
  if rank S = 2 then (0, if S = 10 then 1 else -1)
  else ((1 / 2 : ℝ) • (tetrahedronCorner (offCorners S).1 + tetrahedronCorner (offCorners S).2), 0)

/-- The map to the suspension. -/
def toSuspension (x : Fin 12 × Option (Fin 4) → ℝ) : (Fin 3 → ℝ) × ℝ :=
  ∑ S, x (S, none) • spot S

/-- The weights at barycentres of a point of the suspension. -/
def ofSuspension (q : (Fin 3 → ℝ) × ℝ) : Fin 12 × Option (Fin 4) → ℝ
  | (_, some _) => 0
  | (S, none) =>
    if rank S = 0 then
      2 * min (TetrahedralCone.weight (offCorners S).1 q.1) (TetrahedralCone.weight (offCorners S).2 q.1)
    else if rank S = 1 then
      TetrahedralCone.weight (offCorners S).1 q.1 - ∑ l ∈ Finset.univ.erase (offCorners S).1,
        min (TetrahedralCone.weight (offCorners S).1 q.1) (TetrahedralCone.weight l q.1)
    else max (if S = 10 then q.2 else -q.2) 0

/-- A point on one chain of three cells. -/
def chainPoint (a b : Fin 4) (u : Bool) (α β γ : ℝ) : Fin 12 × Option (Fin 4) → ℝ :=
  fun v => (if v = (edgeCell a b, none) then β else 0) +
    (if v = (triangleCell a, none) then α else 0) + if v = (topCell u, none) then γ else 0

/-- The cells of a chain. -/
theorem chain_spec : ∀ a b : Fin 4, a ≠ b → ∀ u : Bool,
    rank (edgeCell a b) = 0 ∧ rank (triangleCell a) = 1 ∧ rank (topCell u) = 2 ∧
      below (edgeCell a b) (triangleCell a) ∧ below (triangleCell a) (topCell u) ∧
      below (edgeCell a b) (topCell u) ∧ offCorners (triangleCell a) = (a, a) ∧
      (offCorners (edgeCell a b) = (a, b) ∨ offCorners (edgeCell a b) = (b, a)) := by
  decide +kernel

/-- The cells of rank `0` are known by the corners off them, those of rank `1` by one. -/
theorem cell_ext : ∀ a b : Fin 4, a ≠ b → ∀ S : Fin 12,
    (rank S = 0 → (offCorners S).1 ≠ (offCorners S).2 ∧
      (((offCorners S).1 = a ∨ (offCorners S).1 = b) ∧
        ((offCorners S).2 = a ∨ (offCorners S).2 = b) → S = edgeCell a b)) ∧
    (rank S = 1 → ((offCorners S).1 = a ↔ S = triangleCell a)) ∧
    (rank S = 2 → S = 10 ∨ S = 11) := by
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- At most one cell of each rank occurs in a chain, and the chain has the standard form. -/
theorem exists_standard_chain :
    ∀ P T U : Option (Fin 12), (∀ S, P = some S → rank S = 0) → (∀ S, T = some S → rank S = 1) →
      (∀ S, U = some S → rank S = 2) →
      (∀ S R, P = some S → T = some R → below S R) →
      ∃ a b u, a ≠ b ∧ (∀ S, P = some S → S = edgeCell a b) ∧
        (∀ S, T = some S → S = triangleCell a) ∧ ∀ S, U = some S → S = topCell u := by
  decide +kernel

/-- Every point of the dual lies on a standard chain. -/
theorem exists_chainPoint {x : Fin 12 × Option (Fin 4) → ℝ} (hx : x ∈ (realise dual).space) :
    ∃ a b u α β γ, a ≠ b ∧ 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
      x = chainPoint a b u α β γ := by
  classical
  obtain ⟨h0, h1, hs⟩ := mem_space_realise_iff.1 hx
  have hc : ∀ v w, x v ≠ 0 → x w ≠ 0 → compatible v w = true := fun v w hv hw =>
    hs.2.1 v (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩) w
      (Finset.mem_filter.2 ⟨Finset.mem_univ w, hw⟩)
  have hnone : ∀ S i, x (S, some i) = 0 := fun S i => by
    by_contra h
    simpa using hs.2.2 _ (Finset.mem_filter.2 ⟨Finset.mem_univ (S, some i), h⟩)
  let pick : Fin 3 → Option (Fin 12) := fun r =>
    if h : ∃ S, rank S = r ∧ x (S, none) ≠ 0 then some h.choose else none
  have hp : ∀ r S, pick r = some S → rank S = r ∧ x (S, none) ≠ 0 := by
    intro r S h
    simp only [pick] at h
    split_ifs at h with hh
    cases h
    exact hh.choose_spec
  have hq : ∀ S, x (S, none) ≠ 0 → pick (rank S) = some S := by
    intro S hS
    have hh : ∃ T, rank T = rank S ∧ x (T, none) ≠ 0 := ⟨S, rfl, hS⟩
    simp only [pick, dif_pos hh, Option.some.injEq]
    have := hc _ _ hh.choose_spec.2 hS
    simp only [compatible, Bool.or_eq_true] at this
    exact rank_injective_of_below _ _ this hh.choose_spec.1
  obtain ⟨a, b, u, hab, hP, hT, hU⟩ := exists_standard_chain (pick 0) (pick 1) (pick 2)
    (fun S h => (hp 0 S h).1) (fun S h => (hp 1 S h).1) (fun S h => (hp 2 S h).1) fun S R hS hR => by
      have := hc _ _ (hp 0 S hS).2 (hp 1 R hR).2
      simp only [compatible, Bool.or_eq_true] at this
      rcases this with h | h
      · exact h
      · have hle := (below_spec R S h).2.1
        rw [(hp 0 S hS).1, (hp 1 R hR).1] at hle
        exact absurd hle (by decide)
  obtain ⟨r0, r1, r2, -⟩ := chain_spec a b hab u
  have hn01 : edgeCell a b ≠ triangleCell a := fun h => by rw [h, r1] at r0; exact absurd r0 (by decide)
  have hn02 : edgeCell a b ≠ topCell u := fun h => by rw [h, r2] at r0; exact absurd r0 (by decide)
  have hn12 : triangleCell a ≠ topCell u := fun h => by rw [h, r2] at r1; exact absurd r1 (by decide)
  have hx' : x = chainPoint a b u (x (triangleCell a, none)) (x (edgeCell a b, none))
      (x (topCell u, none)) := by
    funext v
    obtain ⟨S, _ | i⟩ := v
    · simp only [chainPoint, Prod.mk.injEq, and_true]
      by_cases hS : x (S, none) = 0
      · split_ifs <;> subst_vars <;> simp_all
      · have hk := hq S hS
        obtain h | h | h : rank S = 0 ∨ rank S = 1 ∨ rank S = 2 := by omega
        · obtain rfl := hP S (h ▸ hk); simp [hn01, hn02]
        · obtain rfl := hT S (h ▸ hk); simp [hn01.symm, hn12]
        · obtain rfl := hU S (h ▸ hk); simp [hn02.symm, hn12.symm]
    · simp [chainPoint, hnone]
  refine ⟨a, b, u, _, _, _, hab, h0 _, h0 _, h0 _, ?_, hx'⟩
  rw [hx'] at h1
  simp only [chainPoint, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  linarith

/-- A standard chain gives points of the dual. -/
theorem chainPoint_mem {a b : Fin 4} (hab : a ≠ b) (u : Bool) {α β γ : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (h : α + β + γ = 1) :
    chainPoint a b u α β γ ∈ (realise dual).space := by
  obtain ⟨-, -, -, h01, h12, h02, -, -⟩ := chain_spec a b hab u
  have hsupp : ∀ v, chainPoint a b u α β γ v ≠ 0 →
      v = (edgeCell a b, none) ∨ v = (triangleCell a, none) ∨ v = (topCell u, none) := fun v hv => by
    by_contra hno
    push Not at hno
    simp [chainPoint, hno] at hv
  refine mem_space_of_spec (fun v => ?_) ?_ (fun v w hv hw => ?_) fun v hv => ?_
  · simp only [chainPoint]
    split_ifs <;> linarith
  · simp only [chainPoint, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    linarith
  · have hrefl : ∀ S, below S S = true := fun S => by simp [below]
    rcases hsupp v hv with rfl | rfl | rfl <;> rcases hsupp w hw with rfl | rfl | rfl <;>
      simp [compatible, h01, h12, h02, hrefl]
  · rcases hsupp v hv with rfl | rfl | rfl <;> rfl

/-- The image of a point on a standard chain. -/
theorem toSuspension_chainPoint {a b : Fin 4} (hab : a ≠ b) (u : Bool) (α β γ : ℝ) :
    toSuspension (chainPoint a b u α β γ) =
      ((α + β / 2) • tetrahedronCorner a + (β / 2) • tetrahedronCorner b,
        if u then γ else -γ) := by
  obtain ⟨r0, r1, r2, -, -, -, ht, he⟩ := chain_spec a b hab u
  simp only [toSuspension, chainPoint, Prod.mk.injEq, and_true, add_smul, Finset.sum_add_distrib,
    ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [spot, r0, r1, r2, if_true, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, if_false, ht]
  refine Prod.ext ?_ ?_
  · rcases he with he | he <;> rw [he] <;> funext l <;> simp <;> ring
  · cases u <;> simp [topCell]

/-- The weights of a point on a standard chain come back. -/
theorem ofSuspension_toSuspension_chainPoint {a b : Fin 4} (hab : a ≠ b) (u : Bool) {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    ofSuspension (toSuspension (chainPoint a b u α β γ)) = chainPoint a b u α β γ := by
  obtain ⟨r0, r1, r2, -, -, -, ht, he⟩ := chain_spec a b hab u
  rw [toSuspension_chainPoint hab]
  funext v
  obtain ⟨S, _ | i⟩ := v
  swap
  · simp [ofSuspension, chainPoint]
  have hw := TetrahedralCone.weight_combination hab (by positivity : (0 : ℝ) ≤ α + β / 2)
    (by positivity : (0 : ℝ) ≤ β / 2)
  obtain ⟨hS0, hS1, hS2⟩ := cell_ext a b hab S
  simp only [ofSuspension, chainPoint, Prod.mk.injEq, and_true, hw]
  obtain h | h | h : rank S = 0 ∨ rank S = 1 ∨ rank S = 2 := by omega
  · have n1 : S ≠ triangleCell a := fun e => by rw [e, r1] at h; exact absurd h (by decide)
    have n2 : S ≠ topCell u := fun e => by rw [e, r2] at h; exact absurd h (by decide)
    obtain ⟨hne, heq⟩ := hS0 h
    simp only [h, if_true, n1, n2, if_false, add_zero]
    by_cases hS : S = edgeCell a b
    · subst hS
      have hmin : β / 2 ≤ α + β / 2 := by linarith
      rcases he with he | he <;> rw [he] <;> simp [hab, hab.symm, min_eq_left hmin, min_eq_right hmin] <;> ring
    · rw [if_neg hS]
      have hnot : ¬(((offCorners S).1 = a ∨ (offCorners S).1 = b) ∧
          ((offCorners S).2 = a ∨ (offCorners S).2 = b)) := fun hh => hS (heq hh)
      rw [not_and_or, not_or, not_or] at hnot
      rcases hnot with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> simp [e1, e2] <;> split_ifs <;> linarith
  · have n0 : S ≠ edgeCell a b := fun e => by rw [e, r0] at h; exact absurd h (by decide)
    have n2 : S ≠ topCell u := fun e => by rw [e, r2] at h; exact absurd h (by decide)
    simp only [h, show (1 : Fin 3) ≠ 0 by decide, if_false, if_true, n0, n2, add_zero, zero_add]
    by_cases hS : (offCorners S).1 = a
    · rw [if_pos ((hS1 h).1 hS), hS, Finset.sum_eq_single_of_mem b
        (by simp [hab.symm]) fun l hl hlb => by
          rw [Finset.mem_erase] at hl
          simp [hl.1, hlb, hab]
          linarith]
      simp [hab, hab.symm]
      rw [min_eq_right (by linarith)]
      ring
    · rw [if_neg fun e => hS ((hS1 h).2 e)]
      by_cases hSb : (offCorners S).1 = b
      · rw [hSb, Finset.sum_eq_single_of_mem a (by simp [hab]) fun l hl hla => by
          rw [Finset.mem_erase] at hl
          simp [hl.1, hla, hab.symm]
          linarith]
        simp [hab, hab.symm, min_eq_left (show β / 2 ≤ α + β / 2 by linarith)]
      · rw [Finset.sum_eq_zero fun l _ => by simp [hS, hSb]; split_ifs <;> linarith]
        simp [hS, hSb]
  · have n0 : S ≠ edgeCell a b := fun e => by rw [e, r0] at h; exact absurd h (by decide)
    have n1 : S ≠ triangleCell a := fun e => by rw [e, r1] at h; exact absurd h (by decide)
    simp only [h, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, if_false, n0, n1,
      zero_add]
    rcases hS2 h with rfl | rfl <;> cases u <;> simp [topCell, hγ]

/-- The map lands in the suspension. -/
theorem toSuspension_mem {x : Fin 12 × Option (Fin 4) → ℝ} (hx : x ∈ (realise dual).space) :
    toSuspension x ∈ SuspendedTetrahedronGraph.space := by
  obtain ⟨a, b, u, α, β, γ, hab, hα, hβ, hγ, h, rfl⟩ := exists_chainPoint hx
  rw [toSuspension_chainPoint hab]
  refine ⟨⟨a, b, hab, _, _, by positivity, by positivity, rfl⟩, ?_⟩
  rw [TetrahedralCone.norm_combination hab (by positivity) (by positivity)]
  cases u <;> simp [abs_of_nonneg hγ] <;> linarith

/-- The dual of the doubled tetrahedron is the suspended edge graph. -/
def dualHomeomorph : (realise dual).space ≃ₜ SuspendedTetrahedronGraph.space :=
  haveI : CompactSpace (realise dual).space := isCompact_iff_compactSpace.1
    (SimplicialComplex.isCompact_space_of_finite_faces (finite_faces_realise dual))
  Continuous.homeoOfEquivCompactToT2 (f :=
    { toFun := fun x => ⟨toSuspension x.1, toSuspension_mem x.2⟩
      invFun := fun q => ⟨ofSuspension q.1, by
        obtain ⟨α, β, γ, a, b, u, hab, hα, hβ, hγ, h, e⟩ := exists_eq q
        rw [e, ofSuspension_toSuspension_chainPoint hab u hα hβ hγ]
        exact chainPoint_mem hab u hα hβ hγ h⟩
      left_inv := fun x => by
        obtain ⟨a, b, u, α, β, γ, hab, hα, hβ, hγ, -, e⟩ := exists_chainPoint x.2
        refine Subtype.ext ?_
        simp only
        rw [e]
        exact ofSuspension_toSuspension_chainPoint hab u hα hβ hγ
      right_inv := fun q => by
        obtain ⟨α, β, γ, a, b, u, hab, hα, hβ, hγ, -, e⟩ := exists_eq q
        refine Subtype.ext ?_
        simp only
        rw [e, ofSuspension_toSuspension_chainPoint hab u hα hβ hγ] })
    (Continuous.subtype_mk (continuous_finsetSum _ fun S _ =>
      (((continuous_apply (S, none)).comp continuous_subtype_val).smul continuous_const)) _)
where
  /-- Every point of the suspension is the image of a point on a chain. -/
  exists_eq (q : SuspendedTetrahedronGraph.space) :
      ∃ (α β γ : ℝ) (a b : Fin 4) (u : Bool), a ≠ b ∧ 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
        (q : (Fin 3 → ℝ) × ℝ) = toSuspension (chainPoint a b u α β γ) := by
    obtain ⟨⟨x, z⟩, ⟨i, j, hij, c, d, hc, hd, hx⟩, hn⟩ := q
    simp only at hx hn
    subst hx
    rw [TetrahedralCone.norm_combination hij hc hd] at hn
    have hz := abs_nonneg z
    obtain ⟨a, b, c', d', hab, hd', hle, heq, hsum⟩ : ∃ (a b : Fin 4) (c' d' : ℝ), a ≠ b ∧
        0 ≤ d' ∧ d' ≤ c' ∧ c • tetrahedronCorner i + d • tetrahedronCorner j =
          c' • tetrahedronCorner a + d' • tetrahedronCorner b ∧ c' + d' = c + d := by
      rcases le_total d c with h | h
      · exact ⟨i, j, c, d, hij, hd, h, rfl, rfl⟩
      · exact ⟨j, i, d, c, hij.symm, hc, h, add_comm _ _, add_comm _ _⟩
    refine ⟨c' - d', 2 * d', |z|, a, b, decide (0 ≤ z), hab, by linarith, by linarith, hz,
      by linarith, ?_⟩
    rw [toSuspension_chainPoint hab]
    refine Prod.ext ?_ ?_
    · simp only [heq]
      congr 2 <;> ring
    · rcases le_or_gt 0 z with h | h
      · simp [h, abs_of_nonneg h]
      · simp [h.not_ge, abs_of_neg h]

/-- The identity is a PL homeomorphism. -/
theorem nonempty_plEquiv_self :
    Nonempty (SimplicialComplex.PLEquiv (realise dual) (realise dual)) :=
  ⟨SimplicialComplex.PLEquiv.ofLinearBijOn (finite_faces_realise _) (finite_faces_realise _)
    LinearMap.id (bijOn_id _)⟩

/-- The suspended edge graph is connected: each point is joined to a pole by a segment, and so
are the poles to a corner of the graph. -/
theorem isPreconnected_suspension : IsPreconnected SuspendedTetrahedronGraph.space := by
  have seg : ∀ (p : (Fin 3 → ℝ) × ℝ) (σ : ℝ), p ∈ SuspendedTetrahedronGraph.space →
      |σ| = 1 → 0 ≤ σ * p.2 → segment ℝ p (0, σ) ⊆ SuspendedTetrahedronGraph.space := by
    rintro p σ ⟨hp, hn⟩ hσ hs _ ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨by simpa using TetrahedralCone.smul_mem ha hp, ?_⟩
    have : |a * p.2 + b * σ| = a * |p.2| + b := by
      rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
      · rw [abs_of_nonneg (by nlinarith : 0 ≤ p.2), abs_of_nonneg (by nlinarith), mul_one]
      · rw [abs_of_nonpos (by nlinarith : p.2 ≤ 0), abs_of_nonpos (by nlinarith)]
        ring
    simp [norm_smul, abs_of_nonneg ha, this]
    nlinarith
  let m : (Fin 3 → ℝ) × ℝ := (tetrahedronCorner 0, 0)
  have hm : m ∈ SuspendedTetrahedronGraph.space :=
    ⟨by simpa [m] using TetrahedralCone.smul_corner_mem (zero_le_one' ℝ) 0,
      by simpa [m] using TetrahedralCone.norm_combination (a := 1) (b := 0)
          (show (0 : Fin 4) ≠ 1 by decide) zero_le_one le_rfl⟩
  refine isPreconnected_of_forall m fun p hp => ?_
  obtain ⟨σ, hσ, hs⟩ : ∃ σ : ℝ, |σ| = 1 ∧ 0 ≤ σ * p.2 := by
    rcases le_total 0 p.2 with h | h
    · exact ⟨1, by simp, by simpa using h⟩
    · exact ⟨-1, by simp, by linarith⟩
  refine ⟨segment ℝ p (0, σ) ∪ segment ℝ m (0, σ), union_subset (seg p σ hp hσ hs)
    (seg m σ hm hσ (by simp [m])), Or.inr (left_mem_segment ℝ _ _),
    Or.inl (left_mem_segment ℝ _ _), ?_⟩
  exact (convex_segment _ _).isPreconnected.union (0, σ) (right_mem_segment ℝ _ _)
    (right_mem_segment ℝ _ _) (convex_segment _ _).isPreconnected

/-- The dual of the doubled tetrahedron is connected. -/
theorem preconnectedSpace_dual : PreconnectedSpace (realise dual).space :=
  haveI := isPreconnected_iff_preconnectedSpace.1 isPreconnected_suspension
  dualHomeomorph.symm.surjective.denseRange.preconnectedSpace dualHomeomorph.symm.continuous

/-- The dual is a spine of the truncated double. -/
theorem isSpine_dual : (realise whole).IsSpine (realise dual).space := by
  have hc : IsConnected (realise dual).space :=
    ⟨⟨_, (dualHomeomorph.symm SuspendedTetrahedronGraph.north).2⟩,
      isPreconnected_iff_preconnectedSpace.2 preconnectedSpace_dual⟩
  refine ⟨by convert isCombinatorialManifoldWithBoundary_whole <;> rfl,
    (HandleCalculus.isConnected_iff_of_polyhedronCollapses polyhedronCollapses_whole).2 hc,
    .inl ⟨?_, fun x hx => ?_, polyhedronCollapses_whole⟩⟩ <;> rw [boundary_whole]
  · refine ⟨_, (realise cut).convexHull_subset_space (image_corner_mem_faces_iff.2
      (show ({((0 : Fin 12), some 0)} : Finset (Fin 12 × Option (Fin 4))) ∈ cut.faces from
        ⟨Finset.singleton_nonempty _, fun v hv w hw => by
          rw [Finset.mem_singleton.1 hv, Finset.mem_singleton.1 hw]; decide,
          fun v hv => by rw [Finset.mem_singleton.1 hv]; rfl⟩))
      (subset_convexHull ℝ _ (Finset.mem_coe.2
        (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))))⟩
  · obtain ⟨h0, h1, hs⟩ := mem_space_realise_iff.1 hx
    refine ⟨mem_space_realise_iff.2 ⟨h0, h1, hs.1, hs.2.1, fun _ _ => trivial⟩, fun hc => ?_⟩
    obtain ⟨-, -, hs'⟩ := mem_space_realise_iff.1 hc
    obtain ⟨⟨S, o⟩, hv⟩ := hs.1
    have h1 := hs.2.2 _ hv
    have h2 := hs'.2.2 _ hv
    cases o <;> simp at h1 h2

/-- The dual is a special spine of the truncated double. -/
theorem isSpecialSpine_dual : (realise whole).IsSpecialSpine (realise dual) :=
  ⟨SpinePointKinds.isSpecialPolyhedron_of_homeomorph dualHomeomorph
    SuspendedTetrahedronGraph.isSpecialPolyhedron, realise dual, isSpine_dual,
    nonempty_plEquiv_self⟩

/-- The dual has more than one vertex. -/
theorem nontrivial_vertices_dual : (spineVertices (realise dual).space).Nontrivial := by
  have h : ∀ p, dualHomeomorph p ∈ spineVertices SuspendedTetrahedronGraph.space →
      p ∈ spineVertices (realise dual).space := fun p hp =>
    (SpinePointKinds.kind_openEmbedding_iff dualHomeomorph.isOpenEmbedding
      TetrahedralCone.isConeModel_vertexCone p).1 hp
  obtain ⟨x, hx, y, hy, hne⟩ := SuspendedTetrahedronGraph.spineVertices_nontrivial
  exact ⟨dualHomeomorph.symm x, h _ (by simpa using hx), dualHomeomorph.symm y,
    h _ (by simpa using hy), dualHomeomorph.symm.injective.ne hne⟩

end SpineModels.TruncatedDouble

end
