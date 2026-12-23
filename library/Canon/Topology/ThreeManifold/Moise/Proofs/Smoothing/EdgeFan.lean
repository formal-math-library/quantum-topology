import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Fan
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Sides
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The fan of tetrahedra round an edge

In the vertex map of an end of an edge, put in coordinates that carry the edge to the unit segment
of the axis, the other vertices of the tetrahedra round the edge give rays in the plane that make a
fan.  The two ends give fans of the same cyclic order after a reflection of one of them.  For an
edge with both ends on the plane the coordinates keep the height over it, so that all fans between
those of the two ends have each ray on the side of its vertex.

## Main definitions

* `Manifold3.Weights.linkOfEdge`: the vertices opposite an edge in the triangles on it.

## Main results

* `Manifold3.VertexMaps.exists_edgeFans`
-/

noncomputable section

open Set Filter Topology
open scoped Real ComplexConjugate

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {V : Type*} [DecidableEq V] {W : Weights M V}
  {v w : V} {p : M}

namespace Weights

variable (W)

/-- The vertices that make a triangle with an edge. -/
def linkOfEdge (v w : V) : Finset V := by
  classical exact (W.nbr v).filter fun i => i ≠ v ∧ i ≠ w ∧ {v, w, i} ∈ W.faces

variable {W}

theorem mem_linkOfEdge {i : V} :
    i ∈ W.linkOfEdge v w ↔ i ≠ v ∧ i ≠ w ∧ ({v, w, i} : Finset V) ∈ W.faces := by
  simp only [linkOfEdge, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h => subset_nbr h.2.2 (Finset.mem_insert_self v _) (by simp)

/-- A simplex at an edge consists of the edge and vertices of its link. -/
theorem subset_linkOfEdge {s : Finset V} (hs : s ∈ W.faces) (hv : v ∈ s) (hw : w ∈ s) :
    s ⊆ {v, w} ∪ W.linkOfEdge v w := fun i hi => by
  by_cases h : i = v ∨ i = w
  · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · push Not at h
    exact Finset.mem_union_right _ (mem_linkOfEdge.2
      ⟨h.1, h.2, W.mono s hs _ (by simp [Finset.insert_subset_iff, hv, hw, hi]) (by simp)⟩)

/-- Over the open star of an edge a sum over the link of the edge has one term for each vertex of
the simplex of the point away from the edge. -/
theorem sum_linkOfEdge {X : Type*} [AddCommGroup X] [Module ℝ X] {s : Finset V} (hs : s ∈ W.faces)
    (hv : v ∈ s) (hw : w ∈ s) (hp : W.carrier p ⊆ s) (f : V → X) :
    ∑ i ∈ W.linkOfEdge v w, W.weight i p • f i = ∑ i ∈ s \ {v, w}, W.weight i p • f i := by
  refine (Finset.sum_subset (fun i hi => ?_) fun i hi hi' => ?_).symm
  · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
    exact (Finset.mem_union.1 (subset_linkOfEdge hs hv hw h1)).resolve_left h2
  · obtain ⟨h1, h2, -⟩ := mem_linkOfEdge.1 hi
    rw [weight_eq_zero fun h => hi' (Finset.mem_sdiff.2 ⟨hp h, by simp [h1, h2]⟩), zero_smul]

/-- The weights at the ends of an edge and at its link add up to one. -/
theorem sum_linkOfEdge_weight (hvw : v ≠ w) (hp : p ∈ W.openStar {v, w}) :
    W.weight v p + W.weight w p + ∑ i ∈ W.linkOfEdge v w, W.weight i p = 1 := by
  have hv : v ∈ W.carrier p := hp (by simp)
  have hw : w ∈ W.carrier p := hp (by simp)
  have h := sum_linkOfEdge (X := ℝ) (W.carrier_mem p) hv hw subset_rfl fun _ => (1 : ℝ)
  simp only [smul_eq_mul, mul_one] at h
  rw [h, ← Finset.sum_pair (f := fun u => W.weight u p) hvw, add_comm,
    Finset.sum_sdiff (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)), W.sum_carrier]

end Weights

namespace VertexMaps

open Weights

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (P : VertexMaps W)

/-- The vertices of the tetrahedra round an edge, two at a time. -/
def edgeAdj (W : Weights M V) (v w i j : V) : Prop :=
  i ≠ j ∧ i ∈ W.linkOfEdge v w ∧ j ∈ W.linkOfEdge v w ∧ ({v, w, i, j} : Finset V) ∈ W.faces

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
theorem edgeAdj_symm {i j : V} (h : edgeAdj W v w i j) : edgeAdj W v w j i :=
  ⟨h.1.symm, h.2.2.1, h.2.1, by
    rw [show ({v, w, j, i} : Finset V) = {v, w, i, j} by ext; simp; tauto]; exact h.2.2.2⟩

/-- A tetrahedron at an edge is the edge and two adjacent vertices of its link. -/
theorem exists_edgeAdj (P : VertexMaps W) (hvw : v ≠ w) {s : Finset V} (hs : s ∈ W.faces)
    (hv : v ∈ s) (hw : w ∈ s) :
    ∃ i j, edgeAdj W v w i j ∧ s ⊆ {v, w, i, j} := by
  obtain ⟨t, ht, hst, htc⟩ := P.exists_tetrahedron hs
  obtain ⟨i, j, hij, hij'⟩ := Finset.card_eq_two.1 (show (t \ {v, w}).card = 2 by
    rw [Finset.card_sdiff_of_subset (Finset.insert_subset (hst hv)
      (Finset.singleton_subset_iff.2 (hst hw))), htc, Finset.card_pair hvw])
  have hteq : t = {v, w, i, j} := by
    rw [← Finset.sdiff_union_of_subset (Finset.insert_subset (hst hv)
      (Finset.singleton_subset_iff.2 (hst hw))), hij']
    ext u
    simp
    tauto
  have hmem : ∀ u ∈ t \ {v, w}, u ∈ W.linkOfEdge v w := fun u hu => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hu
    exact (Finset.mem_union.1 (subset_linkOfEdge ht (hst hv) (hst hw) h1)).resolve_left h2
  exact ⟨i, j, ⟨hij, hmem i (hij' ▸ by simp), hmem j (hij' ▸ by simp), hteq ▸ ht⟩, hteq ▸ hst⟩

omit [TopologicalSpace M] [DecidableEq V] in
/-- Coordinates carrying a nonzero vector to the first unit vector, which keep the height over the
plane when the vector is in it. -/
theorem exists_edgeFrame {e : EuclideanSpace ℝ (Fin 3)} (he : e ≠ 0) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ, Φ e = (1, 0) ∧
      (e 0 = 0 → ∀ y, (Φ y).2.im = y 0) := by
  by_cases he0 : e 0 = 0
  · have hne : (e 1, e 2) ≠ (0 : ℝ × ℝ) := fun h => he (by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      ext i
      fin_cases i <;> simpa)
    obtain ⟨Ω, hΩ⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
      (x := (e 1, e 2)) (y := ((1 : ℝ), (0 : ℝ))) hne (by simp)
    let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ × ℂ :=
      { toFun := fun y => ((Ω (y 1, y 2)).1, ⟨(Ω (y 1, y 2)).2, y 0⟩)
        map_add' := fun y z => by
          rw [show ((y + z) 1, (y + z) 2) = (y 1, y 2) + (z 1, z 2) from rfl, map_add]
          rfl
        map_smul' := fun r y => by
          rw [show ((r • y) 1, (r • y) 2) = r • (y 1, y 2) from rfl, map_smul]
          refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp }
    have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun y hy => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj hy
      have h3 : (Ω (y 1, y 2)).2 = 0 := congrArg Complex.re h2
      have h4 : y 0 = 0 := congrArg Complex.im h2
      obtain ⟨h5, h6⟩ := Prod.mk.inj
        (Ω.map_eq_zero_iff.1 (Prod.ext h1 h3 : Ω (y 1, y 2) = 0))
      ext i
      fin_cases i <;> simpa
    let Φ := (LinearEquiv.ofInjectiveOfFinrankEq L hL
      (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv
    have hΦ : ∀ y, Φ y = ((Ω (y 1, y 2)).1, ⟨(Ω (y 1, y 2)).2, y 0⟩) := fun y => rfl
    refine ⟨Φ, ?_, fun _ y => by rw [hΦ]⟩
    rw [hΦ, hΩ, he0]
    rfl
  · let Φ₀ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ := ContinuousLinearEquiv.ofFinrankEq
      (by simp [Complex.finrank_real_complex])
    obtain ⟨Ω, hΩ⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
      (x := Φ₀ e) (y := ((1 : ℝ), (0 : ℂ))) (fun h => he (Φ₀.map_eq_zero_iff.1 h)) (by simp)
    exact ⟨Φ₀.trans Ω, hΩ, fun h => absurd h he0⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The ends of an edge have different values in the vertex map of an end. -/
theorem pos_sub_ne_zero (hvw : v ≠ w) (he : ({v, w} : Finset V) ∈ W.faces) {x : V}
    (hx : x ∈ ({v, w} : Finset V)) : P.pos x w - P.pos x v ≠ 0 := by
  intro h
  have h0 := P.eq_zero_of_sum he hx (d := fun u => if u = w then 1 else -1)
    (by simp [Finset.sum_pair hvw, hvw]) (by simpa [Finset.sum_pair hvw, hvw, ← sub_eq_neg_add])
    w (by simp)
  simp at h0

/-- In the vertex map of an end `x` of the edge, in coordinates carrying the edge to the unit
segment of the axis, the link of the edge gives a fan. -/
theorem exists_edgeFan (hvw : v ≠ w) (he : ({v, w} : Finset V) ∈ W.faces) {x : V}
    (hx : x ∈ ({v, w} : Finset V)) (Φ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ)
    (hΦ : Φ (P.pos x w - P.pos x v) = (1, 0)) :
    ∃ (n : ℕ) (idx : ℤ → V) (L : ℤ → ℂ), IsFanLog n L ∧
      (∀ k m : ℤ, idx (k + m * n) = idx k) ∧ (∀ k l, idx k = idx l → (n : ℤ) ∣ k - l) ∧
      (∀ k, idx k ∈ W.linkOfEdge v w) ∧ (∀ i ∈ W.linkOfEdge v w, ∃ k, idx k = i) ∧
      (∀ k, Complex.exp (L k) = (Φ (P.pos x (idx k) - P.pos x v)).2) ∧
      (∀ k, edgeAdj W v w (idx k) (idx (k + 1))) ∧
      ∀ i j, edgeAdj W v w i j →
        ∃ k, (idx k = i ∧ idx (k + 1) = j) ∨ (idx k = j ∧ idx (k + 1) = i) := by
  classical
  set N := W.linkOfEdge v w
  set α : V → ℝ := fun i => (Φ (P.pos x i - P.pos x v)).1
  set q : V → ℂ := fun i => (Φ (P.pos x i - P.pos x v)).2
  set g := W.linearMapAt (P.pos x) x
  -- the vertex map in the new coordinates
  have hform : ∀ p ∈ W.openStar {v, w}, Φ (g p - P.pos x v) =
      (W.weight w p + ∑ i ∈ N, W.weight i p • α i, ∑ i ∈ N, W.weight i p • q i) := by
    intro p hp
    have hv : v ∈ W.carrier p := hp (by simp)
    have hw : w ∈ W.carrier p := hp (by simp)
    have h1 : g p - P.pos x v =
        ∑ u ∈ W.carrier p, W.weight u p • (P.pos x u - P.pos x v) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, W.sum_carrier, one_smul]
      rw [show g p = _ from linearMapAt_eq_carrier _ (Finset.singleton_subset_iff.2 (hp hx))]
    have hsub : ({v, w} : Finset V) ⊆ W.carrier p :=
      Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)
    rw [h1, map_sum, ← Finset.sum_sdiff hsub, Finset.sum_pair hvw]
    simp only [map_smul, sub_self, map_zero, smul_zero, zero_add, hΦ]
    rw [sum_linkOfEdge (W.carrier_mem p) hv hw subset_rfl α,
      sum_linkOfEdge (W.carrier_mem p) hv hw subset_rfl q]
    ext <;> simp [α, q, Prod.fst_sum, Prod.snd_sum, add_comm]
  have hstar : W.openStar {v, w} ⊆ W.openStar {x} := fun p hp =>
    Finset.singleton_subset_iff.2 (hp hx)
  -- small points over the middle of the edge
  have hpoint : ∀ c ⊆ N, {v, w} ∪ c ∈ W.faces → ∀ b : V → ℝ, (∀ i ∈ c, 0 ≤ b i) →
      ∀ τ : ℝ, 0 ≤ τ → τ * (∑ i ∈ c, b i + ∑ i ∈ c, |b i * α i|) < 1 / 2 →
      ∃ p ∈ W.openStar {v, w}, (∀ i ∈ N, W.weight i p = τ * (↑c : Set V).indicator b i) ∧
        Φ (g p - P.pos x v) = (1 / 2, τ • ∑ i ∈ c, b i • q i) := by
    intro c hc hface b hb τ hτ hsmall
    have hdisj : Disjoint ({v, w} : Finset V) c := Finset.disjoint_right.2 fun i hi => by
      obtain ⟨h1, h2, -⟩ := mem_linkOfEdge.1 (hc hi)
      simp [h1, h2]
    set A := ∑ i ∈ c, τ * b i * α i with hA
    set B := ∑ i ∈ c, τ * b i with hB
    have hA' : |A| ≤ τ * ∑ i ∈ c, |b i * α i| := by
      rw [Finset.mul_sum, hA]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [mul_assoc, abs_mul, abs_of_nonneg hτ]
    have hB' : B = τ * ∑ i ∈ c, b i := by rw [hB, Finset.mul_sum]
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun i hi => mul_nonneg hτ (hb i hi)
    obtain ⟨hA1, hA2⟩ := abs_le.1 hA'
    rw [mul_add] at hsmall
    let ω : V → ℝ := fun u =>
      if u = w then 1 / 2 - A else if u = v then 1 / 2 + A - B else τ * b u
    have hωc : ∀ u ∈ c, ω u = τ * b u := fun u hu => by
      obtain ⟨h1, h2, -⟩ := mem_linkOfEdge.1 (hc hu)
      simp [ω, h1, h2]
    have hωv : ω v = 1 / 2 + A - B := by simp [ω, hvw]
    have hωw : ω w = 1 / 2 - A := by simp [ω]
    obtain ⟨p, hp⟩ := W.exists_point _ hface ω (fun u hu => by
        rcases Finset.mem_union.1 hu with h | h
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl
          · rw [hωv]; linarith
          · rw [hωw]; linarith
        · rw [hωc u h]; exact mul_nonneg hτ (hb u h))
      (by
        rw [Finset.sum_union hdisj, Finset.sum_pair hvw, hωv, hωw,
          Finset.sum_congr rfl hωc, ← hB]
        ring)
    have hpv : W.weight v p = 1 / 2 + A - B := by rw [hp, indicator_of_mem (by simp), hωv]
    have hpw : W.weight w p = 1 / 2 - A := by rw [hp, indicator_of_mem (by simp), hωw]
    have hpN : ∀ i ∈ N, W.weight i p = τ * (↑c : Set V).indicator b i := fun i hi => by
      obtain ⟨h1, h2, -⟩ := mem_linkOfEdge.1 hi
      rw [hp]
      by_cases hic : i ∈ c
      · rw [indicator_of_mem (by simp [hic]), indicator_of_mem (Finset.mem_coe.2 hic), hωc i hic]
      · rw [indicator_of_notMem (by simp [hic, h1, h2]),
          indicator_of_notMem (by simpa using hic), mul_zero]
    have hpe : p ∈ W.openStar {v, w} := mem_openStar.2 fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · rw [hpv]; linarith
      · rw [hpw]; linarith
    have hsum : ∀ {X : Type} [AddCommGroup X] [Module ℝ X] (f : V → X),
        ∑ i ∈ N, W.weight i p • f i = ∑ i ∈ c, (τ * b i) • f i := by
      intro X _ _ f
      rw [← Finset.sum_subset hc fun i hi hic => by
        rw [hpN i hi, indicator_of_notMem (by simpa using hic), mul_zero, zero_smul]]
      exact Finset.sum_congr rfl fun i hi => by
        rw [hpN i (hc hi), indicator_of_mem (Finset.mem_coe.2 hi)]
    refine ⟨p, hpe, hpN, ?_⟩
    rw [hform p hpe, hsum, hsum, hpw]
    simp only [smul_eq_mul, ← hA, Finset.smul_sum, mul_smul]
    simp
  -- combinations of rays over one simplex at the edge are unique
  have huniq : ∀ c c' : Finset V, c ⊆ N → c' ⊆ N → {v, w} ∪ c ∈ W.faces →
      {v, w} ∪ c' ∈ W.faces → ∀ b b' : V → ℝ, (∀ i ∈ c, 0 ≤ b i) → (∀ i ∈ c', 0 ≤ b' i) →
      ∑ i ∈ c, b i • q i = ∑ i ∈ c', b' i • q i →
      ∀ i ∈ N, (↑c : Set V).indicator b i = (↑c' : Set V).indicator b' i := by
    intro c c' hc hc' hf hf' b b' hb hb' heq i hi
    set T := ∑ i ∈ c, b i + ∑ i ∈ c, |b i * α i| + (∑ i ∈ c', b' i + ∑ i ∈ c', |b' i * α i|)
    have h1 : 0 ≤ ∑ i ∈ c, b i + ∑ i ∈ c, |b i * α i| :=
      add_nonneg (Finset.sum_nonneg hb) (Finset.sum_nonneg fun i _ => abs_nonneg _)
    have h2 : 0 ≤ ∑ i ∈ c', b' i + ∑ i ∈ c', |b' i * α i| :=
      add_nonneg (Finset.sum_nonneg hb') (Finset.sum_nonneg fun i _ => abs_nonneg _)
    set τ : ℝ := (4 * (T + 1))⁻¹
    have hτ : 0 < τ := by positivity
    have hlt : ∀ r ≤ T, τ * r < 1 / 2 := fun r hr => by
      rw [inv_mul_lt_iff₀ (by positivity)]
      nlinarith
    obtain ⟨p, hp, hpN, hpg⟩ := hpoint c hc hf b hb τ hτ.le (hlt _ (le_add_of_nonneg_right h2))
    obtain ⟨p', hp', hpN', hpg'⟩ :=
      hpoint c' hc' hf' b' hb' τ hτ.le (hlt _ (le_add_of_nonneg_left h1))
    have : p = p' := P.injOn x (hstar hp) (hstar hp')
      (sub_left_injective (Φ.injective (hpg.trans ((congrArg _ (congrArg _ heq)).trans hpg'.symm))))
    subst this
    exact mul_left_cancel₀ hτ.ne' ((hpN i hi).symm.trans (hpN' i hi))
  have hpairface : ∀ i j, edgeAdj W v w i j → {v, w} ∪ ({i, j} : Finset V) ∈ W.faces ∧
      ({i, j} : Finset V) ⊆ N := fun i j h =>
    ⟨by rw [show {v, w} ∪ ({i, j} : Finset V) = {v, w, i, j} by ext; simp; tauto]; exact h.2.2.2,
      Finset.insert_subset h.2.1 (Finset.singleton_subset_iff.2 h.2.2.1)⟩
  have hpartner : ∀ i ∈ N, ∃ j, edgeAdj W v w i j := by
    intro i hi
    obtain ⟨hiv, hiw, hf⟩ := mem_linkOfEdge.1 hi
    obtain ⟨a, b, hab, hsub⟩ := P.exists_edgeAdj hvw hf (by simp) (by simp)
    have := hsub (by simp : i ∈ ({v, w, i} : Finset V))
    simp only [Finset.mem_insert, Finset.mem_singleton, hiv, hiw, false_or] at this
    rcases this with rfl | rfl
    exacts [⟨b, hab⟩, ⟨a, edgeAdj_symm hab⟩]
  have hpair : ∀ (f : V → ℂ) i j, i ≠ j → ∀ a b : ℝ,
      ∑ u ∈ ({i, j} : Finset V), (if u = i then a else b) • f u = a * f i + b * f j := by
    intro f i j hij a b
    simp [Finset.sum_pair hij, hij.symm, Complex.real_smul]
  have hindep : ∀ i j, edgeAdj W v w i j → ∀ a b : ℝ,
      (a : ℂ) * q i + b * q j = 0 → a = 0 ∧ b = 0 := by
    intro i j hij a b h
    obtain ⟨hf, hsub⟩ := hpairface i j hij
    have h' := huniq _ _ hsub hsub hf hf
      (fun u => if u = i then max a 0 else max b 0)
      (fun u => if u = i then max (-a) 0 else max (-b) 0)
      (fun u _ => by split_ifs <;> exact le_max_right _ _)
      (fun u _ => by split_ifs <;> exact le_max_right _ _) (by
        rw [hpair q i j hij.1, hpair q i j hij.1]
        have ha' := congrArg (fun r : ℝ => (r : ℂ)) (max_zero_sub_max_neg_zero_eq_self a)
        have hb' := congrArg (fun r : ℝ => (r : ℂ)) (max_zero_sub_max_neg_zero_eq_self b)
        simp only [Complex.ofReal_sub] at ha' hb'
        linear_combination h + q i * ha' + q j * hb')
    have ha := h' i hij.2.1
    have hb := h' j hij.2.2.1
    simp [hij.1.symm] at ha hb
    constructor
    · linarith [max_zero_sub_max_neg_zero_eq_self a]
    · linarith [max_zero_sub_max_neg_zero_eq_self b]
  have hray : ∀ i j, edgeAdj W v w i j → ∀ l ∈ N, ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 < c →
      (a : ℂ) * q i + b * q j = c * q l → l = i ∨ l = j := by
    intro i j hij l hl a b c ha hb hc h
    by_contra hne
    push Not at hne
    obtain ⟨hf, hsub⟩ := hpairface i j hij
    have hfl : {v, w} ∪ ({l} : Finset V) ∈ W.faces := by
      rw [show {v, w} ∪ ({l} : Finset V) = {v, w, l} by ext; simp]
      exact (mem_linkOfEdge.1 hl).2.2
    have h' := huniq {i, j} {l} hsub (Finset.singleton_subset_iff.2 hl) hf hfl
      (fun u => if u = i then a else b) (fun _ => c)
      (fun u _ => by split_ifs <;> assumption) (fun _ _ => hc.le)
      (by rw [hpair q i j hij.1, Finset.sum_singleton, Complex.real_smul, h]) l hl
    simp [hne.1, hne.2] at h'
    linarith
  have hcover : ∀ z : ℂ, z ≠ 0 →
      ∃ i j, edgeAdj W v w i j ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (a : ℂ) * q i + b * q j = z := by
    intro z _
    obtain ⟨p₀, hp₀, -, hp₀g⟩ := hpoint ∅ (Finset.empty_subset _) (by simpa using he) (fun _ => 0)
      (by simp) 0 le_rfl (by norm_num)
    have hopen := P.isOpen_image x (isOpen_openStar _) hstar
    have htend : Tendsto (fun ε : ℝ => P.pos x v + Φ.symm ((1 / 2 : ℝ), ε • z)) (𝓝 0)
        (𝓝 (g p₀)) := by
      have h0 : g p₀ = P.pos x v + Φ.symm ((1 / 2 : ℝ), (0 : ℝ) • z) := by
        rw [← sub_eq_iff_eq_add']
        exact Φ.injective (by rw [hp₀g, Φ.apply_symm_apply]; simp)
      rw [h0]
      exact (by fun_prop : Continuous fun ε : ℝ =>
        P.pos x v + Φ.symm ((1 / 2 : ℝ), ε • z)).tendsto 0
    obtain ⟨ε, ⟨p, hp, hpe⟩, hε⟩ := (((htend.eventually (hopen.mem_nhds ⟨p₀, hp₀, rfl⟩)).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), _ ∧ ε ∈ Ioi 0).exists
    have hv : v ∈ W.carrier p := hp (by simp)
    have hw : w ∈ W.carrier p := hp (by simp)
    obtain ⟨i, j, hij, hsub⟩ := P.exists_edgeAdj hvw (W.carrier_mem p) hv hw
    refine ⟨i, j, hij, W.weight i p / ε, W.weight j p / ε,
      div_nonneg (W.weight_nonneg i p) hε.le, div_nonneg (W.weight_nonneg j p) hε.le, ?_⟩
    have h2 := congrArg Prod.snd ((hform p hp).symm.trans (by
      rw [show g p = _ from hpe, add_sub_cancel_left, Φ.apply_symm_apply]))
    simp only at h2
    have hs : ({v, w, i, j} : Finset V) \ {v, w} = {i, j} := by
      obtain ⟨h1, h1', -⟩ := mem_linkOfEdge.1 hij.2.1
      obtain ⟨h3, h3', -⟩ := mem_linkOfEdge.1 hij.2.2.1
      ext u
      simp
      constructor
      · tauto
      · rintro (rfl | rfl) <;> simp_all
    rw [sum_linkOfEdge hij.2.2.2 (by simp) (by simp) hsub, hs, Finset.sum_pair hij.1,
      Complex.real_smul, Complex.real_smul, Complex.real_smul] at h2
    have hε' : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hε)
    push_cast
    field_simp
    linear_combination h2
  obtain ⟨n, idx, L, hL, h1, h2, h3, h4, h5, h6, h7⟩ := exists_fan
    (fun i j h => ⟨h.2.1, h.2.2.1⟩) (fun i j => edgeAdj_symm) hpartner hindep hray hcover
  exact ⟨n, idx, L, hL, h1, h2, h3, h4, h5, h6, h7⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Fans numbered alike at the two ends become ones that keep the sides between them by turning
the second by whole turns. -/
theorem exists_edgeFans_of_aligned (side : V → SignType) {n : ℕ} {idx : ℤ → V}
    {Φ Ψ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ} {L L' : ℤ → ℂ} (hL : IsFanLog n L)
    (hL' : IsFanLog n L') (hΦ : Φ (P.pos v w - P.pos v v) = (1, 0))
    (hΨ : Ψ (P.pos w w - P.pos w v) = (1, 0))
    (hΦim : (P.pos v w - P.pos v v) 0 = 0 → ∀ y, (Φ y).2.im = y 0)
    (hΨim : (P.pos w w - P.pos w v) 0 = 0 → ∀ y, (Ψ y).2.im = y 0)
    (h1 : ∀ k m : ℤ, idx (k + m * n) = idx k) (h2 : ∀ k l, idx k = idx l → (n : ℤ) ∣ k - l)
    (h3 : ∀ k, idx k ∈ W.linkOfEdge v w) (h4 : ∀ i ∈ W.linkOfEdge v w, ∃ k, idx k = i)
    (h5 : ∀ k, Complex.exp (L k) = (Φ (P.pos v (idx k) - P.pos v v)).2)
    (h6 : ∀ k, Complex.exp (L' k) = (Ψ (P.pos w (idx k) - P.pos w v)).2)
    (h7 : ∀ i j, edgeAdj W v w i j →
      ∃ k, (idx k = i ∧ idx (k + 1) = j) ∨ (idx k = j ∧ idx (k + 1) = i)) :
    ∃ (n : ℕ) (idx : ℤ → V) (Φ Ψ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ) (L L' : ℤ → ℂ),
      IsFanLog n L ∧ IsFanLog n L' ∧
      Φ (P.pos v w - P.pos v v) = (1, 0) ∧ Ψ (P.pos w w - P.pos w v) = (1, 0) ∧
      (∀ k m : ℤ, idx (k + m * n) = idx k) ∧ (∀ k l, idx k = idx l → (n : ℤ) ∣ k - l) ∧
      (∀ k, idx k ∈ W.linkOfEdge v w) ∧ (∀ i ∈ W.linkOfEdge v w, ∃ k, idx k = i) ∧
      (∀ k, Complex.exp (L k) = (Φ (P.pos v (idx k) - P.pos v v)).2) ∧
      (∀ k, Complex.exp (L' k) = (Ψ (P.pos w (idx k) - P.pos w v)).2) ∧
      (∀ i j, edgeAdj W v w i j →
        ∃ k, (idx k = i ∧ idx (k + 1) = j) ∨ (idx k = j ∧ idx (k + 1) = i)) ∧
      (P.IsSided side → side v = 0 → side w = 0 → (∀ y, (Φ y).2.im = y 0) ∧
        ∀ k, ∀ c ∈ Icc (0 : ℝ) 1,
          SignType.sign (Complex.exp ((1 - c) • L k + c • L' k)).im = side (idx k)) := by
  by_cases hsided : P.IsSided side ∧ side v = 0 ∧ side w = 0
  swap
  · exact ⟨n, idx, Φ, Ψ, L, L', hL, hL', hΦ, hΨ, h1, h2, h3, h4, h5, h6, h7,
      fun a b c => absurd ⟨a, b, c⟩ hsided⟩
  obtain ⟨hP, hv, hw⟩ := hsided
  have hface : ∀ k, ({v, w, idx k} : Finset V) ∈ W.faces := fun k => (mem_linkOfEdge.1 (h3 k)).2.2
  have hzero : ∀ x ∈ ({v, w} : Finset V), ∀ u ∈ ({v, w} : Finset V), P.pos x u 0 = 0 := by
    intro x hx u hu
    have hs : side x = 0 ∧ side u = 0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hu
      rcases hx with rfl | rfl <;> rcases hu with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
    have := hP.sign_coord _ (hface 0) x (by simp at hx ⊢; tauto) hs.1 u (by simp at hu ⊢; tauto)
    rwa [hs.2, sign_eq_zero_iff] at this
  have hΦy := hΦim (by simp [hzero v (by simp) w (by simp), hzero v (by simp) v (by simp)])
  have hΨy := hΨim (by simp [hzero w (by simp) w (by simp), hzero w (by simp) v (by simp)])
  have hsign : ∀ k, SignType.sign (Complex.exp (L k)).im = side (idx k) ∧
      SignType.sign (Complex.exp (L' k)).im = side (idx k) := fun k => by
    rw [h5, h6, hΦy, hΨy]
    simp [hzero v (by simp) v (by simp), hzero w (by simp) v (by simp),
      hP.sign_coord _ (hface k) v (by simp) hv, hP.sign_coord _ (hface k) w (by simp) hw]
  obtain ⟨m, hm⟩ := hL.exists_turn_sign hL' (fun k => (hsign k).1) fun k => (hsign k).2
  refine ⟨n, idx, Φ, Ψ, L, fun k => L' k + m * (2 * π * Complex.I), hL, hL'.add_const _, hΦ, hΨ,
    h1, h2, h3, h4, h5, fun k => ?_, h7, fun _ _ _ => ⟨hΦy, hm⟩⟩
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, h6]

/-- The fans at the two ends of an edge, numbered alike: the coordinates at the second end are
reflected where need be.  When the ends have sign zero the coordinates keep the height and the
fans between the two keep each ray on the side of its vertex. -/
theorem exists_edgeFans (side : V → SignType) (hvw : v ≠ w)
    (he : ({v, w} : Finset V) ∈ W.faces) :
    ∃ (n : ℕ) (idx : ℤ → V) (Φ Ψ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ) (L L' : ℤ → ℂ),
      IsFanLog n L ∧ IsFanLog n L' ∧
      Φ (P.pos v w - P.pos v v) = (1, 0) ∧ Ψ (P.pos w w - P.pos w v) = (1, 0) ∧
      (∀ k m : ℤ, idx (k + m * n) = idx k) ∧ (∀ k l, idx k = idx l → (n : ℤ) ∣ k - l) ∧
      (∀ k, idx k ∈ W.linkOfEdge v w) ∧ (∀ i ∈ W.linkOfEdge v w, ∃ k, idx k = i) ∧
      (∀ k, Complex.exp (L k) = (Φ (P.pos v (idx k) - P.pos v v)).2) ∧
      (∀ k, Complex.exp (L' k) = (Ψ (P.pos w (idx k) - P.pos w v)).2) ∧
      (∀ i j, edgeAdj W v w i j →
        ∃ k, (idx k = i ∧ idx (k + 1) = j) ∨ (idx k = j ∧ idx (k + 1) = i)) ∧
      (P.IsSided side → side v = 0 → side w = 0 → (∀ y, (Φ y).2.im = y 0) ∧
        ∀ k, ∀ c ∈ Icc (0 : ℝ) 1,
          SignType.sign (Complex.exp ((1 - c) • L k + c • L' k)).im = side (idx k)) := by
  obtain ⟨Φ, hΦ, hΦim⟩ := exists_edgeFrame (P.pos_sub_ne_zero hvw he (x := v) (by simp))
  obtain ⟨Ψ, hΨ, hΨim⟩ := exists_edgeFrame (P.pos_sub_ne_zero hvw he (x := w) (by simp))
  obtain ⟨n, idx, L, hL, h1, h2, h3, h4, h5, h6, h7⟩ :=
    P.exists_edgeFan hvw he (x := v) (by simp) Φ hΦ
  obtain ⟨m, idx', L', hL', g1, g2, g3, g4, g5, g6, g7⟩ :=
    P.exists_edgeFan hvw he (x := w) (by simp) Ψ hΨ
  have hm : m = n := by
    have hcard : ∀ (n : ℕ) (idx : ℤ → V), 0 < n → (∀ k m : ℤ, idx (k + m * n) = idx k) →
        (∀ k l, idx k = idx l → (n : ℤ) ∣ k - l) → (∀ k, idx k ∈ W.linkOfEdge v w) →
        (∀ i ∈ W.linkOfEdge v w, ∃ k, idx k = i) → n = (W.linkOfEdge v w).card := by
      intro n idx hn hp hi hm hs
      rw [← Finset.card_range n]
      refine Finset.card_bij (fun k _ => idx k) (fun k _ => hm _) (fun a ha b hb h => ?_)
        fun i hi' => ?_
      · have h' : (n : ℤ) ∣ (a : ℤ) - b := hi _ _ h
        have := Finset.mem_range.1 ha
        have := Finset.mem_range.1 hb
        obtain ⟨c, hc⟩ := h'
        rcases lt_trichotomy c 0 with hc0 | rfl | hc0
        · nlinarith
        · omega
        · nlinarith
      · obtain ⟨k, rfl⟩ := hs i hi'
        have hk0 := Int.emod_nonneg k (b := (n : ℤ)) (by omega)
        have hkn := Int.emod_lt_of_pos k (b := (n : ℤ)) (by omega)
        refine ⟨(k % n).toNat, Finset.mem_range.2 (by omega), ?_⟩
        have := hp (k % n) (k / n)
        rw [show k % n + k / n * n = k by rw [mul_comm]; exact Int.emod_add_mul_ediv k n] at this
        rw [Int.toNat_of_nonneg hk0]
        exact this.symm
    rw [hcard m idx' (by have := hL'.three_le; omega) g1 g2 g3 g4,
      hcard n idx (by have := hL.three_le; omega) h1 h2 h3 h4]
  subst hm
  obtain ⟨c, hc | hc⟩ := exists_shift_of_step h2 h1 (fun k => h7 _ _ (g6 k)) fun k h => by
    obtain ⟨c, hc⟩ := g2 _ _ h
    have := hL'.three_le
    rcases lt_trichotomy c 0 with hc0 | rfl | hc0
    · nlinarith
    · omega
    · nlinarith
  · refine P.exists_edgeFans_of_aligned side hL (L' := fun k => L' (k - c)) ?_ hΦ hΨ hΦim hΨim
      h1 h2 h3 h4 h5 (fun k => ?_) h7
    · simpa [sub_eq_add_neg] using hL'.shift (-c)
    · rw [g5, hc, sub_add_cancel]
  · refine P.exists_edgeFans_of_aligned side hL
      (L' := fun k => conj (L' (c - k)) + π * Complex.I)
      (Ψ := Ψ.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
        (Complex.conjCLE.trans (ContinuousLinearEquiv.neg ℝ))))
      ((hL'.reflect c).add_const _) hΦ ?_ hΦim (fun h y => ?_) h1 h2 h3 h4 h5 (fun k => ?_) h7
    · simp [hΨ]
    · simp [hΨim h y]
    · rw [Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_conj, g5, hc, sub_sub_cancel]
      simp

end VertexMaps

end Manifold3
