import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.EdgeChart
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.TriangleChart
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# A smooth structure from vertex maps

A triangulated 3-manifold with vertex maps injective and affine on the stars carries a smooth
structure with charts regular on every closed tetrahedron: the vertex maps near the vertices, the
edge charts along the edges, the blended charts across the triangles and the vertex maps on the
open tetrahedra.  For signs of the vertices sided for the maps, about each point of height zero
there is a chart whose first coordinate has the sign of the height.

## Main results

* `Manifold3.VertexMaps.exists_smoothStructure`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Manifold3

namespace Weights

variable {M : Type*} [TopologicalSpace M] {V : Type*} {W : Weights M V} {p : M}

theorem weight_add_le_one {u u' : V} (h : u ≠ u') (p : M) :
    W.weight u p + W.weight u' p ≤ 1 := by
  classical
  calc W.weight u p + W.weight u' p = ∑ k ∈ {u, u'}, W.weight k p :=
        (Finset.sum_pair (f := fun k => W.weight k p) h).symm
    _ ≤ ∑ k ∈ W.carrier p ∪ {u, u'}, W.weight k p :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun k _ _ =>
          W.weight_nonneg k p
    _ = 1 := sum_eq_one Finset.subset_union_left

end Weights

namespace VertexMaps

open Weights

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {V : Type*} [DecidableEq V] {W : Weights M V}

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- On the tetrahedra at a vertex its map is linear in the weights. -/
theorem exists_model (P : VertexMaps W) {v : V} {t : Finset V} (ht : t ∈ W.faces) (hv : v ∈ t) :
    ∃ G : (t → ℝ) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ G ∧
      (∀ b d : t → ℝ, ∑ u, d u = 0 → fderiv ℝ G b d = 0 → d = 0) ∧
      ∀ q ∈ W.closedFace t, W.linearMapAt (P.pos v) v q = G (W.wt t q) := by
  classical
  let G : (t → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ∑ u : t, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : t => ℝ) u).smulRight (P.pos v u)
  have hG : ∀ b, G b = ∑ u : t, b u • P.pos v u := fun b => by simp [G]
  refine ⟨G, G.contDiff, fun b d hd h0 => ?_, fun q hq => ?_⟩
  · rw [G.fderiv, hG] at h0
    let d' : V → ℝ := fun u => if hu : u ∈ t then d ⟨u, hu⟩ else 0
    have hd' : ∀ u : t, d' u = d u := fun u => by simp [d']
    funext u
    rw [← hd' u, Pi.zero_apply]
    refine P.eq_zero_of_sum ht hv ?_ ?_ u u.2
    · rw [← Finset.sum_coe_sort t, Finset.sum_congr rfl fun u _ => hd' u]
      exact hd
    · rw [← Finset.sum_coe_sort t, Finset.sum_congr rfl fun u _ => by rw [hd' u]]
      exact h0
  · rw [linearMapAt_eq _ ht hv hq, hG, ← Finset.sum_coe_sort t]
    rfl

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The map of a vertex is regular on its open star. -/
theorem isRegularAt_linearMapAt (P : VertexMaps W) {v : V} {p : M}
    (hp : p ∈ W.openStar {v}) : W.IsRegularAt (W.linearMapAt (P.pos v) v) p :=
  isRegularAt_of_formula fun t ht _ hpt => by
    obtain ⟨G, h1, h2, h3⟩ :=
      P.exists_model ht (hpt (hp (Finset.mem_singleton_self v)))
    exact ⟨G, h1, h2 _, h3⟩

omit [T2Space M] [DecidableEq V] in
/-- The carrier of a point of height zero is no tetrahedron. -/
theorem IsSided.card_ne_four {P : VertexMaps W} {side : V → SignType} (hP : P.IsSided side) {p : M}
    (h : W.height side p = 0) : (W.carrier p).card ≠ 4 := by
  intro hc
  obtain ⟨v, hv⟩ := W.carrier_nonempty p
  have h0 := hP.height_eq_zero_iff.1 h
  have hstar : W.openStar (W.carrier p) ⊆ W.openStar {v} := fun q hq =>
    Finset.singleton_subset_iff.2 (hq hv)
  set g := W.linearMapAt (P.pos v) v
  have hflat : ∀ q ∈ W.openStar (W.carrier p), g q 0 = 0 := fun q hq => by
    refine sign_eq_zero_iff.1 ?_
    rw [hP.sign_linearMapAt (h0 v hv) (hstar hq), sign_eq_zero_iff, hP.height_eq_zero_iff]
    rw [← Finset.eq_of_subset_of_card_le hq (hc.symm ▸ P.card_le_four (W.carrier_mem q))]
    exact h0
  have hpmem : p ∈ W.openStar (W.carrier p) := show W.carrier p ⊆ W.carrier p from subset_rfl
  have hlim : Tendsto (fun ε : ℝ => g p + ε • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (𝓝 0)
      (𝓝 (g p)) := by
    have h : Continuous fun ε : ℝ => g p + ε • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      fun_prop
    simpa using h.tendsto 0
  obtain ⟨ε, ⟨q, hq, hqe⟩, hε⟩ : ∃ ε : ℝ, g p + ε • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈
      g '' W.openStar (W.carrier p) ∧ 0 < ε :=
    (((hlim.eventually ((P.isOpen_image v (isOpen_openStar _) hstar).mem_nhds
      ⟨p, hpmem, rfl⟩)).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi (0 : ℝ)))).exists
  have := hflat q hq
  rw [hqe] at this
  simp [hflat p hpmem] at this
  exact hε.ne' this

/-- Vertex maps give a smooth structure in which the map of a vertex is a chart about the vertex
and about each point there is a chart regular on the closed tetrahedra; for sided signs and a
point of height zero its first coordinate has the sign of the height. -/
theorem exists_smoothStructure (P : VertexMaps W) (side : V → SignType) :
    ∃ cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M,
      @IsManifold ℝ _ _ _ _ _ _ (𝓡 3) ∞ M _ cs ∧
      (∀ v p, W.carrier p = {v} →
        ∃ φ ∈ cs.atlas, p ∈ φ.source ∧ ⇑φ = W.linearMapAt (P.pos v) v) ∧
      ∀ p : M, ∃ φ ∈ cs.atlas, p ∈ φ.source ∧ W.IsRegularAt φ p ∧
        (P.IsSided side → W.height side p = 0 →
          ∀ r ∈ φ.source, SignType.sign (φ r 0) = SignType.sign (W.height side r)) := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨ChartedSpace.empty _ M, ?_, fun _ p => hM.elim p, fun p => hM.elim p⟩
    let cs := ChartedSpace.empty (EuclideanSpace ℝ (Fin 3)) M
    exact isManifold_of_contDiffOn (𝓡 3) ∞ M fun e e' he => he.elim
  -- the charts at the vertices and the edges
  have hvert : ∀ v, ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      φ.source = W.openStar {v} ∩ {p | 3 / 4 < W.weight v p} ∧
      ⇑φ = W.linearMapAt (P.pos v) v := fun v => by
    obtain ⟨e, hes, hef⟩ := P.exists_chart v
    exact ⟨e.restrOpen {p | (3 / 4 : ℝ) < W.weight v p}
      (isOpen_lt continuous_const (W.continuous_weight v)), by simp [hes],
      by simp [hef]⟩
  choose χv hχvs hχvf using hvert
  have hends : ∀ e : {e : Finset V // e ∈ W.faces ∧ e.card = 2}, ∃ v w, v ≠ w ∧ e.1 = {v, w} :=
    fun e => Finset.card_eq_two.1 e.2.2
  choose ev ew hne heq using hends
  choose χe δ hδ hδ' hχes hχer hχeG hχev hχew hχesign using fun e =>
    P.exists_edgeChart side (hne e) (heq e ▸ e.2.1)
  let J := V ⊕ {e : Finset V // e ∈ W.faces ∧ e.card = 2}
  let χ : J → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)) := Sum.elim χv χe
  let vts : J → Finset V := Sum.elim (fun v => {v}) fun e => e.1
  let C : J → Set M := Sum.elim (fun v => {p | 13 / 16 ≤ W.weight v p}) fun e =>
    {p | W.weight (ew e) p ∈ Icc (5 / 32 : ℝ) (27 / 32) ∧
      1 - W.weight (ev e) p - W.weight (ew e) p ≤ δ e / 2}
  let D : J → Set M := Sum.elim (fun v => {p | 13 / 16 < W.weight v p}) fun e =>
    {p | W.weight (ew e) p ∈ Ioo (5 / 32 : ℝ) (27 / 32) ∧
      1 - W.weight (ev e) p - W.weight (ew e) p < δ e / 2}
  have hD : ∀ j, IsOpen (D j) := by
    rintro (v | e)
    · exact isOpen_lt continuous_const (W.continuous_weight v)
    · exact (isOpen_Ioo.preimage (W.continuous_weight _)).inter (isOpen_lt
        ((continuous_const.sub (W.continuous_weight _)).sub (W.continuous_weight _))
        continuous_const)
  have hC : ∀ j, IsClosed (C j) ∧ C j ⊆ (χ j).source ∧ D j ⊆ C j := by
    rintro (v | e)
    · refine ⟨isClosed_le continuous_const (W.continuous_weight v), fun p hp => ?_,
        fun p (hp : (13 / 16 : ℝ) < W.weight v p) => show (13 / 16 : ℝ) ≤ _ from hp.le⟩
      show p ∈ (χv v).source
      have hp' : (13 / 16 : ℝ) ≤ W.weight v p := hp
      rw [hχvs]
      exact ⟨mem_openStar_singleton.2 (by linarith), show (3 / 4 : ℝ) < _ by linarith⟩
    · refine ⟨(isClosed_Icc.preimage (W.continuous_weight _)).inter (isClosed_le
        ((continuous_const.sub (W.continuous_weight _)).sub (W.continuous_weight _))
        continuous_const), fun p hp => ?_, fun p hp => ⟨Ioo_subset_Icc_self hp.1, hp.2.le⟩⟩
      show p ∈ (χe e).source
      obtain ⟨⟨h1, h2⟩, h3⟩ := hp
      rw [hχes]
      have := hδ' e
      have := hδ e
      exact ⟨mem_openStar.2 fun u hu => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> linarith,
        ⟨by linarith, by linarith⟩, by linarith⟩
  have hreg : ∀ j, ∀ p ∈ (χ j).source, W.IsRegularAt (χ j) p := by
    rintro (v | e) p hp
    · rw [show χ (Sum.inl v) = χv v from rfl] at hp ⊢
      rw [hχvs] at hp
      rw [hχvf]
      exact P.isRegularAt_linearMapAt hp.1
    · exact hχer e p hp
  have hvts : ∀ j, ∀ p ∈ (χ j).source, vts j ⊆ W.carrier p := by
    rintro (v | e) p hp
    · rw [show χ (Sum.inl v) = χv v from rfl, hχvs] at hp
      exact hp.1
    · rw [show χ (Sum.inr e) = χe e from rfl, hχes] at hp
      show e.1 ⊆ W.carrier p
      rw [heq e]
      exact hp.1
  have hvsign : ∀ v, P.IsSided side → side v = 0 →
      ∀ r ∈ (χv v).source, SignType.sign (χv v r 0) = SignType.sign (W.height side r) := by
    intro v hP hv r hr
    rw [hχvs] at hr
    rw [hχvf]
    exact hP.sign_linearMapAt hv hr.1
  have hsign : ∀ j, P.IsSided side → (∀ u ∈ vts j, side u = 0) →
      ∀ r ∈ (χ j).source, SignType.sign (χ j r 0) = SignType.sign (W.height side r) := by
    rintro (v | e) hP h0
    · exact hvsign v hP (h0 v (Finset.mem_singleton_self v))
    · exact hχesign e hP (h0 _ ((heq e).ge (by simp))) (h0 _ ((heq e).ge (by simp)))
  have hform : ∀ j, ∀ T ∈ W.faces, vts j ⊆ T →
      ∃ G : (T → ℝ) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ G ∧
        ∀ q ∈ W.closedFace T, χ j q = G (W.wt T q) := by
    rintro (v | e) T hT hsub
    · obtain ⟨G, h1, -, h3⟩ := P.exists_model hT (Finset.singleton_subset_iff.1 hsub)
      exact ⟨G, h1, fun q hq => by rw [show χ (Sum.inl v) = χv v from rfl, hχvf, h3 q hq]⟩
    · have hsub' : ({ev e, ew e} : Finset V) ⊆ T := heq e ▸ hsub
      exact hχeG e T hT (hsub' (by simp)) (hsub' (by simp))
  -- the ends of an edge outweigh all other vertices on its domain
  have hedge : ∀ e, ∀ p ∈ (χe e).source, 1 / 16 < W.weight (ev e) p ∧
      1 / 8 < W.weight (ew e) p ∧ ∀ u, 1 / 16 ≤ W.weight u p → u = ev e ∨ u = ew e := by
    intro e p hp
    rw [hχes] at hp
    obtain ⟨hp, ⟨h1, h2⟩, h3⟩ := hp
    have := hδ' e
    refine ⟨by linarith, h1, fun u hu => by_contra fun hne' => ?_⟩
    push Not at hne'
    have h4 : W.weight (ev e) p + W.weight (ew e) p + W.weight u p ≤ 1 := by
      calc W.weight (ev e) p + W.weight (ew e) p + W.weight u p
          = ∑ k ∈ {ev e, ew e, u}, W.weight k p := by
            rw [Finset.sum_insert (by simp [hne e, Ne.symm hne'.1]),
              Finset.sum_pair (Ne.symm hne'.2)]
            ring
        _ ≤ ∑ k ∈ W.carrier p ∪ {ev e, ew e, u}, W.weight k p :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun k _ _ =>
              W.weight_nonneg k p
        _ = 1 := sum_eq_one Finset.subset_union_left
    linarith
  have hve : ∀ v e, ∀ p ∈ (χv v).source, p ∈ (χe e).source →
      ∃ T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ T ∧
        ∀ᶠ q in 𝓝 p, χe e q = T (χv v q) := by
    intro v e p hv he
    rw [hχvs] at hv
    obtain ⟨-, hv : (3 / 4 : ℝ) < W.weight v p⟩ := hv
    rcases (hedge e p he).2.2 v (by linarith) with rfl | rfl
    · have := weight_add_le_one (W := W) (hne e) p
      rw [hχvf]
      exact hχev e p he (by linarith)
    · rw [hχvf]
      exact hχew e p he hv
  have hcompat : ∀ j k, ∀ p ∈ (χ j).source, p ∈ (χ k).source →
      ContDiffAt ℝ ∞ (χ k ∘ (χ j).symm) (χ j p) := by
    have hsame : ∀ (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))),
        ∀ p ∈ φ.source, ContDiffAt ℝ ∞ (φ ∘ φ.symm) (φ p) := fun φ p hp =>
      contDiffAt_id.congr_of_eventuallyEq
        ((Filter.Eventually.mono (φ.open_target.mem_nhds (φ.map_source hp))
          fun y hy => φ.right_inv hy))
    rintro (v | e) (v' | e') p hj hk
    · obtain rfl : v = v' := by
        by_contra h
        rw [show χ (Sum.inl v) = χv v from rfl, hχvs] at hj
        rw [show χ (Sum.inl v') = χv v' from rfl, hχvs] at hk
        have h1 : (3 / 4 : ℝ) < W.weight v p := hj.2
        have h2 : (3 / 4 : ℝ) < W.weight v' p := hk.2
        linarith [weight_add_le_one (W := W) h p]
      exact hsame _ p hj
    · obtain ⟨T, hT, hTe⟩ := hve v e' p hj hk
      exact (contDiffAt_trans_of_comp P hj hk (hreg _ p hj) (hreg _ p hk) hT.contDiffAt hTe).1
    · obtain ⟨T, hT, hTe⟩ := hve v' e p hk hj
      exact (contDiffAt_trans_of_comp P hk hj (hreg _ p hk) (hreg _ p hj) hT.contDiffAt hTe).2
    · obtain rfl : e = e' := by
        obtain ⟨-, -, h3⟩ := hedge e p hj
        obtain ⟨h1', h2', -⟩ := hedge e' p hk
        refine Subtype.ext ((Finset.eq_of_subset_of_card_le ?_ (le_of_eq ?_)).symm)
        · rw [heq e, heq e']
          exact Finset.insert_subset (by simpa using h3 _ h1'.le)
            (Finset.singleton_subset_iff.2 (by simpa using h3 _ (by linarith)))
        · rw [e.2.2, e'.2.2]
      exact hsame _ p hj
  -- the charts across the triangles
  have htri : ∀ t : {t : Finset V // t ∈ W.faces ∧ t.card = 3},
      ∃ f : M → EuclideanSpace ℝ (Fin 3),
      (∀ q, W.carrier q = t.1 → ∃ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
        q ∈ ψ.source ∧ ψ.source ⊆ W.openStar t.1 ∧ ⇑ψ = f ∧
        (∀ r ∈ ψ.source, W.IsRegularAt ψ r) ∧
        (P.IsSided side → (∀ u ∈ t.1, side u = 0) →
          ∀ r ∈ ψ.source, SignType.sign (ψ r 0) = SignType.sign (W.height side r))) ∧
      ∀ j, vts j ⊆ t.1 → ∀ q ∈ C j, W.carrier q = t.1 →
        ∃ T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
          ContDiffAt ℝ ∞ T (χ j q) ∧ ∀ᶠ r in 𝓝 q, f r = T (χ j r) := by
    rintro ⟨t, ht, htc⟩
    obtain ⟨v, w, i, -, -, -, rfl⟩ := Finset.card_eq_three.1 htc
    have hS : {j : J | vts j ⊆ {v, w, i}}.Finite := by
      refine ((({v, w, i} : Finset V).finite_toSet.image Sum.inl).union
        ((((({v, w, i} : Finset V).powerset).finite_toSet).preimage
          Subtype.val_injective.injOn).image Sum.inr)).subset ?_
      rintro (u | e) h
      · exact Or.inl ⟨u, Finset.singleton_subset_iff.1 h, rfl⟩
      · exact Or.inr ⟨e, Finset.mem_powerset.2 h, rfl⟩
    obtain ⟨f, h1, h2⟩ := P.exists_triangleChart side htc ht χ hS C
      (fun j _ => ⟨(hC j).1, (hC j).2.1⟩) (fun j _ => hreg j)
      (fun j hj T hT hT' => hform j T hT (Finset.Subset.trans hj hT'))
      fun j _ k _ => hcompat j k
    exact ⟨f, h1, h2⟩
  choose f hf hfC using htri
  -- the atlas
  let IsTriChart : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)) → Prop := fun φ =>
    ∃ t : {t : Finset V // t ∈ W.faces ∧ t.card = 3}, φ.source ⊆ W.openStar t.1 ∧ ⇑φ = f t ∧
      ∀ r ∈ φ.source, W.IsRegularAt φ r
  let IsTetChart : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)) → Prop := fun φ =>
    (∀ r ∈ φ.source, W.IsRegularAt φ r) ∧ ∀ r ∈ φ.source, (W.carrier r).card = 4
  let A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) :=
    range (fun j => (χ j).restrOpen (D j) (hD j)) ∪ {φ | IsTriChart φ} ∪ {φ | IsTetChart φ}
  have hAreg : ∀ φ ∈ A, ∀ r ∈ φ.source, W.IsRegularAt φ r := by
    rintro φ ((⟨j, rfl⟩ | ⟨t, -, -, h⟩) | h) r hr
    · exact hreg j r hr.1
    · exact h r hr
    · exact h.1 r hr
  have hsmooth : ∀ φ ∈ A, ∀ ψ ∈ A, ∀ p ∈ φ.source, p ∈ ψ.source →
      ContDiffAt ℝ ∞ (ψ ∘ φ.symm) (φ p) := by
    intro φ hφ ψ hψ p hpφ hpψ
    by_cases h4 : (W.carrier p).card = 4
    · exact contDiffAt_trans_of_tetrahedron P hpφ h4 (hAreg φ hφ p hpφ) (hAreg ψ hψ p hpψ)
    have hcard : ∀ t : {t : Finset V // t ∈ W.faces ∧ t.card = 3}, p ∈ W.openStar t.1 →
        W.carrier p = t.1 := fun t ht =>
      (Finset.eq_of_subset_of_card_le ht (by
        rw [t.2.2]
        have := P.card_le_four (W.carrier_mem p)
        omega)).symm
    have hct : ∀ (j : J) t (χ' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))),
        p ∈ ((χ j).restrOpen (D j) (hD j)).source → p ∈ χ'.source →
        χ'.source ⊆ W.openStar t → ∀ ht : t ∈ W.faces ∧ t.card = 3, ⇑χ' = f ⟨t, ht⟩ →
        W.IsRegularAt χ' p →
        ContDiffAt ℝ ∞ (χ' ∘ (χ j).symm) (χ j p) ∧ ContDiffAt ℝ ∞ (χ j ∘ χ'.symm) (χ' p) := by
      intro j t χ' hj hp' hsub ht hf' hr'
      have hcar := hcard ⟨t, ht⟩ (hsub hp')
      obtain ⟨T, hT, hTe⟩ := hfC ⟨t, ht⟩ j (hcar ▸ hvts j p hj.1) p ((hC j).2.2 hj.2) hcar
      exact contDiffAt_trans_of_comp P hj.1 hp' (hreg j p hj.1) hr' hT
        (by rw [hf']; exact hTe)
    rcases hφ with (⟨j, rfl⟩ | ⟨t, hts, htf, htr⟩) | htet
    · rcases hψ with (⟨k, rfl⟩ | ⟨t, hts, htf, htr⟩) | htet
      · exact hcompat j k p hpφ.1 hpψ.1
      · exact (hct j t.1 ψ hpφ hpψ hts t.2 htf (htr p hpψ)).1
      · exact absurd (htet.2 p hpψ) h4
    · rcases hψ with (⟨k, rfl⟩ | ⟨t', hts', htf', htr'⟩) | htet
      · exact (hct k t.1 φ hpψ hpφ hts t.2 htf (htr p hpφ)).2
      · obtain rfl : t = t' :=
          Subtype.ext ((hcard t (hts hpφ)).symm.trans (hcard t' (hts' hpψ)))
        refine contDiffAt_id.congr_of_eventuallyEq ?_
        filter_upwards [φ.open_target.mem_nhds (φ.map_source hpφ)] with y hy
        rw [Function.comp_apply, htf', ← htf, φ.right_inv hy, id]
      · exact absurd (htet.2 p hpψ) h4
    · exact absurd (htet.2 p hpφ) h4
  have hcover : ∀ p : M, ∃ φ ∈ A, p ∈ φ.source ∧ (P.IsSided side → W.height side p = 0 →
      ∀ r ∈ φ.source, SignType.sign (φ r 0) = SignType.sign (W.height side r)) := by
    intro p
    have hcar := W.carrier_mem p
    have hpos := (W.carrier_nonempty p).card_pos
    have hle := P.card_le_four hcar
    obtain h | h | h | h : (W.carrier p).card = 1 ∨ (W.carrier p).card = 2 ∨
        (W.carrier p).card = 3 ∨ (W.carrier p).card = 4 := by omega
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h
      have h1 := W.sum_carrier p
      rw [hv, Finset.sum_singleton] at h1
      have hp : p ∈ D (Sum.inl v) := show (13 / 16 : ℝ) < W.weight v p by rw [h1]; norm_num
      refine ⟨_, Or.inl (Or.inl ⟨Sum.inl v, rfl⟩), ⟨(hC _).2.1 ((hC _).2.2 hp), hp⟩,
        fun hP h0 r hr => hvsign v hP ?_ r hr.1⟩
      exact hP.height_eq_zero_iff.1 h0 v (hv ▸ Finset.mem_singleton_self v)
    · set e : {e : Finset V // e ∈ W.faces ∧ e.card = 2} := ⟨W.carrier p, hcar, h⟩
      have h1 := W.sum_carrier p
      rw [show W.carrier p = {ev e, ew e} from heq e, Finset.sum_pair (hne e)] at h1
      suffices ∃ j, p ∈ D j ∧ vts j ⊆ {ev e, ew e} by
        obtain ⟨j, hp, hj⟩ := this
        refine ⟨_, Or.inl (Or.inl ⟨j, rfl⟩), ⟨(hC _).2.1 ((hC _).2.2 hp), hp⟩,
          fun hP h0 r hr => hsign j hP (fun u hu => ?_) r hr.1⟩
        have hu' : u ∈ e.1 := (heq e).symm ▸ hj hu
        exact hP.height_eq_zero_iff.1 h0 u hu'
      rcases le_or_gt (W.weight (ew e) p) (5 / 32) with hw | hw
      · exact ⟨Sum.inl (ev e), show (13 / 16 : ℝ) < _ by linarith, by simp [vts]⟩
      rcases le_or_gt (27 / 32) (W.weight (ew e) p) with hw' | hw'
      · exact ⟨Sum.inl (ew e), show (13 / 16 : ℝ) < _ by linarith, by simp [vts]⟩
      · exact ⟨Sum.inr e, ⟨⟨hw, hw'⟩, by linarith [hδ e]⟩, (heq e).le⟩
    · obtain ⟨ψ, hp, hsub, hψf, hr, hsgn⟩ := hf ⟨W.carrier p, hcar, h⟩ p rfl
      exact ⟨ψ, Or.inl (Or.inr ⟨_, hsub, hψf, hr⟩), hp,
        fun hP h0 => hsgn hP (hP.height_eq_zero_iff.1 h0)⟩
    · obtain ⟨v, hv⟩ := W.carrier_nonempty p
      obtain ⟨e, hes, hef⟩ := P.exists_chart v
      refine ⟨e.restrOpen _ (isOpen_openStar (W.carrier p)), Or.inr ⟨fun r hr => ?_,
          fun r hr => ?_⟩,
        ⟨hes ▸ Finset.singleton_subset_iff.2 hv, show W.carrier p ⊆ W.carrier p from subset_rfl⟩,
        fun hP h0 => absurd h (hP.card_ne_four h0)⟩
      · simp only [OpenPartialHomeomorph.coe_restrOpen, hef]
        exact P.isRegularAt_linearMapAt (hes ▸ hr.1)
      · exact le_antisymm (P.card_le_four (W.carrier_mem r)) (h ▸ Finset.card_le_card hr.2)
  choose chart hchartA hchartp hchartsign using hcover
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M :=
    ⟨A, chart, hchartp, hchartA⟩
  refine ⟨cs, ?_, fun v p hp => ?_, fun p =>
    ⟨chart p, hchartA p, hchartp p, hAreg _ (hchartA p) p (hchartp p), hchartsign p⟩⟩
  swap
  · have h1 := W.sum_carrier p
    rw [hp, Finset.sum_singleton] at h1
    have hpD : p ∈ D (Sum.inl v) := show (13 / 16 : ℝ) < W.weight v p by rw [h1]; norm_num
    exact ⟨_, Or.inl (Or.inl ⟨Sum.inl v, rfl⟩), ⟨(hC _).2.1 ((hC _).2.2 hpD), hpD⟩, hχvf v⟩
  let _ := cs
  refine isManifold_of_contDiffOn (𝓡 3) ∞ M fun e e' he he' => ?_
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, range_id, inter_univ, preimage_id]
  intro y hy
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hy
  have := hsmooth e he e' he' (e.symm y) (e.map_target hy.1) hy.2
  rw [e.right_inv hy.1] at this
  exact this.contDiffWithinAt

end VertexMaps

end Manifold3
