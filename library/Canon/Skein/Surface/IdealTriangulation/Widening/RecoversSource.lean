import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Canon.Skein.Surface.IdealTriangulation.Sanity


noncomputable section
open Set SurfaceFramedLink CombinatorialTriangulation
local notation "𝕀" => Ioo (-1 : ℝ) 1
namespace IdealTriangulationSanity
variable (Δ : CombinatorialTriangulation)


open Metric in
theorem exists_homeomorph_idealTriangle_disk (p q r : ℂ) (hp : p ∈ sphere (0 : ℂ) 1)
    (hq : q ∈ sphere (0 : ℂ) 1) (hr : r ∈ sphere (0 : ℂ) 1) (hpq : p ≠ q) (hqr : q ≠ r)
    (hpr : p ≠ r) :
    ∃ Φ : stdSimplex ℝ (Fin 3) ≃ₜ closedBall (0 : ℂ) 1,
      ((Φ (vertex 0) : ℂ) = p ∧ (Φ (vertex 1) : ℂ) = q ∧ (Φ (vertex 2) : ℂ) = r) ∧
      (0 < (q - p).re * (r - p).im - (q - p).im * (r - p).re →
        ∀ i, ∀ x ∈ idealTriangleSide i,
          0 < ((Φ x : ℂ) - Φ (vertex i)).re * ((Φ (vertex (i + 1)) : ℂ) - Φ (vertex i)).im -
            ((Φ x : ℂ) - Φ (vertex i)).im * ((Φ (vertex (i + 1)) : ℂ) - Φ (vertex i)).re) ∧
      (fun x => (Φ x : ℂ)) '' idealTriangle = closedBall 0 1 \ {p, q, r} ∧
      (∀ i, ∃ z ∈ sphere (0 : ℂ) 1 \ {p, q, r},
        (fun x => (Φ x : ℂ)) '' idealTriangleSide i =
          connectedComponentIn (sphere (0 : ℂ) 1 \ {p, q, r}) z) ∧
      ∀ C : Set ℂ, (∃ z ∈ sphere (0 : ℂ) 1 \ {p, q, r},
          C = connectedComponentIn (sphere (0 : ℂ) 1 \ {p, q, r}) z) →
        ∃! i, (fun x => (Φ x : ℂ)) '' idealTriangleSide i = C := by
  have coords : ∀ x : stdSimplex ℝ (Fin 3),
      0 ≤ x.1 0 ∧ 0 ≤ x.1 1 ∧ 0 ≤ x.1 2 ∧ x.1 0 + x.1 1 + x.1 2 = 1 := fun x => by
    obtain ⟨h0, hs⟩ := x.2
    rw [Fin.sum_univ_three] at hs
    exact ⟨h0 0, h0 1, h0 2, hs⟩
  have tri : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide
  have side_iff : ∀ (i : Fin 3) (x : stdSimplex ℝ (Fin 3)),
      x ∈ idealTriangleSide i ↔ x.1 (i + 2) = 0 ∧ 0 < x.1 i ∧ x.1 i < 1 := by
    intro i x
    obtain ⟨h0, h1, h2, hs⟩ := coords x
    constructor
    · rintro ⟨hx, hi⟩
      have a0 := hx 0
      have a1 := hx 1
      have a2 := hx 2
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simp only [Fin.isValue, Fin.reduceAdd] at hi ⊢ <;>
        refine ⟨hi, lt_of_le_of_ne (by assumption) ?_, lt_of_le_of_ne (by linarith) ?_⟩ <;>
        intro h <;>
        first | exact a0 (by linarith) | exact a1 (by linarith) | exact a2 (by linarith)
    · rintro ⟨hi, hp, hl⟩
      refine ⟨fun j hj => ?_, hi⟩
      rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
        simp only [Fin.isValue, Fin.reduceAdd] at hi hp hl hj <;> linarith
  have edge_coords : ∀ (i : Fin 3) (t : unitInterval),
      (triangleEdge i t).1 i = 1 - (t : ℝ) ∧ (triangleEdge i t).1 (i + 1) = t ∧
        (triangleEdge i t).1 (i + 2) = 0 := by
    intro i t
    show ((1 - (t : ℝ)) • Pi.single i 1 + (t : ℝ) • Pi.single (i + 1) 1 : Fin 3 → ℝ) i = _ ∧
      ((1 - (t : ℝ)) • Pi.single i 1 + (t : ℝ) • Pi.single (i + 1) 1 : Fin 3 → ℝ) (i + 1) = _ ∧
      ((1 - (t : ℝ)) • Pi.single i 1 + (t : ℝ) • Pi.single (i + 1) 1 : Fin 3 → ℝ) (i + 2) = _
    rcases fin3_cases i with rfl | rfl | rfl <;> simp
  have conn : ∀ i : Fin 3, IsConnected (idealTriangleSide i) := by
    intro i
    let par : Ioo (0 : ℝ) 1 → unitInterval := fun s =>
      ⟨1 - (s : ℝ), by linarith [s.2.2], by linarith [s.2.1]⟩
    have hpar : Continuous par := Continuous.subtype_mk (by fun_prop) _
    have hrange : range (fun s => triangleEdge i (par s)) = idealTriangleSide i := by
      ext x
      constructor
      · rintro ⟨s, rfl⟩
        obtain ⟨e0, -, e2⟩ := edge_coords i (par s)
        rw [side_iff, e0, e2]
        exact ⟨rfl, by simp [par]; exact s.2.1, by simp [par]; exact s.2.2⟩
      · intro hx
        obtain ⟨hi, hp, hl⟩ := (side_iff i x).1 hx
        obtain ⟨h0, h1, h2, hs⟩ := coords x
        refine ⟨⟨x.1 i, hp, hl⟩, ?_⟩
        obtain ⟨e0, e1, e2⟩ := edge_coords i (par ⟨x.1 i, hp, hl⟩)
        apply Subtype.ext
        funext j
        rcases tri i j with rfl | rfl | rfl
        · rw [e0]; simp [par]
        · rw [e1]
          simp only [par]
          rcases fin3_cases i with rfl | rfl | rfl <;>
            simp only [Fin.isValue, Fin.reduceAdd] at hi ⊢ <;> linarith
        · rw [e2, hi]
    have : ConnectedSpace (Ioo (0 : ℝ) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_Ioo (by norm_num))
    rw [← hrange]
    exact isConnected_range ((triangleEdge i).continuous.comp hpar)
  set B : Set (stdSimplex ℝ (Fin 3)) := {y | y ∈ idealTriangle ∧ ∃ j, y.1 j = 0} with hBdef
  have comp : ∀ (i : Fin 3) (x : stdSimplex ℝ (Fin 3)), x ∈ idealTriangleSide i →
      connectedComponentIn B x = idealTriangleSide i := by
    intro i x hx
    have hsub : idealTriangleSide i ⊆ B := fun y hy => ⟨hy.1, i + 2, hy.2⟩
    refine subset_antisymm ?_
      ((conn i).isPreconnected.subset_connectedComponentIn hx hsub)
    have hC := isPreconnected_connectedComponentIn (F := B) (x := x)
    have hCB := connectedComponentIn_subset B x
    have hxC : x ∈ connectedComponentIn B x := mem_connectedComponentIn (hsub hx)
    have hcl : ∀ k : Fin 3, IsClosed {y : stdSimplex ℝ (Fin 3) | y.1 k = 0} := fun k =>
      isClosed_eq ((continuous_apply k).comp continuous_subtype_val) continuous_const
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hC {y | y.1 (i + 2) = 0}
        ({y | y.1 i = 0} ∪ {y | y.1 (i + 1) = 0}) (hcl _) ((hcl _).union (hcl _))
        (fun y hy => by
          obtain ⟨-, j, hj⟩ := hCB hy
          rcases tri i j with rfl | rfl | rfl
          · exact Or.inr (Or.inl hj)
          · exact Or.inr (Or.inr hj)
          · exact Or.inl hj)
        (Set.eq_empty_iff_forall_notMem.2 fun y ⟨hy, h2, h01⟩ => by
          obtain ⟨hyT, -⟩ := hCB hy
          obtain ⟨g0, g1, g2, gs⟩ := coords y
          simp only [Set.mem_ofPred_eq, mem_union] at h2 h01
          have a0 := hyT 0
          have a1 := hyT 1
          have a2 := hyT 2
          rcases fin3_cases i with rfl | rfl | rfl <;>
            simp only [Fin.isValue, Fin.reduceAdd] at h2 h01 <;>
            rcases h01 with h | h <;>
            first | exact a0 (by linarith) | exact a1 (by linarith) | exact a2 (by linarith))
      with h | h
    · exact fun y hy => ⟨(hCB hy).1, h hy⟩
    · exfalso
      obtain ⟨hxT, -⟩ := hsub hx
      obtain ⟨g0, g1, g2, gs⟩ := coords x
      have a0 := hxT 0
      have a1 := hxT 1
      have a2 := hxT 2
      have h2 := hx.2
      have h01 := h hxC
      simp only [Set.mem_ofPred_eq, mem_union] at h01
      rcases fin3_cases i with rfl | rfl | rfl <;>
        simp only [Fin.isValue, Fin.reduceAdd] at h2 h01 <;>
        rcases h01 with h | h <;>
        first | exact a0 (by linarith) | exact a1 (by linarith) | exact a2 (by linarith)
  have hid : ∀ x : stdSimplex ℝ (Fin 3), x ∈ idealTriangle ↔ ∀ k, x ≠ vertex k := by
    intro x
    obtain ⟨g0, g1, g2, gs⟩ := coords x
    constructor
    · rintro hx k rfl
      exact hx k (Pi.single_eq_same k 1)
    · intro hx j hj
      apply hx j
      apply Subtype.ext
      funext k
      rcases fin3_cases j with rfl | rfl | rfl <;> rcases fin3_cases k with rfl | rfl | rfl <;>
        simp [vertex] <;> linarith
  set K : Set ℂ := {z : ℂ | -1/3 ≤ z.re ∧ -1/3 ≤ z.im ∧ z.re + z.im ≤ 1/3} with hKdef
  have hKc : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    simp only [hKdef, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero] at hx hy ⊢
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith [hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
  have hKcl : IsClosed K :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le (Complex.continuous_re.add Complex.continuous_im) continuous_const))
  have hKo : IsOpen {z : ℂ | -1/3 < z.re ∧ -1/3 < z.im ∧ z.re + z.im < 1/3} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))
  have hKn : K ∈ nhds (0 : ℂ) :=
    Filter.mem_of_superset (hKo.mem_nhds (by norm_num))
      fun _ hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  have hKb : Bornology.IsBounded K := by
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz => ?_
    rw [mem_closedBall, dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    obtain ⟨h1, h2, h3⟩ := hz
    have a1 : |z.re| ≤ 2 / 3 := abs_le.2 ⟨by linarith, by linarith⟩
    have a2 : |z.im| ≤ 2 / 3 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hKi : interior K = {z : ℂ | -1/3 < z.re ∧ -1/3 < z.im ∧ z.re + z.im < 1/3} := by
    refine subset_antisymm (fun z hz => ?_)
      (interior_maximal (fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) hKo)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
    have hm : ∀ w : ℂ, ‖w‖ < ε → -1/3 ≤ (z + w).re ∧ -1/3 ≤ (z + w).im ∧
        (z + w).re + (z + w).im ≤ 1/3 := fun w hw =>
      hb (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hw)
    have h2 : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; exact half_lt_self hε
    have e1 := hm (-((ε / 2 : ℝ) : ℂ)) (by rw [norm_neg]; exact h2)
    have e2 := hm (-(((ε / 2 : ℝ) : ℂ) * Complex.I))
      (by rw [norm_neg, norm_mul, Complex.norm_I, mul_one]; exact h2)
    have e3 := hm ((ε / 2 : ℝ) : ℂ) h2
    simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, sub_zero, add_zero, neg_zero] at e1 e2 e3
    exact ⟨by linarith [e1.1], by linarith [e2.2.1], by linarith [e3.2.2]⟩
  let P : stdSimplex ℝ (Fin 3) → ℂ := fun x =>
    ((x.1 0 - 1/3 : ℝ) : ℂ) + ((x.1 1 - 1/3 : ℝ) : ℂ) * Complex.I
  have hPre : ∀ x, (P x).re = x.1 0 - 1/3 := fun x => by simp [P]
  have hPim : ∀ x, (P x).im = x.1 1 - 1/3 := fun x => by simp [P]
  have hPK : ∀ x, P x ∈ K := fun x => by
    obtain ⟨g0, g1, g2, gs⟩ := coords x
    show -1/3 ≤ (P x).re ∧ -1/3 ≤ (P x).im ∧ (P x).re + (P x).im ≤ 1/3
    rw [hPre, hPim]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hPinj : Function.Injective P := fun x y hxy => by
    have hr := congrArg Complex.re hxy
    have hi := congrArg Complex.im hxy
    rw [hPre, hPre] at hr
    rw [hPim, hPim] at hi
    obtain ⟨-, -, -, xs⟩ := coords x
    obtain ⟨-, -, -, ys⟩ := coords y
    apply Subtype.ext
    funext j
    rcases fin3_cases j with rfl | rfl | rfl <;> linarith
  have hPsurj : ∀ z ∈ K, ∃ x, P x = z := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := hz
    refine ⟨⟨![z.re + 1/3, z.im + 1/3, 1/3 - z.re - z.im], fun j => ?_, ?_⟩, ?_⟩
    · rcases fin3_cases j with rfl | rfl | rfl <;> simp <;> linarith
    · simp [Fin.sum_univ_three]; ring
    · apply Complex.ext <;> simp [P]
  have hPc : Continuous P := by
    have hc : ∀ j : Fin 3, Continuous fun x : stdSimplex ℝ (Fin 3) => x.1 j := fun j =>
      (continuous_apply j).comp continuous_subtype_val
    exact (Complex.continuous_ofReal.comp ((hc 0).sub continuous_const)).add
      ((Complex.continuous_ofReal.comp ((hc 1).sub continuous_const)).mul continuous_const)
  have hbd : ∀ x, (∃ j, x.1 j = 0) ↔ P x ∈ frontier K := fun x => by
    obtain ⟨g0, g1, g2, gs⟩ := coords x
    rw [frontier, hKcl.closure_eq, hKi]
    show _ ↔ P x ∈ K ∧ ¬(-1/3 < (P x).re ∧ -1/3 < (P x).im ∧ (P x).re + (P x).im < 1/3)
    rw [hPre, hPim]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨hPK x, fun ⟨a, b, c⟩ => ?_⟩
      rcases fin3_cases j with rfl | rfl | rfl <;> linarith
    · rintro ⟨-, hn⟩
      by_contra hne
      push Not at hne
      exact hn ⟨by linarith [lt_of_le_of_ne g0 (hne 0).symm],
        by linarith [lt_of_le_of_ne g1 (hne 1).symm],
        by linarith [lt_of_le_of_ne g2 (hne 2).symm]⟩
  have hpn : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 hp
  have hqn : ‖q‖ = 1 := mem_sphere_zero_iff_norm.1 hq
  have hrn : ‖r‖ = 1 := mem_sphere_zero_iff_norm.1 hr
  have hind : LinearIndependent ℝ ![p - r, q - r] := by
    have hcos : EuclideanGeometry.Cospherical ({p, q, r} : Set ℂ) := by
      refine ⟨0, 1, fun z hz => ?_⟩
      rcases hz with rfl | rfl | rfl
      exacts [hp, hq, hr]
    have hai := hcos.affineIndependent (p := ![p, q, r])
      (by rintro _ ⟨i, rfl⟩; fin_cases i <;> simp)
      (by
        intro i j h
        fin_cases i <;> fin_cases j <;> simp at h ⊢ <;>
          first | exact absurd h ‹_› | exact absurd h.symm ‹_›)
    rw [affineIndependent_iff_not_collinear_set] at hai
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    by_contra hne
    apply hai
    rw [collinear_iff_of_mem (p₀ := r) (by simp)]
    by_cases hs : s = 0
    · subst hs
      have ht : t ≠ 0 := fun ht => hne ⟨rfl, ht⟩
      rw [zero_smul, zero_add, smul_eq_zero] at hst
      exact absurd (sub_eq_zero.1 (hst.resolve_left ht)) hqr
    · refine ⟨q - r, ?_⟩
      rintro z (rfl | rfl | rfl)
      · refine ⟨-t / s, ?_⟩
        rw [Complex.real_smul, Complex.real_smul] at hst
        rw [vadd_eq_add, Complex.real_smul]
        have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
        push_cast
        field_simp
        linear_combination hst
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
  let L₀ : ℂ →ₗ[ℝ] ℂ := Complex.reLm.smulRight (p - r) + Complex.imLm.smulRight (q - r)
  have hL₀ : ∀ z, L₀ z = z.re • (p - r) + z.im • (q - r) := fun z => rfl
  have hinj : Function.Injective L₀ := by
    refine (injective_iff_map_eq_zero L₀).2 fun z hz => ?_
    rw [hL₀] at hz
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hind z.re z.im hz
    exact Complex.ext h1 h2
  let L : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofInjectiveEndo L₀ hinj).toContinuousLinearEquiv
  have hL : ∀ z, L z = z.re • (p - r) + z.im • (q - r) := fun z => rfl
  let c : ℂ := (p + q + r) / 3
  have hc : ‖c‖ < 1 := by
    have h2 : ‖p + q‖ < 2 := by
      have := norm_add_lt_of_not_sameRay (x := p) (y := q)
        (fun h => hpq (h.eq_of_norm_eq (by rw [hpn, hqn])))
      rwa [hpn, hqn, one_add_one_eq_two] at this
    have h3 : ‖p + q + r‖ < 3 := (norm_add_le _ _).trans_lt (by rw [hrn]; linarith)
    show ‖(p + q + r) / 3‖ < 1
    rw [norm_div, Complex.norm_ofNat]
    linarith
  set S : Set ℂ := L '' K with hSdef
  set T : Set ℂ := closedBall (-c) 1 with hTdef
  have hSc : Convex ℝ S := hKc.linear_image (L : ℂ →ₗ[ℝ] ℂ)
  have hSn : S ∈ nhds (0 : ℂ) := by
    have := L.toHomeomorph.isOpenMap.image_mem_nhds hKn
    simpa using this
  have hScl : IsClosed S := L.toHomeomorph.isClosedMap _ hKcl
  have hSb : Bornology.IsBounded S :=
    ((Metric.isCompact_of_isClosed_isBounded hKcl hKb).image L.continuous).isBounded
  have hTc : Convex ℝ T := convex_closedBall _ _
  have hTn : T ∈ nhds (0 : ℂ) :=
    closedBall_mem_nhds_of_mem (by rw [mem_ball, dist_eq_norm, zero_sub, neg_neg]; exact hc)
  have hTb : Bornology.IsBounded T := isBounded_closedBall
  let h := gaugeRescaleHomeomorph S T hSc hSn (NormedSpace.isVonNBounded_of_isBounded ℝ hSb)
    hTc hTn (NormedSpace.isVonNBounded_of_isBounded ℝ hTb)
  have hST : h '' S = T := by
    have := image_gaugeRescaleHomeomorph_closure hSc hSn
      (NormedSpace.isVonNBounded_of_isBounded ℝ hSb) hTc hTn
      (NormedSpace.isVonNBounded_of_isBounded ℝ hTb)
    rwa [hScl.closure_eq, isClosed_closedBall.closure_eq] at this
  have hF : h '' frontier S = sphere (-c) 1 := by
    rw [h.image_frontier, hST, frontier_closedBall' (-c) 1]
  have hFS : frontier S = L '' frontier K := (L.toHomeomorph.image_frontier K).symm
  have hTmem : ∀ w, w ∈ T ↔ c + w ∈ closedBall (0 : ℂ) 1 := fun w => by
    rw [hTdef, mem_closedBall, mem_closedBall, dist_eq_norm, dist_eq_norm, sub_neg_eq_add,
      sub_zero, add_comm]
  have hTsph : ∀ w, w ∈ sphere (-c) 1 ↔ c + w ∈ sphere (0 : ℂ) 1 := fun w => by
    rw [mem_sphere, mem_sphere, dist_eq_norm, dist_eq_norm, sub_neg_eq_add, sub_zero, add_comm]
  have hmem : ∀ x, c + h (L (P x)) ∈ closedBall (0 : ℂ) 1 := fun x =>
    (hTmem _).1 (hST ▸ mem_image_of_mem h (mem_image_of_mem L (hPK x)))
  let f : stdSimplex ℝ (Fin 3) → closedBall (0 : ℂ) 1 := fun x => ⟨c + h (L (P x)), hmem x⟩
  have hfc : Continuous f :=
    Continuous.subtype_mk (continuous_const.add (h.continuous.comp (L.continuous.comp hPc))) _
  have hfb : Function.Bijective f := by
    refine ⟨fun x y hxy => hPinj (L.injective (h.injective
      (add_left_cancel (congrArg Subtype.val hxy)))), fun w => ?_⟩
    have hw : (w : ℂ) - c ∈ T := (hTmem _).2 (by rw [add_sub_cancel]; exact w.2)
    rw [← hST] at hw
    obtain ⟨s, ⟨z, hz, rfl⟩, hzw⟩ := hw
    obtain ⟨x, rfl⟩ := hPsurj z hz
    exact ⟨x, Subtype.ext (by show c + h (L (P x)) = w; rw [hzw, add_sub_cancel])⟩
  let Φ : stdSimplex ℝ (Fin 3) ≃ₜ closedBall (0 : ℂ) 1 :=
    hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)
  have hΦ : ∀ x, (Φ x : ℂ) = c + h (L (P x)) := fun x => rfl
  have hsph : ∀ x, (∃ j, x.1 j = 0) ↔ (Φ x : ℂ) ∈ sphere (0 : ℂ) 1 := fun x => by
    rw [hΦ, ← hTsph, ← hF, h.injective.mem_set_image, hFS, L.injective.mem_set_image, hbd]
  have hvert : ∀ k : Fin 3, (Φ (vertex k) : ℂ) = ![p, q, r] k := by
    intro k
    have hM : L (P (vertex k)) = ![p, q, r] k - c := by
      rw [hL, hPre, hPim, Complex.real_smul, Complex.real_smul]
      fin_cases k <;> simp [vertex, c] <;> ring
    have hfrS : L (P (vertex k)) ∈ frontier S := by
      rw [hFS]
      refine mem_image_of_mem L ((hbd _).1 ⟨k + 1, ?_⟩)
      fin_cases k <;> simp [vertex]
    have hfrT : L (P (vertex k)) ∈ frontier T := by
      rw [hTdef, frontier_closedBall' (-c) 1, hTsph, hM, add_sub_cancel]
      fin_cases k
      exacts [hp, hq, hr]
    have g1 := (gauge_eq_one_iff_mem_frontier hSc hSn).2 hfrS
    have g2 := (gauge_eq_one_iff_mem_frontier hTc hTn).2 hfrT
    have hfix : h (L (P (vertex k))) = L (P (vertex k)) := by
      show gaugeRescale S T _ = _
      rw [gaugeRescale_def, g1, g2, div_one, one_smul]
    rw [hΦ, hfix, hM, add_sub_cancel]
  have hv0 : (Φ (vertex 0) : ℂ) = p := hvert 0
  have hv1 : (Φ (vertex 1) : ℂ) = q := hvert 1
  have hv2 : (Φ (vertex 2) : ℂ) = r := hvert 2
  have hLP : ∀ x : stdSimplex ℝ (Fin 3),
      L (P x) = (x.1 0 : ℂ) * p + (x.1 1 : ℂ) * q + (x.1 2 : ℂ) * r - c := fun x => by
    obtain ⟨-, -, -, xs⟩ := coords x
    have xs' : (x.1 0 : ℂ) + x.1 1 + x.1 2 = 1 := by exact_mod_cast xs
    rw [hL, hPre, hPim, Complex.real_smul, Complex.real_smul]
    show _ = _ - (p + q + r) / 3
    push_cast
    linear_combination (-r) * xs'
  have hgS : ∀ x : stdSimplex ℝ (Fin 3), (∃ j, x.1 j = 0) → gauge S (L (P x)) = 1 :=
    fun x hx => (gauge_eq_one_iff_mem_frontier hSc hSn).2
      (hFS ▸ mem_image_of_mem L ((hbd x).1 hx))
  have hΦb : ∀ x : stdSimplex ℝ (Fin 3), (∃ j, x.1 j = 0) →
      (Φ x : ℂ) = c + (1 / gauge T (L (P x))) • L (P x) := fun x hx => by
    rw [hΦ]
    show c + gaugeRescale S T _ = _
    rw [gaugeRescale_def, hgS x hx]
  have core : ∀ (x : stdSimplex ℝ (Fin 3)) (a b d : ℂ) (s t : ℝ), ‖a‖ = 1 → ‖b‖ = 1 →
      a ≠ b → 0 < s → 0 < t → s + t = 1 → L (P x) = (s : ℂ) * a + (t : ℂ) * b - c →
      c = (a + b + d) / 3 → (∃ j, x.1 j = 0) →
      0 < (b - a).re * (d - a).im - (b - a).im * (d - a).re →
      0 < ((Φ x : ℂ) - a).re * (b - a).im - ((Φ x : ℂ) - a).im * (b - a).re := by
    intro x a b d s t ha hb hab hs ht hst hm hcd hx hA
    have hΦx := hΦb x hx
    have hmem : L (P x) ∈ interior T := by
      rw [hTdef, interior_closedBall (-c) one_ne_zero, mem_ball, dist_eq_norm, sub_neg_eq_add,
        hm, sub_add_cancel, ← Complex.real_smul, ← Complex.real_smul]
      exact norm_combo_lt_of_ne ha.le hb.le hab hs ht hst
    have hg1 : gauge T (L (P x)) < 1 := interior_subset_gauge_lt_one T hmem
    have hg0 : 0 < gauge T (L (P x)) := by
      refine lt_of_le_of_ne (gauge_nonneg _) fun h0 => ?_
      have hsx := (hsph x).1 hx
      rw [hΦx, ← h0, div_zero, zero_smul, add_zero, mem_sphere_zero_iff_norm] at hsx
      exact absurd hsx hc.ne
    have hl : 1 < 1 / gauge T (L (P x)) := by rw [lt_div_iff₀ hg0, one_mul]; exact hg1
    rw [hΦx]
    generalize 1 / gauge T (L (P x)) = l at hl
    rw [hm, hcd]
    obtain rfl : s = 1 - t := by linarith
    simp only [Complex.sub_re, Complex.sub_im] at hA
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im, zero_mul, sub_zero, add_zero]
    linarith [mul_pos (sub_pos.2 hl) hA]
  have horient : 0 < (q - p).re * (r - p).im - (q - p).im * (r - p).re →
      ∀ i, ∀ x ∈ idealTriangleSide i,
        0 < ((Φ x : ℂ) - Φ (vertex i)).re * ((Φ (vertex (i + 1)) : ℂ) - Φ (vertex i)).im -
          ((Φ x : ℂ) - Φ (vertex i)).im * ((Φ (vertex (i + 1)) : ℂ) - Φ (vertex i)).re := by
    intro hA i x hx
    obtain ⟨hi, hpos, hlt⟩ := (side_iff i x).1 hx
    obtain ⟨g0, g1, g2, gs⟩ := coords x
    have hLx := hLP x
    rcases fin3_cases i with rfl | rfl | rfl <;>
      simp only [Fin.isValue, Fin.reduceAdd] at hi hpos hlt ⊢
    · rw [hv0, hv1]
      refine core x p q r (x.1 0) (x.1 1) hpn hqn hpq hpos (by linarith) (by linarith) ?_ rfl
        ⟨2, hi⟩ hA
      rw [hLx, hi]
      push_cast
      ring
    · rw [hv1, hv2]
      refine core x q r p (x.1 1) (x.1 2) hqn hrn hqr hpos (by linarith) (by linarith) ?_
        (show (p + q + r) / 3 = _ by ring) ⟨0, hi⟩
        (by simp only [Complex.sub_re, Complex.sub_im] at hA ⊢; linarith)
      rw [hLx, hi]
      push_cast
      ring
    · rw [hv2, hv0]
      refine core x r p q (x.1 2) (x.1 0) hrn hpn hpr.symm hpos (by linarith) (by linarith) ?_
        (show (p + q + r) / 3 = _ by ring) ⟨1, hi⟩
        (by simp only [Complex.sub_re, Complex.sub_im] at hA ⊢; linarith)
      rw [hLx, hi]
      push_cast
      ring
  have hpts : ∀ x, (Φ x : ℂ) ∈ ({p, q, r} : Set ℂ) ↔ ∃ k, x = vertex k := by
    intro x
    constructor
    · rintro (h0 | h0 | h0)
      · exact ⟨0, Φ.injective (Subtype.ext (h0.trans hv0.symm))⟩
      · exact ⟨1, Φ.injective (Subtype.ext (h0.trans hv1.symm))⟩
      · exact ⟨2, Φ.injective (Subtype.ext (h0.trans hv2.symm))⟩
    · rintro ⟨k, rfl⟩
      fin_cases k
      · exact Or.inl hv0
      · exact Or.inr (Or.inl hv1)
      · exact Or.inr (Or.inr hv2)
  have hin : ∀ x, x ∈ idealTriangle ↔ (Φ x : ℂ) ∉ ({p, q, r} : Set ℂ) := fun x => by
    rw [hid, hpts]
    push Not
    exact Iff.rfl
  have hB : ∀ x, x ∈ B ↔ (Φ x : ℂ) ∈ sphere (0 : ℂ) 1 \ {p, q, r} := fun x => by
    rw [hBdef, mem_ofPred_eq, hin, hsph, mem_sdiff, and_comm]
  set g : stdSimplex ℝ (Fin 3) → ℂ := fun x => (Φ x : ℂ) with hgdef
  have hg : Topology.IsEmbedding g :=
    Topology.IsEmbedding.subtypeVal.comp Φ.isEmbedding
  have hrange : sphere (0 : ℂ) 1 \ {p, q, r} ⊆ range g := fun z hz =>
    ⟨Φ.symm ⟨z, sphere_subset_closedBall hz.1⟩, by simp [hgdef]⟩
  have hcomp : ∀ (i : Fin 3) (x : stdSimplex ℝ (Fin 3)), x ∈ idealTriangleSide i →
      g '' idealTriangleSide i = connectedComponentIn (sphere (0 : ℂ) 1 \ {p, q, r}) (g x) := by
    intro i x hx
    have hsB : idealTriangleSide i ⊆ B := fun y hy => ⟨hy.1, i + 2, hy.2⟩
    refine subset_antisymm
      (((conn i).image g hg.continuous.continuousOn).isPreconnected.subset_connectedComponentIn
        (mem_image_of_mem g hx) (by rintro _ ⟨y, hy, rfl⟩; exact (hB y).1 (hsB hy))) ?_
    set C := connectedComponentIn (sphere (0 : ℂ) 1 \ {p, q, r}) (g x)
    have hCsub : C ⊆ range g := (connectedComponentIn_subset _ _).trans hrange
    have hCeq : g '' (g ⁻¹' C) = C := image_preimage_eq_of_subset hCsub
    have hpc : IsPreconnected (g ⁻¹' C) := by
      rw [← hg.isInducing.isPreconnected_image, hCeq]
      exact isPreconnected_connectedComponentIn
    have hpB : g ⁻¹' C ⊆ B := fun y hy => (hB y).2 (connectedComponentIn_subset _ _ hy)
    have hxC : x ∈ g ⁻¹' C := mem_connectedComponentIn ((hB x).1 (hsB hx))
    have := hpc.subset_connectedComponentIn hxC hpB
    rw [comp i x hx] at this
    rw [← hCeq]
    exact image_mono this
  have hcover : ∀ x ∈ B, ∃ i, x ∈ idealTriangleSide i := fun x hx => by
    have hx' : x ∈ {y : stdSimplex ℝ (Fin 3) | y ∈ idealTriangle ∧ ∃ j, y.1 j = 0} := hx
    rw [boundary_idealTriangle_eq_iUnion_idealTriangleSide.1] at hx'
    exact mem_iUnion.1 hx'
  have hne : ∀ i : Fin 3, (idealTriangleSide i).Nonempty := fun i =>
    ⟨_, triangleEdge_half_mem_idealTriangleSide i⟩
  refine ⟨Φ, ⟨hv0, hv1, hv2⟩, horient, ?_, fun i => ?_, fun C ⟨z, hz, hC⟩ => ?_⟩
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(Φ x).2, (hin x).1 hx⟩
    · rintro ⟨hz, hzn⟩
      refine ⟨Φ.symm ⟨z, hz⟩, (hin _).2 ?_, ?_⟩
      · simpa using hzn
      · simp
  · obtain ⟨x, hx⟩ := hne i
    exact ⟨g x, (hB x).1 ⟨hx.1, i + 2, hx.2⟩, hcomp i x hx⟩
  · obtain ⟨x, rfl⟩ := hrange hz
    obtain ⟨i, hi⟩ := hcover x ((hB x).2 hz)
    refine ⟨i, (hcomp i x hi).trans hC.symm, fun j hj => ?_⟩
    by_contra hji
    obtain ⟨y, hy⟩ := hne j
    have hgy : g y ∈ g '' idealTriangleSide i := by
      rw [hcomp i x hi, ← hC, ← hj]
      exact mem_image_of_mem g hy
    obtain ⟨y', hy', hyy⟩ := hgy
    rw [hg.injective hyy] at hy'
    exact Set.disjoint_left.1 (disjoint_idealTriangleSide hji) hy hy'

end IdealTriangulationSanity
end
