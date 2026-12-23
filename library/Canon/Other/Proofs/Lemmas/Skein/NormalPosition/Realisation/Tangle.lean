import Canon.Other.Proofs.Lemmas.Combinatorics.InvolutionOrbits
import Canon.Other.Proofs.Lemmas.Manifold.SmoothConcatenation
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Realisation.Directed
import Canon.Other.Proofs.Skein.Stated.Simple

/-!
# The tangle of a colouring

The strands of a colouring, glued at the spots, form arcs between spots on boundary edges and
loops. At the heights of the spots, interpolated along the strands, and framed vertically they
are an embedded diagram.

## Main results

* `Canon.IdealTriangulation.StrandChords.exists_tangle`
-/

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff

namespace Canon

section Velocity

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- A path that agrees on a unit interval with an immersed path moves there. -/
private lemma mfderivWithin_ne_zero_of_shift {x γ : ℝ → F} {D : Set ℝ} {a u : ℝ}
    (hx : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) x D (a + u)) (hu : u ∈ Icc (0 : ℝ) 1)
    (hD : ∀ v ∈ Icc (0 : ℝ) 1, a + v ∈ D) (he : ∀ v ∈ Icc (0 : ℝ) 1, x (a + v) = γ v)
    (hne : Skein.shadowVelocity γ u ≠ 0) :
    (show EuclideanSpace ℝ (Fin 2) from mfderivWithin 𝓘(ℝ) (𝓡∂ 2) x D (a + u) (1 : ℝ)) ≠ 0 := by
  intro h0
  refine hne ?_
  have hsh : HasDerivWithinAt (fun v : ℝ => a + v) 1 (Icc 0 1) u :=
    (hasDerivWithinAt_id u _).const_add a
  have hc := hx.hasMFDerivWithinAt.comp u hsh.hasFDerivWithinAt.hasMFDerivWithinAt
    fun v hv => hD v hv
  have hc' := hc.congr_of_eventuallyEq (f₁ := γ)
    (eventually_nhdsWithin_of_forall fun v hv => (he v hv).symm) (he u hu).symm
  rw [Skein.shadowVelocity, hc'.mfderivWithin
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one u hu))]
  exact (congrArg (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) x D (a + u)) (one_smul ℝ (1 : ℝ))).trans h0

/-- Running at a constant speed keeps a path moving. -/
private lemma mfderivWithin_ne_zero_of_scale {x : ℝ → F} {D s : Set ℝ} {N t : ℝ} (hN : N ≠ 0)
    (hx : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) x D (N * t)) (hs : UniqueDiffWithinAt ℝ s t)
    (hm : MapsTo (fun v => N * v) s D)
    (hne : (show EuclideanSpace ℝ (Fin 2) from
      mfderivWithin 𝓘(ℝ) (𝓡∂ 2) x D (N * t) (1 : ℝ)) ≠ 0) :
    (show EuclideanSpace ℝ (Fin 2) from
      mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (fun v => x (N * v)) s t (1 : ℝ)) ≠ 0 := by
  intro h0
  refine hne ?_
  have hd : HasDerivWithinAt (fun v : ℝ => N * v) N s t := by
    simpa using (hasDerivWithinAt_id t s).const_mul N
  have hc : mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (fun v => x (N * v)) s t = _ :=
    (hx.hasMFDerivWithinAt.comp t hd.hasFDerivWithinAt.hasMFDerivWithinAt hm).mfderivWithin
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hs)
  rw [hc] at h0
  set M : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderivWithin 𝓘(ℝ) (𝓡∂ 2) x D (N * t)
  have h1 : N • M 1 = 0 := by
    rw [← map_smul, smul_eq_mul, mul_one]
    exact (congrArg M (show N = (1 : ℝ) • N by simp)).trans h0
  exact (smul_eq_zero.1 h1).resolve_left hN

end Velocity

namespace IdealTriangulation.StrandChords

open Skein TriangleGluing

variable {S : MarkedSurface} {T : IdealTriangulation S} {c : Fin T.numFaces × Fin 3 → ℕ}

/-- Sequences of directed strands through all strands, each strand once, that follow the gluing:
either from the boundary to the boundary or round. -/
private structure IsRoute (hc : T.gluing.IsCornerData fun k => (c k : ℤ)) {m : ℕ}
    (L : Fin m → ℕ) (r : Fin m → ℕ → Spot c) : Prop where
  pos : ∀ i, 0 < L i
  step : ∀ i n, r i (n + 1) = glueSpot hc (otherEnd c (r i n))
  bijective : Bijective fun p : (Σ i, Fin (L i)) × Bool =>
    cond p.2 (otherEnd c (r p.1.1 p.1.2)) (r p.1.1 p.1.2)
  loop : ∀ i, glueSpot hc (r i 0) ≠ r i 0 → r i (L i) = r i 0
  last : ∀ i, glueSpot hc (r i 0) = r i 0 →
    glueSpot hc (otherEnd c (r i (L i - 1))) = otherEnd c (r i (L i - 1))

variable {hc : T.gluing.IsCornerData fun k => (c k : ℤ)} {m : ℕ} {L : Fin m → ℕ}
  {r : Fin m → ℕ → Spot c}

/-- Routes exist. -/
private lemma exists_isRoute (hc : T.gluing.IsCornerData fun k => (c k : ℤ)) :
    ∃ (m : ℕ) (L : Fin m → ℕ) (r : Fin m → ℕ → Spot c), IsRoute hc L r := by
  obtain ⟨m, L, r, hL, hstep, hbij, hend⟩ := InvolutionPair.exists_paths_and_cycles
    (a := glueSpot hc) (b := otherEnd c) (involutive_glueSpot hc) (involutive_otherEnd c)
    (otherEnd_ne c)
  refine ⟨m, L, r, hL, hstep, hbij,
    fun i h => (hend i).resolve_left fun h' => h h'.1, fun i h => ?_⟩
  refine ((hend i).resolve_right fun h' => ?_).2
  have e := hstep i (L i - 1)
  rw [Nat.sub_add_cancel (hL i), h'] at e
  have hne := hbij.1 (a₁ := (⟨i, ⟨0, hL i⟩⟩, false))
    (a₂ := (⟨i, ⟨L i - 1, Nat.sub_lt (hL i) one_pos⟩⟩, true))
  refine absurd (hne ?_) (by simp)
  simp only [cond_false, cond_true]
  rw [← involutive_glueSpot hc (otherEnd c _), ← e, h]

/-- A route starts each strand once and stops at each once. -/
private lemma IsRoute.eq_and_eq (h : IsRoute hc L r) {i j : Fin m} {n n' : ℕ} (hn : n < L i)
    (hn' : n' < L j) : (r i n = r j n' → i = j ∧ n = n') ∧
      (otherEnd c (r i n) = otherEnd c (r j n') → i = j ∧ n = n') ∧
      r i n ≠ otherEnd c (r j n') := by
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have := h.bijective.1 (a₁ := (⟨i, ⟨n, hn⟩⟩, false)) (a₂ := (⟨j, ⟨n', hn'⟩⟩, false)) e
    simp only [Prod.mk.injEq, and_true] at this
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 this
    exact ⟨rfl, congrArg Fin.val (eq_of_heq h')⟩
  · have := h.bijective.1 (a₁ := (⟨i, ⟨n, hn⟩⟩, true)) (a₂ := (⟨j, ⟨n', hn'⟩⟩, true)) e
    simp only [Prod.mk.injEq, and_true] at this
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 this
    exact ⟨rfl, congrArg Fin.val (eq_of_heq h')⟩
  · simpa using h.bijective.1 (a₁ := (⟨i, ⟨n, hn⟩⟩, false)) (a₂ := (⟨j, ⟨n', hn'⟩⟩, true)) e

/-- Steps after the first start at glued spots. -/
private lemma IsRoute.glueSide_succ (h : IsRoute hc L r) {i : Fin m} {n : ℕ} (hn : n + 1 < L i) :
    T.gluing.glueSide (r i (n + 1)).1 ≠ (r i (n + 1)).1 := fun e => by
  refine (h.eq_and_eq hn (Nat.lt_of_succ_lt hn)).2.2 ?_
  have e' : glueSpot hc (r i (n + 1)) = r i (n + 1) := by rw [glueSpot, if_pos e]
  rw [← e', h.step, involutive_glueSpot hc]

/-- All steps of a round route start at glued spots. -/
private lemma IsRoute.glueSide_of_loop (h : IsRoute hc L r) {i : Fin m}
    (ha : glueSpot hc (r i 0) ≠ r i 0) {n : ℕ} (hn : n < L i) :
    T.gluing.glueSide (r i n).1 ≠ (r i n).1 := by
  cases n with
  | zero => exact fun e => ha (by rw [glueSpot, if_pos e])
  | succ n => exact h.glueSide_succ hn

/-- Steps before the last, and all steps of a round route, stop at glued spots. -/
private lemma IsRoute.glueSide_otherEnd (h : IsRoute hc L r) {i : Fin m} {n : ℕ} (hn : n < L i)
    (hn' : n + 1 < L i ∨ glueSpot hc (r i 0) ≠ r i 0) :
    T.gluing.glueSide (otherEnd c (r i n)).1 ≠ (otherEnd c (r i n)).1 := fun e => by
  have e' : r i (n + 1) = otherEnd c (r i n) := by rw [h.step, glueSpot, if_pos e]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h' | h'
  · have ha := hn'.resolve_left (by omega)
    rw [show n + 1 = L i from h', h.loop i ha] at e'
    exact (h.eq_and_eq (h.pos i) hn).2.2 e'
  · exact (h.eq_and_eq h' hn).2.2 e'

/-- A round route continues after its last step with its first. -/
private lemma IsRoute.step_emod (h : IsRoute hc L r) {i : Fin m}
    (ha : glueSpot hc (r i 0) ≠ r i 0) (z : ℤ) :
    r i ((z + 1) % L i).toNat = glueSpot hc (otherEnd c (r i (z % L i).toNat)) := by
  have hL : (0 : ℤ) < L i := Int.natCast_pos.2 (h.pos i)
  have h0 := Int.emod_nonneg z hL.ne'
  have h1 := Int.emod_lt_of_pos z hL
  rw [← h.step, ← Int.emod_add_emod z]
  rcases eq_or_lt_of_le (Int.add_one_le_of_lt h1) with e | e
  · rw [e, Int.emod_self, show (z % (L i : ℤ)).toNat + 1 = L i by omega, h.loop i ha]
    rfl
  · rw [Int.emod_eq_of_lt (by omega) e, show (z % (L i : ℤ) + 1).toNat =
      (z % (L i : ℤ)).toNat + 1 by omega]

variable (C : T.StrandChords c)

/-- Along a route two points agree only at one time or at a joint. -/
private lemma eq_of_route_eq (h : IsRoute hc L r)
    {i j : Fin m} {n n' : ℕ} (hn : n < L i) (hn' : n' < L j) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (e : C.along (r i n) u = C.along (r j n') v) :
    i = j ∧ (n = n' ∧ u = v ∨
      u = 1 ∧ v = 0 ∧ (n' = n + 1 ∨ glueSpot hc (r i 0) ≠ r i 0 ∧ n + 1 = L i ∧ n' = 0) ∨
      u = 0 ∧ v = 1 ∧ (n = n' + 1 ∨ glueSpot hc (r i 0) ≠ r i 0 ∧ n' + 1 = L i ∧ n = 0)) := by
  have hinj := fun {i j : Fin m} {n n' : ℕ} (hn : n < L i) (hn' : n' < L j) =>
    h.eq_and_eq hn hn'
  obtain ⟨-, hstep, -, hloop, hlast⟩ := h
  -- the successor of a step
  have hnext : ∀ {i n}, n < L i →
      glueSpot hc (otherEnd c (r i n)) = otherEnd c (r i n) ∨ ∃ n' < L i,
        glueSpot hc (otherEnd c (r i n)) = r i n' ∧
          (n' = n + 1 ∨ glueSpot hc (r i 0) ≠ r i 0 ∧ n + 1 = L i ∧ n' = 0) := by
    intro i n hn
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h | h
    · by_cases ha : glueSpot hc (r i 0) = r i 0
      · left
        have := hlast i ha
        rwa [show L i - 1 = n by omega] at this
      · exact .inr ⟨0, by omega, by rw [← hstep, ← hloop i ha, ← h], .inr ⟨ha, h, rfl⟩⟩
    · exact .inr ⟨n + 1, h, (hstep i n).symm, .inl rfl⟩
  rcases C.eq_of_along_eq hc hu hv e with ⟨h, huv⟩ | ⟨h, -⟩ | ⟨b, b', rfl, rfl, h⟩
  · obtain ⟨rfl, rfl⟩ := (hinj hn hn').1 h
    exact ⟨rfl, .inl ⟨rfl, huv⟩⟩
  · exact absurd h ((hinj hn' hn).2.2)
  cases b <;> cases b' <;> simp only [cond_false, cond_true] at h
  · rcases Nat.eq_zero_or_pos n' with rfl | hpos
    · by_cases ha : glueSpot hc (r j 0) = r j 0
      · have h' : r i n = r j 0 := by
          rw [← (involutive_glueSpot hc) (r i n), ← h, ha]
        obtain ⟨rfl, rfl⟩ := (hinj hn hn').1 h'
        exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
      · refine absurd ?_ ((hinj hn (show L j - 1 < L j by omega)).2.2)
        rw [← (involutive_glueSpot hc) (r i n), ← h, ← hloop j ha,
          show L j = L j - 1 + 1 by omega, hstep, involutive_glueSpot hc, Nat.add_sub_cancel]
    · refine absurd ?_ ((hinj hn (show n' - 1 < L j by omega)).2.2)
      rw [← (involutive_glueSpot hc) (r i n), ← h, show n' = n' - 1 + 1 by omega, hstep,
        involutive_glueSpot hc, Nat.add_sub_cancel]
  · rcases hnext hn' with hfix | ⟨k, hk, hke, hk'⟩
    · rw [← hfix, (involutive_glueSpot hc).injective.eq_iff] at h
      rw [hfix] at *
      exact absurd h.symm ((hinj hn hn').2.2)
    · have h' : r i n = r j k := by rw [← hke, h, involutive_glueSpot hc]
      obtain ⟨rfl, rfl⟩ := (hinj hn hk).1 h'
      exact ⟨rfl, .inr (.inr ⟨rfl, rfl, hk'⟩)⟩
  · rcases hnext hn with hfix | ⟨k, hk, hke, hk'⟩
    · exact absurd (h.trans hfix) ((hinj hn' hn).2.2)
    · obtain ⟨rfl, rfl⟩ := (hinj hn' hk).1 (h.trans hke)
      exact ⟨rfl, .inr (.inl ⟨rfl, rfl, hk'⟩)⟩
  · rcases hnext hn with hfix | ⟨k, hk, hke, -⟩
    · obtain ⟨rfl, rfl⟩ := (hinj hn' hn).2.1 (h.trans hfix)
      exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
    · exact absurd (h.trans hke).symm ((hinj hk hn').2.2)

/-- A path made of strands, run at a constant speed, is transverse to the boundary at an end on a
boundary side. -/
private lemma shadowVelocity_scaled_ne_zero {q : Spot c} (hq : T.gluing.glueSide q.1 = q.1)
    {N : ℝ} (hN : 0 < N) {x : ℝ → S.punctured} (b : Bool)
    (hx : ∀ u ∈ Icc (0 : ℝ) 1, x (cond b (N - u) u) = C.along q u) :
    shadowVelocity (fun t => x (N * t)) (endTime b) 0 ≠ 0 := by
  have hqb : (T.edge (T.side q.1.1 q.1.2)).IsBoundary :=
    (T.gluing_isBoundaryEdge_iff _).1 (glueSide_eq_self_iff.1 hq)
  have := mul_pos C.speed_pos hN
  refine shadowVelocity_ne_zero_of_fibre (b := C.bandPt q) (s := spotPos c q)
    (d := cond b (-(C.speed * N)) (C.speed * N))
    ((C.contMDiffOn_bandPt q (_, 0) (le_refl (0 : ℝ) :)).mdifferentiableWithinAt (by simp))
    (C.injective_mfderivWithin_bandPt q le_rfl) (fun y => ?_) (endTime_mem b) ?_
    (fun u hu => ?_) ?_
  · rw [show C.bandPt q (y, 0) = (C.band q.1).linePoint y from
      Subtype.ext (C.coe_bandPt q le_rfl)]
    exact (C.band q.1).isBoundaryPoint_linePoint hqb y
  · cases b <;> simp only [cond_false, cond_true] <;> linarith
  · obtain ⟨h₀, h₁⟩ := hu
    cases b <;> simp only [cond_false, cond_true, endTime] <;> nlinarith
  · have ht : Tendsto (fun t => cond b (N * (1 - t)) (N * t)) (𝓝[Icc 0 1] endTime b)
        (𝓝[≥] 0) := by
      have hcont : Continuous fun t : ℝ => cond b (N * (1 - t)) (N * t) := by
        cases b <;> simp only [cond_false, cond_true] <;> fun_prop
      refine tendsto_nhdsWithin_iff.2 ⟨(hcont.tendsto' _ _
          (by cases b <;> simp [endTime])).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t ht => ?_⟩
      cases b
      exacts [mul_nonneg hN.le ht.1, mul_nonneg hN.le (sub_nonneg.2 ht.2)]
    filter_upwards [ht.eventually (C.eventually_along_start q),
      ht.eventually (Icc_mem_nhdsGE zero_lt_one)] with t hu huI
    refine Subtype.ext ?_
    rw [show N * t = cond b (N - cond b (N * (1 - t)) (N * t)) (cond b (N * (1 - t)) (N * t)) by
      cases b <;> simp [mul_sub], hx _ huI, hu, C.coe_bandPt q (by
        have := mul_nonneg C.speed_pos.le huI.1
        cases b <;> simp only [cond_false, cond_true, endTime] at this ⊢ <;> nlinarith)]
    congr 2
    cases b <;> simp only [cond_false, cond_true, endTime] <;> ring

/-- The strands of a colouring at the heights of the spots, framed vertically, form an embedded
diagram whose ends are the spots on boundary sides. -/
theorem exists_tangle (hc : T.gluing.IsCornerData fun k => (c k : ℤ)) {lev : Spot c → ℝ}
    (hlev : ∀ q, lev q ∈ Ioo (0 : ℝ) 1) (hglue : ∀ q, lev (glueSpot hc q) = lev q)
    (hside : ∀ q q', q.1 = q'.1 → lev q = lev q' → q = q') :
    ∃ α : Tangle S.punctured, α.IsEmbeddedDiagram ∧
      (∀ p : α.End, ∃ q : Spot c, T.gluing.glueSide q.1 = q.1 ∧
        (α.endPoint p).proj = (C.spotPt q, lev q)) ∧
      α.support = ⋃ k : Strand c,
        (fun u => vertPoint (C.point k u) (strandHeight lev k u) 1) '' Icc 0 1 := by
  classical
  obtain ⟨m, L, r, hr⟩ := exists_isRoute hc
  have hL := hr.pos
  have hkey := fun {i j : Fin m} {n n' : ℕ} (hn : n < L i) (hn' : n' < L j) {u v : ℝ}
      (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
      (e : C.along (r i n) u = C.along (r j n') v) =>
    C.eq_of_route_eq hr hn hn' hu hv e
  -- the smooth curves of the steps
  let g : Spot c → ℝ → S.punctured := fun q u => C.bandPt q (spotPos c q, C.speed * u)
  have hgs : ∀ q, T.gluing.glueSide q.1 ≠ q.1 → ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ (g q) 0 :=
    fun q h => C.contMDiffAt_bandPt h
  have hgstart : ∀ q, ∀ᶠ u in 𝓝[≥] (0 : ℝ), C.along q u = g q u := fun q => by
    filter_upwards [C.eventually_along_start q, self_mem_nhdsWithin] with u hu hu0
    exact Subtype.ext (hu.trans (C.coe_bandPt q (mul_nonneg C.speed_pos.le (mem_Ici.1 hu0))).symm)
  have hHend : ∀ q, ∀ᶠ u in 𝓝[≤] (1 : ℝ),
      alongHeight lev q u = lev (glueSpot hc (otherEnd c q)) := fun q => by
    rw [hglue]
    exact nhdsWithin_le_nhds (eventually_alongHeight_stop lev q)
  -- the arcs
  let A := {i : Fin m // glueSpot hc (r i 0) = r i 0}
  let Λ := {i : Fin m // ¬glueSpot hc (r i 0) = r i 0}
  let eA := (Fintype.equivFin A).symm
  let eΛ := (Fintype.equivFin Λ).symm
  choose X hXs hX using fun i : A => exists_smooth_concat_segment (I := 𝓡∂ 2) (hL i.1)
    (fun n => C.along (r i.1 n)) (fun n => g (r i.1 (n + 1)))
    (fun n _ => C.contMDiffOn_along _) (fun n hn => hgs _ (hr.glueSide_succ hn))
    (fun n _ => hgstart _)
    (fun n hn => by
      rw [hr.step]
      exact C.eventually_along_join hc _ (hr.glueSide_otherEnd (by omega) (.inl hn)))
  choose Z hZs hZ using fun i : A => exists_smooth_concat_segment (I := 𝓘(ℝ)) (hL i.1)
    (fun n => alongHeight lev (r i.1 n)) (fun n _ => lev (r i.1 (n + 1)))
    (fun n _ => (contDiff_alongHeight lev _).contMDiff.contMDiffOn)
    (fun n _ => contMDiffAt_const)
    (fun n _ => nhdsWithin_le_nhds (eventually_alongHeight_start lev _))
    (fun n _ => by
      simp only [hr.step]
      exact hHend _)
  -- the loops
  let idx : Λ → ℤ → ℕ := fun i z => (z % (L i.1 : ℤ)).toNat
  have hidx : ∀ i z, idx i z < L i.1 ∧ (idx i z : ℤ) = z % (L i.1 : ℤ) := fun i z => by
    have h0 : (L i.1 : ℤ) ≠ 0 := by have := hL i.1; omega
    have h1 := Int.emod_nonneg z h0
    have h2 := Int.emod_lt_of_pos z (show (0 : ℤ) < L i.1 by have := hL i.1; omega)
    constructor <;> simp only [idx] <;> omega
  have hidxper : ∀ i z, idx i (z + L i.1) = idx i z := fun i z => by
    simp only [idx, Int.add_emod_right]
  have hsucc : ∀ (i : Λ) z,
      r i.1 (idx i (z + 1)) = glueSpot hc (otherEnd c (r i.1 (idx i z))) :=
    fun i z => hr.step_emod i.2 z
  choose Y hYs hY hYp using fun i : Λ => exists_smooth_concat (I := 𝓡∂ 2)
    (fun z => C.along (r i.1 (idx i z))) (fun z => g (r i.1 (idx i z)))
    (fun z u hu => (C.contMDiffOn_along _).contMDiffAt (Icc_mem_nhds hu.1 hu.2))
    (fun z => hgs _ (hr.glueSide_of_loop i.2 (hidx i z).1)) (fun z => hgstart _)
    (fun z => by
      rw [hsucc]
      exact C.eventually_along_join hc _ (hr.glueSide_otherEnd (hidx i z).1 (.inr i.2)))
  choose W hWs hW hWp using fun i : Λ => exists_smooth_concat (I := 𝓘(ℝ))
    (fun z => alongHeight lev (r i.1 (idx i z))) (fun z _ => lev (r i.1 (idx i z)))
    (fun z u _ => (contDiff_alongHeight lev _).contMDiff.contMDiffAt)
    (fun z => contMDiffAt_const)
    (fun z => nhdsWithin_le_nhds (eventually_alongHeight_start lev _))
    (fun z => by
      simp only [hsucc]
      exact hHend _)
  let arc : Fin (Fintype.card A) → ℝ → FramedPoint S.punctured := fun a t =>
    vertPoint (X (eA a) ((L (eA a).1 : ℝ) * t)) (Z (eA a) ((L (eA a).1 : ℝ) * t)) 1
  let loop : Fin (Fintype.card Λ) → ℝ → FramedPoint S.punctured := fun a t =>
    vertPoint (Y (eΛ a) ((L (eΛ a).1 : ℝ) * t)) (W (eΛ a) ((L (eΛ a).1 : ℝ) * t)) 1
  have hN : ∀ i, (0 : ℝ) < (L i : ℝ) := fun i => Nat.cast_pos.2 (hL i)
  have hmaps : ∀ i, MapsTo (fun t : ℝ => (L i : ℝ) * t) (Icc 0 1) (Icc 0 (L i : ℝ)) :=
    fun i t ht => ⟨mul_nonneg (hN i).le ht.1, mul_le_of_le_one_right (hN i).le ht.2⟩
  -- where the times are
  have hArc : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∃ n < L (eA a).1, ∃ u ∈ Icc (0 : ℝ) 1,
      (n : ℝ) + u = (L (eA a).1 : ℝ) * t ∧
        X (eA a) ((L (eA a).1 : ℝ) * t) = C.along (r (eA a).1 n) u ∧
        Z (eA a) ((L (eA a).1 : ℝ) * t) = alongHeight lev (r (eA a).1 n) u := by
    intro a t ht
    set i := (eA a).1
    obtain ⟨h0, h1⟩ := hmaps i ht
    set n := min ⌊(L i : ℝ) * t⌋₊ (L i - 1)
    have hn : n < L i := by have := hL i; omega
    have hu : (L i : ℝ) * t - n ∈ Icc (0 : ℝ) 1 := by
      refine ⟨sub_nonneg.2 ((Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le h0)), ?_⟩
      rcases le_total ⌊(L i : ℝ) * t⌋₊ (L i - 1) with h | h
      · simp only [n, min_eq_left h]
        linarith [Nat.lt_floor_add_one ((L i : ℝ) * t)]
      · simp only [n, min_eq_right h]
        rw [Nat.cast_sub (hL i), Nat.cast_one]
        linarith
    refine ⟨n, hn, _, hu, add_sub_cancel _ _, ?_, ?_⟩
    · conv_lhs => rw [← add_sub_cancel (n : ℝ) ((L i : ℝ) * t)]
      exact hX _ n hn _ hu
    · conv_lhs => rw [← add_sub_cancel (n : ℝ) ((L i : ℝ) * t)]
      exact hZ _ n hn _ hu
  have hLoop : ∀ a t, ∃ n < L (eΛ a).1, ∃ u ∈ Ico (0 : ℝ) 1,
      n = idx (eΛ a) ⌊(L (eΛ a).1 : ℝ) * t⌋ ∧ u = Int.fract ((L (eΛ a).1 : ℝ) * t) ∧
        Y (eΛ a) ((L (eΛ a).1 : ℝ) * t) = C.along (r (eΛ a).1 n) u ∧
        W (eΛ a) ((L (eΛ a).1 : ℝ) * t) = alongHeight lev (r (eΛ a).1 n) u := by
    intro a t
    set x := (L (eΛ a).1 : ℝ) * t
    have hu : Int.fract x ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    refine ⟨_, (hidx _ _).1, _, ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩, rfl, rfl, ?_, ?_⟩
    · have := hY (eΛ a) ⌊x⌋ _ hu
      rwa [Int.floor_add_fract] at this
    · have := hW (eΛ a) ⌊x⌋ _ hu
      rwa [Int.floor_add_fract] at this
  -- the velocities
  have hAv : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1,
      shadowVelocity (fun v => X (eA a) ((L (eA a).1 : ℝ) * v)) t ≠ 0 := by
    intro a t ht
    obtain ⟨n, hn, u, hu, e, -⟩ := hArc a t ht
    have hd : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) (X (eA a)) (Icc 0 (L (eA a).1 : ℝ))
        ((L (eA a).1 : ℝ) * t) :=
      ((hXs (eA a)) _ (hmaps _ ht)).mdifferentiableWithinAt (n := ∞) (by simp)
    refine mfderivWithin_ne_zero_of_scale (hN _).ne' hd (uniqueDiffOn_Icc zero_lt_one t ht)
      (hmaps _) ?_
    rw [← e] at hd ⊢
    refine mfderivWithin_ne_zero_of_shift hd hu (fun v hv => ?_) (hX (eA a) n hn)
      (C.shadowVelocity_along_ne_zero _ hu)
    have : (n : ℝ) + 1 ≤ (L (eA a).1 : ℝ) := by exact_mod_cast hn
    exact ⟨add_nonneg n.cast_nonneg hv.1, by linarith [hv.2]⟩
  have hLv : ∀ a t, curveVelocity (𝓡∂ 2) (fun v => Y (eΛ a) ((L (eΛ a).1 : ℝ) * v)) t ≠ 0 := by
    intro a t
    have hd : ∀ y, MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) (Y (eΛ a)) univ y := fun y =>
      ((hYs (eΛ a)).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    rw [curveVelocity, ← mfderivWithin_univ]
    refine mfderivWithin_ne_zero_of_scale (hN _).ne' (hd _) uniqueDiffWithinAt_univ
      (fun _ _ => mem_univ _) ?_
    rw [← Int.floor_add_fract ((L (eΛ a).1 : ℝ) * t)]
    exact mfderivWithin_ne_zero_of_shift (hd _) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      (fun _ _ => mem_univ _) (hY (eΛ a) _)
      (C.shadowVelocity_along_ne_zero _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  -- injectivity of the shadows
  have hAinj : ∀ a b, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      X (eA a) ((L (eA a).1 : ℝ) * s) = X (eA b) ((L (eA b).1 : ℝ) * t) → a = b ∧ s = t := by
    intro a b s hs t ht e
    obtain ⟨n, hn, u, hu, eu, hx, -⟩ := hArc a s hs
    obtain ⟨n', hn', v, hv, ev, hy, -⟩ := hArc b t ht
    rw [hx, hy] at e
    obtain ⟨hab, h⟩ := hkey hn hn' hu hv e
    obtain rfl := eA.injective (Subtype.ext hab)
    refine ⟨rfl, mul_left_cancel₀ (hN (eA a).1).ne' ?_⟩
    rw [← eu, ← ev]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩
    · rfl
    · rcases h with rfl | ⟨h, -⟩
      · simp
      · exact absurd (eA a).2 h
    · rcases h with rfl | ⟨h, -⟩
      · simp
      · exact absurd (eA a).2 h
  have hLinj : ∀ a b s t,
      Y (eΛ a) ((L (eΛ a).1 : ℝ) * s) = Y (eΛ b) ((L (eΛ b).1 : ℝ) * t) →
        a = b ∧ ∃ k : ℤ, t = s + k := by
    intro a b s t e
    obtain ⟨n, hn, u, hu, hn0, hu0, hx, -⟩ := hLoop a s
    obtain ⟨n', hn', v, hv, hn0', hv0, hy, -⟩ := hLoop b t
    rw [hx, hy] at e
    obtain ⟨hab, h⟩ := hkey hn hn' (Ico_subset_Icc_self hu) (Ico_subset_Icc_self hv) e
    obtain rfl := eΛ.injective (Subtype.ext hab)
    obtain ⟨rfl, rfl⟩ : n = n' ∧ u = v := by
      rcases h with h | ⟨h, -⟩ | ⟨-, h, -⟩
      exacts [h, absurd h hu.2.ne, absurd h hv.2.ne]
    set N : ℝ := (L (eΛ a).1 : ℝ)
    have hd : (L (eΛ a).1 : ℤ) ∣ ⌊N * t⌋ - ⌊N * s⌋ := by
      refine Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 ?_)
      rw [← (hidx _ _).2, ← (hidx _ _).2, ← hn0, ← hn0']
    obtain ⟨k, hk⟩ := hd
    refine ⟨rfl, k, mul_left_cancel₀ (hN (eΛ a).1).ne' ?_⟩
    have hk' : (⌊N * t⌋ : ℝ) - ⌊N * s⌋ = N * k := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hk
      simpa [N] using this
    have hfr : Int.fract (N * s) = Int.fract (N * t) := hu0.symm.trans hv0
    rw [Int.fract, Int.fract] at hfr
    linarith
  have hdis : ∀ a b s, ∀ t ∈ Icc (0 : ℝ) 1,
      Y (eΛ a) ((L (eΛ a).1 : ℝ) * s) ≠ X (eA b) ((L (eA b).1 : ℝ) * t) := by
    intro a b s t ht e
    obtain ⟨n, hn, u, hu, -, -, hx, -⟩ := hLoop a s
    obtain ⟨n', hn', v, hv, -, hy, -⟩ := hArc b t ht
    rw [hx, hy] at e
    exact (eΛ a).2 ((hkey hn hn' (Ico_subset_Icc_self hu) hv e).1 ▸ (eA b).2)
  -- the ends
  let endSpot : Fin (Fintype.card A) × Bool → Spot c := fun p =>
    cond p.2 (otherEnd c (r (eA p.1).1 (L (eA p.1).1 - 1))) (r (eA p.1).1 0)
  have hendb : ∀ p, T.gluing.glueSide (endSpot p).1 = (endSpot p).1 := by
    rintro ⟨a, _ | _⟩ <;> refine (glueSpot_fst hc _).symm.trans (congrArg Sigma.fst ?_)
    exacts [(eA a).2, hr.last _ (eA a).2]
  have hends : ∀ p : Fin (Fintype.card A) × Bool, (arc p.1 (endTime p.2)).proj =
      (C.spotPt (endSpot p), lev (endSpot p)) := by
    rintro ⟨a, _ | _⟩
    · have h1 := hX (eA a) 0 (hL _) 0 ⟨le_rfl, zero_le_one⟩
      have h2 := hZ (eA a) 0 (hL _) 0 ⟨le_rfl, zero_le_one⟩
      simp only [Nat.cast_zero, add_zero] at h1 h2
      simp only [arc, endSpot, cond_false, endTime, mul_zero, proj_vertPoint, h1, h2,
        C.along_zero, (eventually_alongHeight_start lev _).self_of_nhds]
    · have hn : L (eA a).1 - 1 < L (eA a).1 := by have := hL (eA a).1; omega
      have h1 := hX (eA a) _ hn 1 ⟨zero_le_one, le_rfl⟩
      have h2 := hZ (eA a) _ hn 1 ⟨zero_le_one, le_rfl⟩
      rw [Nat.cast_sub (hL _), Nat.cast_one, sub_add_cancel] at h1 h2
      simp only [arc, endSpot, cond_true, endTime, mul_one, proj_vertPoint, h1, h2,
        C.along_one, (eventually_alongHeight_stop lev _).self_of_nhds]
  have hband : IsFramedLinkBand loop :=
    { smooth := fun a => contMDiff_vertPoint
        ((hYs _).comp (contDiff_const.mul contDiff_id).contMDiff)
        ((hWs _).comp (contDiff_const.mul contDiff_id).contMDiff) contMDiff_const
      periodic := fun a t => by
        have h1 : Periodic (Y (eΛ a)) (L (eΛ a).1 : ℝ) := by
          simpa using hYp (eΛ a) (L (eΛ a).1 : ℤ) fun z => by rw [hidxper]
        have h2 : Periodic (W (eΛ a)) (L (eΛ a).1 : ℝ) := by
          simpa using hWp (eΛ a) (L (eΛ a).1 : ℤ) fun z => by rw [hidxper]
        show vertPoint _ _ _ = vertPoint _ _ _
        rw [mul_add, mul_one, h1, h2]
      injective := fun a b s t e => hLinj a b s t (congrArg Prod.fst e)
      independent := fun a t => by
        refine linearIndependent_vertical ?_ one_ne_zero
        exact fun h => hLv a t ((curveVelocity_prodMk_fst
          (x := fun u => Y (eΛ a) ((L (eΛ a).1 : ℝ) * u))
          (h := fun u => W (eΛ a) ((L (eΛ a).1 : ℝ) * u))
          (((hYs _).comp (contDiff_const.mul contDiff_id).contMDiff).mdifferentiableAt (by simp))
          (((hWs _).comp (contDiff_const.mul contDiff_id).contMDiff).mdifferentiableAt
            (by simp))).symm.trans h) }
  have hAxs : ∀ a, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (fun t => X (eA a) ((L (eA a).1 : ℝ) * t))
      (Icc 0 1) := fun a =>
    (hXs _).comp (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn (hmaps _)
  have hAzs : ∀ a, ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t => Z (eA a) ((L (eA a).1 : ℝ) * t))
      (Icc 0 1) := fun a =>
    (hZs _).comp (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn (hmaps _)
  have hvel : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, (arcVelocity (fun u => (arc a u).proj) t).1 =
      shadowVelocity (fun v => X (eA a) ((L (eA a).1 : ℝ) * v)) t := fun a t ht =>
    arcVelocity_prodMk_fst ht ((hAxs a t ht).mdifferentiableWithinAt (by simp))
      ((hAzs a t ht).mdifferentiableWithinAt (by simp))
  have hT : IsTangleBand loop arc :=
    { loops := hband
      smooth := fun a => contMDiffOn_vertPoint (hAxs a) (hAzs a) contMDiffOn_const
      injective := fun a b s hs t ht e => hAinj a b s hs t ht (congrArg Prod.fst e)
      disjoint := fun a b s t ht e => hdis a b s t ht (congrArg Prod.fst e)
      loop_height := fun a t => by
        obtain ⟨n, -, u, -, -, -, -, hw⟩ := hLoop a t
        show W (eΛ a) _ ∈ _
        rw [hw]
        exact alongHeight_mem hlev _ _
      arc_height := fun a t ht => by
        obtain ⟨n, -, u, -, -, -, hw⟩ := hArc a t ht
        show Z (eA a) _ ∈ _
        rw [hw]
        exact alongHeight_mem hlev _ _
      loop_interior := fun a t => by
        obtain ⟨n, hn, u, hu, -, -, hx, -⟩ := hLoop a t
        show (𝓡∂ 2).IsInteriorPoint (Y (eΛ a) _)
        rw [hx]
        rcases hu.1.eq_or_lt with rfl | h
        · rw [C.along_zero]
          exact C.isInteriorPoint_spotPt (hr.glueSide_of_loop (eΛ a).2 hn)
        · refine C.isInteriorPoint_point _ ?_
          generalize ((strandEndEquiv c).symm (r (eΛ a).1 n)).2 = b
          cases b <;> simp only [timeFrom, cond_false, cond_true, mem_Ioo] <;>
            constructor <;> linarith [hu.2]
      arc_interior := fun a t ht => by
        obtain ⟨n, hn, u, hu, e, hx, -⟩ := hArc a t (Ioo_subset_Icc_self ht)
        show (𝓡∂ 2).IsInteriorPoint (X (eA a) _)
        rw [hx]
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | h
        · rw [C.along_zero]
          rcases Nat.eq_zero_or_pos n with rfl | hpos
          · simp only [Nat.cast_zero, add_zero] at e
            exact absurd e.symm (mul_pos (hN _) ht.1).ne'
          · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
            exact C.isInteriorPoint_spotPt (hr.glueSide_succ hn)
        · rw [C.along_one]
          refine C.isInteriorPoint_spotPt (hr.glueSide_otherEnd hn (.inl ?_))
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h | h
          · exfalso
            have hl : (n : ℝ) + 1 = (L (eA a).1 : ℝ) := by exact_mod_cast h
            rw [hl] at e
            exact ht.2.ne (mul_left_cancel₀ (hN (eA a).1).ne' (e.symm.trans (mul_one _).symm))
          · exact h
        · refine C.isInteriorPoint_point _ ?_
          generalize ((strandEndEquiv c).symm (r (eA a).1 n)).2 = b
          cases b <;> simp only [timeFrom, cond_false, cond_true, mem_Ioo] <;>
            constructor <;> linarith [h.1, h.2]
      end_boundary := fun a b => by
        rw [hends (a, b)]
        exact C.isBoundaryPoint_spotPt (hendb (a, b))
      transverse := fun a b => by
        rw [hvel a _ (endTime_mem b)]
        refine C.shadowVelocity_scaled_ne_zero (hendb (a, b)) (hN _) b fun u hu => ?_
        cases b
        · simpa [endSpot] using hX (eA a) 0 (hL _) u hu
        · have hn : L (eA a).1 - 1 < L (eA a).1 := Nat.sub_lt (hL _) one_pos
          have := hX (eA a) _ hn (1 - u) ⟨sub_nonneg.2 hu.2, sub_le_self _ hu.1⟩
          rw [Nat.cast_sub (hL _), Nat.cast_one, sub_add_sub_cancel] at this
          simpa [endSpot, C.along_otherEnd] using this
      independent := fun a t ht => by
        refine linearIndependent_vertical ?_ one_ne_zero
        rw [hvel a t ht]
        exact hAv a t ht
      vertical := fun a b => ⟨1, one_pos, rfl⟩
      heights_ne := fun p q hpq hs he => by
        have hp := hends p
        have hq := hends q
        have hps := congrArg Prod.fst hp
        have hqs := congrArg Prod.fst hq
        simp only at hps hqs
        rw [hps, hqs] at hs
        have hedge := T.eq_of_sameBoundaryEdge_of_mem hs (C.spotPt_mem _) (C.spotPt_mem _)
        have hsides : (endSpot p).1 = (endSpot q).1 := by
          by_contra hne'
          exact hne' ((glueSide_eq_of_side_eq (G := T.gluing) (Ne.symm hne') hedge.symm).symm.trans
            (hendb p)).symm
        have hlev' : lev (endSpot p) = lev (endSpot q) := by
          have h₁ := congrArg Prod.snd hp
          have h₂ := congrArg Prod.snd hq
          simp only at h₁ h₂
          exact h₁.symm.trans (he.trans h₂)
        have hsame : (arc p.1 (endTime p.2)).proj.1 = (arc q.1 (endTime q.2)).proj.1 := by
          rw [hp, hq, hside _ _ hsides hlev']
        obtain ⟨h1, h2⟩ := hAinj p.1 q.1 _ (endTime_mem _) _ (endTime_mem _) hsame
        exact hpq (Prod.ext h1 (by
          revert h2
          rcases p.2 <;> rcases q.2 <;> simp [endTime])) }
  refine ⟨⟨_, _, loop, arc, hT⟩,
    ⟨fun a t => ⟨1, one_pos, rfl⟩, fun a t _ => ⟨1, one_pos, rfl⟩, hLinj, hdis, hAinj⟩,
    fun p => ⟨endSpot p, hendb p, hends p⟩, ?_⟩
  -- the support
  let vert : Spot c → ℝ → FramedPoint S.punctured := fun q u =>
    vertPoint (C.along q u) (alongHeight lev q u) 1
  have hvert : ∀ q u, ∃ k : Strand c, ∃ v, (u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1) ∧
      vert q u = vertPoint (C.point k v) (strandHeight lev k v) 1 := fun q u =>
    ⟨_, _, fun hu => timeFrom_mem _ hu, rfl⟩
  ext x
  simp only [Tangle.support, mem_union, mem_iUnion, mem_range, mem_image]
  constructor
  · rintro (⟨a, t, rfl⟩ | ⟨a, t, ht, rfl⟩)
    · obtain ⟨n, hn, u, hu, -, -, hx, hw⟩ := hLoop a t
      obtain ⟨k, v, hv, e⟩ := hvert (r (eΛ a).1 n) u
      exact ⟨k, v, hv (Ico_subset_Icc_self hu), by
        simp only [loop, hx, hw]
        exact e.symm⟩
    · obtain ⟨n, hn, u, hu, -, hx, hw⟩ := hArc a t ht
      obtain ⟨k, v, hv, e⟩ := hvert (r (eA a).1 n) u
      exact ⟨k, v, hv hu, by
        simp only [arc, hx, hw]
        exact e.symm⟩
  · rintro ⟨k, u, hu, rfl⟩
    obtain ⟨⟨⟨i, n⟩, b⟩, hq⟩ := hr.bijective.2 (strandEnd c (k, false))
    have hv : vertPoint (C.point k u) (strandHeight lev k u) 1 = vert (r i n) (timeFrom b u) := by
      have h1 := C.along_strandEnd k false u
      have h2 := alongHeight_strandEnd lev k false u
      rw [← hq] at h1 h2
      cases b <;> simp only [timeFrom, cond_false, cond_true, C.along_otherEnd,
        alongHeight_otherEnd] at h1 h2 <;>
        simp only [vert, timeFrom, cond_false, cond_true, h1, h2]
    set v := timeFrom b u
    have hv01 : v ∈ Icc (0 : ℝ) 1 := timeFrom_mem b hu
    have hnL : ((n : ℕ) : ℝ) + 1 ≤ (L i : ℝ) := by exact_mod_cast n.2
    by_cases ha : glueSpot hc (r i 0) = r i 0
    · obtain ⟨a, ha'⟩ := eA.surjective ⟨i, ha⟩
      refine .inr ⟨a, (((n : ℕ) : ℝ) + v) / (L i : ℝ), ⟨?_, ?_⟩, ?_⟩
      · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) hv01.1) (hN i).le
      · exact (div_le_one (hN i)).2 (by linarith [hv01.2])
      · simp only [arc, ha', mul_div_cancel₀ _ (hN i).ne', hv]
        rw [hX ⟨i, ha⟩ n n.2 v hv01, hZ ⟨i, ha⟩ n n.2 v hv01]
    · obtain ⟨a, ha'⟩ := eΛ.surjective ⟨i, ha⟩
      refine .inl ⟨a, (((n : ℕ) : ℝ) + v) / (L i : ℝ), ?_⟩
      have hidx' : idx ⟨i, ha⟩ ((n : ℕ) : ℤ) = n := by
        simp only [idx]
        rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast n.2), Int.toNat_natCast]
      have hY' := hY ⟨i, ha⟩ ((n : ℕ) : ℤ) v hv01
      have hW' := hW ⟨i, ha⟩ ((n : ℕ) : ℤ) v hv01
      rw [hidx', Int.cast_natCast] at hY' hW'
      simp only [loop, ha', mul_div_cancel₀ _ (hN i).ne', hv, hY', hW', vert]

end IdealTriangulation.StrandChords

end Canon

end
