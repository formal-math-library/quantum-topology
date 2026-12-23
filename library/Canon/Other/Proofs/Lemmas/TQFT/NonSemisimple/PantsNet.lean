import Canon.Other.Proofs.Lemmas.Manifold.SliceNormalForm.Ends
import Canon.Other.Proofs.Lemmas.Manifold.SliceNormalForm.Turns
import Canon.Other.Proofs.Lemmas.Manifold.SliceStrand
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsSlice

/-!
# Nets in the slice of the round pants and their normal form

A net in the slice is a square and arcs that end normally on the spheres or at the horizontal
sides of the square, crossing these at right angles in its coordinates. A motion of the round
pants brings it to a standard square with straight ends, the field to the left of each arc going
to one to the left, up to homotopy.

## Main definitions

* `Canon.RoundPants.IsPlaneNet`

## Main results

* `Canon.RoundPants.IsPlaneNet.exists_normalForm`
-/

noncomputable section

open Set Function Topology Metric Filter Complex
open scoped ComplexConjugate ContDiff

namespace Canon.RoundPants

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A square and arcs in the slice: the end `b` of the arc `i` is at the place `pos i` of the
square for `port i = some b` and otherwise on a sphere, which it meets normally. -/
structure IsPlaneNet {ι : Type*} (sq : ℝ × ℝ → ℂ) (arc : ι → ℝ → ℂ) (port : ι → Option (Fin 2))
    (pos : ι → ℝ × ℝ) : Prop where
  contDiff_square : ContDiff ℝ ∞ sq
  injOn_square : InjOn sq (Icc 0 1)
  injective_fderiv : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, Injective (fderiv ℝ sq p)
  mapsTo_square : MapsTo sq (Icc 0 1) slice
  contDiff_arc : ∀ i, ContDiff ℝ ∞ (arc i)
  deriv_ne_zero : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (arc i) t ≠ 0
  injOn_arc : InjOn (fun p : ι × ℝ ↦ arc p.1 p.2) {p | p.2 ∈ Icc (0 : ℝ) 1}
  arc_mem : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, arc i t ∈ slice \ sq '' Icc 0 1
  free_end : ∀ i (b : Fin 2), port i ≠ some b →
    0 < (arc i (b : ℕ)).im ∧ slicePoint (arc i (b : ℕ)) ∈ region ∧ arc i (b : ℕ) ∉ slice ∧
      ∃ a : ℝ, a ≠ 0 ∧
        deriv (arc i) (b : ℕ) = a • (arc i (b : ℕ) - sphereCentre (arc i (b : ℕ)))
  port_end : ∀ i (b : Fin 2), port i = some b →
    (pos i).1 ∈ Ioo (0 : ℝ) 1 ∧ (pos i).2 ∈ ({0, 1} : Set ℝ) ∧ arc i (b : ℕ) = sq (pos i) ∧
      (∃ a : ℝ, 0 < a ∧ deriv (arc i) (b : ℕ) = a • fderiv ℝ sq (pos i) (0, 1)) ∧
      ∃ κ : ℝ, 0 < κ ∧ I * fderiv ℝ sq (pos i) (1, 0) = κ • fderiv ℝ sq (pos i) (0, 1)

namespace IsPlaneNet

variable {ι : Type*} {sq : ℝ × ℝ → ℂ} {arc : ι → ℝ → ℂ} {port : ι → Option (Fin 2)}
  {pos : ι → ℝ × ℝ}

/-- Maps that agree on the unit square have equal derivatives there. -/
private theorem fderiv_eq_on_square {f g : ℝ × ℝ → ℂ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (h : EqOn f g (Icc 0 1)) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ) 1) : fderiv ℝ f p = fderiv ℝ g p := by
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ × ℝ) 1) p := by
    rw [show (0 : ℝ × ℝ) = ((0 : ℝ), (0 : ℝ)) from rfl, show (1 : ℝ × ℝ) = ((1 : ℝ), (1 : ℝ))
      from rfl, ← Icc_prod_Icc] at hp ⊢
    exact (uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc one_pos) p hp
  exact hu.eq (hf p).hasFDerivAt.hasFDerivWithinAt
    ((hg p).hasFDerivAt.hasFDerivWithinAt.congr h (h hp))

private theorem fderiv_sliceSquare (z : ℂ) (ε : ℝ) (p v : ℝ × ℝ) :
    fderiv ℝ (sliceSquare z ε) p v = (ε : ℂ) * ⟨v.1, v.2⟩ := by
  have h := ((Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt (x := p)).const_mul
    (ε : ℂ)).const_add z
  rw [show sliceSquare z ε = fun q ↦ z + (ε : ℂ) * Complex.equivRealProdCLM.symm q from rfl]
  exact DFunLike.congr_fun h.fderiv v

private theorem injective_sliceSquare (z : ℂ) {ε : ℝ} (hε : ε ≠ 0) :
    Injective (sliceSquare z ε) := fun p q e ↦ by
  have h : (⟨p.1, p.2⟩ : ℂ) = ⟨q.1, q.2⟩ :=
    mul_left_cancel₀ (ofReal_ne_zero.2 hε) (add_left_cancel e)
  exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)

/-- The reflection of the unit square in its vertical axis. -/
private def mirror (p : ℝ × ℝ) : ℝ × ℝ := (1 - p.1, p.2)

private theorem mirror_mem {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) :
    mirror p ∈ Icc (0 : ℝ × ℝ) 1 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4
  exact ⟨⟨by simp [mirror]; linarith, h2⟩, ⟨by simp [mirror]; linarith, h4⟩⟩

private theorem mirror_mirror (p : ℝ × ℝ) : mirror (mirror p) = p := by simp [mirror]

/-- First the square is standardised, the arcs staying outside it. -/
private theorem exists_squareMotion [Finite ι] (hN : IsPlaneNet sq arc port pos) {z : ℂ}
    (hz : z ∈ slice) :
    ∃ δ > 0, ∀ ε ∈ Ioc 0 δ, ∃ (H h : E3 → E3), IsHalfSpaceMotion region H ∧
      IsSliceMotion region h ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, H =ᶠ[𝓝 (slicePoint (arc i t))] h) ∧
      (∀ q ∉ slice, ∀ᶠ q' in 𝓝 q, sliceMap h q' = q') ∧ MapsTo (sliceMap h) slice slice ∧
      MapsTo (sliceSquare z ε) (Icc 0 1) slice ∧
      (∀ p ∈ Icc (0 : ℝ × ℝ) 1, H (slicePoint (sq p)) = slicePoint (sliceSquare z ε p)) ∧
      (∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, sliceMap h (arc i t) ∉ sliceSquare z ε '' Icc 0 1) ∧
      ∀ i b, port i = some b → ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
        sliceMap h (sq p) = sliceSquare z ε p := by
  have hUD : ∀ q ∈ slice, slicePoint q ∈ interior region ∧ 0 < q.im :=
    fun q hq ↦ slicePoint_mem_interior hq
  have hopen : IsOpen slice :=
    isOpen_verticalRegion continuous_sliceFloor.continuousOn continuous_sliceCeil.continuousOn
  -- the orientation of the square
  set o : ℝ × ℝ → ℝ := fun p ↦ (conj (fderiv ℝ sq p (1, 0)) * fderiv ℝ sq p (0, 1)).im with ho
  have hone : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, o p ≠ 0 := fun p hp h0 ↦ by
    set u := fderiv ℝ sq p (1, 0)
    set v := fderiv ℝ sq p (0, 1)
    have hu : u ≠ 0 := fun e ↦ by
      have := hN.injective_fderiv p hp (e.trans (map_zero _).symm)
      simpa using congrArg Prod.fst this
    set c := (conj u * v).re / normSq u
    have hv : v = c • u := by
      have h1 : conj u * v = ((conj u * v).re : ℂ) :=
        Complex.ext rfl (h0.trans (ofReal_im _).symm)
      refine mul_left_cancel₀ (show conj u ≠ 0 by simpa using hu) ?_
      rw [mul_smul_comm, ← normSq_eq_conj_mul_self, real_smul, ← ofReal_mul,
        div_mul_cancel₀ _ (normSq_pos.2 hu).ne', ← h1]
    have := hN.injective_fderiv p hp (a₁ := (-c, 1)) (a₂ := 0) (by
      rw [show ((-c : ℝ), (1 : ℝ)) = (-c) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) by simp,
        map_add, map_smul, map_zero]
      show (-c) • u + v = 0
      rw [hv, neg_smul, neg_add_cancel])
    simpa using congrArg Prod.snd this
  have hpos : ∀ i b, port i = some b → pos i ∈ Icc (0 : ℝ × ℝ) 1 ∧ 0 < o (pos i) := fun i b hb ↦ by
    obtain ⟨hx, hy, -, -, κ, hκ, he⟩ := hN.port_end i b hb
    have hy' : (pos i).2 ∈ Icc (0 : ℝ) 1 := by
      simp only [mem_insert_iff, mem_singleton_iff] at hy
      rcases hy with e | e <;> simp [e]
    have hmem : pos i ∈ Icc (0 : ℝ × ℝ) 1 := ⟨⟨hx.1.le, hy'.1⟩, hx.2.le, hy'.2⟩
    refine ⟨hmem, lt_of_not_ge fun hle ↦ ?_⟩
    have h := (hone _ hmem).lt_of_le hle
    simp only [ho] at h
    set u := fderiv ℝ sq (pos i) (1, 0)
    have hk : κ * (conj u * fderiv ℝ sq (pos i) (0, 1)).im = normSq u := by
      have := congrArg (fun w ↦ (conj u * w).im) he
      simp only [mul_smul_comm, smul_im, smul_eq_mul] at this
      rw [← this, show conj u * (I * u) = I * (conj u * u) by ring, ← normSq_eq_conj_mul_self]
      simp
    nlinarith [normSq_nonneg u, mul_neg_of_pos_of_neg hκ h]
  have hconn : IsPreconnected (Icc (0 : ℝ × ℝ) 1) := by
    rw [show (0 : ℝ × ℝ) = ((0 : ℝ), (0 : ℝ)) from rfl, show (1 : ℝ × ℝ) = ((1 : ℝ), (1 : ℝ))
      from rfl, ← Icc_prod_Icc]
    exact ((convex_Icc 0 1).prod (convex_Icc 0 1)).isPreconnected
  have hoc : Continuous o := by
    have h := hN.contDiff_square.continuous_fderiv (by simp)
    exact Complex.continuous_im.comp ((Complex.continuous_conj.comp
      (h.clm_apply continuous_const)).mul (h.clm_apply continuous_const))
  have h0 : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hnoport : o 0 < 0 → ∀ i b, port i ≠ some b := fun hneg i b hb ↦ by
    obtain ⟨p, hp, hp0⟩ := hconn.intermediate_value h0 (hpos i b hb).1 hoc.continuousOn
      ⟨hneg.le, (hpos i b hb).2.le⟩
    exact hone p hp hp0
  -- the arcs as an obstacle
  by_cases hneg : 0 < o 0
  · obtain ⟨δ, hδ, hsquare⟩ := exists_sliceMotion_square isClosed_region hopen isPreconnected_slice
      hUD hN.contDiff_square hN.injOn_square hN.injective_fderiv hN.mapsTo_square hneg hz
      isClosed_empty (empty_disjoint _)
    refine ⟨δ, hδ, fun ε hε ↦ ?_⟩
    obtain ⟨h, hh, hfix, hmaps, hin, hval, -⟩ := hsquare ε hε
    refine ⟨h, h, hh.1, hh, fun _ _ _ ↦ EventuallyEq.rfl, hfix, hmaps,
      fun p hp ↦ (hin ⟨p, hp, rfl⟩).1,
      fun p hp ↦ by rw [← hh.slicePoint_sliceMap, hval p hp], fun i t ht ↦ ?_,
      fun _ _ _ ↦ hval⟩
    rintro ⟨p, hp, e⟩
    exact (hN.arc_mem i t ht).2 ⟨p, hp, hh.injective_sliceMap ((hval p hp).trans e)⟩
  · have hneg' : o 0 < 0 := lt_of_le_of_ne (not_lt.1 hneg) (hone 0 h0)
    have hno := hnoport hneg'
    set S : Set ℂ := ⋃ i, arc i '' Icc 0 1
    have hS : IsClosed S := (isCompact_iUnion fun i ↦
      isCompact_Icc.image (hN.contDiff_arc i).continuous).isClosed
    have hM : ∀ p, HasFDerivAt mirror
        ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := fun p ↦
      ((hasFDerivAt_fst (p := p)).const_sub (1 : ℝ)).prodMk hasFDerivAt_snd
    have hMs : ContDiff ℝ ∞ mirror := (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
    have hd : ∀ p v, fderiv ℝ (sq ∘ mirror) p v = fderiv ℝ sq (mirror p) (-v.1, v.2) := fun p v ↦ by
      rw [((hN.contDiff_square.differentiable (by simp) _).hasFDerivAt.comp p (hM p)).fderiv]
      rfl
    have hcorner : mirror 0 = (1, 0) := by simp [mirror]
    have hor : 0 < (conj (fderiv ℝ (sq ∘ mirror) 0 (1, 0)) *
        fderiv ℝ (sq ∘ mirror) 0 (0, 1)).im := by
      rw [hd, hd, hcorner]
      simp only [neg_zero]
      rw [show ((-1 : ℝ), (0 : ℝ)) = -((1 : ℝ), (0 : ℝ)) by simp, map_neg, map_neg, neg_mul,
        neg_im, neg_pos]
      refine lt_of_not_ge fun hge ↦ ?_
      obtain ⟨p, hp, hp0⟩ := hconn.intermediate_value h0
        (show ((1 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ × ℝ) 1 from
          ⟨⟨zero_le_one, le_rfl⟩, le_rfl, zero_le_one⟩) hoc.continuousOn ⟨hneg'.le, hge⟩
      exact hone p hp hp0
    have hinj : InjOn (sq ∘ mirror) (Icc 0 1) := fun p hp q hq e ↦ by
      rw [← mirror_mirror p, ← mirror_mirror q,
        hN.injOn_square (mirror_mem hp) (mirror_mem hq) e]
    have hends : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, arc i t ∉ sq '' Icc 0 1 := fun i t ht hmem ↦ by
      by_cases htI : t ∈ Ioo (0 : ℝ) 1
      · exact (hN.arc_mem i t htI).2 hmem
      · obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
          rcases not_and_or.1 htI with h | h
          · exact ⟨0, by simpa using le_antisymm (not_lt.1 h) ht.1⟩
          · exact ⟨1, by simpa using le_antisymm ht.2 (not_lt.1 h)⟩
        obtain ⟨p, hp, e⟩ := hmem
        exact (hN.free_end i b (hno i b)).2.2.1 (e ▸ hN.mapsTo_square hp)
    obtain ⟨δ, hδ, hsquare⟩ := exists_sliceMotion_square isClosed_region hopen isPreconnected_slice
      hUD (hN.contDiff_square.comp hMs) hinj (fun p hp v w e ↦ by
        rw [hd, hd] at e
        have := hN.injective_fderiv _ (mirror_mem hp) e
        simp only [Prod.mk.injEq, neg_inj] at this
        exact Prod.ext this.1 this.2)
      (fun p hp ↦ hN.mapsTo_square (mirror_mem hp)) hor hz hS (disjoint_left.2 fun x hx hx' ↦ by
        obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
        obtain ⟨p, hp, e⟩ := hx'
        exact hends i t ht ⟨_, mirror_mem hp, e⟩)
    obtain ⟨ρ, hρ, hρD⟩ := nhds_basis_closedBall.mem_iff.1
      ((isOpen_interior.inter (isOpen_lt continuous_const
        (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).continuous)).mem_nhds
          (show slicePoint z ∈ interior region ∩ {p : E3 | 0 < p 2} from
            ⟨(slicePoint_mem_interior hz).1, by simpa using (slicePoint_mem_interior hz).2⟩))
    refine ⟨min δ (ρ / 3), lt_min hδ (by linarith), fun ε hε ↦ ?_⟩
    have hε0 := hε.1
    have hερ : ε ≤ ρ / 3 := hε.2.trans (min_le_right _ _)
    obtain ⟨h, hh, hfix, hmaps, hin, hval, haway⟩ :=
      hsquare ε ⟨hε0, hε.2.trans (min_le_left _ _)⟩
    set c : ℂ := sliceSquare z ε (1 / 2, 1 / 2) with hc
    have hcz : ‖c - z‖ ≤ ε := by
      rw [hc, sliceSquare, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hε0.le]
      refine mul_le_of_le_one_right hε0.le ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
      norm_num
    obtain ⟨F, hF, hFout, hFin⟩ := exists_halfTurn isClosed_region (P := slicePoint c)
      (r := 3 * ε / 2) (by linarith) ((closedBall_subset_closedBall' (by
        rw [dist_eq_norm, ← map_sub, norm_slicePoint]; linarith)).trans hρD)
    have hflip : ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
        F (slicePoint (sliceSquare z ε (mirror p))) = slicePoint (sliceSquare z ε p) := fun p hp ↦
          by
      rw [hFin _ (by
        rw [mem_closedBall, dist_eq_norm, ← map_sub, norm_slicePoint, hc, sliceSquare,
          sliceSquare, add_sub_add_left_eq_sub, ← mul_sub, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hε0.le]
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mirror_mem hp
        simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4
        have hsq : ‖(⟨(mirror p).1, (mirror p).2⟩ : ℂ) - ⟨1 / 2, 1 / 2⟩‖ ≤ 3 / 4 := by
          rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 4), Complex.sq_norm,
            Complex.normSq_apply]
          simp only [sub_re, sub_im]
          nlinarith
        nlinarith [norm_nonneg ((⟨(mirror p).1, (mirror p).2⟩ : ℂ) - ⟨1 / 2, 1 / 2⟩)])]
      ext k
      fin_cases k <;> simp [sliceSquare, mirror, hc] <;> ring
    refine ⟨F ∘ h, h, hF.comp hh.1, hh, fun i t ht ↦ ?_, hfix, hmaps,
      fun p hp ↦ (hin ⟨p, hp, rfl⟩).1, fun p hp ↦ ?_, fun i t ht ↦ ?_,
      fun i b hb ↦ absurd hb (hno i b)⟩
    · have hx := haway _ (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
      have hopen' : ∀ᶠ v in 𝓝 (slicePoint (sliceMap h (arc i t))), F v = v := by
        refine eventually_of_mem (isClosed_closedBall.isOpen_compl.mem_nhds ?_) fun v hv ↦
          hFout v hv
        rw [mem_compl_iff, mem_closedBall, dist_eq_norm, ← map_sub, norm_slicePoint]
        have h2 := norm_sub_le_norm_sub_add_norm_sub (sliceMap h (arc i t)) c z
        rw [dist_eq_norm] at hx
        linarith
      rw [hh.slicePoint_sliceMap] at hopen'
      exact (hh.1.contDiff.continuous.tendsto _).eventually hopen'
    · have := hval (mirror p) (mirror_mem hp)
      rw [comp_apply, mirror_mirror] at this
      rw [comp_apply, ← hh.slicePoint_sliceMap, this, hflip p hp]
    · rintro ⟨p, hp, e⟩
      exact (hN.arc_mem i t ht).2 ⟨_, mirror_mem hp, hh.injective_sliceMap ((hval p hp).trans e)⟩

/-- A net is brought to a standard square with ends straight at given velocities. -/
theorem exists_normalForm [Finite ι] (hN : IsPlaneNet sq arc port pos) {v : ι → Fin 2 → ℂ}
    (hv : ∀ i (b : Fin 2), port i ≠ some b → ∃ a : ℝ, 0 < a ∧ v i b = a • deriv (arc i) (b : ℕ))
    (hvI : ∀ i b, port i = some b → v i b = I) {z : ℂ} (hz : z ∈ slice) :
    ∃ δ > 0, ∀ ε ∈ Ioc 0 δ, ∃ (H : E3 → E3) (ρ σ : ℝ × ℝ → ℝ × ℝ) (r : ι → IntervalReparam)
      (g : ι → ℝ → ℂ) (L : ℝ), 0 < L ∧ IsHalfSpaceMotion region H ∧
      (ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ σ ∧ BijOn ρ (Icc 0 1) (Icc 0 1) ∧
        (∀ p ∈ Icc (0 : ℝ × ℝ) 1, σ p ∈ Icc (0 : ℝ × ℝ) 1 ∧ σ (ρ p) = p ∧ ρ (σ p) = p) ∧
        EqOn ρ id ({(0, 0), (1, 0), (0, 1), (1, 1)} ∪
          {p | ∃ i, ∃ b, port i = some b ∧ pos i = p})) ∧
      (∀ p ∈ Icc (0 : ℝ × ℝ) 1, H (slicePoint (sq p)) = slicePoint (sliceSquare z ε (ρ p))) ∧
      IsPlaneNet (sliceSquare z ε) g port pos ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, H (slicePoint (arc i ((r i).toFun t))) = slicePoint (g i t)) ∧
      (∀ i (b : Fin 2), port i ≠ some b → g i (b : ℕ) = arc i (b : ℕ)) ∧
      (∀ i (b : Fin 2) (t : ℝ), |t - (b : ℕ)| ≤ L →
        g i t = g i (b : ℕ) + (t - (b : ℕ)) • v i b) ∧
      ∀ i, IsTransverselyHomotopic (fun t ↦ slicePoint (g i t))
        (fun t ↦ fderiv ℝ H (slicePoint (arc i ((r i).toFun t)))
          (slicePoint (I * deriv (arc i) ((r i).toFun t))))
        (fun t ↦ slicePoint (I * deriv (g i) t)) := by
  obtain ⟨δ, hδ, hsq⟩ := hN.exists_squareMotion hz
  refine ⟨δ, hδ, fun ε hε ↦ ?_⟩
  have hε0 := hε.1
  obtain ⟨H₁, h₁, hH₁, hh₁, hnear, hfix, hmaps, hstd, hsqval, hout, hportval⟩ := hsq ε hε
  have hopen : IsOpen slice :=
    isOpen_verticalRegion continuous_sliceFloor.continuousOn continuous_sliceCeil.continuousOn
  have hUD : ∀ q ∈ slice, slicePoint q ∈ interior region ∧ 0 < q.im :=
    fun q hq ↦ slicePoint_mem_interior hq
  have hb01 : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b ↦ by fin_cases b <;> simp
  set γ : ι → ℝ → ℂ := fun i t ↦ sliceMap h₁ (arc i t) with hγdef
  have hγ : ∀ i, ContDiff ℝ ∞ (γ i) := fun i ↦ hh₁.contDiff_sliceMap.comp (hN.contDiff_arc i)
  have hDγ : ∀ i t, deriv (γ i) t = fderiv ℝ (sliceMap h₁) (arc i t) (deriv (arc i) t) :=
    fun i t ↦ ((hh₁.contDiff_sliceMap.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hN.contDiff_arc i).differentiable (by simp) t).hasDerivAt).deriv
  have hfree : ∀ i b, port i ≠ some b → γ i (b : ℕ) = arc i (b : ℕ) ∧
      fderiv ℝ (sliceMap h₁) (arc i (b : ℕ)) = ContinuousLinearMap.id ℝ ℂ := fun i b hb ↦ by
    have h := hfix _ (hN.free_end i b hb).2.2.1
    exact ⟨h.self_of_nhds, by rw [EventuallyEq.fderiv_eq (f := id) h, fderiv_id]⟩
  have hport : ∀ i b, port i = some b → γ i (b : ℕ) = sliceSquare z ε (pos i) ∧
      pos i ∈ Icc (0 : ℝ × ℝ) 1 ∧ ∀ w, fderiv ℝ (sliceMap h₁) (arc i (b : ℕ))
        (fderiv ℝ sq (pos i) w) = (ε : ℂ) * ⟨w.1, w.2⟩ := fun i b hb ↦ by
    obtain ⟨hx, hy, he, -, -⟩ := hN.port_end i b hb
    have hy' : (pos i).2 ∈ Icc (0 : ℝ) 1 := by
      simp only [mem_insert_iff, mem_singleton_iff] at hy
      rcases hy with e | e <;> simp [e]
    have hmem : pos i ∈ Icc (0 : ℝ × ℝ) 1 := ⟨⟨hx.1.le, hy'.1⟩, hx.2.le, hy'.2⟩
    refine ⟨by simp only [hγdef]; rw [he, hportval i b hb _ hmem], hmem, fun w ↦ ?_⟩
    have hd := fderiv_eq_on_square (f := sliceMap h₁ ∘ sq)
      ((hh₁.contDiff_sliceMap.comp hN.contDiff_square).differentiable (by simp))
      ((contDiff_sliceSquare z ε).differentiable (by simp)) (hportval i b hb) hmem
    rw [fderiv_comp _ (hh₁.contDiff_sliceMap.differentiable (by simp) _)
      (hN.contDiff_square.differentiable (by simp) _), ← he] at hd
    rw [← fderiv_sliceSquare z ε (pos i) w, ← hd]
    rfl
  have hγinj : InjOn (fun p : ι × ℝ ↦ γ p.1 p.2) {p | p.2 ∈ Icc (0 : ℝ) 1} := fun p hp q hq e ↦
    hN.injOn_arc hp hq (hh₁.injective_sliceMap e)
  have hend : ∀ i (b : Fin 2), (γ i (b : ℕ) ∉ slice ∧ 0 < (γ i (b : ℕ)).im ∧
      ∃ (c a : ℝ), ∃ r > 0, frontier region ∩ ball (slicePoint (γ i (b : ℕ))) r ⊆
          sphere (slicePoint (c : ℂ)) ‖γ i (b : ℕ) - c‖ ∧
        v i b = a • (γ i (b : ℕ) - c) ∧
        0 < a * (deriv (γ i) (b : ℕ) * conj (γ i (b : ℕ) - c)).re) ∨
      ((∃ x ∈ Ioo (0 : ℝ) 1, ∃ y ∈ ({0, 1} : Set ℝ),
        γ i (b : ℕ) = sliceSquare z ε (x, y)) ∧
        (v i b).re = 0 ∧ 0 < (v i b).im * (deriv (γ i) (b : ℕ)).im) := fun i b ↦ by
    by_cases hb : port i = some b
    · obtain ⟨hx, hy, -, ⟨a, ha, hda⟩, -⟩ := hN.port_end i b hb
      obtain ⟨he, -, hD⟩ := hport i b hb
      refine Or.inr ⟨⟨_, hx, _, hy, he.trans rfl⟩, by simp [hvI i b hb], ?_⟩
      rw [hDγ, hda, map_smul, hD, hvI i b hb]
      simp [mul_pos ha hε0]
    · obtain ⟨him, hD, hns, a, ha, hda⟩ := hN.free_end i b hb
      obtain ⟨a₁, ha₁, hva⟩ := hv i b hb
      obtain ⟨he, hd⟩ := hfree i b hb
      rw [he, hDγ, hd, ContinuousLinearMap.id_apply]
      obtain ⟨ρ', hρ', hsph⟩ := exists_frontier_sphere him hD hns
      refine Or.inl ⟨hns, him, sphereCentre (arc i (b : ℕ)), a₁ * a, ρ', hρ', hsph,
        by rw [hva, hda, smul_smul], ?_⟩
      rw [hda, smul_mul_assoc, mul_conj, real_smul, ← ofReal_mul, ofReal_re]
      have hne : arc i (b : ℕ) - (sphereCentre (arc i (b : ℕ)) : ℂ) ≠ 0 := fun e ↦ by
        have := congrArg Complex.im e
        simp at this
        exact him.ne' this
      nlinarith [mul_pos ha₁ (mul_pos (mul_self_pos.2 ha) (normSq_pos.2 hne))]
  obtain ⟨h₂, hh₂, hfixends, -, ⟨ρ, hρ, hρb, hρfix, hρsq⟩, L, hL, r, hstraight⟩ :=
    exists_straightEnds (v := v) isClosed_region hopen hUD hγ hγinj hε0 hstd hend
      (zero_lt_one' ℝ)
  set hs : E3 → E3 := h₂ ∘ h₁
  have hhs : IsSliceMotion region hs := hh₂.comp hh₁
  have hmap : ∀ q, sliceMap hs q = sliceMap h₂ (sliceMap h₁ q) := fun q ↦ sliceMap_comp hh₁ q
  set g : ι → ℝ → ℂ := fun i t ↦ sliceMap h₂ (γ i ((r i).toFun t)) with hgdef
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i ↦
    hh₂.contDiff_sliceMap.comp ((hγ i).comp (r i).smooth)
  have hDg : ∀ i t, deriv (g i) t = deriv (r i).toFun t •
      fderiv ℝ (sliceMap hs) (arc i ((r i).toFun t)) (deriv (arc i) ((r i).toFun t)) := fun i t ↦ by
    have h := (hhs.contDiff_sliceMap.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (((hN.contDiff_arc i).differentiable (by simp) _).hasDerivAt.scomp t
        ((r i).differentiable t).hasDerivAt)
    rw [map_smul] at h
    rw [show g i = sliceMap hs ∘ arc i ∘ (r i).toFun from funext fun s ↦ (hmap _).symm]
    exact h.deriv
  have hgend : ∀ i (b : Fin 2), g i (b : ℕ) = γ i (b : ℕ) := fun i b ↦ by
    have : (r i).toFun (b : ℕ) = (b : ℕ) := by
      fin_cases b <;> simp [(r i).map_zero, (r i).map_one]
    simp only [hgdef, this]
    exact hfixends i b
  have hDg_ne : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (g i) t ≠ 0 := fun i t ht ↦ by
    rw [hDg]
    refine smul_ne_zero ((r i).deriv_pos t).ne' fun e ↦ ?_
    set w := deriv (arc i) ((r i).toFun t)
    have := hhs.im_conj_fderiv (arc i ((r i).toFun t)) (v := w) (w := I * w) (by
      rw [show conj w * (I * w) = I * (conj w * w) by ring, ← normSq_eq_conj_mul_self]
      simpa using hN.deriv_ne_zero i _ ((r i).mem_Icc ht))
    rw [e] at this
    simp at this
  have hgline : ∀ i (b : Fin 2) (t : ℝ), |t - (b : ℕ)| ≤ L →
      g i t = g i (b : ℕ) + (t - (b : ℕ)) • v i b := fun i b t ht ↦ by
    rw [hgend]; exact hstraight i b t ht
  have hgv : ∀ i (b : Fin 2), deriv (g i) (b : ℕ) = v i b := fun i b ↦ by
    have hev : g i =ᶠ[𝓝 ((b : ℕ) : ℝ)] fun t ↦ g i (b : ℕ) + (t - (b : ℕ)) • v i b :=
      eventually_of_mem (closedBall_mem_nhds _ hL) fun t ht ↦ hgline i b t
        (by simpa [Real.dist_eq] using ht)
    rw [hev.deriv_eq]
    simpa using (((hasDerivAt_id ((b : ℕ) : ℝ)).sub_const ((b : ℕ) : ℝ)).smul_const
      (v i b)).const_add
      (g i (b : ℕ)) |>.deriv
  have hsquare : ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      sliceMap h₂ (sliceSquare z ε p) ∈ sliceSquare z ε '' Icc 0 1 := fun p hp ↦
    ⟨ρ p, hρb.1 hp, (hρsq p).symm⟩
  have hstdI : ∀ q, q ∈ sliceSquare z ε '' Icc 0 1 →
      ∃ p ∈ Icc (0 : ℝ × ℝ) 1, sliceMap h₂ (sliceSquare z ε p) = q := by
    rintro q ⟨p, hp, rfl⟩
    obtain ⟨p', hp', e⟩ := hρb.surjOn hp
    exact ⟨p', hp', by rw [hρsq, e]⟩
  have hnet : IsPlaneNet (sliceSquare z ε) g port pos := by
    refine ⟨contDiff_sliceSquare z ε, (injective_sliceSquare z hε0.ne').injOn, fun p _ v w e ↦ ?_,
      hstd, hg, hDg_ne, fun p hp q hq e ↦ ?_, fun i t ht ↦ ?_, fun i b hb ↦ ?_, fun i b hb ↦ ?_⟩
    · rw [fderiv_sliceSquare, fderiv_sliceSquare] at e
      have h := mul_left_cancel₀ (ofReal_ne_zero.2 hε0.ne') e
      exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)
    · have h := hγinj (x₁ := (p.1, (r p.1).toFun p.2)) ((r p.1).mem_Icc hp)
        (x₂ := (q.1, (r q.1).toFun q.2)) ((r q.1).mem_Icc hq) (hh₂.injective_sliceMap e)
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      exact Prod.ext h1 ((r q.1).strictMono.injective (by rwa [← h1] at h2 ⊢))
    · have hrt : (r i).toFun t ∈ Ioo (0 : ℝ) 1 := by
        have := (r i).strictMono
        exact ⟨(r i).map_zero ▸ this ht.1, (r i).map_one ▸ this ht.2⟩
      refine ⟨?_, fun hmem ↦ ?_⟩
      · have := hmaps (hN.arc_mem i _ hrt).1
        rw [slice_eq] at this ⊢
        exact hh₂.mapsTo this
      · obtain ⟨p, hp, e⟩ := hstdI _ hmem
        exact hout i _ hrt ⟨p, hp, hh₂.injective_sliceMap e⟩
    · obtain ⟨him, hD, hns, a, ha, hda⟩ := hN.free_end i b hb
      obtain ⟨a₁, ha₁, hva⟩ := hv i b hb
      rw [hgend, hgv, (hfree i b hb).1]
      exact ⟨him, hD, hns, a₁ * a, mul_ne_zero ha₁.ne' ha, by rw [hva, hda, smul_smul]⟩
    · obtain ⟨hx, hy, -, -, -⟩ := hN.port_end i b hb
      refine ⟨hx, hy, (hgend i b).trans (hport i b hb).1, ⟨1 / ε, one_div_pos.2 hε0, ?_⟩,
        1, one_pos, ?_⟩
      · rw [hgv, hvI i b hb, fderiv_sliceSquare, real_smul,
          show (⟨(0 : ℝ), 1⟩ : ℂ) = I from rfl, ← mul_assoc, ofReal_div, ofReal_one,
          one_div_mul_cancel (ofReal_ne_zero.2 hε0.ne'), one_mul]
      · rw [fderiv_sliceSquare, fderiv_sliceSquare, one_smul,
          show (⟨(1 : ℝ), 0⟩ : ℂ) = 1 from rfl, show (⟨(0 : ℝ), 1⟩ : ℂ) = I from rfl]
        ring
  obtain ⟨G, hG, hGl, -⟩ := hh₂.1.exists_inverse
  set σ : ℝ × ℝ → ℝ × ℝ := fun p ↦
    Complex.equivRealProdCLM ((sliceCoord (G (slicePoint (sliceSquare z ε p))) - z) / ε) with hσ
  have hσρ : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, σ (ρ p) = p := fun p hp ↦ by
    simp only [hσ]
    rw [← hρsq, hh₂.slicePoint_sliceMap, hGl, sliceCoord_slicePoint, sliceSquare,
      add_sub_cancel_left, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hε0.ne')]
    rfl
  have hfixed : EqOn ρ id ({(0, 0), (1, 0), (0, 1), (1, 1)} ∪
      {p | ∃ i, ∃ b, port i = some b ∧ pos i = p}) := by
    rintro p (hp | ⟨i, b, hb, rfl⟩)
    · exact hρfix (Or.inl hp)
    · exact hρfix (Or.inr ⟨i, b, (hport i b hb).1.symm⟩)
  refine ⟨h₂ ∘ H₁, ρ, σ, r, g, L, hL, hh₂.1.comp hH₁,
    ⟨hρ, ?_, hρb, fun p hp ↦ ?_, hfixed⟩, fun p hp ↦ ?_, hnet, fun i t ht ↦ ?_,
    fun i b hb ↦ by rw [hgend, (hfree i b hb).1], hgline, fun i ↦ ?_⟩
  · exact Complex.equivRealProdCLM.contDiff.comp (((sliceCoord.contDiff.comp
      (hG.contDiff.comp (slicePoint.contDiff.comp (contDiff_sliceSquare z ε)))).sub
        contDiff_const).div_const _)
  · obtain ⟨q, hq, e⟩ := hρb.surjOn hp
    have h1 : σ p = q := e ▸ hσρ q hq
    exact ⟨h1 ▸ hq, hσρ p hp, by rw [h1]; exact e⟩
  · rw [comp_apply, hsqval p hp, ← hh₂.slicePoint_sliceMap, hρsq]
  · rw [comp_apply, (hnear i _ ((r i).mem_Icc ht)).eq_of_nhds, ← hh₁.slicePoint_sliceMap,
      ← hh₂.slicePoint_sliceMap]
  set n : ℝ → ℂ := fun t ↦ fderiv ℝ (sliceMap hs) (arc i ((r i).toFun t))
    (I * deriv (arc i) ((r i).toFun t)) with hn
  have hn' : ContDiff ℝ ∞ n :=
    ((hhs.contDiff_sliceMap.fderiv_right (by simp)).comp
      ((hN.contDiff_arc i).comp (r i).smooth)).clm_apply
      (contDiff_const.mul ((contDiff_infty_iff_deriv.1 (hN.contDiff_arc i)).2.comp (r i).smooth))
  have hfd : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ (h₂ ∘ H₁) (slicePoint (arc i ((r i).toFun t)))
      (slicePoint (I * deriv (arc i) ((r i).toFun t))) = slicePoint (n t) := fun t ht ↦ by
    have hev : h₂ ∘ H₁ =ᶠ[𝓝 (slicePoint (arc i ((r i).toFun t)))] hs :=
      (hnear i _ ((r i).mem_Icc ht)).fun_comp h₂
    rw [hev.fderiv_eq, hhs.fderiv_slicePoint]
  refine (isTransverselyHomotopic_left (hg i) hn'.contDiffOn (fun t ht ↦ ?_) fun t ht ↦ ?_).congr
    (fun _ _ ↦ rfl) hfd fun _ _ ↦ rfl
  · rw [hDg, real_smul, map_mul, conj_ofReal, mul_assoc, Complex.im_ofReal_mul]
    refine mul_pos ((r i).deriv_pos t) (hhs.im_conj_fderiv _ ?_)
    set w := deriv (arc i) ((r i).toFun t)
    rw [show conj w * (I * w) = I * (conj w * w) by ring, ← normSq_eq_conj_mul_self]
    simpa using hN.deriv_ne_zero i _ ((r i).mem_Icc ht)
  obtain ⟨b, rfl⟩ : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) := by
    rcases ht with rfl | rfl
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
  have hrb : (r i).toFun (b : ℕ) = (b : ℕ) := by
    fin_cases b <;> simp [(r i).map_zero, (r i).map_one]
  have hcomp : ∀ w, fderiv ℝ (sliceMap hs) (arc i (b : ℕ)) w =
      fderiv ℝ (sliceMap h₂) (γ i (b : ℕ)) (fderiv ℝ (sliceMap h₁) (arc i (b : ℕ)) w) := fun w ↦ by
    rw [show sliceMap hs = sliceMap h₂ ∘ sliceMap h₁ from funext hmap,
      fderiv_comp _ (hh₂.contDiff_sliceMap.differentiable (by simp) _)
        (hh₁.contDiff_sliceMap.differentiable (by simp) _)]
    rfl
  rw [hgv]
  simp only [hn, hrb]
  rw [hcomp]
  by_cases hb : port i = some b
  · obtain ⟨hx, hy, -, ⟨a, -, hda⟩, κ, hκ, hke⟩ := hN.port_end i b hb
    obtain ⟨he, hmem, hD⟩ := hport i b hb
    have hI : I * deriv (arc i) (b : ℕ) = (-(a / κ)) • fderiv ℝ sq (pos i) (1, 0) := by
      have h1 : fderiv ℝ sq (pos i) (0, 1) = κ⁻¹ • (I * fderiv ℝ sq (pos i) (1, 0)) := by
        rw [hke, inv_smul_smul₀ hκ.ne']
      rw [hda, h1, smul_smul, mul_smul_comm, ← mul_assoc, I_mul_I, neg_one_mul, neg_smul,
        ← div_eq_mul_inv]
      exact smul_neg _ _
    have hhor : (fderiv ℝ (sliceMap h₂) (γ i (b : ℕ)) ((ε : ℂ) * ⟨1, 0⟩)).im = 0 := by
      have h1 := ((hh₂.contDiff_sliceMap.differentiable (by simp) _).hasFDerivAt.comp (pos i)
        ((contDiff_sliceSquare z ε).differentiable (by simp) (pos i)).hasFDerivAt).fderiv
      have h2 : sliceMap h₂ ∘ sliceSquare z ε = sliceSquare z ε ∘ ρ := funext hρsq
      rw [h2, fderiv_comp _ ((contDiff_sliceSquare z ε).differentiable (by simp) _)
        (hρ.differentiable (by simp) _)] at h1
      have h3 := DFunLike.congr_fun h1 (1, 0)
      simp only [ContinuousLinearMap.comp_apply, fderiv_sliceSquare] at h3
      rw [he, ← h3]
      -- the side of the square is kept
      have hside : (fderiv ℝ ρ (pos i) (1, 0)).2 = 0 := by
        have hd : HasDerivAt (fun s : ℝ ↦ (ρ (s, (pos i).2)).2) (fderiv ℝ ρ (pos i) (1, 0)).2
            (pos i).1 := by
          have h := (hρ.differentiable (by simp) (pos i)).hasFDerivAt.comp_hasDerivAt
            (f := fun s : ℝ ↦ (s, (pos i).2)) (pos i).1
            ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
          exact hasFDerivAt_snd.comp_hasDerivAt _ h
        have hbd : ∀ᶠ s in 𝓝 (pos i).1, (ρ (s, (pos i).2)).2 ∈ Icc (0 : ℝ) 1 := by
          filter_upwards [Icc_mem_nhds hx.1 hx.2] with s hs
          have h := hρb.1 (show (s, (pos i).2) ∈ Icc (0 : ℝ × ℝ) 1 from
            ⟨⟨hs.1, hmem.1.2⟩, hs.2, hmem.2.2⟩)
          exact ⟨h.1.2, h.2.2⟩
        have hat : (ρ ((pos i).1, (pos i).2)).2 = (pos i).2 :=
          congrArg Prod.snd (hfixed (Or.inr ⟨i, b, hb, rfl⟩))
        rcases hy with e | e
        · refine IsLocalMin.hasDerivAt_eq_zero ?_ hd
          filter_upwards [hbd] with s hs
          rw [hat]
          exact le_of_eq_of_le e hs.1
        · refine IsLocalMax.hasDerivAt_eq_zero ?_ hd
          filter_upwards [hbd] with s hs
          rw [hat]
          exact hs.2.trans_eq e.symm
      simp [hside]
    rw [hI, map_smul, map_smul, hD, hvI i b hb, conj_I]
    simp [hhor]
  · obtain ⟨him, hD, hns, a, ha, hda⟩ := hN.free_end i b hb
    obtain ⟨a₁, ha₁, hva⟩ := hv i b hb
    obtain ⟨he, hd⟩ := hfree i b hb
    rw [hd, he, ContinuousLinearMap.id_apply, hva, hda]
    set p := arc i (b : ℕ)
    set c : ℂ := (sphereCentre p : ℂ)
    -- the circle of the sphere through the end stays
    have htan : fderiv ℝ (sliceMap h₂) p (I * (p - c)) = I * (p - c) := by
      set C : ℝ → ℂ := fun θ ↦ c + (p - c) * exp (θ * I)
      have hC : HasDerivAt C (I * (p - c)) 0 := by
        have h := (((ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I).cexp.const_mul
          (p - c)).const_add c
        simpa [C, mul_comm] using h
      have hC0 : C 0 = p := by simp [C]
      have hfixC : ∀ θ, sliceMap h₂ (C θ) = C θ := fun θ ↦ by
        rw [sliceMap, hh₂.1.2.2 _ (circle_mem_frontier him hD hns (norm_exp_ofReal_mul_I θ)),
          sliceCoord_slicePoint]
      have h1 := (hh₂.contDiff_sliceMap.differentiable (by simp) (C 0)).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) hC
      rw [hC0] at h1
      exact h1.unique (hC.congr_of_eventuallyEq (Eventually.of_forall hfixC))
    rw [mul_smul_comm, (fderiv ℝ (sliceMap h₂) p).map_smul, htan]
    simp only [real_smul, map_mul, conj_ofReal]
    rw [show (a₁ : ℂ) * ((a : ℂ) * conj (p - c)) * ((a : ℂ) * (I * (p - c))) =
      ((a₁ * a * a : ℝ) : ℂ) * (I * (conj (p - c) * (p - c))) by push_cast; ring,
      ← normSq_eq_conj_mul_self]
    simp

end IsPlaneNet

end Canon.RoundPants

end
