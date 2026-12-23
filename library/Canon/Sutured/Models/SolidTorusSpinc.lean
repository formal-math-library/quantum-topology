/-
The sutured solid torus is balanced and has at least two Spin^c structures.
-/
import Canon.Lemmas.Brouwer.Sphere
import Canon.Lemmas.SingularHomology.EulerUniverse
import Canon.Sutured.Models.SolidTorus
import Canon.Lemmas.Sutured.Spinc.RelBoundary
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Two `Spin^c` structures of the sutured solid torus

Two fields differ in a small tube round the core: on a meridian disc one points upwards there and
the other wraps once round the sphere of directions.  If they were homologous, a homotopy fixed on
the boundary would, on the sphere made of two copies of the disc, join a map of degree one to a
map that factors through the disc.

## Main results

* `Sutured.SolidTorusExample.isBalanced_sutured`: the example is balanced.
* `Sutured.SolidTorusExample.not_areHomologousFields`: the two fields are not homologous.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold Manifold3

noncomputable section

namespace Sutured.SolidTorusExample

/-- Euclidean space of dimension three. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean space of dimension two. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The reflection of the disc in the horizontal axis. -/
def mirrorDisc (x : ClosedBall 2) : ClosedBall 2 :=
  ClosedBall.mk !₂[x.val 0, -x.val 1] (by
    refine le_trans (le_of_eq ?_) x.norm_val_le
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two])

/-- The two strips are homeomorphic. -/
def stripHomeomorph : strip 1 ≃ₜ strip (-1) := by
  have hc : Continuous fun p : SolidTorus =>
      SolidTorus.mk (SolidTorus.angle p) (mirrorDisc (SolidTorus.disc p)) := by
    refine SolidTorus.ofProd.continuous.comp (SolidTorus.contMDiff_angle.continuous.prodMk ?_)
    rw [ClosedBall.isEmbedding_val.continuous_iff]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp
    · exact (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).continuous.comp
        contMDiff_discVal.continuous
    · exact ((EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).continuous.comp
        contMDiff_discVal.continuous).neg
  have hinv : ∀ x, mirrorDisc (mirrorDisc x) = x := fun x => ClosedBall.ext (by
    ext i; fin_cases i <;> simp [mirrorDisc])
  have hm : ∀ (σ : ℝ) (p : SolidTorus), p ∈ strip σ →
      SolidTorus.mk (SolidTorus.angle p) (mirrorDisc (SolidTorus.disc p)) ∈ strip (-σ) := by
    intro σ p hp
    refine ⟨?_, ?_⟩
    · rw [SolidTorus.disc_mk]
      refine Eq.trans ?_ hp.1
      simp [mirrorDisc, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    · simpa [mirrorDisc] using hp.2
  exact
    { toFun := fun p => ⟨_, hm 1 p.1 p.2⟩
      invFun := fun p => ⟨SolidTorus.mk (SolidTorus.angle p.1) (mirrorDisc (SolidTorus.disc p.1)),
        by simpa using hm (-1) p.1 p.2⟩
      left_inv := fun p => Subtype.ext (by simp [hinv])
      right_inv := fun p => Subtype.ext (by simp [hinv])
      continuous_toFun := (hc.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hc.comp continuous_subtype_val).subtype_mk fun p => by
        simpa using hm (-1) p.1 p.2 }

/-- The boundary of the solid torus is connected. -/
theorem isPreconnected_boundary : IsPreconnected ((𝓡∂ 3).boundary SolidTorus) := by
  have hS : IsPreconnected (Metric.sphere (0 : E2) 1) :=
    isPreconnected_sphere (by rw [← Module.finrank_eq_rank]; simp) _ _
  have : ConnectedSpace (Metric.sphere (0 : E2) 1) :=
    isConnected_iff_connectedSpace.1 ⟨⟨EuclideanSpace.single 0 1, by simp⟩, hS⟩
  have e : (𝓡∂ 3).boundary SolidTorus = range fun q : Circle × Metric.sphere (0 : E2) 1 =>
      SolidTorus.mk q.1 (ClosedBall.mk q.2.1 (mem_sphere_zero_iff_norm.1 q.2.2).le) := by
    rw [SolidTorus.boundary_eq]
    ext p
    refine ⟨fun hp => ⟨(SolidTorus.angle p, ⟨_, mem_sphere_zero_iff_norm.2 hp⟩), rfl⟩, ?_⟩
    rintro ⟨q, rfl⟩
    exact mem_sphere_zero_iff_norm.1 q.2.2
  rw [e]
  refine (isConnected_range ?_).isPreconnected
  refine SolidTorus.ofProd.continuous.comp (continuous_fst.prodMk ?_)
  exact (continuous_subtype_val.comp continuous_snd).subtype_mk _

/-- The sutured solid torus is balanced. -/
theorem isBalanced_sutured : sutured.IsBalanced := by
  obtain ⟨b, hb⟩ := SolidTorus.boundary_nonempty
  refine ⟨fun x => ⟨b, ?_, hb⟩, AlgebraicTopology.eulerCharacteristic_congr stripHomeomorph,
    fun x hx => ⟨band 0 (1, 0), ?_, mem_iUnion.2 ⟨(0 : Fin 2), (1, 0), by norm_num, rfl⟩⟩⟩
  · rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ b
  refine isPreconnected_boundary.subset_connectedComponentIn hx subset_rfl ?_
  exact sutured.collar_subset (0 : Fin 2) ⟨(1, 0), rfl⟩

/-- A field that has the standard coordinates on the boundary and no zero is compatible. -/
theorem isBoundaryCompatible_fieldOf {C : E2 → E3} (hC : ContinuousOn C (Metric.closedBall 0 1))
    (hne : ∀ w, ‖w‖ ≤ 1 → C w ≠ 0) (hbd : ∀ w, ‖w‖ = 1 → C w = upward w) :
    sutured.IsBoundaryCompatible (fieldOf C) :=
  ⟨continuous_fieldOf hC, fieldOf_ne_zero hne, fieldOf_boundary_values hbd, rfl⟩

/-- The plain field is compatible. -/
theorem isBoundaryCompatible_plainField : sutured.IsBoundaryCompatible plainField :=
  isBoundaryCompatible_fieldOf (continuousOn_withCore continuous_const fun _ _ => rfl)
    (withCore_ne_zero fun _ _ => upUnit_ne_zero) withCore_of_norm_eq_one

/-- The wrapped field is compatible. -/
theorem isBoundaryCompatible_wrappedField : sutured.IsBoundaryCompatible wrappedField :=
  isBoundaryCompatible_fieldOf
    (continuousOn_withCore continuous_wrap fun _ h => wrap_of_norm_eq_one h)
    (withCore_ne_zero fun q _ => wrap_ne_zero q) withCore_of_norm_eq_one

/-- The unit sphere of `ℝ³`. -/
private abbrev S2 : Type := Metric.sphere (0 : E3) 1

/-- The projection of the sphere onto the disc. -/
def shadow (p : E3) : E2 := !₂[p 0, p 1]

/-- The projection is continuous. -/
theorem continuous_shadow : Continuous shadow := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).continuous
  · exact (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).continuous

/-- The squared length of the shadow of a point of the sphere. -/
theorem norm_shadow_sq (p : S2) : ‖shadow p.1‖ ^ 2 = 1 - p.1 2 ^ 2 := by
  have h : ‖(p.1 : E3)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 p.2]; norm_num
  rw [EuclideanSpace.norm_sq_eq] at h ⊢
  simp [shadow, Fin.sum_univ_two, Fin.sum_univ_three] at h ⊢
  linarith

/-- The shadow of a point of the sphere lies in the disc. -/
theorem norm_shadow_le (p : S2) : ‖shadow p.1‖ ≤ 1 := by
  have := norm_shadow_sq p
  nlinarith [norm_nonneg (shadow p.1), sq_nonneg (p.1 2)]

/-- A family without zeros joins the maps at its ends. -/
theorem homotopic_of_family {f g : C(S2, ({0}ᶜ : Set E3))} (H : ℝ × S2 → E3)
    (hH : ContinuousOn H (Icc 0 1 ×ˢ univ)) (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, H (t, p) ≠ 0)
    (h0 : ∀ p, H (0, p) = f p) (h1 : ∀ p, H (1, p) = g p) : f.Homotopic g :=
  ⟨{ toFun := fun q => ⟨H (q.1, q.2), hne _ q.1.2 q.2⟩
     continuous_toFun := (hH.comp_continuous
       ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
       fun q => ⟨q.1.2, mem_univ _⟩).subtype_mk _
     map_zero_left := fun p => Subtype.ext (h0 p)
     map_one_left := fun p => Subtype.ext (h1 p) }⟩

/-- A map that segments join to a linear isomorphism is not nullhomotopic. -/
theorem not_nullhomotopic_of_segment (L : E3 ≃L[ℝ] E3) {f : C(S2, ({0}ᶜ : Set E3))}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, (1 - t) • (f p : E3) + t • L p.1 ≠ 0) : ¬ f.Nullhomotopic := by
  rintro ⟨c, hc⟩
  let g : C(S2, ({0}ᶜ : Set E3)) := ⟨fun p => ⟨L p.1, fun h0 => by
    have hp := mem_sphere_zero_iff_norm.1 p.2
    rw [L.map_eq_zero_iff.1 h0, norm_zero] at hp
    exact zero_ne_one hp⟩, (L.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hfg : f.Homotopic g := homotopic_of_family
    (fun q => (1 - q.1) • (f q.2 : E3) + q.1 • L q.2.1)
    (((continuous_const.sub continuous_fst).smul (continuous_subtype_val.comp
      (f.continuous.comp continuous_snd))).add (continuous_fst.smul
        (L.continuous.comp (continuous_subtype_val.comp continuous_snd)))).continuousOn
    h (fun p => by simp) fun p => by simp [g]
  let M : C(({0}ᶜ : Set E3), ({0}ᶜ : Set E3)) := ⟨fun v => ⟨L.symm v.1, fun h0 =>
    v.2 (L.symm.map_eq_zero_iff.1 h0)⟩,
    (L.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine Brouwer.not_nullhomotopic_sphereToComplZero (E := E3) ?_
  have hM : M.comp g = Brouwer.sphereToComplZero :=
    ContinuousMap.ext fun p => Subtype.ext (L.symm_apply_apply _)
  rw [← hM]
  exact ContinuousMap.Nullhomotopic.comp_right ⟨c, hfg.symm.trans hc⟩ M

/-- A map of the product with the sphere is continuous when it is so over both hemispheres. -/
theorem continuousOn_of_hemispheres {f : ℝ × S2 → E3}
    (h₁ : ContinuousOn f (Icc 0 1 ×ˢ univ ∩ {q | 0 ≤ q.2.1 2}))
    (h₂ : ContinuousOn f (Icc 0 1 ×ˢ univ ∩ {q | q.2.1 2 ≤ 0})) :
    ContinuousOn f (Icc 0 1 ×ˢ univ) := by
  have hc : Continuous fun q : ℝ × S2 => q.2.1 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).continuous.comp
      (continuous_subtype_val.comp continuous_snd)
  refine (h₁.union_of_isClosed h₂ ((isClosed_Icc.prod isClosed_univ).inter
    (isClosed_le continuous_const hc)) ((isClosed_Icc.prod isClosed_univ).inter
    (isClosed_le hc continuous_const))).mono fun q hq => ?_
  exact (le_total 0 (q.2.1 2)).imp (fun h => ⟨hq, h⟩) fun h => ⟨hq, h⟩

/-- If a family with fixed boundary values joins two systems of coordinates over the disc, the map
on the sphere made of two discs that they define is nullhomotopic. -/
theorem nullhomotopic_of_disc_homotopy {C₀ C₁ : E2 → E3}
    (hC₀ : ContinuousOn C₀ (Metric.closedBall 0 1)) (hne : ∀ w, ‖w‖ ≤ 1 → C₀ w ≠ 0)
    {H : ℝ × S2 → E3} (hH : ContinuousOn H (Icc 0 1 ×ˢ univ))
    (hHne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, H (t, p) ≠ 0) (h0 : ∀ p, H (0, p) = C₀ (shadow p.1))
    (h1 : ∀ p, H (1, p) = C₁ (shadow p.1))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p : S2, p.1 2 = 0 → H (t, p) = C₀ (shadow p.1))
    {f : C(S2, ({0}ᶜ : Set E3))}
    (hf : ∀ p, (f p : E3) = if 0 ≤ p.1 2 then C₁ (shadow p.1) else C₀ (shadow p.1)) :
    f.Nullhomotopic := by
  have hscale : ∀ (l : ℝ) (p : S2), l ∈ Icc (0 : ℝ) 1 → ‖l • shadow p.1‖ ≤ 1 := fun l p hl => by
    rw [norm_smul, Real.norm_of_nonneg hl.1]
    exact mul_le_one₀ hl.2 (norm_nonneg _) (norm_shadow_le p)
  have hs : Continuous fun p : S2 => shadow p.1 := continuous_shadow.comp continuous_subtype_val
  -- the map that folds the two discs
  let fold : C(S2, ({0}ᶜ : Set E3)) := ⟨fun p => ⟨C₀ (shadow p.1), hne _ (norm_shadow_le p)⟩,
    (hC₀.comp_continuous hs fun p => by simpa using norm_shadow_le p).subtype_mk _⟩
  have hfold : fold.Homotopic f := by
    refine homotopic_of_family (fun q => if 0 ≤ q.2.1 2 then H q else C₀ (shadow q.2.1)) ?_
      (fun t ht p => ?_) (fun p => by simp only [h0, ite_self]; rfl)
      fun p => by simp only [h1, hf]
    · refine continuousOn_of_hemispheres ?_ ?_
      · exact (hH.mono inter_subset_left).congr fun q hq => if_pos hq.2
      · refine (hC₀.comp (hs.comp continuous_snd).continuousOn fun q _ => by
          simpa using norm_shadow_le q.2).congr fun q hq => ?_
        simp only [Function.comp_apply]
        split_ifs with hq'
        · exact hb _ hq.1.1 _ (le_antisymm hq.2 hq')
        · rfl
    · simp only
      split_ifs
      exacts [hHne t ht p, hne _ (norm_shadow_le p)]
  refine ⟨⟨C₀ 0, hne 0 (by simp)⟩, hfold.symm.trans
    (homotopic_of_family (fun q => C₀ ((1 - q.1) • shadow q.2.1)) ?_ (fun t ht p => ?_)
      (fun p => by simp [fold]) fun p => by simp)⟩
  · exact hC₀.comp
      ((continuous_const.sub continuous_fst).smul (hs.comp continuous_snd)).continuousOn
      fun q hq => by simpa using hscale _ q.2 ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩
  · exact hne _ (hscale _ p ⟨by linarith [ht.2], by linarith [ht.1]⟩)

/-- No family joins the two systems of coordinates over the disc with the boundary values fixed:
on the sphere made of two discs it would join a map of degree one to one that folds. -/
theorem not_exists_disc_homotopy :
    ¬ ∃ Hc : ℝ × S2 → E3, ContinuousOn Hc (Icc 0 1 ×ˢ univ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ p, Hc (t, p) ≠ 0) ∧
      (∀ p, Hc (0, p) = withCore (fun _ => upUnit) (shadow p.1)) ∧
      (∀ p, Hc (1, p) = withCore wrap (shadow p.1)) ∧
      ∀ t (p : S2), p.1 2 = 0 → Hc (t, p) = withCore (fun _ => upUnit) (shadow p.1) := by
  rintro ⟨Hc, hHc, hHcne, hHc0, hHc1, hHcb⟩
  set C₀ : E2 → E3 := withCore fun _ => upUnit with hC₀
  set C₁ : E2 → E3 := withCore wrap with hC₁
  have hC₀c : ContinuousOn C₀ (Metric.closedBall 0 1) :=
    continuousOn_withCore continuous_const fun _ _ => rfl
  have hC₁c : ContinuousOn C₁ (Metric.closedBall 0 1) :=
    continuousOn_withCore continuous_wrap fun _ h => wrap_of_norm_eq_one h
  have hC₀n : ∀ w, ‖w‖ ≤ 1 → C₀ w ≠ 0 := withCore_ne_zero fun _ _ => upUnit_ne_zero
  have hC₁n : ∀ w, ‖w‖ ≤ 1 → C₁ w ≠ 0 := withCore_ne_zero fun q _ => wrap_ne_zero q
  have hscale : ∀ (l : ℝ) (p : S2), l ∈ Icc (0 : ℝ) 1 → ‖l • shadow p.1‖ ≤ 1 := fun l p hl => by
    rw [norm_smul, Real.norm_of_nonneg hl.1]
    exact mul_le_one₀ hl.2 (norm_nonneg _) (norm_shadow_le p)
  have hcl : ∀ (C : E2 → E3) (f : ℝ → ℝ), ContinuousOn C (Metric.closedBall 0 1) → Continuous f →
      (∀ t ∈ Icc (0 : ℝ) 1, f t ∈ Icc (0 : ℝ) 1) →
      ContinuousOn (fun q : ℝ × S2 => C (f q.1 • shadow q.2.1)) (Icc 0 1 ×ˢ univ) :=
    fun C f hC hf hfI => hC.comp
      ((hf.comp continuous_fst).smul ((continuous_shadow.comp continuous_subtype_val).comp
        continuous_snd)).continuousOn
      fun q hq => by simpa using hscale _ q.2 (hfI _ hq.1)
  -- the map of the two discs, at the end and shrunk to the core
  let Z : Type := C(S2, ({0}ᶜ : Set E3))
  let H₂ : ℝ × S2 → E3 := fun q =>
    if 0 ≤ q.2.1 2 then C₁ ((1 - q.1 / 2) • shadow q.2.1) else C₀ ((1 - q.1 / 2) • shadow q.2.1)
  have hhalf : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t / 2 ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hagree : ∀ w : E2, 1 / 2 ≤ ‖w‖ → C₁ w = C₀ w := fun w hw => by
    rcases hw.eq_or_lt with e | e
    · simp only [hC₀, hC₁, withCore, if_pos e.symm.le]
      exact wrap_of_norm_eq_one (by simp [norm_smul, ← e])
    · simp only [hC₀, hC₁, withCore, if_neg (not_le.2 e)]
  have hH₂ : ContinuousOn H₂ (Icc 0 1 ×ˢ univ) := by
    refine continuousOn_of_hemispheres ?_ ?_
    · exact ((hcl C₁ (fun t => 1 - t / 2) hC₁c (by fun_prop) hhalf).mono inter_subset_left).congr
        fun q hq => if_pos hq.2
    · refine ((hcl C₀ (fun t => 1 - t / 2) hC₀c (by fun_prop) hhalf).mono
        inter_subset_left).congr fun q hq => ?_
      simp only [H₂]
      split_ifs with hq'
      · refine hagree _ ?_
        have hn : ‖shadow q.2.1‖ = 1 := by
          have := norm_shadow_sq q.2
          rw [le_antisymm hq.2 hq'] at this
          nlinarith [norm_nonneg (shadow q.2.1)]
        rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (hhalf _ hq.1.1).1]
        linarith [hq.1.1.2]
      · rfl
  have hH₂ne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, H₂ (t, p) ≠ 0 := fun t ht p => by
    simp only [H₂]; split_ifs
    exacts [hC₁n _ (hscale _ p (hhalf t ht)), hC₀n _ (hscale _ p (hhalf t ht))]
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hsl : ∀ t ∈ Icc (0 : ℝ) 1, Continuous fun p : S2 => H₂ (t, p) := fun t ht =>
    hH₂.comp_continuous (continuous_const.prodMk continuous_id) fun p => ⟨ht, mem_univ _⟩
  let mid : Z := ⟨fun p => ⟨H₂ (0, p), hH₂ne 0 hI0 p⟩, (hsl 0 hI0).subtype_mk _⟩
  let core : Z := ⟨fun p => ⟨H₂ (1, p), hH₂ne 1 hI1 p⟩, (hsl 1 hI1).subtype_mk _⟩
  have h1 : mid.Nullhomotopic := nullhomotopic_of_disc_homotopy hC₀c hC₀n hHc hHcne hHc0 hHc1
    (fun t _ => hHcb t) fun p => by simp [mid, H₂]
  have h2 : mid.Homotopic core := homotopic_of_family H₂ hH₂ hH₂ne (fun p => rfl) fun p => rfl
  -- the coordinates of the shrunk map
  have hcore : ∀ p : S2, H₂ (1, p) =
      !₂[2 * max (p.1 2) 0 * p.1 0, 2 * max (p.1 2) 0 * p.1 1, 1 - 2 * max (p.1 2) 0 ^ 2] := by
    intro p
    have hle : ‖((1 : ℝ) - 1 / 2) • shadow p.1‖ ≤ 1 / 2 := by
      rw [norm_smul]; norm_num; linarith [norm_shadow_le p]
    have he : (2 : ℝ) • ((1 : ℝ) - 1 / 2) • shadow p.1 = shadow p.1 := by
      rw [smul_smul]; norm_num
    simp only [H₂, hC₀, hC₁, withCore, if_pos hle, he]
    split_ifs with hp
    · rw [max_eq_left hp]
      have hs : Real.sqrt (1 - ‖shadow p.1‖ ^ 2) = p.1 2 := by
        rw [norm_shadow_sq, sub_sub_cancel, Real.sqrt_sq hp]
      ext i
      fin_cases i
      · simp [wrap, hs]; simp [shadow]
      · simp [wrap, hs]; simp [shadow]
      · simp [wrap, norm_shadow_sq]; ring
    · rw [max_eq_right (not_le.1 hp).le]
      ext i
      fin_cases i <;> simp [upUnit]
  -- the shrunk map is, up to homotopy, a reflection
  let T : E3 ≃L[ℝ] E3 := (LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 3 => if i = 2 then
    LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ).toContinuousLinearEquiv
  obtain ⟨c, hc⟩ := h1
  refine not_nullhomotopic_of_segment T (f := core) (fun t ht p h0 => ?_) ⟨c, h2.symm.trans hc⟩
  have e : ∀ i, ((1 - t) • H₂ (1, p) + t • T p.1) i = 0 := fun i => congrArg (fun v : E3 => v i) h0
  have e0 := e 0; have e1 := e 1; have e2 := e 2
  simp only [hcore] at e0 e1 e2
  simp [T] at e0 e1 e2
  set m := max (p.1 2) 0 with hm
  have hm0 : 0 ≤ m := le_max_right _ _
  have hk : 0 ≤ (1 - t) * (2 * m) := mul_nonneg (by linarith [ht.2]) (by linarith)
  have hn : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 = 1 := by
    have h : ‖(p.1 : E3)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 p.2]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa [Fin.sum_univ_three] using h
  rcases (show ((1 - t) * (2 * m) + t = 0) ∨ (p.1 0 = 0 ∧ p.1 1 = 0) by
    by_cases hc : (1 - t) * (2 * m) + t = 0
    · exact Or.inl hc
    · have h : ∀ x : ℝ, ((1 - t) * (2 * m) + t) * x = 0 → x = 0 := fun x hx =>
        (mul_eq_zero.1 hx).resolve_left hc
      exact Or.inr ⟨h _ (by linarith), h _ (by linarith)⟩)
    with hc | ⟨a, b⟩
  · have ht0 : t = 0 := by linarith [ht.1]
    subst ht0
    have : m = 0 := by linarith
    simp [this] at e2
  · rw [a, b] at hn
    rcases sq_eq_one_iff.1 (show p.1 2 ^ 2 = 1 by linarith) with hp | hp <;>
      rw [hp] at e2 hm <;> norm_num at hm <;> rw [hm] at e2 <;> linarith

/-- The point of the meridian disc `{1} × D²` below a point of the sphere. -/
def meridianPoint (p : S2) : SolidTorus :=
  SolidTorus.mk 1 (ClosedBall.mk (shadow p.1) (norm_shadow_le p))

/-- The point depends continuously on the point of the sphere. -/
theorem continuous_meridianPoint : Continuous meridianPoint :=
  SolidTorus.ofProd.continuous.comp (continuous_const.prodMk
    ((continuous_shadow.comp continuous_subtype_val).subtype_mk _))

/-- The point that is removed: on the core, opposite to the meridian disc. -/
def farPoint : SolidTorus := SolidTorus.core (Circle.exp Real.pi)

/-- The meridian disc misses the removed point. -/
theorem meridianPoint_ne_farPoint (p : S2) : meridianPoint p ≠ farPoint := fun e => by
  have h1 : (1 : Circle) = Circle.exp Real.pi := congrArg SolidTorus.angle e
  have h2 : (1 : ℂ) = Complex.exp (Real.pi * Complex.I) :=
    (congrArg (fun z : Circle => (z : ℂ)) h1).trans (Circle.coe_exp _)
  rw [Complex.exp_pi_mul_I] at h2
  norm_num at h2

/-- Over the meridian disc the coordinates of a field are the given ones. -/
theorem derivEquiv_fieldOf_meridianPoint (C : E2 → E3) (p : S2) :
    derivEquiv (meridianPoint p) (fieldOf C (meridianPoint p)) = C (shadow p.1) := by
  refine ((derivEquiv (meridianPoint p)).apply_symm_apply _).trans ?_
  ext i
  fin_cases i <;> simp [turned, meridianPoint]

/-- Homologous fields with the same boundary values are homotopic off the removed point with fixed
boundary values. -/
theorem exists_homotopy_rel {γ : SuturedManifold orientation} (hT : γ.tori = ∅)
    {u v : ∀ y : SolidTorus, TangentSpace (𝓡∂ 3) y} (hu : γ.IsBoundaryCompatible u)
    (hv : γ.IsBoundaryCompatible v) (h : γ.AreHomologousFields u v)
    (huv : ∀ y ∈ (𝓡∂ 3).boundary SolidTorus, u y = v y) :
    ∃ G : ℝ → ∀ y : SolidTorus, TangentSpace (𝓡∂ 3) y,
      ContinuousOn (fun q : ℝ × SolidTorus => (⟨q.2, G q.1 q.2⟩ : TangentBundle (𝓡∂ 3) SolidTorus))
        (Icc 0 1 ×ˢ {farPoint}ᶜ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ ({farPoint}ᶜ : Set SolidTorus), G t y ≠ 0) ∧
      (∀ y ∈ ({farPoint}ᶜ : Set SolidTorus), G 0 y = u y ∧ G 1 y = v y) ∧
      ∀ t, ∀ y ∈ (𝓡∂ 3).boundary SolidTorus, G t y = u y := by
  have hx : farPoint ∈ (𝓡∂ 3).interior SolidTorus := SolidTorus.core_mem_interior _
  obtain ⟨F, hF, hF0, hF01, hFb⟩ := h.exists_homotopy_fixed_boundary hT hu hv huv hx
  have hD : ∀ y : SolidTorus, y ∈ ({farPoint}ᶜ : Set SolidTorus) →
      y ∈ connectedComponent farPoint \ {farPoint} := fun y hy =>
    ⟨by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ y, hy⟩
  refine ⟨fun t => F (projIcc (0 : ℝ) 1 zero_le_one t), ?_, fun t ht y hy =>
    (hF0 _ (projIcc (0 : ℝ) 1 zero_le_one t).2 y (hD y hy)).1,
    fun y hy => by simpa using hF01 y (hD y hy),
    fun t y hy => hFb _ (projIcc (0 : ℝ) 1 zero_le_one t).2 y (hD y fun e =>
      disjoint_left.1 ((𝓡∂ 3).disjoint_interior_boundary (M := SolidTorus)) hx
        ((mem_singleton_iff.1 e) ▸ hy)) hy⟩
  exact hF.comp (f := fun q : ℝ × SolidTorus => ((projIcc (0 : ℝ) 1 zero_le_one q.1 : ℝ), q.2))
    ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
      continuous_snd).continuousOn
    fun q hq => ⟨(projIcc (0 : ℝ) 1 zero_le_one q.1).2, hD _ hq.2⟩

/-- The two fields are not homologous. -/
theorem not_areHomologousFields :
    ¬ sutured.AreHomologousFields plainField wrappedField := by
  intro h
  obtain ⟨G, hG, hG0, hG01, hGb⟩ := exists_homotopy_rel rfl isBoundaryCompatible_plainField
    isBoundaryCompatible_wrappedField h fun y hy => by
      have hn : ‖(SolidTorus.disc y).val‖ = 1 := by rw [SolidTorus.boundary_eq] at hy; exact hy
      show fieldOf _ y = fieldOf _ y
      unfold fieldOf
      rw [withCore_of_norm_eq_one _ hn, withCore_of_norm_eq_one _ hn]
  refine not_exists_disc_homotopy
    ⟨fun q => derivEquiv (meridianPoint q.2) (G q.1 (meridianPoint q.2)), ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ContinuousOn (fun q : ℝ × S2 => (⟨meridianPoint q.2, G q.1 (meridianPoint q.2)⟩ :
        TangentBundle (𝓡∂ 3) SolidTorus)) (Icc 0 1 ×ˢ univ) :=
      hG.comp (f := fun q : ℝ × S2 => (q.1, meridianPoint q.2))
        (continuous_fst.prodMk (continuous_meridianPoint.comp continuous_snd)).continuousOn
        fun q hq => ⟨hq.1, meridianPoint_ne_farPoint _⟩
    have h2 : Continuous fun v : TangentBundle (𝓡∂ 3) SolidTorus =>
        mvfderiv (𝓡∂ 3) immersion v.proj v.2 :=
      continuous_mvfderiv_apply (contMDiff_immersion.of_le (by simp))
    refine (h2.comp_continuousOn h1).congr fun q _ => ?_
    exact derivEquiv_apply _ _
  · exact fun t ht p h0 => hG0 t ht _ (meridianPoint_ne_farPoint p)
      ((derivEquiv (meridianPoint p)).map_eq_zero_iff.1 h0)
  · exact fun p => (congrArg (derivEquiv (meridianPoint p))
      (hG01 _ (meridianPoint_ne_farPoint p)).1).trans (derivEquiv_fieldOf_meridianPoint _ p)
  · exact fun p => (congrArg (derivEquiv (meridianPoint p))
      (hG01 _ (meridianPoint_ne_farPoint p)).2).trans (derivEquiv_fieldOf_meridianPoint _ p)
  · intro t p hp
    have hb : meridianPoint p ∈ (𝓡∂ 3).boundary SolidTorus := by
      rw [SolidTorus.boundary_eq]
      have := norm_shadow_sq p
      rw [hp] at this
      show ‖shadow p.1‖ = 1
      nlinarith [norm_nonneg (shadow p.1)]
    exact (congrArg (derivEquiv (meridianPoint p)) (hGb t _ hb)).trans
      (derivEquiv_fieldOf_meridianPoint _ p)

end Sutured.SolidTorusExample
