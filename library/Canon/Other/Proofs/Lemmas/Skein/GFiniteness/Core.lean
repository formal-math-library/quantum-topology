import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Displacement
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.Squeeze

/-!
# The core of a thickened graph and the stretching of its slabs

The core of a graph model consists of the open balls of radius `9 / 4` and the open slabs. An
isotopy inside the thickening carries every compact part of it into the core, and an isotopy
inside the core stretches the slabs over given levels, so that what lies away from these levels
goes into the balls of radius `12 / 5`.
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.Skein

/-- The motion of space along the first axis to the proportion `χ` between a point and its image
under a function of the first coordinate. -/
def axialStretch (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (g : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  q + (χ q * (g (q 0) - q 0)) • EuclideanSpace.single 0 1

section Stretch

variable {χ : EuclideanSpace ℝ (Fin 3) → ℝ} {g : ℝ → ℝ}

/-- The coordinates of a stretched point. -/
lemma axialStretch_apply (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (g : ℝ → ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    axialStretch χ g q 0 = q 0 + χ q * (g (q 0) - q 0) ∧ axialStretch χ g q 1 = q 1 ∧
      axialStretch χ g q 2 = q 2 := by
  simp [axialStretch]

/-- Where the proportion is zero or one, a stretched point is the point or its image. -/
lemma axialStretch_eq (q : EuclideanSpace ℝ (Fin 3)) (h : χ q = 1 ∨ g (q 0) = q 0) :
    axialStretch χ g q = !₂[g (q 0), q 1, q 2] := by
  obtain ⟨h0, h1, h2⟩ := axialStretch_apply χ g q
  rcases h with h | h <;> ext k <;> fin_cases k <;> simp [h0, h1, h2, h]

variable (hχ : ∀ q, 0 ≤ χ q ∧ χ q ≤ 1) (hg : ContDiff ℝ ∞ g) (hd : ∀ r, 0 < deriv g r)
  (hχn : ∀ q (r : ℝ), χ (q + r • EuclideanSpace.single 0 1) = χ q)

include hχ hg hd in
/-- Along the first axis the stretched coordinate increases. -/
lemma hasDerivAt_axialStretch_line (q : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    HasDerivAt (fun x => x + χ q * (g x - x)) (1 + χ q * (deriv g r - 1)) r ∧
      0 < 1 + χ q * (deriv g r - 1) := by
  refine ⟨(hasDerivAt_id' r).add (((hg.differentiable (by simp) r).hasDerivAt.sub
    (hasDerivAt_id' r)).const_mul _), ?_⟩
  rcases (hχ q).2.lt_or_eq with h | h
  · nlinarith [hd r, (hχ q).1]
  · rw [h]; linarith [hd r]

include hχ hg hd hχn in
/-- A stretch is injective. -/
lemma injective_axialStretch : Injective (axialStretch χ g) := by
  intro p q h
  obtain ⟨hp0, hp1, hp2⟩ := axialStretch_apply χ g p
  obtain ⟨hq0, hq1, hq2⟩ := axialStretch_apply χ g q
  have h1 : p 1 = q 1 := by rw [← hp1, ← hq1, h]
  have h2 : p 2 = q 2 := by rw [← hp2, ← hq2, h]
  have hpq : p = q + (p 0 - q 0) • EuclideanSpace.single 0 1 := by
    ext k; fin_cases k <;> simp [h1, h2]
  have hχpq : χ p = χ q := (congrArg χ hpq).trans (hχn q _)
  have hmono : StrictMono fun x => x + χ q * (g x - x) :=
    strictMono_of_hasDerivAt_pos (fun r => (hasDerivAt_axialStretch_line hχ hg hd q r).1)
      fun r => (hasDerivAt_axialStretch_line hχ hg hd q r).2
  have h0 : p 0 = q 0 := hmono.injective (by
    show p 0 + χ q * (g (p 0) - p 0) = q 0 + χ q * (g (q 0) - q 0)
    rw [← hq0, ← h, hp0, hχpq])
  rw [hpq, h0, sub_self, zero_smul, add_zero]

include hχ hg hd hχn in
/-- A stretch is an immersion. -/
lemma injective_fderiv_axialStretch (hχs : ContDiff ℝ ∞ χ) (q : EuclideanSpace ℝ (Fin 3)) :
    Injective (fderiv ℝ (axialStretch χ g) q) := by
  set n : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  set a : EuclideanSpace ℝ (Fin 3) → ℝ := fun p => χ p * (g (p 0) - p 0)
  have ha : DifferentiableAt ℝ a q :=
    (hχs.differentiable (by simp) q).mul (((hg.differentiable (by simp) _).comp q
      (by fun_prop)).sub (by fun_prop))
  have hD : HasFDerivAt (axialStretch χ g)
      (ContinuousLinearMap.id ℝ _ + (fderiv ℝ a q).smulRight n) q :=
    (hasFDerivAt_id q).add (ha.hasFDerivAt.smul_const n)
  have hline : HasDerivAt (fun r : ℝ => a (q + r • n)) (χ q * (deriv g (q 0) - 1)) 0 := by
    have h1 : HasDerivAt (fun r : ℝ => g (q 0 + r)) (deriv g (q 0)) 0 :=
      HasDerivAt.comp_const_add (q 0) 0 (by
        rw [add_zero]; exact (hg.differentiable (by simp) _).hasDerivAt)
    refine (((h1.sub ((hasDerivAt_id' (0 : ℝ)).const_add (q 0))).const_mul (χ q))
      ).congr_of_eventuallyEq (.of_forall fun r => ?_)
    simp [a, n, hχn]
  have hl : HasDerivAt (fun r : ℝ => q + r • n) n 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add q
  have hcmp := ha.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hv : fderiv ℝ a q n = χ q * (deriv g (q 0) - 1) := hcmp.unique hline
  rw [hD.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv0 => ?_
  simp only [add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply] at hv0
  have hvn : v = (-fderiv ℝ a q v) • n := by
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hv0
  rw [hvn, map_smul, hv, smul_eq_mul, ← add_smul, smul_eq_zero] at hv0
  rcases hv0 with h | h
  · have hz : -fderiv ℝ a q v * (1 + χ q * (deriv g (q 0) - 1)) = 0 := by rw [← h]; ring
    rw [hvn, (mul_eq_zero.1 hz).resolve_right
      (hasDerivAt_axialStretch_line hχ hg hd q (q 0)).2.ne', zero_smul]
  · exact absurd h (by simp [n])

end Stretch

/-- An increasing function fixed beyond `7 / 4` takes a small interval about `t` onto one
containing `[-5 / 3, 5 / 3]`, and `t` to zero. -/
theorem exists_stretchFun {t δ : ℝ} (ht : |t| ≤ 1 / 2) (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ r, 0 < deriv g r) ∧ g t = 0 ∧
      (∀ r, 7 / 4 ≤ |r| → g r = r) ∧ g (t - δ) ≤ -(5 / 3) ∧ 5 / 3 ≤ g (t + δ) := by
  set κ : ℝ := 1 - min (1 / 2) (3 * δ / 5)
  have hm : 0 < min (1 / 2) (3 * δ / 5) := lt_min (by norm_num) (by positivity)
  have hκ : 1 / 2 ≤ κ ∧ κ < 1 :=
    ⟨by linarith [min_le_left (1 / 2 : ℝ) (3 * δ / 5)], by linarith⟩
  have hκδ : (1 - κ) * (5 / 3) ≤ δ := by linarith [min_le_right (1 / 2 : ℝ) (3 * δ / 5)]
  set χ := evenCutoff (5 / 3) (7 / 4)
  set k : ℝ → ℝ := fun x => squeezeFun (5 / 3) (7 / 4) κ x + t * χ x
  have hcd : (0 : ℝ) ≤ 5 / 3 ∧ (5 / 3 : ℝ) < 7 / 4 := by norm_num
  have hk : ContDiff ℝ ∞ k :=
    ((contDiff_squeezeFun (5 / 3) (7 / 4)).comp (contDiff_const.prodMk contDiff_id)).add
      (contDiff_const.mul (contDiff_evenCutoff _ _))
  have hkd : ∀ x, 0 < deriv k x := fun x => by
    have hd : HasDerivAt k
        (1 - κ * χ x - κ * (x * deriv χ x) + t * deriv χ x) x :=
      (hasDerivAt_squeezeFun _ _ κ x).add
        ((((contDiff_evenCutoff _ _).differentiable (by simp) x).hasDerivAt).const_mul t)
    rw [hd.deriv]
    have h1 : κ * χ x < 1 := (mul_le_of_le_one_right (by linarith [hκ.1])
      (evenCutoff_mem _ _ x).2).trans_lt hκ.2
    suffices h2 : 0 ≤ (t - κ * x) * deriv χ x by linarith
    rcases lt_or_ge |x| (5 / 3) with hx | hx
    · have he : χ =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [continuous_abs.continuousAt.eventually_mem (Iio_mem_nhds hx)] with y hy
        exact evenCutoff_of_abs_le hcd.1 hcd.2 (le_of_lt hy)
      simp [he.deriv_eq]
    · have h3 := mul_deriv_evenCutoff_nonpos hcd.1 hcd.2 x
      obtain ⟨ht0, ht1⟩ := abs_le.1 ht
      rcases le_or_gt 0 x with h0 | h0
      · rw [abs_of_nonneg h0] at hx
        exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith)
          (nonpos_of_mul_nonpos_right (a := x) h3 (by linarith))
      · rw [abs_of_neg h0] at hx
        exact mul_nonneg (by nlinarith) (by by_contra hneg; push Not at hneg; nlinarith)
  have hfix : ∀ r, 7 / 4 ≤ |r| → k r = r := fun r hr => by
    simp [k, χ, squeezeFun, evenCutoff_of_le_abs hcd.1 hcd.2 hr]
  have hmono : StrictMono k := strictMono_of_deriv_pos hkd
  have hsurj : Surjective k := fun y => by
    obtain ⟨M, hM, hMy⟩ : ∃ M, 7 / 4 ≤ M ∧ |y| ≤ M :=
      ⟨max (7 / 4) |y|, le_max_left _ _, le_max_right _ _⟩
    obtain ⟨r, -, hr⟩ := intermediate_value_Icc (show -M ≤ M by linarith) hk.continuous.continuousOn
      (show y ∈ Icc (k (-M)) (k M) by
        rw [hfix _ (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact hM),
          hfix _ (by rw [abs_of_nonneg (by linarith)]; exact hM)]
        exact abs_le.1 hMy)
    exact ⟨r, hr⟩
  have hinj : ∀ q, Injective (fderiv ℝ k q) := fun q v w h => by
    rw [fderiv_eq_deriv_mul, fderiv_eq_deriv_mul] at h
    simpa [(hkd q).ne'] using h
  obtain ⟨ψ, hψ, hψk, hkψ⟩ := exists_inverse_family (φ := fun _ => k) (hk.comp contDiff_snd)
    (fun _ => ⟨hmono.injective, hsurj⟩) (fun _ => hinj)
  set g : ℝ → ℝ := ψ 0
  have hgs : ContDiff ℝ ∞ g := hψ.comp (contDiff_const.prodMk contDiff_id)
  have hgk : ∀ y, g (k y) = y := hψk 0
  have hkg : ∀ y, k (g y) = y := hkψ 0
  have hgmono : Monotone g := fun a b hab => hmono.le_iff_le.1 (by rwa [hkg, hkg])
  have hk1 : ∀ x : ℝ, |x| ≤ 5 / 3 → k x = (1 - κ) * x + t := fun x hx => by
    simp [k, χ, squeezeFun_of_abs_le hcd.1 hcd.2 hx, evenCutoff_of_abs_le hcd.1 hcd.2 hx]
  refine ⟨g, hgs, fun r => ?_, ?_, fun r hr => ?_, ?_, ?_⟩
  · have h := ((hk.differentiable (by simp) (g r)).hasDerivAt.comp r
      (hgs.differentiable (by simp) r).hasDerivAt).unique
        ((hasDerivAt_id' r).congr_of_eventuallyEq (.of_forall hkg))
    exact (pos_iff_pos_of_mul_pos (h.symm ▸ zero_lt_one)).1 (hkd _)
  · calc g t = g (k 0) := by rw [hk1 0 (by norm_num)]; simp
      _ = 0 := hgk 0
  · conv_lhs => rw [← hfix r hr]
    exact hgk r
  · refine (hgmono ?_).trans_eq (hgk _)
    rw [hk1 _ (by norm_num)]
    linarith
  · refine (hgk _).symm.trans_le (hgmono ?_)
    rw [hk1 _ (by norm_num)]
    linarith

namespace GraphModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} (Γ : GraphModel o)

/-- The core: the open balls of radius `9 / 4` and the open slabs. -/
def core : Set M :=
  (⋃ v, Γ.ball v '' Metric.ball 0 (9 / 4)) ∪ ⋃ e, Γ.tube e '' openSlab

/-- The core is open. -/
theorem isOpen_core : IsOpen Γ.core := by
  refine (isOpen_iUnion fun v => ?_).union (isOpen_iUnion fun e => ?_)
  · exact (Γ.isPositiveEmbedding_ball v).1.isOpenMap _ Metric.isOpen_ball
  · refine (Γ.isPositiveEmbedding_tube e).1.isOpenMap _ ?_
    simp only [openSlab, ofPred_and]
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      ((isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_lt (by fun_prop) continuous_const))

/-- The core lies in the open thickening. -/
theorem core_subset_region : Γ.core ⊆ Γ.region :=
  union_subset_union_left _
    (iUnion_mono fun _ => image_mono (Metric.ball_subset_ball (by norm_num)))

/-- The part up to `7 / 4` of a closed slab meets the core only in the open slab. -/
lemma mem_openSlab_of_mem_core {e : Γ.Edge} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ closedSlab)
    (h0 : |p 0| ≤ 7 / 4) (h : Γ.tube e p ∈ Γ.core) : p ∈ openSlab := by
  rcases h with h | h
  · obtain ⟨v, q, hq, he⟩ := mem_iUnion.1 h
    have hq' := mem_ball_zero_iff.1 hq
    obtain ⟨s, -, -, hA, -⟩ := coord_of_ball_eq_tube (show ‖q‖ ≤ 3 by linarith) hp he
    have hs : endSign s * p 0 ≤ |p 0| :=
      (le_abs_self _).trans (by rw [abs_mul, (endSign_sq s).2, one_mul])
    linarith [sq_coord_le (Γ.angle (e, s)) q]
  · obtain ⟨e', p', hp', he⟩ := mem_iUnion.1 h
    obtain rfl : e' = e := by
      by_contra hne
      exact (Γ.disjoint_tube e' e hne).le_bot
        ⟨⟨p', ⟨hp'.1.le, hp'.2.1.le, hp'.2.2.le⟩, he⟩, p, hp, rfl⟩
    exact (Γ.isPositiveEmbedding_tube e').1.injective he ▸ hp'

/-- A point of an open slab beyond `5 / 3` lies in a ball of radius `12 / 5`. -/
lemma exists_ball_of_far {e : Γ.Edge} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ openSlab)
    (h : 5 / 3 ≤ |p 0|) : ∃ v, Γ.tube e p ∈ Γ.ball v '' Metric.ball 0 (12 / 5) := by
  obtain ⟨s, hs⟩ : ∃ s, endSign s * p 0 = |p 0| := by
    rcases abs_choice (p 0) with h' | h'
    · exact ⟨true, by simp [endSign, h']⟩
    · exact ⟨false, by simp [endSign, h']⟩
  have hp' : p ∈ closedSlab := ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  refine ⟨Γ.endPoint (e, s), _, mem_ball_zero_iff.2 ?_,
    (Γ.tube_eq_ball e s p hp' (by linarith [hs])).symm⟩
  obtain ⟨hA, hL, hZ⟩ := coord_portMap Γ.width (Γ.angle (e, s)) s p
  have hw := Γ.width_pos
  refine (norm_le_of_coord (θ := Γ.angle (e, s)) (A := 7 / 3) (B := 1 / 4) (Z := 1 / 4)
    (r := 119 / 50) (by norm_num) ?_ ?_ ?_ (by norm_num)).trans_lt (by norm_num)
  · rw [hA, hs, abs_le]
    constructor <;> linarith [hp.1]
  · rw [hL, abs_neg, mul_assoc, abs_mul, (endSign_sq s).2, one_mul, abs_mul, abs_of_pos hw]
    exact (mul_le_of_le_one_right hw.le hp'.2.1).trans Γ.width_le
  · rw [hZ, abs_mul, abs_of_pos hw]
    exact (mul_le_of_le_one_right hw.le hp'.2.2).trans Γ.width_le

variable [T2Space M]

/-- Families supported in finitely many disjoint pieces end in one map isotopic to the identity
inside any set containing the pieces, which acts in each piece by the end of its family. -/
theorem exists_isIsotopicToIdIn_pieces {ι : Type*} [Finite ι]
    {φ : ι → EuclideanSpace ℝ (Fin 3) → M} (hφ : ∀ i, IsPositiveEmbedding o (φ i))
    {g : ι → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hg : ∀ i, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => g i p.1 p.2)
    {C : ι → Set (EuclideanSpace ℝ (Fin 3))} (hC : ∀ i, IsCompact (C i))
    (hgC : ∀ i s q, q ∉ C i → g i s q = q) (hg0 : ∀ i q, g i 0 q = q)
    (hinj : ∀ i s, Injective (g i s)) (himm : ∀ i s q, Injective (fderiv ℝ (g i s) q))
    (hd : Pairwise fun i j => Disjoint (φ i '' C i) (φ j '' C j)) {U : Set M}
    (hU : ∀ i, φ i '' C i ⊆ U) :
    ∃ h, IsIsotopicToIdIn (𝓡 3) U h ∧ (∀ i, ∀ q ∈ C i, h (φ i q) = φ i (g i 1 q)) ∧
      ∀ x, (∀ i, x ∉ φ i '' C i) → h x = x := by
  classical
  have := Fintype.ofFinite ι
  have hgt : ∀ i s, ContDiff ℝ ∞ (g i s) := fun i s =>
    (hg i).comp (contDiff_const.prodMk contDiff_id)
  have hone : ∀ i, IsIsotopicToIdIn (𝓡 3) U (extendById (φ i) (g i 1)) := fun i => by
    have hld : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (φ i) := fun q =>
      isLocalDiffeomorphAt_of_injOn isOpen_univ (hφ i).2.1.contMDiffOn (hφ i).1.injective.injOn
        (fun x _ => (hφ i).bijective_mfderiv x) (mem_univ q)
    obtain ⟨ψ, hψ, hψg, hgψ⟩ := exists_inverse_family (hg i)
      (fun s => ⟨hinj i s, surjective_of_eq_id_outside (hgt i s) (himm i s) (hC i) (hgC i s)⟩)
      (himm i)
    exact isIsotopicToIdIn_extendById hld ((hC i).image (hφ i).1.continuous) (hg i) hψ hψg hgψ
      (hg0 i) (fun t a b h => by rw [(hφ i).1.injective h])
      (fun t a b h => by rw [(hφ i).1.injective h]) (hgC i) (hU i)
  suffices hs : ∀ s : Finset ι, ∃ h, IsIsotopicToIdIn (𝓡 3) U h ∧
      (∀ i ∈ s, ∀ q ∈ C i, h (φ i q) = φ i (g i 1 q)) ∧
      ∀ x, (∀ i ∈ s, x ∉ φ i '' C i) → h x = x by
    obtain ⟨h, h1, h2, h3⟩ := hs Finset.univ
    exact ⟨h, h1, fun i => h2 i (Finset.mem_univ i), fun x hx => h3 x fun i _ => hx i⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨id, .id, by simp, fun _ _ => rfl⟩
  | insert a s ha ih =>
    obtain ⟨h, hiso, hin, hout⟩ := ih
    have hfix : ∀ x, x ∉ φ a '' C a → extendById (φ a) (g a 1) x = x := fun x hx =>
      extendById_of_notMem (hφ a).1 (hgC a) hx
    refine ⟨extendById (φ a) (g a 1) ∘ h, (hone a).comp hiso, fun i hi q hq => ?_, fun x hx => ?_⟩
    · rw [comp_apply]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [hout _ fun j hj hmem => (hd (ne_of_mem_of_not_mem hj ha)).le_bot ⟨hmem, q, hq, rfl⟩,
          extendById_apply (hφ i).1.injective]
      · rw [hin i hi q hq]
        refine hfix _ fun hmem => (hd (ne_of_mem_of_not_mem hi ha)).le_bot ⟨⟨_, ?_, rfl⟩, hmem⟩
        by_contra hne
        exact hne (by rw [show g i 1 q = q from hinj i 1 (hgC i 1 _ hne)]; exact hq)
    · rw [comp_apply, hout x fun i hi => hx i (Finset.mem_insert_of_mem hi),
        hfix x (hx a (Finset.mem_insert_self _ _))]

/-- An isotopy inside the open thickening carries a compact part of it into the core. -/
theorem exists_isIsotopicToIdIn_core {C : Set M} (hC : IsCompact C) (hCR : C ⊆ Γ.region) :
    ∃ h, IsIsotopicToIdIn (𝓡 3) Γ.region h ∧ h '' C ⊆ Γ.core := by
  obtain ⟨c, hc0, hc3, hcC⟩ := Γ.exists_radius_of_compact hC hCR
  set d := (c + 3) / 2 with hd
  have hcd : c < d := by rw [hd]; linarith
  have hd3 : d < 3 := by rw [hd]; linarith
  set t : ℝ → ℝ := fun s => Real.smoothTransition s * (1 / 2)
  have ht : ∀ s, 0 ≤ t s ∧ t s < 1 := fun s =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg s) (by norm_num),
      (mul_le_of_le_one_left (by norm_num) (Real.smoothTransition.le_one s)).trans_lt
        (by norm_num)⟩
  set g := fun (s : ℝ) (q : EuclideanSpace ℝ (Fin 3)) => radialSqueeze c d (t s) q
  have hts : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (t p.1, p.2) :=
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).prodMk contDiff_snd
  have hg : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => g p.1 p.2 := by
    have h := (contDiff_radialSqueeze (V := EuclideanSpace ℝ (Fin 3)) c d).comp hts
    simpa only [g, comp_def] using h
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin 3)) d ⊆ closedBall 0 3 :=
    closedBall_subset_closedBall hd3.le
  obtain ⟨h, hiso, hin, hout⟩ := exists_isIsotopicToIdIn_pieces
    Γ.isPositiveEmbedding_ball (g := fun _ => g) (fun _ => hg)
    (C := fun _ => closedBall 0 d) (fun _ => isCompact_closedBall _ _)
    (fun _ s q hq => radialSqueeze_eq_self hc0 hcd (le_of_lt (by simpa using hq)) _)
    (fun _ q => by simp [g, t, Real.smoothTransition.zero, radialSqueeze])
    (fun _ s => injective_radialSqueeze hc0 hcd (ht s).1 (ht s).2)
    (fun _ s q => injective_fderiv_radialSqueeze hc0 hcd (ht s).1 (ht s).2 q)
    (fun v v' hne => (Γ.disjoint_ball v v' hne).mono (image_mono hsub) (image_mono hsub))
    (U := Γ.region) fun v => by
      rintro _ ⟨q, hq, rfl⟩
      exact .inl (mem_iUnion.2 ⟨v, q, closedBall_subset_ball hd3 hq, rfl⟩)
  refine ⟨h, hiso, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_cases hslab : ∃ e, x ∈ Γ.tube e '' openSlab
  · obtain ⟨e, p, hp, rfl⟩ := hslab
    by_cases hb : ∃ v, Γ.tube e p ∈ Γ.ball v '' closedBall 0 d
    · obtain ⟨v, q, hq, hqx⟩ := hb
      rw [← hqx, hin v q hq]
      have hm : 0 < 1 - t 1 * evenCutoff c d ‖q‖ ∧ 1 - t 1 * evenCutoff c d ‖q‖ ≤ 1 := by
        have h := evenCutoff_mem c d ‖q‖
        constructor <;> nlinarith [ht 1]
      show Γ.ball v ((1 - t 1 * evenCutoff c d ‖q‖) • q) ∈ _
      rcases ball_smul_cases (mem_closedBall_zero_iff.1 (hsub hq)) hp hqx hm.1 hm.2 with
        ⟨θ, hA, hL, hZ⟩ | ⟨p', hp', he'⟩
      · refine .inl (mem_iUnion.2 ⟨v, _, mem_ball_zero_iff.2 ?_, rfl⟩)
        exact (norm_le_of_coord (θ := θ) (A := 2) (B := 1 / 4) (Z := 1 / 4) (r := 17 / 8)
          (by norm_num) hA (hL.le.trans Γ.width_le) (hZ.le.trans Γ.width_le)
          (by norm_num)).trans_lt (by norm_num)
      · exact .inr (mem_iUnion.2 ⟨e, p', hp', he'⟩)
    · rw [hout _ (not_exists.1 hb)]
      exact .inr (mem_iUnion.2 ⟨e, p, hp, rfl⟩)
  · obtain ⟨v, q, hq, rfl⟩ := hcC x hx (not_exists.1 hslab)
    rw [hin v q (closedBall_subset_closedBall hcd.le hq)]
    refine .inl (mem_iUnion.2 ⟨v, _, mem_ball_zero_iff.2 ?_, rfl⟩)
    have hqn := mem_closedBall_zero_iff.1 hq
    show ‖(1 - t 1 * evenCutoff c d ‖q‖) • q‖ < _
    rw [evenCutoff_of_abs_le hc0 hcd (by rwa [abs_norm])]
    norm_num [t, Real.smoothTransition.one, norm_smul]
    linarith

/-- An isotopy inside the core stretches the slabs over given middle levels, acting near a given
compact part of the core by the stretching functions. What lies away from the levels goes into
the balls of radius `12 / 5`. -/
theorem exists_stretch {t : Γ.Edge → ℝ} {δ : ℝ} (hδ : 0 < δ) (ht : ∀ e, |t e| + δ ≤ 1 / 2)
    {C : Set M} (hC : IsCompact C) (hCc : C ⊆ Γ.core) :
    ∃ h, ∃ g : Γ.Edge → ℝ → ℝ, IsIsotopicToIdIn (𝓡 3) Γ.core h ∧
      (∀ e, ContDiff ℝ ∞ (g e) ∧ (∀ r, 0 < deriv (g e) r) ∧ g e (t e) = 0 ∧
        g e (t e - δ) ≤ -(5 / 3) ∧ 5 / 3 ≤ g e (t e + δ) ∧ ∀ r, 7 / 4 ≤ |r| → g e r = r) ∧
      (∀ e, ∀ p ∈ openSlab, Γ.tube e p ∈ C →
        ∀ᶠ q in 𝓝 p, h (Γ.tube e q) = Γ.tube e !₂[g e (q 0), q 1, q 2]) ∧
      (∀ x, (∀ e, x ∉ Γ.tube e '' openSlab) → h x = x) ∧
      ∀ x ∈ C, (∀ e, ∀ p ∈ openSlab, x = Γ.tube e p → δ ≤ |p 0 - t e|) →
        ∃ v, h x ∈ Γ.ball v '' Metric.ball 0 (12 / 5) := by
  choose g hg hgd hgt hgfix hgl hgr using fun e =>
    exists_stretchFun (t := t e) (δ := δ) (by linarith [ht e]) hδ
  -- the slabs are used only up to a width less than one
  have hwidth : ∀ e, ∃ a, 0 ≤ a ∧ a < 1 ∧ ∀ p ∈ closedSlab, |p 0| ≤ 7 / 4 → Γ.tube e p ∈ C →
      |p 1| < a ∧ |p 2| < a := fun e => by
    set K : Set (EuclideanSpace ℝ (Fin 3)) :=
      insert 0 {p ∈ closedSlab | |p 0| ≤ 7 / 4 ∧ Γ.tube e p ∈ C}
    have hK : IsCompact K := by
      refine IsCompact.insert ((isCompact_closedBall 0 3).of_isClosed_subset ?_ fun p hp =>
        mem_closedBall_zero_iff.2 (norm_le_of_coord (θ := 0) (A := 2) (B := 1) (Z := 1)
          (by norm_num) (by simpa [axialCoord_apply] using hp.1.1)
          (by simpa [lateralCoord_apply] using hp.1.2.1) hp.1.2.2 (by norm_num))) _
      simp only [closedSlab, ofPred_and]
      exact ((isClosed_le (by fun_prop) continuous_const).inter
        ((isClosed_le (by fun_prop) continuous_const).inter
          (isClosed_le (by fun_prop) continuous_const))).inter
        ((isClosed_le (by fun_prop) continuous_const).inter
          (hC.isClosed.preimage (Γ.isPositiveEmbedding_tube e).1.continuous))
    obtain ⟨p₀, hp₀, hmax⟩ := hK.exists_isMaxOn (insert_nonempty _ _)
      (f := fun p : EuclideanSpace ℝ (Fin 3) => max |p 1| |p 2|) (by fun_prop)
    have hlt : max |p₀ 1| |p₀ 2| < 1 := by
      rcases hp₀ with rfl | ⟨hs, h0, hx⟩
      · simp
      · exact max_lt (Γ.mem_openSlab_of_mem_core hs h0 (hCc hx)).2.1
          (Γ.mem_openSlab_of_mem_core hs h0 (hCc hx)).2.2
    refine ⟨(max |p₀ 1| |p₀ 2| + 1) / 2, by linarith [le_max_left |p₀ 1| |p₀ 2|, abs_nonneg (p₀ 1)],
      by linarith, fun p hp h0 hx => ?_⟩
    have := hmax (Or.inr ⟨hp, h0, hx⟩ : p ∈ K)
    exact ⟨by linarith [(le_max_left |p 1| |p 2|).trans this],
      by linarith [(le_max_right |p 1| |p 2|).trans this]⟩
  choose a ha0 ha1 haC using hwidth
  set χ : Γ.Edge → EuclideanSpace ℝ (Fin 3) → ℝ := fun e p =>
    evenCutoff (a e) ((a e + 1) / 2) (p 1) * evenCutoff (a e) ((a e + 1) / 2) (p 2)
  have hab : ∀ e, a e < (a e + 1) / 2 := fun e => by linarith [ha1 e]
  have hχs : ∀ e, ContDiff ℝ ∞ (χ e) := fun e =>
    ((contDiff_evenCutoff _ _).comp (contDiff_piLp_apply (p := 2) (i := 1))).mul
      ((contDiff_evenCutoff _ _).comp (contDiff_piLp_apply (p := 2) (i := 2)))
  set G := fun e (s : ℝ) q => axialStretch (fun p => Real.smoothTransition s * χ e p) (g e) q
  have hχn : ∀ e s q (r : ℝ), Real.smoothTransition s * χ e (q + r • EuclideanSpace.single 0 1) =
      Real.smoothTransition s * χ e q := fun e s q r => by simp [χ]
  have hχb : ∀ e s q, 0 ≤ Real.smoothTransition s * χ e q ∧
      Real.smoothTransition s * χ e q ≤ 1 := fun e s q =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg s)
      (mul_nonneg (evenCutoff_mem _ _ _).1 (evenCutoff_mem _ _ _).1),
      mul_le_one₀ (Real.smoothTransition.le_one s)
        (mul_nonneg (evenCutoff_mem _ _ _).1 (evenCutoff_mem _ _ _).1)
        (mul_le_one₀ (evenCutoff_mem _ _ _).2 (evenCutoff_mem _ _ _).1 (evenCutoff_mem _ _ _).2)⟩
  have hG : ∀ e, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => G e p.1 p.2 := fun e => by
    have h0 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 0 :=
      (contDiff_piLp_apply (p := 2) (i := 0)).comp contDiff_snd
    exact contDiff_snd.add ((((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hχs e).comp contDiff_snd)).mul (((hg e).comp h0).sub h0)).smul contDiff_const)
  set K : Γ.Edge → Set (EuclideanSpace ℝ (Fin 3)) := fun e =>
    {p | |p 0| ≤ 7 / 4 ∧ |p 1| ≤ (a e + 1) / 2 ∧ |p 2| ≤ (a e + 1) / 2}
  have hKo : ∀ e, K e ⊆ openSlab := fun e p hp => ⟨hp.1.trans_lt (by norm_num),
    hp.2.1.trans_lt (by linarith [ha1 e]), hp.2.2.trans_lt (by linarith [ha1 e])⟩
  have hKs : ∀ e, K e ⊆ closedSlab := fun e p hp =>
    ⟨(hKo e hp).1.le, (hKo e hp).2.1.le, (hKo e hp).2.2.le⟩
  have hKc : ∀ e, IsCompact (K e) := fun e => by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3).of_isClosed_subset ?_
      fun p hp => mem_closedBall_zero_iff.2 (norm_le_of_coord (θ := 0) (A := 2) (B := 1) (Z := 1)
        (by norm_num) (by simpa [axialCoord_apply] using (hKs e hp).1)
        (by simpa [lateralCoord_apply] using (hKs e hp).2.1) (hKs e hp).2.2 (by norm_num))
    simp only [K, ofPred_and]
    exact (isClosed_le (by fun_prop) continuous_const).inter
      ((isClosed_le (by fun_prop) continuous_const).inter
        (isClosed_le (by fun_prop) continuous_const))
  have hGK : ∀ e s q, q ∉ K e → G e s q = q := fun e s q hq => by
    simp only [K, mem_ofPred_eq, not_and_or, not_le] at hq
    rcases hq with h | h | h
    · simp [G, axialStretch, hgfix e _ h.le]
    · simp [G, χ, axialStretch, evenCutoff_of_le_abs (ha0 e) (hab e) h.le]
    · simp [G, χ, axialStretch, evenCutoff_of_le_abs (ha0 e) (hab e) h.le]
  obtain ⟨h, hiso, hin, hout⟩ := exists_isIsotopicToIdIn_pieces
    Γ.isPositiveEmbedding_tube (g := G) hG (C := K) hKc hGK
    (fun e q => by simp [G, axialStretch, Real.smoothTransition.zero])
    (fun e s => injective_axialStretch (hχb e s) (hg e) (hgd e) (hχn e s))
    (fun e s q => injective_fderiv_axialStretch (hχb e s) (hg e) (hgd e) (hχn e s)
      (contDiff_const.mul (hχs e)) q)
    (fun e e' hne => (Γ.disjoint_tube e e' hne).mono (image_mono (hKs e)) (image_mono (hKs e')))
    (U := Γ.core) fun e => fun _ hx => .inr (mem_iUnion.2 ⟨e, image_mono (hKo e) hx⟩)
  have hform : ∀ e, ∀ q ∈ openSlab, (7 / 4 ≤ |q 0| ∨ |q 1| ≤ a e ∧ |q 2| ≤ a e) →
      h (Γ.tube e q) = Γ.tube e !₂[g e (q 0), q 1, q 2] := fun e q hq hcase => by
    by_cases hqK : q ∈ K e
    · rw [hin e q hqK]
      refine congrArg (Γ.tube e) (axialStretch_eq q ?_)
      rcases hcase with h0 | ⟨h1, h2⟩
      · exact .inr (hgfix e _ h0)
      · left
        simp [χ, Real.smoothTransition.one, evenCutoff_of_abs_le (ha0 e) (hab e) h1,
          evenCutoff_of_abs_le (ha0 e) (hab e) h2]
    · refine (hout _ fun e' ⟨p', hp', he⟩ => ?_).trans ?_
      · rcases hcase with h0 | ⟨h1, h2⟩
        · rw [hgfix e _ h0]
          congr 1
          ext k; fin_cases k <;> simp
        · simp only [K, mem_ofPred_eq, not_and_or, not_le] at hqK
          rcases hqK with h0 | h0 | h0
          · rw [hgfix e _ h0.le]
            congr 1
            ext k; fin_cases k <;> simp
          all_goals linarith [hab e]
      · obtain rfl : e' = e := by
          by_contra hne
          exact (Γ.disjoint_tube e' e hne).le_bot
            ⟨⟨p', hKs e' hp', he⟩, q, ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩, rfl⟩
        exact hqK ((Γ.isPositiveEmbedding_tube e').1.injective he ▸ hp')
  have hC' : ∀ e, ∀ p ∈ openSlab, Γ.tube e p ∈ C → 7 / 4 < |p 0| ∨ |p 1| < a e ∧ |p 2| < a e :=
    fun e p hp hx => (le_or_gt |p 0| (7 / 4)).symm.imp id fun h0 =>
      haC e p ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩ h0 hx
  refine ⟨h, g, hiso, fun e => ⟨hg e, hgd e, hgt e, hgl e, hgr e, hgfix e⟩,
    fun e p hp hx => ?_, fun x hx => hout x fun e ⟨p, hp, he⟩ => hx e ⟨p, hKo e hp, he⟩,
    fun x hx hfar => ?_⟩
  · have hc : ∀ k, Continuous fun q : EuclideanSpace ℝ (Fin 3) => |q k| := fun k => by fun_prop
    have hopen : ∀ᶠ q in 𝓝 p, q ∈ openSlab := by
      filter_upwards [(hc 0).continuousAt.eventually_mem (Iio_mem_nhds hp.1),
        (hc 1).continuousAt.eventually_mem (Iio_mem_nhds hp.2.1),
        (hc 2).continuousAt.eventually_mem (Iio_mem_nhds hp.2.2)] with q h0 h1 h2
      exact ⟨h0, h1, h2⟩
    rcases hC' e p hp hx with h0 | ⟨h1, h2⟩
    · filter_upwards [hopen, (hc 0).continuousAt.eventually_mem (Ioi_mem_nhds h0)] with q hq hq0
      exact hform e q hq (.inl (le_of_lt hq0))
    · filter_upwards [hopen, (hc 1).continuousAt.eventually_mem (Iio_mem_nhds h1),
        (hc 2).continuousAt.eventually_mem (Iio_mem_nhds h2)] with q hq hq1 hq2
      exact hform e q hq (.inr ⟨le_of_lt hq1, le_of_lt hq2⟩)
  by_cases hslab : ∃ e, x ∈ Γ.tube e '' openSlab
  · obtain ⟨e, p, hp, rfl⟩ := hslab
    rw [hform e p hp ((hC' e p hp hx).imp le_of_lt fun h => ⟨h.1.le, h.2.le⟩)]
    have hmono : StrictMono (g e) := strictMono_of_deriv_pos (hgd e)
    obtain ⟨hp0, hp1⟩ := abs_lt.1 hp.1
    have h2 : g e 2 = 2 := hgfix e 2 (by norm_num)
    have h2' : g e (-2) = -2 := hgfix e (-2) (by norm_num)
    refine Γ.exists_ball_of_far ⟨?_, by simpa using hp.2.1, by simpa using hp.2.2⟩ ?_
    · simpa [abs_lt] using And.intro (h2' ▸ hmono hp0) ((hmono hp1).trans_eq h2)
    · rw [le_abs]
      rcases le_abs.1 (hfar e p hp rfl) with h | h
      · left
        simpa using (hgr e).trans (hmono.monotone (show t e + δ ≤ p 0 by linarith))
      · right
        have := (hmono.monotone (show p 0 ≤ t e - δ by linarith)).trans (hgl e)
        simp
        linarith
  · rcases hCc hx with hball | hball
    · obtain ⟨v, q, hq, rfl⟩ := mem_iUnion.1 hball
      rw [hout _ fun e ⟨p, hp, he⟩ => hslab ⟨e, p, hKo e hp, he⟩]
      exact ⟨v, q, Metric.ball_subset_ball (by norm_num) hq, rfl⟩
    · exact absurd (mem_iUnion.1 hball) hslab

end GraphModel

end Canon.Skein
