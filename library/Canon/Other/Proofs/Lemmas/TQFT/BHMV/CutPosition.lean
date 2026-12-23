import Canon.Other.Proofs.Lemmas.Analysis.EmbeddingFamily
import Canon.Other.Proofs.Lemmas.Analysis.RegularLevelCount
import Canon.Other.Proofs.Lemmas.Skein.CurveVelocity
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LoopStacks
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SpaceJoin
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Links in general position to the cuts of the handlebodies

A link of the standard handlebodies is moved by an isotopy, without leaving the cuts that
it misses, to one that crosses a given cut transversally, and if it meets that cut in at most `n`
points then to one that crosses it transversally in at most `n` points: a point where it touches
is lifted off or made a crossing by a small shift along the first axis.

## Main results

* `Canon.BHMVPlanar.exists_moved`
* `Canon.BHMVPlanar.exists_transversal`
* `Canon.BHMVPlanar.exists_transversal_encard_le`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.BHMVPlanar

variable {genera : List ℕ}

/-- A hole of one of the standard handlebodies. -/
abbrev Hole (genera : List ℕ) : Type := (k : Fin genera.length) × Fin genera[k]

/-- The closed wall whose part inside the handlebodies is the cut through a hole. -/
def cutWall (q : Hole genera) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 = holeX q.1 q.2 ∧ 0 ≤ x 1 ∧ x 2 - 2 * (q.1 : ℝ) ∈ Icc (0 : ℝ) 1}

lemma isClosed_cutWall (q : Hole genera) : IsClosed (cutWall q) :=
  (isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const).inter
    ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)).inter
      (isClosed_Icc.preimage ((PiLp.continuous_apply 2 _ 2).sub continuous_const)))

lemma cutPlane_subset_cutWall (q : Hole genera) : cutPlane q.1 q.2 ⊆ cutWall q :=
  fun _ ⟨h0, h1, h2⟩ => ⟨h0, by linarith, Ioo_subset_Icc_self h2⟩

lemma mem_cutPlane_of_mem {q : Hole genera} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ standardHandlebodyUnion genera) (h : x ∈ cutWall q) : x ∈ cutPlane q.1 q.2 := by
  obtain ⟨h0, h1, h2⟩ := h
  obtain ⟨k', -, hb, hc⟩ := mem_standardHandlebodyUnion.1 hx
  have hk : k' = q.1 := by
    have e1 : ((k' : ℕ) : ℝ) < (q.1 : ℕ) + 1 := by linarith [hc.1, h2.2]
    have e2 : ((q.1 : ℕ) : ℝ) < (k' : ℕ) + 1 := by linarith [hc.2, h2.1]
    exact Fin.ext (by norm_cast at e1 e2; omega)
  subst hk
  refine ⟨h0, ?_, hc⟩
  have e : planeCoord x - 3 * (((q.2 : ℕ) : ℂ) + 1) = (x 1 : ℂ) * Complex.I := by
    rw [planeCoord_apply]
    apply Complex.ext <;> simp [h0, holeX]
  have hlt := hb q.2
  rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h1] at hlt
  exact hlt

/-- A link of space misses the cuts of some holes. -/
def MissesCuts (S : Finset (Hole genera)) (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    Prop :=
  ∀ q ∈ S, Disjoint K.image (cutPlane q.1 q.2)

/-- A link of space crosses the cut of a hole transversally. -/
def IsTransversalAt (q : Hole genera) (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ i t, K.curve i t ∈ cutPlane q.1 q.2 → deriv (fun u => K.curve i u 0) t ≠ 0

variable {S : Finset (Hole genera)}

/-- A link of the handlebodies keeps in them, and off the cuts that it misses, under small
displacements. -/
lemma exists_displacement_margin (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera))
    (hS : MissesCuts S (inSpace L)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ (inSpace L).image, ∀ y, dist y x ≤ δ →
      y ∈ standardHandlebodyUnion genera ∧ ∀ q ∈ S, y ∉ cutPlane q.1 q.2 := by
  have hW : IsOpen ((standardHandlebodyUnion genera : Set (EuclideanSpace ℝ (Fin 3))) \
      ⋃ q ∈ S, cutWall q) :=
    (standardHandlebodyUnion genera).isOpen.sdiff
      (isClosed_biUnion_finset fun q _ => isClosed_cutWall q)
  obtain ⟨δ, hδ, hsub⟩ := (FramedLink.isCompact_image (inSpace L)).exists_cthickening_subset_open
    hW fun x hx => ⟨image_inSpace_subset L hx, fun hmem => by
      obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hmem
      exact disjoint_left.1 (hS q hq) hx (mem_cutPlane_of_mem (image_inSpace_subset L hx) hxq)⟩
  refine ⟨δ, hδ, fun x hx y hy => ?_⟩
  obtain ⟨hyU, hyW⟩ := hsub (Metric.mem_cthickening_of_dist_le y x δ _ hx hy)
  exact ⟨hyU, fun q hq hmem => hyW (mem_iUnion₂.2 ⟨q, hq, cutPlane_subset_cutWall q hmem⟩)⟩

/-- A family of embeddings of space that keeps a link in the handlebodies moves it to an isotopic
link. -/
theorem exists_moved (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera))
    {g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hg : IsEmbeddingFamily g)
    (hgU : ∀ s, g s '' (inSpace L).image ⊆ standardHandlebodyUnion genera) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion genera),
      inSpace L' = (inSpace L).map (hg.contMDiff_family.comp
          (contMDiff_const.prodMk contMDiff_id)) (hg.injective 1) (hg.injective_mfderiv 1) ∧
        L.IsIsotopic L' := by
  obtain ⟨L', hL'⟩ := exists_inSpace_eq (genera := genera)
    (K := (inSpace L).map (hg.contMDiff_family.comp (contMDiff_const.prodMk contMDiff_id))
      (hg.injective 1) (hg.injective_mfderiv 1)) (by rw [FramedLink.image_map]; exact hgU 1)
  refine ⟨L', hL', ?_⟩
  rcases isEmpty_or_nonempty (standardHandlebodyUnion genera) with h | h
  · refine FramedLink.isIsotopic_of_support_eq ?_
    ext z
    exact isEmptyElim z.proj
  have hΦ := (inSpace L).isSmoothFamily_map hg.contMDiff_family hg.injective hg.injective_mfderiv
  have hsupp : ∀ s, (hΦ.member s).support =
      tangentMap (𝓡 3) (𝓡 3) (g s) '' (inSpace L).support := fun s => by
    simp only [FramedLink.support, FramedLink.IsSmoothFamily.member, image_iUnion, ← range_comp]
    rfl
  obtain ⟨Ψ, hΨ, hm⟩ := hΦ.exists_lift
    (j := (Subtype.val : standardHandlebodyUnion genera → EuclideanSpace ℝ (Fin 3)))
    contMDiff_subtype_val Subtype.val_injective
    (ManifoldOrientation.bijective_differential_val _) fun s => by
      rw [FramedLink.image, hsupp, image_image, Subtype.range_coe_subtype]
      rintro _ ⟨z, hz, rfl⟩
      exact hgU s ⟨z.proj, mem_image_of_mem _ hz, rfl⟩
  have hinj := injective_tangentMap Subtype.val_injective
    (isOrientationPreserving_standardHandlebodyOrientation genera).injective_mfderiv
  have e : ∀ (M : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) (s : ℝ),
      (inSpace M).support = tangentMap (𝓡 3) (𝓡 3) (g s) '' (inSpace L).support →
        M.IsIsotopic (hΨ.member s) := fun M s hM => by
    refine FramedLink.isIsotopic_of_support_eq (hinj.image_injective ?_)
    rw [hm, hsupp, ← hM, inSpace, FramedLink.support_map]
  exact .trans _ _ _ (e L 0 (by rw [hg.zero, tangentMap_id, image_id]))
    (.trans _ _ _ hΨ.isIsotopic (.symm _ _ (e L' 1 (by rw [hL', FramedLink.support_map]; rfl))))

/-- Every link is moved to one that crosses a given cut transversally. -/
theorem exists_transversal (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera))
    (q : Hole genera) (hS : MissesCuts S (inSpace L)) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion genera),
      L.IsIsotopic L' ∧
        MissesCuts S (inSpace L') ∧ IsTransversalAt q (inSpace L') := by
  obtain ⟨δ, hδ, hmar⟩ := exists_displacement_margin L hS
  set c := holeX q.1 q.2 with hcdef
  let f : Fin (inSpace L).numComponents → ℝ → ℝ := fun i t => (inSpace L).curve i t 0
  have hf : ∀ i, ContDiff ℝ ∞ (f i) := fun i => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
    ).contDiff.comp ((inSpace L).contMDiff_curve i).contDiff
  obtain ⟨a, ha, -, hreg, -⟩ := exists_regular_level_ncard_le
    (fun i => (hf i).of_le (by simp)) (show c - δ < c + δ by linarith)
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun s x =>
    x + (Real.smoothTransition s * (c - a)) • e₀
  have hg : IsEmbeddingFamily g := by
    refine ⟨contDiff_snd.add (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      contDiff_const).smul contDiff_const), fun s => add_left_injective _, fun s x => ?_, ?_⟩
    · rw [fderiv_add_const, fderiv_fun_id]; exact injective_id
    · funext x; simp [g, Real.smoothTransition.zero_of_nonpos le_rfl]
  have hd : ∀ s x, dist (g s x) x ≤ δ := fun s x => by
    have := Real.smoothTransition.nonneg s
    have := Real.smoothTransition.le_one s
    rw [dist_eq_norm, show g s x - x = (Real.smoothTransition s * (c - a)) • e₀ by simp [g],
      norm_smul, show ‖e₀‖ = 1 by simp [e₀], mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.smoothTransition.nonneg s)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one s)).trans
      (abs_le.2 ⟨by linarith [ha.2], by linarith [ha.1]⟩)
  obtain ⟨L', hL', hvec⟩ := exists_moved L hg fun s => by
    rintro _ ⟨x, hx, rfl⟩; exact (hmar x hx _ (hd s x)).1
  refine ⟨L', hvec, fun p hp => ?_, ?_⟩
  · rw [hL', FramedLink.image_map, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩
    exact (hmar x hx _ (hd 1 x)).2 p hp
  rw [hL']
  intro i t hmem
  have hcurve : ∀ u, ((inSpace L).map (hg.contMDiff_family.comp
      (contMDiff_const.prodMk contMDiff_id)) (hg.injective 1) (hg.injective_mfderiv 1)).curve i u
      0 = f i u + (c - a) := fun u => by
    show g 1 ((inSpace L).curve i u) 0 = _
    simp [g, f, e₀]
  rw [funext hcurve, deriv_add_const]
  have hper : Periodic (f i) 1 := fun u => by
    show (inSpace L).curve i (u + 1) 0 = _
    rw [(inSpace L).periodic_curve i u]
  have hperd : Periodic (deriv (f i)) 1 := fun u => by
    rw [← deriv_comp_add_const]
    exact congrFun (congrArg deriv (funext hper)) u
  rw [← hperd.sub_int_mul_eq ⌊t⌋, mul_one]
  rw [show t - (⌊t⌋ : ℝ) = Int.fract t from Int.self_sub_floor t]
  refine hreg i _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ ?_
  rw [show Int.fract t = t - ⌊t⌋ * 1 by rw [mul_one, Int.self_sub_floor], hper.sub_int_mul_eq]
  have := hmem.1
  rw [hcurve t] at this
  linarith

/-- A link that crosses a cut transversally meets it in finitely many points. -/
theorem finite_image_inter_cutPlane (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera))
    {q : Hole genera} (h : IsTransversalAt q (inSpace L)) :
    ((inSpace L).image ∩ cutPlane q.1 q.2).Finite := by
  set K := inSpace L
  have hfin : ∀ i, {t | t ∈ Icc (0 : ℝ) 1 ∧ K.curve i t ∈ cutPlane q.1 q.2}.Finite := by
    intro i
    have hc : Continuous (K.curve i) := (K.contMDiff_curve i).continuous
    have hcl : IsClosed {t | t ∈ Icc (0 : ℝ) 1 ∧ K.curve i t ∈ cutPlane q.1 q.2} := by
      convert isClosed_Icc.inter ((isClosed_cutWall q).preimage hc) using 1
      ext t
      exact and_congr_right fun _ => ⟨fun h => cutPlane_subset_cutWall q h,
        mem_cutPlane_of_mem (image_inSpace_subset L (K.proj_band_mem_image i t))⟩
    refine (isCompact_Icc.of_isClosed_subset hcl fun t ht => ht.1).finite
      (isDiscrete_iff_discreteTopology.2 (discreteTopology_subtype_iff.2 fun t ht => ?_))
    rw [inf_principal_eq_bot]
    have hd : HasDerivAt (fun u => K.curve i u 0) (deriv (fun u => K.curve i u 0) t) t :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp
        (K.contMDiff_curve i).contDiff).differentiable (by simp) t).hasDerivAt
    filter_upwards [hd.eventually_ne (h i t ht.2) (c := holeX q.1 q.2)] with u hu hmem
    exact hu hmem.2.1
  refine (finite_iUnion fun i => (hfin i).image (K.curve i)).subset ?_
  rintro x ⟨hx, hq⟩
  obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
  have e : K.curve i (Int.fract t) = K.curve i t := by
    rw [show Int.fract t = t - ⌊t⌋ * 1 by rw [mul_one, Int.self_sub_floor],
      (K.periodic_curve i).sub_int_mul_eq]
  exact mem_iUnion.2 ⟨i, Int.fract t, ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
    e ▸ hq⟩, e⟩

/-- The points of a cut at which a link touches it. -/
def touchSet (q : Hole genera) (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x ∈ cutPlane q.1 q.2 | ∃ i t, K.curve i t = x ∧ deriv (fun u => K.curve i u 0) t = 0}

lemma touchSet_subset (q : Hole genera) (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    touchSet q K ⊆ K.image ∩ cutPlane q.1 q.2 := by
  rintro _ ⟨hq, i, t, rfl, -⟩
  exact ⟨K.proj_band_mem_image i t, hq⟩

/-- A continuous function without zeros on an interval has one sign there. -/
lemma exists_sign_on {f : ℝ → ℝ} (hf : Continuous f) {I : Set ℝ} (hI : IsPreconnected I)
    (h0 : ∀ x ∈ I, f x ≠ 0) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ I, 0 < σ * f x := by
  by_cases hpos : ∀ x ∈ I, 0 < f x
  · exact ⟨1, .inl rfl, fun x hx => by rw [one_mul]; exact hpos x hx⟩
  push Not at hpos
  obtain ⟨y, hy, hfy⟩ := hpos
  refine ⟨-1, .inr rfl, fun x hx => ?_⟩
  rw [neg_one_mul, neg_pos]
  by_contra hfx
  obtain ⟨z, hz, hfz⟩ := hI.intermediate_value hy hx hf.continuousOn ⟨hfy, not_lt.1 hfx⟩
  exact h0 z hz hfz

/-- Small multiples of a smooth function of compact support along the first axis form families of
embeddings of space that move no point far. -/
lemma exists_shiftFamily {X : EuclideanSpace ℝ (Fin 3) → ℝ} (hX : ContDiff ℝ ∞ X)
    (hXc : HasCompactSupport X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ε : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)), 0 < ε ∧
      IsEmbeddingFamily g ∧ (∀ s x, dist (g s x) x ≤ δ) ∧
      ∀ x, g 1 x = x + (ε * X x) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  obtain ⟨C, hC⟩ := (hX.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hXc.fderiv ℝ)
  obtain ⟨B, hB⟩ := hX.continuous.bounded_above_of_compact_support hXc
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set ε := min (1 / (2 * (C + 1))) (δ / (B + 1))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεC : ε * C ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hC0).trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have hεB : ε * B ≤ δ := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hB0).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hτ : ∀ s, |Real.smoothTransition s * ε| ≤ ε := fun s => by
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg s), abs_of_pos hε]
    exact mul_le_of_le_one_left hε.le (Real.smoothTransition.le_one s)
  have hLip : ∀ x y, |X x - X y| ≤ C * ‖x - y‖ := fun x y =>
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hX.differentiable (by simp) z)
      (fun z _ => hC z) convex_univ (mem_univ y) (mem_univ x)
  refine ⟨ε, fun s x => x + (Real.smoothTransition s * ε * X x) • e₀, hε,
    ⟨contDiff_snd.add ((((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      contDiff_const).mul (hX.comp contDiff_snd)).smul contDiff_const), fun s x y hxy => ?_,
      fun s x => ?_, ?_⟩, fun s x => ?_,
    fun x => by simp [Real.smoothTransition.one_of_one_le le_rfl]⟩
  · have e : x - y = (Real.smoothTransition s * ε * (X y - X x)) • e₀ := by
      linear_combination (norm := module) hxy
    have hle : ‖x - y‖ ≤ ε * C * ‖x - y‖ := by
      conv_lhs => rw [e, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_mul]
      calc |Real.smoothTransition s * ε| * |X y - X x| ≤ ε * (C * ‖y - x‖) :=
            mul_le_mul (hτ s) (hLip y x) (abs_nonneg _) hε.le
        _ = _ := by rw [norm_sub_rev]; ring
    exact sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (x - y)]))
  · have hd : HasFDerivAt (fun x => x + (Real.smoothTransition s * ε * X x) • e₀)
        (ContinuousLinearMap.id ℝ _ +
          ((Real.smoothTransition s * ε) • fderiv ℝ X x).smulRight e₀) x :=
      (hasFDerivAt_id x).add
        (((hX.differentiable (by simp) x).hasFDerivAt.const_mul _).smul_const e₀)
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun w hw => norm_eq_zero.1 ?_
    have e : w = -((Real.smoothTransition s * ε * fderiv ℝ X x w) • e₀) :=
      eq_neg_of_add_eq_zero_left (by simpa using hw)
    have hle : ‖w‖ ≤ ε * C * ‖w‖ := by
      conv_lhs => rw [e, norm_neg, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_mul]
      calc |Real.smoothTransition s * ε| * |fderiv ℝ X x w| ≤ ε * (C * ‖w‖) :=
            mul_le_mul (hτ s) (((fderiv ℝ X x).le_opNorm w).trans
              (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))) (abs_nonneg _) hε.le
        _ = _ := by ring
    nlinarith [norm_nonneg w]
  · funext x; simp [Real.smoothTransition.zero_of_nonpos le_rfl]
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hτ s) (hB x) (abs_nonneg _) hε.le).trans hεB

/-- Beside an isolated touching point of a curve and a plane `x 0 = c` some smooth function has
the sign of `x 0 - c` along the curve, and at the point it is not zero or crosses zero. -/
lemma exists_height_sign {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Continuous γ) {t₀ c : ℝ}
    {v : EuclideanSpace ℝ (Fin 3)} (hv : HasDerivAt γ v t₀) (hv0 : v 0 = 0) (hvne : v ≠ 0)
    (hne : ∀ᶠ u in 𝓝[≠] t₀, γ u 0 ≠ c) :
    ∃ ℓ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ ℓ ∧
      (∀ᶠ u in 𝓝[≠] t₀, 0 < (γ u 0 - c) * ℓ (γ u)) ∧
      (ℓ (γ t₀) = 0 → ∃ d, d ≠ 0 ∧ HasDerivAt (fun u => ℓ (γ u)) d t₀) := by
  obtain ⟨m, hm⟩ : ∃ m : Fin 3, v m ≠ 0 := by
    by_contra! hall
    exact hvne (PiLp.ext hall)
  have hm0 : m ≠ 0 := fun h => hm (h ▸ hv0)
  have hvm : HasDerivAt (fun u => γ u m) (v m) t₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.comp_hasDerivAt t₀ hv
  have hmono : ∀ᶠ u in 𝓝[≠] t₀, 0 < v m * (γ u m - γ t₀ m) * (u - t₀) := by
    filter_upwards [(tendsto_const_nhds.mul (hasDerivAt_iff_tendsto_slope.1 hvm)).eventually
      (lt_mem_nhds (mul_self_pos.2 hm)), self_mem_nhdsWithin] with u hs hut
    rw [slope_def_field] at hs
    have hsub : u - t₀ ≠ 0 := sub_ne_zero.2 hut
    calc 0 < v m * ((γ u m - γ t₀ m) / (u - t₀)) * (u - t₀) ^ 2 := mul_pos hs (by positivity)
      _ = _ := by field_simp
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (hne.and hmono))
  have hf : Continuous fun u => γ u 0 - c :=
    ((PiLp.continuous_apply 2 _ 0).comp hγ).sub continuous_const
  obtain ⟨σ₁, hσ₁, hpos₁⟩ := exists_sign_on hf (isPreconnected_Ioo (a := t₀ - η) (b := t₀))
    fun u hu => sub_ne_zero.2 (hball
      (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩) hu.2.ne).1
  obtain ⟨σ₂, hσ₂, hpos₂⟩ := exists_sign_on hf (isPreconnected_Ioo (a := t₀) (b := t₀ + η))
    fun u hu => sub_ne_zero.2 (hball
      (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩) hu.1.ne').1
  have hnear : ∀ᶠ u in 𝓝[≠] t₀, |u - t₀| < η ∧ u ≠ t₀ :=
    (eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds t₀ hη)).and self_mem_nhdsWithin
  by_cases hσ : σ₁ = σ₂
  · refine ⟨fun _ => σ₂, contDiff_const, ?_, fun h => ?_⟩
    · filter_upwards [hnear] with u ⟨hu, hut⟩
      obtain ⟨h1, h2⟩ := abs_lt.1 hu
      rcases lt_or_gt_of_ne hut with hlt | hgt
      · have := hpos₁ u ⟨by linarith, hlt⟩
        rw [hσ] at this
        linarith
      · linarith [hpos₂ u ⟨hgt, by linarith⟩]
    · rcases hσ₂ with h' | h' <;> simp [h'] at h
  · refine ⟨fun x => σ₂ * v m * (x m - γ t₀ m), by fun_prop, ?_, fun _ =>
      ⟨σ₂ * v m * v m, ?_, (hvm.sub_const (γ t₀ m)).const_mul (σ₂ * v m)⟩⟩
    · filter_upwards [hnear, hmono] with u ⟨hu, hut⟩ hm'
      obtain ⟨h1, h2⟩ := abs_lt.1 hu
      rcases lt_or_gt_of_ne hut with hlt | hgt
      · have hs := hpos₁ u ⟨by linarith, hlt⟩
        have e : σ₁ = -σ₂ := by
          rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl <;> simp_all
        have hneg : v m * (γ u m - γ t₀ m) < 0 := by
          by_contra hle
          nlinarith
        rw [e] at hs
        nlinarith
      · have hs := hpos₂ u ⟨hgt, by linarith⟩
        have hp : 0 < v m * (γ u m - γ t₀ m) := by
          by_contra hle
          nlinarith
        nlinarith [mul_pos hs hp]
    · exact mul_ne_zero (mul_ne_zero (by rcases hσ₂ with h | h <;> simp [h]) hm) hm

/-- Some ball round a point of a link meets it only along a short arc through the point. -/
lemma exists_arc_ball {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (i : Fin K.numComponents) (t₀ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ r > (0 : ℝ), ∀ j u, dist (K.curve j u) (K.curve i t₀) < r →
      j = i ∧ ∃ n : ℤ, |u - n - t₀| < η := by
  let Rest : Set (EuclideanSpace ℝ (Fin 3)) :=
    K.curve i '' Icc (t₀ + η) (t₀ + 1 - η) ∪ ⋃ j ∈ {j | j ≠ i}, K.curve j '' Icc 0 1
  have hRest : IsClosed Rest :=
    ((isCompact_Icc.image (K.contMDiff_curve i).continuous).isClosed).union
      ((toFinite _).isClosed_biUnion fun j _ =>
        (isCompact_Icc.image (K.contMDiff_curve j).continuous).isClosed)
  have hpR : K.curve i t₀ ∉ Rest := by
    rintro (⟨u, hu, hup⟩ | hmem)
    · obtain ⟨-, n, hn⟩ := K.isFramedLinkBand.injective i i t₀ u hup.symm
      have h0 : (0 : ℝ) < (n : ℝ) := by linarith [hu.1]
      have h1 : (n : ℝ) < 1 := by linarith [hu.2]
      norm_cast at h0 h1
      omega
    · obtain ⟨j, hj, u, -, hup⟩ := mem_iUnion₂.1 hmem
      exact hj (K.isFramedLinkBand.injective j i u t₀ hup).1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hRest.isOpen_compl _ hpR
  refine ⟨r, hr, fun j u hu => ?_⟩
  have hout : K.curve j u ∉ Rest := hball (Metric.mem_ball.2 hu)
  obtain rfl : j = i := by
    by_contra hj
    refine hout (.inr (mem_iUnion₂.2 ⟨j, hj, Int.fract u,
      ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, ?_⟩))
    rw [show Int.fract u = u - ⌊u⌋ * 1 by rw [mul_one, Int.self_sub_floor],
      (K.periodic_curve j).sub_int_mul_eq]
  refine ⟨rfl, ?_⟩
  set n := ⌊u - t₀⌋
  by_contra! hall
  refine hout (.inl ⟨u - n, ⟨?_, ?_⟩, ?_⟩)
  · have := hall n
    rw [abs_of_nonneg (by linarith [Int.floor_le (u - t₀)] : (0 : ℝ) ≤ u - n - t₀)] at this
    linarith
  · have := hall (n + 1)
    push_cast at this
    rw [abs_of_nonpos (by linarith [Int.lt_floor_add_one (u - t₀)] :
      u - (n + 1) - t₀ ≤ (0 : ℝ))] at this
    linarith
  · rw [show u - (n : ℝ) = u - n * 1 by ring]
    exact (K.periodic_curve j).sub_int_mul_eq n

/-- Beside a point of a cut at which a link meets it in finitely many points, the link leaves the
plane of the cut. -/
lemma eventually_ne_holeX (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (q : Hole genera)
    (hfin : (K.image ∩ cutPlane q.1 q.2).Finite) (i : Fin K.numComponents) {t₀ : ℝ}
    (hq : K.curve i t₀ ∈ cutPlane q.1 q.2) :
    ∀ᶠ u in 𝓝[≠] t₀, K.curve i u 0 ≠ holeX q.1 q.2 := by
  have hnhd : ∀ᶠ x in 𝓝 (K.curve i t₀), 1 < x 1 ∧ x 2 - 2 * (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).inter
      (isOpen_Ioo.preimage ((PiLp.continuous_apply 2 _ 2).sub continuous_const))).mem_nhds
        ⟨hq.2.1, hq.2.2⟩
  have hnhd' : ∀ᶠ x in 𝓝 (K.curve i t₀),
      x ∉ (K.image ∩ cutPlane q.1 q.2) \ {K.curve i t₀} :=
    ((hfin.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl
  have hc : Continuous (K.curve i) := (K.contMDiff_curve i).continuous
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      ((hc.tendsto t₀).eventually (hnhd.and hnhd')),
    eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds t₀ one_pos),
    self_mem_nhdsWithin] with u ⟨⟨h1, h2⟩, h3⟩ hu hne h0
  refine h3 ⟨⟨K.proj_band_mem_image i u, h0, h1, h2⟩, fun h => hne ?_⟩
  obtain ⟨-, n, hn⟩ := K.isFramedLinkBand.injective i i t₀ u (Eq.symm h)
  have hlt : |(n : ℝ)| < 1 := by
    rw [show (n : ℝ) = u - t₀ by linarith]
    exact hu
  have : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  show u = t₀
  rw [hn, this, Int.cast_zero, add_zero]

/-- A point where a link touches a cut that it meets in finitely many points is lifted off or made
a crossing by a small shift. -/
theorem exists_touchSet_ssubset (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera))
    {q : Hole genera} (hS : MissesCuts S (inSpace L))
    (hfin : ((inSpace L).image ∩ cutPlane q.1 q.2).Finite) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ touchSet q (inSpace L)) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion genera),
      L.IsIsotopic L' ∧
        MissesCuts S (inSpace L') ∧
        (inSpace L').image ∩ cutPlane q.1 q.2 ⊆ (inSpace L).image ∩ cutPlane q.1 q.2 ∧
        touchSet q (inSpace L') ⊆ touchSet q (inSpace L) \ {p} := by
  obtain ⟨δ, hδ, hmar⟩ := exists_displacement_margin L hS
  set K := inSpace L
  obtain ⟨hpq, i, t₀, rfl, hd0⟩ := hp
  have hK : ∀ j, ContDiff ℝ ∞ (K.curve j) := fun j => (K.contMDiff_curve j).contDiff
  have hγd := ((hK i).differentiable (by simp) t₀).hasDerivAt
  obtain ⟨ℓ, hℓ, hev, hℓ0⟩ := exists_height_sign (hK i).continuous hγd
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t₀
      hγd).deriv.symm.trans hd0)
    (fun h0 => K.curveVelocity_ne_zero i t₀ ((curveVelocity_eq_deriv _ t₀).trans h0))
    (eventually_ne_holeX K q hfin i hpq)
  obtain ⟨η, hη, hkey⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
  obtain ⟨r, hr, harc⟩ := exists_arc_ball (K := K) i t₀ hη
  let b : ContDiffBump (K.curve i t₀) := ⟨r / 4, r / 2, by linarith, by linarith⟩
  obtain ⟨ε, g, hε, hg, hd, hg1⟩ := exists_shiftFamily (b.contDiff.mul hℓ)
    b.hasCompactSupport.mul_right hδ
  obtain ⟨L', hL', hvec⟩ := exists_moved L hg fun s => by
    rintro _ ⟨x, hx, rfl⟩; exact (hmar x hx _ (hd s x)).1
  have hg0 : ∀ x, g 1 x 0 = x 0 + ε * (b x * ℓ x) := fun x => by simp [hg1]
  have hfix : ∀ x, r / 2 ≤ dist x (K.curve i t₀) → g 1 x = x := fun x hx => by
    simp [hg1, b.zero_of_le_dist hx]
  -- a moved point in the cut is unmoved or is the new crossing
  have hpt : ∀ j u, g 1 (K.curve j u) ∈ cutPlane q.1 q.2 →
      g 1 (K.curve j u) = K.curve j u ∧ (deriv (fun w => g 1 (K.curve j w) 0) u = 0 →
        K.curve j u ≠ K.curve i t₀ ∧ deriv (fun w => K.curve j w 0) u = 0) := by
    intro j u hu
    by_cases hfar : r / 2 < dist (K.curve j u) (K.curve i t₀)
    · refine ⟨hfix _ hfar.le, fun h0 => ⟨fun h => ?_, ?_⟩⟩
      · rw [h, dist_self] at hfar; linarith
      · rw [← h0]
        refine (Filter.EventuallyEq.deriv_eq ?_).symm
        filter_upwards [((hK j).continuous.dist continuous_const).continuousAt.eventually
          (lt_mem_nhds hfar)] with w hw
        rw [hfix _ hw.le]
    obtain ⟨rfl, n, hn⟩ := harc j u (by linarith [not_lt.1 hfar])
    have hwu : K.curve j (u - n) = K.curve j u := by
      rw [show u - (n : ℝ) = u - n * 1 by ring]; exact (K.periodic_curve j).sub_int_mul_eq n
    have h0 : K.curve j (u - n) 0 - holeX q.1 q.2 +
        ε * (b (K.curve j (u - n)) * ℓ (K.curve j (u - n))) = 0 := by
      have := hu.1
      rw [hg0, ← hwu] at this
      linarith
    by_cases hwt : u - n = t₀
    swap
    · exfalso
      have hk := hkey hn hwt
      have hsq : 0 ≤ ε * b (K.curve j (u - n)) * (ℓ (K.curve j (u - n))) ^ 2 :=
        mul_nonneg (mul_nonneg hε.le b.nonneg) (sq_nonneg _)
      nlinarith [congrArg (· * ℓ (K.curve j (u - n))) h0]
    rw [hwt, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), hpq.1] at h0
    have hℓp : ℓ (K.curve j t₀) = 0 := by nlinarith
    have hup : K.curve j u = K.curve j t₀ := by rw [← hwu, hwt]
    refine ⟨by simp [hg1, hup, hℓp], fun hzero => absurd hzero ?_⟩
    -- the derivative at the crossing
    obtain ⟨d, hdne, hℓd⟩ := hℓ0 hℓp
    have hb : ∀ᶠ z in 𝓝 t₀, b (K.curve j z) = 1 :=
      ((hK j).continuous.tendsto t₀).eventually (b.eventuallyEq_one_of_mem_ball
        (Metric.mem_ball_self b.rIn_pos))
    have h1 : HasDerivAt (fun z => g 1 (K.curve j z) 0) (0 + ε * d) t₀ := by
      refine HasDerivAt.congr_of_eventuallyEq (f := fun z => K.curve j z 0 + ε * ℓ (K.curve j z))
        (HasDerivAt.add ?_ (hℓd.const_mul ε)) ?_
      · exact hd0 ▸ (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp
          (hK j)).differentiable (by simp) t₀).hasDerivAt
      · filter_upwards [hb] with z hz
        rw [hg0, hz, one_mul]
    have hper : (fun z => g 1 (K.curve j (z - (n : ℝ))) 0) = fun z => g 1 (K.curve j z) 0 :=
      funext fun z => by
        rw [show z - (n : ℝ) = z - n * 1 by ring, (K.periodic_curve j).sub_int_mul_eq]
    rw [← hper, deriv_comp_sub_const (f := fun z => g 1 (K.curve j z) 0), hwt, h1.deriv, zero_add]
    exact mul_ne_zero hε.ne' hdne
  refine ⟨L', hvec, fun q' hq' => ?_, ?_, ?_⟩
  · rw [hL', FramedLink.image_map, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩
    exact (hmar x hx _ (hd 1 x)).2 q' hq'
  · rw [hL', FramedLink.image_map]
    rintro _ ⟨⟨x, hx, rfl⟩, hmem⟩
    obtain ⟨j, u, rfl⟩ := FramedLink.mem_image.1 hx
    refine ⟨?_, hmem⟩
    show g 1 (K.curve j u) ∈ _
    rw [(hpt j u hmem).1]
    exact hx
  · rw [hL']
    rintro _ ⟨hmem, j, u, rfl, hd1⟩
    obtain ⟨he, himp⟩ := hpt j u hmem
    obtain ⟨hne', hde⟩ := himp hd1
    show g 1 (K.curve j u) ∈ _
    rw [he]
    exact ⟨⟨he ▸ hmem, j, u, rfl, hde⟩, hne'⟩

/-- A link that meets a cut in at most `n` points is moved to one that crosses it transversally
in at most `n` points. -/
theorem exists_transversal_encard_le (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera))
    (q : Hole genera) {n : ℕ} (hS : MissesCuts S (inSpace L))
    (hn : ((inSpace L).image ∩ cutPlane q.1 q.2).encard ≤ n) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion genera),
      L.IsIsotopic L' ∧
        MissesCuts S (inSpace L') ∧ IsTransversalAt q (inSpace L') ∧
        ((inSpace L').image ∩ cutPlane q.1 q.2).encard ≤ n := by
  induction hc : (touchSet q (inSpace L)).ncard using Nat.strong_induction_on generalizing L with
  | _ m ih =>
  have hfin : ((inSpace L).image ∩ cutPlane q.1 q.2).Finite := finite_of_encard_le_coe hn
  by_cases hne : (touchSet q (inSpace L)).Nonempty
  · obtain ⟨p, hp⟩ := hne
    obtain ⟨L₁, hv, hS₁, hsub, htouch⟩ := exists_touchSet_ssubset L hS hfin hp
    have ht := hfin.subset (touchSet_subset q (inSpace L))
    obtain ⟨L', h1, h2⟩ := ih _ ((ncard_le_ncard htouch (ht.subset sdiff_subset)).trans_lt
      (hc ▸ ncard_sdiff_singleton_lt_of_mem hp ht)) L₁ hS₁ ((encard_le_encard hsub).trans hn) rfl
    exact ⟨L', .trans _ _ _ hv h1, h2⟩
  · refine ⟨L, .refl _, hS, fun i t hmem hd => hne ⟨_, hmem, i, t, rfl, hd⟩, hn⟩

end Canon.BHMVPlanar
