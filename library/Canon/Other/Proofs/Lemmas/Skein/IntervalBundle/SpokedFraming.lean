import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SelfCrossing
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.CrossingChart
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.SpokedPieces
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.OpenPiece

/-!
# Turning the framing vertical at finitely many points

By an isotopy that keeps the curves of a link and changes framings only in a given open set the
framing becomes vertical near finitely many points of that set. A link that is radial near a
circle of a window thus gets spokes there.
-/

noncomputable section

open Set Filter Function Bundle Topology Module
open scoped Manifold ContDiff

namespace Canon.FibreWindow

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

/-- Near a point of a link over a window the framing becomes vertical by a change of framings in
a given neighbourhood of the point. -/
lemma exists_vertical_framing_near (hE' : finrank ℝ E' = 3) (W : FibreWindow I o p)
    {L : FramedLink J M} (him : ∀ i t, L.shadowVelocity I p i t ≠ 0) {y : M} (hy : y ∈ L.image)
    (hr : p y ∈ range W.base) {N : Set M} (hN : N ∈ 𝓝 y) :
    ∃ (Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle J M) (_ : FramedLink.IsSmoothFamily Φ),
      (∀ j q, (Φ j q).proj = L.curve j q.2) ∧ (∀ j t, Φ j (0, t) = L.band j t) ∧
      (∀ j q, L.curve j q.2 ∉ N → Φ j q = L.band j q.2) ∧
      ∀ᶠ x in 𝓝 y, ∀ j t, L.curve j t = x →
        Φ j (1, t) = tangentMap (𝓡 3) J W.space ⟨W.coord L j t, vertical⟩ := by
  obtain ⟨i, s, rfl⟩ := FramedLink.mem_image_iff.1 hy
  have hrs : W.space '' univ ∈ 𝓝 (L.curve i s) := by
    rw [image_univ]
    exact W.isPositiveEmbedding.1.isOpen_range.mem_nhds (W.range_space.symm.subset hr)
  have hev : ∀ᶠ u in 𝓝 s, L.curve i u ∈ N ∧ p (L.curve i u) ∈ range W.base := by
    have h : ∀ᶠ x in 𝓝 (L.curve i s), x ∈ N ∧ p x ∈ range W.base := by
      filter_upwards [hN, hrs] with x hx hxr
      exact ⟨hx, W.range_space.subset (image_univ.subset hxr)⟩
    exact (L.continuous_curve i).continuousAt.eventually h
  obtain ⟨η, hη, hsub⟩ := exists_periodicSquare_subset
    (Q := fun q : ℝ × ℝ => L.curve i q.2 ∈ N) (s₀ := 0) (t₀ := s) (fun q k h => by
      have : L.curve i (q.2 - k) = L.curve i q.2 := by
        simpa using (L.periodic_curve i).sub_int_mul_eq (x := q.2) k
      rwa [← this])
    ((continuous_snd.tendsto' ((0 : ℝ), s) s rfl).eventually (hev.mono fun u hu => hu.1))
  obtain ⟨Φ, hΦ, hproj, hzero, hout, r, hr0, hin⟩ := W.exists_vertical_framing L hE' i
    (hev.mono fun u hu => hu.2) (him i s) one_ne_zero hη
  refine ⟨Φ, hΦ, hproj, hzero, fun j q hq => hout j q ?_, ?_⟩
  · by_contra h
    obtain ⟨hj, hle⟩ := not_or.1 h
    rw [not_not] at hj
    subst hj
    exact hq (hsub (0, q.2) ⟨by simpa using hη.le, not_lt.1 hle⟩)
  · obtain ⟨S, hS, hsS, hnear⟩ :=
      L.exists_isClosed_remote i s (δ := r / Real.pi) (div_pos hr0 Real.pi_pos)
    filter_upwards [hS.isOpen_compl.mem_nhds hsS, hrs] with x hx hxr j t hjt
    subst hjt
    obtain ⟨rfl, k, hk⟩ := hnear j t hx
    rw [hin t ?_ (W.range_space.subset (image_univ.subset hxr)), one_smul]
    rw [show t - s = (t + k - s) + ((-k : ℤ) : ℝ) by push_cast; ring, abs_sin_pi_mul_add_int]
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_mul, abs_of_pos Real.pi_pos]
    calc Real.pi * |t + k - s| ≤ Real.pi * (r / Real.pi) := by gcongr
      _ = r := by field_simp

/-- The framing becomes vertical near finitely many points of a link over a window by a change
of framings in a given open set around them. -/
theorem exists_vertical_framings [RegularSpace M] (hE' : finrank ℝ E' = 3) (W : FibreWindow I o p)
    {L : FramedLink J M} (him : ∀ i t, L.shadowVelocity I p i t ≠ 0) {s : Set M} (hs : s.Finite)
    (hsL : ∀ y ∈ s, y ∈ L.image ∧ p y ∈ range W.base) {U : Set M} (hU : IsOpen U) (hsU : s ⊆ U) :
    ∃ (Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle J M) (_ : FramedLink.IsSmoothFamily Φ),
      (∀ j q, (Φ j q).proj = L.curve j q.2) ∧ (∀ j t, Φ j (0, t) = L.band j t) ∧
      (∀ j q, L.curve j q.2 ∉ U → Φ j q = L.band j q.2) ∧
      ∀ y ∈ s, ∀ᶠ x in 𝓝 y, ∀ j t, L.curve j t = x →
        Φ j (1, t) = tangentMap (𝓡 3) J W.space ⟨W.coord L j t, vertical⟩ := by
  induction s, hs using Set.Finite.induction_on generalizing U with
  | empty =>
    exact ⟨_, FramedLink.isSmoothFamily_const L, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
      fun y hy => hy.elim⟩
  | @insert y s hys hs ih =>
    obtain ⟨N, hN, hNc, hNU⟩ := exists_mem_nhds_isClosed_subset
      (inter_mem (hU.mem_nhds (hsU (mem_insert y s))) (hs.isClosed.isOpen_compl.mem_nhds hys))
    obtain ⟨N₁, hN₁, hN₁c, hN₁N⟩ := exists_mem_nhds_isClosed_subset
      (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hN))
    obtain ⟨Φ₁, hΦ₁, hc₁, hz₁, ho₁, hi₁⟩ := W.exists_vertical_framing_near hE' him
      (hsL y (mem_insert y s)).1 (hsL y (mem_insert y s)).2 hN₁
    obtain ⟨Φ₂, hΦ₂, hc₂, hz₂, ho₂, hi₂⟩ := ih (U := U \ N)
      (fun z hz => hsL z (mem_insert_of_mem y hz)) (hU.sdiff hNc)
      fun z hz => ⟨hsU (mem_insert_of_mem y hz), fun h => (hNU h).2 hz⟩
    have hout₂ : ∀ j t σ, L.curve j t ∈ N → Φ₂ j (σ, t) = L.band j t := fun j t σ h =>
      ho₂ j (σ, t) fun h' => h'.2 h
    obtain ⟨Ψ, hΨ, hproj, hΨ₁, hΨ₂⟩ := exists_combined_family hΦ₁ hΦ₂ hc₁ hc₂ fun j t => by
      by_cases h : L.curve j t ∈ N₁
      · exact .inr (((L.continuous_curve j).continuousAt.eventually_mem
          (isOpen_interior.mem_nhds (hN₁N h))).mono fun u hu σ =>
            hout₂ j u σ (interior_subset hu))
      · exact .inl (((L.continuous_curve j).continuousAt.eventually_mem
          (hN₁c.isOpen_compl.mem_nhds h)).mono fun u hu σ => ho₁ j (σ, u) hu)
    refine ⟨Ψ, hΨ, hproj, fun j t => ?_, fun j q hq => ?_, fun z hz => ?_⟩
    · by_cases h : L.curve j t ∈ N₁
      · rw [hΨ₁ j 0 t fun σ => hout₂ j t σ (interior_subset (hN₁N h)), hz₁]
      · rw [hΨ₂ j 0 t fun σ => ho₁ j (σ, t) h, hz₂]
    · have h₁ : L.curve j q.2 ∉ N₁ := fun h => hq (hNU (interior_subset (hN₁N h))).1
      rw [show q = (q.1, q.2) from rfl, hΨ₂ j q.1 q.2 fun σ => ho₁ j (σ, q.2) h₁]
      exact ho₂ j q fun h => hq h.1
    · rcases hz with rfl | hz
      · filter_upwards [hi₁, hN] with x hx hxN j t hjt
        rw [hΨ₁ j 1 t fun σ => hout₂ j t σ (hjt.symm ▸ hxN), hx j t hjt]
      · filter_upwards [hi₂ z hz, hN₁c.isOpen_compl.mem_nhds
          fun h => (hNU (interior_subset (hN₁N h))).2 hz] with x hx hxN j t hjt
        rw [hΨ₂ j 1 t fun σ => ho₁ j (σ, t) (hjt.symm ▸ hxN), hx j t hjt]

/-- A link that is radial near the unit circle of a window gets spokes there by an isotopy that
keeps its curves, and its framings over the disc of radius `exp (-c)`. -/
theorem exists_spoked_framing [T2Space F] (hE' : finrank ℝ E' = 3) (hp : Continuous p)
    {V : FibreWindow I o p} {L : FramedLink J M} (hL : L.IsRegularShadow I p) {c : ℝ}
    {Θ : Set (ℝ × ℝ)} (hc : 0 < c) (hΘ : Θ.Finite) (hunit : ∀ θ ∈ Θ, θ.1 ^ 2 + θ.2 ^ 2 = 1)
    (hrad : ∀ q ∈ shell c, (V.space q ∈ L.image ↔ ∃ θ ∈ Θ, ∃ τ, q = (spokePoint θ τ).proj)) :
    ∃ (c' : ℝ) (Ψ : Fin L.numComponents → ℝ × ℝ → TangentBundle J M)
      (hΨ : FramedLink.IsSmoothFamily Ψ), c' ≤ c ∧ (∀ i t, Ψ i (0, t) = L.band i t) ∧
      (∀ i q, (Ψ i q).proj = L.curve i q.2) ∧
      (∀ i q, L.curve i q.2 ∈ V.openTube (Real.exp (-c)) → Ψ i q = L.band i q.2) ∧
      V.HasSpokes c' Θ (hΨ.member 1) := by
  have : LocallyCompactSpace H' := J.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H' M
  have hinj := V.isPositiveEmbedding.1.injective
  set foot : ℝ × ℝ → ℝ → M := fun θ τ => V.space (spokePoint θ τ).proj
  have hshell : ∀ θ ∈ Θ, ∀ τ, (spokePoint θ τ).proj ∈ shell c ↔ |τ| < c := fun θ hθ τ => by
    simp only [shell, mem_ofPred_eq, axisDistSq_spokePoint (hunit θ hθ), Real.exp_lt_exp, abs_lt]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hfoot : ∀ θ ∈ Θ, foot θ 0 ∈ L.image ∧ p (foot θ 0) ∈ range V.base ∧
      foot θ 0 ∈ (V.tube (Real.exp (-c)))ᶜ := fun θ hθ => by
    refine ⟨(hrad _ ((hshell θ hθ 0).2 (by simpa using hc))).2 ⟨θ, hθ, 0, rfl⟩,
      ⟨_, (V.proj_space _).symm⟩, ?_⟩
    rintro ⟨q, hq, e⟩
    have h : axisDistSq (spokePoint θ 0).proj ≤ Real.exp (-c) ^ 2 := by
      rw [← hinj e]; exact hq
    rw [axisDistSq_spokePoint (hunit θ hθ), ← Real.exp_nat_mul, Real.exp_le_exp] at h
    push_cast at h
    linarith
  obtain ⟨Ψ, hΨ, hproj, hzero, hout, hin⟩ := V.exists_vertical_framings hE' hL.immersed
    (hΘ.image fun θ => foot θ 0)
    (forall_mem_image.2 fun θ hθ => ⟨(hfoot θ hθ).1, (hfoot θ hθ).2.1⟩)
    (V.isClosed_tube hp _).isOpen_compl (image_subset_iff.2 fun θ hθ => (hfoot θ hθ).2.2)
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), |τ| < c ∧ ∀ θ ∈ Θ, ∀ j t, L.curve j t = foot θ τ →
      Ψ j (1, t) = tangentMap (𝓡 3) J V.space ⟨V.coord L j t, vertical⟩ := by
    refine Eventually.and ?_ ((eventually_all_finite hΘ).2 fun θ hθ => ?_)
    · exact (continuous_abs.tendsto' (0 : ℝ) 0 abs_zero).eventually (Iio_mem_nhds hc)
    · have hcont : Continuous (foot θ) := by
        refine V.isPositiveEmbedding.1.continuous.comp ?_
        simp only [spokePoint]
        fun_prop
      exact (hcont.tendsto 0).eventually (hin _ (mem_image_of_mem _ hθ))
  obtain ⟨d, hd, hgood⟩ := Metric.eventually_nhds_iff.1 hev
  set c' := min c d
  have hc' : shell c' ⊆ shell c := fun q hq => by
    obtain ⟨h₁, h₂⟩ := hq
    exact ⟨lt_of_le_of_lt (Real.exp_le_exp.2 (by linarith [min_le_left c d])) h₁,
      h₂.trans_le (Real.exp_le_exp.2 (by linarith [min_le_left c d]))⟩
  refine ⟨c', Ψ, hΨ, min_le_left _ _, hzero, hproj,
    fun i q hq => hout i q fun h => h (V.openTube_subset_tube _ hq), lt_min hc hd, hunit,
    fun z hz => ?_⟩
  -- over the shell the framed points are vertical
  have key : ∀ θ ∈ Θ, ∀ τ, z.proj = (spokePoint θ τ).proj → ∀ j t,
      L.curve j t = V.space z.proj →
        Ψ j (1, t) = tangentMap (𝓡 3) J V.space (spokePoint θ τ) := fun θ hθ τ hzτ j t hjt => by
    rw [hzτ] at hz hjt
    simp only [shell, mem_ofPred_eq, axisDistSq_spokePoint (hunit θ hθ), Real.exp_lt_exp] at hz
    rw [(hgood (y := τ) ?_).2 θ hθ j t hjt]
    · have hco : V.coord L j t = (spokePoint θ τ).proj := by
        rw [coord, hjt, leftInverse_invFun hinj]
      exact congrArg _ (TotalSpace.ext hco HEq.rfl)
    · rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [min_le_right c d]
  constructor
  · intro h
    obtain ⟨j, t, e⟩ := mem_iUnion.1 h
    have hjt : L.curve j t = V.space z.proj := (hproj j (1, t)).symm.trans (congrArg _ e)
    obtain ⟨θ, hθ, τ, hzτ⟩ := (hrad _ (hc' hz)).1 (hjt ▸ L.proj_band_mem_image j t)
    exact ⟨θ, hθ, τ, injective_tangentMap hinj (fun q => (V.bijective_mfderiv_space q).1)
      (e.symm.trans (key θ hθ τ hzτ j t hjt))⟩
  · rintro ⟨θ, hθ, τ, rfl⟩
    obtain ⟨j, t, e⟩ := FramedLink.mem_image_iff.1 ((hrad _ (hc' hz)).2 ⟨θ, hθ, τ, rfl⟩)
    exact mem_iUnion.2 ⟨j, t, key θ hθ τ rfl j t e⟩

end Canon.FibreWindow

end
