/-
Tests for capping the boundary circles of a surface.
-/
import Canon.Lemmas.Links2.CappedSurface
import Canon.Published2.Surface.Capping
import Canon.Lemmas.Surface.TypeNormalForm
import Canon.Lemmas.Surface.PlanarSubset
import Canon.StableMappingClass.Stability
import Canon.Surface.Basic.Witnesses.TorusNotSphere

/-!
# Tests for capping

* Examples: the exterior region of the unit circle, capped to the plane; what is left of a surface
  when disjoint open discs are removed; every compact surface with `n` boundary circles, capped to
  the standard closed surface of its genus; the closed disc, whose capped surface is the sphere.
* What fails: a circle capped twice, a disc that wraps the hole twice, discs that accumulate, a map
  of the surface that is no embedding, the plane as the closed disc with discs glued to it.
* Values: the capped surface is determined by the surface and its circles, it is compact exactly
  when the surface is, and capping all circles keeps the genus.
* The capped circles are the part of the boundary that is lost.
* Links: the capped surface is the quotient `Published2.CappedSurface`, and a smooth capping of one
  circle is `StableMappingClass.IsGluingOn` for the disc.
-/

namespace Published2.Surface.CappingSanity

open Metric Set Topology

section Exterior

/-- Example.  The plane is the exterior region of the unit circle with a disc glued to it. -/
theorem isCapping_exterior :
    IsCapping (Subtype.val : {z : ℂ | 1 ≤ ‖z‖} → ℂ) fun _ : Unit => id := by
  refine ⟨(isClosed_le continuous_const continuous_norm).isClosedEmbedding_subtypeVal,
    fun _ => IsOpenEmbedding.id, fun i j hij => absurd (Subsingleton.elim i j) hij,
    locallyFinite_of_finite _, ?_⟩
  ext z
  simp

/-- Value.  The circle that is capped in this example is the unit circle. -/
theorem cappedCircle_exterior :
    Subtype.val '' cappedCircle (Subtype.val : {z : ℂ | 1 ≤ ‖z‖} → ℂ) (fun _ : Unit => id) () =
      sphere 0 1 := by
  ext z
  simpa [cappedCircle] using fun h => h.ge

/-- Non-example.  The circle cannot be capped twice. -/
theorem not_isCapping_twice :
    ¬ IsCapping (Subtype.val : {z : ℂ | 1 ≤ ‖z‖} → ℂ) fun _ : Bool => id := fun h =>
  disjoint_left.1 (h.disjoint Bool.false_ne_true) ⟨0, by simp, rfl⟩ ⟨0, by simp, rfl⟩

/-- Non-example.  The disc must not wrap the hole twice, as it does under `z ↦ z²`. -/
theorem not_isCapping_sq :
    ¬ IsCapping (Subtype.val : {z : ℂ | 1 ≤ ‖z‖} → ℂ) fun (_ : Unit) (z : ℂ) => z ^ 2 := fun h => by
  have := (h.isOpenEmbedding ()).injective (a₁ := 1) (a₂ := -1) (by norm_num)
  norm_num at this

/-- Non-example.  The surface must lie in the capped surface, unlike the universal cover of the
exterior region. -/
theorem not_isCapping_cover :
    ¬ IsCapping (fun p : {z : ℂ | 0 ≤ z.re} => Complex.exp p) fun _ : Unit => id := fun h => by
  have := h.isClosedEmbedding.injective (a₁ := ⟨0, by simp⟩)
    (a₂ := ⟨2 * Real.pi * Complex.I, by simp⟩) (by simp [Complex.exp_two_pi_mul_I])
  simpa using congrArg Subtype.val this

/-- Non-example.  The discs must not accumulate, as the discs with centres `2⁻ⁿ` and radii `2⁻ⁿ / 8`
do at the origin. -/
theorem not_isCapping_accumulating :
    ¬ IsCapping (Subtype.val : {z : ℂ | ∀ n : ℕ, 1 / 8 ≤ ‖2 ^ n * z - 1‖} → ℂ)
      fun (n : ℕ) (z : ℂ) => (1 + z / 8) / 2 ^ n := fun h => by
  obtain ⟨U, hU, hfin⟩ := h.locallyFinite 0
  have hlim : Filter.Tendsto (fun n : ℕ => (1 + 0 / 8 : ℂ) / 2 ^ n) Filter.atTop (𝓝 0) := by
    simpa using tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (2⁻¹ : ℂ)) (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim.eventually_mem hU)
  refine (Set.Ici_infinite N).mono (fun n hn => ?_) hfin
  exact ⟨_, ⟨0, by simp, rfl⟩, hN n hn⟩

end Exterior

/-- A self-map of the unit circle extends to the plane along the rays from the origin. -/
private theorem exists_radial (k : C(sphere (0 : ℂ) 1, sphere (0 : ℂ) 1)) :
    ∃ G : ℂ → ℂ, Continuous G ∧ ∀ (r : ℝ) (u : sphere (0 : ℂ) 1), 0 ≤ r → G (r * u) = r * k u := by
  classical
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  let dir : ℂ → sphere (0 : ℂ) 1 := fun z =>
    if h : z = 0 then ⟨1, h1⟩ else ⟨z / ‖z‖, by simp [h]⟩
  have hdir : ContinuousOn dir {0}ᶜ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : ({0}ᶜ : Set ℂ).domRestrict dir =
        fun z => ⟨z / ‖(z : ℂ)‖, by simp [show (z : ℂ) ≠ 0 from z.2]⟩ :=
      funext fun z => dif_neg z.2
    rw [this]
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.div (by fun_prop) fun z => by
      simpa using (show (z : ℂ) ≠ 0 from z.2)
  refine ⟨fun z => ‖z‖ * k (dir z), ?_, fun r u hr => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro z
    rcases eq_or_ne z 0 with rfl | hz
    · rw [ContinuousAt, norm_zero, Complex.ofReal_zero, zero_mul]
      refine squeeze_zero_norm (a := fun z : ℂ => ‖z‖) (fun z => ?_)
        (by simpa using (continuous_norm (E := ℂ)).tendsto 0)
      simp
    · have := (hdir z hz).continuousAt (isOpen_compl_singleton.mem_nhds hz)
      exact (by fun_prop : ContinuousAt (fun z : ℂ => (‖z‖ : ℂ)) z).mul
        (continuous_subtype_val.continuousAt.comp (k.continuous.continuousAt.comp this))
  · rcases hr.eq_or_lt with rfl | hr
    · simp
    · have hn : ‖(r : ℂ) * u‖ = r := by simp [abs_of_pos hr]
      have hu : (u : ℂ) ≠ 0 := fun h => by simpa [h] using mem_sphere_zero_iff_norm.1 u.2
      have hd : dir (r * u) = u := by
        have h0 : (r : ℂ) * u ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') hu
        simp only [dir, dif_neg h0]
        refine Subtype.ext ?_
        change (r : ℂ) * u / ((‖(r : ℂ) * u‖ : ℝ) : ℂ) = u
        rw [hn, mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne')]
      show ((‖(r : ℂ) * u‖ : ℝ) : ℂ) * k (dir (r * u)) = _
      rw [hn, hd]

section Uniqueness

variable {ι S Y S' Y' : Type*} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace S']
  [TopologicalSpace Y'] {e : S → Y} {D : ι → ℂ → Y} {e' : S' → Y'} {D' : ι → ℂ → Y'}

/-- The points of the surface on a closed disc are those of its boundary circle. -/
theorem mem_sphere_of_mem_range (h : IsCapping e D) {i : ι} {z : ℂ} (hz : z ∈ closedBall 0 1)
    (hr : D i z ∈ range e) : z ∈ sphere 0 1 := by
  refine mem_sphere.2 (le_antisymm hz (le_of_not_gt fun hlt => ?_))
  rw [h.range_eq] at hr
  exact hr (mem_iUnion.2 ⟨i, z, hlt, rfl⟩)

/-- The boundary circle of each disc lies on the surface. -/
theorem mem_range_of_mem_sphere (h : IsCapping e D) {i : ι} {z : ℂ} (hz : z ∈ sphere 0 1) :
    D i z ∈ range e := by
  rw [h.range_eq, mem_compl_iff, mem_iUnion]
  rintro ⟨j, w, hw, hwz⟩
  rcases eq_or_ne i j with rfl | hij
  · rw [(h.isOpenEmbedding i).injective hwz] at hw
    exact (mem_ball.1 hw).ne (mem_sphere.1 hz)
  · exact disjoint_left.1 (h.disjoint hij) ⟨z, sphere_subset_closedBall hz, rfl⟩
      ⟨w, ball_subset_closedBall hw, hwz⟩

/-- A continuous map of the surfaces that respects the capped circles extends to the capped
surfaces, radially on the discs. -/
theorem exists_extension [T2Space Y] (h : IsCapping e D) (h' : IsCapping e' D')
    (f : C(S, S')) (hf : ∀ i, MapsTo f (cappedCircle e D i) (cappedCircle e' D' i)) :
    ∃ F : C(Y, Y'), (∀ x, F (e x) = e' (f x)) ∧
      ∀ i x (r : ℝ) (u v : ℂ), 0 ≤ r → r ≤ 1 → ‖u‖ = 1 → ‖v‖ = 1 → e x = D i u →
        e' (f x) = D' i v → F (D i (r * u)) = D' i (r * v) := by
  classical
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have he := h.isClosedEmbedding
  -- the circles, read on the surface and then on the other discs
  choose g hg using fun (i : ι) (u : sphere (0 : ℂ) 1) => mem_range_of_mem_sphere h (i := i) u.2
  have hgc : ∀ i, Continuous (g i) := fun i => he.isInducing.continuous_iff.2 <| by
    rw [show e ∘ g i = fun u : sphere (0 : ℂ) 1 => D i u from funext (hg i)]
    exact (h.isOpenEmbedding i).continuous.comp continuous_subtype_val
  have hk : ∀ (i : ι) (u : sphere (0 : ℂ) 1), ∃ v : sphere (0 : ℂ) 1, D' i v = e' (f (g i u)) :=
    fun i u => by
      obtain ⟨v, hv, hvu⟩ := hf i (show g i u ∈ cappedCircle e D i from ⟨u, u.2, (hg i u).symm⟩)
      exact ⟨⟨v, hv⟩, hvu⟩
  choose k hk using hk
  have hkc : ∀ i, Continuous (k i) := fun i =>
    ((h'.isOpenEmbedding i).isInducing.comp IsInducing.subtypeVal).continuous_iff.2 <| by
      rw [show (D' i ∘ Subtype.val) ∘ k i = fun u => e' (f (g i u)) from funext (hk i)]
      exact h'.isClosedEmbedding.continuous.comp (f.continuous.comp (hgc i))
  choose G hG hGr using fun i => exists_radial ⟨k i, hkc i⟩
  -- the capped surface is glued from the surface and the discs
  have hq2 : Continuous fun p : ι × closedBall (0 : ℂ) 1 => D p.1 p.2 :=
    continuous_prod_of_discrete_left.2 fun i =>
      (h.isOpenEmbedding i).continuous.comp continuous_subtype_val
  have hq2' : IsClosedMap fun p : ι × closedBall (0 : ℂ) 1 => D p.1 p.2 := fun K hK => by
    have hKi : ∀ i, IsClosed (Prod.mk i ⁻¹' K) := fun i => hK.preimage (by fun_prop)
    have himg : (fun p : ι × closedBall (0 : ℂ) 1 => D p.1 p.2) '' K =
        ⋃ i, (fun z : closedBall (0 : ℂ) 1 => D i z) '' (Prod.mk i ⁻¹' K) := by
      ext y
      simp only [mem_image, Prod.exists, mem_iUnion, mem_preimage]
    rw [himg]
    refine (h.locallyFinite.subset ?_).isClosed_iUnion fun i =>
      ((hKi i).isCompact.image ((h.isOpenEmbedding i).continuous.comp
        continuous_subtype_val)).isClosed
    rintro i _ ⟨z, -, rfl⟩
    exact ⟨z, z.2, rfl⟩
  let q : C(S ⊕ (ι × closedBall (0 : ℂ) 1), Y) := ⟨Sum.elim e _, he.continuous.sumElim hq2⟩
  have hq : IsQuotientMap q := by
    refine IsClosedMap.isQuotientMap ?_ q.continuous fun y => ?_
    · exact he.isClosedMap.sumElim hq2'
    · by_cases hy : y ∈ range e
      · obtain ⟨x, rfl⟩ := hy
        exact ⟨Sum.inl x, rfl⟩
      · rw [h.range_eq, notMem_compl_iff, mem_iUnion] at hy
        obtain ⟨i, z, hz, rfl⟩ := hy
        exact ⟨Sum.inr (i, ⟨z, ball_subset_closedBall hz⟩), rfl⟩
  let φ : C(S ⊕ (ι × closedBall (0 : ℂ) 1), Y') :=
    ⟨Sum.elim (e' ∘ f) fun p => D' p.1 (G p.1 p.2),
      (h'.isClosedEmbedding.continuous.comp f.continuous).sumElim <|
        continuous_prod_of_discrete_left.2 fun i =>
          (h'.isOpenEmbedding i).continuous.comp ((hG i).comp continuous_subtype_val)⟩
  -- on the circles the two prescriptions agree
  have hGk : ∀ (i : ι) (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1), G i z = k i ⟨z, hz⟩ := fun i z hz => by
    simpa using hGr i 1 ⟨z, hz⟩ zero_le_one
  have hcross : ∀ x (p : ι × closedBall (0 : ℂ) 1), e x = D p.1 p.2 →
      e' (f x) = D' p.1 (G p.1 p.2) := fun x p hxp => by
    have hz := mem_sphere_of_mem_range h p.2.2 ⟨x, hxp⟩
    rw [hGk p.1 _ hz, hk]
    exact congrArg (fun x => e' (f x)) (he.injective (hxp.trans (hg p.1 ⟨_, hz⟩).symm))
  have hφ : Function.FactorsThrough φ q := by
    rintro (x | p) (x' | p') hxx'
    · exact congrArg (fun x => e' (f x)) (he.injective hxx')
    · exact hcross x p' hxx'
    · exact (hcross x' p hxx'.symm).symm
    · obtain ⟨i, z⟩ := p
      obtain ⟨j, w⟩ := p'
      rcases eq_or_ne i j with rfl | hij
      · exact congrArg (fun z => φ (Sum.inr (i, z)))
          (Subtype.ext ((h.isOpenEmbedding i).injective hxx'))
      · exact absurd ⟨w, w.2, hxx'.symm⟩
          (disjoint_left.1 (h.disjoint hij) ⟨z, z.2, rfl⟩)
  refine ⟨hq.lift φ hφ, fun x => ContinuousMap.congr_fun (hq.lift_comp φ hφ) (Sum.inl x), ?_⟩
  intro i x r u v hr0 hr1 hu hv hxu hxv
  have hru : (r * u : ℂ) ∈ closedBall (0 : ℂ) 1 := by simpa [hu, abs_of_nonneg hr0] using hr1
  have h1 := ContinuousMap.congr_fun (hq.lift_comp φ hφ) (Sum.inr (i, ⟨r * u, hru⟩))
  refine h1.trans ?_
  change D' i (G i (r * u)) = _
  have hu' : u ∈ sphere (0 : ℂ) 1 := by simpa using hu
  rw [hGr i r ⟨u, hu'⟩ hr0]
  congr 2
  refine (h'.isOpenEmbedding i).injective ?_
  change D' i (k i ⟨u, hu'⟩) = _
  rw [hk, ← hxv]
  exact congrArg (fun x => e' (f x)) (he.injective ((hg i ⟨u, hu'⟩).trans hxu.symm))

omit [TopologicalSpace S'] [TopologicalSpace Y'] in
/-- Extensions of inverse maps are inverse to each other. -/
private theorem leftInverse_of_radial (h : IsCapping e D) {f : S → S'} {g : S' → S} {F : Y → Y'}
    {F' : Y' → Y} (hgf : Function.LeftInverse g f)
    (hf : ∀ i, MapsTo f (cappedCircle e D i) (cappedCircle e' D' i))
    (hF : ∀ x, F (e x) = e' (f x)) (hF' : ∀ x, F' (e' x) = e (g x))
    (hFr : ∀ i x (r : ℝ) (u v : ℂ), 0 ≤ r → r ≤ 1 → ‖u‖ = 1 → ‖v‖ = 1 → e x = D i u →
      e' (f x) = D' i v → F (D i (r * u)) = D' i (r * v))
    (hFr' : ∀ i x (r : ℝ) (u v : ℂ), 0 ≤ r → r ≤ 1 → ‖u‖ = 1 → ‖v‖ = 1 → e' x = D' i u →
      e (g x) = D i v → F' (D' i (r * u)) = D i (r * v)) : Function.LeftInverse F' F := by
  intro y
  by_cases hy : y ∈ range e
  · obtain ⟨x, rfl⟩ := hy
    rw [hF, hF', hgf]
  · rw [h.range_eq, notMem_compl_iff, mem_iUnion] at hy
    obtain ⟨i, z, hz, rfl⟩ := hy
    obtain ⟨u, hu, hzu⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ (‖z‖ : ℂ) * u = z := by
      rcases eq_or_ne z 0 with rfl | h0
      · exact ⟨1, by simp, by simp⟩
      · exact ⟨z / ‖z‖, by simp [h0], mul_div_cancel₀ _ (by simpa using h0)⟩
    obtain ⟨x, hx⟩ := mem_range_of_mem_sphere h (i := i) (z := u) (by simpa using hu)
    obtain ⟨v, hv, hvx⟩ := hf i (show x ∈ cappedCircle e D i from ⟨u, by simpa using hu, hx.symm⟩)
    have hr : ‖z‖ ≤ 1 := (mem_ball_zero_iff.1 hz).le
    have hv1 : ‖v‖ = 1 := by simpa using hv
    rw [← hzu, hFr i x ‖z‖ u v (norm_nonneg z) hr hu hv1 hx hvx.symm]
    exact hFr' i (f x) ‖z‖ v u (norm_nonneg z) hr hv1 hu hvx.symm (by rw [hgf, hx])

/-- **The capped surface is determined by the surface**: a homeomorphism of the surfaces that
respects the capped circles extends to a homeomorphism of the capped surfaces. -/
theorem exists_homeomorph [T2Space Y] [T2Space Y'] (h : IsCapping e D)
    (h' : IsCapping e' D') (f : S ≃ₜ S')
    (hf : ∀ i, f '' cappedCircle e D i = cappedCircle e' D' i) :
    ∃ F : Y ≃ₜ Y', ∀ x, F (e x) = e' (f x) := by
  have hf1 : ∀ i, MapsTo f (cappedCircle e D i) (cappedCircle e' D' i) := fun i =>
    mapsTo_iff_image_subset.2 (hf i).subset
  have hf2 : ∀ i, MapsTo f.symm (cappedCircle e' D' i) (cappedCircle e D i) := fun i x hx => by
    rw [← hf i] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rwa [f.symm_apply_apply]
  obtain ⟨F, hF, hFr⟩ := exists_extension h h' f hf1
  obtain ⟨F', hF', hFr'⟩ := exists_extension h' h f.symm hf2
  exact ⟨{
    toFun := F
    invFun := F'
    left_inv := leftInverse_of_radial h f.symm_apply_apply hf1 hF hF' hFr hFr'
    right_inv := leftInverse_of_radial h' f.apply_symm_apply hf2 hF' hF hFr' hFr
    continuous_toFun := F.continuous
    continuous_invFun := F'.continuous }, hF⟩

/-- Link.  The capped surface is the quotient `CappedSurface` made of the surface and the discs. -/
theorem exists_homeomorph_cappedSurface [Finite ι] [T2Space Y] (h : IsCapping e D)
    (ψ : ι → C(Circle, S)) (hψ : ∀ i z, e (ψ i z) = D i z) :
    ∃ F : CappedSurface ψ ≃ₜ Y, ∀ x, F (CappedSurface.inclusion ψ x) = e x := by
  have hr : ∀ y, y ∈ range e ↔ y ∉ ⋃ i, D i '' ball 0 1 := fun y => by
    rw [h.range_eq, mem_compl_iff]
  obtain ⟨F, hF, -⟩ := CappedSurface.exists_homeomorph (ψ := ψ) h.isClosedEmbedding
    (fun i => ⟨fun z => D i z, (h.isOpenEmbedding i).continuous.comp continuous_subtype_val⟩)
    (fun i z => (hψ i z).symm)
    (fun i j z w _ hzw => by
      by_cases hij : i = j
      · subst hij
        exact ⟨rfl, Subtype.ext ((h.isOpenEmbedding i).injective hzw)⟩
      · exact (disjoint_left.1 (h.disjoint hij) ⟨_, z.2, rfl⟩ ⟨_, w.2, hzw.symm⟩).elim)
    (fun i z hz hy => (hr _).1 hy (mem_iUnion.2 ⟨i, z, mem_ball_zero_iff.2 hz, rfl⟩))
    (fun y => by
      by_cases hy : y ∈ ⋃ i, D i '' ball 0 1
      · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hy
        exact .inr ⟨i, ⟨z, ball_subset_closedBall hz⟩, rfl⟩
      · exact .inl ((hr y).2 hy))
  exact ⟨F, hF⟩

end Uniqueness

section Complement

variable {ι S M : Type*} [TopologicalSpace S] [TopologicalSpace M] {D : ι → ℂ → M}

/-- What is left of a space when disjoint open discs are removed is capped by these discs. -/
theorem isCapping_compl [Finite ι] (hD : ∀ i, IsOpenEmbedding (D i))
    (hd : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    {A : Set M} (hA : A = (⋃ i, D i '' ball 0 1)ᶜ) (Φ : S ≃ₜ A) :
    IsCapping (fun x => (Φ x : M)) D := by
  refine ⟨IsClosedEmbedding.comp (IsClosed.isClosedEmbedding_subtypeVal ?_) Φ.isClosedEmbedding,
    hD, hd, locallyFinite_of_finite _, ?_⟩
  · rw [hA, isClosed_compl_iff]
    exact isOpen_iUnion fun j => (hD j).isOpenMap _ isOpen_ball
  · rw [← hA]
    exact (Φ.surjective.range_comp Subtype.val).trans Subtype.range_coe

end Complement

section Boundary

open _root_.Surface

variable {ι S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] {e : S → Y} {D : ι → ℂ → Y}

/-- The capped circles are made of boundary points of the surface. -/
theorem not_isPlanarAt_of_mem (h : IsCapping e D) {i : ι} {x : S} (hx : x ∈ cappedCircle e D i) :
    ¬ IsPlanarAt x := by
  obtain ⟨z, hz, hzx⟩ := hx
  rw [← isPlanarAt_homeomorph_iff h.isClosedEmbedding.isEmbedding.toHomeomorph (x := x)]
  refine not_isPlanarAt_of_mem_closure_compl (mem_range_self x)
    (hzx ▸ (isPlanarAt_complex z).map (h.isOpenEmbedding i)) ?_
  rw [h.range_eq, compl_compl, ← hzx]
  refine closure_mono (subset_iUnion _ i) (image_closure_subset_closure_image
    (h.isOpenEmbedding i).continuous (mem_image_of_mem _ ?_))
  rw [closure_ball _ one_ne_zero]
  exact sphere_subset_closedBall hz

/-- A point of the surface outside the capped circles is an interior point of it in `Y`. -/
private theorem apply_mem_interior [T2Space Y] (h : IsCapping e D) {x : S}
    (hx : ∀ i, x ∉ cappedCircle e D i) : e x ∈ interior (range e) := by
  refine interior_maximal (t := (⋃ i, D i '' closedBall 0 1)ᶜ) ?_ ?_ ?_
  · rw [h.range_eq]
    exact compl_subset_compl.2 (iUnion_mono fun i => image_mono ball_subset_closedBall)
  · exact (h.locallyFinite.isClosed_iUnion fun i =>
      ((isCompact_closedBall 0 1).image (h.isOpenEmbedding i).continuous).isClosed).isOpen_compl
  · rw [mem_compl_iff, mem_iUnion]
    rintro ⟨i, z, hz, hzx⟩
    exact hx i ⟨z, mem_sphere_of_mem_range h hz ⟨x, hzx.symm⟩, hzx⟩

/-- The capped circles are what the boundary loses: their points are the boundary points of `S`
that are no boundary points of the capped surface. -/
theorem mem_iUnion_cappedCircle_iff [T2Space Y] (h : IsCapping e D) (x : S) :
    x ∈ ⋃ i, cappedCircle e D i ↔ ¬ IsPlanarAt x ∧ IsPlanarAt (e x) := by
  constructor
  · intro hx
    obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.1 hx
    exact ⟨not_isPlanarAt_of_mem h ⟨z, hz, hzx⟩,
      hzx ▸ (isPlanarAt_complex z).map (h.isOpenEmbedding i)⟩
  · rintro ⟨hx, hex⟩
    by_contra hc
    rw [mem_iUnion, not_exists] at hc
    exact hx ((isPlanarAt_homeomorph_iff h.isClosedEmbedding.isEmbedding.toHomeomorph).1
      (IsPlanarAt.of_mem_interior (apply_mem_interior h hc) hex))

end Boundary

section Compact

variable {ι S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] {e : S → Y} {D : ι → ℂ → Y}

/-- The capped surface is compact exactly when the surface is. -/
theorem compactSpace_iff [Finite ι] (h : IsCapping e D) : CompactSpace Y ↔ CompactSpace S := by
  refine ⟨fun _ => h.isClosedEmbedding.compactSpace, fun _ => ?_⟩
  refine isCompact_univ_iff.1 (((isCompact_range h.isClosedEmbedding.continuous).union
    (isCompact_iUnion fun i => (isCompact_closedBall 0 1).image
      (h.isOpenEmbedding i).continuous)).of_isClosed_subset isClosed_univ fun y _ => ?_)
  by_cases hy : y ∈ range e
  · exact Or.inl hy
  · rw [h.range_eq, notMem_compl_iff] at hy
    exact Or.inr (iUnion_mono (fun i => image_mono ball_subset_closedBall) hy)

/-- Non-example.  The plane is not the closed disc with discs glued to its circle. -/
theorem not_isCapping_closedBall [Finite ι] (D : ι → ℂ → ℂ) :
    ¬ IsCapping (Subtype.val : closedBall (0 : ℂ) 1 → ℂ) D := fun h =>
  not_compactSpace_iff.2 inferInstance
    ((compactSpace_iff h).2 (isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)))

end Compact

section Types

open _root_.Surface

/-- The Euclidean plane is the complex plane. -/
private noncomputable def plane : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

private theorem plane_circlePlane (z : Circle) : plane (circlePlane z) = z := by
  rw [plane, LinearIsometryEquiv.symm_apply_eq]
  ext i
  fin_cases i <;> simp [circlePlane]

private theorem image_plane {Y : Type*} (f : ℂ → Y) (r : ℝ) :
    (f ∘ plane) '' ball 0 r = f '' ball 0 r ∧ (f ∘ plane) '' closedBall 0 r = f '' closedBall 0 r ∧
      (f ∘ plane) '' sphere 0 r = f '' sphere 0 r := by
  simp [image_comp, plane]

variable {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] {e : S → Y} {n : ℕ}
  {D : Fin n → ℂ → Y}

/-- Every compact surface with `n` boundary circles is capped by `n` discs to the standard closed
surface of the same genus. -/
theorem exists_isCapping {g : ℕ} (hS : IsOfType S g n 0) :
    ∃ (e : S → standard g) (D : Fin n → ℂ → standard g), IsCapping e D := by
  obtain ⟨D, P, hD, hd, -, hP, ⟨Φ⟩⟩ := hS
  obtain rfl := Finset.card_eq_zero.1 hP
  refine ⟨_, fun j => D j ∘ plane.symm, isCapping_compl (fun j => (hD j).comp
    plane.symm.toHomeomorph.isOpenEmbedding) (fun i j hij => ?_) ?_ Φ⟩
  · have := hd hij
    rwa [← plane.symm.map_zero, ← plane.symm.image_closedBall, ← image_comp, ← image_comp] at this
  · have hb : ∀ j, D j ∘ plane.symm '' ball 0 1 = D j '' ball 0 1 := fun j => by
      rw [image_comp, plane.symm.image_ball, map_zero]
    rw [Finset.coe_empty, union_empty]
    exact congrArg compl (iUnion_congr hb).symm

/-- Capping `n` boundary circles of a surface with `n` boundary circles gives a closed surface, of
the same genus: the surface `S` has type `(g, n)` exactly when the capped surface is closed of
genus `g`. -/
theorem isOfType_capped_iff [T2Space Y] (h : IsCapping e D) (g : ℕ) :
    IsOfType Y g 0 0 ↔ IsOfType S g n 0 := by
  constructor
  · intro hY
    obtain ⟨Φ⟩ := hY.nonempty_homeomorph_standard
    refine ⟨fun j => Φ ∘ D j ∘ plane, ∅, fun j => Φ.isOpenEmbedding.comp
      ((h.isOpenEmbedding j).comp plane.toHomeomorph.isOpenEmbedding), fun i j hij => ?_,
      fun j => by simp, rfl, ⟨h.isClosedEmbedding.isEmbedding.toHomeomorph.trans
        (Φ.subtype fun y => ?_)⟩⟩
    · show Disjoint ((Φ ∘ D i ∘ plane) '' closedBall 0 1) ((Φ ∘ D j ∘ plane) '' closedBall 0 1)
      rw [image_comp Φ, image_comp Φ, (image_plane _ _).2.1, (image_plane _ _).2.1]
      exact disjoint_image_of_injective Φ.injective (h.disjoint hij)
    · simp only [h.range_eq, image_comp Φ, (image_plane _ _).1, Finset.coe_empty, union_empty,
        ← image_iUnion, mem_compl_iff, Φ.injective.mem_set_image]
  · intro hS
    obtain ⟨e', D', h'⟩ := exists_isCapping hS
    choose γ hγ using fun (i : Fin n) (z : Circle) =>
      mem_range_of_mem_sphere h (i := i) (z := z) (mem_sphere_zero_iff_norm.2 z.norm_coe)
    have hγc : ∀ i, Continuous (γ i) := fun i => by
      refine h.isClosedEmbedding.isInducing.continuous_iff.2 ?_
      rw [show e ∘ γ i = fun z : Circle => D i z from funext (hγ i)]
      exact (h.isOpenEmbedding i).continuous.comp continuous_subtype_val
    have hγi : ∀ i, Function.Injective (γ i) := fun i z w hzw => by
      have := hγ i z
      rw [hzw, hγ i w] at this
      exact Subtype.ext ((h.isOpenEmbedding i).injective this).symm
    have hmem : ∀ i, range (γ i) = cappedCircle e D i := fun i => by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨z, rfl⟩
        exact ⟨z, mem_sphere_zero_iff_norm.2 z.norm_coe, (hγ i z).symm⟩
      · rintro x ⟨z, hz, hzx⟩
        exact ⟨⟨z, hz⟩, h.isClosedEmbedding.injective ((hγ i _).trans hzx)⟩
    have hdis : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)) := fun i j hij => by
      simp only [hmem, cappedCircle]
      exact ((h.disjoint hij).mono (image_mono sphere_subset_closedBall)
        (image_mono sphere_subset_closedBall)).preimage e
    obtain ⟨H, ε, hH⟩ := IsOfType.exists_homeomorph_compl_discs_of_circles (k := n) (m := 0) hS hγc
      hγi (fun i z => not_isPlanarAt_of_mem h (hmem i ▸ mem_range_self z)) hdis
      ⟨Homeomorph.refl (standard g)⟩
      (E := fun i => D' i ∘ plane) (fun i => (h'.isOpenEmbedding i).comp
        plane.toHomeomorph.isOpenEmbedding) (fun i j hij => by
          simpa only [(image_plane _ _).2.1] using h'.disjoint hij)
    have h'' := isCapping_compl h'.isOpenEmbedding h'.disjoint
      (by simp only [(image_plane _ _).1]; rfl) H
    have hH' : ∀ i z, (H (γ i z) : standard g) = D' i (z ^ (ε i : ℤ) : Circle) := fun i z => by
      rw [hH, Function.comp_apply, plane_circlePlane]
      rfl
    have hcirc : ∀ i, cappedCircle e D i = cappedCircle (fun x => (H x : standard g)) D' i := by
      intro i
      rw [← hmem]
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨z, rfl⟩
        exact ⟨_, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _), (hH' i z).symm⟩
      · rintro x ⟨w, hw, hwx⟩
        let c : Circle := ⟨w, hw⟩
        refine ⟨c ^ (ε i : ℤ), H.injective (Subtype.ext ?_)⟩
        rw [hH', ← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
        exact hwx
    obtain ⟨F, -⟩ := exists_homeomorph h h'' (Homeomorph.refl S) fun i => by
      simpa using hcirc i
    exact isOfType_of_homeomorph_standard F

/-- Example.  A closed disc with a disc glued to its circle is a sphere. -/
theorem nonempty_homeomorph_sphere [T2Space Y] {e : closedBall (0 : ℂ) 1 → Y} {D : Fin 1 → ℂ → Y}
    (h : IsCapping e D) : Nonempty (Y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  ((isOfType_capped_iff h 0).2 isOfType_closedBall_complex).nonempty_homeomorph_standard.map
    fun Φ => Φ.trans (Homeomorph.setCongr standard_zero)

end Types

section Smooth

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace H' Y] [IsManifold I' ∞ Y] {o : Manifold.Orientation I S}
  {o' : Manifold.Orientation I' Y} {ι : Type*} {e : S → Y} {D : ι → ℂ → Y}

/-- Link.  A smooth capping of one circle that preserves the orientations is gluing on a disc. -/
theorem isGluingOn [T2Space Y] [Unique ι] (hE : Module.finrank ℝ E = 2)
    (hE' : Module.finrank ℝ E' = 2) (h : IsCapping e D) (hes : ContMDiff I I' ∞ e)
    (heo : o.Preserves o' e) : StableMappingClass.IsGluingOn o o' e 0 1 := by
  have hb : I.boundary S \ e ⁻¹' I'.boundary Y = cappedCircle e D default := by
    ext x
    rw [_root_.Surface.boundary_eq_setOf_not_isPlanarAt I hE,
      _root_.Surface.boundary_eq_setOf_not_isPlanarAt I' hE']
    simpa [Unique.exists_iff] using (mem_iUnion_cappedCircle_iff h x).symm
  have hsub : D default '' sphere 0 1 ⊆ range e :=
    image_subset_iff.2 fun z hz => mem_range_of_mem_sphere h hz
  have hconn : IsPreconnected (cappedCircle e D default) := by
    rw [← h.isClosedEmbedding.isInducing.isPreconnected_image, cappedCircle,
      image_preimage_eq_of_subset hsub]
    exact (isPreconnected_sphere (by simp) _ _).image _
      (h.isOpenEmbedding _).continuous.continuousOn
  obtain ⟨b, hbe⟩ := mem_range_of_mem_sphere h (i := default) (z := 1) (by simp)
  have hbc : b ∈ cappedCircle e D default := ⟨1, by simp, hbe.symm⟩
  refine ⟨h.isClosedEmbedding, hes, fun p v w hvw => ?_, heo, ⟨b, (hb.ge hbc).1, ?_⟩, ?_⟩
  · obtain ⟨A, hA, -⟩ := heo p
    exact A.injective ((hA v).trans (hvw.trans (hA w).symm))
  · rw [hb]
    refine subset_antisymm (hconn.subset_connectedComponentIn hbc fun x hx => (hb.ge hx).1)
      fun x hx => ?_
    -- the circle is open and closed in the boundary
    have hopen : IsOpen {y : Y | _root_.Surface.IsPlanarAt y} := isOpen_iff_mem_nhds.2
      fun y ⟨c, hc⟩ => Filter.mem_of_superset (c.open_source.mem_nhds hc) fun z hz => ⟨c, hz⟩
    have hclosed : IsClosed (D default '' sphere 0 1) :=
      ((isCompact_sphere 0 1).image (h.isOpenEmbedding _).continuous).isClosed
    have hplanar : ∀ y ∈ I.boundary S, _root_.Surface.IsPlanarAt (e y) →
        y ∈ cappedCircle e D default := fun y hy hyp => hb.le ⟨hy, by
      rw [_root_.Surface.boundary_eq_setOf_not_isPlanarAt I' hE']
      exact fun hn => hn hyp⟩
    have hsubb : connectedComponentIn (I.boundary S) b ⊆ I.boundary S :=
      connectedComponentIn_subset _ _
    rcases isPreconnected_iff_subset_of_disjoint.1
      (isPreconnected_connectedComponentIn (F := I.boundary S) (x := b))
      (e ⁻¹' {y : Y | _root_.Surface.IsPlanarAt y}) (e ⁻¹' (D default '' sphere 0 1)ᶜ)
      (hopen.preimage hes.continuous) (hclosed.isOpen_compl.preimage hes.continuous)
      (fun y hy => or_iff_not_imp_right.2 fun hn =>
        ((mem_iUnion_cappedCircle_iff h y).1 (mem_iUnion.2 ⟨default, notMem_compl_iff.1 hn⟩)).2)
      (eq_empty_of_forall_notMem fun y ⟨hy, hyu, hyv⟩ => hyv (hplanar y (hsubb hy) hyu))
      with hK | hK
    · exact hplanar x (hsubb hx) (hK hx)
    · exact absurd hbc (hK (mem_connectedComponentIn (hb.ge hbc).1))
  · have hcl : closure (range e)ᶜ = D default '' closedBall 0 1 := by
      rw [h.range_eq, compl_compl]
      refine subset_antisymm (closure_minimal (iUnion_subset fun i => ?_)
        ((isCompact_closedBall 0 1).image (h.isOpenEmbedding _).continuous).isClosed) ?_
      · rw [Unique.eq_default i]
        exact image_mono ball_subset_closedBall
      · rw [← closure_ball _ one_ne_zero]
        exact (image_closure_subset_closure_image (h.isOpenEmbedding _).continuous).trans
          (closure_mono (subset_iUnion (fun i => D i '' ball 0 1) default))
    rw [hcl]
    exact _root_.Surface.isOfType_closedBall_complex.of_homeomorph
      ((h.isOpenEmbedding default).isEmbedding.homeomorphImage _)

end Smooth

end Published2.Surface.CappingSanity
