/-
Tests for `Canon.Published2.Subsurface.Extension`: extension of mapping classes by the identity.
-/
import Canon.Lemmas.Links2.Subsurface.Capping
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.DomainImage
import Canon.Lemmas.Topology.AlexanderTrick
import Canon.Published2.DehnTwist.Band
import Canon.Published2.Subsurface.Extension
import Canon.StableMappingClass.Stability
import Canon.Surface.ToHomeoMod

/-!
# Tests for the extension by the identity

* The extension agrees with the homeomorphism on the subsurface and with the identity outside, it is
  the only map that does, and it determines the homeomorphism.  Every homeomorphism that fixes what
  is outside is an extension.
* For surfaces the homeomorphisms of `S` with an extension that fixes the boundary of `Y` are those
  that fix the boundary of `S`; for capped surfaces it is enough that the capped circles are fixed.
* Link: the homomorphism of mapping class groups by diffeomorphisms, induced by the inclusion in the
  sense of `StableMappingClass.IsExtensionHom`, agrees with the extension by the identity.
* The Dehn twist along a band is the extension of the twist of the annulus.
* Values: every mapping class becomes trivial in a disc (the Alexander trick), and different classes
  have different extensions when the space is discrete.
* The flip of an interval of the line does not extend: the end points must be fixed.
-/

namespace Published2.SubsurfaceTests

open Function Set Topology Subsurface

variable {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] {e : S → Y}

/-- On the subsurface the extension is the given homeomorphism. -/
theorem extendHomeomorph_apply (he : IsClosedEmbedding e)
    (f : Homeomorph.fixing (e ⁻¹' frontier (range e))) (x : S) :
    extendHomeomorph he f (e x) = e ((f : S ≃ₜ S) x) :=
  he.injective.extend_apply _ _ x

/-- Outside the subsurface the extension is the identity. -/
theorem extendHomeomorph_of_notMem (he : IsClosedEmbedding e)
    (f : Homeomorph.fixing (e ⁻¹' frontier (range e))) {y : Y} (hy : y ∉ range e) :
    extendHomeomorph he f y = y :=
  extend_apply' _ _ _ hy

/-- These two properties determine the extension. -/
theorem eq_extendHomeomorph (he : IsClosedEmbedding e)
    (f : Homeomorph.fixing (e ⁻¹' frontier (range e))) {F : Y → Y}
    (h : ∀ x, F (e x) = e ((f : S ≃ₜ S) x)) (h' : ∀ y, y ∉ range e → F y = y) :
    F = extendHomeomorph he f := by
  funext y
  by_cases hy : y ∈ range e
  · obtain ⟨x, rfl⟩ := hy
    rw [h, extendHomeomorph_apply]
  · rw [h' y hy, extendHomeomorph_of_notMem he f hy]

/-- Different homeomorphisms have different extensions. -/
theorem extendHomeomorph_injective (he : IsClosedEmbedding e) : Injective (extendHomeomorph he) :=
  fun f g h => Subtype.ext (Homeomorph.ext fun x => he.injective (by
    rw [← extendHomeomorph_apply he f, ← extendHomeomorph_apply he g, h]))

/-- **Value.**  In a Hausdorff space let the homeomorphism `F` in the group `G` agree with `f` on the
subsurface and with the identity outside.  Then the class of `f` is sent to the class of `F`. -/
theorem extendHom_mk [T2Space Y] (he : IsClosedEmbedding e) {G : Subgroup (Y ≃ₜ Y)} {f : S ≃ₜ S}
    {F : Y ≃ₜ Y} (hF : F ∈ G) (h : ∀ x, F (e x) = e (f x)) (h' : ∀ y, y ∉ range e → F y = y) :
    ∃ hf : f ∈ extendable he G,
      extendHom he G (QuotientGroup.mk ⟨f, hf⟩) = QuotientGroup.mk ⟨F, hF⟩ := by
  have hfix : f ∈ Homeomorph.fixing (e ⁻¹' frontier (range e)) := fun x hx => he.injective <| by
    rw [← h]
    rw [mem_preimage, frontier_eq_closure_inter_closure] at hx
    exact closure_minimal h' (isClosed_eq F.continuous continuous_id) hx.2
  have hFf : F = extendHomeomorph he ⟨f, hfix⟩ :=
    Homeomorph.ext (congrFun (eq_extendHomeomorph he ⟨f, hfix⟩ h h'))
  exact ⟨⟨hfix, hFf ▸ hF⟩, congrArg QuotientGroup.mk (Subtype.ext hFf.symm)⟩

/-- In a Hausdorff space the extensions are the homeomorphisms that fix everything outside the
subsurface. -/
theorem range_extendHomeomorph [T2Space Y] (he : IsClosedEmbedding e) :
    (extendHomeomorph he).range = Homeomorph.fixing (range e)ᶜ := by
  ext F
  constructor
  · rintro ⟨f, rfl⟩ y hy
    exact extendHomeomorph_of_notMem he f hy
  · intro hF
    have hr : ∀ y, y ∈ range e ↔ F y ∈ range e := fun y =>
      ⟨fun hy => by_contra fun hn => hn (by rwa [F.injective (hF _ hn)]),
        fun hy => by_contra fun hn => hn (by rwa [hF y hn] at hy)⟩
    let Φ : S ≃ₜ range e := he.isEmbedding.toHomeomorph
    let f : S ≃ₜ S := Φ.trans ((F.subtype hr).trans Φ.symm)
    have hf : ∀ x, F (e x) = e (f x) := fun x =>
      (congrArg Subtype.val (Φ.apply_symm_apply ((F.subtype hr) (Φ x)))).symm
    have hfix : f ∈ Homeomorph.fixing (e ⁻¹' frontier (range e)) :=
      (extendHom_mk he (Subgroup.mem_top F) hf hF).fst.fst
    exact ⟨⟨f, hfix⟩, Homeomorph.ext fun y =>
      (congrFun (eq_extendHomeomorph he ⟨f, hfix⟩ hf hF) y).symm⟩

/-- A point of a manifold `S` that is embedded in a manifold `Y` of the same dimension is a boundary
point of `S` exactly when it is on the frontier of `S` in `Y` or on the boundary of `Y`. -/
theorem mem_boundary_iff {n : ℕ} [NeZero n] (hS : TopManifold.IsTopologicalManifold n S)
    (hY : TopManifold.IsTopologicalManifold n Y) (he : IsClosedEmbedding e) (x : S) :
    x ∈ TopManifold.boundary n S ↔
      e x ∈ frontier (range e) ∨ e x ∈ TopManifold.boundary n Y := by
  constructor
  · intro hx
    refine or_iff_not_imp_left.2 fun hfr => ?_
    have hint : e x ∈ interior (range e) := by
      by_contra h
      exact hfr ⟨subset_closure (mem_range_self x), h⟩
    have hU : IsOpen (e ⁻¹' interior (range e)) := isOpen_interior.preimage he.continuous
    have hemb : IsOpenEmbedding fun z : e ⁻¹' interior (range e) => e z := by
      refine ⟨he.isEmbedding.comp .subtypeVal, ?_⟩
      have : range (fun z : e ⁻¹' interior (range e) => e z) = interior (range e) := by
        ext y
        refine ⟨?_, fun hy => ?_⟩
        · rintro ⟨z, rfl⟩
          exact z.2
        · obtain ⟨z, rfl⟩ := interior_subset hy
          exact ⟨⟨z, hy⟩, rfl⟩
      rw [this]
      exact isOpen_interior
    refine (TopManifold.mem_boundary_iff_of_isOpenEmbedding hemb ⟨x, hint⟩).2 ?_
    rw [TopManifold.boundary_subtype_of_isOpen hU]
    exact hx
  · contrapose!
    intro hx
    rcases hS.2.2 x with ⟨Φ, hΦ⟩ | ⟨_, Φ, hΦ⟩
    · obtain ⟨ho, hc⟩ := TopManifold.isOpen_image_and_exists_chart_of_injOn hY Φ.open_target
        (f := e ∘ Φ.symm) (he.continuous.comp_continuousOn Φ.continuousOn_symm)
        (he.injective.injOn.comp Φ.symm.injOn fun _ _ => mem_univ _)
      have hmem : e x ∈ (e ∘ Φ.symm) '' Φ.target :=
        ⟨Φ x, Φ.map_source hΦ, congrArg e (Φ.left_inv hΦ)⟩
      refine ⟨fun h => h.2 (mem_interior.2 ⟨_, ?_, ho, hmem⟩), ?_⟩
      · rintro _ ⟨y, -, rfl⟩
        exact mem_range_self _
      · obtain ⟨Ψ, hΨ⟩ := hc _ hmem
        exact TopManifold.notMem_boundary_of_mem_source Ψ hΨ
    · exact absurd ⟨Φ, hΦ⟩ hx

/-- **The source's groups.**  For surfaces the homeomorphisms of `S` that have an extension fixing
the boundary of `Y` are those that fix the boundary of `S`. -/
theorem extendable_fixing_boundary {n : ℕ} [NeZero n] (hS : TopManifold.IsTopologicalManifold n S)
    (hY : TopManifold.IsTopologicalManifold n Y) (he : IsClosedEmbedding e) :
    extendable he (Homeomorph.fixing (TopManifold.boundary n Y)) =
      Homeomorph.fixing (TopManifold.boundary n S) := by
  ext f
  constructor
  · rintro ⟨hf, hF⟩ x hx
    refine ((mem_boundary_iff hS hY he x).1 hx).elim (hf x) fun hex => he.injective ?_
    rw [← extendHomeomorph_apply he ⟨f, hf⟩]
    exact hF _ hex
  · refine fun hf => ⟨fun x hx => hf x ((mem_boundary_iff hS hY he x).2 (.inl hx)), fun y hy => ?_⟩
    by_cases hr : y ∈ range e
    · obtain ⟨x, rfl⟩ := hr
      rw [extendHomeomorph_apply]
      exact congrArg e (hf x ((mem_boundary_iff hS hY he x).2 (.inr hy)))
    · exact extendHomeomorph_of_notMem he _ hr

/-- **Capping.**  When discs are glued to boundary circles of a surface, the homeomorphisms that
extend to the capped surface are those that fix the capped circles. -/
theorem extendable_of_isCapping [T2Space Y] {ι : Type*} {D : ι → ℂ → Y}
    (h : Published2.Surface.IsCapping e D) : extendable h.isClosedEmbedding ⊤ =
      Homeomorph.fixing (⋃ i, Published2.Surface.cappedCircle e D i) := by
  rw [← h.preimage_frontier]
  ext f
  exact ⟨fun hf => hf.fst, fun hf => ⟨hf, Subgroup.mem_top _⟩⟩

open scoped Manifold ContDiff in
/-- **Link.**  Let the homomorphism `φ` of mapping class groups by diffeomorphisms be induced by the
inclusion in the sense of `StableMappingClass.IsExtensionHom`.  Every mapping class has a
representative `f` such that `φ` sends the class, up to isotopies that need not be smooth, to the
value at `f` of the extension by the identity. -/
theorem exists_extendHom_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H S]
    [IsManifold I ∞ S] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [ChartedSpace H' Y] [IsManifold I' ∞ Y] [T2Space Y] {o : Manifold.Orientation I S}
    {o' : Manifold.Orientation I' Y}
    {φ : _root_.Surface.Mod o (∅ : Set S) →* _root_.Surface.Mod o' (∅ : Set Y)}
    (hφ : StableMappingClass.IsExtensionHom o o' e φ) (x : _root_.Surface.Mod o (∅ : Set S)) :
    ∃ (f : _root_.Surface.diffeoGroup o (∅ : Set S))
      (hf : (f : S ≃ₜ S) ∈ extendable hφ.1 (_root_.Surface.homeoGroup o' ∅)),
      QuotientGroup.mk f = x ∧ _root_.Surface.Mod.toHomeoMod o' ∅ (φ x) =
        extendHom hφ.1 (_root_.Surface.homeoGroup o' ∅) (QuotientGroup.mk ⟨f, hf⟩) := by
  obtain ⟨f, f', hf, hf', -, h, h'⟩ := (hφ.2.2.2 x (φ x)).1 rfl
  obtain ⟨hfe, hv⟩ := extendHom_mk hφ.1 (_root_.Surface.diffeoGroup_le_homeoGroup ∅ f'.2) h h'
  refine ⟨f, hfe, hf, ?_⟩
  rw [hv, ← hf']
  rfl

open scoped Manifold ContDiff in
/-- The Dehn twist along a band is the twist of the annulus, extended by the identity. -/
theorem exists_twist_eq_extendHomeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
    (b : DehnTwist.AnnularBand I X) (f : DehnTwist.Profile) (n : ℤ) :
    ∃ (hb : IsClosedEmbedding b) (hf : f.annulusTwist n ∈
      Homeomorph.fixing (b ⁻¹' frontier (range b))), b.twist f n = extendHomeomorph hb ⟨_, hf⟩ := by
  have hb : IsClosedEmbedding b := b.contMDiff.continuous.isClosedEmbedding b.isEmbedding.injective
  obtain ⟨u, v, hu, hv, hid⟩ := f.exists_annulusTwist_apply_eq n
  refine ⟨hb, fun p hp => hid p fun h => hp.2 ?_, ?_⟩
  · have hloc := Surface.AnnulusExtension.isLocalDiffeomorphAt_of_isInteriorPoint b.contMDiff
      (Surface.AnnulusExtension.isInteriorPoint_annulus (hu.trans_le h.1) (h.2.trans_lt hv))
      (b.bijective_mfderiv p)
    refine mem_interior.2 ⟨_, fun y hy => ?_, hloc.localInverse.open_source,
      hloc.localInverse_mem_source⟩
    exact ⟨_, hloc.localInverse_right_inv hy⟩
  · exact (DehnTwist.AnnularBand.eq_twist (fun p => extendHomeomorph_apply hb _ p)
      fun x hx => extendHomeomorph_of_notMem hb _ hx).symm

/-- **Value.**  In the closed disc every mapping class of a subsurface becomes trivial. -/
theorem extendHom_disc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : S → Metric.closedBall (0 : E) 1} (he : IsClosedEmbedding e) :
    extendHom he (Homeomorph.fixing {x | ‖(x : E)‖ = 1}) = 1 := by
  refine MonoidHom.ext fun x => QuotientGroup.induction_on x fun f => ?_
  refine (QuotientGroup.eq_one_iff _).2 (Homeomorph.mem_isotopicToOne.2 ?_)
  obtain ⟨F, h0, h1, hF, hfix⟩ := Homeomorph.exists_isotopy_of_forall_norm_eq_one _ f.2.snd
  exact .symm (Homeomorph.isotopicThrough_iff.2 ⟨F, h0, h1, fun t =>
    ⟨(hF t).homeomorph _, fun x hx => hfix t x hx, fun x => rfl⟩⟩)

/-- **Value.**  In a discrete space an isotopy moves nothing, and different mapping classes have
different extensions. -/
theorem extendHom_injective [DiscreteTopology Y] (he : IsClosedEmbedding e)
    (G : Subgroup (Y ≃ₜ Y)) : Injective (extendHom he G) := by
  refine (injective_iff_map_eq_one _).2 fun x => QuotientGroup.induction_on x fun f hf => ?_
  obtain ⟨F, h0, h1, -⟩ := Homeomorph.isotopicThrough_iff.1
    (Homeomorph.mem_isotopicToOne.1 ((QuotientGroup.eq_one_iff _).1 hf))
  have hF : extendHomeomorph he ⟨f, f.2.fst⟩ = 1 := Homeomorph.ext fun y => by
    have hc : Continuous fun t : unitInterval => F (t, y) := by fun_prop
    exact (h0 y).symm.trans ((PreconnectedSpace.constant inferInstance hc).trans (h1 y))
  have hf1 : f = 1 := Subtype.ext <|
    congrArg (fun g : Homeomorph.fixing (e ⁻¹' frontier (range e)) => (g : S ≃ₜ S))
      (extendHomeomorph_injective he (hF.trans (map_one _).symm))
  rw [hf1]
  rfl

/-- Squaring is a homeomorphism of the interval `[0, 1]` that fixes its ends; its extension to the
line moves the point `1/2`. -/
theorem exists_extendHomeomorph_half (he : IsClosedEmbedding (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) :
    ∃ f, extendHomeomorph he f (1 / 2) = 1 / 4 := by
  let q : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun x =>
    ⟨(x : ℝ) ^ 2, by positivity, pow_le_one₀ x.2.1 x.2.2⟩
  have hq : StrictMono q := fun x y h => pow_lt_pow_left₀ h x.2.1 two_ne_zero
  let f : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 := (hq.orderIsoOfSurjective q fun y =>
    ⟨⟨√y, Real.sqrt_nonneg _, Real.sqrt_le_one.2 y.2.2⟩,
      Subtype.ext (Real.sq_sqrt y.2.1)⟩).toHomeomorph
  refine ⟨⟨f, fun x hx => ?_⟩, ?_⟩
  · rw [Subtype.range_val, mem_preimage, frontier_Icc zero_le_one] at hx
    refine Subtype.ext ?_
    change (x : ℝ) ^ 2 = x
    rcases hx with hx | hx
    · rw [hx]
      norm_num
    · rw [mem_singleton_iff.1 hx]
      norm_num
  · refine (extendHomeomorph_apply he _ ⟨1 / 2, by norm_num, by norm_num⟩).trans ?_
    change (1 / 2 : ℝ) ^ 2 = 1 / 4
    norm_num

/-- The flip of the interval `[0, 1]` does not extend to the line by the identity. -/
theorem not_exists_flip : ¬ ∃ F : ℝ ≃ₜ ℝ, (∀ x ∈ Icc (0 : ℝ) 1, F x = 1 - x) ∧
    ∀ x ∉ Icc (0 : ℝ) 1, F x = x := by
  rintro ⟨F, h, h'⟩
  have h0 : F 0 = 0 := by
    have hcl : IsClosed {x | F x = x} := isClosed_eq F.continuous continuous_id
    refine closure_minimal (fun x hx => h' x fun hx' => ?_) hcl
      (show (0 : ℝ) ∈ closure (Iio 0) by simp)
    exact absurd hx'.1 (not_le.2 hx)
  rw [h 0 ⟨le_rfl, zero_le_one⟩] at h0
  norm_num at h0

end Published2.SubsurfaceTests
