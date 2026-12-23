import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.PointedModel
import Canon.Other.Proofs.Lemmas.Manifold.JordanDisc
import Canon.Other.Proofs.Lemmas.Manifold.PuncturedSurface.Rank
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Discs
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FourPuncturedSphere.Assembly
import Canon.Other.Proofs.Lemmas.Skein.Center.Superset
import Canon.Other.Proofs.Lemmas.Skein.Generation
import Canon.Other.Proofs.Lemmas.Skein.Diagram.TrivialLoop
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.SphereSeparation

/-!
# The centre of the skein algebra of a planar surface with at most three ends

On a sphere with at most three punctures every simple closed curve bounds a disc or a punctured
disc, by the Jordan–Schoenflies theorem on both of its sides. Hence the skein algebra is generated
by peripheral loops, and it is its own centre, whatever the parameter.

## Main results

* `Canon.SimpleClosedCurve.boundsDisc_or_isPeripheral`: the curves of such a surface;
* `Canon.SkeinAlgebra.center_eq_adjoin_of_genus_zero`: both halves of the centre theorem for them.
-/

noncomputable section

open Set Metric Function Complex Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

open Sphere2

/-- The shift of the disc which takes the centre to `z₀` keeps the closed disc and its circle, and
is injective there. -/
theorem discShift_neg_bijOn {z₀ : ℂ} (hz : ‖z₀‖ < 1) :
    BijOn (discShift (-z₀)) (closedBall 0 1) (closedBall 0 1) ∧
      BijOn (discShift (-z₀)) (sphere 0 1) (sphere 0 1) ∧
      ContinuousOn (discShift (-z₀)) (closedBall 0 1) ∧ discShift (-z₀) 0 = z₀ := by
  have key : ∀ {w : ℂ}, ‖w‖ < 1 → MapsTo (discShift w) (closedBall 0 1) (closedBall 0 1) ∧
      MapsTo (discShift w) (sphere 0 1) (sphere 0 1) ∧
      LeftInvOn (discShift (-w)) (discShift w) (closedBall 0 1) := fun {w} hw => by
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
    · rw [mem_closedBall_zero_iff] at hz ⊢
      rcases hz.lt_or_eq with h | h
      exacts [(norm_discShift_lt_one hw h).le, (norm_discShift_eq_one hw h).le]
    · rw [mem_sphere_zero_iff_norm] at hz ⊢
      exact norm_discShift_eq_one hw hz
    · have hd := one_sub_conj_mul_ne_zero_of_norm_le hw (mem_closedBall_zero_iff.1 hz)
      have h1 : 1 - conj w * w ≠ 0 := one_sub_conj_mul_ne_zero_of_norm_le hw hw.le
      have hn : (z - w) / (1 - conj w * z) - -w = z * (1 - conj w * w) / (1 - conj w * z) := by
        rw [sub_neg_eq_add, div_add' _ _ _ hd]
        ring_nf
      have hd' : 1 - -conj w * ((z - w) / (1 - conj w * z)) =
          (1 - conj w * w) / (1 - conj w * z) := by
        rw [mul_div, one_sub_div hd]
        ring_nf
      simp only [discShift, map_neg]
      rw [hn, hd', div_div_div_cancel_right₀ hd, mul_div_cancel_right₀ _ h1]
  have hn : ‖-z₀‖ < 1 := by rwa [norm_neg]
  obtain ⟨hm, hs, hl⟩ := key hn
  obtain ⟨hm', hs', hl'⟩ := key hz
  rw [neg_neg] at hl
  have hinv : InvOn (discShift z₀) (discShift (-z₀)) (closedBall 0 1) (closedBall 0 1) := ⟨hl, hl'⟩
  refine ⟨hinv.bijOn hm hm', ?_, ?_, by simp [discShift]⟩
  · exact (hinv.mono sphere_subset_closedBall sphere_subset_closedBall).bijOn hs hs'
  · unfold discShift
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z h => ?_
    exact one_sub_conj_mul_ne_zero_of_norm_le hn (mem_closedBall_zero_iff.1 h)

/-- In a sphere without at most three points, every embedded circle bounds a disc or, closed in
the rest, a punctured disc. -/
theorem boundsDisc_or_isPeripheral_of_sphere {F : Type*} [TopologicalSpace F] {W : Finset Sphere2}
    (hW : W.card ≤ 3) (h : F ≃ₜ ((W : Set Sphere2)ᶜ : Set Sphere2)) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H F] (c : SimpleClosedCurve I F) :
    c.BoundsDisc ∨ c.IsPeripheral := by
  classical
  set ι : F → Sphere2 := fun x => (h x : Sphere2) with hι
  have hιe : IsEmbedding ι := IsEmbedding.subtypeVal.comp h.isEmbedding
  have hιW : ∀ x, ι x ∉ W := fun x => (h x).2
  obtain ⟨γ, hγc, hγi, hγr⟩ : ∃ γ : Circle → Sphere2, Continuous γ ∧ Injective γ ∧
      range γ = ι '' c.range := by
    let p : AddCircle (1 : ℝ) → F := c.periodic.lift
    have hpc : Continuous p := (isQuotientMap_quotient_mk').continuous_iff.2
      c.contMDiff_toFun.continuous
    have hpi : Injective p := fun a b hab => by
      induction a using QuotientAddGroup.induction_on with | _ s
      induction b using QuotientAddGroup.induction_on with | _ t
      obtain ⟨n, rfl⟩ := c.injective_mod s t hab
      exact (QuotientAddGroup.eq_iff_sub_mem.2 ⟨-n, by simp⟩)
    let e : Circle ≃ₜ AddCircle (1 : ℝ) := (AddCircle.homeomorphCircle one_ne_zero).symm
    refine ⟨fun u => ι (p (e u)), hιe.continuous.comp (hpc.comp e.continuous),
      hιe.injective.comp (hpi.comp e.injective), ?_⟩
    rw [show (fun u => ι (p (e u))) = ι ∘ p ∘ e from rfl, range_comp, e.surjective.range_comp]
    refine congrArg (ι '' ·) (subset_antisymm ?_ ?_)
    · rintro _ ⟨a, rfl⟩
      induction a using QuotientAddGroup.induction_on with | _ s
      exact ⟨s, rfl⟩
    · rintro _ ⟨s, rfl⟩
      exact ⟨(s : AddCircle (1 : ℝ)), rfl⟩
  obtain ⟨G, G', hG, hG', hdisj⟩ := exists_two_sphere_discs hγc hγi
  have hcard : (W.filter fun w => w ∈ G '' ball 0 1).card ≤ 1 ∨
      (W.filter fun w => w ∈ G' '' ball 0 1).card ≤ 1 := by
    have := Finset.card_union_of_disjoint (s := W.filter fun w => w ∈ G '' ball 0 1)
      (t := W.filter fun w => w ∈ G' '' ball 0 1) (Finset.disjoint_filter.2 fun w _ h1 h2 =>
        disjoint_left.1 hdisj h1 h2)
    have := Finset.card_le_card (Finset.union_subset (Finset.filter_subset
      (fun w => w ∈ G '' ball 0 1) W) (Finset.filter_subset (fun w => w ∈ G' '' ball 0 1) W))
    omega
  obtain ⟨K, ⟨hKc, hKi, hKS⟩, hK⟩ : ∃ K : ℂ → Sphere2, (ContinuousOn K (closedBall 0 1) ∧
      InjOn K (closedBall 0 1) ∧ K '' sphere 0 1 = range γ) ∧
      (W.filter fun w => w ∈ K '' ball 0 1).card ≤ 1 :=
    hcard.elim (fun h' => ⟨G, hG, h'⟩) fun h' => ⟨G', hG', h'⟩
  have hbd : ∀ z ∈ sphere (0 : ℂ) 1, K z ∉ W := fun z hz => by
    obtain ⟨x, -, hx⟩ := hγr ▸ hKS ▸ mem_image_of_mem K hz
    exact hx ▸ hιW x
  have hball : ∀ {z}, z ∈ closedBall (0 : ℂ) 1 → K z ∈ W → K z ∈ K '' ball 0 1 := fun {z} hz hzW =>
    (ball_union_sphere (x := (0 : ℂ)) (ε := 1) ▸ hz).elim (mem_image_of_mem K)
      fun h' => absurd hzW (hbd z h')
  -- a map of a set of complex numbers into the disc, off the removed points
  have hlift : ∀ {X : Type} [TopologicalSpace X] (j : X → ℂ), IsEmbedding j →
      (∀ x, j x ∈ closedBall (0 : ℂ) 1) → (∀ x, K (j x) ∉ W) →
      ∃ f : X → F, IsEmbedding f ∧ ∀ x, ι (f x) = K (j x) := by
    intro X _ j hj hjb hjW
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    refine ⟨fun x => h.symm ⟨K (j x), hjW x⟩, ?_, fun x => by simp [hι]⟩
    refine h.symm.isEmbedding.comp (IsEmbedding.of_comp ?_ continuous_subtype_val ?_)
    · exact (hKc.comp_continuous hj.continuous hjb).subtype_mk _
    · have he : IsEmbedding fun q : closedBall (0 : ℂ) 1 => K q :=
        ((hKc.comp_continuous continuous_subtype_val fun q => q.2).isClosedEmbedding
          fun a b hab => Subtype.ext (hKi a.2 b.2 hab)).isEmbedding
      exact he.comp (IsEmbedding.of_comp (hj.continuous.subtype_mk hjb) continuous_subtype_val hj)
  have hcircle : ∀ {X : Type} [TopologicalSpace X] (j : X → ℂ) (f : X → F) (P : Set X),
      (∀ x, ι (f x) = K (j x)) → j '' P = sphere 0 1 → f '' P = c.range := by
    intro X _ j f P hf hP
    refine (image_injective.2 hιe.injective) ?_
    rw [← hγr, ← hKS, ← hP, ← image_comp, ← image_comp]
    exact image_congr fun x _ => hf x
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hK with h0 | h1
  · -- no removed point inside
    left
    obtain ⟨f, hf, hfK⟩ := hlift (Subtype.val : closedBall (0 : ℂ) 1 → ℂ) IsEmbedding.subtypeVal
      (fun x => x.2) fun x hx =>
        (Finset.card_eq_zero.1 h0 ▸ Finset.mem_filter.2 ⟨hx, hball x.2 hx⟩ :
          K x ∈ (∅ : Finset Sphere2)) |> Finset.notMem_empty _
    refine ⟨f, hf, hcircle _ f _ hfK (subset_antisymm ?_ fun z hz =>
      ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩)⟩
    rintro _ ⟨z, hz, rfl⟩
    exact mem_sphere_zero_iff_norm.2 hz
  · -- one removed point inside, moved to the centre
    right
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 h1
    obtain ⟨hwW, ⟨z₀, hz₀, hz₀w⟩⟩ := Finset.mem_filter.1 (hw.ge (Finset.mem_singleton_self w))
    obtain ⟨hmC, hmS, hmc, hm0⟩ := discShift_neg_bijOn (mem_ball_zero_iff.1 hz₀)
    set M := discShift (-z₀)
    let X := {z : ℂ // z ≠ 0 ∧ ‖z‖ ≤ 1}
    have hX : ∀ z : X, (z : ℂ) ∈ closedBall (0 : ℂ) 1 := fun z => mem_closedBall_zero_iff.2 z.2.2
    have hj : IsEmbedding fun z : X => M z := by
      have : CompactSpace (closedBall (0 : ℂ) 1) :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
      have he : IsEmbedding fun q : closedBall (0 : ℂ) 1 => M q :=
        ((hmc.comp_continuous continuous_subtype_val fun q => q.2).isClosedEmbedding
          fun a b hab => Subtype.ext (hmC.injOn a.2 b.2 hab)).isEmbedding
      exact he.comp (IsEmbedding.of_comp (continuous_subtype_val.subtype_mk hX)
        continuous_subtype_val IsEmbedding.subtypeVal)
    have hne : ∀ z ∈ closedBall (0 : ℂ) 1, K (M z) ∈ W → z = 0 := fun z hz hzW => by
      have hk : K (M z) ∈ ({w} : Finset Sphere2) :=
        hw ▸ Finset.mem_filter.2 ⟨hzW, hball (hmC.mapsTo hz) hzW⟩
      exact hmC.injOn hz (mem_closedBall_self zero_le_one)
        (hm0 ▸ hKi (hmC.mapsTo hz) (ball_subset_closedBall hz₀)
          ((Finset.mem_singleton.1 hk).trans hz₀w.symm))
    obtain ⟨f, hf, hfK⟩ := hlift (fun z : X => M z) hj (fun z => hmC.mapsTo (hX z))
      fun z hz => z.2.1 (hne z (hX z) hz)
    refine ⟨f, ⟨hf, ?_⟩, hcircle _ f _ hfK ?_⟩
    · -- closed: the disc without its centre
      have hrange : range f = ι ⁻¹' ((K ∘ M) '' closedBall 0 1) := by
        ext x
        refine ⟨?_, ?_⟩
        · rintro ⟨z, rfl⟩
          exact ⟨z, hX z, (hfK z).symm⟩
        · rintro ⟨z, hz, hzx⟩
          have hz0 : z ≠ 0 := fun h' => hιW x (by
            rw [← hzx, comp_apply, h', hm0, hz₀w]; exact hwW)
          exact ⟨⟨z, hz0, mem_closedBall_zero_iff.1 hz⟩, hιe.injective ((hfK _).trans hzx)⟩
      rw [hrange]
      exact ((isCompact_closedBall 0 1).image_of_continuousOn
        (hKc.comp hmc hmC.mapsTo)).isClosed.preimage hιe.continuous
    · refine subset_antisymm ?_ fun z hz => ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact hmS.mapsTo (mem_sphere_zero_iff_norm.2 hz)
      · obtain ⟨y, hy, rfl⟩ := hmS.surjOn hz
        have hy1 := mem_sphere_zero_iff_norm.1 hy
        exact ⟨⟨y, fun h' => by simp [h'] at hy1, hy1.le⟩, hy1, rfl⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {p : ℕ}

/-- A smooth oriented surface of genus zero is the sphere without as many points as it has
punctures. -/
theorem IsPuncturedClosedSurface.exists_homeomorph_sphere_compl
    (hF : IsPuncturedClosedSurface 0 p F) (o : ManifoldOrientation (𝓡 2) F) :
    ∃ W : Finset Sphere2, W.card = p ∧ Nonempty (F ≃ₜ ((W : Set Sphere2)ᶜ : Set Sphere2)) := by
  classical
  obtain ⟨S, _, hS, V, hV, ⟨h⟩⟩ := hF
  have := hS.orientable.1.t2Space
  have := hS.compactSpace
  choose e he using hS.mem_manifoldInterior
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S :=
    { atlas := range e, chartAt := e, mem_chart_source := he,
      chart_mem_atlas := fun x => mem_range_self x }
  have := hS.orientable.1.secondCountable
  have : T2Space F := h.isEmbedding.t2Space
  have : SecondCountableTopology F := h.isEmbedding.secondCountableTopology
  suffices Nonempty (S ≃ₜ Sphere2) by
    obtain ⟨φ⟩ := this
    refine ⟨V.map φ.toEquiv.toEmbedding, by rw [Finset.card_map, hV], ⟨h.trans ?_⟩⟩
    refine φ.subtype fun x => ?_
    simp
  rcases V.eq_empty_or_nonempty with rfl | hne
  · let Θ : F ≃ₜ S := h.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ S))
    obtain ⟨D⟩ := FourPuncturedSphere.exists_diffeomorph_sphere o (hS.of_homeomorph Θ.symm)
    exact ⟨Θ.symm.trans D.toHomeomorph⟩
  have : Nonempty ↥V := hne.to_subtype
  obtain ⟨D, c, hD, -⟩ := exists_endSystem o h isOpen_univ (subset_univ _)
  have := D.t2Space_capped
  obtain ⟨Θ, -⟩ := D.exists_capped_homeomorph hD
  obtain ⟨Φ⟩ := FourPuncturedSphere.exists_diffeomorph_sphere (D.orientation o)
    (hS.of_homeomorph Θ.symm)
  exact ⟨Θ.symm.trans Φ.toHomeomorph⟩

/-- On a surface of genus zero with at most three punctures every simple closed curve bounds a
disc or is peripheral. -/
theorem SimpleClosedCurve.boundsDisc_or_isPeripheral (hF : IsPuncturedClosedSurface 0 p F)
    (hp : p ≤ 3) (o : ManifoldOrientation (𝓡 2) F) (c : SimpleClosedCurve (𝓡 2) F) :
    c.BoundsDisc ∨ c.IsPeripheral :=
  have ⟨_, hW, ⟨h⟩⟩ := hF.exists_homeomorph_sphere_compl o
  boundsDisc_or_isPeripheral_of_sphere (hW.le.trans hp) h c

namespace SkeinAlgebra

/-- The peripheral loops generate the skein algebra of a genus zero surface with at most three
punctures. -/
theorem adjoin_peripheralSkeins_eq_top_of_genus_zero [T2Space F]
    (hF : IsPuncturedClosedSurface 0 p F) (hp : p ≤ 3) (o : ManifoldOrientation (𝓡 2) F)
    (R : Type*) [CommRing R] (A : Rˣ) : Algebra.adjoin R (peripheralSkeins o R A) = ⊤ := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  rw [eq_top_iff, ← adjoin_simpleClosedCurve_eq_top o R A hE]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨c, rfl⟩
  rcases c.boundsDisc_or_isPeripheral hF hp o with hc | hc
  · obtain ⟨u, hu⟩ := c.exists_mk_flatLift_of_boundsDisc hE o R A hc
    simp only [SetLike.mem_coe, hu]
    exact Subalgebra.smul_mem _ (one_mem _) _
  · exact Algebra.subset_adjoin ⟨c, hc, rfl⟩

/-- **The centre theorem in genus zero with at most three punctures**: the peripheral loops
together with any further central skeins generate the centre, which is the whole algebra. -/
theorem center_eq_adjoin_of_genus_zero [T2Space F] (hF : IsPuncturedClosedSurface 0 p F)
    (hp : p ≤ 3) (o : ManifoldOrientation (𝓡 2) F) {R : Type*} [CommRing R] {A : Rˣ}
    (s : Set (SkeinAlgebra o R A)) :
    Subalgebra.center R (SkeinAlgebra o R A) =
      Algebra.adjoin R (s ∪ peripheralSkeins o R A) := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have htop := adjoin_peripheralSkeins_eq_top_of_genus_zero hF hp o R A
  rw [eq_top_iff.2 (htop.ge.trans (Algebra.adjoin_le (peripheralSkeins_subset_center hE o R A))),
    eq_top_iff.2 (htop.ge.trans (Algebra.adjoin_mono subset_union_right))]

end SkeinAlgebra

end Canon

end
