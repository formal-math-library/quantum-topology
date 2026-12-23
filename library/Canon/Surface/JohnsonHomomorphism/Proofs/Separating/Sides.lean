/-
The sides of a separating annulus in a surface with one boundary circle.
-/
import Canon.Bridge.Proofs.Surface.CappingModel
import Canon.Lemmas.StableMappingClass.SeparatingCurve.CappedSides
import Canon.Lemmas.Surface.AnnulusExtension
import Canon.Lemmas.Surface.TypeGenus
import Canon.Lemmas.Surface.TypeCompact
import Canon.Manifold.Orientation.ModelChange
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Sides of a separating annulus

The surface is capped by a disc; the annulus without its two end circles becomes a smooth band of
the closed surface, whose core still separates.  So a surface of type `(g, 1, 0)` is cut by the
core of a separating annulus into a piece of type `(h, 1, 0)` and a piece of type `(k, 2, 0)`,
`h + k = g`, the latter holding the boundary circle.

## Main results

* `StableMappingClass.exists_band_of_annulus`: the band of an embedded annulus.
* `StableMappingClass.exists_sides_of_annulus`: the two sides.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

open Surface Surface.FiniteOrderSimple

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

omit [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- An annulus embedded in a surface, followed by an immersion into a boundaryless surface, gives
there a band over `Circle × ℝ`: its points at height `s` are those at height `sigmoid s`. -/
theorem exists_band_of_annulus {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {e : Circle × Icc (0 : ℝ) 1 → S} (he : Injective e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e)
    (hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) e p))
    {ι : S → M} (hι : Injective ι) (hιs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ι)
    (hιb : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ι x)) :
    ∃ (U : TopologicalSpace.Opens M) (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U),
      ∀ p, annulusMap Ψ p = ι (e (p.1, unitInterval.sigmoid p.2)) := by
  let k : Circle × ℝ → Circle × Icc (0 : ℝ) 1 := fun p => (p.1, unitInterval.sigmoid p.2)
  have hk : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡∂ 1)) ∞ k := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞
        (Set.projIcc (0 : ℝ) 1 zero_le_one ∘ Real.sigmoid) :=
      contMDiffOn_projIcc.comp_contMDiff (contDiff_sigmoid.of_le le_top).contMDiff
        fun s => ⟨Real.sigmoid_nonneg s, Real.sigmoid_le_one s⟩
    have h2 : Set.projIcc (0 : ℝ) 1 zero_le_one ∘ Real.sigmoid = unitInterval.sigmoid :=
      funext fun s => Set.projIcc_of_mem _ ⟨Real.sigmoid_nonneg s, Real.sigmoid_le_one s⟩
    rw [h2] at h1
    exact contMDiff_fst.prodMk (h1.comp contMDiff_snd)
  have hkint : ∀ p, ((𝓡 1).prod (𝓡∂ 1)).IsInteriorPoint (k p) := fun p =>
    AnnulusExtension.isInteriorPoint_annulus (Real.sigmoid_pos _) (Real.sigmoid_lt_one _)
  have hkb : ∀ p, Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡∂ 1)) k p) := by
    intro p
    let logit : Circle × Icc (0 : ℝ) 1 → Circle × ℝ := fun q =>
      (q.1, -Real.log ((q.2 : ℝ)⁻¹ - 1))
    have hpos : ∀ {t : ℝ}, 0 < t → t < 1 → 0 < t⁻¹ - 1 := fun h0 h1 => by
      have := (one_lt_inv₀ h0).2 h1
      linarith
    have hl : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) logit (k p) := by
      have h0 : (0 : ℝ) < ((k p).2 : ℝ) := Real.sigmoid_pos _
      have h1 : ((k p).2 : ℝ) < 1 := Real.sigmoid_lt_one _
      have hval : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ)
          (fun q : Circle × Icc (0 : ℝ) 1 => (q.2 : ℝ)) (k p) :=
        ((contMDiff_subtypeVal_Icc (n := ∞)).comp contMDiff_snd).mdifferentiable (by simp) _
      have hd : DifferentiableAt ℝ (fun t : ℝ => -Real.log (t⁻¹ - 1)) ((k p).2 : ℝ) :=
        (((differentiableAt_inv h0.ne').sub_const 1).log (hpos h0 h1).ne').neg
      exact (mdifferentiableAt_fst).prodMk (MDifferentiableAt.comp
        (g := fun t : ℝ => -Real.log (t⁻¹ - 1)) (k p) hd.mdifferentiableAt hval)
    refine Manifold.bijective_mfderiv_of_inverse (hk.mdifferentiable (by simp) p) hl
      (Filter.Eventually.of_forall fun q => ?_) ?_
    · refine Prod.ext rfl ?_
      show -Real.log ((Real.sigmoid q.2)⁻¹ - 1) = q.2
      simp [Real.sigmoid_def]
    · have hopen : IsOpen {q : Circle × Icc (0 : ℝ) 1 | 0 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 1} :=
        (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
          (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
      filter_upwards [hopen.mem_nhds
        (show k p ∈ _ from ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩)] with q hq
      refine Prod.ext rfl (Subtype.ext ?_)
      show Real.sigmoid (-Real.log ((q.2 : ℝ)⁻¹ - 1)) = q.2
      rw [Real.sigmoid_def, neg_neg, Real.exp_log (hpos hq.1 hq.2)]
      simp
  let j : Circle × ℝ → M := fun p => ι (e (k p))
  have hj : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ j := hιs.comp (hsm.comp hk)
  have hjb : ∀ p, Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) j p) := by
    intro p
    have hek := (hsm.comp hk).mdifferentiable (by simp) p
    show Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) (ι ∘ (e ∘ k)) p)
    rw [mfderiv_comp p (hιs.mdifferentiable (by simp) _) hek,
      mfderiv_comp p (hsm.mdifferentiable (by simp) _) (hk.mdifferentiable (by simp) p)]
    exact (hιb _).comp ((hbij _).comp (hkb p))
  have hloc : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ j := fun p =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun q => hj q) (hjb p)
  let U : TopologicalSpace.Opens M := ⟨range j, hloc.isOpen_range⟩
  let r : Circle × ℝ → U := fun p => ⟨j p, mem_range_self p⟩
  have hr : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ r := fun p =>
    Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
      (Manifold.isLocalDiffeomorph_subtype_val U (r p))
      (hloc p) ((hj.continuous.subtype_mk _).continuousAt)
  have hrb : Bijective r := by
    refine ⟨fun p q hpq => ?_, ?_⟩
    · have := he (hι (congrArg Subtype.val hpq))
      exact Prod.ext (Prod.mk.inj this).1 (unitInterval.sigmoid_injective (Prod.mk.inj this).2)
    · rintro ⟨_, p, rfl⟩
      exact ⟨p, rfl⟩
  exact ⟨U, hr.diffeomorphOfBijective hrb, fun p => rfl⟩

omit [T2Space S] in
/-- **The sides of a separating annulus.**  The core cuts a surface of type `(g, 1, 0)` into
closed pieces `A` of type `(h, 1, 0)` and `B` of type `(k, 2, 0)` with `h + k = g`, meeting in the
core, one half of the annulus in each, the boundary of the surface in `B` off `A`. -/
theorem exists_sides_of_annulus {g : ℕ} (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : IsOfType S g 1 0) {e : Circle × Icc (0 : ℝ) 1 → S} (he : Injective e)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e)
    (hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) e p))
    (hsep : ¬ IsPreconnected (e '' {p | (p.2 : ℝ) = 1 / 2})ᶜ) :
    ∃ (h k : ℕ) (A B : Set S) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ h + k = g ∧ IsClosed A ∧ IsClosed B ∧
      A ∪ B = univ ∧ A ∩ B = e '' {p | (p.2 : ℝ) = 1 / 2} ∧
      (∀ p, ((e p ∈ A ↔ σ * ((p.2 : ℝ) - 1 / 2) ≤ 0) ∧
        (e p ∈ B ↔ 0 ≤ σ * ((p.2 : ℝ) - 1 / 2)))) ∧
      IsOfType ↥A h 1 0 ∧ IsOfType ↥B k 2 0 ∧
      (∀ x : ↥A, (x : S) ∈ e '' {p | (p.2 : ℝ) = 1 / 2} → ¬ IsPlanarAt x) ∧
      (∀ x : ↥B, (x : S) ∈ e '' {p | (p.2 : ℝ) = 1 / 2} ∪ (𝓡∂ 2).boundary S → ¬ IsPlanarAt x) ∧
      (∀ x ∈ (𝓡∂ 2).boundary S, x ∉ A) ∧
      IsOpen (e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}) := by
  classical
  have hcS : CompactSpace S := hS.compactSpace
  obtain ⟨std⟩ := nonempty_homeomorph_closedModel_standard g
  have : ConnectedSpace (Canon.HandlebodyProfile.Surface g) :=
    have : ConnectedSpace ↥(standard g) :=
      (isOfType_of_homeomorph_standard (Homeomorph.refl ↥(standard g))).connectedSpace
    std.symm.surjective.connectedSpace std.symm.continuous
  obtain ⟨p₀⟩ : Nonempty (Canon.HandlebodyProfile.Surface g) := inferInstance
  obtain ⟨ι, d, hιs, hιi, hιb, -, hd, -, hιr, hιbd⟩ :=
    QuantumRep.exists_capping_closedModel o hS (fun _ => p₀) (fun a b _ => Subsingleton.elim a b)
      (fun _ => univ) fun _ => ⟨isOpen_univ, mem_univ _⟩
  -- the closed surface over the half-space
  let M := Manifold.OverHalfSpace 2 (Canon.HandlebodyProfile.Surface g)
  let T := Manifold.OverHalfSpace.diffeomorph 2 (Canon.HandlebodyProfile.Surface g) ∞
  have hTb : ∀ x, Bijective (mfderiv (𝓡 2) (𝓡∂ 2) T x) := fun x =>
    (T.isLocalDiffeomorph x).bijective_mfderiv (by simp)
  have : CompactSpace M := T.toHomeomorph.compactSpace
  have : ConnectedSpace M := T.surjective.connectedSpace T.continuous
  have : T2Space M := T.toHomeomorph.t2Space
  let oM : Manifold.Orientation (𝓡∂ 2) M :=
    Manifold.OverHalfSpace.orientation 2 (QuantumRep.closedModelOrientation g)
  let ι' : S → M := T ∘ ι
  have hι'i : Injective ι' := T.injective.comp hιi
  have hι' : IsEmbedding ι' :=
    ((T.continuous.comp hιs.continuous).isClosedEmbedding hι'i).isEmbedding
  let d' : EuclideanSpace ℝ (Fin 2) → M := T ∘ d 0
  have hd's : ContMDiff (𝓡 2) (𝓡∂ 2) ∞ d' := T.contMDiff.comp (hd 0).1
  have hd'b : ∀ z, Bijective (mfderiv (𝓡 2) (𝓡∂ 2) d' z) := fun z => by
    rw [mfderiv_comp z (T.mdifferentiable (by simp) _) ((hd 0).1.mdifferentiable (by simp) z)]
    exact (hTb _).comp ((hd 0).2.2.1 z)
  have hd' : IsOpenEmbedding d' :=
    .of_continuous_injective_isOpenMap hd's.continuous (T.injective.comp (hd 0).2.1)
      (IsLocalDiffeomorph.isOpenMap fun z => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
        (n := ∞) (by simp) BoundarylessManifold.isInteriorPoint
        (Filter.Eventually.of_forall fun y => hd's y) (hd'b z))
  have hone : ∀ s : Set (EuclideanSpace ℝ (Fin 2)), (⋃ i : Fin 1, d i '' s) = d 0 '' s :=
    fun s => by ext; simp [Fin.exists_fin_one]
  have hι'r : range ι' = (d' '' ball 0 1)ᶜ := by
    rw [range_comp, hιr, hone, Set.image_compl_eq (show Bijective (T : _ → M) from T.bijective),
      ← image_comp]
  have hι'bd : ∀ x, x ∈ (𝓡∂ 2).boundary S ↔ ι' x ∈ d' '' sphere 0 1 := by
    intro x
    rw [show d' '' sphere 0 1 = T '' (d 0 '' sphere 0 1) from image_comp _ _ _, ← hone, ← hιbd,
      ← image_comp]
    exact (hι'i.mem_set_image).symm
  obtain ⟨U, Ψ, hΨ⟩ := exists_band_of_annulus he hsm hbij hι'i (T.contMDiff.comp hιs) fun x => by
    rw [mfderiv_comp x (T.mdifferentiable (by simp) _) (hιs.mdifferentiable (by simp) x)]
    exact (hTb _).comp (hιb x)
  have hsig0 : (unitInterval.sigmoid 0 : ℝ) = 1 / 2 := by
    show Real.sigmoid 0 = _
    rw [Real.sigmoid_zero, one_div]
  have hcore : core Ψ = ι' '' (e '' {p | (p.2 : ℝ) = 1 / 2}) := by
    ext y
    constructor
    · rintro ⟨⟨z, s⟩, hs, rfl⟩
      obtain rfl : s = 0 := hs
      exact ⟨_, ⟨(z, unitInterval.sigmoid 0), hsig0, rfl⟩, (hΨ (z, 0)).symm⟩
    · rintro ⟨-, ⟨⟨z, t⟩, ht, rfl⟩, rfl⟩
      refine ⟨(z, 0), rfl, ?_⟩
      rw [hΨ]
      exact congrArg (fun u => ι' (e (z, u))) (Subtype.ext (hsig0.trans ht.symm))
  have hcpre : ι' ⁻¹' core Ψ = e '' {p | (p.2 : ℝ) = 1 / 2} := by
    rw [hcore, preimage_image_eq _ hι'i]
  -- the interior points of the annulus are interior points
  have hint : ∀ p : Circle × Icc (0 : ℝ) 1, 0 < (p.2 : ℝ) → (p.2 : ℝ) < 1 →
      e p ∉ (𝓡∂ 2).boundary S := by
    intro p h0 h1 hb
    have hloc := AnnulusExtension.isLocalDiffeomorphAt_of_isInteriorPoint hsm
      (AnnulusExtension.isInteriorPoint_annulus h0 h1) (hbij p)
    exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
      ((hloc.isInteriorPoint_iff (by simp)).1 (AnnulusExtension.isInteriorPoint_annulus h0 h1))
  have hdisc : Disjoint (d' '' closedBall 0 1) (core Ψ) := by
    rw [hcore, disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨x, hx, hxv⟩
    rw [← ball_union_sphere] at hv
    rcases hv with hv | hv
    · exact (hι'r.subset (mem_range_self x)) ⟨v, hv, hxv.symm⟩
    · obtain ⟨p, hp, rfl⟩ := hx
      have hp' : (p.2 : ℝ) = 1 / 2 := hp
      exact hint p (by rw [hp']; norm_num) (by rw [hp']; norm_num)
        ((hι'bd _).2 ⟨v, hv, hxv.symm⟩)
  have hsep' : ¬ IsPreconnected (core Ψ)ᶜ := by
    intro hM
    refine hsep (isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv hcov hdis => ?_)
    obtain ⟨u', hu', rfl⟩ := isOpen_induced_iff.1 (hι'.eq_induced ▸ hu)
    obtain ⟨v', hv', rfl⟩ := isOpen_induced_iff.1 (hι'.eq_induced ▸ hv)
    have key : ∀ w w' : Set M, IsOpen w → IsOpen w' →
        (e '' {p | (p.2 : ℝ) = 1 / 2})ᶜ ⊆ ι' ⁻¹' w ∪ ι' ⁻¹' w' →
        (e '' {p | (p.2 : ℝ) = 1 / 2})ᶜ ∩ (ι' ⁻¹' w ∩ ι' ⁻¹' w') = ∅ →
        (d' '' sphere 0 1 ⊆ w) → (e '' {p | (p.2 : ℝ) = 1 / 2})ᶜ ⊆ ι' ⁻¹' w := by
      intro w w' hw hw' hc hdj hsph y hy
      by_contra hyw
      have hyw' : ι' y ∈ w' := (hc hy).resolve_left hyw
      have hys : ι' y ∉ d' '' closedBall 0 1 := by
        rintro ⟨v, hv, hvy⟩
        rw [← ball_union_sphere] at hv
        rcases hv with hv | hv
        · exact (hι'r.subset (mem_range_self y)) ⟨v, hv, hvy⟩
        · exact hyw (hsph ⟨v, hv, hvy⟩ : ι' y ∈ w)
      have hcomp : (core Ψ)ᶜ ⊆ (w ∪ d' '' ball 0 1) ∪ (w' \ d' '' closedBall 0 1) := by
        intro x hx
        by_cases hxb : x ∈ d' '' ball 0 1
        · exact Or.inl (Or.inr hxb)
        obtain ⟨z, rfl⟩ : x ∈ range ι' := by rw [hι'r]; exact hxb
        have hz : z ∈ (e '' {p | (p.2 : ℝ) = 1 / 2})ᶜ := fun hz => hx (hcpre.symm ▸ hz :)
        by_cases hzw : ι' z ∈ w
        · exact Or.inl (Or.inl hzw)
        refine Or.inr ⟨(hc hz).resolve_left hzw, ?_⟩
        rintro ⟨v, hv, hvz⟩
        rw [← ball_union_sphere] at hv
        rcases hv with hv | hv
        · exact hxb ⟨v, hv, hvz⟩
        · exact hzw (hsph ⟨v, hv, hvz⟩)
      have hopen1 : IsOpen (w ∪ d' '' ball 0 1) := hw.union (hd'.isOpenMap _ isOpen_ball)
      have hopen2 : IsOpen (w' \ d' '' closedBall 0 1) :=
        hw'.sdiff ((isCompact_closedBall _ _).image hd'.continuous).isClosed
      have hempty : (core Ψ)ᶜ ∩ ((w ∪ d' '' ball 0 1) ∩ (w' \ d' '' closedBall 0 1)) = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => ?_
        obtain ⟨hxc, hxw, hxw', hxb⟩ := hx
        have hxb' : x ∉ d' '' ball 0 1 := fun h => hxb (image_mono ball_subset_closedBall h)
        obtain ⟨z, rfl⟩ : x ∈ range ι' := by rw [hι'r]; exact hxb'
        refine (eq_empty_iff_forall_notMem.1 hdj) z ⟨fun hz => hxc (hcpre.symm ▸ hz :), ?_⟩
        exact ⟨hxw.resolve_right hxb', hxw'⟩
      rcases isPreconnected_iff_subset_of_disjoint.1 hM _ _ hopen1 hopen2 hcomp hempty with h | h
      · have hy' : ι' y ∈ (core Ψ)ᶜ := fun h' => hy ((Set.ext_iff.1 hcpre y).1 h')
        rcases h hy' with h' | h'
        · exact hyw h'
        · exact hys (image_mono ball_subset_closedBall h')
      · have hc0 : d' 0 ∈ (core Ψ)ᶜ := fun h' =>
          disjoint_left.1 hdisc ⟨0, mem_closedBall_self zero_le_one, rfl⟩ h'
        exact (h hc0).2 ⟨0, mem_closedBall_self zero_le_one, rfl⟩
    have hsphc : IsPreconnected (d' '' sphere 0 1) :=
      (isConnected_sphere (Module.lt_rank_of_lt_finrank (by simp))
        (0 : EuclideanSpace ℝ (Fin 2)) zero_le_one).isPreconnected.image
        d' hd'.continuous.continuousOn
    have hsphS : ∀ x ∈ d' '' sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ∃ z, z ∈ (e '' {p | (p.2 : ℝ) = 1 / 2})ᶜ ∧ ι' z = x := by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨z, hz⟩ : d' v ∈ range ι' := by
        rw [hι'r]
        rintro ⟨w, hw, hwv⟩
        rw [hd'.injective hwv, mem_ball_zero_iff] at hw
        exact hw.ne (mem_sphere_zero_iff_norm.1 hv)
      refine ⟨z, fun hzc => disjoint_left.1 hdisc ⟨v, sphere_subset_closedBall hv, rfl⟩ ?_, hz⟩
      rw [hcore]
      exact ⟨z, hzc, hz⟩
    rcases isPreconnected_iff_subset_of_disjoint.1 hsphc u' v' hu' hv'
      (fun x hx => by obtain ⟨z, hz, rfl⟩ := hsphS x hx; exact hcov hz)
      (eq_empty_of_forall_notMem fun x hx => by
        obtain ⟨z, hz, rfl⟩ := hsphS x hx.1
        exact (eq_empty_iff_forall_notMem.1 hdis) z ⟨hz, hx.2⟩) with h | h
    · exact Or.inl (key u' v' hu' hv' hcov hdis h)
    · exact Or.inr (key v' u' hv' hu' (by rwa [union_comm])
        (by rwa [inter_comm (ι' ⁻¹' v')]) h)
  obtain ⟨h, k, A, B, σ, hσ, htype, hA, hB, hAB, hcap, hside, hAt, hBt, hpA, hpB, hrim⟩ :=
    exists_sides_of_capped oM hsep' hι' hd' hι'r hdisc
  rw [hcpre] at hcap
  have hgenus : h + k = g := by
    have hM : IsOfType M g 0 0 :=
      (isOfType_of_homeomorph_standard std).of_homeomorph T.toHomeomorph
    exact htype.genus_unique hM
  have hin : ∀ p : Circle × Icc (0 : ℝ) 1, 0 < (p.2 : ℝ) → (p.2 : ℝ) < 1 →
      (e p ∈ A ↔ σ * ((p.2 : ℝ) - 1 / 2) ≤ 0) ∧ (e p ∈ B ↔ 0 ≤ σ * ((p.2 : ℝ) - 1 / 2)) := by
    intro p h0 h1
    obtain ⟨s, hs⟩ : (p.2 : ℝ) ∈ range Real.sigmoid := by
      rw [Real.range_sigmoid]
      exact ⟨h0, h1⟩
    have hpe : ι' (e p) = annulusMap Ψ (p.1, s) := by
      rw [hΨ]
      exact congrArg (fun u => ι' (e (p.1, u))) (Subtype.ext hs.symm)
    have hsgn : (σ * s ≤ 0 ↔ σ * ((p.2 : ℝ) - 1 / 2) ≤ 0) ∧
        (0 ≤ σ * s ↔ 0 ≤ σ * ((p.2 : ℝ) - 1 / 2)) := by
      have h2 : Real.sigmoid 0 = 1 / 2 := by rw [Real.sigmoid_zero, one_div]
      have h3 : s ≤ 0 ↔ (p.2 : ℝ) - 1 / 2 ≤ 0 := by
        rw [← hs, sub_nonpos, ← h2, Real.sigmoid_le_iff]
      have h4 : 0 ≤ s ↔ 0 ≤ (p.2 : ℝ) - 1 / 2 := by
        rw [← hs, sub_nonneg, ← h2, Real.sigmoid_le_iff]
      rcases hσ with rfl | rfl
      · simpa only [one_mul] using ⟨h3, h4⟩
      · simpa only [neg_one_mul, neg_nonpos, neg_nonneg] using ⟨h4, h3⟩
    exact ⟨(hside _ _ hpe).1.trans hsgn.1, (hside _ _ hpe).2.trans hsgn.2⟩
  have hclosure : ∀ (L : Set S), IsClosed L → ∀ {a b : ℝ}, a < b → 0 ≤ a → b ≤ 1 →
      (∀ p : Circle × Icc (0 : ℝ) 1, a < (p.2 : ℝ) → (p.2 : ℝ) < b → e p ∈ L) →
      ∀ p : Circle × Icc (0 : ℝ) 1, a ≤ (p.2 : ℝ) → (p.2 : ℝ) ≤ b → e p ∈ L := by
    intro L hL a b hab ha hb h p hpa hpb
    have hp : (p.2 : ℝ) ∈ closure (Ioo a b) := by
      rw [closure_Ioo hab.ne]
      exact ⟨hpa, hpb⟩
    let f : ℝ → S := fun t => e (p.1, Set.projIcc 0 1 zero_le_one t)
    have hf : Continuous f := hsm.continuous.comp (by fun_prop)
    have : f (p.2 : ℝ) ∈ L := by
      refine closure_minimal ?_ (hL.preimage hf) hp
      intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
      show e (p.1, Set.projIcc 0 1 zero_le_one t) ∈ L
      rw [Set.projIcc_of_mem _ ht']
      exact h _ ht.1 ht.2
    simpa [f] using this
  have hall : ∀ p : Circle × Icc (0 : ℝ) 1,
      (e p ∈ A ↔ σ * ((p.2 : ℝ) - 1 / 2) ≤ 0) ∧ (e p ∈ B ↔ 0 ≤ σ * ((p.2 : ℝ) - 1 / 2)) := by
    intro p
    have hAmem : σ * ((p.2 : ℝ) - 1 / 2) ≤ 0 → e p ∈ A := by
      rcases hσ with rfl | rfl <;> intro hp
      · exact hclosure A hA (a := 0) (b := 1 / 2) (by norm_num) le_rfl (by norm_num)
          (fun q h0 h1 => (hin q h0 (by linarith)).1.2 (by linarith)) p p.2.2.1 (by linarith)
      · exact hclosure A hA (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) le_rfl
          (fun q h0 h1 => (hin q (by linarith) h1).1.2 (by linarith)) p (by linarith) p.2.2.2
    have hBmem : 0 ≤ σ * ((p.2 : ℝ) - 1 / 2) → e p ∈ B := by
      rcases hσ with rfl | rfl <;> intro hp
      · exact hclosure B hB (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) le_rfl
          (fun q h0 h1 => (hin q (by linarith) h1).2.2 (by linarith)) p (by linarith) p.2.2.2
      · exact hclosure B hB (a := 0) (b := 1 / 2) (by norm_num) le_rfl (by norm_num)
          (fun q h0 h1 => (hin q h0 (by linarith)).2.2 (by linarith)) p p.2.2.1 (by linarith)
    have hboth : e p ∈ A → e p ∈ B → σ * ((p.2 : ℝ) - 1 / 2) = 0 := by
      intro ha hb
      obtain ⟨q, hq, hqp⟩ := hcap.subset ⟨ha, hb⟩
      have hq' : (q.2 : ℝ) = 1 / 2 := hq
      rw [← he hqp, hq', sub_self, mul_zero]
    refine ⟨⟨fun ha => ?_, hAmem⟩, ⟨fun hb => ?_, hBmem⟩⟩
    · by_contra h'
      exact h' (hboth ha (hBmem (not_le.1 h').le)).le
    · by_contra h'
      exact h' (hboth (hAmem (not_le.1 h').le) hb).ge
  refine ⟨h, k, A, B, σ, hσ, hgenus, hA, hB, hAB, hcap, hall, hAt, hBt,
    fun x hx => hpA x ((Set.ext_iff.1 hcpre x).2 hx), fun x hx => hpB x ?_,
    fun x hx => hrim x ((hι'bd x).1 hx), ?_⟩
  · exact hx.imp (Set.ext_iff.1 hcpre _).2 (fun hx => (hι'bd _).1 hx)
  · have : e '' {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} = ι' ⁻¹' (U : Set M) := by
      ext x
      constructor
      · rintro ⟨p, ⟨h0, h1⟩, rfl⟩
        obtain ⟨s, hs⟩ : (p.2 : ℝ) ∈ range Real.sigmoid := by
          rw [Real.range_sigmoid]
          exact ⟨h0, h1⟩
        have : annulusMap Ψ (p.1, s) = ι' (e p) := by
          rw [hΨ]
          exact congrArg (fun u => ι' (e (p.1, u))) (Subtype.ext hs)
        show ι' (e p) ∈ U
        rw [← this]
        exact Subtype.coe_prop _
      · intro hx
        have h1 : annulusMap Ψ (Ψ.symm ⟨ι' x, hx⟩) = ι' x :=
          congrArg Subtype.val (Ψ.apply_symm_apply _)
        rw [hΨ] at h1
        exact ⟨_, ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩, hι'i h1⟩
    rw [this]
    exact U.isOpen.preimage hι'.continuous

end StableMappingClass
