/-
Tests and examples for Heegaard splittings of the 3-sphere with a collar.
-/
import Canon.WRT.HeegaardSplitting
import Canon.WRT.BHMVSpace
import Canon.Lemmas.Analysis.AbsPow
import Canon.Lemmas.WRT.CliffordSplitting
import Canon.Lemmas.WRT.HeegaardSplitting
import Canon.Lemmas.WRT.HeegaardConstruction
import Canon.Lemmas.WRT.SphereSplitting
import Canon.Lemmas.Manifold3.HeegaardEmbedding
import Canon.Lemmas.Manifold3.HeegaardGluing
import Canon.Lemmas.Skein.HeightMirror
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Topology.NotHomeomorph

/-!
# Tests for Heegaard splittings of the 3-sphere with a collar

* What the laws of a splitting `s : WRT.HeegaardSplitting oF g` give: the two-sided collar
  separates the interiors of the two handlebodies, a point of the collar lying in the first
  exactly at negative heights, in the second exactly at positive heights and on the Heegaard
  surface exactly at the height `0`; the level `0` of the collar is a homeomorphism of `F` onto
  the Heegaard surface, so that `F` is a closed connected surface of genus `g`, of dimension
  two; the two sides carry the only orientations for which their inclusions in the sphere
  preserve orientation; the collar of the first handlebody fills the part of the two-sided
  collar between the heights `-1` and `0`, and approaches the Heegaard surface as the height
  grows; the collar fixes the orientation of the sphere; the collar of the boundary in the
  first handlebody preserves the orientation of the sphere and its mirror image in the second
  handlebody reverses it; through `φ₁` the heights in `(-1, 0]` are an open embedded tubular
  neighbourhood of the boundary surface in the standard handlebody.
* The two handlebodies: the open sets `lower` and `upper` are their interiors; the two
  embeddings send the interior of the standard handlebody into them and its boundary surface
  onto the level `0` of the collar, and the gluing map is the only homeomorphism relating the
  two there; the sphere is the space of two handlebodies glued by the gluing map, and any
  homeomorphism of such a glued space with the sphere gives the laws back; the two handlebodies
  are different and neither is the whole sphere; and two embeddings of the standard handlebody
  which cover the sphere and meet exactly along the images of the boundary surface give a
  splitting.
* Examples: the two hemispheres of the 3-sphere with an explicit two-sided collar of the
  equator, a splitting of genus zero along the 2-sphere; the two solid tori bounded by the
  Clifford torus with an explicit two-sided collar of the torus, a splitting of genus one along
  the torus.
* What is not a splitting: the Clifford collar with the two solid tori exchanged; the Clifford
  collar bent by a change of heights of a finite class; the torus as the surface of a splitting
  of genus zero; the 2-sphere as the surface of a splitting of genus one.
-/

namespace WRT

namespace HeegaardSplittingSanity

open scoped Manifold ContDiff
open Skein Set

noncomputable section

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-! ### The laws of a splitting -/

/-- **The orientations of the two sides**: the interior of each handlebody carries the only
orientation for which its inclusion in the sphere preserves orientation. -/
theorem orientation_unique (s : HeegaardSplitting oF g) :
    (∀ o : Manifold.Orientation (𝓡 3) s.lower,
      o.Preserves s.orientation Subtype.val ↔ o = s.lowerOrientation) ∧
    ∀ o : Manifold.Orientation (𝓡 3) s.upper,
      o.Preserves s.orientation Subtype.val ↔ o = s.upperOrientation :=
  ⟨fun _ => ⟨Manifold.Orientation.eq_restrictOpens_of_preserves,
      fun h => h ▸ Manifold.Orientation.restrictOpens_preserves _ _⟩,
    fun _ => ⟨Manifold.Orientation.eq_restrictOpens_of_preserves,
      fun h => h ▸ Manifold.Orientation.restrictOpens_preserves _ _⟩⟩

/-- **The sides of the collar**: a point of the two-sided collar lies in the interior of the
first handlebody exactly at negative heights, in the interior of the second exactly at positive
heights, and on the Heegaard surface exactly at the height `0`; the two interiors are
disjoint. -/
theorem bicollar_mem_iff (s : HeegaardSplitting oF g) (p : F) (t : ℝ) :
    (s.bicollar (p, t) ∈ s.lower ↔ t < 0) ∧ (s.bicollar (p, t) ∈ s.upper ↔ 0 < t) ∧
      (s.bicollar (p, t) ∈ ((s.lower : Set _) ∪ s.upper)ᶜ ↔ t = 0) ∧
      Disjoint (s.lower : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) s.upper := by
  have h := IsSplittingCollar.of_isHeegaardSplitting s.isHeegaardSplitting s.isLocalDiffeomorph
    s.injective s.preserves s.image_zero s.mem_lower s.mem_upper
  have h1 := h.mem_left_iff p t
  have h2 := h.mem_right_iff p t
  refine ⟨h1, h2, ?_, h.disjoint⟩
  rw [Set.mem_compl_iff, Set.mem_union, SetLike.mem_coe, SetLike.mem_coe, h1, h2]
  constructor
  · intro h
    by_contra hne
    exact h (lt_or_gt_of_ne hne)
  · rintro rfl
    simp

/-- **The Heegaard surface is the surface `F`**: the level `0` of the two-sided collar is a
homeomorphism of `F` onto the common part of the two closed handlebodies, the complement of the
two interiors; so `F` is compact and connected, and it is homeomorphic to the standard closed
surface of genus `g`. -/
theorem exists_homeomorph_heegaardSurface (s : HeegaardSplitting oF g) :
    (∃ e : F ≃ₜ ((s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ∩
        (s.lower : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ : Set _),
      ∀ p, (e p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = s.bicollar (p, 0)) ∧
    CompactSpace F ∧ ConnectedSpace F ∧ Nonempty (F ≃ₜ Surface.standard g) :=
  ⟨exists_homeomorph_inter_of_bicollar s.isLocalDiffeomorph s.injective s.image_zero,
    compactSpace_of_bicollar s.isHeegaardSplitting s.isLocalDiffeomorph s.injective
      s.image_zero⟩

/-- **The surface has dimension two**: its model vector space has dimension two, since the
two-sided collar is a local diffeomorphism of the thickened surface into the 3-sphere. -/
theorem finrank_eq_two (s : HeegaardSplitting oF g) : Module.finrank ℝ E₀ = 2 := by
  obtain ⟨⟨e', -⟩, -⟩ := exists_homeomorph_heegaardSurface s
  obtain ⟨x, hx⟩ := s.isHeegaardSplitting.inter_nonempty
  have e : (E₀ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    s.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by norm_num) (e'.symm ⟨x, hx⟩, 0)
  have h := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin] at h
  omega

/-- **The collar of the first handlebody**: the point `(p, t)` of the thickened surface goes to
the point of the two-sided collar at the height `-1 / (1 + eᵗ)`; the collar is injective and
fills the part of the two-sided collar strictly between the heights `-1` and `0`. -/
theorem collar_apply (s : HeegaardSplitting oF g) :
    (∀ p t, (s.collar (p, t) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      s.bicollar (p, -1 / (1 + Real.exp t))) ∧
    Function.Injective s.collar ∧
    Subtype.val '' Set.range s.collar = s.bicollar '' (Set.univ ×ˢ Set.Ioo (-1) 0) := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · rintro ⟨p, t⟩ ⟨p', t'⟩ h
    have h1 := s.injective (congrArg Subtype.val h)
    rw [Prod.mk.injEq] at h1
    rw [Prod.mk.injEq]
    exact ⟨h1.1, isReparam_lowerCollar.strictMono.injective h1.2⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨⟨p, t⟩, rfl⟩, rfl⟩
      exact ⟨(p, lowerCollar t), ⟨Set.mem_univ _, neg_one_lt_lowerCollar t, lowerCollar_neg t⟩,
        rfl⟩
    · rintro ⟨⟨p, t⟩, ⟨-, h1, h2⟩, rfl⟩
      obtain ⟨t', rfl⟩ := exists_lowerCollar_eq h1 h2
      exact ⟨s.collar (p, t'), ⟨(p, t'), rfl⟩, rfl⟩

/-- **The direction of the collar**: as the height `t` grows, the point of the collar of the
first handlebody over `p` tends to the point `bicollar (p, 0)` of the Heegaard surface, and as
`t` decreases it tends to the point of the two-sided collar at the height `-1`. -/
theorem tendsto_collar (s : HeegaardSplitting oF g) (p : F) :
    Filter.Tendsto
        (fun t : ℝ => (s.collar (p, t) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        Filter.atTop (nhds (s.bicollar (p, 0))) ∧
      Filter.Tendsto
        (fun t : ℝ => (s.collar (p, t) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        Filter.atBot (nhds (s.bicollar (p, -1))) := by
  have hc : Continuous s.bicollar := s.isLocalDiffeomorph.contMDiff.continuous
  have h1 : Filter.Tendsto (fun t : ℝ => -1 / (1 + Real.exp t)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_left _ 1 Real.tendsto_exp_atTop)
  have h2 : Filter.Tendsto (fun t : ℝ => -1 / (1 + Real.exp t)) Filter.atBot (nhds (-1)) := by
    have h : Filter.Tendsto (fun t : ℝ => -1 / (1 + Real.exp t)) Filter.atBot
        (nhds (-1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add Real.tendsto_exp_atBot) (by norm_num)
    simpa using h
  exact ⟨(hc.tendsto (p, 0)).comp (tendsto_const_nhds.prodMk_nhds h1),
    (hc.tendsto (p, -1)).comp (tendsto_const_nhds.prodMk_nhds h2)⟩

/-- **The tubular neighbourhood of the boundary of the first copy**: through `φ₁` the heights in
`(-1, 0]` of the two-sided collar are one embedding of `F × (-1, 0]` in the standard handlebody,
the height `0` going onto the boundary surface, with image open in the handlebody. -/
theorem exists_tubular (s : HeegaardSplitting oF g) :
    ∃ i : F × Set.Ioc (-1 : ℝ) 0 → Manifold3.handlebody g,
      (∀ q, s.fstEmbedding (i q) = s.bicollar (q.1, q.2)) ∧ Topology.IsEmbedding i ∧
      IsOpen (Set.range i) ∧
      {x : Manifold3.handlebody g | (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)} =
        i '' {q | (q.2 : ℝ) = 0} := by
  have hmem : ∀ q : F × Set.Ioc (-1 : ℝ) 0, ∃ x, s.fstEmbedding x = s.bicollar (q.1, q.2) := by
    intro q
    have : s.bicollar (q.1, q.2) ∈ Set.range s.fstEmbedding := by
      rw [s.range_fstEmbedding]
      exact fun h => not_lt.2 q.2.2.2 ((bicollar_mem_iff s q.1 q.2).2.1.1 h)
    exact this
  choose i hi using hmem
  have ho : Topology.IsOpenEmbedding s.bicollar :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      s.isLocalDiffeomorph.contMDiff.continuous s.injective s.isLocalDiffeomorph.isOpenMap
  have he : Topology.IsEmbedding (s.fstEmbedding ∘ i) := by
    have h : Topology.IsEmbedding fun q : F × Set.Ioc (-1 : ℝ) 0 => s.bicollar (q.1, q.2) :=
      ho.isEmbedding.comp (Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal)
    rwa [show s.fstEmbedding ∘ i = fun q => s.bicollar (q.1, q.2) from funext hi]
  refine ⟨i, hi, (s.isEmbedding_fstEmbedding.of_comp_iff).1 he, ?_, ?_⟩
  · have hr : Set.range i = s.fstEmbedding ⁻¹' (s.bicollar '' (Set.univ ×ˢ Set.Ioo (-1) 1)) := by
      ext x
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨(q.1, q.2), ⟨trivial, q.2.2.1, q.2.2.2.trans_lt one_pos⟩, (hi q).symm⟩
      · rintro ⟨⟨p, t⟩, ⟨-, ht1, -⟩, hx⟩
        have ht : t ≤ 0 := not_lt.1 fun h => by
          have h1 : s.fstEmbedding x ∈ (s.upper : Set _)ᶜ := by
            rw [← s.range_fstEmbedding]
            exact ⟨x, rfl⟩
          exact h1 (hx ▸ s.mem_upper p t h)
        exact ⟨(p, ⟨t, ht1, ht⟩),
          s.isEmbedding_fstEmbedding.injective ((hi _).trans hx)⟩
    rw [hr]
    exact (ho.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).preimage
      s.isEmbedding_fstEmbedding.continuous
  · ext x
    rw [Set.mem_ofPred_eq, ← s.fstEmbedding_mem_range_iff, s.range_sndEmbedding, Set.mem_compl_iff,
      SetLike.mem_coe]
    constructor
    · intro h
      have h1 : s.fstEmbedding x ∈ ((s.lower : Set _) ∪ s.upper)ᶜ := by
        rintro (h2 | h2)
        · exact h h2
        · have h3 : s.fstEmbedding x ∈ (s.upper : Set _)ᶜ := by
            rw [← s.range_fstEmbedding]
            exact ⟨x, rfl⟩
          exact h3 h2
      rw [← s.image_zero] at h1
      obtain ⟨⟨p, t⟩, ⟨-, ht⟩, hx⟩ := h1
      obtain rfl : t = 0 := ht
      exact ⟨(p, ⟨0, by norm_num⟩), rfl, s.isEmbedding_fstEmbedding.injective ((hi _).trans hx)⟩
    · rintro ⟨q, hq, rfl⟩ h
      rw [hi, (bicollar_mem_iff s q.1 q.2).1] at h
      exact absurd (show (q.2 : ℝ) = 0 from hq) h.ne

/-- **The collar fixes the orientation of the sphere**: two Heegaard splittings along the same
oriented surface with the same two-sided collar have the same orientation of the 3-sphere; for
the other orientation of the sphere the collar would reverse orientation. -/
theorem orientation_eq_of_bicollar_eq {g' : ℕ} (s : HeegaardSplitting oF g)
    (s' : HeegaardSplitting oF g') (h : s.bicollar = s'.bicollar) :
    s.orientation = s'.orientation := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    s.isHeegaardSplitting.connectedSpace
  rcases Manifold.Orientation.eq_or_eq_neg s.orientation s'.orientation with h1 | h1
  · exact h1
  · exfalso
    obtain ⟨⟨e, -⟩, -⟩ := exists_homeomorph_heegaardSurface s
    obtain ⟨x, hx⟩ := s.isHeegaardSplitting.inter_nonempty
    obtain ⟨A, hA, hAo⟩ := s.preserves (e.symm ⟨x, hx⟩, 0)
    obtain ⟨A', hA', hAo'⟩ :=
      (h ▸ s'.preserves : (thickenedOrientation oF).Preserves s'.orientation s.bicollar)
        (e.symm ⟨x, hx⟩, 0)
    have hAA : A = A' := LinearEquiv.ext fun v => (hA v).trans (hA' v).symm
    subst hAA
    rw [hAo, h1] at hAo'
    exact Module.Ray.ne_neg_self _ hAo'.symm

/-- **Orientation along the collars of the boundary**: the collar of the boundary in the first
handlebody, `(p, t) ↦ bicollar (p, -1 / (1 + eᵗ))`, preserves the orientation of the sphere;
its mirror image in the second handlebody, `(p, t) ↦ bicollar (p, 1 / (1 + eᵗ))`, which also
approaches the point `bicollar (p, 0)` of the Heegaard surface as `t` grows, reverses it. -/
theorem preserves_collar_and_reverses_mirror (s : HeegaardSplitting oF g) :
    (thickenedOrientation oF).Preserves s.orientation
        (fun q : F × ℝ => s.bicollar (q.1, -1 / (1 + Real.exp q.2))) ∧
      (thickenedOrientation oF).Preserves (-s.orientation)
        (fun q : F × ℝ => s.bicollar (q.1, 1 / (1 + Real.exp q.2))) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨preserves_bicollar_comp s.isLocalDiffeomorph s.preserves isReparam_lowerCollar, ?_⟩
  have h1 := preserves_bicollar_comp s.isLocalDiffeomorph s.preserves isReparam_upperCollar
  intro q
  have h2 := preserves_heightMirror oF q
  have h3 := (h1 (heightMirror q)).neg
  have hd : MDifferentiableAt (J.prod 𝓘(ℝ, ℝ)) (𝓡 3)
      (fun q : F × ℝ => s.bicollar (q.1, upperCollar q.2)) (heightMirror q) :=
    (contMDiff_bicollar_comp s.isLocalDiffeomorph.contMDiff
      isReparam_upperCollar.1).mdifferentiableAt hn
  have h4 := h3.comp h2 hd ((contMDiff_heightMirror (I := J) (F := F)).mdifferentiableAt hn)
  have e : (fun q : F × ℝ => s.bicollar (q.1, upperCollar q.2)) ∘ heightMirror =
      fun q : F × ℝ => s.bicollar (q.1, 1 / (1 + Real.exp q.2)) := by
    funext q
    simp [heightMirror_apply, upperCollar]
  rw [e] at h4
  exact h4

/-! ### The two handlebodies -/

/-- **The open sets are the interiors of the handlebodies**: `lower` is the interior of the
first handlebody, the complement of `upper`, and `upper` is the interior of the second
handlebody, the complement of `lower`. -/
theorem interior_compl (s : HeegaardSplitting oF g) :
    interior (s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ = s.lower ∧
      interior (s.lower : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ = s.upper := by
  have h := s.isHeegaardSplitting
  constructor
  · rw [← h.range_fstEmbedding, Manifold3.IsHeegaardSplitting.interior_range_of_isEmbedding
      h.isEmbedding_sndEmbedding h.range_union_range h.sndEmbedding_mem_range_iff,
      h.range_sndEmbedding, compl_compl]
  · rw [← h.range_sndEmbedding, Manifold3.IsHeegaardSplitting.interior_range_of_isEmbedding
      h.isEmbedding_fstEmbedding (Set.union_comm _ _ ▸ h.range_union_range)
      h.fstEmbedding_mem_range_iff, h.range_fstEmbedding, compl_compl]

/-- **The two embeddings and the gluing map**: `φ₁` and `φ₂` send the interior of the standard
handlebody into the two open sides and its boundary surface onto the level `0` of the two-sided
collar, and the gluing map is the only homeomorphism `S` of the boundary surface with
`φ₂ (S x) = φ₁ x`. -/
theorem embeddings_spec (s : HeegaardSplitting oF g) :
    (∀ x, s.fstEmbedding x ∈ s.lower ↔ (x : ℂ × ℝ) ∈ interior (Manifold3.handlebody g)) ∧
      (∀ x, s.sndEmbedding x ∈ s.upper ↔ (x : ℂ × ℝ) ∈ interior (Manifold3.handlebody g)) ∧
      s.fstEmbedding '' {x | (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)} =
        s.bicollar '' (Set.univ ×ˢ {0}) ∧
      s.sndEmbedding '' {x | (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)} =
        s.bicollar '' (Set.univ ×ˢ {0}) ∧
      ∀ S : {x : Manifold3.handlebody g // (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)} ≃ₜ
          {x : Manifold3.handlebody g // (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)},
        (∀ x, s.sndEmbedding (S x) = s.fstEmbedding x) ↔ S = s.gluing := by
  have hfr : ∀ x : Manifold3.handlebody g,
      (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g) ↔
        (x : ℂ × ℝ) ∉ interior (Manifold3.handlebody g) := fun x => by
    rw [(Manifold3.isClosed_handlebody g).frontier_eq]
    exact ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩
  have key : ((s.lower : Set _) ∪ s.upper)ᶜ =
      Set.range s.fstEmbedding ∩ Set.range s.sndEmbedding := by
    rw [s.range_fstEmbedding, s.range_sndEmbedding, Set.compl_union, Set.inter_comm]
  refine ⟨fun x => ?_, fun x => ?_, ?_, ?_, fun S => ⟨fun hS => ?_, ?_⟩⟩
  · have h' := s.fstEmbedding_mem_range_iff x
    rw [s.range_sndEmbedding, hfr, Set.mem_compl_iff, SetLike.mem_coe] at h'
    exact not_iff_not.1 h'
  · have h' := s.sndEmbedding_mem_range_iff x
    rw [s.range_fstEmbedding, hfr, Set.mem_compl_iff, SetLike.mem_coe] at h'
    exact not_iff_not.1 h'
  · rw [s.image_zero, key]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Set.mem_range_self x, (s.fstEmbedding_mem_range_iff x).2 hx⟩
    · rintro ⟨⟨x, rfl⟩, hy⟩
      exact ⟨x, (s.fstEmbedding_mem_range_iff x).1 hy, rfl⟩
  · rw [s.image_zero, key]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(s.sndEmbedding_mem_range_iff x).2 hx, Set.mem_range_self x⟩
    · rintro ⟨hy, ⟨x, rfl⟩⟩
      exact ⟨x, (s.sndEmbedding_mem_range_iff x).1 hy, rfl⟩
  · exact Homeomorph.ext fun x => Subtype.ext
      (s.isEmbedding_sndEmbedding.injective ((hS x).trans (s.sndEmbedding_gluing x).symm))
  · rintro rfl
    exact s.sndEmbedding_gluing

/-- The identification which glues two copies of the standard handlebody by a homeomorphism `S`
of the boundary surface: the point `x` of the first copy goes to `S x` of the second. -/
def GlueRel (S : {x : Manifold3.handlebody g // (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)} ≃ₜ
      {x : Manifold3.handlebody g // (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)})
    (a b : Manifold3.handlebody g ⊕ Manifold3.handlebody g) : Prop :=
  ∃ x, a = Sum.inl x.1 ∧ b = Sum.inr (S x).1

/-- **The sphere is two handlebodies glued by `S`**: the space obtained from two copies of the
standard handlebody by identifying their boundary surfaces through the gluing map is homeomorphic
to the sphere, by a homeomorphism which restricts to `φ₁` and to `φ₂` on the two copies. -/
theorem exists_homeomorph_glued (s : HeegaardSplitting oF g) :
    ∃ e : Quot (GlueRel s.gluing) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ x, e (Quot.mk _ (Sum.inl x)) = s.fstEmbedding x) ∧
        ∀ x, e (Quot.mk _ (Sum.inr x)) = s.sndEmbedding x := by
  have : CompactSpace (Manifold3.handlebody g) :=
    isCompact_iff_compactSpace.1 (Manifold3.isCompact_handlebody g)
  have hr : ∀ a b, GlueRel s.gluing a b →
      Sum.elim s.fstEmbedding s.sndEmbedding a = Sum.elim s.fstEmbedding s.sndEmbedding b := by
    rintro _ _ ⟨x, rfl, rfl⟩
    exact (s.sndEmbedding_gluing x).symm
  have hmeet : ∀ x y, s.fstEmbedding x = s.sndEmbedding y →
      Quot.mk (GlueRel s.gluing) (Sum.inl x) = Quot.mk _ (Sum.inr y) := by
    intro x y h
    have hx := (s.fstEmbedding_mem_range_iff x).1 ⟨y, h.symm⟩
    have hy : ((s.gluing ⟨x, hx⟩).1 : Manifold3.handlebody g) = y :=
      s.isEmbedding_sndEmbedding.injective ((s.sndEmbedding_gluing ⟨x, hx⟩).trans h)
    exact hy ▸ Quot.sound ⟨⟨x, hx⟩, rfl, rfl⟩
  have hinj : Function.Injective (Quot.lift (Sum.elim s.fstEmbedding s.sndEmbedding) hr) := by
    rintro ⟨x | x⟩ ⟨y | y⟩ h
    · exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (s.isEmbedding_fstEmbedding.injective h)
    · exact hmeet x y h
    · exact (hmeet y x h.symm).symm
    · exact congrArg (fun z => Quot.mk _ (Sum.inr z)) (s.isEmbedding_sndEmbedding.injective h)
  have hsurj : Function.Surjective (Quot.lift (Sum.elim s.fstEmbedding s.sndEmbedding) hr) := by
    intro y
    rcases s.range_union_range.symm ▸ Set.mem_univ y with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact ⟨Quot.mk _ (Sum.inl x), hx⟩
    · exact ⟨Quot.mk _ (Sum.inr x), hx⟩
  have hc : Continuous (Quot.lift (Sum.elim s.fstEmbedding s.sndEmbedding) hr) :=
    continuous_quot_lift hr
      (s.isEmbedding_fstEmbedding.continuous.sumElim s.isEmbedding_sndEmbedding.continuous)
  exact ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩),
    fun _ => rfl, fun _ => rfl⟩

/-- **A homeomorphism of the glued space with the sphere gives the data back**: for any
homeomorphism of two copies of the standard handlebody glued by `S` onto the sphere, the
restrictions to the two copies are embeddings which cover the sphere, meet exactly along the
boundary surfaces and differ there by `S`. -/
theorem laws_of_homeomorph_glued
    (S : {x : Manifold3.handlebody g // (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)} ≃ₜ
      {x : Manifold3.handlebody g // (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)})
    (e : Quot (GlueRel S) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Topology.IsEmbedding (fun x => e (Quot.mk _ (Sum.inl x))) ∧
      Topology.IsEmbedding (fun x => e (Quot.mk _ (Sum.inr x))) ∧
      (Set.range (fun x => e (Quot.mk _ (Sum.inl x))) ∪
        Set.range fun x => e (Quot.mk _ (Sum.inr x))) = Set.univ ∧
      (∀ x, e (Quot.mk _ (Sum.inl x)) ∈ Set.range (fun y => e (Quot.mk _ (Sum.inr y))) ↔
        (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)) ∧
      (∀ y, e (Quot.mk _ (Sum.inr y)) ∈ Set.range (fun x => e (Quot.mk _ (Sum.inl x))) ↔
        (y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)) ∧
      ∀ x, e (Quot.mk _ (Sum.inr (S x).1)) = e (Quot.mk _ (Sum.inl x.1)) := by
  classical
  have : CompactSpace (Manifold3.handlebody g) :=
    isCompact_iff_compactSpace.1 (Manifold3.isCompact_handlebody g)
  obtain ⟨n, hnl, hnb, hno⟩ : ∃ n : Manifold3.handlebody g ⊕ Manifold3.handlebody g →
      Manifold3.handlebody g ⊕ Manifold3.handlebody g,
      (∀ x, n (Sum.inl x) = Sum.inl x) ∧
      (∀ (y : Manifold3.handlebody g) (hy : (y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)),
        n (Sum.inr y) = Sum.inl (S.symm ⟨y, hy⟩).1) ∧
      ∀ y : Manifold3.handlebody g, (y : ℂ × ℝ) ∉ frontier (Manifold3.handlebody g) →
        n (Sum.inr y) = Sum.inr y :=
    ⟨Sum.elim Sum.inl fun y =>
        if hy : (y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g) then Sum.inl (S.symm ⟨y, hy⟩).1
        else Sum.inr y,
      fun _ => rfl, fun _ hy => dif_pos hy, fun _ hy => dif_neg hy⟩
  have hn : ∀ a b, GlueRel S a b → n a = n b := by
    rintro _ _ ⟨x, rfl, rfl⟩
    rw [hnl, hnb _ (S x).2, Subtype.coe_eta, Homeomorph.symm_apply_apply]
  have key : ∀ a b, e (Quot.mk _ a) = e (Quot.mk _ b) → n a = n b := fun a b h =>
    congrArg (Quot.lift n hn) (e.injective h)
  have hl : Function.Injective fun x => e (Quot.mk (GlueRel S) (Sum.inl x)) := fun x y h => by
    have h' := key _ _ h
    rw [hnl, hnl] at h'
    exact Sum.inl_injective h'
  have hr : Function.Injective fun x => e (Quot.mk (GlueRel S) (Sum.inr x)) := fun x y h => by
    have h' := key _ _ h
    by_cases hx : (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)
    · by_cases hy : (y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)
      · rw [hnb x hx, hnb y hy] at h'
        exact congrArg Subtype.val (S.symm.injective (Subtype.ext (Sum.inl_injective h')))
      · rw [hnb x hx, hno y hy] at h'
        exact absurd h' Sum.inl_ne_inr
    · by_cases hy : (y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)
      · rw [hno x hx, hnb y hy] at h'
        exact absurd h' Sum.inr_ne_inl
      · rw [hno x hx, hno y hy] at h'
        exact Sum.inr_injective h'
  have hcl : Continuous fun x => e (Quot.mk (GlueRel S) (Sum.inl x)) :=
    e.continuous.comp (continuous_quot_mk.comp continuous_inl)
  have hcr : Continuous fun x => e (Quot.mk (GlueRel S) (Sum.inr x)) :=
    e.continuous.comp (continuous_quot_mk.comp continuous_inr)
  refine ⟨(hcl.isClosedEmbedding hl).isEmbedding, (hcr.isClosedEmbedding hr).isEmbedding,
    Set.eq_univ_of_forall fun z => ?_, fun x => ⟨?_, fun hx => ?_⟩, fun y => ⟨?_, fun hy => ?_⟩,
    fun x => congrArg e (Quot.sound ⟨x, rfl, rfl⟩).symm⟩
  · obtain ⟨q, rfl⟩ := e.surjective z
    obtain ⟨a, rfl⟩ := Quot.exists_rep q
    rcases a with x | x
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨x, rfl⟩
  · rintro ⟨y, hy⟩
    have h' := key _ _ hy
    by_cases hy' : (y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)
    · rw [hnb y hy', hnl] at h'
      exact Sum.inl_injective h' ▸ (S.symm ⟨y, hy'⟩).2
    · rw [hno y hy', hnl] at h'
      exact absurd h' Sum.inr_ne_inl
  · exact ⟨(S ⟨x, hx⟩).1, congrArg e (Quot.sound ⟨⟨x, hx⟩, rfl, rfl⟩).symm⟩
  · rintro ⟨x, hx⟩
    have h' := key _ _ hx
    by_cases hy' : (y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)
    · exact hy'
    · rw [hno y hy', hnl] at h'
      exact absurd h' Sum.inl_ne_inr
  · exact ⟨(S.symm ⟨y, hy⟩).1, congrArg e (Quot.sound ⟨S.symm ⟨y, hy⟩, rfl, by
      rw [Homeomorph.apply_symm_apply]⟩)⟩

/-- **Neither handlebody is the whole sphere**, and the two are different: each of the two
closed handlebodies, the complements of `upper` and of `lower`, has a point outside the
other. -/
theorem compl_upper_ne (s : HeegaardSplitting oF g) :
    (s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ≠ Set.univ ∧
      (s.lower : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ≠ Set.univ ∧
      (s.upper : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ≠
        (s.lower : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ := by
  obtain ⟨x, hx, hx'⟩ := s.isHeegaardSplitting.exists_mem_fst_notMem_snd
  obtain ⟨y, hy, hy'⟩ := s.isHeegaardSplitting.exists_mem_snd_notMem_fst
  exact ⟨fun h => hy' (h ▸ Set.mem_univ y), fun h => hx' (h ▸ Set.mem_univ x),
    fun h => hx' (h ▸ hx)⟩

/-- **The parametrisation of the two handlebodies is harmless**: for self-homeomorphisms `r₁`
and `r₂` of the standard handlebody which keep its boundary surface, for instance a reflection,
which reverses the orientation of the ambient `ℂ × ℝ`, the embeddings `φ₁ ∘ r₁` and `φ₂ ∘ r₂`
give again a splitting, with the gluing map `r₂⁻¹ S r₁`, the same open sides, orientation and
collar, and so the same space of the surface. -/
theorem exists_reparametrisation (s : HeegaardSplitting oF g)
    (r₁ r₂ : Manifold3.handlebody g ≃ₜ Manifold3.handlebody g)
    (h₁ : ∀ x, (r₁ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g) ↔
      (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g))
    (h₂ : ∀ x, (r₂ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g) ↔
      (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g)) :
    ∃ s' : HeegaardSplitting oF g,
      s'.fstEmbedding = s.fstEmbedding ∘ r₁ ∧ s'.sndEmbedding = s.sndEmbedding ∘ r₂ ∧
      (∀ x, r₂ (s'.gluing x).1 = (s.gluing ⟨r₁ x.1, (h₁ x.1).2 x.2⟩).1) ∧
      s'.lower = s.lower ∧ s'.upper = s.upper ∧ s'.orientation = s.orientation ∧
      s'.bicollar = s.bicollar ∧
      ∀ (R : Type) [CommRing R] (A : Rˣ), BHMVSpace s' R A = BHMVSpace s R A := by
  refine ⟨⟨((r₁.subtype fun x => (h₁ x).symm).trans s.gluing).trans
      (r₂.subtype fun x => (h₂ x).symm).symm, s.fstEmbedding ∘ r₁, s.sndEmbedding ∘ r₂,
      s.isEmbedding_fstEmbedding.comp r₁.isEmbedding,
      s.isEmbedding_sndEmbedding.comp r₂.isEmbedding, ?_, fun x => ?_, fun x => ?_, fun x => ?_,
      s.lower, s.upper, ?_, ?_, s.orientation, s.bicollar, s.isLocalDiffeomorph, s.injective,
      s.preserves, s.image_zero, s.mem_lower, s.mem_upper⟩,
    rfl, rfl, fun x => r₂.apply_symm_apply _, rfl, rfl, rfl, rfl, fun R _ A => rfl⟩
  · rw [r₁.surjective.range_comp, r₂.surjective.range_comp, s.range_union_range]
  · rw [r₂.surjective.range_comp]
    exact (s.fstEmbedding_mem_range_iff _).trans (h₁ x)
  · rw [r₁.surjective.range_comp]
    exact (s.sndEmbedding_mem_range_iff _).trans (h₂ x)
  · show s.sndEmbedding (r₂ (r₂.symm _)) = _
    rw [r₂.apply_symm_apply]
    exact s.sndEmbedding_gluing _
  · rw [r₁.surjective.range_comp, s.range_fstEmbedding]
  · rw [r₂.surjective.range_comp, s.range_sndEmbedding]

/-- **Two embedded copies of the standard handlebody give a splitting**: two topological
embeddings `φ₁`, `φ₂` of the standard handlebody of genus `g` into the sphere whose images
cover the sphere and meet exactly along the images of the boundary surface, the complements
`U` and `L` of their images, an orientation of the sphere and a two-sided collar with the laws
of the collar are the data of a Heegaard splitting of genus `g`, whose gluing map is the
homeomorphism `φ₂⁻¹ ∘ φ₁` of the boundary surface. -/
theorem exists_of_embeddings
    (oN : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (L U : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (φ₁ φ₂ : Manifold3.handlebody g → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (b : F × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (e1 : Topology.IsEmbedding φ₁) (e2 : Topology.IsEmbedding φ₂)
    (r1 : Set.range φ₁ = (U : Set _)ᶜ) (r2 : Set.range φ₂ = (L : Set _)ᶜ)
    (c : Set.range φ₁ ∪ Set.range φ₂ = Set.univ)
    (f1 : ∀ x, φ₁ x ∈ Set.range φ₂ ↔ (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g))
    (f2 : ∀ x, φ₂ x ∈ Set.range φ₁ ↔ (x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g))
    (h1 : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ b) (h2 : Function.Injective b)
    (h3 : (thickenedOrientation oF).Preserves oN b)
    (h4 : b '' (Set.univ ×ˢ {0}) = ((L : Set _) ∪ U)ᶜ)
    (h5 : ∀ p t, t < 0 → b (p, t) ∈ L) (h6 : ∀ p t, 0 < t → b (p, t) ∈ U) :
    ∃ s : HeegaardSplitting oF g, s.fstEmbedding = φ₁ ∧ s.sndEmbedding = φ₂ ∧
      s.orientation = oN ∧ s.lower = L ∧ s.upper = U ∧ s.bicollar = b := by
  obtain ⟨S, hS⟩ := Manifold3.exists_gluing_homeomorph e1 e2 f1 f2
  exact ⟨⟨S, φ₁, φ₂, e1, e2, c, f1, f2, hS, L, U, r1, r2, oN, b, h1, h2, h3, h4, h5, h6⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Example: the two hemispheres of the 3-sphere -/

section Sphere

open scoped RealInnerProductSpace

/-- The open hemisphere of the unit sphere of `ℝ⁴` around `-v`: the points `x` with
`⟪x, v⟫ < 0`.  Its closure is a closed ball, the handlebody of genus zero. -/
def lowerHemisphere (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨{x | ⟪(x : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫ < 0},
    isOpen_lt (continuous_subtype_val.inner continuous_const) continuous_const⟩

/-- The open hemisphere of the unit sphere of `ℝ⁴` around `v`: the points `x` with
`0 < ⟪x, v⟫`. -/
def upperHemisphere (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨{x | 0 < ⟪(x : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫},
    isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)⟩

/-- The two-sided collar of the equator `⟪x, v⟫ = 0` of the 3-sphere: a point `p` of the
2-sphere and a height `t` give the point at the position `exp t • p` of the ball chart of the
3-sphere centred at `-v`, the inverse of the stereographic projection from `v` scaled so that
the unit sphere of `ℝ³` goes to the equator.  The height of this point above the equator is
`⟪x, v⟫ = tanh t`. -/
def equatorCollar (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Manifold.sphereBall v (Real.exp q.2 • (q.1 : EuclideanSpace ℝ (Fin 3)))

/-- The height above the equator of a point of the two-sided collar is `tanh t`, written with
exponentials. -/
theorem inner_equatorCollar (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) :
    ⟪(equatorCollar v (p, t) : EuclideanSpace ℝ (Fin 4)), (v : EuclideanSpace ℝ (Fin 4))⟫ =
      (Real.exp t ^ 2 - 1) / (Real.exp t ^ 2 + 1) :=
  Hemisphere.inner_bicollar v (p, t)

/-- **The Heegaard splitting of genus zero into two hemispheres**, for a pole `v` and an
orientation of the 3-sphere which the two-sided collar of the equator preserves. -/
abbrev hemisphereSplitting (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (oN : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hoN : (thickenedOrientation (Manifold.sphereOrientation 2)).Preserves oN
      (Hemisphere.bicollar v)) :
    HeegaardSplitting (Manifold.sphereOrientation 2) 0 :=
  HeegaardSplitting.ofIsHeegaardSplitting oN (Hemisphere.lower v) (Hemisphere.upper v)
    (Hemisphere.bicollar v) (Hemisphere.isHeegaardSplitting v)
    (Hemisphere.isLocalDiffeomorph_bicollar v) (Hemisphere.injective_bicollar v) hoN
    (Hemisphere.image_bicollar_zero v)
    (fun p t ht => (Hemisphere.inner_bicollar_neg_iff v (p, t)).2 ht)
    fun p t ht => (Hemisphere.inner_bicollar_pos_iff v (p, t)).2 ht

/-- **A Heegaard splitting of genus zero exists**: the two open hemispheres around the poles
`-v` and `v`, with the two-sided collar of the equator, for one of the two orientations of the
3-sphere. -/
theorem exists_heegaardSplitting_hemispheres
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ s : HeegaardSplitting (Manifold.sphereOrientation 2) 0,
      s.lower = lowerHemisphere v ∧ s.upper = upperHemisphere v ∧
        s.bicollar = equatorCollar v := by
  obtain ⟨oN, hoN⟩ := Hemisphere.exists_preserves_bicollar (Manifold.sphereOrientation 2) v
  exact ⟨hemisphereSplitting v oN hoN, rfl, rfl, rfl⟩

end Sphere

/-! ### Example: the two solid tori bounded by the Clifford torus -/

section Clifford

/-- The first open solid torus of the Clifford splitting consists of the points of the unit
sphere of `ℝ⁴` whose second complex coordinate has the smaller modulus, and the second open
solid torus of those whose first complex coordinate has the smaller modulus. -/
theorem mem_clifford_iff (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (x ∈ Clifford.lower ↔
      (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 <
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) ∧
    (x ∈ Clifford.upper ↔
      (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 <
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- The two-sided collar of the Clifford torus in coordinates: the point `(u, w)` of the torus
and the height `t` give the point `(√(1 - ρ) u, √ρ w)` of the unit sphere of `ℂ² = ℝ⁴`, where
`ρ = (1 + t / √(1 + t²)) / 2`. -/
theorem coe_cliffordBicollar (u w : Circle) (t : ℝ) :
    (Clifford.bicollar ((u, w), t) : EuclideanSpace ℝ (Fin 4)) =
      !₂[√(1 - (1 + t / √(1 + t ^ 2)) / 2) * (u : ℂ).re,
        √(1 - (1 + t / √(1 + t ^ 2)) / 2) * (u : ℂ).im,
        √((1 + t / √(1 + t ^ 2)) / 2) * (w : ℂ).re,
        √((1 + t / √(1 + t ^ 2)) / 2) * (w : ℂ).im] := by
  ext i
  fin_cases i <;> simp [Clifford.bicollar, Complex.spherePair, Clifford.weight]

/-- **The Heegaard splitting of genus one along the Clifford torus**, for an orientation of the
3-sphere which the two-sided collar of the Clifford torus preserves: the two open solid tori
where one complex coordinate has smaller modulus than the other. -/
abbrev cliffordSplitting
    (oN : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hoN : (thickenedOrientation Surface.torusOrientation).Preserves oN Clifford.bicollar) :
    HeegaardSplitting Surface.torusOrientation 1 :=
  HeegaardSplitting.ofIsHeegaardSplitting oN Clifford.lower Clifford.upper Clifford.bicollar
    Clifford.isHeegaardSplitting Clifford.isLocalDiffeomorph_bicollar Clifford.injective_bicollar
    hoN Clifford.image_bicollar_zero
    (fun p t ht => (Clifford.bicollar_mem_lower_iff (p, t)).2 ht)
    fun p t ht => (Clifford.bicollar_mem_upper_iff (p, t)).2 ht

/-- **A Heegaard splitting of genus one exists**: the two open solid tori bounded by the
Clifford torus, with the two-sided collar of the torus, for one of the two orientations of the
3-sphere. -/
theorem exists_heegaardSplitting_clifford :
    ∃ s : HeegaardSplitting Surface.torusOrientation 1,
      s.lower = Clifford.lower ∧ s.upper = Clifford.upper ∧ s.bicollar = Clifford.bicollar := by
  obtain ⟨oN, hoN⟩ := Clifford.exists_preserves_bicollar Surface.torusOrientation
  exact ⟨cliffordSplitting oN hoN, rfl, rfl, rfl⟩

/-- **The two sides cannot be exchanged**: no Heegaard splitting has the two-sided collar of
the Clifford torus and the second solid torus as its first handlebody, since the negative
heights of the collar lie in the first solid torus. -/
theorem not_exists_heegaardSplitting_clifford_exchanged :
    ¬∃ s : HeegaardSplitting Surface.torusOrientation 1,
      s.lower = Clifford.upper ∧ s.bicollar = Clifford.bicollar := by
  rintro ⟨s, h1, h2⟩
  have h := s.mem_lower (1, 1) (-1) (by norm_num)
  rw [h1, h2, Clifford.bicollar_mem_upper_iff] at h
  norm_num at h

/-- **The collar is smooth**: no Heegaard splitting has the collar of the Clifford torus bent by
the change of heights `t ↦ t + t * |t| ^ (2 * k + 1)`, which is of class `C ^ (2 * k + 1)` and not
smooth at the height `0`. -/
theorem not_exists_heegaardSplitting_clifford_bent (k : ℕ) :
    ¬∃ s : HeegaardSplitting Surface.torusOrientation 1,
      ∀ p t, s.bicollar (p, t) = Clifford.bicollar (p, t + t * |t| ^ (2 * k + 1)) := by
  rintro ⟨s, hs⟩
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t : ℝ => s.bicollar ((1, 1), t) :=
    s.isLocalDiffeomorph.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hh := Clifford.contMDiffOn_height.comp_contMDiff hc fun t => by
    rw [hs]
    exact Clifford.range_bicollar.subset (mem_range_self _)
  refine Real.not_contDiffAt_pow_mul_abs_pow 1 k
    ((hh.contDiff.sub contDiff_id).contDiffAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_))
  simp [hs, Clifford.height_bicollar]

end Clifford

/-! ### The genus -/

/-- **The genus is that of the surface**: the torus is not the Heegaard surface of a splitting
of genus zero, and the 2-sphere is not the Heegaard surface of a splitting of genus one. -/
theorem isEmpty_heegaardSplitting_of_genus :
    IsEmpty (HeegaardSplitting Surface.torusOrientation 0) ∧
      IsEmpty (HeegaardSplitting (Manifold.sphereOrientation 2) 1) := by
  constructor
  · refine ⟨fun s => ?_⟩
    obtain ⟨⟨e, -⟩, -⟩ := exists_homeomorph_heegaardSurface s
    obtain ⟨e'⟩ := s.isHeegaardSplitting.nonempty_homeomorph_inter_sphere
    exact (Circle.isEmpty_homeomorph_prod_sphere Circle).false (e.trans e')
  · refine ⟨fun s => ?_⟩
    obtain ⟨⟨e, -⟩, -⟩ := exists_homeomorph_heegaardSurface s
    obtain ⟨e'⟩ := s.isHeegaardSplitting.nonempty_homeomorph_inter_torus
    exact (Circle.isEmpty_homeomorph_prod_sphere Circle).false (e.trans e').symm

end

end HeegaardSplittingSanity

end WRT
