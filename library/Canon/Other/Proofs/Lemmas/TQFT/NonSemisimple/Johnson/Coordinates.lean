import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarBandSide
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscPositions
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PairCapping
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlaneExhaustion

/-!
# Coordinates for a bounding pair with marked points

Two connected closed oriented surfaces of one genus, each with a bounding pair of one genus and
finitely many points with tangent vectors off the bands, are diffeomorphic with their
orientations so that band goes to band on any bounded width, subsurface to subsurface and vector
to vector, if corresponding points lie on corresponding sides. Each surface is cut along the
cores and capped; the two parts are matched with their discs, and the result is sewn up again.

## Main results

* `Canon.IsBoundingPair.exists_diffeomorph`.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon

open Cone (reflectPlane)

/-- Discs about given points with given velocities, carried to the capped surface: positive,
disjoint from one another and from the caps of a given radius. -/
theorem BandCapping.exists_point_discs {S : ClosedOrientedManifold 2} {P : Set S.carrier} {h : ℕ}
    {a b : ℝ × ℝ → S.carrier} {W : Set S.carrier} (hab : IsBoundingPair S.orientation P h a b)
    (hW : IsPairSide h a b W) (C : BandCapping S ![a, b]) (ρ : ℝ) {ι : Type*} [Finite ι]
    {v : ι → TangentBundle (𝓡 2) S.carrier} (hv : ∀ i, ((v i).2 : EuclideanSpace ℝ (Fin 2)) ≠ 0)
    (hinj : Injective fun i => (v i).proj) (hoff : ∀ i, (v i).proj ∉ range a ∪ range b) :
    ∃ j : ι → EuclideanSpace ℝ (Fin 2) → S.carrier,
      (∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (j i)) ∧ (∀ i x, j i x ∈ coreCompl ![a, b]) ∧
      (∀ i, j i 0 = (v i).proj) ∧
      (∀ i, differential (𝓡 2) (𝓡 2) (j i) 0 (EuclideanSpace.single 0 1) = (v i).2) ∧
      (∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (C.toFun ∘ j i)) ∧
      (∀ i, Injective (C.toFun ∘ j i)) ∧
      (∀ i, PreservesOrientationAt (standardOrientation 2) C.surface.orientation
        (C.toFun ∘ j i) 0) ∧
      (Pairwise (Disjoint on fun i => range (C.toFun ∘ j i))) ∧
      ∀ i k, Disjoint (C.disc k '' closedBall 0 ρ) (range (C.toFun ∘ j i)) := by
  have hcc := isOpen_coreCompl hab.isAnnularBand_pair
  let K : Set C.surface.carrier := ⋃ k, C.disc k '' closedBall 0 ρ
  have hK : IsClosed K := isClosed_iUnion_of_finite fun k => ((isCompact_closedBall _ _).image
    (C.isLocalDiffeomorph_disc k).contMDiff.continuous).isClosed
  obtain ⟨O, hO, hOd⟩ := (finite_range fun i => (v i).proj).t2_separation
  have hmem : ∀ i, (v i).proj ∈ coreCompl ![a, b] := fun i => mem_coreCompl_pair.2
    ⟨fun ⟨_, ht⟩ => hoff i (Or.inl ⟨_, ht⟩), fun ⟨_, ht⟩ => hoff i (Or.inr ⟨_, ht⟩)⟩
  have hnK : ∀ i, C.toFun (v i).proj ∉ K := fun i hK' => by
    obtain ⟨⟨l, s⟩, x, -, hx⟩ := mem_iUnion.1 hK'
    rcases eq_or_ne x 0 with rfl | hx0
    · exact C.mapsTo_toFun (hmem i) ⟨_, hx⟩
    · obtain ⟨y, hy, hye, hyr, -⟩ := hW.exists_band_point hab C l s hx0
      have heq : y = (v i).proj := C.leftInvOn.injOn hy (hmem i) (hye.trans hx)
      fin_cases l
      exacts [hoff i (Or.inl (heq ▸ hyr)), hoff i (Or.inr (heq ▸ hyr))]
  let V : ι → Set S.carrier := fun i =>
    (coreCompl ![a, b] ∩ C.toFun ⁻¹' Kᶜ) ∩ O (v i).proj
  have hVo : ∀ i, IsOpen (V i) := fun i => (C.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage
    hcc hK.isOpen_compl).inter (hO _).2
  choose j hj hji hjV hj0 hjo hjv using fun i => exists_positive_disc S.orientation (hVo i)
    (p := (v i).proj) ⟨⟨hmem i, hnK i⟩, (hO _).1⟩ (hv i)
  have hjc : ∀ i x, j i x ∈ coreCompl ![a, b] := fun i x => (hjV i (mem_range_self x)).1.1
  refine ⟨j, hj, hjc, hj0, hjv, fun i x => ?_, fun i x y e => ?_, fun i => ?_, fun i i' hii => ?_,
    fun i k => ?_⟩
  · exact (hj i x).comp (g := C.toFun)
      (hg := C.isLocalDiffeomorphAt_toFun hab.isAnnularBand_pair (hjc i x))
  · exact hji i (C.leftInvOn.injOn (hjc i x) (hjc i y) e)
  · exact (C.preservesOrientationAt _ (hjc i 0)).comp (hjo i)
      ((C.isLocalDiffeomorphAt_toFun hab.isAnnularBand_pair (hjc i 0)).mdifferentiableAt (by simp))
      ((hj i 0).mdifferentiableAt (by simp))
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have hxy : j i' y = j i x := C.leftInvOn.injOn (hjc i' y) (hjc i x) hy
    exact disjoint_left.1 (hOd ⟨i, rfl⟩ ⟨i', rfl⟩ fun e => hii (hinj e))
      (hjV i (mem_range_self x)).2 (hxy ▸ (hjV i' (mem_range_self y)).2)
  · refine disjoint_left.2 fun z hz ⟨x, hx⟩ => ?_
    exact (hjV i (mem_range_self x)).1.2 (mem_iUnion.2 ⟨k, by rwa [← hx] at hz⟩)

/-- Coordinates for a bounding pair with marked points: two connected closed oriented surfaces
of one genus with bounding pairs of one genus and corresponding vectors at points off the bands,
on corresponding sides, are diffeomorphic with their orientations, bands agreeing on a given
width, subsurfaces and vectors corresponding. -/
theorem IsBoundingPair.exists_diffeomorph {S S' : ClosedOrientedManifold 2} {g h : ℕ}
    (hS : IsSurfaceOfType g 0 S.carrier) (hS' : IsSurfaceOfType g 0 S'.carrier)
    {P : Set S.carrier} {P' : Set S'.carrier} {a b : ℝ × ℝ → S.carrier}
    {a' b' : ℝ × ℝ → S'.carrier} (hab : IsBoundingPair S.orientation P h a b)
    (hab' : IsBoundingPair S'.orientation P' h a' b') {W : Set S.carrier} {W' : Set S'.carrier}
    (hW : IsPairSide h a b W) (hW' : IsPairSide h a' b' W') {ι : Type*} [Finite ι]
    (v : ι → TangentBundle (𝓡 2) S.carrier) (v' : ι → TangentBundle (𝓡 2) S'.carrier)
    (hv : ∀ i, ((v i).2 : EuclideanSpace ℝ (Fin 2)) ≠ 0)
    (hv' : ∀ i, ((v' i).2 : EuclideanSpace ℝ (Fin 2)) ≠ 0)
    (hinj : Injective fun i => (v i).proj) (hinj' : Injective fun i => (v' i).proj)
    (hoff : ∀ i, (v i).proj ∉ range a ∪ range b) (hoff' : ∀ i, (v' i).proj ∉ range a' ∪ range b')
    (hside : ∀ i, (v i).proj ∈ W ↔ (v' i).proj ∈ W') (R : ℝ) :
    ∃ φ : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier,
      IsOrientationPreserving S.orientation S'.orientation φ ∧ φ '' W = W' ∧
      (∀ q, |q.2| ≤ R → φ (a q) = a' q) ∧ (∀ q, |q.2| ≤ R → φ (b q) = b' q) ∧
      ∀ i, tangentMap (𝓡 2) (𝓡 2) φ (v i) = v' i := by
  classical
  have := hS.connectedSpace
  have := hS'.connectedSpace
  let e : Fin 2 → ℝ × ℝ → S.carrier := ![a, b]
  let e' : Fin 2 → ℝ × ℝ → S'.carrier := ![a', b']
  have he := hab.isAnnularBand_pair
  have he' := hab'.isAnnularBand_pair
  have hd := hab.pairwise_disjoint_pair
  have hd' := hab'.pairwise_disjoint_pair
  have hep : ∀ i, IsOrientationPreserving Skein.Torus.planeManifoldOrientation S.orientation
      (![a, b] i) := Fin.forall_fin_two.2 ⟨hab.isPositive_left, hab.isPositive_right⟩
  have hep' : ∀ i, IsOrientationPreserving Skein.Torus.planeManifoldOrientation S'.orientation
      (![a', b'] i) := Fin.forall_fin_two.2 ⟨hab'.isPositive_left, hab'.isPositive_right⟩
  obtain ⟨C⟩ := nonempty_bandCapping _ he hd
  obtain ⟨C'⟩ := nonempty_bandCapping _ he' hd'
  have hcS := (hS.hasEulerChar_compl ∅).of_homeomorph
    ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ S.carrier))
  have hcS' := (hS'.hasEulerChar_compl ∅).of_homeomorph
    ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ S'.carrier))
  obtain ⟨U, V, hUV, hU, hV, hχU, hχV, hUside, hUdisc⟩ := hW.exists_parts hab C hcS
  obtain ⟨U', V', hUV', hU', hV', hχU', hχV', hUside', hUdisc'⟩ :=
    hW'.exists_parts hab' C' hcS'
  -- the discs at the sides of the bands, made positive and shrunk
  set R₀ : ℝ := |R| + 1
  have hR₀ : 0 < R₀ := by positivity
  set ρ : ℝ := R₀ + 1
  have hρ : 0 < ρ := by positivity
  let u := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) ρ
  have hu : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ u := isLocalDiffeomorph_univBall hρ
  have hu0 : u 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  have hus : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hut : u.target = ball 0 ρ := OpenPartialHomeomorph.univBall_target _ hρ
  have hum : ∀ x, u x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ρ := fun x =>
    hut ▸ u.map_source (hus ▸ mem_univ x)
  let L : Fin 2 × Bool → EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := fun k =>
    if PreservesOrientationAt (standardOrientation 2) C.surface.orientation (C.disc k) 0 then
      ContinuousLinearEquiv.refl ℝ _ else reflectPlane
  have hLn : ∀ k x, ‖L k x‖ = ‖x‖ := fun k x => by
    simp only [L]
    split_ifs
    exacts [rfl, LinearIsometryEquiv.norm_map _ x]
  have hLn' : ∀ k x, ‖(L k).symm x‖ = ‖x‖ := fun k x => by
    conv_rhs => rw [← (L k).apply_symm_apply x, hLn]
  have hdpos : ∀ {X : ClosedOrientedManifold 2} {c : EuclideanSpace ℝ (Fin 2) → X.carrier}
      (k : Fin 2 × Bool), IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ c →
      (PreservesOrientationAt (standardOrientation 2) C.surface.orientation (C.disc k) 0 ↔
        PreservesOrientationAt (standardOrientation 2) X.orientation c 0) →
      PreservesOrientationAt (standardOrientation 2) X.orientation (c ∘ L k ∘ u) 0 := by
    intro X c k hc hiff
    have h1 : PreservesOrientationAt (standardOrientation 2) X.orientation (c ∘ L k) 0 := by
      simp only [L]
      split_ifs with hp
      · exact hiff.1 hp
      · exact preservesOrientationAt_comp_reflectPlane (hc 0) fun h' => hp (hiff.2 h')
    refine PreservesOrientationAt.comp (g := c ∘ L k) ?_ (preservesOrientationAt_univBall hρ)
      ((((L k).toDiffeomorph.isLocalDiffeomorph _).comp (g := c)
        (hg := hc _)).mdifferentiableAt (by simp))
      ((hu 0).mdifferentiableAt (by simp))
    rwa [hu0]
  have hiff : ∀ k, PreservesOrientationAt (standardOrientation 2) C.surface.orientation
      (C.disc k) 0 ↔ PreservesOrientationAt (standardOrientation 2) C'.surface.orientation
      (C'.disc k) 0 := fun k =>
    ⟨C.preservesOrientationAt_disc_congr C' he hd he' hd' hep hep',
      C'.preservesOrientationAt_disc_congr C he' hd' he hd hep' hep⟩
  -- the discs at the points
  obtain ⟨j, hj, hjc, hj0, hjv, hJl, hJi, hJo, hJd, hJK⟩ :=
    C.exists_point_discs hab hW ρ hv hinj hoff
  obtain ⟨j', hj', hjc', hj0', hjv', hJl', hJi', hJo', hJd', hJK'⟩ :=
    C'.exists_point_discs hab' hW' ρ hv' hinj' hoff'
  have hLu : ∀ k, Injective (L k ∘ u) := fun k x y e =>
    u.injOn (hus ▸ mem_univ x) (hus ▸ mem_univ y) ((L k).injective e)
  have hLm : ∀ k x, (L k) (u x) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) ρ := fun k x => by
    rw [mem_closedBall_zero_iff, hLn]
    exact (mem_ball_zero_iff.1 (hum x)).le
  let D : (Fin 2 × Bool) ⊕ ι → EuclideanSpace ℝ (Fin 2) → C.surface.carrier :=
    Sum.elim (fun k => C.disc k ∘ L k ∘ u) fun i => C.toFun ∘ j i
  let D' : (Fin 2 × Bool) ⊕ ι → EuclideanSpace ℝ (Fin 2) → C'.surface.carrier :=
    Sum.elim (fun k => C'.disc k ∘ L k ∘ u) fun i => C'.toFun ∘ j' i
  have hband : ∀ k, ∀ x, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (L k ∘ u) x := fun k x =>
    (hu x).comp (g := L k) (hg := (L k).toDiffeomorph.isLocalDiffeomorph _)
  have hDd : ∀ {X : ClosedOrientedManifold 2} {c : Fin 2 × Bool → EuclideanSpace ℝ (Fin 2) →
      X.carrier} {J : ι → EuclideanSpace ℝ (Fin 2) → X.carrier},
      Pairwise (Disjoint on fun k => range (c k)) → Pairwise (Disjoint on fun i => range (J i)) →
      (∀ i k, Disjoint (c k '' closedBall 0 ρ) (range (J i))) →
      Pairwise (Disjoint on fun m => range (Sum.elim (fun k => c k ∘ L k ∘ u) J m)) := by
    intro X c J h1 h2 h3
    rintro (k | i) (k' | i') hne
    · exact Disjoint.mono (range_comp_subset_range (L k ∘ u) (c k))
        (range_comp_subset_range (L k' ∘ u) (c k')) (h1 fun e => hne (congrArg _ e))
    · exact (h3 i' k).mono_left
        (range_subset_iff.2 fun x => mem_image_of_mem (c k) (hLm k x))
    · exact ((h3 i k').mono_left
        (range_subset_iff.2 fun x => mem_image_of_mem (c k') (hLm k' x))).symm
    · exact h2 fun e => hne (congrArg _ e)
  have hcentre : ∀ k, (L k) (u 0) = 0 := fun k => by rw [hu0, map_zero]
  obtain ⟨R₂, hR₂⟩ :=
    (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀).image_of_continuousOn
    (u.continuousOn_symm.mono (hut ▸ closedBall_subset_ball (by linarith)))).isBounded
      ).subset_closedBall 0
  set R₃ := max R₂ 1
  obtain ⟨Φ, hΦ, hΦU, hΦD⟩ : ∃ Φ : C.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ C'.surface.carrier,
      IsOrientationPreserving C.surface.orientation C'.surface.orientation Φ ∧
      (∀ x, Φ x ∈ U' ↔ x ∈ U) ∧
      ∀ m, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₃, Φ (D m x) = D' m x := by
    refine exists_diffeomorph_eqOn_discs_parts hUV hUV' hU hV hU' hV' hχU hχU' hχV ?_
      (d := D) (d' := D') ?_ ?_ (hDd C.disjoint_disc hJd hJK) ?_ ?_ ?_
      (hDd C'.disjoint_disc hJd' hJK') ?_ ?_ R₃
    · exact hχV'
    · rintro (k | i) x
      exacts [(hband k x).comp (g := C.disc k) (hg := C.isLocalDiffeomorph_disc k _), hJl i x]
    · rintro (k | i)
      exacts [(C.injective_disc k).comp (hLu k), hJi i]
    · rintro (k | i)
      exacts [hdpos k (C.isLocalDiffeomorph_disc k) Iff.rfl, hJo i]
    · rintro (k | i) x
      exacts [(hband k x).comp (g := C'.disc k) (hg := C'.isLocalDiffeomorph_disc k _), hJl' i x]
    · rintro (k | i)
      exacts [(C'.injective_disc k).comp (hLu k), hJi' i]
    · rintro (k | i)
      exacts [hdpos k (C'.isLocalDiffeomorph_disc k) (hiff k), hJo' i]
    · rintro (⟨i, s⟩ | i)
      · simp [D, D', hcentre, hUdisc, hUdisc']
      · show C.toFun (j i 0) ∈ U ↔ C'.toFun (j' i 0) ∈ U'
        rw [hUside _ (hjc i 0), hUside' _ (hjc' i 0), hj0, hj0']
        exact hside i
  -- on the caps
  have hcap : ∀ k w, ‖w‖ ≤ R₀ → Φ (C.disc k w) = C'.disc k w := fun k w hw => by
    have hw' : (L k).symm w ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀ :=
      mem_closedBall_zero_iff.2 (by rwa [hLn'])
    have hwt : (L k).symm w ∈ u.target := hut ▸ closedBall_subset_ball (by linarith) hw'
    have hmem := closedBall_subset_closedBall (le_max_left R₂ 1) (hR₂ (mem_image_of_mem _ hw'))
    have := hΦD (Sum.inl k) _ hmem
    simpa [D, D', u.right_inv hwt] using this
  have hcap0 : ∀ k, Φ (C.disc k 0) = C'.disc k 0 := fun k => hcap k 0 (by simpa using hR₀.le)
  have hm : ∀ y ∈ (range fun k => C.disc k 0)ᶜ, Φ y ∈ (range fun k => C'.disc k 0)ᶜ :=
    fun y hy ⟨k, hk⟩ => hy ⟨k, Φ.injective ((hcap0 k).trans hk)⟩
  have hm' : ∀ y ∈ (range fun k => C'.disc k 0)ᶜ, Φ.symm y ∈ (range fun k => C.disc k 0)ᶜ :=
    fun y hy ⟨k, hk⟩ => hy ⟨k, (hcap0 k).symm.trans
      ((congrArg Φ hk).trans (Φ.apply_symm_apply y))⟩
  let f : S.carrier → S'.carrier := C'.invFun ∘ Φ ∘ C.toFun
  let f' : S'.carrier → S.carrier := C.invFun ∘ Φ.symm ∘ C'.toFun
  have hf : ContMDiffOn (𝓡 2) (𝓡 2) ∞ f (coreCompl e) :=
    C'.contMDiffOn_invFun.comp (Φ.contMDiff.comp_contMDiffOn C.contMDiffOn_toFun)
      fun x hx => hm _ (C.mapsTo_toFun hx)
  have hf' : ContMDiffOn (𝓡 2) (𝓡 2) ∞ f' (coreCompl e') :=
    C.contMDiffOn_invFun.comp (Φ.symm.contMDiff.comp_contMDiffOn C'.contMDiffOn_toFun)
      fun x hx => hm' _ (C'.mapsTo_toFun hx)
  have hft : ∀ x ∈ coreCompl e, C'.toFun (f x) = Φ (C.toFun x) := fun x hx =>
    C'.rightInvOn (hm _ (C.mapsTo_toFun hx))
  have hft' : ∀ x ∈ coreCompl e', C.toFun (f' x) = Φ.symm (C'.toFun x) := fun x hx =>
    C.rightInvOn (hm' _ (C'.mapsTo_toFun hx))
  obtain ⟨φ, hφf, hφe⟩ := exists_diffeomorph_of_coreCompl he hd he' hd' hf hf'
    (fun x hx => C'.mapsTo_invFun (hm _ (C.mapsTo_toFun hx)))
    (fun x hx => C.mapsTo_invFun (hm' _ (C'.mapsTo_toFun hx)))
    (fun x hx => by
      show C.invFun (Φ.symm (C'.toFun (f x))) = x
      rw [hft x hx, Φ.symm_apply_apply, C.leftInvOn hx])
    (fun x hx => by
      show C'.invFun (Φ (C.toFun (f' x))) = x
      rw [hft' x hx, Φ.apply_symm_apply, C'.leftInvOn hx])
    (fun _ => 1) hR₀ fun i t s h0 hs => by
      have hs0 : s ≠ 0 := abs_pos.1 h0
      obtain ⟨β, hβ⟩ : ∃ β, 0 < coreSide β * s := by
        rcases lt_or_gt_of_ne hs0 with h | h
        exacts [⟨false, by simpa [coreSide] using h⟩, ⟨true, by simpa [coreSide] using h⟩]
      have hn : ‖turnPolar (t, coreSide β * s)‖ ≤ R₀ := by
        have h1 : |coreSide β * s| = |s| := by cases β <;> simp [coreSide]
        rw [norm_turnPolar, h1]
        exact hs.le
      show C'.invFun (Φ (C.toFun (![a, b] i (t, s)))) = _
      rw [C.toFun_band i β (t, s) hβ, hcap _ _ hn, ← C'.toFun_band i β (t, s) hβ,
        C'.leftInvOn (apply_mem_coreCompl he' hd' i hs0)]
      simp
  have hφband : ∀ i (q : ℝ × ℝ), |q.2| ≤ R → φ (e i q) = e' i q := fun i q hq => by
    have hlt : |q.2| < R₀ := by linarith [le_abs_self R]
    simpa [e, e'] using hφe i q.1 q.2 hlt
  refine ⟨φ, fun x => ?_, ?_, fun q hq => hφband 0 q hq, fun q hq => hφband 1 q hq, fun i => ?_⟩
  · by_cases hx : x ∈ coreCompl e
    · have hft0 := (isOpen_coreCompl he).mem_nhds hx
      have hpos : PreservesOrientationAt S.orientation S'.orientation f x := by
        have h1 : PreservesOrientationAt S.orientation C'.surface.orientation (Φ ∘ C.toFun) x :=
          PreservesOrientationAt.comp (hΦ _) (C.preservesOrientationAt x hx)
            (Φ.contMDiff.mdifferentiableAt (by simp))
            ((C.contMDiffOn_toFun.contMDiffAt hft0).mdifferentiableAt (by simp))
        have hfx : f x ∈ coreCompl e' := C'.mapsTo_invFun (hm _ (C.mapsTo_toFun hx))
        refine PreservesOrientationAt.of_comp_left (C'.preservesOrientationAt _ hfx)
          (h1.congr (eventually_of_mem hft0 fun y hy => hft y hy))
          ((C'.isLocalDiffeomorphAt_toFun he' hfx).mdifferentiableAt (by simp))
          ((hf.contMDiffAt hft0).mdifferentiableAt (by simp))
      exact hpos.congr (eventually_of_mem hft0 hφf)
    · simp only [coreCompl, mem_ofPred_eq, not_forall, not_not] at hx
      obtain ⟨i, t, rfl⟩ := hx
      refine PreservesOrientationAt.of_comp_right (g := φ) (hep i (t, 0)) ?_
        (φ.contMDiff.mdifferentiableAt (by simp))
        ((he i).contMDiff.mdifferentiableAt (by simp))
      refine PreservesOrientationAt.congr (hep' i (t, 0)) ?_
      filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.eventually
        (gt_mem_nhds (show |((t, (0 : ℝ)) : ℝ × ℝ).2| < R₀ by simpa using hR₀))] with q hq
      show φ (e i (q.1, q.2)) = e' i q
      simpa [e, e'] using hφe i q.1 q.2 hq
  · have key : ∀ x, φ x ∈ W' ↔ x ∈ W := fun x => by
      by_cases hx : x ∈ coreCompl e
      · have hfx : f x ∈ coreCompl e' := C'.mapsTo_invFun (hm _ (C.mapsTo_toFun hx))
        rw [hφf hx, ← hUside' _ hfx, hft x hx, hΦU, hUside x hx]
      · simp only [coreCompl, mem_ofPred_eq, not_forall, not_not] at hx
        obtain ⟨i, t, rfl⟩ := hx
        rw [hφe i t 0 (by simpa using hR₀)]
        fin_cases i <;> simp [e, hW.mem_left, hW.mem_right, hW'.mem_left, hW'.mem_right]
    refine Subset.antisymm (image_subset_iff.2 fun x hx => (key x).2 hx) fun y hy => ?_
    exact ⟨φ.symm y, (key _).1 (by rwa [φ.apply_symm_apply]), φ.apply_symm_apply y⟩
  · have hev : φ ∘ j i =ᶠ[𝓝 0] j' i := by
      filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 2))
        (lt_of_lt_of_le one_pos (le_max_right R₂ 1))] with x hx
      show φ (j i x) = j' i x
      rw [hφf (hjc i x)]
      show C'.invFun (Φ (C.toFun (j i x))) = j' i x
      rw [show Φ (C.toFun (j i x)) = C'.toFun (j' i x) from hΦD (Sum.inr i) x hx,
        C'.leftInvOn (hjc' i x)]
    have hproj : φ (v i).proj = (v' i).proj := by
      rw [← hj0 i, ← hj0' i]
      exact hev.self_of_nhds
    refine Bundle.TotalSpace.ext hproj (heq_of_eq ?_)
    have hdiff : differential (𝓡 2) (𝓡 2) (φ ∘ j i) 0 = differential (𝓡 2) (𝓡 2) (j' i) 0 :=
      hev.mfderiv_eq
    rw [differential_comp (φ.contMDiff.mdifferentiableAt (by simp))
      ((hj i 0).mdifferentiableAt (by simp))] at hdiff
    have h1 := DFunLike.congr_fun hdiff (EuclideanSpace.single 0 1)
    rw [ContinuousLinearMap.comp_apply, hjv i, hjv' i, hj0 i] at h1
    exact h1

end Canon

end
