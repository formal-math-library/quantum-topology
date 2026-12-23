/-
Discs of a closed surface bounded by curves off a finite set.
-/
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Topology.ConvexPuncture
import Canon.Lemmas.Topology.DiscRecentre
import Canon.Surface.Peripheral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Discs of a surface

A disc is given by an open embedding `ι` of the plane, the disc being the image of the closed
unit disc.  In a connected compact surface which is not simply connected two discs with the same
boundary are equal and two discs with disjoint boundaries are nested or disjoint.

## Main results

* `Surface.exists_plane_disc`: coordinates containing the closed unit disc give an embedded plane.
* `Surface.disc_eq_of_sphere_eq`, `Surface.disc_subset_or_disjoint`: equality, nesting.
* `Surface.two_le_ncard_inter_disc`: the disc of a curve essential off a finite set holds at
  least two points of the set.
-/

open Set Metric Topology Function

noncomputable section

namespace Surface

variable {M : Type*} [TopologicalSpace M]

/-- Coordinates whose image holds the closed unit disc give an open embedding of the plane with
the same unit circle. -/
theorem exists_plane_disc (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
    (he : closedBall 0 1 ⊆ e.target) :
    ∃ ι : ℂ → M, IsOpenEmbedding ι ∧ range ι ⊆ e.source ∧
      ι '' sphere 0 1 = e.symm '' sphere 0 1 := by
  obtain ⟨δ, hδ, hδe⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_thickening_subset_open
      e.open_target he
  rw [thickening_closedBall hδ zero_le_one] at hδe
  set R : ℝ := δ + 1 with hR
  have hR1 : 1 < R := by linarith
  set s : ℝ := (√(R ^ 2 - 1))⁻¹ with hs
  have hR2 : 0 < R ^ 2 - 1 := by nlinarith
  have hs0 : 0 < s := inv_pos.2 (Real.sqrt_pos.2 hR2)
  let L : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.trans (Homeomorph.smulOfNeZero s hs0.ne')
  let j : OpenPartialHomeomorph ℂ M :=
    (L.toOpenPartialHomeomorph.trans (OpenPartialHomeomorph.univBall 0 R)).trans e.symm
  have hsrc : j.source = univ := by
    refine eq_univ_of_forall fun z => ⟨⟨trivial, by simp⟩, hδe ?_⟩
    have := (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) R).map_source
      (x := L z) (by simp)
    rw [OpenPartialHomeomorph.univBall_target _ (by linarith : 0 < R)] at this
    rwa [hR] at this
  have hval : ∀ z : ℂ, ‖z‖ = 1 →
      OpenPartialHomeomorph.univBall 0 R (L z) = Complex.orthonormalBasisOneI.repr z := by
    intro z hz
    have hnorm : ‖s • Complex.orthonormalBasisOneI.repr z‖ = s := by
      rw [norm_smul, LinearIsometryEquiv.norm_map, hz, mul_one, Real.norm_of_nonneg hs0.le]
    have hsq : R * ((√(1 + s ^ 2))⁻¹ * s) = 1 := by
      have h1 : √(1 + s ^ 2) = R * s := by
        rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow, hs, inv_pow,
          Real.sq_sqrt hR2.le]
        field_simp
        ring
      rw [h1]
      field_simp
    simp [OpenPartialHomeomorph.univBall, dif_pos (by linarith : 0 < R),
      OpenPartialHomeomorph.unitBallBall, OpenPartialHomeomorph.univUnitBall, L, hnorm,
      smul_smul, hsq]
  refine ⟨j, j.isOpenEmbedding hsrc, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    have hz : z ∈ j.source := hsrc ▸ trivial
    exact e.map_target hz.2
  · have hL : Complex.orthonormalBasisOneI.repr '' sphere (0 : ℂ) 1 = sphere 0 1 := by
      rw [LinearIsometryEquiv.image_sphere, map_zero]
    rw [← hL, image_image]
    exact image_congr fun z hz => congrArg e.symm (hval z (mem_sphere_zero_iff_norm.1 hz))

variable [T2Space M] {ι ι' : ℂ → M}

omit [T2Space M] in
/-- The points of a disc lie in the closure of its interior. -/
theorem disc_subset_closure (hι : IsOpenEmbedding ι) :
    ι '' closedBall 0 1 ⊆ closure (ι '' ball 0 1) := by
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  exact image_closure_subset_closure_image hι.continuous

omit [T2Space M] in
/-- The interior of a disc is connected. -/
theorem isPreconnected_disc_interior (hι : IsOpenEmbedding ι) :
    IsPreconnected (ι '' ball 0 1) :=
  (convex_ball (0 : ℂ) 1).isPreconnected.image _ hι.continuous.continuousOn

omit [T2Space M] [TopologicalSpace M] in
/-- A disc is its interior and its circle. -/
theorem disc_eq_union : ι '' closedBall 0 1 = ι '' ball 0 1 ∪ ι '' sphere 0 1 := by
  rw [← image_union, ball_union_sphere]

/-- A disc is closed. -/
theorem isClosed_disc (hι : IsOpenEmbedding ι) : IsClosed (ι '' closedBall 0 1) :=
  ((isCompact_closedBall _ _).image hι.continuous).isClosed

/-- A connected set off the circle of a disc lies inside or outside. -/
theorem subset_interior_or_compl (hι : IsOpenEmbedding ι) {A : Set M} (hA : IsPreconnected A)
    (hAC : Disjoint A (ι '' sphere 0 1)) : A ⊆ ι '' ball 0 1 ∨ A ⊆ (ι '' closedBall 0 1)ᶜ := by
  refine isPreconnected_iff_subset_of_disjoint.1 hA _ _ (hι.isOpenMap _ isOpen_ball)
    (isClosed_disc hι).isOpen_compl (fun x hx => ?_) ?_
  · by_cases h : x ∈ ι '' closedBall 0 1
    · rw [disc_eq_union] at h
      exact Or.inl (h.resolve_right fun h' => Set.disjoint_left.1 hAC hx h')
    · exact Or.inr h
  · rw [eq_empty_iff_forall_notMem]
    rintro x ⟨-, h1, h2⟩
    exact h2 (image_mono ball_subset_closedBall h1)

variable [ConnectedSpace M]

/-- **Two discs with the same circle are equal**, unless the surface is simply connected. -/
theorem disc_eq_of_sphere_eq (hM : ¬ SimplyConnectedSpace M) (hι : IsOpenEmbedding ι)
    (hι' : IsOpenEmbedding ι') (h : ι '' sphere 0 1 = ι' '' sphere 0 1) :
    ι' '' closedBall 0 1 = ι '' closedBall 0 1 := by
  have hoff : Disjoint (ι' '' ball 0 1) (ι '' sphere 0 1) := by
    rw [h, disjoint_image_iff hι'.injective]
    exact sphere_disjoint_ball.symm
  rcases subset_interior_or_compl hι (isPreconnected_disc_interior hι') hoff with hin | hout
  · -- the interiors agree
    refine Subset.antisymm ?_ ?_
    · exact (disc_subset_closure hι').trans (closure_minimal
        (hin.trans (image_mono ball_subset_closedBall)) (isClosed_disc hι))
    · refine (disc_subset_closure hι).trans (closure_minimal ?_ (isClosed_disc hι'))
      refine ((isPreconnected_disc_interior hι).subset_left_of_subset_union
        (hι'.isOpenMap _ isOpen_ball) (isClosed_disc hι').isOpen_compl
        (Set.disjoint_left.2 fun x h1 h2 => h2 (image_mono ball_subset_closedBall h1))
        (fun x hx => ?_) ?_).trans (image_mono ball_subset_closedBall)
      · by_cases hx' : x ∈ ι' '' closedBall 0 1
        · rw [disc_eq_union, ← h] at hx'
          refine Or.inl (hx'.resolve_right fun hs => ?_)
          obtain ⟨a, ha, rfl⟩ := hx
          obtain ⟨b, hb, hab⟩ := hs
          exact sphere_disjoint_ball.le_bot ⟨hι.injective hab ▸ hb, ha⟩
        · exact Or.inr hx'
      · exact ⟨ι' 0, hin ⟨0, mem_ball_self one_pos, rfl⟩, 0, mem_ball_self one_pos, rfl⟩
  · -- otherwise the two discs make up the whole surface, which is then simply connected
    exfalso
    set A : Set M := ι '' (ball 0 2 \ closedBall 0 1) with hA
    have hAsub : A ⊆ ι '' ball 0 2 := image_mono sdiff_subset
    have hApath : IsPathConnected A := by
      refine IsPathConnected.image ?_ hι.continuous
      have : ball (0 : ℂ) 2 \ closedBall 0 1 =
          (fun p : ℝ × Circle => (p.1 : ℂ) * p.2) '' (Ioo 1 2 ×ˢ univ) := by
        ext z
        simp only [mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, mem_image,
          mem_prod, mem_Ioo, mem_univ, and_true]
        constructor
        · rintro ⟨h2, h1⟩
          have hz : z ≠ 0 := norm_pos_iff.1 (by linarith)
          refine ⟨(‖z‖, ⟨z / (‖z‖ : ℂ), by simp [Submonoid.unitSphere, hz]⟩), ⟨h1, h2⟩, ?_⟩
          have : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
          field_simp
        · rintro ⟨⟨r, u⟩, ⟨h1, h2⟩, rfl⟩
          rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]
          exact ⟨h2, h1⟩
      rw [this]
      exact (((convex_Ioo (1 : ℝ) 2).isPathConnected ⟨3 / 2, by norm_num⟩).prod
        isPathConnected_univ).image (by fun_prop)
    have hA' : A ⊆ ι' '' ball 0 1 := by
      refine hApath.isConnected.isPreconnected.subset_left_of_subset_union
        (hι'.isOpenMap _ isOpen_ball) (isClosed_disc hι').isOpen_compl
        (Set.disjoint_left.2 fun x h1 h2 => h2 (image_mono ball_subset_closedBall h1))
        (fun x hx => ?_) ?_
      · by_cases hx' : x ∈ ι' '' closedBall 0 1
        · rw [disc_eq_union, ← h] at hx'
          refine Or.inl (hx'.resolve_right fun hs => ?_)
          obtain ⟨a, ha, rfl⟩ := hx
          obtain ⟨b, hb, hab⟩ := hs
          exact ha.2 (sphere_subset_closedBall (hι.injective hab ▸ hb))
        · exact Or.inr hx'
      · have hmem : ι 1 ∈ closure (ι' '' ball 0 1) := by
          refine disc_subset_closure hι' ?_
          rw [disc_eq_union, ← h]
          exact Or.inr ⟨1, by simp, rfl⟩
        obtain ⟨y, ⟨a, ha, rfl⟩, hy⟩ := mem_closure_iff.1 hmem _
          (hι.isOpenMap _ (isOpen_ball (x := (0 : ℂ)) (ε := 2))) ⟨1, by simp, rfl⟩
        exact ⟨ι a, ⟨a, ⟨ha, fun hc => hout hy (mem_image_of_mem ι hc)⟩, rfl⟩, hy⟩
    set W : Set M := ι '' ball 0 2 ∪ ι' '' ball 0 1 with hW
    have hWu : W = univ := by
      refine IsClopen.eq_univ ⟨?_, (hι.isOpenMap _ isOpen_ball).union (hι'.isOpenMap _ isOpen_ball)⟩
        ⟨ι 0, Or.inl ⟨0, by simp, rfl⟩⟩
      have : W = ι '' closedBall 0 1 ∪ ι' '' closedBall 0 1 := by
        refine Subset.antisymm (union_subset (fun x hx => ?_)
          ((image_mono ball_subset_closedBall).trans subset_union_right))
          (union_subset ((image_mono (closedBall_subset_ball (by norm_num))).trans
            subset_union_left) ?_)
        · obtain ⟨a, ha, rfl⟩ := hx
          by_cases hc : a ∈ closedBall (0 : ℂ) 1
          · exact Or.inl (mem_image_of_mem ι hc)
          · exact Or.inr (image_mono ball_subset_closedBall (hA' ⟨a, ⟨ha, hc⟩, rfl⟩))
        · rw [disc_eq_union, ← h]
          exact union_subset subset_union_right
            ((image_mono (sphere_subset_closedBall.trans
              (closedBall_subset_ball (by norm_num)))).trans subset_union_left)
      rw [this]
      exact (isClosed_disc hι).union (isClosed_disc hι')
    have hinter : ι '' ball 0 2 ∩ ι' '' ball 0 1 = A := by
      refine Subset.antisymm ?_ (subset_inter hAsub hA')
      rintro x ⟨⟨a, ha, rfl⟩, hx⟩
      exact ⟨a, ⟨ha, fun hc => hout hx (mem_image_of_mem ι hc)⟩, rfl⟩
    have hball : ∀ {f : ℂ → M}, IsOpenEmbedding f → ∀ r > 0,
        IsSimplyConnected (f '' ball 0 r) := by
      intro f hf r hr
      rw [hf.isEmbedding.isSimplyConnected_image]
      have : ContractibleSpace (ball (0 : ℂ) r) :=
        (convex_ball 0 r).contractibleSpace ⟨0, mem_ball_self hr⟩
      exact (inferInstance : SimplyConnectedSpace (ball (0 : ℂ) r))
    have huniv := isSimplyConnected_union (hι.isOpenMap _ isOpen_ball)
      (hι'.isOpenMap _ isOpen_ball) (hball hι 2 two_pos) (hball hι' 1 one_pos)
      (hinter.symm ▸ hApath)
    rw [← hW, hWu] at huniv
    have := huniv.simplyConnectedSpace
    exact hM ((Homeomorph.Set.univ M).toHomotopyEquiv.simplyConnectedSpace_iff.1 this)

/-- A disc whose circle lies inside another disc lies inside it. -/
theorem disc_subset_of_sphere_subset (hM : ¬ SimplyConnectedSpace M) (hι : IsOpenEmbedding ι)
    (hι' : IsOpenEmbedding ι') (h : ι' '' sphere 0 1 ⊆ ι '' ball 0 1) :
    ι' '' closedBall 0 1 ⊆ ι '' ball 0 1 := by
  set J : Set ℂ := ι ⁻¹' (ι' '' sphere 0 1) with hJ
  have hJball : J ⊆ ball 0 1 := fun z hz => by
    obtain ⟨w, hw, hwz⟩ := h hz
    exact hι.injective hwz ▸ hw
  have himg : ι '' J = ι' '' sphere 0 1 :=
    image_preimage_eq_of_subset (h.trans (image_subset_range _ _))
  have hJj : Jordan.IsJordanCurve J := by
    have hmem : ∀ z : Circle, ∃ w, ι w = ι' z := fun z => by
      obtain ⟨w, -, hw⟩ := h ⟨z, z.2, rfl⟩
      exact ⟨w, hw⟩
    choose γ hγ using hmem
    refine ⟨γ, hι.isInducing.continuous_iff.2 ?_, fun a b hab => ?_, ?_⟩
    · rw [show ι ∘ γ = fun z : Circle => ι' z from funext hγ]
      exact hι'.continuous.comp continuous_subtype_val
    · exact Subtype.ext (hι'.injective (by rw [← hγ, ← hγ, hab]))
    · ext w
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨z, z.2, (hγ z).symm⟩
      · rintro ⟨z, hz, hzw⟩
        exact ⟨⟨z, hz⟩, hι.injective ((hγ ⟨z, hz⟩).trans hzw)⟩
  obtain ⟨Ψ, hΨ⟩ := hJj.exists_homeomorph_image_eq_sphere
  have hemb : IsOpenEmbedding (ι ∘ Ψ.symm) := hι.comp Ψ.symm.isOpenEmbedding
  have hsame : (ι ∘ Ψ.symm) '' sphere 0 1 = ι' '' sphere 0 1 := by
    rw [← himg, ← hΨ, ← image_comp, Function.comp_assoc, Homeomorph.symm_comp_self,
      Function.comp_id]
  rw [disc_eq_of_sphere_eq hM hemb hι' hsame, image_comp]
  refine image_mono ?_
  -- the outside of the round disc avoids the bounded side of the Jordan curve
  have hout : IsPreconnected ((ball (0 : ℂ) 1)ᶜ) := by
    have : (ball (0 : ℂ) 1)ᶜ = (fun p : ℝ × Circle => (p.1 : ℂ) * p.2) '' (Ici 1 ×ˢ univ) := by
      ext z
      simp only [mem_compl_iff, mem_ball_zero_iff, not_lt, mem_image, mem_prod, mem_Ici, mem_univ,
        and_true]
      constructor
      · intro h1
        have hz : z ≠ 0 := norm_pos_iff.1 (by linarith)
        refine ⟨(‖z‖, ⟨z / (‖z‖ : ℂ), by simp [Submonoid.unitSphere, hz]⟩), h1, ?_⟩
        have : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
        field_simp
      · rintro ⟨⟨r, u⟩, h1, rfl⟩
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (zero_le_one.trans h1)]
        exact h1
    rw [this]
    exact (isPreconnected_Ici.prod isPreconnected_univ).image _ (by fun_prop)
  have hb : Bornology.IsBounded (Ψ.symm '' closedBall (0 : ℂ) 1) :=
    ((isCompact_closedBall _ _).image Ψ.symm.continuous).isBounded
  have hsub : Ψ '' (ball (0 : ℂ) 1)ᶜ ⊆ (closedBall (0 : ℂ) 1)ᶜ := by
    refine (hout.image _ Ψ.continuous.continuousOn).subset_right_of_subset_union isOpen_ball
      isClosed_closedBall.isOpen_compl
      (Set.disjoint_left.2 fun x h1 h2 => h2 (ball_subset_closedBall h1)) ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      by_cases hc : Ψ z ∈ closedBall (0 : ℂ) 1
      · rw [← ball_union_sphere] at hc
        refine Or.inl (hc.resolve_right fun hs => hz (hJball ?_))
        rw [← hΨ] at hs
        obtain ⟨w, hw, hwz⟩ := hs
        exact Ψ.injective hwz ▸ hw
      · exact Or.inr hc
    · obtain ⟨R, hR⟩ := hb.subset_closedBall 0
      refine ⟨Ψ ((max R 0 + 1 : ℝ) : ℂ), mem_image_of_mem _ ?_, fun hc => ?_⟩
      · rw [mem_compl_iff, mem_ball_zero_iff, not_lt, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        linarith [le_max_right R 0]
      · have := hR (mem_image_of_mem Ψ.symm hc)
        rw [Ψ.symm_apply_apply, mem_closedBall_zero_iff, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)] at this
        linarith [le_max_left R 0]
  rintro _ ⟨z, hz, rfl⟩
  by_contra hn
  exact hsub ⟨_, hn, Ψ.apply_symm_apply z⟩ hz

/-- **Discs with disjoint circles are nested or disjoint**, unless the surface is simply
connected. -/
theorem disc_subset_or_disjoint (hM : ¬ SimplyConnectedSpace M) (hι : IsOpenEmbedding ι)
    (hι' : IsOpenEmbedding ι') (h : Disjoint (ι '' sphere 0 1) (ι' '' sphere 0 1)) :
    ι '' closedBall 0 1 ⊆ ι' '' ball 0 1 ∨ ι' '' closedBall 0 1 ⊆ ι '' ball 0 1 ∨
      Disjoint (ι '' closedBall 0 1) (ι' '' closedBall 0 1) := by
  have hconn : ∀ {f : ℂ → M}, IsOpenEmbedding f → IsPreconnected (f '' sphere 0 1) := fun hf =>
    (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1).image _
      hf.continuous.continuousOn
  rcases subset_interior_or_compl hι (hconn hι') h.symm with h1 | h1
  · exact Or.inr (Or.inl (disc_subset_of_sphere_subset hM hι hι' h1))
  rcases subset_interior_or_compl hι' (hconn hι) h with h2 | h2
  · exact Or.inl (disc_subset_of_sphere_subset hM hι' hι h2)
  refine Or.inr (Or.inr ?_)
  have hoff : Disjoint (ι '' ball 0 1) (ι' '' sphere 0 1) :=
    Set.disjoint_left.2 fun x hx hx' => h1 hx' (image_mono ball_subset_closedBall hx)
  rcases subset_interior_or_compl hι' (isPreconnected_disc_interior hι) hoff with h3 | h3
  · exact absurd ((disc_subset_closure hι).trans (closure_minimal
      (h3.trans (image_mono ball_subset_closedBall)) (isClosed_disc hι'))
      ⟨1, by simp, rfl⟩) (h2 ⟨1, by simp, rfl⟩)
  · rw [Set.disjoint_left, disc_eq_union]
    rintro x (hx | hx)
    exacts [h3 hx, h2 hx]

omit [ConnectedSpace M] in
/-- **A curve essential off a finite set bounds only discs with at least two of its points.** -/
theorem two_le_ncard_inter_disc (hι : IsOpenEmbedding ι) {Q : Set M} (hQ : Q.Finite) {C : Set M}
    (hC : ι '' sphere 0 1 = C) (hCQ : C ⊆ Qᶜ)
    (hdisc : ¬ BoundsDisk ((↑) ⁻¹' C : Set ↥Qᶜ))
    (hper : ¬ IsPeripheralLoop ((↑) ⁻¹' C : Set ↥Qᶜ)) :
    2 ≤ (Q ∩ ι '' closedBall 0 1).ncard := by
  have hfin : (Q ∩ ι '' closedBall 0 1).Finite := hQ.subset inter_subset_left
  by_contra hlt
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.lt_succ_iff.1 (not_le.1 hlt)) with h0 | h1
  · rw [Set.ncard_eq_zero hfin] at h0
    have hmem : ∀ z : closedBall (0 : ℂ) 1, ι z ∈ Qᶜ := fun z hz =>
      (h0.le ⟨hz, mem_image_of_mem ι z.2⟩).elim
    refine hdisc ⟨fun z => ⟨ι z, hmem z⟩,
      (hι.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ hmem, ?_⟩
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hC ▸ mem_image_of_mem ι (mem_sphere_zero_iff_norm.2 hz)
    · intro hp
      obtain ⟨z, hz, hzp⟩ := hC.symm ▸ (hp : (p : M) ∈ C)
      exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, Subtype.ext hzp⟩
  · obtain ⟨q, hq⟩ := Set.ncard_eq_one.1 h1
    obtain ⟨hqQ, a, ha, hqa⟩ := hq.ge rfl
    have ha1 : ‖a‖ < 1 := by
      rcases (mem_closedBall_zero_iff.1 ha).lt_or_eq with h | h
      · exact h
      · exact absurd hqQ (hCQ (hC ▸ ⟨a, mem_sphere_zero_iff_norm.2 h, hqa⟩))
    obtain ⟨h, hzero, -, hnorm⟩ :=
      Complex.exists_homeomorph_closedBall_recentre ha1 (norm_one (α := ℂ))
    have hne : ∀ z : ↥(closedBall (0 : ℂ) 1 \ {0}), ι (h ⟨z, z.2.1⟩) ∈ Qᶜ := by
      intro z hz
      have : ι (h ⟨z, z.2.1⟩) = q := hq.le ⟨hz, mem_image_of_mem ι (h ⟨z, z.2.1⟩).2⟩
      have h0 : h ⟨z, z.2.1⟩ = h ⟨0, by simp⟩ := Subtype.ext <| by
        rw [hzero ⟨0, _⟩ rfl]
        exact hι.injective (this.trans hqa.symm)
      exact z.2.2 (congrArg Subtype.val (h.injective h0) :)
    let f : ↥(closedBall (0 : ℂ) 1 \ {0}) → ↥Qᶜ := fun z => ⟨ι (h ⟨z, z.2.1⟩), hne z⟩
    have hf : IsEmbedding f := ((hι.isEmbedding.comp IsEmbedding.subtypeVal).comp
      (h.isEmbedding.comp (IsEmbedding.inclusion sdiff_subset))).codRestrict _ hne
    refine hper ⟨f, ⟨hf, ?_⟩, ?_⟩
    · have hrange : range f = ((↑) ⁻¹' (ι '' closedBall 0 1) : Set ↥Qᶜ) := by
        ext p
        constructor
        · rintro ⟨z, rfl⟩
          exact mem_image_of_mem ι (h ⟨z, z.2.1⟩).2
        · rintro ⟨w, hw, hwp⟩
          obtain ⟨z, hz⟩ := h.surjective ⟨w, hw⟩
          have hz0 : (z : ℂ) ≠ 0 := fun h0 => p.2 <| by
            rw [← hwp, show w = a from (congrArg Subtype.val hz.symm).trans (hzero z h0), hqa]
            exact hqQ
          refine ⟨⟨z, z.2, hz0⟩, Subtype.ext ?_⟩
          show ι (h ⟨z, _⟩) = p
          rw [← hwp, Subtype.coe_eta, hz]
      rw [hrange]
      exact (isClosed_disc hι).preimage continuous_subtype_val
    · ext p
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hC ▸ mem_image_of_mem ι (mem_sphere_zero_iff_norm.2 ((hnorm ⟨z, z.2.1⟩).2 hz))
      · intro hp
        obtain ⟨w, hw, hwp⟩ := hC.symm ▸ (hp : (p : M) ∈ C)
        obtain ⟨z, hz⟩ := h.surjective ⟨w, sphere_subset_closedBall hw⟩
        have hz1 : ‖(z : ℂ)‖ = 1 :=
          (hnorm z).1 (by rw [hz]; exact mem_sphere_zero_iff_norm.1 hw)
        refine ⟨⟨z, z.2, fun h0 => by simp [show (z : ℂ) = 0 from h0] at hz1⟩, hz1, Subtype.ext ?_⟩
        show ι (h ⟨z, _⟩) = p
        rw [← hwp, Subtype.coe_eta, hz]

end Surface
