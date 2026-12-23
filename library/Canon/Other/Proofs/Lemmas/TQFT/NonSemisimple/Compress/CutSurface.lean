import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutAndCap
import Canon.Other.Proofs.Lemmas.Topology.PeriodicLoops
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PointMeridianClass

/-!
# A decorated surface cut along a band and capped

A band of a decorated surface off its points and base points, which separates no component, gives
a decorated surface: the surface cut along the core and capped, with the old points, two new
points in the centres of the caps of one colour, the old base points and the pulled back class.
The colour has the degree opposite to the value of the class on the core. A centre is positive
exactly when its cap is positively oriented.

## Main definitions

* `Canon.DecoratedSurface.IsBandCut`: the hypotheses;
* `Canon.DecoratedSurface.IsBandCut.cutSurface`: the cut and capped decorated surface.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Real

namespace Canon

open SegmentMeridian

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

namespace DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {S : DecoratedSurface r}
  {γ : SimpleClosedCurve (𝓡 2) S.surface.carrier}

variable (S) in
/-- The band misses the points and base points and separates no component, and `U` has the degree
opposite to the value of the class on the core. -/
structure IsBandCut (c : γ.CutAndCap) (U : UnrolledWeightModule r) : Prop where
  range_band : range c.band ⊆ (S.points ∪ range S.basePoint)ᶜ
  isPreconnected_diff : ∀ x, IsPreconnected (connectedComponent x \ γ.range)
  weightDegree_core : ∀ δ : C(Circle, S.Punctured),
    (∀ t : ℝ, (δ (Circle.exp (2 * π * t)) : S.surface.carrier) = c.band (t, 0)) →
      UnrolledWeightModule.weightDegree
        (-RelativeCohomologyOne.toHomologyHom S.omega (loopHomologyClass δ)) U

open Classical in
/-- The sign of the centre of a cap: positive if the cap is positively oriented. -/
def capSign (c : γ.CutAndCap) (d : E2 → c.surface.carrier) : Bool :=
  decide (PreservesOrientationAt (standardOrientation 2) c.surface.orientation d 0)

/-- The vector at the centre of a cap: the image of the first direction of the plane times the
sign. -/
def capPoint (c : γ.CutAndCap) (d : E2 → c.surface.carrier) :
    TangentBundle (𝓡 2) c.surface.carrier :=
  ⟨d 0, (if capSign c d then (1 : ℝ) else -1) •
    differential (𝓡 2) (𝓡 2) d 0 (EuclideanSpace.single 0 1)⟩

/-- The vector at the centre of a cap is not zero. -/
theorem capPoint_vector_ne_zero (c : γ.CutAndCap) {d : E2 → c.surface.carrier}
    (hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d) : ((capPoint c d).2 : E2) ≠ 0 := fun e => by
  have h0 : differential (𝓡 2) (𝓡 2) d 0 (EuclideanSpace.single 0 1) = 0 :=
    (smul_eq_zero.1 e).resolve_left (by split_ifs <;> norm_num)
  have := (bijective_differential (hd 0) (by simp)).1 (h0.trans (map_zero _).symm)
  simpa using congrArg (fun v : E2 => v 0) this

namespace IsBandCut

variable {c : γ.CutAndCap} {U : UnrolledWeightModule r} (h : S.IsBandCut c U)

include h

theorem band_core_mem (x : S.surface.carrier) (hx : x ∈ γ.range) :
    x ∉ S.points ∪ range S.basePoint := by
  obtain ⟨t, rfl⟩ := hx
  exact h.range_band ⟨(t, 0), c.band_core t⟩

theorem point_mem_compl (i : Fin S.numPoints) : (S.point i).proj ∈ γ.rangeᶜ :=
  fun hi => h.band_core_mem _ hi (.inl ⟨i, rfl⟩)

theorem basePoint_mem_compl (i : Fin S.numComponents) : S.basePoint i ∈ γ.rangeᶜ :=
  fun hi => h.band_core_mem _ hi (.inr ⟨i, rfl⟩)

omit h in
/-- Off the core the cut is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_invFun {y : c.surface.carrier}
    (hy : y ∈ ({c.disc₁ 0, c.disc₂ 0}ᶜ : Set c.surface.carrier)) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ c.invFun y :=
  ⟨{ toFun := c.invFun
     invFun := c.toFun
     source := {c.disc₁ 0, c.disc₂ 0}ᶜ
     target := γ.rangeᶜ
     map_source' := c.mapsTo_invFun
     map_target' := c.mapsTo_toFun
     left_inv' := c.rightInvOn
     right_inv' := c.leftInvOn
     open_source := (Set.toFinite _).isClosed.isOpen_compl
     open_target := γ.isCompact_range.isClosed.isOpen_compl
     contMDiffOn_toFun := c.contMDiffOn_invFun
     contMDiffOn_invFun := c.contMDiffOn_toFun }, hy, fun _ _ => rfl⟩

omit h in
theorem isLocalDiffeomorphAt_toFun {x : S.surface.carrier} (hx : x ∈ γ.rangeᶜ) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ c.toFun x :=
  ⟨{ toFun := c.toFun
     invFun := c.invFun
     source := γ.rangeᶜ
     target := {c.disc₁ 0, c.disc₂ 0}ᶜ
     map_source' := c.mapsTo_toFun
     map_target' := c.mapsTo_invFun
     left_inv' := c.leftInvOn
     right_inv' := c.rightInvOn
     open_source := γ.isCompact_range.isClosed.isOpen_compl
     open_target := (Set.toFinite _).isClosed.isOpen_compl
     contMDiffOn_toFun := c.contMDiffOn_toFun
     contMDiffOn_invFun := c.contMDiffOn_invFun }, hx, fun _ _ => rfl⟩

omit h in
theorem invFun_toFun {x : S.surface.carrier} (hx : x ∈ γ.rangeᶜ) : c.invFun (c.toFun x) = x :=
  c.leftInvOn hx

omit h in
theorem toFun_ne {x : S.surface.carrier} (hx : x ∈ γ.rangeᶜ) :
    c.toFun x ≠ c.disc₁ 0 ∧ c.toFun x ≠ c.disc₂ 0 :=
  ⟨fun e => c.mapsTo_toFun hx (.inl e), fun e => c.mapsTo_toFun hx (.inr e)⟩

omit h in
theorem disc₁_ne_disc₂ : c.disc₁ 0 ≠ c.disc₂ 0 := fun e =>
  disjoint_left.1 c.disjoint_discs ⟨0, rfl⟩ ⟨0, e.symm⟩

omit h in
/-- A cap off its centre is a side of the band. -/
theorem disc_eq_band {v : E2} (hv : v ≠ 0) :
    ∃ t s : ℝ, 0 < s ∧ c.disc₁ v = c.toFun (c.band (t, s)) ∧
      c.disc₂ v = c.toFun (c.band (t, -s)) ∧ turnPolar (t, s) = v := by
  obtain ⟨L, -, hL⟩ := exists_polar_branch hv
  obtain ⟨hs, hLv⟩ := hL.self_of_nhds
  refine ⟨(L v).1, (L v).2, hs, ?_, ?_, hLv⟩
  · rw [c.toFun_band_pos (L v) hs, hLv]
  · rw [c.toFun_band_neg ((L v).1, -(L v).2) (neg_lt_zero.2 hs), neg_neg, hLv]

omit h in
theorem band_notMem_range {t s : ℝ} (hs : s ≠ 0) : c.band (t, s) ∈ γ.rangeᶜ := by
  rintro ⟨t', ht'⟩
  exact hs (c.isAnnularBand_band.injective_mod _ _ ((c.band_core t').trans ht')).1.symm

/-- The marked points of the cut surface with their vectors: those of the surface, then the two
centres. -/
def point (_ : S.IsBandCut c U) : Fin (S.numPoints + 2) → TangentBundle (𝓡 2) c.surface.carrier :=
  Fin.addCases (fun i => ⟨c.toFun (S.point i).proj,
      differential (𝓡 2) (𝓡 2) c.toFun (S.point i).proj (S.point i).2⟩)
    ![capPoint c c.disc₁, capPoint c c.disc₂]

theorem point_castAdd (i : Fin S.numPoints) : h.point (Fin.castAdd 2 i) =
    ⟨c.toFun (S.point i).proj,
      differential (𝓡 2) (𝓡 2) c.toFun (S.point i).proj (S.point i).2⟩ :=
  Fin.addCases_left i

theorem point_natAdd (k : Fin 2) :
    h.point (Fin.natAdd S.numPoints k) = ![capPoint c c.disc₁, capPoint c c.disc₂] k :=
  Fin.addCases_right k

/-- The positions of the points. -/
theorem proj_point_range : (range fun i => (h.point i).proj) =
    c.toFun '' S.points ∪ {c.disc₁ 0, c.disc₂ 0} := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i =>
      show (h.point _).proj ∈ _
      rw [h.point_castAdd]
      exact .inl ⟨_, ⟨i, rfl⟩, rfl⟩
    | right k =>
      show (h.point _).proj ∈ _
      rw [h.point_natAdd]
      fin_cases k
      exacts [.inr (.inl rfl), .inr (.inr rfl)]
  · rintro (⟨_, ⟨i, rfl⟩, rfl⟩ | rfl | rfl)
    · exact ⟨Fin.castAdd 2 i, by show (h.point _).proj = _; rw [h.point_castAdd]⟩
    · exact ⟨Fin.natAdd _ 0, by show (h.point _).proj = _; rw [h.point_natAdd]; rfl⟩
    · exact ⟨Fin.natAdd _ 1, by show (h.point _).proj = _; rw [h.point_natAdd]; rfl⟩

theorem notMem_centres {y : c.surface.carrier} (hy : y ∈ (range fun i => (h.point i).proj)ᶜ) :
    y ∈ ({c.disc₁ 0, c.disc₂ 0}ᶜ : Set c.surface.carrier) := fun hc =>
  hy (by rw [h.proj_point_range]; exact .inr hc)

/-- The complement of the points, seen on the old surface. -/
def cutInv : C(↥(range fun i => (h.point i).proj)ᶜ, S.Punctured) where
  toFun y := ⟨c.invFun y, fun hy => y.2 (h.proj_point_range.ge
    (.inl ⟨_, hy, c.rightInvOn (h.notMem_centres y.2)⟩))⟩
  continuous_toFun := ((c.contMDiffOn_invFun.continuousOn.comp_continuous continuous_subtype_val
    fun y => h.notMem_centres y.2)).subtype_mk _

theorem mapsTo_cutInv : MapsTo h.cutInv
    (Subtype.val ⁻¹' range fun k => c.toFun (S.basePoint k)) S.baseSet := by
  rintro y ⟨k, hk⟩
  refine ⟨k, ?_⟩
  show S.basePoint k = c.invFun y
  rw [← show c.toFun (S.basePoint k) = y from hk, invFun_toFun (h.basePoint_mem_compl k)]

omit h in
/-- The class of a component of the surface, read on the cut surface. -/
theorem exists_component : ∃ g : c.surface.carrier → ConnectedComponents S.surface.carrier,
    IsLocallyConstant g ∧ ∀ x ∈ γ.rangeᶜ, g (c.toFun x) = ConnectedComponents.mk x := by
  classical
  have := ChartedSpace.locallyConnectedSpace E2 S.surface.carrier
  let z : ConnectedComponents S.surface.carrier := ConnectedComponents.mk (c.band (0, 0))
  let g : c.surface.carrier → ConnectedComponents S.surface.carrier := fun y =>
    if y ∈ ({c.disc₁ 0, c.disc₂ 0} : Set c.surface.carrier) then z
    else ConnectedComponents.mk (c.invFun y)
  have hband : ∀ q, ConnectedComponents.mk (c.band q) = z := fun q =>
    ConnectedComponents.coe_eq_coe'.2 <| (isPreconnected_range
      c.isAnnularBand_band.contMDiff.continuous).subset_connectedComponent ⟨(0, 0), rfl⟩ ⟨q, rfl⟩
  have hcap : ∀ y ∈ range c.disc₁ ∪ range c.disc₂, g y = z := by
    rintro y hy
    by_cases hc : y ∈ ({c.disc₁ 0, c.disc₂ 0} : Set c.surface.carrier)
    · simp only [g, if_pos hc]
    simp only [g, if_neg hc]
    rcases hy with ⟨v, rfl⟩ | ⟨v, rfl⟩
    all_goals
      obtain ⟨t, s, hs, h₁, h₂, -⟩ :=
        disc_eq_band (c := c) (v := v) fun hv => hc (by simp [hv])
    · rw [h₁, invFun_toFun (band_notMem_range hs.ne'), hband]
    · rw [h₂, invFun_toFun (band_notMem_range (neg_ne_zero.2 hs.ne')), hband]
  refine ⟨g, (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, fun x hx => ?_⟩
  · by_cases hy : y ∈ range c.disc₁ ∪ range c.disc₂
    · filter_upwards [(c.isLocalDiffeomorph_disc₁.isOpen_range.union
        c.isLocalDiffeomorph_disc₂.isOpen_range).mem_nhds hy] with w hw
      rw [hcap w hw, hcap y hy]
    · have hyc : y ∈ ({c.disc₁ 0, c.disc₂ 0}ᶜ : Set c.surface.carrier) := by
        rintro (rfl | rfl)
        exacts [hy (.inl ⟨0, rfl⟩), hy (.inr ⟨0, rfl⟩)]
      have hopen : IsOpen ({c.disc₁ 0, c.disc₂ 0}ᶜ : Set c.surface.carrier) :=
        (Set.toFinite _).isClosed.isOpen_compl
      have hc := (isLocalDiffeomorphAt_invFun hyc).contMDiffAt.continuousAt
      filter_upwards [hopen.mem_nhds hyc, hc.preimage_mem_nhds (isOpen_connectedComponent.mem_nhds
        (mem_connectedComponent (x := c.invFun y)))] with w hw hw'
      simp only [g, if_neg hyc, if_neg hw]
      exact ConnectedComponents.coe_eq_coe'.2 hw'
  · simp only [g, if_neg (c.mapsTo_toFun hx), invFun_toFun hx]

/-- Each component of the cut surface holds one of the old base points. -/
theorem bijective_component : Bijective fun k =>
    (ConnectedComponents.mk (c.toFun (S.basePoint k)) : ConnectedComponents c.surface.carrier) := by
  obtain ⟨g, hg, hgf⟩ := exists_component (c := c)
  constructor
  · intro k l hkl
    refine S.bijective_component.1 ?_
    show ConnectedComponents.mk (S.basePoint k) = ConnectedComponents.mk (S.basePoint l)
    rw [← hgf _ (h.basePoint_mem_compl k), ← hgf _ (h.basePoint_mem_compl l)]
    exact hg.apply_eq_of_isPreconnected isPreconnected_connectedComponent mem_connectedComponent
      (ConnectedComponents.coe_eq_coe'.1 hkl.symm)
  · intro q
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe q
    have key : ∀ w ∈ ({c.disc₁ 0, c.disc₂ 0}ᶜ : Set c.surface.carrier),
        ∃ k, ConnectedComponents.mk (c.toFun (S.basePoint k)) = ConnectedComponents.mk w := by
      intro w hw
      obtain ⟨k, hk⟩ := S.bijective_component.2 (ConnectedComponents.mk (c.invFun w))
      refine ⟨k, ConnectedComponents.coe_eq_coe'.2 ?_⟩
      have hA := (h.isPreconnected_diff (c.invFun w)).image c.toFun
        (c.contMDiffOn_toFun.continuousOn.mono fun x hx => hx.2)
      refine hA.subset_connectedComponent ⟨c.invFun w, ⟨mem_connectedComponent,
        c.mapsTo_invFun hw⟩, c.rightInvOn hw⟩ ⟨S.basePoint k,
        ⟨ConnectedComponents.coe_eq_coe'.1 hk, h.basePoint_mem_compl k⟩, rfl⟩
    by_cases hy : y ∈ ({c.disc₁ 0, c.disc₂ 0}ᶜ : Set c.surface.carrier)
    · exact key y hy
    · have he : (EuclideanSpace.single 0 1 : E2) ≠ 0 := by simp
      have hcap : ∀ d : E2 → c.surface.carrier, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d → Injective d →
          d = c.disc₁ ∨ d = c.disc₂ →
            ∃ k, ConnectedComponents.mk (c.toFun (S.basePoint k)) =
              ConnectedComponents.mk (d 0) := by
        intro d hd hdi hd'
        obtain ⟨k, hk⟩ := key (d (EuclideanSpace.single 0 1)) (by
          obtain ⟨t, s, hs, h₁, h₂, -⟩ := disc_eq_band (c := c) he
          rcases hd' with rfl | rfl
          · rw [h₁]; exact c.mapsTo_toFun (band_notMem_range hs.ne')
          · rw [h₂]; exact c.mapsTo_toFun (band_notMem_range (neg_ne_zero.2 hs.ne')))
        refine ⟨k, hk.trans (ConnectedComponents.coe_eq_coe'.2 ?_)⟩
        exact (isPreconnected_range hd.contMDiff.continuous).subset_connectedComponent
          ⟨0, rfl⟩ ⟨_, rfl⟩
      rcases not_not.1 hy with rfl | rfl
      exacts [hcap _ c.isLocalDiffeomorph_disc₁ c.injective_disc₁ (.inl rfl),
        hcap _ c.isLocalDiffeomorph_disc₂ c.injective_disc₂ (.inr rfl)]

/-- The meridian of the centre of a cap has the degree of the colour, with the sign of the cap. -/
theorem weightDegree_capPoint {d : E2 → c.surface.carrier}
    (hd : d = c.disc₁ ∨ d = c.disc₂)
    {δ : C(Circle, ↥(range fun i => (h.point i).proj)ᶜ)}
    (hδ : IsPointMeridian c.surface (range fun i => (h.point i).proj) (d 0) δ) :
    UnrolledWeightModule.weightDegree ((if capSign c d then (-1 : ℤ) else 1) •
      RelativeCohomologyOne.toHomologyHom (RelativeCohomologyOne.map h.cutInv h.mapsTo_cutInv
        S.omega) (loopHomologyClass δ)) U := by
  classical
  obtain ⟨σ, hσ, hband⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ t s : ℝ, 0 < s →
      d (turnPolar (t, s)) = c.toFun (c.band (t, σ * s)) := by
    rcases hd with rfl | rfl
    · exact ⟨1, one_ne_zero, fun t s hs => by rw [one_mul, c.toFun_band_pos (t, s) hs]⟩
    · exact ⟨-1, by norm_num, fun t s hs => by
        rw [neg_one_mul, c.toFun_band_neg (t, -s) (neg_lt_zero.2 hs), neg_neg]⟩
  have hdl : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d := by
    rcases hd with rfl | rfl
    exacts [c.isLocalDiffeomorph_disc₁, c.isLocalDiffeomorph_disc₂]
  have hdi : Injective d := by
    rcases hd with rfl | rfl
    exacts [c.injective_disc₁, c.injective_disc₂]
  have hpos : ∀ v, v ≠ 0 → d v ∈ (range fun i => (h.point i).proj)ᶜ := fun v hv hm => by
    obtain ⟨L, -, hL⟩ := exists_polar_branch hv
    obtain ⟨hs, hLv⟩ := hL.self_of_nhds
    have hb := band_notMem_range (c := c) (t := (L v).1) (mul_ne_zero hσ hs.ne')
    rw [← hLv, hband _ _ hs, h.proj_point_range] at hm
    rcases hm with ⟨_, ⟨i, rfl⟩, hi⟩ | hm
    · exact h.range_band ⟨_, ((c.leftInvOn (h.point_mem_compl i)).symm.trans
        ((congrArg c.invFun hi).trans (c.leftInvOn hb))).symm⟩ (.inl ⟨i, rfl⟩)
    · exact c.mapsTo_toFun hb hm
  have hzero : ∀ v, d v ∈ (range fun i => (h.point i).proj) ↔ v = 0 := fun v => by
    refine ⟨fun hm => by_contra fun hv => hpos v hv hm, ?_⟩
    rintro rfl
    rw [h.proj_point_range]
    rcases hd with rfl | rfl
    exacts [.inr (.inl rfl), .inr (.inr rfl)]
  -- a positive copy of the cap
  let R : E2 ≃L[ℝ] E2 := if capSign c d then ContinuousLinearEquiv.refl ℝ E2 else mirror
  have hR0 : ∀ v, R v = 0 ↔ v = 0 := fun v => R.map_eq_zero_iff
  have hor : IsOrientationPreserving (standardOrientation 2) c.surface.orientation (d ∘ R) := by
    have hb : ∀ v, Bijective (differential (𝓡 2) (𝓡 2) (d ∘ R) v) := fun v =>
      bijective_differential ((R.toDiffeomorph.isLocalDiffeomorph v).comp (K := 𝓡 2)
        (P := c.surface.carrier) (hdl _)) (by simp)
    have h0 : PreservesOrientationAt (standardOrientation 2) c.surface.orientation (d ∘ R) 0 := by
      by_cases hs : PreservesOrientationAt (standardOrientation 2) c.surface.orientation d 0
      · simp [R, capSign, hs]
      · have hneg : PreservesOrientationAt (standardOrientation 2) (-c.surface.orientation) d 0 :=
          (preservesOrientationAt_or_neg (bijective_differential (hdl 0) (by simp))).resolve_left hs
        have hm : PreservesOrientationAt (standardOrientation 2) (-standardOrientation 2)
            (mirror : E2 → E2) 0 := by
          show PreservesOrientation (mfderiv (𝓡 2) (𝓡 2) (mirror : E2 → E2) 0).toLinearMap
            (euclideanOrientation 2) (-euclideanOrientation 2)
          rw [mfderiv_eq_fderiv, mirror.fderiv]
          exact preservesOrientation_mirror
        have hR : (R : E2 → E2) = mirror := by simp [R, capSign, hs]
        rw [hR]
        refine PreservesOrientationAt.comp (o' := -standardOrientation 2) ?_ hm
          ((hdl _).mdifferentiableAt (by simp)) mirror.differentiableAt.mdifferentiableAt
        rw [map_zero, preservesOrientationAt_neg_left_iff]
        exact hneg
    exact fun v => h0.of_isPreconnected isPreconnected_univ
      (fun y _ => ((R.toDiffeomorph.isLocalDiffeomorph y).comp (K := 𝓡 2)
        (P := c.surface.carrier) (hdl _)).contMDiffAt.of_le (by simp)) (fun y _ => hb y)
      (mem_univ 0) (mem_univ v)
  let ε : C(Circle, ↥(range fun i => (h.point i).proj)ᶜ) :=
    ⟨fun w => ⟨d (R (circleVector w)), hpos _ fun e => circleVector_ne_zero w ((hR0 _).1 e)⟩,
      (hdl.contMDiff.continuous.comp (R.continuous.comp continuous_circleVector)).subtype_mk _⟩
  have hε : IsPointMeridian c.surface (range fun i => (h.point i).proj) (d 0) ε :=
    ⟨d ∘ R, fun v => (R.toDiffeomorph.isLocalDiffeomorph v).comp (K := 𝓡 2)
      (P := c.surface.carrier) (hdl _), hdi.comp R.injective, hor,
      fun v => (hzero _).trans (hR0 v), congrArg d (map_zero R), fun _ => rfl⟩
  -- its projection is the core, run in one direction or the other
  let turn : C(Circle, Circle) := ⟨fun w => if capSign c d then w else w⁻¹,
    by cases capSign c d <;> simp <;> fun_prop⟩
  have hRw : ∀ w, R (circleVector w) = circleVector (turn w) := fun w => by
    cases hs : capSign c d <;> simp [R, turn, hs, mirror_circleVector]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : C(Circle, S.Punctured),
      ∀ t : ℝ, (ρ (Circle.exp (2 * π * t)) : S.surface.carrier) = c.band (t, σ) :=
    exists_circleLoop (c.isAnnularBand_band.contMDiff.continuous.comp (by fun_prop))
      (fun t => c.isAnnularBand_band.periodic t σ)
      fun t hm => h.range_band ⟨_, rfl⟩ (.inl hm)
  obtain ⟨κ, hκ⟩ : ∃ κ : C(Circle, S.Punctured),
      ∀ t : ℝ, (κ (Circle.exp (2 * π * t)) : S.surface.carrier) = c.band (t, 0) :=
    exists_circleLoop (c.isAnnularBand_band.contMDiff.continuous.comp (by fun_prop))
      (fun t => c.isAnnularBand_band.periodic t 0)
      fun t hm => h.range_band ⟨_, rfl⟩ (.inl hm)
  have hρκ : loopHomologyClass ρ = loopHomologyClass κ :=
    loopHomologyClass_eq_of_periodic (Y := S.surface.carrier) (S := S.pointsᶜ)
      (H := fun u t => c.band (t, (1 - u) * σ))
      (c.isAnnularBand_band.contMDiff.continuous.comp (by fun_prop))
      (fun u t => c.isAnnularBand_band.periodic t _)
      (fun u _ t hm => h.range_band ⟨_, rfl⟩ (.inl hm))
      (fun t => by simpa using hρ t) fun t => by simpa using hκ t
  have hproj : h.cutInv.comp ε = ρ.comp turn := ContinuousMap.ext fun w => Subtype.ext <| by
    obtain ⟨t, ht⟩ := Circle.exp_surjective (turn w)
    have hw : turn w = Circle.exp (2 * π * (t / (2 * π))) := by
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', ht]
    show c.invFun (d (R (circleVector w))) = (ρ (turn w) : S.surface.carrier)
    have hcv : circleVector (Circle.exp (2 * π * (t / (2 * π)))) = turnPolar (t / (2 * π), 1) := by
      ext i
      fin_cases i <;>
        simp [circleVector, turnPolar, Circle.coe_exp, Complex.orthonormalBasisOneI_repr_apply,
          Complex.exp_re, Complex.exp_im]
    rw [hRw, hw, hρ, hcv, hband _ 1 one_pos, mul_one, invFun_toFun (band_notMem_range hσ)]
  have hclass : loopHomologyClass (ρ.comp turn) =
      (if capSign c d then (1 : ℤ) else -1) • loopHomologyClass ρ := by
    cases hs : capSign c d
    · have : ρ.comp turn = ρ.comp ⟨fun w => w⁻¹, by fun_prop⟩ :=
        ContinuousMap.ext fun w => by simp [turn, hs]
      rw [this, loopHomologyClass_inv]
      simp
    · have : ρ.comp turn = ρ := ContinuousMap.ext fun w => by simp [turn, hs]
      rw [this]
      simp
  rw [IsPointMeridian.loopHomologyClass_eq hδ hε, RelativeCohomologyOne.toHomologyHom_map,
    singularHomologyMap_loopHomologyClass, hproj, hclass, hρκ, map_zsmul, smul_smul,
    show ((if capSign c d then (-1 : ℤ) else 1) * if capSign c d then 1 else -1) = -1 by
      split_ifs <;> norm_num, neg_one_zsmul]
  exact h.weightDegree_core κ hκ

/-- A meridian of an old point has the degree of its colour. -/
theorem weightDegree_castAdd (i : Fin S.numPoints)
    {δ : C(Circle, ↥(range fun i => (h.point i).proj)ᶜ)}
    (hδ : IsPointMeridian c.surface (range fun i => (h.point i).proj) (c.toFun (S.point i).proj)
      δ) :
    UnrolledWeightModule.weightDegree ((if S.sign i then (-1 : ℤ) else 1) •
      RelativeCohomologyOne.toHomologyHom (RelativeCohomologyOne.map h.cutInv h.mapsTo_cutInv
        S.omega) (loopHomologyClass δ)) (S.colour i) := by
  obtain ⟨φ, hl, hi, ho, hP, h0, hw⟩ := hδ
  have hoff : ∀ v, φ v ∈ ({c.disc₁ 0, c.disc₂ 0}ᶜ : Set c.surface.carrier) := fun v hv => by
    have hv0 : v = 0 := (hP v).1 (by rw [h.proj_point_range]; exact .inr hv)
    rw [hv0, h0] at hv
    exact c.mapsTo_toFun (h.point_mem_compl i) hv
  have hor : IsOrientationPreserving (standardOrientation 2) S.surface.orientation
      (c.invFun ∘ φ) := fun v => by
    have hinv : PreservesOrientationAt c.surface.orientation S.surface.orientation c.invFun
        (φ v) := by
      have hd := isLocalDiffeomorphAt_toFun (c := c) (c.mapsTo_invFun (hoff v))
      refine PreservesOrientationAt.of_comp_left (g := c.toFun)
        (c.preservesOrientationAt _ (c.mapsTo_invFun (hoff v))) ?_
        (hd.mdifferentiableAt (by simp))
        ((isLocalDiffeomorphAt_invFun (hoff v)).mdifferentiableAt (by simp))
      refine PreservesOrientationAt.congr (preservesOrientationAt_id (φ v)) ?_
      filter_upwards [(Set.toFinite _).isClosed.isOpen_compl.mem_nhds (hoff v)] with w hw'
      exact c.rightInvOn hw'
    exact hinv.comp (ho v) ((isLocalDiffeomorphAt_invFun (hoff v)).mdifferentiableAt (by simp))
      ((hl v).mdifferentiableAt (by simp))
  have hm : IsPointMeridian S.surface S.points (S.point i).proj (h.cutInv.comp δ) :=
    ⟨c.invFun ∘ φ, fun v => (hl v).comp _ _ (isLocalDiffeomorphAt_invFun (hoff v)),
      fun u v e => hi ((c.rightInvOn (hoff u)).symm.trans
        ((congrArg c.toFun e).trans (c.rightInvOn (hoff v)))), hor,
      fun v => by
        rw [← hP v, h.proj_point_range]
        refine ⟨fun hv => .inl ⟨_, hv, c.rightInvOn (hoff v)⟩, ?_⟩
        rintro (⟨_, ⟨j, rfl⟩, hj⟩ | hv)
        · exact ⟨j, by
            show (S.point j).proj = c.invFun (φ v)
            rw [← hj, invFun_toFun (h.point_mem_compl j)]⟩
        · exact absurd hv (hoff v),
      by rw [comp_apply, h0, invFun_toFun (h.point_mem_compl i)],
      fun w => congrArg c.invFun (hw w)⟩
  rw [RelativeCohomologyOne.toHomologyHom_map, singularHomologyMap_loopHomologyClass]
  exact S.omega_meridian i _ hm

/-- The surface cut and capped, with the old points, the two centres, the old base points, a
Lagrangian and the class pulled back. -/
@[reducible]
def cutSurface (L : Submodule ℝ (RealFirstCohomology c.surface.carrier))
    (hL : IsLagrangian c.surface.cupForm L) : DecoratedSurface r where
  surface := c.surface
  lagrangian := L
  isLagrangian := hL
  numComponents := S.numComponents
  basePoint k := c.toFun (S.basePoint k)
  bijective_component := h.bijective_component
  numPoints := S.numPoints + 2
  point := h.point
  vector_ne_zero i := by
    induction i using Fin.addCases with
    | left i =>
      rw [h.point_castAdd]
      exact fun e => S.vector_ne_zero i ((bijective_differential
        (isLocalDiffeomorphAt_toFun (h.point_mem_compl i)) (by simp)).1 (e.trans (map_zero _).symm))
    | right k =>
      rw [h.point_natAdd]
      fin_cases k
      exacts [capPoint_vector_ne_zero c c.isLocalDiffeomorph_disc₁,
        capPoint_vector_ne_zero c c.isLocalDiffeomorph_disc₂]
  injective_point i j := by
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        intro e
        simp only [h.point_castAdd] at e
        rw [S.injective_point (((invFun_toFun (h.point_mem_compl i)).symm.trans
          ((congrArg c.invFun e).trans (invFun_toFun (h.point_mem_compl j)))))]
      | right k =>
        intro e
        simp only [h.point_castAdd, h.point_natAdd] at e
        fin_cases k
        exacts [absurd e (toFun_ne (h.point_mem_compl i)).1,
          absurd e (toFun_ne (h.point_mem_compl i)).2]
    | right k =>
      induction j using Fin.addCases with
      | left j =>
        intro e
        simp only [h.point_castAdd, h.point_natAdd] at e
        fin_cases k
        exacts [absurd e.symm (toFun_ne (h.point_mem_compl j)).1,
          absurd e.symm (toFun_ne (h.point_mem_compl j)).2]
      | right l =>
        intro e
        simp only [h.point_natAdd] at e
        fin_cases k <;> fin_cases l
        exacts [rfl, absurd e disc₁_ne_disc₂, absurd e.symm disc₁_ne_disc₂, rfl]
  point_ne_basePoint i k e := by
    induction i using Fin.addCases with
    | left i =>
      rw [h.point_castAdd] at e
      exact S.point_ne_basePoint i k ((invFun_toFun (h.point_mem_compl i)).symm.trans
        ((congrArg c.invFun e).trans (invFun_toFun (h.basePoint_mem_compl k))))
    | right l =>
      rw [h.point_natAdd] at e
      fin_cases l
      exacts [(toFun_ne (h.basePoint_mem_compl k)).1 e.symm,
        (toFun_ne (h.basePoint_mem_compl k)).2 e.symm]
  sign := Fin.addCases S.sign ![capSign c c.disc₁, capSign c c.disc₂]
  colour := Fin.addCases S.colour fun _ => U
  omega := RelativeCohomologyOne.map h.cutInv h.mapsTo_cutInv S.omega
  omega_meridian i δ hδ := by
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.addCases_left]
      rw [h.point_castAdd] at hδ
      exact h.weightDegree_castAdd i hδ
    | right k =>
      simp only [Fin.addCases_right]
      rw [h.point_natAdd] at hδ
      fin_cases k
      exacts [h.weightDegree_capPoint (.inl rfl) hδ, h.weightDegree_capPoint (.inr rfl) hδ]

end IsBandCut

end DecoratedSurface

end Canon

end
