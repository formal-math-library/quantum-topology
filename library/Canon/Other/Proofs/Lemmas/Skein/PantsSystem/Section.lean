import Canon.Other.Proofs.Lemmas.Manifold.EndDiscs.Circle
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Tube
import Canon.Other.Proofs.Lemmas.Skein.PantsSystem.SectionArc
import Canon.Other.Proofs.Lemmas.Skein.ThreadedBasis.InteriorPush
import Canon.Other.Proofs.Lemmas.Skein.Transverse
import Canon.Other.Proofs.Lemmas.TQFT.StandardCollar
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Action
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Circles
import Canon.Other.Proofs.Skein.Torus.Orientation

/-!
# Closed curves of the standard surface over section arcs

Over a section arc of the planar region lies one simple closed curve of the standard surface. It
changes sheets at the two ends of the arc and nowhere else. Two such curves over arcs that cross
transversely in one interior point cross transversely in the two points above it, with opposite
signs, as the reflection in the horizontal plane exchanges these and reverses orientation.

## Main results

* `Canon.StandardSurface.IsSectionArc.exists_curve`: the curve.
* `Canon.StandardSurface.IsSectionArc.exists_gates`: its changes of sheet.
* `Canon.StandardSurface.IsSectionArc.exists_crossing`: the crossing of two such curves.
* `Canon.StandardSurface.isOrientationReversing_mirror`: the reflection reverses orientation.
-/

noncomputable section

open Set Filter Function Module TopologicalSpace
open scoped Topology Manifold ContDiff

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- The horizontal projection of space. -/
def horizontal : Space →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).prod (EuclideanSpace.proj (1 : Fin 3))

@[simp] theorem horizontal_apply (w : Space) : horizontal w = (w 0, w 1) := rfl

/-- The differential of the horizontal coordinates of the surface. -/
def planeDifferential (p : Surface g) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
  horizontal.comp (differential (𝓡 2) (𝓡 3) incl p)

/-- The derivative of the horizontal coordinates. -/
theorem hasMFDerivAt_plane (p : Surface g) :
    HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) (plane (g := g)) p (planeDifferential p) :=
  horizontal.hasFDerivAt.hasMFDerivAt.comp p
    (contMDiff_incl.mdifferentiableAt (by simp)).hasMFDerivAt

/-- The horizontal velocity of a curve of the surface. -/
theorem hasDerivAt_plane_curve (γ : SimpleClosedCurve (𝓡 2) (Surface g)) (t : ℝ) :
    HasDerivAt (fun s => plane (γ s)) (planeDifferential (γ t) (γ.velocity t)) t := by
  have hd : HasDerivAt (fun r => incl (γ r)) (deriv (fun r => incl (γ r)) t) t :=
    ((contMDiff_incl.comp γ.contMDiff_toFun).contDiff.differentiable (by simp) t).hasDerivAt
  have h := horizontal.hasFDerivAt.comp_hasDerivAt t hd
  rw [← differential_incl_velocity (fun _ => rfl) hd] at h
  exact h

/-- The profile of the plane is smooth. -/
theorem contDiff_planeProfile : ContDiff ℝ ∞ (planeProfile g) :=
  (contDiff_profile g).comp (contDiff_piLp' 2 fun i => by fin_cases i <;> simp <;> fun_prop)

/-- The squared height of a point of the surface is the profile of the plane. -/
theorem sq_height_eq_planeProfile (p : Surface g) :
    incl p 2 ^ 2 = planeProfile g (plane p) :=
  (sq_height p).trans (profile_congr (by simp [plane]) (by simp [plane]))

/-- The derivative of the rounded profile by the horizontal and the vertical direction. -/
theorem fderiv_rounded_eq (q w : Space) :
    fderiv ℝ (rounded g) q w =
      fderiv ℝ (planeProfile g) (horizontal q) (horizontal w) - 2 * q 2 * w 2 := by
  have e : rounded g = fun r => planeProfile g (horizontal r) - r 2 ^ 2 := funext fun r =>
    congrArg (· - r 2 ^ 2) (profile_congr (by simp) (by simp))
  have h1 := ((contDiff_planeProfile (g := g)).differentiable (by simp)
    (horizontal q)).hasFDerivAt.comp q horizontal.hasFDerivAt
  have h2 := ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt (x := q)).pow 2
  have h : HasFDerivAt (fun r => planeProfile g (horizontal r) - r 2 ^ 2) _ q := h1.sub h2
  rw [e, h.fderiv]
  simp

/-- The tangent vectors of the surface are the vectors of space killed by the rounded profile. -/
theorem exists_differential_incl_eq {p : Surface g} {w : Space}
    (hw : fderiv ℝ (rounded g) (incl p) w = 0) :
    ∃ v, differential (𝓡 2) (𝓡 3) incl p v = w := by
  set D := (fderiv ℝ (rounded g) (incl p)).toLinearMap
  set A := (differential (𝓡 2) (𝓡 3) incl p).toLinearMap
  have hne : D ≠ 0 := fun h => fderiv_rounded_ne_zero (toFun_incl p)
    (ContinuousLinearMap.coe_injective h)
  have hker : finrank ℝ (LinearMap.ker D) = 2 := by
    have h := D.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective hne), finrank_top, finrank_self,
      finrank_euclideanSpace_fin] at h
    omega
  have hle : LinearMap.range A ≤ LinearMap.ker D := by
    rintro _ ⟨v, rfl⟩
    exact StandardCollar.fderiv_rounded_differential_incl g p v
  have heq : LinearMap.range A = LinearMap.ker D := Submodule.eq_of_le_of_finrank_eq hle (by
    rw [hker, LinearMap.finrank_range_of_inj (injective_differential_incl p),
      finrank_euclideanSpace_fin])
  exact heq.ge hw

/-- Off the equator the horizontal coordinates are regular. -/
theorem injective_planeDifferential {p : Surface g} (hp : incl p 2 ≠ 0) :
    Injective (planeDifferential p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  set w := differential (𝓡 2) (𝓡 3) incl p v
  have hh : horizontal w = 0 := hv
  have h : fderiv ℝ (rounded g) (incl p) w = 0 :=
    StandardCollar.fderiv_rounded_differential_incl g p v
  rw [fderiv_rounded_eq, hh, map_zero, zero_sub, neg_eq_zero] at h
  have h2 : w 2 = 0 := by simpa [hp] using h
  refine injective_differential_incl p (Eq.trans ?_ (map_zero _).symm)
  simp only [horizontal_apply, Prod.mk_eq_zero] at hh
  ext i
  fin_cases i
  exacts [hh.1, hh.2, h2]

/-- Off the equator every horizontal vector is the image of a tangent vector. -/
theorem surjective_planeDifferential {p : Surface g} (hp : incl p 2 ≠ 0) :
    Surjective (planeDifferential p) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
    (f := (planeDifferential p).toLinearMap)).1 (injective_planeDifferential hp)

/-- The lifts of a point of the region lie over it. -/
theorem plane_lift (b : Bool) {w : ℝ × ℝ} (hw : InRegion g w) : plane (lift g b w) = w := by
  simp [plane, incl_lift b hw]

/-- The height of a lift. -/
theorem height_lift (b : Bool) {w : ℝ × ℝ} (hw : InRegion g w) :
    incl (lift g b w) 2 = sign b * √(planeProfile g w) := by
  simp [incl_lift b hw, planeProfile]

/-- The reflection keeps the horizontal coordinates. -/
@[simp] theorem plane_mirror (p : Surface g) : plane (mirror g p) = plane p := by
  simp [plane, incl_mirror]

/-- The differential of the reflection, seen in space. -/
theorem differential_incl_mirror (p : Surface g) (v : EuclideanSpace ℝ (Fin 2)) :
    differential (𝓡 2) (𝓡 3) incl (mirror g p) (differential (𝓡 2) (𝓡 2) (mirror g) p v) =
      differential (𝓡 2) (𝓡 3) incl p v -
        (2 * differential (𝓡 2) (𝓡 3) incl p v 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  let R : Space →L[ℝ] Space := ContinuousLinearMap.id ℝ Space -
    (2 : ℝ) • (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  have e : incl ∘ mirror g = R ∘ incl (f := regular g) := funext fun y => by
    rw [Function.comp_apply, incl_mirror]
    ext i
    fin_cases i <;> simp [R, two_mul]
  have hm : MDifferentiableAt (𝓡 2) (𝓡 2) (mirror g) p :=
    (mirrorDiffeo g).contMDiff_toFun.mdifferentiableAt (by simp)
  have hi : ∀ y : Surface g, MDifferentiableAt (𝓡 2) (𝓡 3) (incl (f := regular g)) y := fun y =>
    contMDiff_incl.mdifferentiableAt (by simp)
  have h1 := differential_comp (I := 𝓡 2) (J := 𝓡 2) (K := 𝓡 3) (f := mirror g) (x := p)
    (hi _) hm
  have h2 := differential_comp (I := 𝓡 2) (J := 𝓡 3) (K := 𝓡 3) (g := ⇑R) (x := p)
    R.hasFDerivAt.differentiableAt.mdifferentiableAt (hi p)
  have hR : differential (𝓡 3) (𝓡 3) (⇑R) (incl p) = R := by
    show mfderiv (𝓡 3) (𝓡 3) (⇑R) (incl p) = _
    rw [mfderiv_eq_fderiv, R.fderiv]
  rw [e, h2, hR] at h1
  refine (DFunLike.congr_fun h1 v).symm.trans ?_
  simp [R, smul_smul]

/-- The differential of the reflection keeps the horizontal part. -/
theorem planeDifferential_mirror (p : Surface g) (v : EuclideanSpace ℝ (Fin 2)) :
    planeDifferential (mirror g p) (differential (𝓡 2) (𝓡 2) (mirror g) p v) =
      planeDifferential p v := by
  simp [planeDifferential, differential_incl_mirror]

/-- The differential of the reflection is bijective. -/
theorem bijective_differential_mirror (p : Surface g) :
    Bijective (differential (𝓡 2) (𝓡 2) (mirror g) p) :=
  bijective_differential (((mirrorDiffeo g).isLocalDiffeomorph) p) (by simp : (∞ : ℕ∞ω) ≠ 0)

/-- The reflection in the horizontal plane reverses every orientation. -/
theorem isOrientationReversing_mirror (o : ManifoldOrientation (𝓡 2) (Surface g)) :
    IsOrientationReversing o o (mirror g) := fun y => by
  have hb : ∀ p : Surface g, Bijective (differential (𝓡 2) (𝓡 2) (mirror g) p) :=
    bijective_differential_mirror
  refine PreservesOrientationAt.of_isPreconnected (o' := -o) isPreconnected_univ
    (fun p _ => (((mirrorDiffeo g).contMDiff_toFun p).of_le (by simp)))
    (fun p _ => hb p) (mem_univ (base g)) ?_ (mem_univ y)
  refine (preservesOrientationAt_or_neg (hb (base g))).resolve_left fun h => ?_
  set q : Space := incl (base g) with hqdef
  have hq : q = !₂[-(3 * (g : ℝ) + 2), 0, 0] := incl_base g
  have hk : factor g none q = 0 := by simp [hq, factor]; ring
  obtain ⟨c, -, -, h1⟩ := exists_fderiv_rounded_horizontal hk (by simp [hq])
  have ht : fderiv ℝ (rounded g) q (EuclideanSpace.single 1 1) = 0 := by rw [h1]; simp [hq]
  have hv : fderiv ℝ (rounded g) q (EuclideanSpace.single 2 1) = 0 := by
    rw [fderiv_rounded_vertical]; simp [hq]
  obtain ⟨v, hv⟩ := exists_differential_incl_eq (p := base g) hv
  obtain ⟨w, hw⟩ := exists_differential_incl_eq (p := base g) ht
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    differential (𝓡 2) (𝓡 2) (mirror g) (base g)
  have hD : ∀ u, differential (𝓡 2) (𝓡 3) incl (base g) (D u) =
      differential (𝓡 2) (𝓡 3) incl (base g) u - (2 * differential (𝓡 2) (𝓡 3) incl (base g) u 2) •
        EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := fun u => by
    have := differential_incl_mirror (base g) u
    rwa [mirror_base] at this
  have hDv : D v = -v := injective_differential_incl (base g) (by
    rw [hD, map_neg, hv]; ext i; fin_cases i <;> simp [show (1 : ℝ) - 2 = -1 by norm_num])
  have hDw : D w = w := injective_differential_incl (base g) (by rw [hD, hw]; simp)
  have hli : LinearIndependent ℝ ![v, w] := LinearIndependent.pair_iff.2 fun a b hab => by
    have e := congrArg (differential (𝓡 2) (𝓡 3) incl (base g)) hab
    rw [map_add, map_smul, map_smul, map_zero, hv, hw] at e
    exact ⟨by simpa using congrArg (fun z : Space => z 2) e,
      by simpa using congrArg (fun z : Space => z 1) e⟩
  set b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb0 : b 0 = v := by simp [b]
  have hb1 : b 1 = w := by simp [b]
  have hdet : LinearMap.det D.toLinearMap = -1 := by
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hb0, hb1, hDv, hDw,
      map_neg, Finsupp.neg_apply]
    simp [← hb0, ← hb1]
  unfold PreservesOrientationAt at h
  rw [mirror_base, preservesOrientation_self_iff_det_pos] at h
  linarith [hdet ▸ h]

/-- Two parameters less than a period apart with one image are equal. -/
theorem _root_.Canon.SimpleClosedCurve.eq_of_apply_eq_of_lt {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] (γ : SimpleClosedCurve (𝓡 2) F) {s t : ℝ}
    (h : γ s = γ t) (h₁ : s < t + 1) (h₂ : t < s + 1) : s = t := by
  obtain ⟨n, rfl⟩ := γ.injective_mod _ _ h
  have h3 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
  have h4 : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
  simp [show n = 0 by omega]

/-- Every parameter has a translate in each period. -/
theorem _root_.Canon.SimpleClosedCurve.exists_add_int_mem_Ico {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] (γ : SimpleClosedCurve (𝓡 2) F) (a s : ℝ) :
    ∃ n : ℤ, s + n ∈ Ico a (a + 1) ∧ γ (s + n) = γ s := by
  refine ⟨-⌊s - a⌋, ⟨?_, ?_⟩, by simpa using (γ.periodic.int_mul (-⌊s - a⌋)) s⟩ <;> push_cast <;>
    linarith [Int.floor_le (s - a), Int.lt_floor_add_one (s - a)]

namespace IsSectionArc

variable {h : ℝ × ℝ → ℝ} {O S : Set (ℝ × ℝ)} {e e' : ℝ × ℝ}

/-- The points of a section arc are in the region. -/
theorem inRegion (hS : IsSectionArc g h O S e e') {q : ℝ × ℝ} (hq : q ∈ S) : InRegion g q := by
  rw [hS.eq_level] at hq; exact hq.2.1

/-- The points of a section arc are in its open set and on its level. -/
theorem mem_open (hS : IsSectionArc g h O S e e') {q : ℝ × ℝ} (hq : q ∈ S) :
    q ∈ O ∧ h q = 0 := by
  rw [hS.eq_level] at hq; exact ⟨hq.1, hq.2.2⟩

/-- The ends of a section arc. -/
theorem ends_mem (hS : IsSectionArc g h O S e e') {q : ℝ × ℝ} (hq : q = e ∨ q = e') :
    q ∈ S ∧ planeProfile g q = 0 :=
  (hS.zero_iff q).2 hq

/-- Over a section arc the equator is met above the ends alone. -/
theorem height_eq_zero_iff (hS : IsSectionArc g h O S e e') {p : Surface g} (hp : plane p ∈ S) :
    incl p 2 = 0 ↔ plane p = e ∨ plane p = e' := by
  rw [← hS.zero_iff, ← sq_height_eq_planeProfile]
  simp [hp]

/-- Every point over a section arc is a point where the level is regular on the surface. -/
theorem exists_fderiv_planeDifferential_ne (hS : IsSectionArc g h O S e e') {p : Surface g}
    (hp : plane p ∈ S) : ∃ v, fderiv ℝ h (plane p) (planeDifferential p v) ≠ 0 := by
  by_cases hz : incl p 2 = 0
  · set D := (fderiv ℝ (planeProfile g) (plane p)).toLinearMap
    have hker : LinearMap.ker D ≠ ⊥ := fun hbot => by
      have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 hbot)
      simp at this
    obtain ⟨a, ha, hane⟩ := (Submodule.ne_bot_iff _).1 hker
    have hl : fderiv ℝ (rounded g) (incl p) !₂[a.1, a.2, 0] = 0 := by
      rw [fderiv_rounded_eq, hz, show horizontal (incl p) = plane p from rfl]
      simpa [D] using ha
    obtain ⟨v, hv⟩ := exists_differential_incl_eq hl
    refine ⟨v, fun h0 => hane (hS.transverse _ ((hS.height_eq_zero_iff hp).1 hz) a ?_ ha)⟩
    rwa [show planeDifferential p v = a by simp [planeDifferential, hv]] at h0
  · obtain ⟨a, ha⟩ : ∃ a, fderiv ℝ h (plane p) a ≠ 0 := by
      by_contra! hc
      exact hS.regular _ hp (ContinuousLinearMap.ext hc)
    obtain ⟨v, rfl⟩ := surjective_planeDifferential hz a
    exact ⟨v, ha⟩

/-- The surface over a section arc is preconnected. -/
theorem isPreconnected_preimage (hS : IsSectionArc g h O S e e') :
    IsPreconnected (plane (g := g) ⁻¹' S) := by
  have hcont : ∀ b, ContinuousOn (lift g b) S := fun b =>
    (continuousOn_iff_continuous_domRestrict.2
      (continuous_lift b (f := fun x : {w | InRegion g w} => (x : ℝ × ℝ)) continuous_subtype_val
        fun x => x.2)).mono fun q hq => hS.inRegion hq
  have hsplit : plane (g := g) ⁻¹' S = lift g true '' S ∪ lift g false '' S := by
    ext p
    constructor
    · intro hp
      rcases le_total 0 (incl p 2) with hz | hz
      · exact .inl ⟨plane p, hp, lift_plane (by simpa [sign] using hz)⟩
      · exact .inr ⟨plane p, hp, lift_plane (by simpa [sign] using hz)⟩
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) <;>
        simpa [plane_lift _ (hS.inRegion hq)] using hq
  obtain ⟨he, he0⟩ := hS.ends_mem (.inl rfl)
  have hin := hS.inRegion he
  have e0 : lift g true e = lift g false e := isEmbedding_incl.injective (by
    rw [incl_lift _ hin, incl_lift _ hin]
    simp [show profile g !₂[e.1, e.2, 0] = 0 from he0])
  rw [hsplit]
  exact (hS.isPreconnected.image _ (hcont true)).union' ⟨lift g true e, mem_image_of_mem _ he,
    e0 ▸ mem_image_of_mem _ he⟩ (hS.isPreconnected.image _ (hcont false))

/-- **The curve over a section arc.** The surface over a section arc is one simple closed curve,
which is on the equator exactly above the two ends. -/
theorem exists_curve (hS : IsSectionArc g h O S e e') :
    ∃ γ : SimpleClosedCurve (𝓡 2) (Surface g), γ.range = plane ⁻¹' S ∧
      ∀ t, incl (γ t) 2 = 0 ↔ plane (γ t) = e ∨ plane (γ t) = e' := by
  have : SecondCountableTopology (Surface g) :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (Surface g)
  let U : Opens (Surface g) := ⟨plane ⁻¹' O, hS.isOpen.preimage continuous_plane⟩
  let F : U → ℝ := fun x => h (plane (x : Surface g))
  have hF : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ F := fun x =>
    ((hS.contDiffOn.contDiffAt (hS.isOpen.mem_nhds x.2)).contMDiffAt.comp _
      (contMDiff_plane.contMDiffAt)).comp x contMDiff_subtype_val.contMDiffAt
  have hlevel : F ⁻¹' {0} = Subtype.val ⁻¹' (plane (g := g) ⁻¹' S) := by
    ext x
    rw [mem_preimage, mem_preimage, mem_preimage, hS.eq_level]
    exact ⟨fun h0 => ⟨x.2, inRegion_plane _, h0⟩, fun h0 => h0.2.2⟩
  have hS' : plane (g := g) ⁻¹' S ⊆ range (Subtype.val : U → Surface g) := fun p hp =>
    ⟨⟨p, (hS.mem_open hp).1⟩, rfl⟩
  have hcpt : IsCompact (plane (g := g) ⁻¹' S) :=
    (hS.isCompact.isClosed.preimage continuous_plane).isCompact
  have hc : IsCompact (F ⁻¹' {0}) := by
    rw [hlevel, Topology.IsInducing.subtypeVal.isCompact_iff]
    erw [image_preimage_eq_of_subset hS']
    exact hcpt
  have hreg : ∀ x, F x = 0 → ¬ IsCriticalPoint (𝓡 2) F x := fun x hx hcrit => by
    have hp : plane (x : Surface g) ∈ S := by
      rw [hS.eq_level]; exact ⟨x.2, inRegion_plane _, hx⟩
    obtain ⟨v, hv⟩ := hS.exists_fderiv_planeDifferential_ne hp
    obtain ⟨u, hu⟩ := (ManifoldOrientation.bijective_differential_val (I := 𝓡 2) U x).2 v
    rw [← hu] at hv
    have hh : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) h (plane (x : Surface g))
        (fderiv ℝ h (plane (x : Surface g))) :=
      ((hS.contDiffOn.contDiffAt (hS.isOpen.mem_nhds x.2)).differentiableAt
        (by simp)).hasFDerivAt.hasMFDerivAt
    have hd := (hh.comp _ (hasMFDerivAt_plane (x : Surface g))).comp x
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)).hasMFDerivAt
    have h0 := hd.mfderiv
    exact hv (DFunLike.congr_fun (h0.symm.trans hcrit.2) u)
  obtain ⟨n, δ, hdisj, hcover⟩ :=
    exists_levelCurves ((StandardCollar.orientation g).restrict U) hF hc hreg
  have hval : ContMDiff (𝓡 2) (𝓡 2) ∞ (Subtype.val : U → Surface g) := contMDiff_subtype_val
  let c : Fin n → SimpleClosedCurve (𝓡 2) (Surface g) := fun i =>
    (δ i).map (J := 𝓡 2) hval Subtype.val_injective fun x =>
      (ManifoldOrientation.bijective_differential_val (I := 𝓡 2) U x).1
  have hcr : ∀ i, (c i).range = Subtype.val '' (δ i).range := fun i =>
    range_comp Subtype.val (δ i).toFun
  have hcrange : plane (g := g) ⁻¹' S = ⋃ i, (c i).range := by
    simp only [hcr, ← image_iUnion, ← hcover, hlevel]
    exact (image_preimage_eq_of_subset hS').symm
  have hclosed : ∀ i, IsClosed (c i).range := fun i =>
    ((c i).periodic.compact_of_continuous one_ne_zero
      (c i).contMDiff_toFun.continuous).isClosed
  obtain ⟨he, -⟩ := hS.ends_mem (.inl rfl)
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcrange.subset
    (show lift g true e ∈ plane ⁻¹' S by simpa [plane_lift _ (hS.inRegion he)] using he))
  refine ⟨c i, subset_antisymm ((subset_iUnion (fun i => (c i).range) i).trans hcrange.ge) ?_,
    fun t => hS.height_eq_zero_iff (hcrange.ge (mem_iUnion.2 ⟨i, mem_range_self t⟩))⟩
  intro p hp
  by_contra hpi
  obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hS.isPreconnected_preimage (c i).range
    (⋃ j ∈ {j | j ≠ i}, (c j).range) (hclosed i)
    ((toFinite _).isClosed_biUnion fun j _ => hclosed j)
    (fun x hx => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcrange.subset hx)
      exact (eq_or_ne j i).elim (fun e => .inl (e ▸ hj)) fun hne => .inr (mem_biUnion hne hj))
    ⟨_, hcrange.ge (mem_iUnion.2 ⟨i, hi⟩), hi⟩
    (by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcrange.subset hp)
      exact ⟨p, hp, mem_biUnion (show j ≠ i from fun e => hpi (e ▸ hj)) hj⟩)
  obtain ⟨j, hne, hj⟩ := mem_iUnion₂.1 hy'
  rw [hcr] at hy hj
  obtain ⟨a, ha, hay⟩ := hy
  obtain ⟨b, hb, hby⟩ := hj
  exact disjoint_left.1 (hdisj hne) hb (Subtype.val_injective (hay.trans hby.symm) ▸ ha)

variable {γ : SimpleClosedCurve (𝓡 2) (Surface g)}

/-- The curve over a section arc lies over it. -/
theorem plane_curve_mem (hγ : γ.range = plane ⁻¹' S) (t : ℝ) : plane (γ t) ∈ S :=
  hγ.subset (mem_range_self t)

/-- The height of a curve over a section arc is continuous. -/
theorem continuous_height (γ : SimpleClosedCurve (𝓡 2) (Surface g)) :
    Continuous fun t => incl (γ t) 2 :=
  (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous.comp
    (contMDiff_incl.continuous.comp γ.contMDiff_toFun.continuous)

/-- **The gates of the curve over a section arc.** Between a parameter on the upper and one on the
lower sheet the curve changes sheets exactly above one end and above the other. -/
theorem exists_gates (hS : IsSectionArc g h O S e e') (hγ : γ.range = plane ⁻¹' S) {s₀ s₁ : ℝ}
    (h₀ : 0 < incl (γ s₀) 2) (h₁ : incl (γ s₁) 2 < 0) (hs : s₁ ∈ Ioo s₀ (s₀ + 1)) :
    ∃ u ∈ Ioo s₀ s₁, ∃ u' ∈ Ioo s₁ (s₀ + 1),
      (plane (γ u) = e ∧ plane (γ u') = e' ∨ plane (γ u) = e' ∧ plane (γ u') = e) ∧
      (∀ t ∈ Icc s₀ u, 0 ≤ incl (γ t) 2) ∧ (∀ t ∈ Icc u' (s₀ + 1), 0 ≤ incl (γ t) 2) ∧
      ∀ t ∈ Icc u u', incl (γ t) 2 ≤ 0 := by
  set z : ℝ → ℝ := fun t => incl (γ t) 2
  have hz : Continuous z := continuous_height γ
  have hper : z (s₀ + 1) = z s₀ := congrArg (fun p => incl p 2) (γ.periodic s₀)
  have hp1 : 0 < z (s₀ + 1) := by rw [hper]; exact h₀
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Ioo' hs.1.le hz.continuousOn
    (show (0 : ℝ) ∈ Ioo (z s₁) (z s₀) from ⟨h₁, h₀⟩)
  obtain ⟨u', hu', hu0'⟩ := intermediate_value_Ioo hs.2.le hz.continuousOn
    (show (0 : ℝ) ∈ Ioo (z s₁) (z (s₀ + 1)) from ⟨h₁, hp1⟩)
  have hmem := plane_curve_mem (γ := γ) hγ
  have hend : ∀ r, z r = 0 → plane (γ r) = e ∨ plane (γ r) = e' := fun r hr =>
    (hS.height_eq_zero_iff (hmem r)).1 hr
  have hinj : ∀ r r', z r = 0 → z r' = 0 → r ∈ Icc s₀ (s₀ + 1) → r' ∈ Icc s₀ (s₀ + 1) →
      plane (γ r) = plane (γ r') → r = r' := fun r r' hr hr' hm hm' he => by
    have hne : ∀ a, z a = 0 → a ∈ Icc s₀ (s₀ + 1) → a < s₀ + 1 := fun a ha ha' =>
      ha'.2.lt_of_ne fun e => hp1.ne' (e ▸ ha)
    refine γ.eq_of_apply_eq_of_lt ?_ (by linarith [hne r hr hm, hm'.1])
      (by linarith [hne r' hr' hm', hm.1])
    rw [← lift_plane (b := true) (p := γ r) (by simp [sign]; exact hr.ge), he,
      lift_plane (b := true) (p := γ r') (by simp [sign]; exact hr'.ge)]
  have huI : u ∈ Icc s₀ (s₀ + 1) := ⟨hu.1.le, by linarith [hu.2, hs.2]⟩
  have huI' : u' ∈ Icc s₀ (s₀ + 1) := ⟨by linarith [hu'.1, hs.1], hu'.2.le⟩
  have hne : plane (γ u) ≠ plane (γ u') := fun he =>
    (hu.2.trans hu'.1).ne (hinj _ _ hu0 hu0' huI huI' he)
  have honly : ∀ r ∈ Icc s₀ (s₀ + 1), z r = 0 → r = u ∨ r = u' := fun r hr hr0 => by
    rcases hend r hr0 with h | h <;> rcases hend u hu0 with h' | h' <;>
      rcases hend u' hu0' with h'' | h''
    all_goals
      first
        | exact .inl (hinj _ _ hr0 hu0 hr huI (h.trans h'.symm))
        | exact .inr (hinj _ _ hr0 hu0' hr huI' (h.trans h''.symm))
        | exact absurd (h'.trans h''.symm) hne
  refine ⟨u, hu, u', hu', ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rcases hend u hu0 with a | a <;> rcases hend u' hu0' with b | b
    exacts [absurd (a.trans b.symm) hne, .inl ⟨a, b⟩, .inr ⟨a, b⟩, absurd (a.trans b.symm) hne]
  · by_contra! hc
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo' ht.1 hz.continuousOn
      (show (0 : ℝ) ∈ Ioo (z t) (z s₀) from ⟨hc, h₀⟩)
    rcases honly r ⟨hr.1.le, by linarith [hr.2, ht.2, huI.2]⟩ hr0 with rfl | rfl <;>
      linarith [hr.2, ht.2, hu.2, hu'.1]
  · by_contra! hc
    obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo ht.2 hz.continuousOn
      (show (0 : ℝ) ∈ Ioo (z t) (z (s₀ + 1)) from ⟨hc, hp1⟩)
    rcases honly r ⟨by linarith [hr.1, ht.1, huI'.1], hr.2.le⟩ hr0 with rfl | rfl <;>
      linarith [hr.1, ht.1, hu.2, hu'.1]
  · by_contra! hc
    rcases le_total t s₁ with hts | hts
    · obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo' hts hz.continuousOn
        (show (0 : ℝ) ∈ Ioo (z s₁) (z t) from ⟨h₁, hc⟩)
      rcases honly r ⟨by linarith [hr.1, ht.1, hu.1], by linarith [hr.2, hs.2]⟩ hr0 with
        rfl | rfl <;> linarith [hr.1, hr.2, ht.1, hu'.1]
    · obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo hts hz.continuousOn
        (show (0 : ℝ) ∈ Ioo (z s₁) (z t) from ⟨h₁, hc⟩)
      rcases honly r ⟨by linarith [hr.1, hs.1], by linarith [hr.2, ht.2, huI'.2]⟩ hr0 with
        rfl | rfl <;> linarith [hr.1, hr.2, ht.2, hu.2]

/-- Above an interior point the curve over a section arc has one parameter on each sheet. -/
theorem exists_lift_params (hS : IsSectionArc g h O S e e') (hγ : γ.range = plane ⁻¹' S)
    {q : ℝ × ℝ} (hq : q ∈ S) (hpos : 0 < planeProfile g q) :
    ∃ s₀ s₁, s₁ ∈ Ioo s₀ (s₀ + 1) ∧ γ s₀ = lift g true q ∧ γ s₁ = lift g false q ∧
      0 < incl (γ s₀) 2 ∧ incl (γ s₁) 2 < 0 := by
  have hin := hS.inRegion hq
  obtain ⟨s₀, h₀⟩ := hγ.ge (show lift g true q ∈ plane ⁻¹' S by simpa [plane_lift _ hin] using hq)
  obtain ⟨s, hs⟩ := hγ.ge (show lift g false q ∈ plane ⁻¹' S by simpa [plane_lift _ hin] using hq)
  obtain ⟨n, hn, hsn⟩ := γ.exists_add_int_mem_Ico s₀ s
  have hz₀ : 0 < incl (γ s₀) 2 := by
    rw [show γ s₀ = _ from h₀, height_lift _ hin]; simpa [sign] using hpos
  have hz₁ : incl (γ (s + n)) 2 < 0 := by
    rw [hsn, show γ s = _ from hs, height_lift _ hin]; simpa [sign] using hpos
  refine ⟨s₀, s + n, ⟨hn.1.lt_of_ne fun e => ?_, hn.2⟩, h₀, hsn.trans hs, hz₀, hz₁⟩
  rw [e] at hz₀
  exact lt_asymm hz₀ hz₁

/-- The horizontal velocity of the curve over a section arc is along the arc. -/
theorem fderiv_planeDifferential_velocity (hS : IsSectionArc g h O S e e')
    (hγ : γ.range = plane ⁻¹' S) (t : ℝ) :
    fderiv ℝ h (plane (γ t)) (planeDifferential (γ t) (γ.velocity t)) = 0 := by
  have hd := ((hS.contDiffOn.contDiffAt (hS.isOpen.mem_nhds
    (hS.mem_open (plane_curve_mem hγ t)).1)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      t (hasDerivAt_plane_curve γ t)
  exact hd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    (.of_forall fun s => (hS.mem_open (plane_curve_mem hγ s)).2))

/-- **The two sheets are run through in opposite directions.** Above an interior point of a
section arc the horizontal velocities of the curve are negative multiples of each other. -/
theorem exists_neg_smul_velocity (hS : IsSectionArc g h O S e e') (hγ : γ.range = plane ⁻¹' S)
    {q : ℝ × ℝ} {s₀ s₁ : ℝ} (hs : s₁ ∈ Ioo s₀ (s₀ + 1)) (h₀ : γ s₀ = lift g true q)
    (h₁ : γ s₁ = lift g false q) (hq : q ∈ S) (hpos : 0 < planeProfile g q) :
    planeDifferential (γ s₀) (γ.velocity s₀) ≠ 0 ∧ ∃ c : ℝ, c < 0 ∧
      planeDifferential (γ s₁) (γ.velocity s₁) =
        c • planeDifferential (γ s₀) (γ.velocity s₀) := by
  have hin := hS.inRegion hq
  have hz₀ : 0 < incl (γ s₀) 2 := by rw [h₀, height_lift _ hin]; simpa [sign] using hpos
  have hz₁ : incl (γ s₁) 2 < 0 := by rw [h₁, height_lift _ hin]; simpa [sign] using hpos
  have hq₀ : plane (γ s₀) = q := by rw [h₀, plane_lift _ hin]
  have hq₁ : plane (γ s₁) = q := by rw [h₁, plane_lift _ hin]
  set a₀ := planeDifferential (γ s₀) (γ.velocity s₀) with ha₀
  set a₁ := planeDifferential (γ s₁) (γ.velocity s₁) with ha₁
  have hne₀ : a₀ ≠ 0 := fun e => γ.immersion s₀
    (injective_planeDifferential hz₀.ne' (e.trans (map_zero _).symm))
  have hne₁ : a₁ ≠ 0 := fun e => γ.immersion s₁
    (injective_planeDifferential hz₁.ne (e.trans (map_zero _).symm))
  have hk₀ : fderiv ℝ h q a₀ = 0 := hq₀ ▸ hS.fderiv_planeDifferential_velocity hγ s₀
  have hk₁ : fderiv ℝ h q a₁ = 0 := hq₁ ▸ hS.fderiv_planeDifferential_velocity hγ s₁
  obtain ⟨c, hc⟩ : ∃ c : ℝ, a₁ = c • a₀ := by
    set D := (fderiv ℝ h q).toLinearMap
    have hDne : D ≠ 0 := fun e => hS.regular q hq (ContinuousLinearMap.coe_injective e)
    have hker : finrank ℝ (LinearMap.ker D) = 1 := by
      have := D.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 (LinearMap.surjective hDne), finrank_top, finrank_self,
        finrank_prod, finrank_self] at this
      omega
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨a₀, hk₀⟩ : LinearMap.ker D)
      fun e => hne₀ (congrArg Subtype.val e)).1 hker ⟨a₁, hk₁⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  refine ⟨hne₀, c, lt_of_not_ge fun hc0 => ?_, hc⟩
  have hcpos : 0 < c := hc0.lt_of_ne fun e => hne₁ (by rw [hc, ← e, zero_smul])
  obtain ⟨u, hu, u', hu', hends, hup, hup', hdn⟩ := hS.exists_gates hγ hz₀ hz₁ hs
  have hzu : incl (γ u) 2 = 0 ∧ incl (γ u') 2 = 0 := by
    rw [hS.height_eq_zero_iff (plane_curve_mem hγ _), hS.height_eq_zero_iff (plane_curve_mem hγ _)]
    rcases hends with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b]
  -- the upper half as an embedded interval
  set J := Icc u' (u + 1)
  have hle : u' ≤ u + 1 := by linarith [hu.1, hu'.2]
  have hΦ : Topology.IsEmbedding fun r : J => γ r := by
    refine (Continuous.isClosedEmbedding (γ.contMDiff_toFun.continuous.comp continuous_subtype_val)
      fun r r' he => Subtype.ext (γ.eq_of_apply_eq_of_lt he ?_ ?_)).isEmbedding <;>
    linarith [r.2.1, r.2.2, r'.2.1, r'.2.2, hu.2, hu'.1]
  have hzJ : ∀ r ∈ J, 0 ≤ incl (γ r) 2 := fun r hr => by
    rcases le_total r (s₀ + 1) with h | h
    · exact hup' r ⟨hr.1, h⟩
    · have := hup (r - 1) ⟨by linarith, by linarith [hr.2]⟩
      rwa [γ.periodic.sub_eq] at this
  have hmem : ∀ t ∈ Icc u u', mirror g (γ t) ∈ range fun r : J => γ r := fun t ht => by
    obtain ⟨r₀, hr₀⟩ := hγ.ge (show mirror g (γ t) ∈ plane ⁻¹' S by
      simpa using plane_curve_mem hγ t)
    obtain ⟨n, hn, hrn⟩ := γ.exists_add_int_mem_Ico u r₀
    have e : γ (r₀ + n) = mirror g (γ t) := hrn.trans hr₀
    rcases le_total u' (r₀ + n) with h | h
    · exact ⟨⟨r₀ + n, h, hn.2.le⟩, e⟩
    · have hz : incl (γ (r₀ + n)) 2 = 0 := le_antisymm (hdn _ ⟨hn.1, h⟩) (by
        rw [e, incl_mirror]; simpa using hdn t ht)
      rcases (hS.height_eq_zero_iff (plane_curve_mem hγ _)).1 hz with hh | hh <;>
        rcases hends with ⟨a, b⟩ | ⟨a, b⟩
      all_goals
        first
          | refine ⟨⟨u + 1, hle, le_rfl⟩, (γ.periodic u).trans (Eq.trans ?_ e)⟩
            rw [← lift_plane (b := true) (p := γ u) (by simp [hzu.1]), a.trans hh.symm,
              lift_plane (b := true) (by simp [hz])]
          | refine ⟨⟨u', le_rfl, hle⟩, Eq.trans ?_ e⟩
            show γ u' = _
            rw [← lift_plane (b := true) (p := γ u') (by simp [hzu.2]), b.trans hh.symm,
              lift_plane (b := true) (by simp [hz])]
  have huu : u ≤ u' := (hu.2.trans hu'.1).le
  let φ : ℝ → ℝ := fun t => hΦ.toHomeomorph.symm
    ⟨mirror g (γ (projIcc u u' huu t)), hmem _ (projIcc u u' huu t).2⟩
  have hφc : Continuous φ := by
    refine continuous_subtype_val.comp (hΦ.toHomeomorph.symm.continuous.comp
      (((mirrorDiffeo g).continuous.comp (γ.contMDiff_toFun.continuous.comp
        (continuous_subtype_val.comp continuous_projIcc))).subtype_mk _))
  have hφJ : ∀ t, φ t ∈ J := fun t => (hΦ.toHomeomorph.symm _).2
  have hφ : ∀ t ∈ Icc u u', γ (φ t) = mirror g (γ t) := fun t ht => by
    have := congrArg Subtype.val (hΦ.toHomeomorph.apply_symm_apply
      ⟨mirror g (γ (projIcc u u' huu t)), hmem _ (projIcc u u' huu t).2⟩)
    rw [Topology.IsEmbedding.toHomeomorph_apply_coe] at this
    simp only [φ, projIcc_of_mem _ ht] at this ⊢
    exact this
  have hJeq : ∀ {r r' : ℝ}, r ∈ J → r' ∈ J → γ r = γ r' → r = r' := fun {r r'} hr hr' he =>
    congrArg Subtype.val (hΦ.injective (a₁ := ⟨r, hr⟩) (a₂ := ⟨r', hr'⟩) he)
  have hfix : ∀ r, incl (γ r) 2 = 0 → mirror g (γ r) = γ r := fun r hr =>
    isEmbedding_incl.injective (by
      rw [incl_mirror]; ext i; fin_cases i <;> simp [hr])
  have hφu : φ u = u + 1 := hJeq (hφJ u) ⟨hle, le_rfl⟩ (by
    rw [hφ u ⟨le_rfl, huu⟩, hfix u hzu.1]; exact (γ.periodic u).symm)
  have hφu' : φ u' = u' := hJeq (hφJ u') ⟨le_rfl, hle⟩ (by
    rw [hφ u' ⟨huu, le_rfl⟩, hfix u' hzu.2])
  have hinjφ : InjOn φ (Icc u u') := fun t ht t' ht' he => by
    have h' : mirror g (γ t) = mirror g (γ t') := by rw [← hφ t ht, ← hφ t' ht', he]
    refine γ.eq_of_apply_eq_of_lt ((mirrorDiffeo g).injective h') ?_ ?_ <;>
      linarith [ht.1, ht.2, ht'.1, ht'.2, hu.1, hu'.2]
  have hanti : StrictAntiOn φ (Icc u u') :=
    hφc.continuousOn.strictAntiOn_of_injOn_Icc huu (by rw [hφu, hφu']; exact hle) hinjφ
  have hs₁ : s₁ ∈ Icc u u' := ⟨hu.2.le, hu'.1.le⟩
  have hφs : φ s₁ = s₀ + 1 := hJeq (hφJ _) ⟨hu'.2.le, by linarith [hu.1]⟩ (by
    rw [hφ s₁ hs₁, γ.periodic, h₀, h₁]
    refine isEmbedding_incl.injective ?_
    rw [incl_mirror, incl_lift _ hin, incl_lift _ hin]
    ext i; fin_cases i <;> simp [sign])
  -- a linear form increasing along both velocities
  let ℓ : ℝ × ℝ →L[ℝ] ℝ :=
    a₀.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + a₀.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hℓ : 0 < ℓ a₀ := by
    have : a₀.1 ≠ 0 ∨ a₀.2 ≠ 0 := by
      by_contra! hh; exact hne₀ (Prod.ext hh.1 hh.2)
    rcases this with h | h <;>
      nlinarith [mul_self_pos.2 h, mul_self_nonneg a₀.1, mul_self_nonneg a₀.2,
        show ℓ a₀ = a₀.1 * a₀.1 + a₀.2 * a₀.2 by simp [ℓ]]
  let f : ℝ → ℝ := fun t => ℓ (plane (γ t))
  have hf : ∀ t, HasDerivAt f (ℓ (planeDifferential (γ t) (γ.velocity t))) t := fun t =>
    ℓ.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_plane_curve γ t)
  have hd₁ : 0 < ℓ a₁ := by rw [hc, map_smul, smul_eq_mul]; exact mul_pos hcpos hℓ
  have hd₀ : 0 < ℓ (planeDifferential (γ (s₀ + 1)) (γ.velocity (s₀ + 1))) := by
    have hv : γ.velocity (s₀ + 1) = γ.velocity s₀ := by
      simpa using γ.velocity_add_int s₀ 1
    rw [hv, show γ (s₀ + 1) = γ s₀ from γ.periodic s₀]; exact hℓ
  have hsame : f (φ s₁) = f s₁ := congrArg ℓ (by rw [hφ s₁ hs₁, plane_mirror])
  have hincr : ∀ {x d : ℝ}, HasDerivAt f d x → 0 < d →
      ∀ᶠ t in 𝓝[≠] x, 0 < (t - x) * (f t - f x) := fun {x d} hx hd => by
    filter_upwards [(hasDerivAt_iff_tendsto_slope.1 hx).eventually (eventually_gt_nhds hd),
      self_mem_nhdsWithin] with t ht htx
    rw [slope_def_field] at ht
    have := mul_pos ht (mul_self_pos.2 (sub_ne_zero.2 htx))
    rwa [← mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.2 htx), mul_comm] at this
  obtain ⟨t, ⟨ht₁, ht⟩, htI⟩ := (((hincr (hf s₁) hd₁).filter_mono
    (nhdsWithin_mono _ fun x (hx : x ∈ Ioi s₁) => hx.ne')).and
    ((hφc.continuousWithinAt (s := Ioi s₁) (x := s₁)).eventually
      ((eventually_nhdsWithin_iff.1 (hincr (hf (φ s₁)) (hφs ▸ hd₀)))))).and
    (Ioo_mem_nhdsGT hu'.1) |>.exists
  have htu : t ∈ Icc u u' := ⟨by linarith [htI.1, hu.2], htI.2.le⟩
  have hlt : φ t < φ s₁ := hanti hs₁ htu htI.1
  have hft : f (φ t) = f t := congrArg ℓ (by rw [hφ t htu, plane_mirror])
  have := ht hlt.ne
  rw [hft, hsame] at this
  nlinarith [sub_pos.2 htI.1, sub_neg.2 hlt]

variable {k : ℝ × ℝ → ℝ} {O' T : Set (ℝ × ℝ)} {f f' q : ℝ × ℝ}
  {δ : SimpleClosedCurve (𝓡 2) (Surface g)}

/-- **The crossing of the curves over two section arcs.** Arcs that cross transversely in one
interior point give curves that cross transversely in two points, one on each sheet, with opposite
signs. -/
theorem exists_crossing (hS : IsSectionArc g h O S e e') (hT : IsSectionArc g k O' T f f')
    (hγ : γ.range = plane ⁻¹' S) (hδ : δ.range = plane ⁻¹' T) (hST : S ∩ T = {q})
    (hpos : 0 < planeProfile g q)
    (hind : ∀ v, fderiv ℝ h q v = 0 → fderiv ℝ k q v = 0 → v = 0) :
    γ.IsTransverse δ ∧ ∃ s₀ s₁ t₀ t₁, s₁ ∈ Ioo s₀ (s₀ + 1) ∧ t₁ ∈ Ioo t₀ (t₀ + 1) ∧
      γ s₀ = δ t₀ ∧ γ s₁ = δ t₁ ∧ γ.range ∩ δ.range = {γ s₀, γ s₁} ∧
      0 < incl (γ s₀) 2 ∧ incl (γ s₁) 2 < 0 ∧
      ∀ o : ManifoldOrientation (𝓡 2) (Surface g),
        (γ.IsPositiveSide o Skein.Torus.planeOrientation s₀ (δ.velocity t₀) ↔
          ¬ γ.IsPositiveSide o Skein.Torus.planeOrientation s₁ (δ.velocity t₁)) := by
  obtain ⟨hqS, hqT⟩ : q ∈ S ∧ q ∈ T := hST.ge (mem_singleton q)
  obtain ⟨s₀, s₁, hs, hs₀, hs₁, hz₀, hz₁⟩ := hS.exists_lift_params hγ hqS hpos
  obtain ⟨t₀, t₁, ht, ht₀, ht₁, -, -⟩ := hT.exists_lift_params hδ hqT hpos
  have hin := hS.inRegion hqS
  have hinter : γ.range ∩ δ.range = {γ s₀, γ s₁} := by
    rw [hγ, hδ, ← preimage_inter, hST, hs₀, hs₁]
    ext p
    constructor
    · intro (hp : plane p = q)
      rcases le_total 0 (incl p 2) with hz | hz
      · exact .inl (by rw [← hp]; exact (lift_plane (by simpa [sign] using hz)).symm)
      · exact .inr (by
          rw [mem_singleton_iff, ← hp]; exact (lift_plane (by simpa [sign] using hz)).symm)
    · rintro (rfl | rfl) <;> exact plane_lift _ hin
  have hindep : ∀ s t, γ s = δ t → LinearIndependent ℝ ![γ.velocity s, δ.velocity t] := by
    intro s t hst
    have hp : plane (γ s) = q := hST.subset
      ⟨plane_curve_mem hγ s, hst ▸ plane_curve_mem hδ t⟩
    have hz : incl (γ s) 2 ≠ 0 := fun hz => by
      have := sq_height_eq_planeProfile (γ s)
      rw [hz, hp] at this
      simp [← this] at hpos
    have ha := hS.fderiv_planeDifferential_velocity hγ s
    have hb := hT.fderiv_planeDifferential_velocity hδ t
    rw [hp] at ha
    rw [← hst, hp] at hb
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have e := congrArg (planeDifferential (γ s)) hab
    rw [map_add, map_smul, map_smul, map_zero] at e
    have hane : planeDifferential (γ s) (γ.velocity s) ≠ 0 := fun h0 =>
      γ.immersion s (injective_planeDifferential hz (h0.trans (map_zero _).symm))
    have h0 := congrArg (fderiv ℝ k q) e
    rw [map_add, map_smul, map_smul, hb, smul_zero, add_zero, map_zero, smul_eq_mul,
      mul_eq_zero] at h0
    have ha0 : a = 0 := h0.resolve_right fun h1 => hane (hind _ ha h1)
    subst ha0
    rw [zero_smul, zero_add] at hab
    exact ⟨rfl, (smul_eq_zero.1 hab).resolve_right (δ.immersion t)⟩
  refine ⟨(SimpleClosedCurve.isTransverse_iff_linearIndependent finrank_euclideanSpace_fin).2
    hindep, s₀, s₁, t₀, t₁, hs, ht, hs₀.trans ht₀.symm, hs₁.trans ht₁.symm, hinter, hz₀, hz₁,
    fun o => ?_⟩
  obtain ⟨-, c, hc, hca⟩ := hS.exists_neg_smul_velocity hγ hs hs₀ hs₁ hqS hpos
  obtain ⟨-, d, hd, hdb⟩ := hT.exists_neg_smul_velocity hδ ht ht₀ ht₁ hqT hpos
  have hm : mirror g (γ s₀) = γ s₁ := by
    rw [hs₀, hs₁]
    refine isEmbedding_incl.injective ?_
    rw [incl_mirror, incl_lift _ hin, incl_lift _ hin]
    ext i; fin_cases i <;> simp [sign]
  set D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    differential (𝓡 2) (𝓡 2) (mirror g) (γ s₀)
  have hPD : ∀ v, planeDifferential (γ s₁) (D v) = planeDifferential (γ s₀) v := fun v => by
    have := planeDifferential_mirror (γ s₀) v
    rwa [hm] at this
  have hv : γ.velocity s₁ = c • D (γ.velocity s₀) :=
    injective_planeDifferential hz₁.ne (by rw [hca, map_smul, hPD])
  have hw : δ.velocity t₁ = d • D (δ.velocity t₀) :=
    injective_planeDifferential hz₁.ne (by
      rw [map_smul, hPD]
      rw [show δ t₁ = γ s₁ from ht₁.trans hs₁.symm,
        show δ t₀ = γ s₀ from ht₀.trans hs₀.symm] at hdb
      exact hdb)
  set L₀ : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (γ.frameLinear s₀ (δ.velocity t₀)).toLinearMap
  set M : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := (c • LinearMap.fst ℝ ℝ ℝ).prod (d • LinearMap.snd ℝ ℝ ℝ)
  have hM : PreservesOrientation M Skein.Torus.planeOrientation Skein.Torus.planeOrientation := by
    refine (preservesOrientation_self_iff_det_pos M _).2 ?_
    rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simpa [LinearMap.toMatrix_apply, M] using mul_pos_of_neg_of_neg hc hd
  have hfl : (γ.frameLinear s₁ (δ.velocity t₁)).toLinearMap = (D.toLinearMap ∘ₗ L₀) ∘ₗ M :=
    LinearMap.ext fun z => by
      simp [L₀, M, SimpleClosedCurve.frameLinear_apply, hv, hw, smul_smul, mul_comm]
  have hDneg : PreservesOrientation D.toLinearMap (o.orient (γ s₀)) (-o.orient (γ s₁)) := by
    have := isOrientationReversing_mirror o (γ s₀)
    rw [hm, ManifoldOrientation.neg_orient] at this
    exact this
  have hL₀ : Bijective L₀ := by
    have hinj : Injective L₀ := (injective_iff_map_eq_zero _).2 fun z hz => by
      simp only [L₀, ContinuousLinearMap.coe_coe, SimpleClosedCurve.frameLinear_apply] at hz
      obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (hindep s₀ t₀ (hs₀.trans ht₀.symm)) _ _ hz
      exact Prod.ext h1 h2
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj⟩
  unfold SimpleClosedCurve.IsPositiveSide
  rw [hfl]
  constructor
  · intro h0 h1
    exact (PreservesOrientation.of_comp_right hM h1).not_neg (h0.comp hDneg)
  · intro h1
    refine (preservesOrientation_or_neg hL₀ _ _).resolve_right fun h0 => h1 (hM.comp ?_)
    have := isOrientationReversing_mirror (-o) (γ s₀)
    rw [hm, neg_neg] at this
    exact h0.comp this

end IsSectionArc

end Canon.StandardSurface

end
