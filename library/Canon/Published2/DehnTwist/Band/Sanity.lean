/-
Tests for annular bands and the Dehn twists along them.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.RoundBand
import Canon.Lemmas.Links2.DehnTwist.TorusClass
import Canon.Manifold.Orientation.Interval.Sanity
import Canon.Manifold.Orientation.Sanity
import Canon.Published2.DehnTwist.Band
import Canon.Surface.PositiveDehnTwist.Sanity
import Canon.Surface.SmoothLoop

/-!
# Tests for annular bands and Dehn twists

* `standard` is an angle function, the one of `Surface.AnnulusTwist.twist`; the identity of the
  interval is none.  The rotation of a Dehn twist is trivial at the two ends of the band and a half
  turn somewhere in between.
* The identity is an annular band in the annulus, and `torusBand w` is one in the torus, with core
  the circle `S¹ × {w}`.  A map that winds twice around the annulus is no band.
* The twist by `n` turns along the band of the torus has the mapping class of the linear map
  `(z, w) ↦ (z wⁿ, w)`.
* Twists along one band compose by adding the numbers of turns, and the other parametrisation of
  the circle gives the inverse twist.
* Let the annulus have the orientation for which `(z, t) ↦ (1 + t) z` preserves the orientation into
  the plane.  Along a band that preserves the orientation the twist by one turn is the positive Dehn
  twist about the core, `Surface.IsPositiveDehnTwist`.
* Along a band that preserves the opposite orientation, the product of those of the circle and of
  the interval, it is the right-handed Dehn twist `Surface.IsDehnTwist`.
-/

namespace Published2.DehnTwist.BandSanity

open scoped Manifold ContDiff
open Set Topology

/-! ### Angle functions -/

/-- The angle function of the twist of the annulus in `Canon.Lemmas.Surface.AnnulusTwist`. -/
noncomputable def standard : Profile where
  toFun := Surface.AnnulusTwist.profile
  contDiff := Surface.AnnulusTwist.contDiff_profile
  monotone _ _ h := Real.smoothTransition.monotone (by linarith)
  eq_zero := ⟨1 / 3, by norm_num, fun _ h => Surface.AnnulusTwist.profile_of_le h⟩
  eq_one := ⟨2 / 3, by norm_num, fun _ h => Surface.AnnulusTwist.profile_of_ge h⟩

/-- An angle function takes its values in the unit interval. -/
theorem profile_mem_Icc (f : Profile) (t : ℝ) : f t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨a, -, hfa⟩ := f.eq_zero
  obtain ⟨b, -, hfb⟩ := f.eq_one
  refine ⟨?_, ?_⟩
  · rw [← hfa (min a t) (min_le_left _ _)]
    exact f.monotone (min_le_right _ _)
  · rw [← hfb (max b t) (le_max_left _ _)]
    exact f.monotone (le_max_right _ _)

/-- The identity of the interval is no angle function: it is not constant near the ends. -/
theorem not_exists_profile_id : ¬ ∃ f : Profile, ∀ t ∈ Icc (0 : ℝ) 1, f t = t := by
  rintro ⟨f, hf⟩
  obtain ⟨a, ha, hfa⟩ := f.eq_zero
  have h := hf (min a 1) ⟨(lt_min ha one_pos).le, min_le_right _ _⟩
  rw [hfa _ (min_le_left _ _)] at h
  exact (lt_min ha one_pos).ne h

/-- The rotation is trivial at both ends of the band and beyond. -/
theorem turn_eq_one (f : Profile) {t : ℝ} (h : t ≤ 0 ∨ 1 ≤ t) : f.turn t = 1 := by
  obtain ⟨a, ha, hfa⟩ := f.eq_zero
  obtain ⟨b, hb, hfb⟩ := f.eq_one
  rcases h with h | h
  · simp [Profile.turn, hfa t (h.trans ha.le)]
  · simp [Profile.turn, hfb t (hb.le.trans h)]

/-- Somewhere in the band the rotation is a half turn. -/
theorem exists_turn_eq_neg_one (f : Profile) :
    ∃ t ∈ Icc (0 : ℝ) 1, (f.turn t : ℂ) = -1 := by
  obtain ⟨a, ha, hfa⟩ := f.eq_zero
  obtain ⟨b, hb, hfb⟩ := f.eq_one
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc (zero_le_one' ℝ) f.contDiff.continuous.continuousOn
    (show (1 / 2 : ℝ) ∈ Icc (f 0) (f 1) by
      rw [hfa 0 ha.le, hfb 1 hb.le]
      norm_num)
  refine ⟨t, ht, ?_⟩
  have h2 : (2 : ℝ) * Real.pi * f t = Real.pi := by
    rw [h]
    ring
  rw [Profile.turn, h2, Circle.coe_exp, Complex.exp_pi_mul_I]

/-- A quarter of the way up its rise, the rotation is a quarter turn, anticlockwise. -/
theorem turn_of_eq_quarter (f : Profile) {t : ℝ} (h : f t = 1 / 4) :
    (f.turn t : ℂ) = Complex.I := by
  have h2 : (2 : ℝ) * Real.pi * f t = Real.pi / 2 := by
    rw [h]
    ring
  rw [Profile.turn, h2, Circle.coe_exp]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

/-! ### The twist of the annulus -/

/-- With the standard angle function, the Dehn twist of the annulus by `n` turns is the twist of
the library. -/
theorem annulusTwist_standard (n : ℤ) :
    standard.annulusTwist n = Surface.AnnulusTwist.twist n := by
  refine Homeomorph.ext fun p => Prod.ext ?_ rfl
  change p.1 * Circle.exp (2 * Real.pi * Surface.AnnulusTwist.profile p.2) ^ n =
    p.1 * Circle.exp (2 * Real.pi * n * Surface.AnnulusTwist.profile p.2)
  rw [← Circle.exp_intCast_mul]
  ring_nf

/-- The twists of the annulus form a group: the numbers of turns add up. -/
theorem annulusTwist_add (f : Profile) (m n : ℤ) :
    f.annulusTwist (m + n) = f.annulusTwist m * f.annulusTwist n := by
  refine Homeomorph.ext fun p => Prod.ext ?_ rfl
  change p.1 * f.turn p.2 ^ (m + n) = p.1 * f.turn p.2 ^ n * f.turn p.2 ^ m
  rw [zpow_add, mul_assoc, mul_comm (f.turn p.2 ^ m)]

/-- The twist by one turn is not the identity of the annulus. -/
theorem annulusTwist_one_ne (f : Profile) : f.annulusTwist 1 ≠ 1 := by
  intro h
  obtain ⟨t, ht, h1⟩ := exists_turn_eq_neg_one f
  have h2 : (1 : Circle) * f.turn t ^ (1 : ℤ) = 1 :=
    congrArg Prod.fst (DFunLike.congr_fun h ((1 : Circle), (⟨t, ht⟩ : Icc (0 : ℝ) 1)))
  rw [one_mul, zpow_one] at h2
  rw [h2] at h1
  norm_num at h1

/-! ### Bands -/

/-- The identity of the annulus is an annular band in it. -/
noncomputable def identityBand : AnnularBand ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1) where
  toFun := id
  isEmbedding := IsEmbedding.id
  contMDiff := contMDiff_id
  bijective_mfderiv p := by
    rw [mfderiv_id]
    exact Function.bijective_id

/-- A band may reach the boundary of the surface: the annulus is a band in itself. -/
theorem exists_band_id :
    ∃ b : AnnularBand ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1), ∀ p, b p = p :=
  ⟨identityBand, fun _ => rfl⟩

/-- The core of the annulus lies half-way between its two boundary circles. -/
theorem core_identityBand :
    ((identityBand.core 1).2 : ℝ) = 1 - ((identityBand.core 1).2 : ℝ) := by
  change (1 / 2 : ℝ) = 1 - 1 / 2
  norm_num

/-- The band of width one radian around the circle `S¹ × {exp (i a)}` of the torus. -/
noncomputable def torusBand (a : ℝ) : AnnularBand ((𝓡 1).prod (𝓡 1)) (Circle × Circle) where
  toFun := Surface.TorusShear.band a
  isEmbedding := Surface.TorusShear.isEmbedding_band a
  contMDiff := Surface.TorusShear.contMDiff_band a
  bijective_mfderiv :=
    Surface.AnnulusExtension.bijective_mfderiv_of_preserves (Surface.TorusShear.preserves_band a)

/-- The core of the band of the torus is the circle `z ↦ (z, exp (i a))`. -/
theorem core_torusBand (a : ℝ) (z : Circle) : (torusBand a).core z = (z, Circle.exp a) := by
  change (z, Circle.exp (a + 1 / 2 - 1 / 2)) = _
  rw [add_sub_cancel_right]

/-- A map that winds twice around the annulus is no annular band. -/
theorem not_exists_band_sq :
    ¬ ∃ b : AnnularBand ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1),
      ∀ p, b p = (p.1 ^ 2, p.2) := by
  rintro ⟨b, hb⟩
  have h1 : (-1 : Circle) = 1 := congrArg Prod.fst (b.isEmbedding.injective
    (show b ((-1 : Circle), (0 : Icc (0 : ℝ) 1)) = b ((1 : Circle), (0 : Icc (0 : ℝ) 1)) by
      rw [hb, hb]
      simp))
  have h2 : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg _ h1
  norm_num at h2

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- The core of a band is a smooth simple closed curve. -/
theorem isSmoothLoop_core (b : AnnularBand I S) : Surface.IsSmoothLoop I (range b.core) := by
  have hs : ContMDiff (𝓡 1) ((𝓡 1).prod (𝓡∂ 1)) ∞
      fun z : Circle => (z, (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1)) :=
    contMDiff_id.prodMk contMDiff_const
  refine ⟨b.core, b.contMDiff.comp hs, fun z w h =>
    congrArg Prod.fst (b.isEmbedding.injective h), fun z => ?_, rfl⟩
  have h1 : mfderiv (𝓡 1) I b.core z =
      (mfderiv ((𝓡 1).prod (𝓡∂ 1)) I b (z, ⟨1 / 2, by norm_num, by norm_num⟩)).comp
        (mfderiv (𝓡 1) ((𝓡 1).prod (𝓡∂ 1))
          (fun z : Circle => (z, (⟨1 / 2, by norm_num, by norm_num⟩ : Icc (0 : ℝ) 1))) z) :=
    mfderiv_comp z (b.contMDiff.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  rw [h1]
  refine (b.bijective_mfderiv _).injective.comp fun v w h => ?_
  rw [mfderiv_prod_left] at h
  exact congrArg Prod.fst h

/-! ### The twist along a band -/

/-- The twist turns the circle at height `t` of the band by the angle `2π n f(t)`. -/
theorem twist_apply_mk (b : AnnularBand I S) (f : Profile) (n : ℤ) (z : Circle)
    (t : Icc (0 : ℝ) 1) :
    b.twist f n (b (z, t)) = b (z * Circle.exp (2 * Real.pi * n * f t), t) := by
  rw [AnnularBand.twist_apply]
  refine congrArg b (Prod.ext ?_ rfl)
  change z * Circle.exp (2 * Real.pi * f t) ^ n = z * Circle.exp (2 * Real.pi * n * f t)
  rw [← Circle.exp_intCast_mul]
  ring_nf

/-- Along the annulus itself the twist is the twist of the annulus. -/
theorem twist_identityBand (f : Profile) (n : ℤ) : identityBand.twist f n = f.annulusTwist n :=
  (AnnularBand.eq_twist (fun _ => rfl) fun x hx => (hx ⟨x, rfl⟩).elim).symm

/-- The twists along one band compose by adding the numbers of turns. -/
theorem twist_add (b : AnnularBand I S) (f : Profile) (m n : ℤ) :
    b.twist f (m + n) = b.twist f m * b.twist f n := by
  refine (AnnularBand.eq_twist (fun p => ?_) fun x hx => ?_).symm
  · rw [Homeomorph.mul_apply, AnnularBand.twist_apply, AnnularBand.twist_apply, annulusTwist_add,
      Homeomorph.mul_apply]
  · rw [Homeomorph.mul_apply, b.twist_apply_of_notMem f n hx, b.twist_apply_of_notMem f m hx]

/-- The twist by no turn is the identity. -/
theorem twist_zero (b : AnnularBand I S) (f : Profile) : b.twist f 0 = 1 := by
  simpa using twist_add b f 0 0

/-- The twist by one turn along a band moves a point of the band. -/
theorem twist_one_ne (b : AnnularBand I S) (f : Profile) : b.twist f 1 ≠ 1 := by
  intro h
  refine annulusTwist_one_ne f (Homeomorph.ext fun p => b.isEmbedding.injective ?_)
  rw [← AnnularBand.twist_apply, h]
  rfl

/-- If the circle of the band is read backwards, the twist turns the other way. -/
theorem twist_eq_of_forall_inv {b b' : AnnularBand I S} (h : ∀ p, b' p = b (p.1⁻¹, p.2))
    (f : Profile) (n : ℤ) : b'.twist f n = b.twist f (-n) := by
  have h1 (p : Circle × Icc (0 : ℝ) 1) : b p = b' (p.1⁻¹, p.2) := by rw [h, inv_inv]
  refine AnnularBand.eq_twist (fun p => ?_) fun x hx => b'.twist_apply_of_notMem f n ?_
  · rw [h1, AnnularBand.twist_apply, h]
    refine congrArg b (Prod.ext ?_ rfl)
    change (p.1⁻¹ * f.turn p.2 ^ n)⁻¹ = p.1 * f.turn p.2 ^ (-n)
    rw [mul_inv, inv_inv, zpow_neg]
  · rintro ⟨p, rfl⟩
    exact hx ⟨_, (h p).symm⟩

/-- The core of a band is the image of the circle half-way up the annulus. -/
theorem range_core (b : AnnularBand I S) : range b.core = b '' {p | (p.2 : ℝ) = 1 / 2} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, rfl, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, congrArg b (Prod.ext rfl (Subtype.ext (Eq.symm hp)))⟩

/-- The twist by one turn along a band that preserves the orientation, the circle first, is the
right-handed Dehn twist about the core of the band. -/
theorem isDehnTwist_twist (b : AnnularBand I S) (o : Manifold.Orientation I S) {P : Set S}
    (hP : Disjoint (range b) P)
    (ho : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o b)
    (f : Profile) :
    Surface.IsDehnTwist o P (range b.core)
      (QuotientGroup.mk ⟨b.twist f 1, b.twist_mem_diffeoGroup o hP f 1⟩) := by
  rw [b.mk_twist_eq o hP f standard]
  refine ⟨b, ⟨b.twist standard 1, b.twist_mem_diffeoGroup o hP standard 1⟩, b.isEmbedding,
    b.contMDiff, ho, hP, (range_core b).symm, fun p => ?_,
    fun x hx => b.twist_apply_of_notMem standard 1 hx, rfl⟩
  change b.twist standard 1 (b p) = _
  rw [AnnularBand.twist_apply, annulusTwist_standard, Int.cast_one]

/-- The annulus with the orientation of the plane: the map `(z, t) ↦ (1 + t) z` into the plane
preserves the orientation exactly for the opposite of the product orientation. -/
theorem preserves_plane_iff
    {a : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1)} :
    a.Preserves PlanarDomain.planeOrientation (fun p => (1 + (p.2 : ℝ)) • (p.1 : ℂ)) ↔
      a = -(Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)) := by
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, 0 + 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  let σ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun t => ⟨0 + 1 - t, hm t t.2⟩
  have hσ : MDifferentiable (𝓡∂ 1) (𝓡∂ 1) σ := fun t =>
    Manifold.Orientation.icc_mdifferentiableAt_of_contDiff 0 1 0 1 (fun t => 0 + 1 - t)
      (contDiff_const.sub contDiff_id) hm t
  have hband : (fun p : Circle × Icc (0 : ℝ) 1 => (1 + (p.2 : ℝ)) • (p.1 : ℂ)) =
      BordismPresentation.Twist.band 0 1 2 ∘ Prod.map id σ := by
    funext p
    change _ = 0 + (2 - (2 - 1) * (0 + 1 - (p.2 : ℝ))) • (p.1 : ℂ)
    rw [zero_add]
    congr 1
    ring
  have h (p : Circle × Icc (0 : ℝ) 1) :
      (-(Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1))).PreservesAt
        PlanarDomain.planeOrientation (fun p => (1 + (p.2 : ℝ)) • (p.1 : ℂ)) p := by
    rw [hband]
    refine Manifold.Orientation.PreservesAt.comp
      (BordismPresentation.Twist.preserves_band 0 one_pos one_lt_two _) ?_
      ((BordismPresentation.Twist.contMDiff_band 0 1 2).mdifferentiableAt (by simp))
      (mdifferentiable_id.prodMap hσ p)
    rw [← Manifold.Orientation.prod_neg]
    refine Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _) ?_
      mdifferentiableAt_id (hσ _)
    exact Manifold.Orientation.neg_preserves_iff.2
      (Manifold.Orientation.icc_reverses_segment_flip 0 1) _
  refine ⟨fun ha => (a.eq_or_eq_neg _).resolve_left fun hac => ?_, fun ha => ha ▸ h⟩
  subst hac
  exact Manifold.Orientation.not_preserves_and_reverses _ _ _
    ⟨ha, Manifold.Orientation.neg_preserves_iff.1 h⟩

/-- The positive Dehn twist.  Let the annulus have the orientation for which `(z, t) ↦ (1 + t) z`
preserves the orientation into the plane.  The twist by one turn along a band that preserves the
orientation is the positive Dehn twist about the core of the band. -/
theorem isPositiveDehnTwist_twist (b : AnnularBand I S) (o : Manifold.Orientation I S) {P : Set S}
    (hP : Disjoint (range b) P)
    {a : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 1)) (Circle × Icc (0 : ℝ) 1)}
    (ha : a.Preserves PlanarDomain.planeOrientation fun p => (1 + (p.2 : ℝ)) • (p.1 : ℂ))
    (hb : a.Preserves o b) (f : Profile) :
    Surface.IsPositiveDehnTwist o P (range b.core)
      (QuotientGroup.mk ⟨b.twist f 1, b.twist_mem_diffeoGroup o hP f 1⟩) := by
  rw [b.mk_twist_eq o hP f standard, range_core]
  rw [preserves_plane_iff.1 ha, Manifold.Orientation.neg_preserves_iff] at hb
  refine Surface.PositiveDehnTwistSanity.isPositiveDehnTwist_of_reversed_band
    (b.twist_mem_diffeoGroup o hP standard 1) (b.twist_mem_diffeoGroup (-o) hP standard 1)
    b.isEmbedding b.contMDiff hb hP (fun p => ?_)
    fun x hx => b.twist_apply_of_notMem standard 1 hx
  rw [AnnularBand.twist_apply, annulusTwist_standard, Int.cast_one]

end General

/-- The value on the torus: the twist by `n` turns along the band around `S¹ × {exp (i a)}` has the
mapping class of the linear map `(z, w) ↦ (z wⁿ, w)`. -/
theorem mk_twist_torusBand (a : ℝ) (f : Profile) (n : ℤ) :
    (QuotientGroup.mk ⟨(torusBand a).twist f n, (torusBand a).twist_mem_diffeoGroup
        Surface.torusOrientation (disjoint_empty _) f n⟩ :
      Surface.Mod Surface.torusOrientation (∅ : Set (Circle × Circle))) =
      Torus.modHom Surface.torusOrientation (Surface.TorusShear.shearMatrix n) :=
  AnnularBand.mk_twist_of_eq_band (fun _ => rfl) f n

end Published2.DehnTwist.BandSanity
