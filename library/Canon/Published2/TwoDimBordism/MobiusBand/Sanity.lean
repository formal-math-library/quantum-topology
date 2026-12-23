/-
Tests of the Möbius band as a bordism from the empty manifold to the circle.
-/
import Canon.Bordism.Circle
import Canon.Bordism.Unoriented.Witnesses.NonOrientable
import Canon.Lemmas.Manifold.LocalDiffeomorphFibres
import Canon.Lemmas.Topology.CompactQuotient
import Canon.Published2.MobiusBand.Sanity
import Canon.Published2.TwoDimBordism.MobiusBand

/-!
# Tests of the Möbius band

The band is connected and has no orientation, so it is no oriented bordism without its orientation.
It has the homotopy type of its core circle, around which the boundary circle runs twice.
Reflecting the boundary circle does not change the class of the band.  As a topological space it is
`Published2.MobiusBand`.
-/

namespace Published2.TwoDimBordism.MobiusBandSanity

open scoped Manifold ContDiff unitInterval
open CategoryTheory Unoriented.BordismB Manifold

/-- **Property.** The Möbius band is connected. -/
theorem connectedSpace_mobiusBand : ConnectedSpace mobiusBand.carrier :=
  inferInstanceAs (ConnectedSpace MobiusSurface)

/-- **Property.** The Möbius band has no orientation. -/
theorem not_isOrientable_mobiusBand : ¬ IsOrientableB (𝓡∂ 2) mobiusBand.carrier := fun h =>
  MappingTorusB.not_isOrientable_of_reverses (Orientation.icc 0 1) BordismB.intervalFlip
    BordismB.reverses_intervalFlip
    ((isOrientable_congr_diffeomorph (by simp) MobiusSurface.ofMappingTorus).2 h)

/-- **Non-example.** The class of the Möbius band is not the class of an oriented bordism without
its orientation, so the unoriented category has more morphisms. -/
theorem forget_ne_mk_mobiusBand
    (f : BordismB.Hom (BordismB.ClosedOrientedManifold.empty 1) BordismB.circle) :
    f.forget ≠ Hom.mk mobiusBand := by
  obtain ⟨W, rfl⟩ := BordismB.Hom.exists_rep f
  intro h
  exact not_isOrientable_mobiusBand (Equiv.isOrientable
    (M := BordismB.ClosedOrientedManifold.empty 1) (N := BordismB.circle) (V := mobiusBand) (W := W)
    ((equiv_equivalence _ _).symm (Quotient.exact h)))

/-- The map `(u, t) ↦ (u, -t)` of the strip descends to a map of the Möbius band. -/
noncomputable def flipMap (x : MobiusSurface) : MobiusSurface :=
  MappingTorusB.lift BordismB.intervalFlip.toHomeomorph
    (fun p : Set.Icc (0 : ℝ) 1 × ℝ => MobiusSurface.mk (p.1, -p.2)) (fun p => by
      have h := MobiusSurface.mk_symm_add_one (unitInterval.symm p.1) (-(p.2 + 1))
      rw [unitInterval.symm_symm, neg_add_rev, neg_add_cancel_comm] at h
      rw [neg_add_rev]
      exact h.symm) (MobiusSurface.ofMappingTorus.symm x)

theorem flipMap_mk (p : Set.Icc (0 : ℝ) 1 × ℝ) :
    flipMap (MobiusSurface.mk p) = MobiusSurface.mk (p.1, -p.2) :=
  rfl

theorem flipMap_flipMap (x : MobiusSurface) : flipMap (flipMap x) = x := by
  obtain ⟨p, rfl⟩ := MobiusSurface.surjective_mk x
  rw [flipMap_mk, flipMap_mk, neg_neg]

theorem contMDiff_flipMap : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ flipMap := by
  refine MobiusSurface.isLocalDiffeomorph_mk.contMDiff_of_comp MobiusSurface.surjective_mk ?_
  exact MobiusSurface.isLocalDiffeomorph_mk.contMDiff.comp
    (contMDiff_fst.prodMk contMDiff_snd.neg)

/-- The reflection `(u, t) ↦ (u, -t)` of the Möbius band, a diffeomorphism that reflects the
boundary circle. -/
noncomputable def flip : MobiusSurface ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ MobiusSurface where
  toFun := flipMap
  invFun := flipMap
  left_inv := flipMap_flipMap
  right_inv := flipMap_flipMap
  contMDiff_toFun := contMDiff_flipMap
  contMDiff_invFun := contMDiff_flipMap

theorem flip_collar (s : EuclideanHalfSpace 1) (z : Circle) :
    flip (MobiusSurface.collar (s, z)) = MobiusSurface.collar (s, z⁻¹) := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  rw [← Circle.exp_neg, MobiusSurface.collar_exp, MobiusSurface.collar_exp]
  refine (flipMap_mk _).trans (congrArg MobiusSurface.mk (Prod.ext rfl ?_))
  exact (neg_div _ _).symm

/-- **Property.** The two identifications of the boundary of the Möbius band with the circle give
the same class: reflecting the circle does not change it. -/
theorem mk_mobiusBand_comp_reflection :
    (Hom.mk mobiusBand : ClosedManifold.empty 1 ⟶ unorientedCircle) ≫
      (ClosedManifold.isoOfDiffeo (M := unorientedCircle) (N := unorientedCircle)
        circleInversion).hom = Hom.mk mobiusBand := by
  refine (Hom.mk_comp_ofDiffeo (P := unorientedCircle) mobiusBand circleInversion).trans
    (Hom.mk_eq_mk_iff.2 ⟨flip, ⟨1, one_pos, fun p => isEmptyElim p.2⟩,
      ⟨1, one_pos, fun p _ => ?_⟩⟩)
  let z : Circle := p.2
  exact (flip_collar p.1 z⁻¹).trans (congrArg (fun w => MobiusSurface.collar (p.1, w)) (inv_inv z))

/-- The projection `(u, t) ↦ exp (2 π i t)` of the Möbius band onto the circle. -/
noncomputable def projection : C(MobiusSurface, Circle) :=
  (MappingTorusB.proj BordismB.intervalFlip.toHomeomorph).comp
    ⟨MobiusSurface.ofMappingTorus.symm, MobiusSurface.ofMappingTorus.symm.continuous⟩

theorem projection_mk (u : Set.Icc (0 : ℝ) 1) (t : ℝ) :
    projection (MobiusSurface.mk (u, t)) = Circle.exp (2 * Real.pi * t) :=
  rfl

/-- The point of the interval on the segment from `u` to the middle. -/
noncomputable def toMiddle (p : I × Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(1 - p.1) * p.2 + p.1 / 2, by
    have h1 := p.1.2.1
    have h2 := p.1.2.2
    have h3 := p.2.2.1
    have h4 := p.2.2.2
    constructor <;> nlinarith⟩

theorem toMiddle_symm (p : I × Set.Icc (0 : ℝ) 1) :
    toMiddle (p.1, unitInterval.symm p.2) = unitInterval.symm (toMiddle p) := by
  refine Subtype.ext ?_
  change (1 - p.1 : ℝ) * (1 - p.2) + p.1 / 2 = 1 - ((1 - p.1) * p.2 + p.1 / 2)
  ring

/-- The contraction of the fibres of the Möbius band to the core circle. -/
noncomputable def contraction (l : I) (x : MobiusSurface) : MobiusSurface :=
  MappingTorusB.lift BordismB.intervalFlip.toHomeomorph
    (fun p : Set.Icc (0 : ℝ) 1 × ℝ => MobiusSurface.mk (toMiddle (l, p.1), p.2)) (fun p => by
      refine (congrArg (fun u => MobiusSurface.mk (u, p.2 + 1)) (toMiddle_symm (l, p.1))).trans ?_
      exact MobiusSurface.mk_symm_add_one _ _) (MobiusSurface.ofMappingTorus.symm x)

theorem contraction_mk (l : I) (p : Set.Icc (0 : ℝ) 1 × ℝ) :
    contraction l (MobiusSurface.mk p) = MobiusSurface.mk (toMiddle (l, p.1), p.2) :=
  rfl

/-- The core circle of the Möbius band. -/
noncomputable def core (z : Circle) : MobiusSurface :=
  MobiusSurface.mk (toMiddle (1, 0), Complex.arg z / (2 * Real.pi))

theorem core_exp (t : ℝ) :
    core (Circle.exp (2 * Real.pi * t)) = MobiusSurface.mk (toMiddle (1, 0), t) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * Real.pi * t)))
  have h1 : Complex.arg (Circle.exp (2 * Real.pi * t)) / (2 * Real.pi) = t + k := by
    rw [hk]
    field_simp
  have h2 : unitInterval.symm (toMiddle (1, 0)) = toMiddle (1, 0) :=
    Subtype.ext (by change 1 - ((1 - 1 : ℝ) * 0 + 1 / 2) = (1 - 1 : ℝ) * 0 + 1 / 2; norm_num)
  refine (MobiusSurface.mk_eq_mk_iff.2 ⟨k, Prod.ext ?_ h1⟩).symm
  obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' k
  · exact (MobiusSurface.intervalFlip_zpow_two_mul j _).symm
  · exact h2.symm.trans (MobiusSurface.intervalFlip_zpow_two_mul_add_one j _).symm

/-- **Property.** The Möbius band has the homotopy type of a circle, and its boundary runs twice
around this circle. -/
theorem exists_homotopyEquiv_mobiusBand :
    ∃ e : ContinuousMap.HomotopyEquiv mobiusBand.carrier Circle,
      ∀ (s : EuclideanHalfSpace 1) (z : Circle), e (mobiusBand.outCollar (s, z)) = z ^ 2 := by
  have hs : Function.Surjective fun t : ℝ => Circle.exp (2 * Real.pi * t) := fun z => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    exact ⟨θ / (2 * Real.pi), congrArg Circle.exp (mul_div_cancel₀ _ Real.two_pi_pos.ne')⟩
  have hq : Topology.IsQuotientMap fun t : ℝ => Circle.exp (2 * Real.pi * t) := by
    refine IsOpenMap.isQuotientMap ?_ (by fun_prop) hs
    exact (isLocalDiffeomorph_circleExp_mul (n := ∞)
      Real.two_pi_pos.ne').isLocalHomeomorph.isOpenMap
  have hc : Continuous core := hq.continuous_iff.2 (by
    have : (core ∘ fun t : ℝ => Circle.exp (2 * Real.pi * t)) =
        fun t => MobiusSurface.mk (toMiddle (1, 0), t) := funext core_exp
    rw [this]
    exact MobiusSurface.isLocalDiffeomorph_mk.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id))
  have hmk : Continuous MobiusSurface.mk := MobiusSurface.isLocalDiffeomorph_mk.contMDiff.continuous
  have hH : Continuous fun p : I × MobiusSurface => contraction p.1 p.2 := by
    have hQ : Topology.IsQuotientMap (Prod.map (id : I → I) MobiusSurface.mk) :=
      IsOpenMap.isQuotientMap
        (IsOpenMap.id.prodMap MobiusSurface.isLocalDiffeomorph_mk.isLocalHomeomorph.isOpenMap)
        (continuous_id.prodMap hmk) (Function.surjective_id.prodMap MobiusSurface.surjective_mk)
    refine hQ.continuous_iff.2 ?_
    have ht : Continuous toMiddle := Continuous.subtype_mk (by fun_prop) _
    exact hmk.comp ((ht.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))
  refine ⟨{ toFun := projection, invFun := ⟨core, hc⟩, left_inv := ?_, right_inv := ?_ }, ?_⟩
  · refine ContinuousMap.Homotopic.symm
      ⟨⟨⟨fun p => contraction p.1 p.2, hH⟩, fun x => ?_, fun x => ?_⟩⟩
    · obtain ⟨p, rfl⟩ := MobiusSurface.surjective_mk x
      have h0 : toMiddle (0, p.1) = p.1 := Subtype.ext (by
        change (1 - 0 : ℝ) * p.1 + 0 / 2 = p.1
        ring)
      exact congrArg (fun u => MobiusSurface.mk (u, p.2)) h0
    · obtain ⟨⟨u, t⟩, rfl⟩ := MobiusSurface.surjective_mk x
      have h1 : toMiddle (1, u) = toMiddle (1, 0) := Subtype.ext (by
        change (1 - 1 : ℝ) * u + 1 / 2 = (1 - 1 : ℝ) * 0 + 1 / 2
        ring)
      exact (congrArg (fun v => MobiusSurface.mk (v, t)) h1).trans (core_exp t).symm
  · have h : projection.comp ⟨core, hc⟩ = ContinuousMap.id Circle := ContinuousMap.ext fun z => by
      obtain ⟨t, rfl⟩ := hs z
      exact congrArg projection (core_exp t)
    exact h ▸ ContinuousMap.Homotopic.refl _
  · intro s z
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    change projection (MobiusSurface.collar (s, Circle.exp θ)) = _
    rw [MobiusSurface.collar_exp]
    refine (projection_mk _ _).trans ?_
    rw [pow_two, ← Circle.exp_add]
    refine congrArg Circle.exp ?_
    change 2 * Real.pi * (θ / Real.pi) = θ + θ
    field_simp
    ring

/-- The bordism is the square with its left and right edges glued by a half turn. -/
theorem exists_homeomorph_mobiusBand : ∃ e : MobiusBand ≃ₜ mobiusBand.carrier,
    ∀ p, e (MobiusBand.mk p) = MobiusSurface.mk (p.2, p.1) := by
  let g (p : unitInterval × unitInterval) : MobiusSurface := MobiusSurface.mk (p.2, p.1)
  have hg : Continuous g := MobiusSurface.isLocalDiffeomorph_mk.contMDiff.continuous.comp
    (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
  have hsurj : Function.Surjective g := fun x => by
    obtain ⟨⟨u, t⟩, rfl⟩ := MobiusSurface.surjective_mk x
    refine ⟨(⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
      (BordismB.intervalFlip.toHomeomorph ^ (-⌊t⌋)) u), ?_⟩
    refine ((MobiusSurface.mk_eq_mk_iff (p := (u, t)) (q := (_, Int.fract t))).2
      ⟨-⌊t⌋, Prod.ext rfl ?_⟩).symm
    change Int.fract t = t + (-⌊t⌋ : ℤ)
    rw [Int.cast_neg, ← sub_eq_add_neg, Int.fract]
  have hker (p q) : MobiusBand.mk p = MobiusBand.mk q ↔ g p = g q := by
    have h1 (u : unitInterval) : (BordismB.intervalFlip.toHomeomorph ^ (1 : ℤ)) u =
        unitInterval.symm u := MobiusSurface.intervalFlip_zpow_two_mul_add_one 0 u
    have h2 (u : unitInterval) : (BordismB.intervalFlip.toHomeomorph ^ (-1 : ℤ)) u =
        unitInterval.symm u := by
      rw [← MobiusSurface.intervalFlip_zpow_two_mul_add_one (-1) u]
      norm_num
    rw [_root_.Published2.MobiusBandSanity.mk_eq_mk_iff, MobiusSurface.mk_eq_mk_iff]
    constructor
    · rintro (rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩)
      · exact ⟨0, Prod.ext rfl (by simp)⟩
      · exact ⟨1, Prod.ext (h1 _).symm (by simp [h])⟩
      · exact ⟨-1, Prod.ext ((h2 _).trans (unitInterval.symm_symm _)).symm (by simp [h])⟩
    · rintro ⟨n, hn⟩
      have h3 : q.2 = (BordismB.intervalFlip.toHomeomorph ^ n) p.2 := congrArg Prod.fst hn
      have h4 : (q.1 : ℝ) = p.1 + n := congrArg Prod.snd hn
      have h5 : (n : ℝ) ≤ 1 := by linarith [q.1.2.2, p.1.2.1]
      have h6 : (-1 : ℝ) ≤ n := by linarith [q.1.2.1, p.1.2.2]
      have h5' : n ≤ 1 := by exact_mod_cast h5
      have h6' : -1 ≤ n := by exact_mod_cast h6
      interval_cases n
      · refine .inr (.inr ⟨Subtype.ext ?_, Prod.ext (Subtype.ext ?_) ?_⟩)
        · push_cast at h4
          exact le_antisymm (by change _ ≤ (0 : ℝ); linarith [p.1.2.2]) q.1.2.1
        · push_cast at h4
          exact le_antisymm p.1.2.2 (by change (1 : ℝ) ≤ _; linarith [q.1.2.1])
        · rw [h3, h2, unitInterval.symm_symm]
      · exact .inl (Prod.ext (Subtype.ext (by simpa using h4.symm)) h3.symm)
      · refine .inr (.inl ⟨Subtype.ext ?_, Prod.ext (Subtype.ext ?_) ?_⟩)
        · push_cast at h4
          exact le_antisymm (by change _ ≤ (0 : ℝ); linarith [q.1.2.2]) p.1.2.1
        · push_cast at h4
          exact le_antisymm q.1.2.2 (by change (1 : ℝ) ≤ _; linarith [p.1.2.1])
        · rw [h3, h1]
  have : T2Space MobiusSurface := inferInstance
  exact ⟨Topology.IsQuotientMap.homeomorphOfKerEq isQuotientMap_quot_mk
    (Topology.IsQuotientMap.of_compact_t2 hg hsurj) hker,
    Topology.IsQuotientMap.homeomorphOfKerEq_apply isQuotientMap_quot_mk
      (Topology.IsQuotientMap.of_compact_t2 hg hsurj) hker⟩

end Published2.TwoDimBordism.MobiusBandSanity
