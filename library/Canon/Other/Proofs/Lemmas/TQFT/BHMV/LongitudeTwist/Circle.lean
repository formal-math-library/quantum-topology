import Canon.Other.Proofs.Lemmas.Skein.EmbeddedProjection
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutLoops
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LongitudeTwist.CollarTurn
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Circles

/-!
# The circle round a hole on the upper sheet adds a longitude

Over the flat part of the top face the collar is vertical, so the flat lift of the circle round a
hole on the upper sheet is, in the standard handlebody, the longitude at the height of the middle
level, which is above everything outside the upper parts of the collar.

## Main results

* `Canon.BHMVPlanar.adds_flatLift_circle`: the operator of the circle adds the longitudes.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.StandardCollar

open HandlebodyProfile RegularFunction

variable {g : ℕ}

/-- The rate at which the height of the top of the collar grows. -/
def topRate (g : ℕ) (t : openUnitInterval) : ℝ :=
  level g / (2 * √(edge - level g * (1 - t))) / (2 * √edge)

/-- The height of the top of the collar grows. -/
theorem topRate_pos (g : ℕ) (t : openUnitInterval) : 0 < topRate g t := by
  have hL := (level_spec g).1
  have : 0 < edge - level g * (1 - t) := by nlinarith [level_le_edge g, t.2.1]
  unfold topRate
  positivity [edge_pos]

/-- Over the flat part of the top face the collar carries vertical vectors to vertical vectors. -/
theorem tangentMap_collar_vertical {a : Surface g} (h : ∀ k, 1 / 2 < factor g k (incl a))
    (ha : incl a 2 = √edge) (t : openUnitInterval) (w : ℝ) :
    tangentMap (𝓡 3) (𝓡 3)
        (Subtype.val : standardHandlebodyUnion [g] → EuclideanSpace ℝ (Fin 3))
        (tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (collar g)
          ((equivTangentBundleProd (𝓡 2) (Surface g) 𝓘(ℝ) openUnitInterval).symm
            (⟨a, 0⟩, ⟨t, w⟩))) =
      ⟨!₂[incl a 0, incl a 1, topHeight g t], !₂[0, 0, w * topRate g t]⟩ := by
  have hc := contMDiff_collar g
  have hf : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3)
      (Subtype.val ∘ collar g : _ → EuclideanSpace ℝ (Fin 3)) (a, t) :=
    (contMDiff_subtype_val.comp hc).mdifferentiableAt (n := ∞) (by simp)
  rw [← tangentMap_comp_at _ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp))]
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · show (collar g (a, t)).1 = _
    rw [collar_top h ha]
    rfl
  · show mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3)
      (Subtype.val ∘ collar g : _ → EuclideanSpace ℝ (Fin 3)) (a, t) ((0, w) : _ × ℝ) = _
    erw [mfderiv_prod_eq_add_apply hf, map_zero, zero_add]
    have hval : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : openUnitInterval → ℝ) t
        (ContinuousLinearMap.id ℝ ℝ) := by
      have h := ((contMDiff_subtype_val (I := 𝓘(ℝ)) (U := openUnitInterval)
        (n := ∞)).mdifferentiableAt (x := t) (by simp)).hasMFDerivAt
      rw [mfderiv_opens_val] at h
      exact h
    let G : ℝ → EuclideanSpace ℝ (Fin 3) := fun s =>
      !₂[incl a 0, incl a 1, 1 / 2 + √(edge - level g * (1 - s)) / (2 * √edge)]
    have hne : edge - level g * (1 - (t : ℝ)) ≠ 0 := by
      nlinarith [level_le_edge g, t.2.1, (level_spec g).1]
    have hG : HasDerivAt G !₂[0, 0, topRate g t] (t : ℝ) := by
      have hs : HasDerivAt (fun s : ℝ => √(edge - level g * (1 - s)) / (2 * √edge))
          (topRate g t) (t : ℝ) := by
        simpa [topRate] using (((((hasDerivAt_id (t : ℝ)).const_sub 1).const_mul
          (level g)).const_sub edge).sqrt hne).div_const (2 * √edge)
      refine ((hs.smul_const !₂[(0 : ℝ), 0, 1]).const_add
        !₂[incl a 0, incl a 1, 1 / 2]).congr_of_eventuallyEq (.of_forall fun s => ?_)
        |>.congr_deriv ?_
      · ext i
        fin_cases i <;> simp [G]
      · ext i
        fin_cases i <;> simp
    have he : (fun s : openUnitInterval => (collar g (a, s)).1) = G ∘ Subtype.val :=
      funext fun s => collar_top h ha s
    have hd := HasMFDerivAt.comp (x := t) (g := G) hG.hasFDerivAt.hasMFDerivAt hval
    show mfderiv 𝓘(ℝ) (𝓡 3) (fun s : openUnitInterval => (collar g (a, s)).1) t w = _
    rw [he, hd.mfderiv]
    show w • !₂[0, 0, topRate g t] = (_ : EuclideanSpace ℝ (Fin 3))
    ext i
    fin_cases i <;> simp

/-- The collar above a level holds everything at least as high as the top of that level. -/
theorem mem_image_collar_of_topHeight_le {p : standardHandlebodyUnion [g]} {a t : openUnitInterval}
    (hat : a < t) (hp : topHeight g t ≤ (p : EuclideanSpace ℝ (Fin 3)) 2) :
    p ∈ collar g '' (univ ×ˢ Ioi a) := by
  obtain ⟨hpos, -, -⟩ := mem_handlebody.1 p.2
  have hL := (level_spec g).1
  rw [mem_image_collar_upper]
  have hlt : (a : ℝ) < t := hat
  rw [rounded, profile_unsqueeze]
  simp only [unsqueeze, Matrix.cons_val, mul_pow, Real.sq_sqrt hpos.le]
  set z := (p : EuclideanSpace ℝ (Fin 3)) 2
  have hz1 := (mem_handlebody.1 p.2).2.2
  have h2 : √(edge - level g * (1 - t)) ≤ (2 * z - 1) * √edge := by
    rw [topHeight, ← le_sub_iff_add_le', div_le_iff₀ (by positivity [edge_pos])] at hp
    linarith
  have h3 : edge - level g * (1 - t) ≤ (2 * z - 1) ^ 2 * edge := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rwa [Real.sq_sqrt (by nlinarith [level_le_edge g, t.2.1]), mul_pow,
      Real.sq_sqrt edge_pos.le] at this
  have h4 : (2 * z - 1) ^ 2 ≤ 1 := by
    nlinarith [Real.sqrt_nonneg (edge - level g * (1 - t)), Real.sqrt_pos.2 edge_pos]
  nlinarith [profile_le_edge g (p : EuclideanSpace ℝ (Fin 3)),
    mul_nonneg (sub_nonneg.2 (profile_le_edge g (p : EuclideanSpace ℝ (Fin 3)))) (sub_nonneg.2 h4)]

end Canon.StandardCollar

namespace Canon.BHMVPlanar

open StandardSurface (sqDist innerRadius outerRadius plane)
open HandlebodyProfile (Surface)
open Canon.RegularFunction (incl)

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- The points of a circle round a hole on the upper sheet lie over the flat part of the top. -/
lemma circle_flat {g k : ℕ} (hk : k < g) {γ : SimpleClosedCurve (𝓡 2) (Surface g)}
    (hγ : γ.range = {p | 0 < incl p 2 ∧
      sqDist k (k + 1) (plane p) = innerRadius k (k + 1) ^ 2}) (t : ℝ) :
    (∀ l, 1 / 2 < HandlebodyProfile.factor g l (incl (γ t))) ∧
      incl (γ t) 2 = √HandlebodyProfile.edge ∧
      sqDist k (k + 1) (plane (γ t)) = innerRadius k (k + 1) ^ 2 := by
  obtain ⟨hr0, hr1⟩ := StandardSurface.radius_lt k.lt_succ_self
  obtain ⟨h0, h1⟩ : γ t ∈ {p : Surface g | 0 < incl p 2 ∧
      sqDist k (k + 1) (plane p) = innerRadius k (k + 1) ^ 2} := hγ ▸ ⟨t, rfl⟩
  have hf := StandardCollar.half_lt_factor_of_annulus hk h1.ge
    (h1.le.trans (pow_le_pow_left₀ hr0.le hr1.le 2)) (q := incl (γ t)) rfl rfl
  refine ⟨hf, ?_, h1⟩
  rw [← HandlebodyProfile.profile_eq_edge fun l => (hf l).le, ← StandardSurface.sq_height,
    Real.sqrt_sq h0.le]

/-- In the collar the circle, at a height and with a suitable vertical vector, is a longitude with
the unit vertical vector. -/
lemma range_collar_circle {g k : ℕ} (hk : k < g) {γ : SimpleClosedCurve (𝓡 2) (Surface g)}
    (hγ : γ.range = {p | 0 < incl p 2 ∧
      sqDist k (k + 1) (plane p) = innerRadius k (k + 1) ^ 2}) (τ : openUnitInterval) :
    range (tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (Subtype.val ∘ StandardCollar.collar g) ∘
        fun t => γ.verticalBand τ (StandardCollar.topRate g τ)⁻¹ t) =
      Skein.Closure.lift '' (circleShape (0 : Fin [g].length)
        (⟨k, hk⟩ : Fin [g][((0 : Fin [g].length) : ℕ)]) (StandardCollar.topHeight g τ)).curve := by
  obtain ⟨hr0, hr1⟩ := StandardSurface.radius_lt k.lt_succ_self
  have hpt := circle_flat hk hγ
  set H := StandardCollar.topHeight g τ
  set w := (StandardCollar.topRate g τ)⁻¹
  have hband : ∀ t, tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3)
      (Subtype.val ∘ StandardCollar.collar g) (γ.verticalBand τ w t) =
      Skein.Closure.lift !₂[incl (γ t) 0, incl (γ t) 1, H] := fun t => by
    rw [tangentMap_comp_at _ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((StandardCollar.contMDiff_collar g).mdifferentiableAt (by simp)),
      SimpleClosedCurve.verticalBand,
      StandardCollar.tangentMap_collar_vertical (hpt t).1 (hpt t).2.1,
      inv_mul_cancel₀ (StandardCollar.topRate_pos g τ).ne']
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 2 1
    ext i
    fin_cases i <;> simp
  have hc : holeX (0 : Fin [g].length) (⟨k, hk⟩ : Fin [g][((0 : Fin [g].length) : ℕ)]) =
      3 * ((k : ℝ) + 1) := rfl
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    refine ⟨_, ⟨(incl (γ t) 0 - 3 * ((k : ℝ) + 1)) / (5 / 4), incl (γ t) 1 / (5 / 4), ?_,
      ?_, ?_, rfl⟩, (hband t).symm⟩
    · have h := (hpt t).2.2
      simp only [sqDist, innerRadius, StandardSurface.centreBetween, plane] at h
      push_cast at h
      ring_nf at h ⊢
      linarith
    · simp only [circleShape]
      rw [hc]
      simp
      ring
    · simp [circleShape]; ring
  · rintro _ ⟨p, ⟨a, b, hab, p0, p1, p2⟩, rfl⟩
    simp only [circleShape, hc] at p0 p1 p2
    have hd : sqDist k (k + 1) (p 0, p 1) = innerRadius k (k + 1) ^ 2 := by
      simp only [sqDist, innerRadius, StandardSurface.centreBetween, p0, p1]
      push_cast
      linear_combination (25 / 16 : ℝ) * hab
    have hq := StandardCollar.incl_lift_annulus (g := g) hk hd.ge
      (hd.le.trans (pow_le_pow_left₀ hr0.le hr1.le 2))
    obtain ⟨t, ht⟩ : StandardSurface.lift g true (p 0, p 1) ∈ γ.range := by
      rw [hγ, mem_ofPred_eq, plane, hq]
      exact ⟨by simpa using Real.sqrt_pos.2 HandlebodyProfile.edge_pos, by simpa using hd⟩
    refine ⟨t, (hband t).trans (congrArg _ ?_)⟩
    rw [show γ t = StandardSurface.lift g true (p 0, p 1) from ht, hq]
    ext i
    fin_cases i <;> simp [p2, H]

/-- The flat lift of the inner circle of the annulus round a hole on the upper sheet adds the
longitudes round that hole. -/
theorem adds_flatLift_circle {g k : ℕ} (hk : k < g)
    {Φ : SkeinAlgebra (StandardCollar.orientation g) R A →ₐ[R]
      Module.End R (bhmvStateSpace R A [g])}
    (hΦ : ∀ L, IsTQFTOperator (StandardCollar.isBoundaryCollar g) L
      (Φ (SkeinAlgebra.mk _ R A L)))
    {γ : SimpleClosedCurve (𝓡 2) (Surface g)}
    (hγ : γ.range = {p | 0 < incl p 2 ∧
      sqDist k (k + 1) (plane p) = innerRadius k (k + 1) ^ 2}) :
    (longitudeKind (genera := [g]) 0 (⟨k, hk⟩ : Fin [g][((0 : Fin [g].length) : ℕ)])).Adds
      (Φ (SkeinAlgebra.mk _ R A γ.flatLift)) := by
  set τ := middleHeight
  set H := StandardCollar.topHeight g τ
  set w := (StandardCollar.topRate g τ)⁻¹
  have hw : 0 < w := inv_pos.2 (StandardCollar.topRate_pos g τ)
  have hpt := circle_flat hk hγ
  -- the circle at the middle height with the vector which the collar makes a unit vector
  let L₁ : FramedLink ((𝓡 2).prod 𝓘(ℝ)) (Surface g × openUnitInterval) :=
    ⟨1, fun _ t => γ.verticalBand τ w t, isFramedLinkBand_graphLift (fun _ : Fin 1 => γ)
      (fun i j h => absurd (Subsingleton.elim i j) h) (h := fun _ _ => (τ : ℝ))
      (w := fun _ _ => w) (fun _ => contDiff_const) (fun _ => contDiff_const) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => τ.2) fun _ _ => hw⟩
  rw [SkeinAlgebra.mk_eq_of_isIsotopic _ R A
    (FramedLink.isIsotopic_of_isVerticallyFramed_of_disjoint (L := γ.flatLift) (L' := L₁)
      (fun _ _ => ⟨1, one_pos, rfl⟩) (fun _ => γ) (fun _ _ => rfl)
      (fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h) (Equiv.refl _) (h := fun _ => τ)
      (w := fun _ => w) (fun _ => hw) fun _ => rfl)]
  refine LoopKind.adds_of_avoids
    (longitudeKind (genera := [g]) 0 (⟨k, hk⟩ : Fin [g][((0 : Fin [g].length) : ℕ)]))
    hΦ (a₀ := ⟨1 / 4, by norm_num, by norm_num⟩)
    (S₀ := circleShape (0 : Fin [g].length) (⟨k, hk⟩ : Fin [g][((0 : Fin [g].length) : ℕ)]) H)
    ⟨H, ?_, rfl⟩ ?_ ?_
  · obtain ⟨-, h0, h1⟩ := HandlebodyProfile.mem_handlebody.1
      (StandardCollar.collar g (γ 0, τ)).2
    rw [StandardCollar.collar_top (hpt 0).1 (hpt 0).2.1] at h0 h1
    simpa [H, StandardCollar.topHeight] using And.intro h0 h1
  · rintro _ ⟨p, hp, rfl⟩ -
    by_contra hle
    exact hp (StandardCollar.mem_image_collar_of_topHeight_le (t := τ)
      (show (1 / 4 : ℝ) < 1 / 2 by norm_num) (not_lt.1 hle))
  · have e : L₁.support = range fun t => γ.verticalBand τ w t :=
      Subset.antisymm (iUnion_subset fun _ => Subset.rfl)
        (subset_iUnion (fun i => range (L₁.band i)) (0 : Fin 1))
    rw [e, ← range_comp, LoopKind.support]
    show _ = tangentMap (𝓡 3) (𝓡 3) id '' _
    rw [tangentMap_id, image_id]
    exact range_collar_circle hk hγ τ

end Canon.BHMVPlanar

end
