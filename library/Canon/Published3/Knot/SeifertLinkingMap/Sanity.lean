/-
Tests for the linking map of a Seifert surface.
-/
import Canon.Lemmas.Knot.SeifertMatrixBand
import Canon.Lemmas.Surface.PlanarType
import Canon.Published3.Knot.LinkingAlong.Sanity
import Canon.Published3.Knot.SeifertLinkingMap

/-!
# Tests for the linking map of a Seifert surface

* The linking map sends the class of a smooth closed curve to its linking numbers with the given
  curves, and it is the only homomorphism that does.
* Its coordinates are the homomorphisms `Published3.linkingHomAlong` of the curves.
* Example: the band with one full twist around the unit circle, with its core as the curve.  The
  circle `t ↦ (1 + cos t, 0, sin t)` runs once around the band and has the value `-1`; run `k`
  times, it has the value `-k`.
-/

namespace Published3.SeifertSurface

open scoped ContDiff Manifold unitInterval

noncomputable section

attribute [local instance 2000] chartedSpaceSelf

section General

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (S : SeifertSurface L) {r : ℕ}
  (a : Fin r → C(Circle, S.carrier))
  (ha : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
  (x : ↥S.carrierᶜ)

/-- The value on the class of a loop that is traced by a smooth closed curve. -/
theorem linkingMap_apply {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (hp : Function.Periodic γ (2 * Real.pi)) (ℓ : Path x x)
    (hℓ : ∀ s : I, (ℓ s : EuclideanSpace ℝ (Fin 3)) = γ (2 * Real.pi * s)) (i : Fin r) :
    S.linkingMap a ha x
        (.ofMul (.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)))) i =
      Knot.lk (fun t => a i (Circle.exp t)) γ :=
  congrFun ((S.existsUnique_isLinkingMap a ha x).choose_spec.1 γ ℓ hγ hp hℓ) i

/-- The curve `a i` misses the complement of the surface. -/
def toCurveComplement (i : Fin r) :
    C(↥S.carrierᶜ, ↥(Set.range fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))ᶜ) :=
  ⟨fun y => ⟨y, fun ⟨t, ht⟩ => y.2 (ht ▸ (a i (Circle.exp t)).2)⟩, by fun_prop⟩

/-- The coordinates of the linking map are the linking homomorphisms of the curves, along the
inclusion of the complement of the surface in the complement of the curve. -/
theorem linkingMap_eq_linkingHomAlong (c : FundamentalGroup ↥S.carrierᶜ x) (i : Fin r) :
    S.linkingMap a ha x (.ofMul (.of c)) i = (linkingHomAlong
      ((ha i).of_le (by exact_mod_cast le_top)) (fun t => by simp only [Circle.periodic_exp t])
      (toCurveComplement S a i) x (.of c)).toAdd := by
  obtain ⟨ν, ⟨⟨g, hg⟩, -⟩, -⟩ := S.isOrientedSurface
  have hS : IsClosed S.carrier := (isCompact_iff_compactSpace.2 hg.compactSpace).isClosed
  obtain ⟨γ, ℓ, hγ, hγp, hℓ, rfl⟩ :=
    LinkingVector.exists_closedCurve ⟨S.carrierᶜ, hS.isOpen_compl⟩ x c
  have hmem : ∀ t, γ t ∈ S.carrierᶜ := fun t => by
    obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := hγp.exists_mem_Ico₀ Real.two_pi_pos t
    have h := (ℓ ⟨s / (2 * Real.pi), div_nonneg hs0 Real.two_pi_pos.le,
      (div_le_one Real.two_pi_pos).2 hs1.le⟩).2
    rw [hℓ] at h
    rw [hs]
    convert h using 2
    field_simp
  exact (S.linkingMap_apply a ha x hγ hγp ℓ hℓ i).trans (congrArg Multiplicative.toAdd
    (LinkingAlongSanity.linkingHomAlong_eq_lk _ _ (toCurveComplement S a i) ℓ
      (hγ.of_le (by exact_mod_cast le_top))
      (fun u t h => hmem t (h ▸ (a i (Circle.exp u)).2)) hℓ)).symm

end General

/-! ### The band with one full twist -/

/-- The band with one full twist around the unit circle, as a Seifert surface of the link of its two
boundary circles. -/
def band : SeifertSurface Knot.bandLink where
  carrier := Knot.twistedBand
  normal p := Knot.bandNormal p
  isOrientedSurface := by
    refine ⟨Knot.bandNormal, ⟨⟨0, Surface.isOfType_cylinder.of_homeomorph
      Knot.bandHomeomorph.symm⟩, fun p hp => ?_, fun p hp => ?_, Knot.contDiff_bandNormal,
      fun p hp => Knot.norm_bandNormal hp, fun γ w hγ hw => Knot.twistedBand_velocity hγ hw⟩,
      fun _ => rfl⟩
    · rw [Knot.carrier_bandLink] at hp
      exact Knot.isSurfaceAt_twistedBand hp.1 fun he => hp.2 ⟨hp.1, he⟩
    · rw [Knot.carrier_bandLink] at hp ⊢
      exact Knot.isSurfaceWithEdgeAt_twistedBand hp.1 hp.2

/-- The circle `t ↦ (1 + cos t, 0, sin t)` does not meet the band. -/
theorem notMem_twistedBand (t : ℝ) : !₂[1 + Real.cos t, 0, Real.sin t] ∉ Knot.twistedBand := by
  rintro ⟨c, d, s, h, hs, hp⟩
  have e0 : 1 + Real.cos t = (1 - s * d) * c :=
    congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hp
  have e1 : 0 = (1 - s * d) * d := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hp
  have e2 : Real.sin t = s * c := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hp
  obtain rfl : d = 0 := (mul_eq_zero.1 e1.symm).resolve_left fun h0 => by
    linarith [Knot.one_sub_mul_pos h hs]
  have hc : c * c = 1 := by linarith [h]
  have h1 := Real.sin_sq_add_cos_sq t
  have h2 : s ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.1 hs]
  rcases mul_self_eq_one_iff.1 hc with rfl | rfl
  · have h0 : Real.cos t = 0 := by linarith
    rw [h0, e2] at h1
    linarith
  · linarith [Real.neg_one_le_cos t]

/-- Example.  The first curve is the core `t ↦ (cos t, sin t, 0)` of the band with one full twist,
the second one is constant.  The circle `t ↦ (1 + cos t, 0, sin t)` runs once around the band, and
its linking numbers with the two curves are `-1` and `0`. -/
theorem exists_linkingMap_eq : ∃ (S : SeifertSurface Knot.bandLink)
    (a : Fin 2 → C(Circle, S.carrier))
    (ha : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (x : ↥S.carrierᶜ) (ℓ : Path x x),
      (∀ t : ℝ, (a 0 (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = !₂[Real.cos t, Real.sin t, 0]) ∧
        (∀ z w, a 1 z = a 1 w) ∧
        (∀ s : I, (ℓ s : EuclideanSpace ℝ (Fin 3)) =
          !₂[1 + Real.cos (2 * Real.pi * s), 0, Real.sin (2 * Real.pi * s)]) ∧
        S.linkingMap a ha x
          (.ofMul (.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)))) = ![-1, 0] := by
  have hcore : ∀ t : ℝ, (Knot.bandCore (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) =
      !₂[Real.cos t, Real.sin t, 0] := Knot.bandCore_exp
  have ha : ∀ i : Fin 2, ContDiff ℝ ∞ fun t : ℝ =>
      ((![Knot.bandCore, ContinuousMap.const _ (Knot.bandCore 1)] i (Circle.exp t) :
        Knot.twistedBand) : EuclideanSpace ℝ (Fin 3)) := fun i => by
    fin_cases i
    · refine (funext hcore : (fun t : ℝ => (Knot.bandCore (Circle.exp t) :
        EuclideanSpace ℝ (Fin 3))) = _) ▸ contDiff_euclidean.2 fun j => ?_
      fin_cases j
      exacts [Real.contDiff_cos, Real.contDiff_sin, contDiff_const]
    · exact contDiff_const
  have hγ : ContDiff ℝ ∞ fun t : ℝ =>
      (!₂[1 + Real.cos t, 0, Real.sin t] : EuclideanSpace ℝ (Fin 3)) := by
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    exacts [contDiff_const.add Real.contDiff_cos, contDiff_const, Real.contDiff_sin]
  let ℓ : Path (⟨_, notMem_twistedBand 0⟩ : ↥Knot.twistedBandᶜ) ⟨_, notMem_twistedBand 0⟩ :=
    { toFun s := ⟨_, notMem_twistedBand (2 * Real.pi * s)⟩
      continuous_toFun := (hγ.continuous.comp (by fun_prop)).subtype_mk _
      source' := by simp
      target' := by simp }
  refine ⟨band, ![Knot.bandCore, ContinuousMap.const _ (Knot.bandCore 1)], ha, _, ℓ, hcore,
    fun _ _ => rfl, fun _ => rfl, funext fun i => ?_⟩
  refine (band.linkingMap_apply ![Knot.bandCore, ContinuousMap.const _ (Knot.bandCore 1)] ha _
    hγ (fun t => by simp) ℓ (fun _ => rfl) i).trans ?_
  fin_cases i
  · exact SurfaceLinking.lk_hopf hcore fun _ => rfl
  · exact SurfaceLinking.lk_const (fun _ _ => rfl) _

end

end Published3.SeifertSurface
