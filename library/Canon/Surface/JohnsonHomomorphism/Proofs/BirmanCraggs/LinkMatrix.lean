/-
The linking matrix of the stacked cores of a word of twists.
-/
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.AngleJump
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurvedShift
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.LevelCore

/-!
# The linking matrix of a layered link

Off the diagonal the linking matrix of the layered link of a word is the linking pairing of the
two cores, the lower one first. On the diagonal the pairing of a core with itself is moved by the
turn of the framing: one, in the sense of the letter and of the hand of its band.

## Main definitions

* `StableMappingClass.bandHand c b`: the hand of a band thickened along the collar;
* `StableMappingClass.letterSign c b`: the sign of a letter corrected by this hand.

## Main results

* `StableMappingClass.hasPushOffLinking_turn`: the framing number of a letter;
* `StableMappingClass.linkingMatrix_layeredLink`.
-/

noncomputable section

open Set Function Filter Real Topology
open scoped Manifold ContDiff

namespace StableMappingClass

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  (c : Canon.LayerCollar F) (b : Canon.SignedBand F)

/-- The volume of the three directions of a band thickened at level zero. -/
def bandVolume (p : (ℝ × ℝ) × ℝ) : ℝ :=
  Canon.GaussIntegral.triple (fderiv ℝ (c.thickBand b 0) p ((1, 0), 0))
    (fderiv ℝ (c.thickBand b 0) p ((0, 1), 0)) (fderiv ℝ (c.thickBand b 0) p ((0, 0), 1))

open Classical in
/-- The hand in space of a band thickened along a collar. -/
def bandHand : ℤˣ :=
  if 0 < bandVolume c b 0 then 1 else -1

/-- The sign of a letter, in the sense of the hand of its band. -/
def letterSign : ℤˣ := b.sign * bandHand c b

/-- The three directions of a thickened band are independent. -/
theorem bandVolume_ne_zero (p : (ℝ × ℝ) × ℝ) : bandVolume c b p ≠ 0 := by
  intro h
  obtain ⟨v, hv, he⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  set L := fderiv ℝ (c.thickBand b 0) p
  have h' : L ((v 0, v 1), v 2) = 0 := by
    have hsum : ((v 0, v 1), v 2) = v 0 • (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) +
        v 1 • (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) + v 2 • (((0 : ℝ), (0 : ℝ)), (1 : ℝ)) := by simp
    rw [hsum, map_add, map_add, map_smul, map_smul, map_smul]
    ext i
    have := congrFun he i
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using this
  have h0 := c.injective_fderiv_thickBand b 0 p (h'.trans (map_zero L).symm)
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
  exact hv (funext fun i => by fin_cases i; exacts [h0.1.1, h0.1.2, h0.2])

/-- Every band has one hand throughout. -/
theorem bandHand_pos (p : (ℝ × ℝ) × ℝ) : 0 < ((bandHand c b : ℤ) : ℝ) * bandVolume c b p := by
  have hd : ∀ v, Continuous fun p => fderiv ℝ (c.thickBand b 0) p v := fun v =>
    ((c.contDiff_thickBand b 0).continuous_fderiv (by simp)).clm_apply continuous_const
  have hc : Continuous (bandVolume c b) := by
    unfold bandVolume
    simp only [Canon.GaussIntegral.triple_def]
    fun_prop
  have hne := bandVolume_ne_zero c b
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨q, -, hq⟩ : ∃ q ∈ (univ : Set ((ℝ × ℝ) × ℝ)), bandVolume c b q = 0 := by
    rcases (hne 0).lt_or_gt with h0 | h0
    · simp [bandHand, h0.not_gt] at hle
      exact isPreconnected_univ.intermediate_value (mem_univ 0) (mem_univ p) hc.continuousOn
        ⟨h0.le, hle⟩
    · simp [bandHand, h0] at hle
      exact isPreconnected_univ.intermediate_value (mem_univ p) (mem_univ 0) hc.continuousOn
        ⟨hle, h0.le⟩
  exact hne q hq

/-- The solid angle of the core in the punctured planes across it. -/
def meridianFamily : C(ℝ × ↥({0}ᶜ : Set (ℝ × ℝ)), AddCircle (1 : ℝ)) :=
  (coreAngle c b).comp
    ⟨fun q => ⟨c.toFun (b.band (q.1, squash q.2.1.1), squash q.2.1.2), toFun_notMem_core c b (by
      rw [band_mem_coreSet_iff]
      refine not_and_or.1 fun h => q.2.2 ?_
      exact Prod.ext (squash_injective (h.1.trans squash_zero.symm))
        (squash_injective (h.2.trans squash_zero.symm)))⟩,
      (c.isLocalDiffeomorph.contMDiff.continuous.comp
        ((b.isAnnularBand.contMDiff.continuous.comp (continuous_fst.prodMk
          (continuous_squash.comp (continuous_fst.comp (continuous_subtype_val.comp
            continuous_snd))))).prodMk
              (continuous_squash.comp (continuous_snd.comp (continuous_subtype_val.comp
                continuous_snd))))).subtype_mk _⟩

/-- At time zero the family is the plane across the core. -/
theorem meridianFamily_zero (q : ↥({0}ᶜ : Set (ℝ × ℝ))) :
    meridianFamily c b (0, q) = meridianPlane c b q := rfl

/-- The planes across the core have period one. -/
theorem meridianFamily_add_one (t : ℝ) (q : ↥({0}ᶜ : Set (ℝ × ℝ))) :
    meridianFamily c b (t + 1, q) = meridianFamily c b (t, q) :=
  congrArg (coreAngle c b) (Subtype.ext (by
    simp only [ContinuousMap.coe_mk]
    rw [b.isAnnularBand.periodic]))

/-- The pushed core after deformation: one turn on the unit circle against the sign. -/
def turnedCore (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  c.thickBand b 0 ((t, squash (cos (2 * π * t))),
    squash (-((b.sign : ℤ) : ℝ) * sin (2 * π * t)))

/-- The core and the turned core are disjoint loops. -/
theorem areDisjointLoops_turnedCore :
    Canon.AreDisjointLoops (levelLoop c (coreLoop b) 0) (turnedCore c b) := by
  refine ⟨contDiff_levelLoop c _ 0, ?_, periodic_levelLoop c _ 0, fun t => ?_, fun s t e => ?_⟩
  · refine ((c.contDiff_thickBand b 0).of_le (by simp)).comp ((contDiff_id.prodMk ?_).prodMk ?_)
    · exact (contDiff_arctan.div_const 8).comp (contDiff_const.mul contDiff_id).cos
    · exact (contDiff_arctan.div_const 8).comp
        (contDiff_const.mul (contDiff_const.mul contDiff_id).sin)
  · simp [turnedCore, Canon.LayerCollar.thickBand, b.isAnnularBand.periodic, mul_add]
  · simp only [levelLoop, turnedCore, Canon.LayerCollar.thickBand, zero_add, coreLoop] at e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (c.injective e)
    have hc := squash_injective ((b.isAnnularBand.injective_mod _ _ e₁).1.symm.trans
      squash_zero.symm)
    have hs := squash_injective (e₂.symm.trans squash_zero.symm)
    simp at hs
    simpa [hc, hs] using sin_sq_add_cos_sq (2 * π * t)

/-- The turned core links the core as its pushes along the levels do, less the sign. -/
theorem loopLinking_turnedCore :
    Canon.loopLinking (levelLoop c (coreLoop b) 0) (turnedCore c b) =
      levelPairing c (coreLoop b).latticeClass (coreLoop b).latticeClass - letterSign c b := by
  set α := levelLoop c (coreLoop b) 0
  obtain ⟨L, hL, hl⟩ := Canon.exists_addCircle_lift
    (g := fun p : ℝ × ℝ × ℝ => meridianFamily c b (p.1, polarPoint p.2))
    ((meridianFamily c b).continuous.comp
      (continuous_fst.prodMk (continuous_polarPoint.comp continuous_snd)))
  -- along the core
  have hd₁ := areDisjointLoops_levelLoop c (coreLoop b) (coreLoop b) squash_one_pos.ne
  let ℓ₁ : ℝ → ↥(range α)ᶜ := fun t =>
    ⟨levelLoop c (coreLoop b) (squash 1) t, fun ⟨u, e⟩ => hd₁.apply_ne u t e⟩
  have hℓ₁ : IsLoop ℓ₁ := ⟨hd₁.contDiff_right.continuous.subtype_mk _,
    fun t => Subtype.ext (hd₁.periodic_right t)⟩
  have h₁ := cast_winding_eq_of_lift (h := coreAngle c b) hℓ₁
    (θ := fun t => L (t, (1 / 4, 0))) (by fun_prop) fun t => by
      rw [hl]
      refine congrArg (coreAngle c b) (Subtype.ext ?_)
      show c.toFun (b.band (t, squash (exp 0 * cos (2 * π * (1 / 4)))),
        squash (exp 0 * sin (2 * π * (1 / 4)))) = c.toFun (b.band (t, 0), squash 1)
      rw [show 2 * π * (1 / 4) = π / 2 by ring]
      simp
  rw [show winding (coreAngle c b) ℓ₁ = _ from winding_angleMap hd₁ hℓ₁ fun t => rfl,
    ← levelPairing_class c (coreLoop b) (coreLoop b) squash_one_pos] at h₁
  -- along the turned core
  have hd₂ := areDisjointLoops_turnedCore c b
  let ℓ₂ : ℝ → ↥(range α)ᶜ := fun t => ⟨turnedCore c b t, fun ⟨u, e⟩ => hd₂.apply_ne u t e⟩
  have hℓ₂ : IsLoop ℓ₂ := ⟨hd₂.contDiff_right.continuous.subtype_mk _,
    fun t => Subtype.ext (hd₂.periodic_right t)⟩
  set s : ℝ := ((b.sign : ℤ) : ℝ) with hs
  have h₂ := cast_winding_eq_of_lift (h := coreAngle c b) hℓ₂
    (θ := fun t => L (t, (-(s * t), 0))) (by fun_prop) fun t => by
      rw [hl]
      refine congrArg (coreAngle c b) (Subtype.ext ?_)
      simp only [ContinuousMap.coe_mk, polarPoint, ℓ₂, turnedCore, Canon.LayerCollar.thickBand,
        zero_add, exp_zero, one_mul]
      rcases Int.units_eq_one_or b.sign with h | h <;> simp [s, h]
  rw [show winding (coreAngle c b) ℓ₂ = _ from winding_angleMap hd₂ hℓ₂ fun t => rfl] at h₂
  -- the planes are carried once round and turned once
  have hround := Canon.lift_sub_eq (θ := fun q : ℝ × ℝ => L (1, q)) (η := fun q => L (0, q))
    (by fun_prop) (by fun_prop)
    (fun q => by rw [hl, hl, ← meridianFamily_add_one c b 0, zero_add])
    (1 / 4, 0) (-s, 0)
  have hturn := meridianPlane_lift c b (σ := bandHand c b) (bandHand_pos c b)
    (L := fun q => L (0, q)) (by fun_prop) fun q => by rw [hl, meridianFamily_zero]
  have hbs : ((letterSign c b : ℤ) : ℝ) = s * ((bandHand c b : ℤ) : ℝ) := by
    simp [letterSign, s]
  have hneg : L (0, (-s, 0)) - L (0, (0, 0)) = -((letterSign c b : ℤ) : ℝ) := by
    rw [hbs]
    rcases Int.units_eq_one_or b.sign with h | h
    · have := hturn (-1)
      simp [s, h] at this ⊢
      linarith
    · have := hturn 0
      simp [s, h] at this ⊢
      linarith
  simp only [mul_one, mul_zero, neg_zero] at h₁ h₂
  have : ((Canon.loopLinking α (turnedCore c b) : ℤ) : ℝ) =
      ((levelPairing c (coreLoop b).latticeClass (coreLoop b).latticeClass -
        (letterSign c b : ℤ) : ℤ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast this

/-- One turn against the sign moves the self-pairing of the core by the sign of the letter. -/
theorem hasPushOffLinking_turn (z : ℝ) :
    Canon.HasPushOffLinking (c.levelCore b z)
      (fun t => fderiv ℝ (c.thickBand b z) ((t, 0), 0) (Canon.LayerCollar.turn b.sign t))
      (levelPairing c (coreLoop b).latticeClass (coreLoop b).latticeClass - letterSign c b) := by
  set T := c.thickBand b z
  set s : ℝ := -((b.sign : ℤ) : ℝ) with hs
  have hs0 : s ≠ 0 := by rcases Int.units_eq_one_or b.sign with h | h <;> simp [s, h]
  let Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q =>
    T ((q.2, q.1 * cos (2 * π * q.2)), q.1 * (s * sin (2 * π * q.2)))
  have hΦ : ContDiff ℝ ∞ Φ := (c.contDiff_thickBand b z).comp
    ((contDiff_snd.prodMk (contDiff_fst.mul (contDiff_const.mul contDiff_snd).cos)).prodMk
      (contDiff_fst.mul (contDiff_const.mul (contDiff_const.mul contDiff_snd).sin)))
  have hΦp : ∀ e t, Φ (e, t + 1) = Φ (e, t) := fun e t => by
    simp [Φ, T, Canon.LayerCollar.thickBand, b.isAnnularBand.periodic, mul_add]
  have hw : ∀ t, fderiv ℝ Φ (0, t) (1, 0) =
      fderiv ℝ T ((t, 0), 0) (Canon.LayerCollar.turn b.sign t) := fun t => by
    have hp : HasDerivAt
        (fun e : ℝ => ((t, e * cos (2 * π * t)), e * (s * sin (2 * π * t))))
        (Canon.LayerCollar.turn b.sign t) 0 :=
      ((hasDerivAt_const (0 : ℝ) t).prodMk
        (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const (cos (2 * π * t)))).prodMk
          (by simpa [s] using (hasDerivAt_id (0 : ℝ)).mul_const (s * sin (2 * π * t)))
    have h1 : HasDerivAt (fun e : ℝ => Φ (e, t))
        (fderiv ℝ T ((t, 0), 0) (Canon.LayerCollar.turn b.sign t)) 0 :=
      (((c.contDiff_thickBand b z).differentiable (by simp)) ((t, 0), 0)).hasFDerivAt
        |>.comp_hasDerivAt_of_eq (0 : ℝ) hp (by simp)
    have h2 : HasDerivAt (fun e : ℝ => Φ (e, t)) (fderiv ℝ Φ (0, t) (1, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (f := fun e : ℝ => (e, t)) (0 : ℝ)
        ((hΦ.differentiable (by simp) (0, t)).hasFDerivAt)
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t))
    exact h2.unique h1
  have hev := Canon.eventually_gaussLinkingIntegral_eq_of_family (γ := c.levelCore b z) hΦ hΦp
    (fun t => by simp [Φ, T, Canon.LayerCollar.levelCore]) hw (c.isFraming_turn b z)
    (fun s t => c.exists_int_of_levelCore_eq b z) (c.deriv_thickBand_ne_zero b z)
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε hpos
  have hε0 : (0 : ℝ) < ε := hpos
  have hoff : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x t, c.levelCore b ((1 - u) * z) x ≠
      c.thickBand b ((1 - u) * z) ((t, (1 - u) * (ε * cos (2 * π * t)) +
        u * squash (cos (2 * π * t))),
        (1 - u) * (ε * (s * sin (2 * π * t))) + u * squash (s * sin (2 * π * t))) := by
    intro u hu x t e
    simp only [Canon.LayerCollar.levelCore, Canon.LayerCollar.thickBand] at e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (c.injective e)
    have hc := ((b.isAnnularBand.injective_mod _ _ e₁).1).symm
    have hsn : (1 - u) * (ε * (s * sin (2 * π * t))) + u * squash (s * sin (2 * π * t)) = 0 := by
      linarith
    have key : ∀ v : ℝ, (1 - u) * (ε * v) + u * squash v = 0 → v = 0 := fun v hv => by
      have hpos' : ∀ w : ℝ, 0 < w → 0 < (1 - u) * (ε * w) + u * squash w := fun w hw => by
        have hq : 0 < squash w := div_pos (arctan_pos.2 hw) (by norm_num)
        rcases hu.1.eq_or_lt with rfl | hu0
        · simp [hε0, hw]
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) (mul_pos hε0 hw).le)
            (mul_pos hu0 hq)
      rcases lt_trichotomy v 0 with h | h | h
      · have := hpos' (-v) (neg_pos.2 h)
        rw [squash_neg] at this
        linarith
      · exact h
      · linarith [hpos' v h]
    have h₁ := key _ hc
    have h₂ := (mul_eq_zero.1 (key _ hsn)).resolve_left hs0
    simpa [h₁, h₂] using sin_sq_add_cos_sq (2 * π * t)
  have hlk : Canon.loopLinking (c.levelCore b z) (fun t => Φ (ε, t)) =
      Canon.loopLinking (levelLoop c (coreLoop b) 0) (turnedCore c b) := by
    have := Canon.loopLinking_eq_of_homotopy
      (Γ := fun u => c.levelCore b ((1 - u) * z))
      (Δ := fun u t => c.thickBand b ((1 - u) * z) ((t, (1 - u) * (ε * cos (2 * π * t)) +
        u * squash (cos (2 * π * t))),
        (1 - u) * (ε * (s * sin (2 * π * t))) + u * squash (s * sin (2 * π * t))))
      ((c.contDiff_levelCore b).continuous.comp
        ((by fun_prop : Continuous fun p : ℝ × ℝ => ((1 - p.1) * z, p.2))))
      (by
        have h := (c.contDiff_thickBand b 0).continuous
        have := continuous_squash
        refine ((by fun_prop : Continuous fun p : ℝ × ℝ => c.thickBand b 0 ((p.2,
          (1 - p.1) * (ε * cos (2 * π * p.2)) + p.1 * squash (cos (2 * π * p.2))),
          (1 - p.1) * z + ((1 - p.1) * (ε * (s * sin (2 * π * p.2))) +
            p.1 * squash (s * sin (2 * π * p.2)))))).congr fun p => ?_
        simp [Canon.LayerCollar.thickBand, uncurry])
      (fun u => c.periodic_levelCore b _)
      (fun u t => by
        simp [Canon.LayerCollar.thickBand, b.isAnnularBand.periodic, mul_add])
      hoff
    rw [show levelLoop c (coreLoop b) 0 = c.levelCore b 0 from
      funext fun t => (c.levelCore_apply b 0 t).symm]
    unfold turnedCore
    simpa [Φ, T, s, Canon.LayerCollar.thickBand] using this
  have hd : Canon.AreDisjointLoops (c.levelCore b z) fun t => Φ (ε, t) :=
    ⟨((c.contDiff_levelCore b).comp (contDiff_const.prodMk contDiff_id)).of_le (by simp),
      (hΦ.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp),
      c.periodic_levelCore b z, hΦp ε, fun x t e => by
        refine hoff 0 (left_mem_Icc.2 zero_le_one) x t ?_
        simpa [Φ, T] using e⟩
  rw [← hε, ← Canon.linkingNumber_cast hd, ← Canon.loopLinking_eq_linkingNumber hd, hlk,
    loopLinking_turnedCore]

/-- The linking matrix of the layered link: the pairing of the cores, the lower first, less the
signs of the letters on the diagonal. -/
theorem linkingMatrix_layeredLink (w : List (Canon.SignedBand F)) (i j : Fin w.length) :
    (c.layeredLink w).linkingMatrix i j =
      if i < j then levelPairing c (coreLoop w[i]).latticeClass (coreLoop w[j]).latticeClass
      else if j < i then levelPairing c (coreLoop w[j]).latticeClass (coreLoop w[i]).latticeClass
      else levelPairing c (coreLoop w[i]).latticeClass (coreLoop w[i]).latticeClass -
        letterSign c w[i] := by
  set L := c.layeredLink w
  have hcurve : ∀ k : Fin w.length, L.curve k = levelLoop c (coreLoop w[k]) (k : ℕ) := fun k =>
    funext fun t => by
      simp [L, Canon.LayerCollar.layeredLink, Canon.LayerCollar.thickBand, levelLoop, coreLoop]
  rcases eq_or_ne i j with rfl | hij
  · rw [if_neg (lt_irrefl i), if_neg (lt_irrefl i)]
    exact (dif_pos rfl).trans
      (L.framingNumber_eq_of_hasPushOffLinking i (hasPushOffLinking_turn c w[i] _))
  · have hz : ((i : ℕ) : ℝ) ≠ ((j : ℕ) : ℝ) := fun e => hij (Fin.ext (Nat.cast_injective e))
    have hd := areDisjointLoops_levelLoop c (coreLoop w[i]) (coreLoop w[j]) hz
    have hlk : L.linkingMatrix i j = Canon.loopLinking (levelLoop c (coreLoop w[i]) (i : ℕ))
        (levelLoop c (coreLoop w[j]) (j : ℕ)) := by
      refine (dif_neg hij).trans ?_
      rw [Canon.loopLinking_eq_linkingNumber hd]
      show round (Canon.gaussLinkingIntegral (L.curve i) (L.curve j)) = round _
      rw [hcurve, hcurve]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [if_pos h, hlk, levelPairing_class c _ _ (Nat.cast_lt.2 (show (i : ℕ) < j from h))]
    · rw [if_neg h.not_gt, if_pos h, hlk,
        levelPairing_class c _ _ (Nat.cast_lt.2 (show (j : ℕ) < i from h)), hd.loopLinking_comm]

end StableMappingClass
