/-
The skew part of the linking pairing counts the crossings of a band.
-/
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.BandTurn
import Canon.Surface.JohnsonHomomorphism.Proofs.BirmanCraggs.LevelPairing
import Canon.Other.Proofs.Lemmas.Knot.Linking.MeridianLoop
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.LinearFrame
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The skew part of the linking pairing

Moved from below a band to above it, a loop changes its linking number with the core by the
number of its crossings of the band, in the sense of the hand of the collar. Off the core the
change of the solid angle along the vertical segment is a function; across the core it jumps by
the turns of the solid angle round a meridian, which is one.

## Main definitions

* `StableMappingClass.coreLoop b`: the core as a loop of class `C¹`;
* `StableMappingClass.meridianPlane`: the solid angle of the core in the plane across it.

## Main results

* `StableMappingClass.continuous_pathTurn_family`: turns vary continuously over any space;
* `StableMappingClass.levelPairing_sub_levelPairing`: `V(γ, b) - V(b, γ) = σ N(γ)`.
-/

noncomputable section

open Set Function Topology Real
open scoped Manifold ContDiff

namespace StableMappingClass

/-- The turns of a continuous family of paths vary continuously, over any space. -/
theorem continuous_pathTurn_family {X : Type*} [TopologicalSpace X]
    {G : X → ℝ → AddCircle (1 : ℝ)} (hG : Continuous (uncurry G)) :
    Continuous fun x => Canon.pathTurn (G x) := by
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let H : C(unitInterval × X, AddCircle (1 : ℝ)) :=
    ⟨fun p => G p.2 p.1 - G p.2 0, (hG.comp (continuous_snd.prodMk
      (continuous_subtype_val.comp continuous_fst))).sub
        (hG.comp (continuous_snd.prodMk continuous_const))⟩
  let f : C(X, ℝ) := ContinuousMap.const X 0
  have H0 : ∀ x, H (0, x) = ((↑) : ℝ → AddCircle (1 : ℝ)) (f x) := fun x => by
    show G x ((0 : unitInterval) : ℝ) - G x 0 = ((0 : ℝ) : AddCircle (1 : ℝ))
    simp
  have hl := fun p => congrFun (cov.liftHomotopy_lifts H f H0) p
  have key : ∀ x, Canon.pathTurn (G x) = cov.liftHomotopy H f H0 (1, x) := by
    intro x
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (G x 0)
    have hp : Continuous fun t : ℝ => cov.liftHomotopy H f H0 (projIcc 0 1 zero_le_one t, x) :=
      (cov.liftHomotopy H f H0).continuous.comp (continuous_projIcc.prodMk continuous_const)
    rw [Canon.pathTurn_eq (g := G x) (hG.comp (continuous_const.prodMk continuous_id))
      (θ := fun t => c + cov.liftHomotopy H f H0 (projIcc 0 1 zero_le_one t, x))
      (continuous_const.add hp).continuousOn fun t ht => by
        rw [AddCircle.coe_add, projIcc_of_mem _ ht]
        have e : ((cov.liftHomotopy H f H0 (⟨t, ht⟩, x) : ℝ) : AddCircle (1 : ℝ)) =
            G x t - G x 0 := hl (⟨t, ht⟩, x)
        rw [e, show ((c : ℝ) : AddCircle (1 : ℝ)) = G x 0 from hc, add_sub_cancel]]
    rw [projIcc_right, projIcc_left,
      show cov.liftHomotopy H f H0 (⟨0, left_mem_Icc.2 zero_le_one⟩, x) = 0 from
        cov.liftHomotopy_zero H f H0 x]
    simp
  simp only [key]
  exact (cov.liftHomotopy H f H0).continuous.comp (continuous_const.prodMk continuous_id)

/-- A change of parameter of the line onto an interval inside `(-1/4, 1/4)`. -/
def squash (v : ℝ) : ℝ := arctan v / 8

/-- The squashed line is continuous. -/
theorem continuous_squash : Continuous squash := continuous_arctan.div_const _

/-- Squashing is injective. -/
theorem squash_injective : Injective squash := fun _ _ h =>
  arctan_injective (by simpa [squash] using h)

/-- Squashing fixes zero. -/
@[simp] theorem squash_zero : squash 0 = 0 := by simp [squash]

/-- Squashing commutes with a change of sign. -/
theorem squash_neg (v : ℝ) : squash (-v) = -squash v := by simp [squash, arctan_neg, neg_div]

/-- Squashed values lie within a quarter of zero. -/
theorem abs_squash_lt (v : ℝ) : |squash v| < 1 / 4 := by
  rw [squash, abs_lt]
  constructor <;> linarith [neg_pi_div_two_lt_arctan v, arctan_lt_pi_div_two v, pi_le_four]

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  (c : Canon.LayerCollar F) (b : Canon.SignedBand F)

/-- The core of a band as a loop of class `C¹`. -/
def coreLoop : SmoothLoop F where
  toFun t := b.band (t, 0)
  contMDiff := (b.isAnnularBand.contMDiff.comp
    (contDiff_id.prodMk contDiff_const).contMDiff).of_le (by simp)
  periodic t := b.isAnnularBand.periodic t 0

/-- The points of the core. -/
def coreSet : Set F := range (coreLoop b).toFun

/-- A point of the band lies on the core exactly at height zero. -/
theorem band_mem_coreSet_iff {x s : ℝ} : b.band (x, s) ∈ coreSet b ↔ s = 0 := by
  refine ⟨fun ⟨t, e⟩ => (b.isAnnularBand.injective_mod _ _ e).1.symm, fun h => ⟨x, by rw [h]; rfl⟩⟩

/-- The core at level zero misses a point of the collar off the core or at another level. -/
theorem toFun_notMem_core {p : F} {u : ℝ} (h : p ∉ coreSet b ∨ u ≠ 0) :
    c.toFun (p, u) ∈ (range (levelLoop c (coreLoop b) 0))ᶜ := by
  rintro ⟨t, e⟩
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (c.injective e)
  rcases h with h | h
  · exact h ⟨t, e₁⟩
  · exact h e₂.symm

/-- The solid angle of the core at level zero. -/
def coreAngle : C(↥(range (levelLoop c (coreLoop b) 0))ᶜ, AddCircle (1 : ℝ)) :=
  angleMap (contDiff_levelLoop c (coreLoop b) 0) (periodic_levelLoop c (coreLoop b) 0)

/-- The vertical path through a point off the core, in the solid angle of the core. -/
def verticalAngle (p : ↥(coreSet b)ᶜ) (τ : ℝ) : AddCircle (1 : ℝ) :=
  coreAngle c b ⟨c.toFun (p.1, squash (2 * τ - 1)), toFun_notMem_core c b (.inl p.2)⟩

/-- The vertical paths form a continuous family. -/
theorem continuous_verticalAngle : Continuous (uncurry (verticalAngle c b)) :=
  (coreAngle c b).continuous.comp ((c.isLocalDiffeomorph.contMDiff.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_squash.comp (by fun_prop)))).subtype_mk _)

/-- The solid angle of the core in the punctured plane across it at time zero. -/
def meridianPlane : C(↥({0}ᶜ : Set (ℝ × ℝ)), AddCircle (1 : ℝ)) :=
  (coreAngle c b).comp
    ⟨fun q => ⟨c.toFun (b.band (0, squash q.1.1), squash q.1.2), toFun_notMem_core c b (by
      rw [band_mem_coreSet_iff]
      refine not_and_or.1 fun h => q.2 ?_
      exact Prod.ext (squash_injective (h.1.trans squash_zero.symm))
        (squash_injective (h.2.trans squash_zero.symm)))⟩,
      (c.isLocalDiffeomorph.contMDiff.continuous.comp
        ((b.isAnnularBand.contMDiff.continuous.comp (continuous_const.prodMk
          (continuous_squash.comp (continuous_fst.comp continuous_subtype_val)))).prodMk
            (continuous_squash.comp (continuous_snd.comp continuous_subtype_val)))).subtype_mk _⟩

/-- Polar coordinates in the punctured plane, the radius by its logarithm. -/
def polarPoint (p : ℝ × ℝ) : ↥({0}ᶜ : Set (ℝ × ℝ)) :=
  ⟨(exp p.2 * cos (2 * π * p.1), exp p.2 * sin (2 * π * p.1)), fun h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (mem_singleton_iff.1 h)
    simp [(exp_pos p.2).ne'] at h₁ h₂
    simpa [h₁, h₂] using sin_sq_add_cos_sq (2 * π * p.1)⟩

/-- Polar coordinates are continuous. -/
theorem continuous_polarPoint : Continuous polarPoint :=
  Continuous.subtype_mk (by fun_prop) _

/-- Polar coordinates have period one. -/
theorem polarPoint_add_one (φ v : ℝ) : polarPoint (φ + 1, v) = polarPoint (φ, v) := by
  refine Subtype.ext ?_
  simp [polarPoint, mul_add, cos_add_two_pi, sin_add_two_pi]

variable [IsManifold (𝓡 2) ∞ F]

omit [IsManifold (𝓡 2) ∞ F] in
/-- The chart round the core at time zero, the second axis in the sense `σ`. -/
theorem exists_coreChart {σ : ℤˣ}
    (hσ : ∀ p, 0 < ((σ : ℤ) : ℝ) * Canon.GaussIntegral.triple
      (fderiv ℝ (c.thickBand b 0) p ((1, 0), 0)) (fderiv ℝ (c.thickBand b 0) p ((0, 1), 0))
      (fderiv ℝ (c.thickBand b 0) p ((0, 0), 1))) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      (∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ φ x) ∧ Injective φ ∧
      Canon.IsOrientationPreserving (Canon.standardOrientation 3) (Canon.standardOrientation 3) φ ∧
      ∀ p, φ p = c.toFun (b.band (squash (p 2), squash (p 0)), squash (((σ : ℤ) : ℝ) * p 1)) := by
  set s : ℝ := ((σ : ℤ) : ℝ)
  have hs2 : s * s = 1 := by rcases Int.units_eq_one_or σ with h | h <;> simp [s, h]
  let A : EuclideanSpace ℝ (Fin 3) → (ℝ × ℝ) × ℝ :=
    fun p => ((squash (p 2), squash (p 0)), squash (s * p 1))
  let φ := fun p => c.thickBand b 0 (A p)
  have hφ : ContDiff ℝ ∞ φ := (c.contDiff_thickBand b 0).comp
    ((((contDiff_arctan.div_const _).comp (contDiff_piLp_apply 2)).prodMk
      ((contDiff_arctan.div_const _).comp (contDiff_piLp_apply 2))).prodMk
        ((contDiff_arctan.div_const _).comp (contDiff_const.mul (contDiff_piLp_apply 2))))
  let d : ℝ → ℝ := fun v => 1 / (1 + v ^ 2) / 8
  have hd : ∀ v, 0 < d v := fun v => by positivity
  have hder : ∀ p v, fderiv ℝ φ p v = fderiv ℝ (c.thickBand b 0) (A p)
      ((d (p 2) * v 2, d (p 0) * v 0), d (s * p 1) * (s * v 1)) := by
    intro p v
    have hpr : ∀ i : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) p := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt
    have hsq : ∀ v, HasDerivAt squash (d v) v := fun v => (hasDerivAt_arctan v).div_const 8
    have hA := (((hsq _).comp_hasFDerivAt p (hpr 2)).prodMk
      ((hsq _).comp_hasFDerivAt p (hpr 0))).prodMk
        ((hsq _).comp_hasFDerivAt p ((hpr 1).const_mul s))
    have hB : HasFDerivAt (c.thickBand b 0) (fderiv ℝ (c.thickBand b 0) (A p)) (A p) :=
      ((c.contDiff_thickBand b 0).differentiable (by simp) (A p)).hasFDerivAt
    have hC : HasFDerivAt φ _ p := hB.comp p hA
    rw [hC.fderiv]
    simp
  have hdet : ∀ p, 0 < LinearMap.det (fderiv ℝ φ p).toLinearMap := by
    intro p
    have h := Canon.triple_map (fderiv ℝ φ p) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    set L := fderiv ℝ (c.thickBand b 0) (A p)
    have h0 : fderiv ℝ φ p (EuclideanSpace.single (0 : Fin 3) 1) = d (p 0) • L ((0, 1), 0) := by
      rw [hder, ← map_smul]; simp [L, Prod.smul_mk]
    have h1 : fderiv ℝ φ p (EuclideanSpace.single (1 : Fin 3) 1) =
        (d (s * p 1) * s) • L ((0, 0), 1) := by
      rw [hder, ← map_smul]; simp [L, Prod.smul_mk]
    have h2 : fderiv ℝ φ p (EuclideanSpace.single (2 : Fin 3) 1) = d (p 2) • L ((1, 0), 0) := by
      rw [hder, ← map_smul]; simp [L, Prod.smul_mk]
    rw [h0, h1, h2] at h
    simp [Canon.GaussIntegral.triple_def, ContinuousLinearMap.det] at h
    have hpos := mul_pos (mul_pos (mul_pos (hd (p 0)) (hd (s * p 1))) (hd (p 2))) (hσ (A p))
    simp [Canon.GaussIntegral.triple_def] at hpos
    nlinarith [h, hpos]
  refine ⟨φ, fun x => ?_, ?_, fun x => ?_, fun p => ?_⟩
  · refine Canon.isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ hφ.contMDiff.contMDiffOn
      (mem_univ x) ?_
    rw [mfderiv_eq_fderiv]
    exact (LinearEquiv.ofIsUnitDet (v := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
      (v' := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis) (f := (fderiv ℝ φ x).toLinearMap)
      (by rw [LinearMap.det_toMatrix]; exact (hdet x).ne'.isUnit)).bijective
  · intro p q e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (c.injective e)
    obtain ⟨e₃, m, e₄⟩ := b.isAnnularBand.injective_mod _ _ e₁
    simp only [A] at e₂ e₃ e₄
    have hm : m = 0 := by
      have h1 := abs_squash_lt (p 2)
      have h2 := abs_squash_lt (q 2)
      rw [abs_lt] at h1 h2
      have h3 : (-1 : ℝ) < m ∧ (m : ℝ) < 1 := ⟨by linarith, by linarith⟩
      have : -1 < m ∧ m < 1 := ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩
      omega
    rw [hm, Int.cast_zero, add_zero] at e₄
    have e₅ := mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hs2)
      (squash_injective (by simpa using e₂))
    ext i
    fin_cases i
    exacts [squash_injective e₃, e₅, (squash_injective e₄).symm]
  · refine (Canon.preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [Canon.differential, mfderiv_eq_fderiv]
    exact hdet x
  · simp [φ, A, Canon.LayerCollar.thickBand, s]

omit [IsManifold (𝓡 2) ∞ F] in
/-- The solid angle of the core turns once, in the sense `σ`, round the core. -/
theorem meridianPlane_lift {σ : ℤˣ}
    (hσ : ∀ p, 0 < ((σ : ℤ) : ℝ) * Canon.GaussIntegral.triple
      (fderiv ℝ (c.thickBand b 0) p ((1, 0), 0)) (fderiv ℝ (c.thickBand b 0) p ((0, 1), 0))
      (fderiv ℝ (c.thickBand b 0) p ((0, 0), 1)))
    {L : ℝ × ℝ → ℝ} (hL : Continuous L)
    (hl : ∀ p, (L p : AddCircle (1 : ℝ)) = meridianPlane c b (polarPoint p)) (φ₀ : ℝ) :
    L (φ₀ + 1, 0) - L (φ₀, 0) = ((σ : ℤ) : ℝ) := by
  obtain ⟨φ, hloc, hinj, hor, hφ⟩ := exists_coreChart c b hσ
  have hφc : ContDiff ℝ ∞ φ := contMDiff_iff_contDiff.1 fun x => (hloc x).contMDiffAt
  set s : ℝ := ((σ : ℤ) : ℝ) with hs
  set α := levelLoop c (coreLoop b) 0
  let circ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => φ !₂[cos (2 * π * t), sin (2 * π * t), 0]
  have hcirc : ∀ t, circ t =
      c.toFun (b.band (0, squash (cos (2 * π * t))), squash (s * sin (2 * π * t))) := fun t => by
    simp [circ, hφ, s]
  have hs0 : s ≠ 0 := by rcases Int.units_eq_one_or σ with h | h <;> simp [s, h]
  have haxis : ∀ z, φ !₂[0, 0, z] = α (squash z) := fun z => by
    rw [hφ]
    simp [α, levelLoop, coreLoop]
  have hoff : ∀ r, r ≠ 0 → ∀ t u,
      φ !₂[r * cos (2 * π * t), r * sin (2 * π * t), 0] ≠ α u := by
    intro r hr t u e
    rw [hφ] at e
    refine toFun_notMem_core c b ?_ ⟨u, e.symm⟩
    by_contra hc
    obtain ⟨h₁, h₂⟩ := not_or.1 hc
    rw [not_not, band_mem_coreSet_iff] at h₁
    rw [not_not] at h₂
    have h₁' := squash_injective (h₁.trans squash_zero.symm)
    have h₂' := squash_injective (h₂.trans squash_zero.symm)
    simp [hr, hs0, s] at h₁' h₂'
    simpa [h₁', h₂'] using sin_sq_add_cos_sq (2 * π * t)
  have hd : Canon.AreDisjointLoops circ α := by
    refine ⟨(hφc.of_le (by simp)).comp (contDiff_piLp' 2 fun k => by fin_cases k <;> simp <;>
      fun_prop), contDiff_levelLoop c _ 0, fun t => by simp [circ, mul_add],
      periodic_levelLoop c _ 0, fun t u e => hoff 1 one_ne_zero t u ?_⟩
    simpa using e
  have hlk : Canon.linkingNumber hd = 1 := by
    refine Canon.linkingNumber_chart_circle hloc hinj hor continuous_squash
      (fun z _ => haxis z) ?_ ?_ (fun r hr => hoff r hr.1.ne') hd
    · linarith [abs_lt.1 (abs_squash_lt 1), abs_lt.1 (abs_squash_lt (-1))]
    · intro t ht e
      rw [show φ 0 = α 0 by rw [hφ]; simp [α, levelLoop, coreLoop]] at e
      obtain ⟨-, m, hm⟩ := b.isAnnularBand.injective_mod _ _ (congrArg Prod.fst (c.injective e))
      have h1 : 0 < squash 1 := div_pos (arctan_pos.2 one_pos) (by norm_num)
      have h2 : squash (-1) = -squash 1 := squash_neg 1
      simp only at hm
      have h3 : (0 : ℝ) < -(m : ℝ) ∧ -(m : ℝ) < 1 := by
        constructor <;> linarith [ht.1, ht.2]
      have : 0 < -m ∧ -m < 1 := ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩
      omega
  -- the circle in polar coordinates
  let ℓ : ℝ → ↥(range α)ᶜ := fun t => ⟨circ t, fun ⟨u, e⟩ => hd.apply_ne t u e.symm⟩
  have hℓ : IsLoop ℓ := ⟨hd.contDiff_left.continuous.subtype_mk _,
    fun t => Subtype.ext (hd.periodic_left t)⟩
  have hw := winding_angleMap hd.symm hℓ fun t => rfl
  rw [Canon.loopLinking_eq_linkingNumber hd.symm, Canon.linkingNumber_comm hd, hlk] at hw
  have hlift : ∀ t, (L (s * t, 0) : AddCircle (1 : ℝ)) =
      angleMap hd.symm.contDiff_left hd.symm.periodic_left (ℓ t) := fun t => by
    rw [hl]
    show coreAngle c b _ = coreAngle c b _
    refine congrArg (coreAngle c b) (Subtype.ext ?_)
    show _ = circ t
    rw [hcirc]
    rcases Int.units_eq_one_or σ with h | h <;> simp [polarPoint, s, h, mul_assoc]
  have hθ := cast_winding_eq_of_lift hℓ (θ := fun t => L (s * t, 0)) (by fun_prop) hlift
  rw [hw] at hθ
  have hconst := Canon.lift_sub_eq (θ := fun p : ℝ × ℝ => L (p.1 + 1, p.2)) (η := L) (by fun_prop)
    hL (fun p => by rw [hl, hl, polarPoint_add_one]) (φ₀, 0)
  rcases Int.units_eq_one_or σ with h | h
  · have h' := hconst (0, 0)
    simp [s, h] at hθ h' ⊢
    linarith
  · have h' := hconst (-1, 0)
    simp [s, h] at hθ h' ⊢
    linarith

variable {c b}

omit [IsManifold (𝓡 2) ∞ F] in
/-- The squashed unit is positive. -/
theorem squash_one_pos : 0 < squash 1 := div_pos (arctan_pos.2 one_pos) (by norm_num)

variable (c b)

/-- The solid angle of the core on the level just below it less that just above it. -/
def coreJump : C(F, AddCircle (1 : ℝ)) :=
  levelAngle c (coreLoop b) (z := 0) (w := -squash 1) (neg_lt_zero.2 squash_one_pos).ne' +
    -levelAngle c (coreLoop b) (z := 0) (w := squash 1) squash_one_pos.ne

open Classical in
/-- Off the core, minus the turn of the solid angle up the vertical segment; zero on the core. -/
def coreTurn (p : F) : ℝ :=
  if h : p ∈ (coreSet b)ᶜ then -Canon.pathTurn (verticalAngle c b ⟨p, h⟩) else 0

omit [IsManifold (𝓡 2) ∞ F] in
/-- The value of the turn off the core. -/
theorem coreTurn_of_notMem {p : F} (hp : p ∈ (coreSet b)ᶜ) :
    coreTurn c b p = -Canon.pathTurn (verticalAngle c b ⟨p, hp⟩) :=
  dif_pos hp

omit [IsManifold (𝓡 2) ∞ F] in
/-- On its own vertical paths a point has the solid angle of the core. -/
theorem verticalAngle_apply (p : ↥(coreSet b)ᶜ) (τ : ℝ)
    (h : c.toFun (p.1, squash (2 * τ - 1)) ∈ (range (levelLoop c (coreLoop b) 0))ᶜ) :
    verticalAngle c b p τ = coreAngle c b ⟨_, h⟩ := rfl

omit [IsManifold (𝓡 2) ∞ F] in
/-- Another level in the solid angle of the core. -/
theorem levelAngle_coreLoop_apply (p : F) {w : ℝ} (h : (0 : ℝ) ≠ w) :
    levelAngle c (coreLoop b) h p =
      coreAngle c b ⟨c.toFun (p, w), toFun_notMem_core c b (.inr h.symm)⟩ := rfl

omit [IsManifold (𝓡 2) ∞ F] in
/-- Off the core the turn is continuous. -/
theorem continuousOn_coreTurn : ContinuousOn (coreTurn c b) (coreSet b)ᶜ := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  convert (continuous_pathTurn_family (continuous_verticalAngle c b)).neg using 1
  exact funext fun p => dif_pos p.2

omit [IsManifold (𝓡 2) ∞ F] in
/-- Off the core the turn lifts the difference of the two levels. -/
theorem coe_coreTurn {p : F} (hp : p ∉ coreSet b) :
    (coreTurn c b p : AddCircle (1 : ℝ)) = coreJump c b p := by
  have e0 : squash (2 * 0 - 1) = -squash 1 := by norm_num [squash_neg]
  have e1 : squash (2 * 1 - 1) = squash 1 := by norm_num
  have hc : Continuous (verticalAngle c b ⟨p, hp⟩) :=
    (continuous_verticalAngle c b).uncurry_left _
  rw [coreTurn_of_notMem c b hp, AddCircle.coe_neg, Canon.coe_pathTurn hc, neg_sub,
    sub_eq_add_neg, verticalAngle_apply c b _ _ (toFun_notMem_core c b (.inl hp)),
    verticalAngle_apply c b _ _ (toFun_notMem_core c b (.inl hp))]
  simp only [coreJump, ContinuousMap.add_apply, ContinuousMap.neg_apply,
    levelAngle_coreLoop_apply, e0, e1]

omit [IsManifold (𝓡 2) ∞ F] in
/-- Off height zero a point of the band is off the core. -/
theorem band_notMem_coreSet {x t : ℝ} (h : t ≠ 0) : b.band (x, t) ∉ coreSet b :=
  fun hc => h ((band_mem_coreSet_iff b).1 hc)

omit [IsManifold (𝓡 2) ∞ F] in
/-- In polar coordinates the vertical segment at signed distance `σ' δ` from the core. -/
theorem coreTurn_band {L : ℝ × ℝ → ℝ} (hL : Continuous L)
    (hLl : ∀ p, (L p : AddCircle (1 : ℝ)) = meridianPlane c b (polarPoint p))
    {δ : ℝ} (hδ : 0 < δ) {σ' : ℝ} (hσ' : σ' = 1 ∨ σ' = -1) :
    -coreTurn c b (b.band (0, squash (σ' * δ))) =
      L ((1 - σ') / 4 + σ' * (1 / 4 - arctan δ / (2 * π)), log √(δ ^ 2 + 1)) -
        L ((1 - σ') / 4 - σ' * (1 / 4 - arctan δ / (2 * π)), log √(δ ^ 2 + 1)) := by
  have hne : squash (σ' * δ) ≠ 0 := fun e => by
    have h := squash_injective (e.trans squash_zero.symm)
    rcases hσ' with rfl | rfl <;> linarith
  have hp : b.band (0, squash (σ' * δ)) ∈ (coreSet b)ᶜ := band_notMem_coreSet b hne
  let y : ℝ → ℝ := fun τ => 2 * τ - 1
  have hvτ : Continuous fun τ => log √(δ ^ 2 + y τ ^ 2) :=
    (by fun_prop : Continuous fun τ => √(δ ^ 2 + y τ ^ 2)).log fun τ => by positivity
  have hθ : Continuous fun τ => L ((1 - σ') / 4 + σ' * (arctan (y τ / δ) / (2 * π)),
      log √(δ ^ 2 + y τ ^ 2)) :=
    hL.comp ((by fun_prop : Continuous fun τ =>
      (1 - σ') / 4 + σ' * (arctan (y τ / δ) / (2 * π))).prodMk hvτ)
  have hc : Continuous (verticalAngle c b ⟨_, hp⟩) :=
    (continuous_verticalAngle c b).uncurry_left _
  rw [coreTurn_of_notMem c b hp, neg_neg, Canon.pathTurn_eq hc hθ.continuousOn fun τ _ => ?_]
  · have h1 : arctan (1 / δ) / (2 * π) = 1 / 4 - arctan δ / (2 * π) := by
      rw [one_div δ, Real.arctan_inv_of_pos hδ]
      field_simp
      ring
    have h2 : arctan (-1 / δ) / (2 * π) = -(1 / 4 - arctan δ / (2 * π)) := by
      rw [neg_div, arctan_neg, neg_div, h1]
    simp only [y, show (2 : ℝ) * 1 - 1 = 1 by norm_num, show (2 : ℝ) * 0 - 1 = -1 by norm_num,
      h1, h2, one_pow, neg_one_sq, mul_neg, ← sub_eq_add_neg]
  · have hr : √(δ ^ 2 + y τ ^ 2) = δ * √(1 + (y τ / δ) ^ 2) := by
      conv_rhs => rw [← Real.sqrt_sq hδ.le, ← Real.sqrt_mul (sq_nonneg δ)]
      rw [Real.sqrt_sq hδ.le]
      congr 1
      field_simp
    have hang : 2 * π * ((1 - σ') / 4 + σ' * (arctan (y τ / δ) / (2 * π))) =
        (1 - σ') * (π / 2) + σ' * arctan (y τ / δ) := by field_simp; ring
    have hpt : (polarPoint ((1 - σ') / 4 + σ' * (arctan (y τ / δ) / (2 * π)),
        log √(δ ^ 2 + y τ ^ 2))).1 = (σ' * δ, y τ) := by
      simp only [polarPoint, hang]
      rw [exp_log (by positivity)]
      have hne : √(1 + (y τ / δ) ^ 2) ≠ 0 := by positivity
      rcases hσ' with rfl | rfl
      · simp only [sub_self, zero_mul, zero_add, one_mul, cos_arctan, sin_arctan, hr]
        refine Prod.ext ?_ ?_ <;> dsimp only <;> field_simp
      · rw [show (1 - (-1 : ℝ)) * (π / 2) + -1 * arctan (y τ / δ) =
          π - arctan (y τ / δ) by ring, cos_pi_sub, sin_pi_sub, cos_arctan, sin_arctan, hr]
        refine Prod.ext ?_ ?_ <;> dsimp only <;> field_simp
    rw [hLl, meridianPlane, ContinuousMap.comp_apply,
      verticalAngle_apply c b ⟨_, hp⟩ τ (toFun_notMem_core c b (.inl hp))]
    refine congrArg (coreAngle c b) (Subtype.ext ?_)
    simp only [ContinuousMap.coe_mk, hpt, y]

omit [IsManifold (𝓡 2) ∞ F] in
/-- A lift over the band differs from the turn by one constant above the core and one below. -/
theorem exists_bandLift :
    ∃ (Q : ℝ × ℝ → ℝ) (nU nD : ℝ), Continuous Q ∧
      (∀ p, (Q p : AddCircle (1 : ℝ)) = coreJump c b (b.band p)) ∧
      (∀ x, ∀ t > 0, Q (x, t) = coreTurn c b (b.band (x, t)) + nU) ∧
      (∀ x, ∀ t < 0, Q (x, t) = coreTurn c b (b.band (x, t)) + nD) ∧
      (nD : AddCircle (1 : ℝ)) = 0 := by
  obtain ⟨Q, hQ, hQl⟩ := Canon.exists_addCircle_lift
    ((coreJump c b).continuous.comp b.isAnnularBand.contMDiff.continuous)
  have hsub : ∀ (S : Set ℝ), Convex ℝ S → (0 : ℝ) ∉ S → ∀ y u, u ∈ S → ∀ x, ∀ t ∈ S,
      Q (x, t) = coreTurn c b (b.band (x, t)) + (Q (y, u) - coreTurn c b (b.band (y, u))) := by
    intro S hS h0 y u hu x t ht
    have : PreconnectedSpace ↥((univ : Set ℝ) ×ˢ S) := isPreconnected_iff_preconnectedSpace.1
      (isPreconnected_univ.prod hS.isPreconnected)
    have := Canon.lift_sub_eq (X := ↥((univ : Set ℝ) ×ˢ S))
      (θ := fun p => Q p.1) (η := fun p => coreTurn c b (b.band p.1))
      (hQ.comp continuous_subtype_val)
      ((continuousOn_coreTurn c b).comp_continuous
        (b.isAnnularBand.contMDiff.continuous.comp continuous_subtype_val)
        fun p => band_notMem_coreSet b fun e => h0 (e ▸ p.2.2))
      (fun p => by
        rw [coe_coreTurn c b (band_notMem_coreSet b fun e => h0 (e ▸ p.2.2))]
        exact hQl p.1)
      ⟨(x, t), mem_univ _, ht⟩ ⟨(y, u), mem_univ _, hu⟩
    linarith
  refine ⟨Q, _, _, hQ, hQl,
    fun x t ht => hsub (Ioi 0) (convex_Ioi 0) self_notMem_Ioi 0 1 (mem_Ioi.2 one_pos) x t ht,
    fun x t ht => hsub (Iio 0) (convex_Iio 0) self_notMem_Iio 0 (-1)
      (mem_Iio.2 (neg_lt_zero.2 one_pos)) x t ht, ?_⟩
  rw [AddCircle.coe_sub, hQl, coe_coreTurn c b (band_notMem_coreSet b (by norm_num))]
  exact sub_self _

omit [IsManifold (𝓡 2) ∞ F] in
/-- Across the core the turn jumps by the hand of the collar. -/
theorem jump_eq {σ : ℤˣ}
    (hσ : ∀ p, 0 < ((σ : ℤ) : ℝ) * Canon.GaussIntegral.triple
      (fderiv ℝ (c.thickBand b 0) p ((1, 0), 0)) (fderiv ℝ (c.thickBand b 0) p ((0, 1), 0))
      (fderiv ℝ (c.thickBand b 0) p ((0, 0), 1)))
    {Q : ℝ × ℝ → ℝ} {nU nD : ℝ} (hQ : Continuous Q)
    (hU : ∀ x, ∀ t > 0, Q (x, t) = coreTurn c b (b.band (x, t)) + nU)
    (hD : ∀ x, ∀ t < 0, Q (x, t) = coreTurn c b (b.band (x, t)) + nD) :
    nU - nD = ((σ : ℤ) : ℝ) := by
  obtain ⟨L, hL, hLl⟩ :=
    Canon.exists_addCircle_lift ((meridianPlane c b).continuous.comp continuous_polarPoint)
  let A : ℝ → ℝ := fun δ => arctan δ / (2 * π)
  let v : ℝ → ℝ := fun δ => log √(δ ^ 2 + 1)
  have hvc : Continuous v := (by fun_prop : Continuous fun δ : ℝ => √(δ ^ 2 + 1)).log fun δ => by
    positivity
  have hAc : Continuous A := continuous_arctan.div_const _
  let J : ℝ → ℝ := fun δ => Q (0, squash δ) - Q (0, squash (-δ)) +
    (L (1 / 4 - A δ, v δ) - L (-(1 / 4 - A δ), v δ)) -
      (L (1 / 4 + A δ, v δ) - L (3 / 4 - A δ, v δ))
  have hJ : Continuous J := by
    have := continuous_squash
    fun_prop
  have hjump : ∀ δ > 0, J δ = nU - nD := by
    intro δ hδ
    have hp : 0 < squash δ := div_pos (arctan_pos.2 hδ) (by norm_num)
    have hn : squash (-δ) < 0 := by rw [squash_neg]; linarith
    have e1 := hU 0 _ hp
    have e2 := hD 0 _ hn
    have f1 := coreTurn_band c b hL hLl hδ (σ' := 1) (.inl rfl)
    have f2 := coreTurn_band c b hL hLl hδ (σ' := -1) (.inr rfl)
    rw [one_mul, one_mul, show ((1 : ℝ) - 1) / 4 = 0 by norm_num, zero_add, zero_sub] at f1
    rw [neg_one_mul, show ((1 : ℝ) - -1) / 4 + -1 * (1 / 4 - arctan δ / (2 * π)) = 1 / 4 + A δ by
      simp only [A]; ring, show ((1 : ℝ) - -1) / 4 - -1 * (1 / 4 - arctan δ / (2 * π)) =
      3 / 4 - A δ by simp only [A]; ring] at f2
    simp only [J, A, v] at *
    linarith
  have h0 : J 0 = nU - nD := by
    have hcl : IsClosed {δ | J δ = nU - nD} := isClosed_eq hJ continuous_const
    have : closure (Ioi (0 : ℝ)) ⊆ {δ | J δ = nU - nD} := hcl.closure_subset_iff.2 hjump
    rw [closure_Ioi] at this
    exact this (mem_Ici.2 le_rfl)
  rw [← h0]
  have h := meridianPlane_lift c b hσ hL hLl (-(1 / 4))
  norm_num [J, A, v] at h ⊢
  linarith

variable [T2Space F]

omit [IsManifold (𝓡 2) ∞ F] in
/-- Across a band the skew part of the pairing counts crossings with the hand of the collar. -/
theorem levelPairing_sub_levelPairing {σ : ℤˣ}
    (hσ : ∀ p, 0 < ((σ : ℤ) : ℝ) * Canon.GaussIntegral.triple
      (fderiv ℝ (c.thickBand b 0) p ((1, 0), 0)) (fderiv ℝ (c.thickBand b 0) p ((0, 1), 0))
      (fderiv ℝ (c.thickBand b 0) p ((0, 0), 1)))
    (γ : SmoothLoop F) :
    levelPairing c γ.latticeClass (coreLoop b).latticeClass -
        levelPairing c (coreLoop b).latticeClass γ.latticeClass =
      (σ : ℤ) * winding (bandTurn b) γ.toFun := by
  have hb := b.isAnnularBand
  obtain ⟨Q, nU, nD, hQ, hQl, hU, hD, hnD⟩ := exists_bandLift c b
  have hk := jump_eq c b hσ hQ hU hD
  have hQper : ∀ x t, ∀ k : ℤ, Q (x + k, t) = Q (x, t) := by
    intro x t k
    have hk' := Canon.lift_sub_eq (θ := fun p : ℝ × ℝ => Q (p.1 + k, p.2)) (η := Q) (by fun_prop)
      hQ (fun p => by rw [hQl, hQl]; exact congrArg _ (hb.apply_add_int p.1 p.2 k)) (x, t) (0, 1)
    have h1 := hU (0 + k) 1 one_pos
    rw [show b.band (0 + (k : ℝ), 1) = b.band (0, 1) from hb.apply_add_int 0 1 k,
      ← hU 0 1 one_pos] at h1
    linarith
  let g : ℝ × ℝ → ℝ := fun p => Q p - nD - ((σ : ℤ) : ℝ) * Canon.Band.step p.2
  have hgp : ∀ x t, ∀ k : ℤ, g (x + k, t) = g (x, t) := fun x t k => by simp only [g, hQper]
  have hR : Continuous (extend b.band g (coreTurn c b)) := by
    refine continuous_bandExtend b (a := 1 / 2)
      (by have := Canon.Band.contDiff_step.continuous; fun_prop) hgp
      ((continuousOn_coreTurn c b).mono (compl_subset_compl.2 ?_)) fun p hp => ?_
    · rintro _ ⟨t, rfl⟩
      exact ⟨(t, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩
    · obtain ⟨x, t⟩ := p
      rcases lt_or_ge t (-(1 / 2)) with ht | ht
      · have := hD x t (by linarith)
        simp only [g, Canon.Band.step,
          Real.smoothTransition.zero_of_nonpos (by linarith : t + 1 / 2 ≤ 0)]
        linarith
      · have ht' : 1 / 2 < t := not_le.1 fun h => hp ⟨ht, h⟩
        have := hU x t (by linarith)
        simp only [g, Canon.Band.step,
          Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t + 1 / 2)]
        linarith
  have hl : ∀ x, (((extend b.band g (coreTurn c b) : F → ℝ) x : ℝ) : AddCircle (1 : ℝ)) =
      (coreJump c b + -((σ : ℤ) • bandTurn b)) x := by
    intro x
    rw [ContinuousMap.add_apply, ContinuousMap.neg_apply, ContinuousMap.smul_apply,
      ← sub_eq_add_neg]
    by_cases hx : x ∈ range b.band
    · obtain ⟨p, rfl⟩ := hx
      rw [(hb.factorsThrough hgp).extend_apply, bandTurn_band, ← AddCircle.coe_zsmul,
        zsmul_eq_mul]
      simp only [g, AddCircle.coe_sub, hnD, hQl, sub_zero]
    · rw [extend_apply' _ _ _ hx, bandTurn_of_notMem b hx,
        coe_coreTurn c b fun ⟨t, e⟩ => hx ⟨(t, 0), e⟩, smul_zero, sub_zero]
  have e := winding_eq_zero_of_lift γ.isLoop _ hR hl
  rw [← loopClass_apply γ.isLoop, map_add, map_neg, map_zsmul, coreJump, map_add, map_neg,
    smul_eq_mul] at e
  simp only [loopClass_apply, winding_levelAngle] at e
  have hneg : -squash 1 < 0 := neg_lt_zero.2 squash_one_pos
  rw [levelPairing_class c γ (coreLoop b) hneg,
    levelPairing_class c (coreLoop b) γ squash_one_pos,
    ← (areDisjointLoops_levelLoop c (coreLoop b) γ hneg.ne').loopLinking_comm.symm]
  linarith

end StableMappingClass
