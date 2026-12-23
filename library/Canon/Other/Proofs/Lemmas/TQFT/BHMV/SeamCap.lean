import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ChordMove
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscCap

/-!
# The plane of a slide

A thickened plane through a parallel copy of a meridian disc carries an annulus of the plane onto
an annulus of a band at one height of the collar. The chord `x = -2` of the plane lies there over
a curve of the band, and reading the plane backwards gives coordinates on the annulus of the band.

## Main definitions

* `Canon.IsSlideCap`: the properties of such a thickened plane;
* `Canon.SeamSlide.chordPoint`: the curve of the band over the chord;
* `Canon.SeamSlide.capCoord`: the coordinates.

## Main results

* `Canon.DiscPlane.exists_isSlideCap`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology Real

namespace Canon

open Skein.LineKink (Space)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {oP : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval)}
  {oU : ManifoldOrientation (𝓡 3) U} {c : F × openUnitInterval → U}

/-- A positively thickened plane whose annulus `1 < r < 4` is, with the vertical segments, an
annulus of the band at the height `h` and which reaches into the collar at the heights from `h`
on only over the band and below `h + η`. -/
structure IsSlideCap (oU : ManifoldOrientation (𝓡 3) U) (c : F × openUnitInterval → U)
    (e : ℝ × ℝ → F) (h : openUnitInterval) (η sg ρ : ℝ) (τ : ℝ → openUnitInterval)
    (Ψ : Space → U) : Prop where
  sign : sg = 1 ∨ sg = -1
  pos : 0 < ρ
  lt_one : 4 * ρ < 1
  contMDiff : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ τ
  deriv_pos : ∀ z, 0 < deriv (fun u => (τ u : ℝ)) z
  apply_zero : τ 0 = h
  isPositiveEmbedding : Skein.IsPositiveEmbedding oU Ψ
  apply_annulus : ∀ r t z, 1 < r → r < 4 → |z| < 1 →
    Ψ !₂[r * Real.cos (2 * π * t), r * Real.sin (2 * π * t), z] =
      c (e (sg * t, ρ * r), τ z)
  mem_band : ∀ (p : Space) (x : F) (k : openUnitInterval), p 0 ^ 2 + p 1 ^ 2 < 16 → |p 2| < 1 →
    h ≤ k → Ψ p = c (x, k) → ∃ t r, 0 ≤ r ∧ r ^ 2 = p 0 ^ 2 + p 1 ^ 2 ∧ x = e (t, ρ * r)
  disjoint : Disjoint (Ψ '' {p | p 0 ^ 2 + p 1 ^ 2 < 16 ∧ |p 2| < 1})
    (c '' (univ ×ˢ {k : openUnitInterval | (h : ℝ) + η ≤ k}))

/-- A band round the curve of a meridian disc has a cap at every height above the disc. -/
theorem DiscPlane.exists_isSlideCap [CompactSpace F] {hc : IsBoundaryCollar oP oU c}
    {γ : SimpleClosedCurve I F} {d : openUnitDisc → U} (D : DiscPlane hc γ d) {e : ℝ × ℝ → F}
    (he : IsAnnularBand I e) (hcore : ∀ t, e (t, 0) = γ t) {h : openUnitInterval}
    (hh : D.height 0 < h) {η : ℝ} (hη : 0 < η) :
    ∃ sg ρ τ Ψ, IsSlideCap oU c e h η sg ρ τ Ψ := by
  obtain ⟨sg, ρ, τ, Ψ, h1, h2, h3, h4, h5, -, h6, h7, h8, h9, h10⟩ :=
    D.exists_discCap he hcore hh hη
  exact ⟨sg, ρ, τ, Ψ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

namespace SeamSlide

variable (e : ℝ × ℝ → F) (ρ : ℝ)

/-- The point of the band over the point of the chord with slope `Y`. -/
def chordPoint (Y : ℝ) : F := e (1 / 2 + Real.arctan Y / (2 * π), 2 * ρ * √(1 + Y ^ 2))

variable {e ρ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A point of the band on the chord. -/
lemma chordPoint_eq {t r Y : ℝ} (he : IsAnnularBand I e) {m : ℤ}
    (ht : t = 1 / 2 + Real.arctan Y / (2 * π) + m) (hr : r = 2 * √(1 + Y ^ 2)) :
    e (t, ρ * r) = chordPoint e ρ Y := by
  rw [ht, he.apply_add_int, hr, chordPoint, ← mul_assoc, mul_comm ρ 2]

/-- The open set of space over the part of the annulus in which the chord moves. -/
def capZone : Set Space :=
  {p | 1 < p 0 ^ 2 + p 1 ^ 2 ∧ p 0 ^ 2 + p 1 ^ 2 < (18 / 5) ^ 2 ∧ |p 2| < 1}

lemma isOpen_capZone : IsOpen capZone := by
  have h : Continuous fun p : Space => p 0 ^ 2 + p 1 ^ 2 := by fun_prop
  exact (isOpen_lt continuous_const h).inter ((isOpen_lt h continuous_const).inter
    (isOpen_lt (continuous_abs.comp (by fun_prop : Continuous fun p : Space => p 2))
      continuous_const))

/-- The coordinates of a thickened plane read on the surface at the height `h`. -/
def capCoord (c : F × openUnitInterval → U) (Ψ : Space → U) (h : openUnitInterval) (y : F) :
    ℝ × ℝ :=
  (invFun Ψ (c (y, h)) 0, invFun Ψ (c (y, h)) 1)

end SeamSlide

open SeamSlide

namespace IsSlideCap

variable {e : ℝ × ℝ → F} {h : openUnitInterval} {η sg ρ : ℝ} {τ : ℝ → openUnitInterval}
  {Ψ : Space → U} (hS : IsSlideCap oU c e h η sg ρ τ Ψ)

include hS

omit [FiniteDimensional ℝ E] [TopologicalSpace F] in
lemma sign_mul_self : sg * sg = 1 := by rcases hS.sign with rfl | rfl <;> norm_num

omit [FiniteDimensional ℝ E] [TopologicalSpace F] in
lemma abs_sign : |sg| = 1 := by rcases hS.sign with rfl | rfl <;> simp

omit [FiniteDimensional ℝ E] [TopologicalSpace F] in
lemma injective_height : Injective τ := fun _ _ huv =>
  (strictMono_of_deriv_pos hS.deriv_pos).injective (congrArg Subtype.val huv)

omit [FiniteDimensional ℝ E] [TopologicalSpace F] in
/-- The points of the annulus in polar coordinates. -/
lemma exists_polar {a b : ℝ} (h1 : 1 < a ^ 2 + b ^ 2) (h2 : a ^ 2 + b ^ 2 < 4 ^ 2) :
    ∃ r t, 1 < r ∧ r < 4 ∧ a = r * Real.cos (2 * π * t) ∧ b = r * Real.sin (2 * π * t) ∧
      r ^ 2 = a ^ 2 + b ^ 2 ∧ ∀ z, |z| < 1 → Ψ !₂[a, b, z] = c (e (sg * t, ρ * r), τ z) := by
  obtain ⟨r, t, hr, hr2, rfl, rfl⟩ := SeamSlide.exists_polar a b
  rw [← hr2] at h1 h2
  have hr1 : 1 < r := by nlinarith
  have hr4 : r < 4 := (abs_lt_of_sq_lt_sq' h2 (by norm_num)).2
  exact ⟨r, t, hr1, hr4, rfl, rfl, hr2, fun z hz => hS.apply_annulus r t z hr1 hr4 hz⟩

omit [FiniteDimensional ℝ E] [TopologicalSpace F] in
/-- The chord of the plane lies over the chord of the band. -/
lemma apply_chord {Y z : ℝ} (hY : 2 * √(1 + Y ^ 2) < 4) (hz : |z| < 1) :
    Ψ !₂[-2, -2 * sg * Y, z] = c (chordPoint e ρ Y, τ z) := by
  have hs : 0 < √(1 + Y ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h1 : 1 ≤ √(1 + Y ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
  have e1 := hS.apply_annulus (2 * √(1 + Y ^ 2)) (sg * (1 / 2 + Real.arctan Y / (2 * π))) z
    (by linarith) hY hz
  have harg : 2 * π * (sg * (1 / 2 + Real.arctan Y / (2 * π))) =
      sg * (Real.arctan Y + π) := by
    field_simp
    ring
  have hcos : Real.cos (sg * (Real.arctan Y + π)) = -(1 / √(1 + Y ^ 2)) := by
    rcases hS.sign with rfl | rfl
    · rw [one_mul, Real.cos_add_pi, Real.cos_arctan]
    · rw [neg_one_mul, Real.cos_neg, Real.cos_add_pi, Real.cos_arctan]
  have hsin : Real.sin (sg * (Real.arctan Y + π)) = -(sg * (Y / √(1 + Y ^ 2))) := by
    rcases hS.sign with rfl | rfl
    · rw [one_mul, one_mul, Real.sin_add_pi, Real.sin_arctan]
    · rw [neg_one_mul, Real.sin_neg, Real.sin_add_pi, Real.sin_arctan]; ring
  rw [harg, hcos, hsin, ← mul_assoc sg, hS.sign_mul_self, one_mul,
    show ρ * (2 * √(1 + Y ^ 2)) = 2 * ρ * √(1 + Y ^ 2) by ring] at e1
  rw [chordPoint, ← e1]
  congr 1
  ext i
  fin_cases i <;> simp <;> field_simp

variable (hc : IsBoundaryCollar oP oU c)

include hc

/-- Over a point of the zone the plane is read in polar coordinates. -/
lemma exists_polar_of_mem {y : F} (hy : c (y, h) ∈ Ψ '' capZone) :
    ∃ r t, 1 < r ∧ r < 18 / 5 ∧ capCoord c Ψ h y =
      (r * Real.cos (2 * π * t), r * Real.sin (2 * π * t)) ∧ y = e (sg * t, ρ * r) ∧
      c (y, h) = Ψ !₂[(capCoord c Ψ h y).1, (capCoord c Ψ h y).2, 0] := by
  obtain ⟨p, ⟨hp1, hp2, hp3⟩, hpy⟩ := hy
  obtain ⟨r, t, hr, hr4, h0, h1, hr2, hz⟩ := hS.exists_polar hp1 (hp2.trans (by norm_num))
  have hp : p = !₂[p 0, p 1, p 2] := by ext i; fin_cases i <;> rfl
  have h2 := (hz (p 2) hp3).symm.trans ((congrArg Ψ hp).symm.trans hpy)
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hc.injective h2)
  have hp20 : p 2 = 0 := hS.injective_height (h4.trans hS.apply_zero.symm)
  have hW : invFun Ψ (c (y, h)) = p := by
    rw [← hpy, leftInverse_invFun hS.isPositiveEmbedding.1.injective]
  refine ⟨r, t, hr, (abs_lt_of_sq_lt_sq' (hr2 ▸ hp2) (by norm_num)).2, ?_, h3.symm, ?_⟩
  · rw [capCoord, hW, h0, h1]
  · simp only [capCoord, hW]
    rw [← hpy]
    conv_lhs => rw [hp, hp20]

omit hS in
/-- The inclusion of the surface at a height is continuous. -/
lemma continuous_level (h : openUnitInterval) : Continuous fun y : F => c (y, h) :=
  hc.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)

/-- On the zone the coordinates are smooth with injective differentials. -/
lemma injective_mfderiv_capCoord {y : F} (hy : c (y, h) ∈ Ψ '' capZone) :
    MDifferentiableAt I 𝓘(ℝ, ℝ × ℝ) (capCoord c Ψ h) y ∧
      Injective (mfderiv I 𝓘(ℝ, ℝ × ℝ) (capCoord c Ψ h) y) := by
  have hΨ := hS.isPositiveEmbedding
  obtain ⟨p, hp, hpy⟩ := hy
  have hinv : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFun Ψ) (c (y, h)) := by
    obtain ⟨h1, h2⟩ := map_nhds_and_contMDiffAt_invFunOn isOpen_univ hΨ.2.1.contMDiffOn
      hΨ.1.injective.injOn (mem_univ p) (hΨ.bijective_mfderiv p)
    rw [← hpy]
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [h1 ▸ Filter.range_mem_map] with z hz
    obtain ⟨p', rfl⟩ := hz
    rw [leftInverse_invFun hΨ.1.injective p']
    exact hΨ.1.injective (invFunOn_eq ⟨p', mem_univ _, rfl⟩).symm
  have hcy : ContMDiff I (𝓡 3) ∞ fun y => c (y, h) :=
    hc.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  set pr : Space →L[ℝ] ℝ × ℝ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))
  have hW : MDifferentiableAt I 𝓘(ℝ, ℝ × ℝ) (capCoord c Ψ h) y :=
    ((pr.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)).comp y
      ((hinv.mdifferentiableAt (by simp)).comp y (hcy.mdifferentiableAt (by simp)))
  refine ⟨hW, ?_⟩
  set ι : ℝ × ℝ → Space := fun w => !₂[w.1, w.2, 0]
  have hι : ContDiff ℝ ∞ ι := contDiff_euclidean.2 fun i => by
    fin_cases i
    exacts [contDiff_fst, contDiff_snd, contDiff_const]
  have hev : (Ψ ∘ ι) ∘ capCoord c Ψ h =ᶠ[𝓝 y] fun y => c (y, h) := by
    filter_upwards [((hΨ.1.isOpenMap _ isOpen_capZone).preimage
      (continuous_level hc h)).mem_nhds ⟨p, hp, hpy⟩] with y' hy'
    obtain ⟨r, t, -, -, -, -, h5⟩ := hS.exists_polar_of_mem hc hy'
    exact h5.symm
  have h1 := mfderiv_comp y ((hΨ.2.1.comp hι.contMDiff).mdifferentiableAt (by simp)) hW
  rw [hev.mfderiv_eq] at h1
  have h2 : Injective (mfderiv I (𝓡 3) (fun y => c (y, h)) y) := by
    have h3 := ((hc.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp y
      ((hasMFDerivAt_id y).prodMk (hasMFDerivAt_const h y))).mfderiv
    intro v w hvw
    have h4 := (congrArg (fun L => L v = L w) h3).mp hvw
    exact congrArg Prod.fst (hc.injective_mfderiv _ h4)
  intro v w hvw
  exact h2 ((congrArg (fun L => L v) h1).trans ((congrArg _ hvw).trans
    (congrArg (fun L => L w) h1).symm))

end IsSlideCap

end Canon
