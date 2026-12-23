import Canon.Manifold3.GromovNorm.Proofs.Smearing.Degree
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.VolumeRigidity.AlmostEverywhere
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.VolumeRigidity.OrbitLimit

/-!
# Volume rigidity

A representation of the group of an oriented hyperbolic manifold of finite volume whose volume is
that of the manifold is conjugate to the identity: the equivariant map of the parabolic fixed points
is a Möbius transformation.  If the volumes of representations tend to that of the manifold, their
maps keep the cross-ratios of the parabolic fixed points in the limit.

## Main results

* `KashaevVolumeConjecture.VolumeRigidity.IsMaximalFamily.exists_tendsto_crossRatio`
* `KashaevVolumeConjecture.VolumeRigidity.tendsto_crossRatio_of_tendsto_volume`
* `KashaevVolumeConjecture.VolumeRigidity.crossRatio_eq_of_volume_eq`
* `KashaevVolumeConjecture.VolumeRigidity.exists_moebiusAtInfinity_of_volume_eq`
-/

noncomputable section

open Hyperbolic Filter Topology MeasureTheory Measure Canon.UpperHalfSpace3 FiniteTypeFoundations
open PreBloch (crossRatio)
open scoped MatrixGroups OnePoint

namespace KashaevVolumeConjecture.VolumeRigidity

attribute [local instance] borelSpecialLinear

section Core

variable {μ : Measure SL(2, ℂ)} [IsFiniteMeasure μ] {ψ : ℕ → Canon.UpperHalfSpace3 → OnePoint ℂ}

/-- **A maximal family keeps the cross-ratios of parabolic fixed points in the limit**, along a
subsequence. -/
theorem IsMaximalFamily.exists_tendsto_crossRatio (hψ : IsMaximalFamily μ ψ) (hμ : μ ≪ haar)
    (hμ0 : μ ≠ 0) {A : Fin 4 → SL(2, ℂ)} {B : ℕ → Fin 4 → SL(2, ℂ)} (hA : ∀ i, (A i).1.IsParabolic)
    {c : Fin 4 → OnePoint ℂ} {q : ℕ → Fin 4 → OnePoint ℂ}
    (hc : ∀ i, moebiusAtInfinity (A i) (c i) = c i)
    (hq : ∀ n i, moebiusAtInfinity (B n i) (q n i) = q n i)
    (hAB : ∀ n i p, ψ n (A i • p) = moebiusAtInfinity (B n i) (ψ n p))
    (hinj : Function.Injective c) : ∃ ns : ℕ → ℕ, Tendsto (fun n =>
      crossRatio (q (ns n) 0) (q (ns n) 1) (q (ns n) 2) (q (ns n) 3)) atTop
        (𝓝 (crossRatio (c 0) (c 1) (c 2) (c 3))) := by
  obtain ⟨ns, hns⟩ := hψ.exists_seq
  refine ⟨ns, ?_⟩
  have : (ae μ).NeBot := ae_neBot.2 hμ0
  obtain ⟨g, hg, hgc⟩ := (hns.and (ae_all_iff.2 fun i =>
    hμ.ae_le (ae_moebiusAtInfinity_ne 1 (c i)))).exists
  let k : Fin 4 → SL(2, ℂ) := fun i => g⁻¹ * A i * g
  have hk : ∀ i, (k i).1.IsParabolic := fun i => by
    have h := (Matrix.GeneralLinearGroup.isParabolic_conj_iff' g.toGL (A i).toGL).2 (hA i)
    rwa [← map_inv, ← map_mul, ← map_mul] at h
  have hf : ∀ i, ∃ f : ℂ, moebiusAtInfinity g⁻¹ (c i) = f := fun i => by
    have h : moebiusAtInfinity g⁻¹ (c i) ≠ ∞ := fun e => hgc i (by
      rw [one_mul, ← e, ← moebiusAtInfinity_mul, mul_inv_cancel, moebiusAtInfinity_one])
    exact (OnePoint.ne_infty_iff_exists.1 h).imp fun _ => Eq.symm
  choose f hf using hf
  obtain ⟨h, hh1, hh2, hh3⟩ := ((ae_all_iff.2 fun i => ae_all_iff.2 fun j : ℕ =>
    (eventually_mul_left_iff haar (k i ^ j)).2 hg).and ((ae_all_iff.2 fun i => ae_all_iff.2
      fun j : ℕ => (ae_moebiusAtInfinity_ne (k i ^ j) ∞).and
        (ae_moebiusAtInfinity_ne (k i ^ j) (0 : ℂ))).and ((ae_moebiusAtInfinity_ne 1 (1 : ℂ)).and
          (ae_all_iff.2 fun i => ae_moebiusAtInfinity_ne 1 (f i))))).exists
  have h10 : ∀ i j, (k i ^ j * h).1 1 0 ≠ 0 := fun i j h0 => (hh2 i j).1
    ((OnePoint.smul_infty_eq_ite _).trans (if_pos h0))
  let ζ : Fin 4 → ℕ → ℂ := fun i j => (k i ^ j * h).1 0 0 / (k i ^ j * h).1 1 0
  have hζ : ∀ i j, moebiusAtInfinity (k i ^ j * h) ∞ = ζ i j := fun i j =>
    moebiusAtInfinity_infty_of_ne (h10 i j)
  have hζ0 : ∀ i j, ζ i j ≠ 0 := fun i j e => (hh2 i j).2 (by rw [hζ, e])
  have hζ1 : ζ 0 0 ≠ 1 := fun e => hh3.1 (by rw [← pow_zero (k 0), hζ, e])
  have hframe : ∀ᶠ n in atTop, IsFrame (ray ψ (lineMatrix 0) (ns n, g)) (ray ψ 1 (ns n, g))
      (ray ψ (lineMatrix 1) (ns n, g)) := by
    filter_upwards [(hh1 0 0).eventually_ne (hζ0 0 0), (hh1 0 0).eventually_ne hζ1] with n h0 h1
    have hi := (PreBloch.injective_iff_crossRatio ![ray ψ (lineMatrix 0) (ns n, g),
      ray ψ 1 (ns n, g), ray ψ (lineMatrix 1) (ns n, g), ray ψ (k 0 ^ 0 * h) (ns n, g)]).2 ⟨h0, h1⟩
    exact ⟨hi.ne (a₁ := 0) (a₂ := 1) (by decide), hi.ne (a₁ := 2) (a₂ := 1) (by decide),
      hi.ne (a₁ := 2) (a₂ := 0) (by decide)⟩
  have hy : ∀ i j, HasCoordinate atTop (fun n => ray ψ (lineMatrix 0) (ns n, g))
      (fun n => ray ψ 1 (ns n, g)) (fun n => ray ψ (lineMatrix 1) (ns n, g))
      (fun n => ray ψ (k i ^ j * h) (ns n, g)) (ζ i j) := fun i j =>
    ⟨((hh1 i j).eventually_ne (hζ0 i j)).mono fun n hn e =>
      hn ((congrArg (crossRatio _ _ _) e).trans (crossRatio_self _ _ _)), hh1 i j⟩
  have hqf : ∀ i, HasCoordinate atTop (fun n => ray ψ (lineMatrix 0) (ns n, g))
      (fun n => ray ψ 1 (ns n, g)) (fun n => ray ψ (lineMatrix 1) (ns n, g))
      (fun n => q (ns n) i) (f i) := fun i =>
    HasCoordinate.of_orbit hframe (fun n => hq (ns n) i) (hk i) (by
      rw [← hf, ← moebiusAtInfinity_mul, mul_assoc, mul_inv_cancel, mul_one, moebiusAtInfinity_mul,
        hc]) (fun j n => by
      rw [ray, ray, ← hAB, ← mul_smul, ← mul_smul, ← mul_smul]
      congr 2
      simp only [k, pow_succ', ← mul_assoc, mul_inv_cancel, one_mul]) (fun j => by
      rw [← hζ, ← hζ, pow_succ', mul_assoc, moebiusAtInfinity_mul]) (fun e => hh3.2 i (by
      rw [← e, ← hζ, pow_zero])) (hy i)
  have hne : ∀ i j, i ≠ j → f i ≠ f j := fun i j hij e => hij (hinj (MulAction.injective
    (Matrix.SpecialLinearGroup.toGL g⁻¹) ((hf i).trans ((congrArg _ e).trans (hf j).symm))))
  have h1 := HasCoordinate.tendsto_crossRatio hframe (hqf 0) (hqf 1) (hqf 2) (hqf 3)
    (hne 3 1 (by decide)) (hne 2 0 (by decide))
  rwa [← hf, ← hf, ← hf, ← hf, crossRatio_moebiusAtInfinity] at h1

end Core

/-- A matrix that fixes four points acts trivially. -/
theorem moebius_eq_one_of_fixed {c : Fin 4 → OnePoint ℂ} (hc : Function.Injective c) {A : SL(2, ℂ)}
    (h : ∀ i, moebiusAtInfinity A (c i) = c i) : moebius A = 1 := by
  obtain ⟨g, g0, g1, g2⟩ := Kleinian.Deformation.exists_moebiusAtInfinity_three
    (hc.ne (show (0 : Fin 4) ≠ 1 by decide)) (hc.ne (show (0 : Fin 4) ≠ 2 by decide))
    (hc.ne (show (1 : Fin 4) ≠ 2 by decide))
  have key : ∀ i, moebiusAtInfinity (g * A * g⁻¹) (moebiusAtInfinity g (c i)) =
      moebiusAtInfinity g (c i) := fun i => by
    rw [← moebiusAtInfinity_mul, inv_mul_cancel_right, moebiusAtInfinity_mul, h]
  have h1 := (moebius_eq_one_iff _).2
    (Kleinian.Deformation.eq_or_eq_neg_one_of_fixed (g0 ▸ key 0) (g1 ▸ key 1) (g2 ▸ key 2))
  rwa [map_mul, map_mul, map_inv, mul_inv_eq_one, mul_eq_left] at h1

/-- A map that keeps the cross-ratios of the points of a set is a Möbius transformation there. -/
theorem exists_moebiusAtInfinity_of_crossRatio {P : Set (OnePoint ℂ)} {φ : OnePoint ℂ → OnePoint ℂ}
    (h : ∀ p : Fin 4 → OnePoint ℂ, Function.Injective p → (∀ i, p i ∈ P) →
      crossRatio (φ (p 0)) (φ (p 1)) (φ (p 2)) (φ (p 3)) = crossRatio (p 0) (p 1) (p 2) (p 3))
    {c : Fin 4 → OnePoint ℂ} (hc : Function.Injective c) (hcP : ∀ i, c i ∈ P) :
    ∃ B : SL(2, ℂ), ∀ p ∈ P, φ p = moebiusAtInfinity B p := by
  have hφ : Function.Injective (φ ∘ c) := by
    rw [PreBloch.injective_iff_crossRatio] at hc ⊢
    rwa [← h c ((PreBloch.injective_iff_crossRatio c).2 hc) hcP] at hc
  obtain ⟨g, g0, g2, g1⟩ := Kleinian.Deformation.exists_moebiusAtInfinity_three
    (hc.ne (show (0 : Fin 4) ≠ 2 by decide)) (hc.ne (show (0 : Fin 4) ≠ 1 by decide))
    (hc.ne (show (2 : Fin 4) ≠ 1 by decide))
  obtain ⟨g', g0', g2', g1'⟩ := Kleinian.Deformation.exists_moebiusAtInfinity_three
    (hφ.ne (show (0 : Fin 4) ≠ 2 by decide)) (hφ.ne (show (0 : Fin 4) ≠ 1 by decide))
    (hφ.ne (show (2 : Fin 4) ≠ 1 by decide))
  refine ⟨g'⁻¹ * g, fun p hp => ?_⟩
  suffices e : moebiusAtInfinity g' (φ p) = moebiusAtInfinity g p by
    rw [moebiusAtInfinity_mul, ← e, moebiusAtInfinity_inv_apply]
  by_cases h0 : p = c 0
  · rw [h0, g0, ← g0']
    rfl
  by_cases h1 : p = c 1
  · rw [h1, g1, ← g1']
    rfl
  by_cases h2 : p = c 2
  · rw [h2, g2, ← g2']
    rfl
  have hne : ∀ i, i ≠ 3 → p ≠ c i := fun i hi => by
    fin_cases i
    exacts [h0, h1, h2, absurd rfl hi]
  have hinj : Function.Injective (Function.update c 3 p) := fun i j hij => by
    by_cases hi : i = 3 <;> by_cases hj : j = 3
    · rw [hi, hj]
    · rw [hi, Function.update_self, Function.update_of_ne hj] at hij
      exact absurd hij (hne j hj)
    · rw [hj, Function.update_self, Function.update_of_ne hi] at hij
      exact absurd hij.symm (hne i hi)
    · rw [Function.update_of_ne hi, Function.update_of_ne hj] at hij
      exact hc hij
  have key := h _ hinj fun i => by
    by_cases hi : i = 3
    · rw [hi, Function.update_self]
      exact hp
    · rw [Function.update_of_ne hi]
      exact hcP i
  have h3 := ((PreBloch.injective_iff_crossRatio _).1 hinj).1
  rw [Function.update_self, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
    Function.update_of_ne (by decide)] at key h3
  rw [← crossRatio_moebiusAtInfinity g (c 0), g0, g1, g2] at key h3
  rw [← crossRatio_moebiusAtInfinity g'] at key
  simp only [Function.comp_apply] at g0' g1' g2'
  rw [g0', g1', g2'] at key
  generalize moebiusAtInfinity g p = z at key h3 ⊢
  generalize moebiusAtInfinity g' (φ p) = w at key ⊢
  induction z using OnePoint.rec <;> induction w using OnePoint.rec <;>
    simp_all [PreBloch.crossRatio, PreBloch.det, PreBloch.coord]

open Hyperbolic.CompleteStructure Manifold3.GromovThurston SingularSubdivision CuspChains

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **Volume rigidity in the limit.** If maps of the points at infinity carry the group of an
oriented hyperbolic manifold of finite volume to Möbius transformations, and ideal tetrahedra glued
by the group to tetrahedra whose volumes tend to that of the manifold, they keep the cross-ratios of
the parabolic fixed points in the limit. -/
theorem tendsto_crossRatio_of_tendsto_volume (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (hvol : S.volume ≠ ⊤) {T : Type*} {L : Filter T}
    [L.IsCountablyGenerated] {φ : T → OnePoint ℂ → OnePoint ℂ}
    {ι : Type} [Fintype ι] {ε : ι → ℤ} {pair : ι × Fin 4 → ι × Fin 4}
    (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    {x : ι → Fin 4 → OnePoint ℂ} {y : ι → Fin 4 → Fin 4 → Hyperbolic.UpperHalfSpace}
    (hx : blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (x t)) ≠ 0)
    (hlim : Tendsto (fun s => blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (φ s ∘ x t))) L
      (𝓝 (blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (x t))))) :
    letI := infinityAction hΓ
    (∀ s (γ : S.Γ), ∃ A : SL(2, ℂ), ∀ w, φ s (γ • w) = moebiusAtInfinity A (φ s w)) →
    (∀ f, ∃ γ : S.Γ,
      (∀ j, γ • x f.1 (f.2.succAbove j) = x (pair f).1 ((pair f).2.succAbove j)) ∧
      ∀ i j, i < j → γ • y f.1 (f.2.succAbove i) (f.2.succAbove j) =
        y (pair f).1 ((pair f).2.succAbove i) ((pair f).2.succAbove j)) →
    ∀ p : Fin 4 → OnePoint ℂ, Function.Injective p → (∀ i, IsParabolicFixedPoint S.Γ (p i)) →
      Tendsto (fun s => crossRatio (φ s (p 0)) (φ s (p 1)) (φ s (p 2)) (φ s (p 3))) L
        (𝓝 (crossRatio (p 0) (p 1) (p 2) (p 3))) := by
  let _ := infinityAction hΓ
  intro hφ hglue p hp hpar
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨D, θ, hD, hθ, hmax⟩ := exists_isMaximalFamily hΓ h hvol hpair hsign hx (hlim.comp hns)
    (fun n => hφ (ns n)) hglue
  choose A hAΓ hA hAp using hpar
  have hact : ∀ i w, (⟨moebius (A i), hAΓ i⟩ : S.Γ) • w = moebiusAtInfinity (A i) w := fun i w =>
    SiteCells.moebiusAtInfinity_eq_of_moebius_eq (moebius_lift hΓ _) w
  choose B hB using fun n i => hφ (ns n) ⟨moebius (A i), hAΓ i⟩
  have : IsFiniteMeasure ((haar : Measure SL(2, ℂ)).restrict (orbitWindow D)) :=
    isFiniteMeasure_restrict.2 hD.haar_orbitWindow_ne_top
  refine hmax.exists_tendsto_crossRatio (restrict_le_self.absolutelyContinuous) ?_ hA hAp (B := B)
    (q := fun n i => φ (ns n) (p i)) (fun n i => by rw [← hB, hact, hAp]) (fun n i w => ?_) hp
  · intro h0
    have := hD.countable
    obtain ⟨c, hc, hcD⟩ := exists_haar_orbitWindow_eq
    have h1 := hcD D hD.measurableSet
    rw [measureReal_def, restrict_eq_zero.1 h0, ENNReal.toReal_zero] at h1
    have h2 := (mul_eq_zero.1 h1.symm).resolve_left hc.ne'
    refine hD.isFundamentalDomain.measure_ne_zero (fun h3 =>
      (hyperbolicMeasure_pos_of_isOpen isOpen_univ Set.univ_nonempty).ne' (by rw [h3]; rfl))
      ((ENNReal.toReal_eq_zero_iff _).1 h2 |>.resolve_right hD.measure_ne_top)
  · show φ (ns n) (θ (A i • w)) = _
    rw [hθ _ ⟨_, hAΓ i, isometryGroupEquiv_moebius (A i)⟩, ← hact, hB]
    rfl

/-- **Volume rigidity.** A map of the points at infinity that carries the group of an oriented
hyperbolic manifold of finite volume to Möbius transformations, and ideal tetrahedra glued by the
group to tetrahedra of the same volume, keeps the cross-ratios of the parabolic fixed points. -/
theorem crossRatio_eq_of_volume_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hvol : S.volume ≠ ⊤) {φ : OnePoint ℂ → OnePoint ℂ}
    {ι : Type} [Fintype ι] {ε : ι → ℤ} {pair : ι × Fin 4 → ι × Fin 4}
    (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    {x : ι → Fin 4 → OnePoint ℂ} {y : ι → Fin 4 → Fin 4 → Hyperbolic.UpperHalfSpace}
    (hx : blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (x t)) ≠ 0)
    (heq : blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (φ ∘ x t)) =
      blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (x t))) :
    letI := infinityAction hΓ
    (∀ γ : S.Γ, ∃ A : SL(2, ℂ), ∀ w, φ (γ • w) = moebiusAtInfinity A (φ w)) →
    (∀ f, ∃ γ : S.Γ,
      (∀ j, γ • x f.1 (f.2.succAbove j) = x (pair f).1 ((pair f).2.succAbove j)) ∧
      ∀ i j, i < j → γ • y f.1 (f.2.succAbove i) (f.2.succAbove j) =
        y (pair f).1 ((pair f).2.succAbove i) ((pair f).2.succAbove j)) →
    ∀ p : Fin 4 → OnePoint ℂ, Function.Injective p → (∀ i, IsParabolicFixedPoint S.Γ (p i)) →
      crossRatio (φ (p 0)) (φ (p 1)) (φ (p 2)) (φ (p 3)) = crossRatio (p 0) (p 1) (p 2) (p 3) :=
  fun hφ hglue p hp hpar => tendsto_nhds_unique tendsto_const_nhds
    (tendsto_crossRatio_of_tendsto_volume hΓ h hvol (L := pure ()) (φ := fun _ => φ) hpair hsign hx
      (heq ▸ tendsto_const_nhds) (fun _ => hφ) hglue p hp hpar)

/-- **A representation with the volume of the manifold is conjugate to the identity**: the map of
the parabolic fixed points is a Möbius transformation. -/
theorem exists_moebiusAtInfinity_of_volume_eq (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (hvol : S.volume ≠ ⊤) {p q : OnePoint ℂ}
    (hp : IsParabolicFixedPoint S.Γ p) (hq : IsParabolicFixedPoint S.Γ q) (hpq : p ≠ q)
    {φ : OnePoint ℂ → OnePoint ℂ} {ι : Type} [Fintype ι] {ε : ι → ℤ}
    {pair : ι × Fin 4 → ι × Fin 4} (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    {x : ι → Fin 4 → OnePoint ℂ} {y : ι → Fin 4 → Fin 4 → Hyperbolic.UpperHalfSpace}
    (hx : blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (x t)) ≠ 0)
    (heq : blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (φ ∘ x t)) =
      blochWignerHom (∑ t, ε t • PreBloch.tupleSymbol (x t))) :
    letI := infinityAction hΓ
    (∀ γ : S.Γ, ∃ A : SL(2, ℂ), ∀ w, φ (γ • w) = moebiusAtInfinity A (φ w)) →
    (∀ f, ∃ γ : S.Γ,
      (∀ j, γ • x f.1 (f.2.succAbove j) = x (pair f).1 ((pair f).2.succAbove j)) ∧
      ∀ i j, i < j → γ • y f.1 (f.2.succAbove i) (f.2.succAbove j) =
        y (pair f).1 ((pair f).2.succAbove i) ((pair f).2.succAbove j)) →
    ∃ B : SL(2, ℂ), (∀ p, IsParabolicFixedPoint S.Γ p → φ p = moebiusAtInfinity B p) ∧
      ∀ (γ : S.Γ) (A : SL(2, ℂ)), (∀ w, φ (γ • w) = moebiusAtInfinity A (φ w)) →
        moebius A = moebius B * γ * (moebius B)⁻¹ := by
  let _ := infinityAction hΓ
  intro hφ hglue
  -- the orbit of one of the points under a parabolic element at the other
  obtain ⟨A, hAΓ, hA, hAp⟩ := hp
  let u : ℕ → OnePoint ℂ := fun j => moebiusAtInfinity (A ^ j) q
  have hu : ∀ j, IsParabolicFixedPoint S.Γ (u j) := fun j =>
    CuspidalHalfSpace.isParabolicFixedPoint_moebiusAtInfinity
      (by rw [map_pow]; exact S.Γ.pow_mem hAΓ j) hq
  have hfix := fun c => Matrix.GeneralLinearGroup.IsParabolic.smul_eq_self_iff (g := A.toGL) hA
    (c := c)
  have htr : A.1.trace ^ 2 = 4 := by
    have h1 := hA.2
    rw [Matrix.discr_fin_two, A.2] at h1
    linear_combination h1
  have hc := crossRatio_parabolic (A := A) (x := u)
    (fun j => by simp only [u, pow_succ', moebiusAtInfinity_mul]) (fun e => hpq ?_) htr hAp
  · have hc' : Function.Injective ![u 1, u 0, u 2, p] :=
      (PreBloch.injective_iff_crossRatio _).2 (by simp [hc])
    have hcp : ∀ i, IsParabolicFixedPoint S.Γ (![u 1, u 0, u 2, p] i) := fun i => by
      fin_cases i
      exacts [hu 1, hu 0, hu 2, ⟨A, hAΓ, hA, hAp⟩]
    obtain ⟨B, hB⟩ := exists_moebiusAtInfinity_of_crossRatio
      (P := {p | IsParabolicFixedPoint S.Γ p})
      (crossRatio_eq_of_volume_eq hΓ h hvol hpair hsign hx heq hφ hglue) hc' hcp
    refine ⟨B, hB, fun γ C hC => ?_⟩
    have h1 := moebius_eq_one_of_fixed hc' (A := ((lift hΓ).toFun γ)⁻¹ * (B⁻¹ * C * B)) fun i => by
      have h2 := hcp i
      generalize (![u 1, u 0, u 2, p] i) = w at h2
      have h3 : IsParabolicFixedPoint S.Γ (γ • w) :=
        CuspidalHalfSpace.isParabolicFixedPoint_moebiusAtInfinity (moebius_lift_mem hΓ γ) h2
      rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_mul, ← hB w h2, ← hC,
        hB _ h3, moebiusAtInfinity_inv_apply]
      exact moebiusAtInfinity_inv_apply _ _
    rw [map_mul, map_inv, inv_mul_eq_one, moebius_lift, map_mul, map_mul, map_inv] at h1
    rw [h1]
    group
  · simp only [u, pow_one, pow_zero, moebiusAtInfinity_one] at e
    exact ((hfix p).1 hAp).trans ((hfix q).1 e).symm

end KashaevVolumeConjecture.VolumeRigidity
