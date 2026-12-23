import Canon.Skein.CharacterVariety.APolynomial
import Canon.Skein.CharacterVariety.SLn
import Canon.Skein.CharacterVariety.Torus
import Canon.Topology.ThreeManifold.KnotComplement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Polynomial.Chebyshev

open scoped Manifold

noncomputable section

open scoped MatrixGroups
local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The group `⟨a, b | a² = b^{2n+1}⟩` of the `(2, 2n+1)`-torus knot, `n ∈ ℤ`, the fundamental group
of its exterior; `a`, `b` are `PresentedGroup.of 0`, `PresentedGroup.of 1`.
See more: detcherry-kalfagianni-sikora-small-manifolds, §8.1, unnumbered (Eq. 10).
Catalogue: qt-def-torus-knot-group-presentation. -/
abbrev TorusKnotGroup (n : ℤ) : Type :=
  PresentedGroup {FreeGroup.of (0 : Fin 2) ^ 2 * (FreeGroup.of 1 ^ (2 * n + 1))⁻¹}

namespace TorusKnotGroup

/-- The meridian `m = a b^{-n}` of `T(2, 2n+1)`.
See more: detcherry-kalfagianni-sikora-small-manifolds, §8.1, unnumbered (Eq. 10).
Catalogue: qt-def-torus-knot-group-presentation. -/
def meridian (n : ℤ) : TorusKnotGroup n := PresentedGroup.of 0 * PresentedGroup.of 1 ^ (-n)

/-- The longitude `l = a² m^{-4n-2}` of `T(2, 2n+1)`.
See more: detcherry-kalfagianni-sikora-small-manifolds, §8.1, unnumbered (Eq. 10).
Catalogue: qt-def-torus-knot-group-presentation. -/
def longitude (n : ℤ) : TorusKnotGroup n := PresentedGroup.of 0 ^ 2 * meridian n ^ (-4 * n - 2)

/-- `φ_k(ζ) = ζ^{k-1} + ζ^{k-3} + ⋯ + ζ^{-k+1}` (`k` terms), written `Σ_{i<k} ζ^i (ζ⁻¹)^{k-1-i}`;
`(ζ - ζ⁻¹) φ_k(ζ) = ζ^k - ζ^{-k}` and `φ_0 = 0`. For a unit `ζ` this is the library's balanced
integer `balancedInt ζ k` (`TorusKnotGroup.Sanity.phi_eq_balancedInt`).
See more: detcherry-kalfagianni-sikora-small-manifolds, §8.1, unnumbered.
Catalogue: qt-not-the-function-k. -/
def phi {K : Type*} [Field K] (k : ℕ) (ζ : K) : K :=
  ∑ i ∈ Finset.range k, ζ ^ i * ζ⁻¹ ^ (k - 1 - i)

/-- The representation `ρ_{τ,ζ}`: `a ↦ [[i, 1], [0, -i]]`, `b ↦ [[ζ, 0], [τ, ζ⁻¹]]`, for
`ζ^{2n+1} = -1` and `ζ ≠ -1` or `τ = 0` (exactly when the assignment respects `a² = b^{2n+1}`).
See more: detcherry-kalfagianni-sikora-small-manifolds, §8.1, unnumbered (Eq. 11).
Catalogue: qt-con-the-representations-of-a-torus-knot-group. -/
def rep (n : ℤ) (τ : ℂ) (ζ : ℂˣ) (hζ : ζ ^ (2 * n + 1) = -1) (hτ : ζ ≠ -1 ∨ τ = 0) :
    TorusKnotGroup n →* SL(2, ℂ) :=
  let A : SL(2, ℂ) := ⟨!![Complex.I, 1; 0, -Complex.I], by simp [Matrix.det_fin_two_of]⟩
  let B : SL(2, ℂ) := ⟨!![(ζ : ℂ), 0; τ, (ζ : ℂ)⁻¹], by simp [Matrix.det_fin_two_of]⟩
  PresentedGroup.toGroup (f := ![A, B]) <| by
    rintro r (rfl : r = _)
    simp only [map_mul, map_pow, map_inv, map_zpow, FreeGroup.lift_apply_of,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_inv_eq_one]
    have hA : A ^ 2 = -1 := by
      rw [sq]; ext i j; rw [Matrix.SpecialLinearGroup.coe_mul]
      fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    have hB (k : ℕ) : ((B ^ k : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
        !![(ζ : ℂ) ^ k, 0; τ * phi k (ζ : ℂ), (ζ : ℂ)⁻¹ ^ k] := by
      induction k with
      | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [phi]
      | succ k ih =>
        have hφ : phi (k + 1) (ζ : ℂ) = (ζ : ℂ) ^ k + (ζ : ℂ)⁻¹ * phi k (ζ : ℂ) := by
          simp only [phi, add_tsub_cancel_right]; exact geom_sum₂_succ_eq _ _
        rw [pow_succ', Matrix.SpecialLinearGroup.coe_mul, ih, hφ]
        ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, pow_succ] <;> ring
    have hm : ζ ^ (2 * n + 1).natAbs = -1 := by
      rcases Int.natAbs_eq (2 * n + 1) with h | h
      · rwa [h, zpow_natCast] at hζ
      · rwa [h, zpow_neg, zpow_natCast, inv_eq_iff_eq_inv, inv_neg_one] at hζ
    have h1 : (ζ : ℂ) ^ (2 * n + 1).natAbs = -1 := by
      rw [← Units.val_pow_eq_pow_val, hm, Units.val_neg, Units.val_one]
    have h0 : τ * phi (2 * n + 1).natAbs (ζ : ℂ) = 0 := by
      rcases hτ with h | rfl
      · have hne : (ζ : ℂ) - (ζ : ℂ)⁻¹ ≠ 0 := by
          intro h2
          have h3 : (ζ : ℂ) * ζ = 1 := by
            rw [sub_eq_zero] at h2; nth_rewrite 2 [h2]; exact mul_inv_cancel₀ ζ.ne_zero
          rcases mul_self_eq_one_iff.1 h3 with h4 | h4
          · rw [h4, one_pow] at h1; norm_num at h1
          · exact h (Units.ext (by rw [h4, Units.val_neg, Units.val_one]))
        have h5 := geom_sum₂_mul (ζ : ℂ) (ζ : ℂ)⁻¹ (2 * n + 1).natAbs
        rw [h1, inv_pow, h1, inv_neg_one, sub_neg_eq_add, neg_add_cancel] at h5
        exact mul_eq_zero_of_right τ ((mul_eq_zero.1 h5).resolve_right hne)
      · exact zero_mul _
    have hBm : B ^ (2 * n + 1).natAbs = -1 := by
      ext i j
      rw [hB]
      fin_cases i <;> fin_cases j <;> simp [h1, h0, inv_pow]
    rw [hA]
    rcases Int.natAbs_eq (2 * n + 1) with h | h
    · rw [h, zpow_natCast, hBm]
    · rw [h, zpow_neg, zpow_natCast, hBm, inv_neg_one]

end TorusKnotGroup

namespace TorusKnot

/-- `τ_{n,p,q} = |p/2 - (2n+1)q| - δ_{2∤p}/2`, the natural number `⌊|p - (4n+2)q| / 2⌋`.
See more: detcherry-kalfagianni-sikora-small-manifolds, §8.2, unnumbered.
Catalogue: qt-def-the-quantity-n-p-q. -/
def fillingTau (n p q : ℤ) : ℕ := (p - (4 * n + 2) * q).natAbs / 2

/-- `T_{n,p,q}`: the roots `t ≠ ±2` of `P_k(t) = T_k(t) - 2(-1)^q`, `k = |p - (4n+2)q|`, `T_k` the
Chebyshev polynomial with `T_k(x + x⁻¹) = x^k + x^{-k}`.
See more: detcherry-kalfagianni-sikora-small-manifolds, §8.2, unnumbered.
Catalogue: qt-def-the-root-set-t-n-p-q. -/
def rootSet (n p q : ℤ) : Set ℂ :=
  {t | (Polynomial.Chebyshev.C ℂ ((p - (4 * n + 2) * q).natAbs : ℤ)).eval t = 2 * (-1) ^ q ∧
    t ≠ 2 ∧ t ≠ -2}

/-- `τ_{n,q} = τ_{n,1,q}`, for `1/q`-surgery.
See more: detcherry-kalfagianni-sikora-small-manifolds, §8.3, unnumbered.
Catalogue: qt-not-abbreviated-notation-n-q-and-t-n-q-for-1-q-surgery. -/
def surgeryTau (n q : ℤ) : ℕ := fillingTau n 1 q

/-- `T_{n,q} = T_{n,1,q}`, for `1/q`-surgery.
See more: detcherry-kalfagianni-sikora-small-manifolds, §8.3, unnumbered.
Catalogue: qt-not-abbreviated-notation-n-q-and-t-n-q-for-1-q-surgery. -/
def surgeryRootSet (n q : ℤ) : Set ℂ := rootSet n 1 q

end TorusKnot

namespace Skein

/-- The torsion points of `X(T²)`: the images under `p : ℂ* × ℂ* → X(T²)` of roots of unity.
See more: detcherry-kalfagianni-sikora-small-manifolds, p. 23, prose.
Catalogue: qt-def-torsion-points-of-x-t-2. -/
def torusTorsionPoints : Set torusCharacterVariety :=
  torusCover '' {q | IsOfFinOrder q.1 ∧ IsOfFinOrder q.2}

variable {G H : Type*} [Group G] [Group H]

/-- The pullback `χ ↦ χ ∘ φ` of SL₂(ℂ)-characters along `φ : G → H`, `X(H) → X(G)`.
See more: przytycki-sikora, p. 43, proof of Theorem 8.9.
Catalogue: qt-con-pullback-of-sl2-c-characters-along-the-coordinate-projection. -/
def SLnCharacterPoints.comap (φ : G →* H) (χ : SLnCharacterPoints ℂ 2 H) :
    SLnCharacterPoints ℂ 2 G :=
  χ.comp (characterRingMap φ)

/-- The coordinate projection `h_{s,t} : ℤⁿ → ℤ²`, `x ↦ (x_s, x_t)`.
See more: przytycki-sikora, p. 43, proof of Theorem 8.9.
Catalogue: qt-con-pullback-of-sl2-c-characters-along-the-coordinate-projection. -/
def coordProjection (n : ℕ) (s t : Fin n) :
    Multiplicative (Fin n → ℤ) →* Multiplicative (Fin 2 → ℤ) :=
  AddMonoidHom.toMultiplicative (LinearMap.funLeft ℤ ℤ ![s, t]).toAddMonoidHom

/-- `f_{s,t} : X(ℤ²) → X(ℤⁿ)`, `f_{s,t}(χ) = χ ∘ h_{s,t}`.
See more: przytycki-sikora, p. 43, proof of Theorem 8.9.
Catalogue: qt-con-pullback-of-sl2-c-characters-along-the-coordinate-projection. -/
def coordPullback (n : ℕ) (s t : Fin n) : SLnCharacterPoints ℂ 2 (Multiplicative (Fin 2 → ℤ)) →
    SLnCharacterPoints ℂ 2 (Multiplicative (Fin n → ℤ)) :=
  SLnCharacterPoints.comap (coordProjection n s t)

/-- For `i : π₁(∂E) → π₁(E)`, `j : π₁(E) → π₁(M)`: `X(M)` is infinite, or some `χ ∈ X(M)` has
`r(j^*χ) ∈ MV`, i.e. another `χ' ∈ X(E)` with `r(χ') = r(j^*χ)` (`r = i^*`).
See more: detcherry-kalfagianni-sikora-small-manifolds, p. 28, prose.
Catalogue: qt-def-excluded-dehn-filling-slope. -/
def IsExcludedFilling {P K M : Type*} [Group P] [Group K] [Group M] (i : P →* K) (j : K →* M) :
    Prop :=
  Infinite (SLnCharacterPoints ℂ 2 M) ∨ ∃ (χ : SLnCharacterPoints ℂ 2 M)
    (χ' : SLnCharacterPoints ℂ 2 K), χ' ≠ χ.comap j ∧ χ'.comap i = (χ.comap j).comap i

end Skein
