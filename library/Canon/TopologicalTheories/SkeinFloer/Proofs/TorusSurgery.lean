/-
The representations of the Dehn fillings of the torus knots `T(2, 2n + 1)`.
-/
import Canon.Bridge.Proofs.CharacterVariety.CharRing
import Canon.Bridge.Proofs.Knot.TorusKnotSurgery
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CharacterPoints
import Canon.Lemmas.TopologicalTheories.SkeinFloer.SemisimpleRigidity
import Canon.Lemmas.TopologicalTheories.SkeinFloer.TorusKnotFilling
import Canon.Other.Proofs.Lemmas.Knot.TwoStrandTorusKnot.Filling
import Canon.Skein.DehnFillingCount.Proofs.Torus

/-!
# Regularity of the representation varieties of fillings of `T(2, 2n + 1)`

For every integer `n` and a filling at a slope `p / q` other than `0` and `4n + 2` such that four
does not divide `p` or `p` is prime to `2n + 1`, every representation is semisimple, the characters
are the conjugation orbits and are finite in number, the character scheme is reduced, and every
first order deformation of a representation is a conjugation, the condition under which Neithalath
computes the framed Floer cohomology.

## Main results

* `FarTopology.SkeinFloer.Torus.regular_of_generators`: from generators of the group.
* `FarTopology.SkeinFloer.Torus.regular_surgery`: the theorem for the manifold.
-/

open scoped Manifold ContDiff MatrixGroups
open CharacterVariety Matrix TrivSqZeroExt

noncomputable section

namespace FarTopology.SkeinFloer.Torus

/-- The regularity of a group generated as the group of a filling of `T(2, 2n + 1)` is. -/
theorem regular_of_generators {Γ : Type*} [Group Γ] {a b : Γ} {n : ℕ} {p q : ℤ} (hp : p ≠ 0)
    (hk : p ≠ (4 * n + 2) * q) (hfour : 4 ∣ p → IsCoprime p (2 * n + 1))
    (hgen : Subgroup.closure {a, b} = ⊤) (hrel : a ^ 2 = b ^ (2 * n + 1))
    (hslope : (a * (b ^ n)⁻¹) ^ p * (a ^ 2 * ((a * (b ^ n)⁻¹) ^ (4 * n + 2))⁻¹) ^ q = 1)
    (hfin : (characterSet Γ).Finite) :
    IsReduced (CharRing ℂ Γ) ∧
    Finite (CharRing ℂ Γ →ₐ[ℂ] ℂ) ∧
    (∀ ρ : Γ →* SL(2, ℂ),
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g, ∃ k : ℂ, (ρ g).1 *ᵥ v = k • v) →
        ∃ P : SL(2, ℂ), ∀ g, (P * ρ g * P⁻¹).1 0 1 = 0 ∧ (P * ρ g * P⁻¹).1 1 0 = 0) ∧
    (∀ ρ η : Γ →* SL(2, ℂ), character ρ = character η → ∃ A, conjRep A ρ = η) ∧
    ∀ (ρ : Γ →* SL(2, ℂ)) (σ : Γ →* SL(2, DualNumber ℂ)),
      (∀ g, (σ g).1.map fst = (ρ g).1) →
        ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
          A.trace = 0 ∧ ∀ g, (σ g).1.map snd = A * (ρ g).1 - (ρ g).1 * A := by
  have hred : IsReduced (CharRing ℂ Γ) := (isReduced_charRing_iff Γ).2
    (Canon.CharacterVariety.TorusKnotFilling.isReduced_characterRing hp hk hfour hgen hrel hslope)
  have hpts : Finite (CharRing ℂ Γ →ₐ[ℂ] ℂ) :=
    characterPointsEquiv.finite_iff.2 hfin.to_subtype
  have : Group.FG Γ := Group.fg_iff.2 ⟨{a, b}, hgen, Set.toFinite _⟩
  have hd : ∀ ρ : Γ →* SL(2, ℂ),
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g, ∃ k : ℂ, (ρ g).1 *ᵥ v = k • v) →
        ∃ P : SL(2, ℂ), ∀ g, (P * ρ g * P⁻¹).1 0 1 = 0 ∧ (P * ρ g * P⁻¹).1 1 0 = 0 :=
    fun ρ hρ => exists_conj_diag hp hfour hgen hrel hslope hρ
  refine ⟨hred, hpts, hd, fun ρ η h =>
    exists_conjRep_eq_of_character_eq_of_diagonalisable hd h, fun ρ σ hσ => ?_⟩
  by_cases hρ : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g, ∃ k : ℂ, (ρ g).1 *ᵥ v = k • v
  · have hmap : ∀ g, Matrix.SpecialLinearGroup.map (fstHom ℂ ℂ ℂ).toRingHom (σ g) = ρ g :=
      fun g => Subtype.ext (hσ g)
    obtain ⟨Q, hQ, hQσ⟩ := exists_conj_const (fstHom ℂ ℂ ℂ) (fun _ _ => dualNumber_mul_eq_zero)
      hp hfour hgen hrel hslope σ (by simpa only [hmap] using hρ)
    exact exists_commutator_eq_of_conj_const hσ hQ hQσ
  · exact (existsUnique_deformation_eq_commutator hρ hσ).exists

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- For natural `n` the group of the filling has generators with the relations of the filling. -/
theorem exists_generators (n : ℕ) {p q : ℤ} (hpq : IsCoprime p q)
    {h : Int.gcd 2 (2 * n + 1) = 1} {T : Knot.Tube (Knot.torusKnot 2 (2 * n + 1) h)}
    (hT : T.IsZeroFramed)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM) (x : M) :
    ∃ a b : FundamentalGroup M x, Subgroup.closure {a, b} = ⊤ ∧ a ^ 2 = b ^ (2 * n + 1) ∧
      (a * (b ^ n)⁻¹) ^ p * (a ^ 2 * ((a * (b ^ n)⁻¹) ^ (4 * n + 2))⁻¹) ^ q = 1 := by
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have := hM.compactSpace
  obtain ⟨N, _, _, _, _, _, o', Φ, hΦ⟩ :=
    Skein.OtherBridge.exists_euclidean_model finrank_euclideanSpace_fin oM
  have hs := ((hM.isSmoothRationalSurgery_torusKnot hT).comp_diffeomorph Φ
    ((oM.preserves_toOther_iff o' Φ).2 hΦ)).isRationalSurgery
  have : LocallyPathConnectedSpace N :=
    Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡 3)
  obtain ⟨G, _, a, b, Θ, hΘ, hgen, hrel, -, hker⟩ :=
    Canon.TwoStrandTorusKnot.exists_filling_presentation hpq hs (Φ x)
  let e : FundamentalGroup M x ≃* FundamentalGroup N (Φ x) := MulEquiv.ofBijective _
    (Canon.bijective_fundamentalGroup_map_homeomorph Φ.toHomeomorph x)
  let f : G →* FundamentalGroup M x := e.symm.toMonoidHom.comp Θ
  refine ⟨f a, f b, ?_, by rw [← map_pow, hrel, map_pow], ?_⟩
  · have h := congrArg (Subgroup.map f) hgen
    rwa [MonoidHom.map_closure, Set.image_pair,
      Subgroup.map_top_of_surjective _ (e.symm.surjective.comp hΘ)] at h
  · have h1 : Θ (Canon.CharacterVariety.TorusKnotFilling.slopeElement n p q a b) = 1 :=
      MonoidHom.mem_ker.1 (hker.ge (Subgroup.subset_normalClosure rfl))
    have h2 : f (Canon.CharacterVariety.TorusKnotFilling.slopeElement n p q a b) = 1 :=
      (congrArg e.symm h1).trans (map_one e.symm)
    rw [Canon.CharacterVariety.TorusKnotFilling.map_slopeElement] at h2
    exact h2

/-- For every integer `n` the group of the filling is that of a filling of `T(2, 2m + 1)` with
`m` natural, as `n` or `-1 - n`, at the slope or its negative. -/
theorem exists_generators_int (n : ℤ) {p q : ℤ} (hpq : IsCoprime p q)
    {h : Int.gcd 2 (2 * n + 1) = 1} {T : Knot.Tube (Knot.torusKnot 2 (2 * n + 1) h)}
    (hT : T.IsZeroFramed)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM) (x : M) :
    ∃ (m : ℕ) (p' : ℤ) (a b : FundamentalGroup M x), (n = m ∧ p' = p ∨ n = -1 - m ∧ p' = -p) ∧
      Subgroup.closure {a, b} = ⊤ ∧ a ^ 2 = b ^ (2 * m + 1) ∧
      (a * (b ^ m)⁻¹) ^ p' * (a ^ 2 * ((a * (b ^ m)⁻¹) ^ (4 * m + 2))⁻¹) ^ q = 1 := by
  obtain ⟨m, rfl | rfl⟩ : ∃ m : ℕ, n = m ∨ n = -1 - (m : ℤ) := by
    rcases le_or_gt 0 n with hn | hn
    · exact ⟨n.toNat, Or.inl (by omega)⟩
    · exact ⟨(-1 - n).toNat, Or.inr (by omega)⟩
  · obtain ⟨a, b, hab⟩ := exists_generators m hpq hT hM x
    exact ⟨m, p, a, b, Or.inl ⟨rfl, rfl⟩, hab⟩
  · have hodd : 2 * (-1 - (m : ℤ)) + 1 = -(2 * (m : ℤ) + 1) := by ring
    revert T h
    rw [hodd]
    intro h T hT hM
    have hm : Int.gcd 2 (2 * (m : ℤ) + 1) = 1 := by rwa [Int.gcd_neg] at h
    obtain ⟨D, hDo, hD⟩ := Knot.exists_reversing_diffeomorph_torusKnot_neg 2 _ hm h
    have hsymm : (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3)
        D.symm := fun y => by
      have h1 := (hDo.diffeomorph_symm y).neg_neg
      rwa [Manifold.Orientation.neg_neg] at h1
    have key : ∀ (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (U : Knot.Tube L), L = Knot.torusKnot 2 (2 * (m : ℤ) + 1) hm → U.IsZeroFramed →
        Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![-p] ![q] (-oM) → _ :=
      fun L U hL hU hMU => by
        subst hL
        exact exists_generators m hpq.neg_left hU hMU x
    have hMU := hM.mapDiffeo_conj hsymm
    rw [show (fun i : Fin 1 => -(![p] i)) = ![-p] from funext fun i => by fin_cases i; rfl] at hMU
    obtain ⟨a, b, hab⟩ := key _ (T.mapDiffeo D.symm).conj
      (Knot.Link.ext fun i t => (congrArg D.symm (hD i t)).trans (D.symm_apply_apply _))
      (((T.mapDiffeo D.symm).isZeroFramed_conj_iff).2
        ((T.isZeroFramed_mapDiffeo_iff D.symm).2 hT)) hMU
    exact ⟨m, -p, a, b, Or.inr ⟨rfl, rfl⟩, hab⟩

/-- **Regularity of the fillings of `T(2, 2n + 1)`.**

Route: the presentation of the group of the filling and the reducedness of its character ring come
from `Canon.TwoStrandTorusKnot.exists_filling_presentation` and
`Canon.CharacterVariety.TorusKnotFilling.isReduced_characterRing`, the finiteness of the characters
from `Skein.Filling.finrank_skeinModule_torusKnot_surgery_int`; the rest is
`FarTopology.SkeinFloer.Torus.exists_conj_diag` and
`FarTopology.SkeinFloer.Torus.exists_conj_const`. -/
theorem regular_surgery (n : ℤ) {p q : ℤ} (hpq : IsCoprime p q) (hp : p ≠ 0)
    (hslope : p ≠ (4 * n + 2) * q) (h4 : ¬ (4 : ℤ) ∣ p ∨ Int.gcd p (2 * n + 1) = 1)
    (h : Int.gcd 2 (2 * n + 1) = 1) (T : Knot.Tube (Knot.torusKnot 2 (2 * n + 1) h))
    (hT : T.IsZeroFramed)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM) (x : M) :
    IsReduced (CharRing ℂ (FundamentalGroup M x)) ∧
    Finite (CharRing ℂ (FundamentalGroup M x) →ₐ[ℂ] ℂ) ∧
    (∀ ρ : FundamentalGroup M x →* SL(2, ℂ),
      (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g, ∃ k : ℂ, (ρ g).1 *ᵥ v = k • v) →
        ∃ P : SL(2, ℂ), ∀ g, (P * ρ g * P⁻¹).1 0 1 = 0 ∧ (P * ρ g * P⁻¹).1 1 0 = 0) ∧
    (∀ ρ η : FundamentalGroup M x →* SL(2, ℂ), character ρ = character η →
      ∃ A, conjRep A ρ = η) ∧
    ∀ (ρ : FundamentalGroup M x →* SL(2, ℂ))
      (σ : FundamentalGroup M x →* SL(2, DualNumber ℂ)),
      (∀ g, (σ g).1.map fst = (ρ g).1) →
        ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
          A.trace = 0 ∧ ∀ g, (σ g).1.map snd = A * (ρ g).1 - (ρ g).1 * A := by
  obtain ⟨hfin, -⟩ :=
    Skein.Filling.finrank_skeinModule_torusKnot_surgery_int n hpq hp hslope h4 h T hT hM x
  obtain ⟨m, p', a, b, hmp, hgen, hrel, hsl⟩ := exists_generators_int n hpq hT hM x
  rcases hmp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact regular_of_generators hp hslope
      (fun hd => Int.isCoprime_iff_gcd_eq_one.2 (h4.resolve_left (not_not_intro hd)))
      hgen hrel hsl hfin
  · refine regular_of_generators (neg_ne_zero.2 hp) (fun e => hslope (by linear_combination -e))
      (fun hd => ?_) hgen hrel hsl hfin
    have hg := h4.resolve_left (not_not_intro (dvd_neg.1 hd))
    rw [show 2 * (-1 - (m : ℤ)) + 1 = -(2 * (m : ℤ) + 1) by ring, Int.gcd_neg] at hg
    exact Int.isCoprime_iff_gcd_eq_one.2 (by rw [Int.neg_gcd]; exact hg)

end FarTopology.SkeinFloer.Torus
