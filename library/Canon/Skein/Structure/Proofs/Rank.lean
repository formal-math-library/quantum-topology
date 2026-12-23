/-
The rank of the skein algebra over its centre: proof.
-/
import Canon.Skein.Structure.Statements
import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Lemmas.RingTheory.RankOverCenter
import Canon.Other.Proofs.Skein.CenterDimension.Proofs
import Canon.Other.Proofs.Lemmas.Skein.ModelReduction

/-!
# The rank of the skein algebra over its centre

The rank formula of Frohman, Kania-Bartoszyńska and Lê, carried from the surfaces with charts in
the plane to the surfaces over any model, and from one algebra to every algebra isomorphic to it.

## Main results

* `Skein.SkeinAlgebra.isDomain_center_and_rankOverCenter_eq_of_ringEquiv`: the formula for every
  ring isomorphic to the skein algebra of the other part of the library.
* `Skein.SkeinAlgebra.rankOverCenter_eq_proved`: the formula for the skein algebra.
-/

open scoped Manifold ContDiff

universe u v

namespace Skein.SkeinAlgebra

-- Mathlib has two structures of a smooth manifold on `ℝ`; the statement uses the additive one.
attribute [local instance 2000] ContMDiffAdd.toIsManifold

/-- Isomorphic rings, possibly in different universes: if the centre of one is a domain and the
rank over it is a natural number `n`, the same holds for the other. -/
theorem isDomain_center_and_rankOverCenter_of_ringEquiv {R : Type u} {S : Type v} [Ring R]
    [Ring S] (e : R ≃+* S) {n : ℕ} (hd : IsDomain (Subring.center S))
    (h : Canon.rankOverCenter S = n) :
    IsDomain (Subring.center R) ∧ Ring.rankOverCenterB R = n := by
  refine ⟨(Subring.centerCongr e).symm.toMulEquiv.isDomain_iff.1 hd, ?_⟩
  have hS : Module.rank (Subring.center S) S = n :=
    (Ring.rankOverCenter_eq_rank_center S).symm.trans h
  have h2 := lift_rank_eq_of_equiv_equiv (R := Subring.center R) (R' := Subring.center S)
    (Subring.centerCongr e) e.toAddEquiv (Subring.centerCongr e).bijective
    fun r m => e.map_mul (r : R) m
  rw [hS, Cardinal.lift_natCast] at h2
  rw [Ring.rankOverCenter_eq_rank_center]
  exact Cardinal.lift_eq_nat_iff.1 h2

/-- The centre of a ring isomorphic to the skein algebra at a root of unity `ζ` of a surface of
genus `g` with `p` punctures and negative Euler characteristic is a domain, and the rank over it
is `D_ζ`: a power of the order of `ζ ^ 4`, times `2 ^ (2 g)` when `4` divides the order of `ζ`. -/
theorem isDomain_center_and_rankOverCenter_eq_of_ringEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
    [IsManifold I ∞ F] (o : Canon.ManifoldOrientation I F) {g p : ℕ}
    (hF : Surface.IsOfType F g 0 p) (hχ : (2 : ℤ) - 2 * g - p < 0) (ζ : ℂˣ)
    (hζ : IsOfFinOrder ζ) {R : Type*} [Ring R] (e : R ≃+* Canon.SkeinAlgebra o ℂ ζ) :
    IsDomain (Subring.center R) ∧ Ring.rankOverCenterB R =
      ((if 4 ∣ orderOf ζ then 2 ^ (2 * g) * orderOf (ζ ^ 4) ^ (6 * g + 2 * p - 6)
          else orderOf (ζ ^ 4) ^ (6 * g + 2 * p - 6) : ℕ) : Cardinal) := by
  obtain ⟨X, _, _, _, _, _, o₀, f, g', -, hf, hg, hgf, hfg, -, he⟩ :=
    (hF.isFiniteTypeSurface I).exists_plane_model o
  obtain ⟨φ⟩ := he ℂ ζ
  have hX : Canon.IsPuncturedClosedSurface g p X := by
    obtain ⟨S, hS, hgS, V, hV, ⟨t⟩⟩ := hF.isPuncturedClosedSurface
    exact ⟨S, hS, hgS, V, hV, ⟨Homeomorph.trans
      { toFun := f, invFun := g', left_inv := hgf, right_inv := hfg,
        continuous_toFun := hf.continuous, continuous_invFun := hg.continuous } t⟩⟩
  obtain ⟨hd, h1, h2⟩ := Canon.rankOverCenter_skeinAlgebra_proved g p hχ X hX o₀ ζ hζ
  refine isDomain_center_and_rankOverCenter_of_ringEquiv (e.trans φ.symm.toRingEquiv) hd ?_
  split_ifs with h4
  · exact h2 h4
  · exact h1 h4

/-- The rank formula for the skein algebra of a surface of finite type at a root of unity.

Route: the formula is proved in `Canon.rankOverCenter_skeinAlgebra_proved`, for surfaces with
charts in the plane and links given by curves with vector fields, and reaches every model of
the surface by `Surface.IsOfType.isFiniteTypeSurface` and
`Canon.IsFiniteTypeSurface.exists_plane_model`, and every ring isomorphic to that algebra by
`Skein.SkeinAlgebra.isDomain_center_and_rankOverCenter_eq_of_ringEquiv`.  Of what the proof of
Frohman, Kania-Bartoszyńska and Lê uses, the basis of simple diagrams is
`Canon.Skein.BandModel.exists_basis_flatLift_of_isFiniteTypeSurface`, the filtration by their
coordinates (Proposition 3.7) is `Canon.Skein.BandModel.exists_diagramData`, the central elements
of Theorem 3.5 are those of the threading `Canon.SkeinAlgebra.exists_isChebyshevThreading`, and
the count of lattice points (Lemma 2.3, Proposition 3.12) is
`Canon.StandardFaces.Data.rankOverCenter_eq_prod`, with
`Canon.StandardFaces.Data.rankOverCenter_eq_prod_of_isGraded` when `4` divides the order.
Departures: the centre is not determined first; closed surfaces are not treated apart by
Dehn–Thurston coordinates; the lower bound (Corollary 5.2) comes from a pants system
(`Canon.IsPuncturedClosedSurface.exists_pantsSystem`), whose loops satisfy cubic relations with
their partners (`Canon.Skein.exists_cubic_partners`); the algebra here, of bands in `F × ℝ`, is
identified with the algebra of framed curves by `Skein.OtherBridge.skeinAlgebraEquiv`, a step
that the source does not need; and the rank over the centre is computed as the rank of a module
over a domain, by `Ring.rankOverCenter_eq_rank_center`. -/
theorem rankOverCenter_eq_proved {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
    (o : Manifold.Orientation I F) {g p : ℕ} (hF : Surface.IsOfType F g 0 p)
    (hχ : (2 : ℤ) - 2 * g - p < 0) (ζ : ℂˣ) (hζ : IsOfFinOrder ζ) :
    IsDomain (Subring.center (SkeinModule (thickenedOrientation o) ℂ ζ)) ∧
      Ring.rankOverCenterB (SkeinModule (thickenedOrientation o) ℂ ζ) =
        ((if 4 ∣ orderOf ζ then 2 ^ (2 * g) * orderOf (ζ ^ 4) ^ (6 * g + 2 * p - 6)
          else orderOf (ζ ^ 4) ^ (6 * g + 2 * p - 6) : ℕ) : Cardinal) :=
  haveI := hF.secondCountableTopology
  haveI := hF.boundarylessManifold I
  isDomain_center_and_rankOverCenter_eq_of_ringEquiv o.toOther hF hχ ζ hζ
    (OtherBridge.skeinAlgebraEquiv ℂ ζ o (hF.finrank_eq_two I)).symm.toRingEquiv

end Skein.SkeinAlgebra
