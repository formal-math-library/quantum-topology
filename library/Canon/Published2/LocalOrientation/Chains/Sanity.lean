/-
Tests for the singular chains that represent the orientation of a manifold.
-/
import Canon.Lemmas.Duality.OrientationGenerator
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.OrientationAlong
import Canon.Lemmas.Manifold.RealFundamentalClass
import Canon.Published2.LocalOrientation.Chains

/-!
# Tests for chains that represent the orientation

* On a compact manifold the chains that represent the orientation along the interior are the
  fundamental cycles.
* Along a compact set such chains exist, and any two are homologous relative to the complement.
* At a point `x` every cycle modulo `M ∖ {x}` is homologous to exactly one multiple of a chain that
  represents the orientation.
* In Euclidean space an affine simplex represents the orientation at its inner points exactly when
  the determinant of its edge vectors is positive.
* Of the multiples of a chain that represents the orientation only the chain itself represents it.
-/

namespace Published2.LocalOrientation.ChainsSanity

open scoped Manifold
open Module CategoryTheory Simplicial Opposite AlgebraicTopology Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M} {n : ℕ}

/-- Link. A chain represents the local orientation exactly when it has the degree of the manifold
and satisfies the condition in the definition of fundamental cycles. -/
theorem represents_iff {z : singularChain M n} {x : M} :
    Represents o z x ↔ n = finrank ℝ E ∧ Manifold.IsLocalCycleAt o z x := by
  classical
  constructor
  · rintro ⟨rfl, a, b, t₀, τ, hb, ht₀, hp, hτ, hz⟩
    obtain ⟨_, ⟨w, rfl⟩, u, hu, hw⟩ := Submodule.mem_sup.1 hz
    refine ⟨rfl, a, b, t₀, τ, w, u, _, fun i k hk => ?_, ?_, ht₀, hp, hτ, hu,
      eq_sub_of_add_eq hw⟩
    · rw [hb i, (Fin.ext hk : k = i.succ)]
    · by_cases h : b.orientation = o.toFun x
      · exact Or.inl ⟨h, if_pos (by simpa using h)⟩
      · refine Or.inr ⟨?_, if_neg (by simpa using h)⟩
        rw [(Basis.orientation_ne_iff_eq_neg b _).1 (Ne.symm h)]
        exact (neg_neg b.orientation).symm
  · rintro ⟨rfl, a, b, t₀, τ, w, u, c, hb, hor, ht₀, hp, hτ, hu, hw⟩
    refine ⟨rfl, a, b, t₀, τ, fun i => hb i i.succ rfl, ht₀, hp, hτ,
      Submodule.mem_sup.2 ⟨_, ⟨w, rfl⟩, u, hu, ?_⟩⟩
    rw [hw]
    rcases hor with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [if_pos (by simpa using h), sub_add_cancel]
    · rw [if_neg (by simpa [h] using (Module.Ray.ne_neg_self (o.toFun x)).symm), sub_add_cancel]

/-- Link. The fundamental cycles of a compact oriented manifold, with or without boundary, are the
chains that represent the orientation along the interior. -/
theorem isFundamentalCycle_iff {z : singularChain M n} :
    Manifold.IsFundamentalCycle o z ↔ RepresentsAlong o (I.interior M) z := by
  rw [Manifold.isFundamentalCycle_iff, RepresentsAlong, I.compl_interior, eq_comm (a := n)]
  refine and_congr_right fun hn => and_congr_right fun _ => forall₂_congr fun x _ => ?_
  rw [represents_iff, and_iff_right hn.symm]

section Compact

variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] {K : Set M}

omit [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M] in
/-- The chains that represent the orientation along `K` are the fundamental chains of `K` for the
orientation on chains that `o` induces. -/
theorem representsAlong_iff {z : singularChain M n} (hn : n = finrank ℝ E) :
    RepresentsAlong o K z ↔
      IsOrientedFundamentalChain (fun c x => Manifold.IsLocalCycleAt o c x) K z := by
  rw [RepresentsAlong, and_iff_right hn]
  refine and_congr_right fun _ => forall₂_congr fun x _ => ?_
  rw [represents_iff, and_iff_right hn]

/-- Property. Along a compact set some chain represents the orientation. -/
theorem exists_representsAlong (o : Manifold.Orientation I M) (hE : finrank ℝ E ≠ 0)
    (hK : IsCompact K) : ∃ z : singularChain M (finrank ℝ E), RepresentsAlong o K z := by
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain (Manifold.isOrientation_isLocalCycleAt o rfl
    hE fun _ => BoundarylessManifold.isInteriorPoint) hK
  exact ⟨z, (representsAlong_iff rfl).2 hz⟩

/-- Property. Two chains that represent the orientation along a compact set `K` are in the same
class of `H_n(M, M ∖ K)`. -/
theorem homologousRel_of_representsAlong (hE : finrank ℝ E ≠ 0) (hK : IsCompact K)
    {z z' : singularChain M n} (hz : RepresentsAlong o K z) (hz' : RepresentsAlong o K z') :
    HomologousRel Kᶜ z z' := by
  obtain rfl := hz.1
  exact ((representsAlong_iff rfl).1 hz).homologousRel (Manifold.isOrientation_isLocalCycleAt o rfl
    hE fun _ => BoundarylessManifold.isInteriorPoint) hK ((representsAlong_iff rfl).1 hz')

omit [T2Space M] in
/-- Property. A chain that represents the orientation at `x` is a cycle modulo `M ∖ {x}`. -/
theorem boundary_mem_of_represents (hE : finrank ℝ E ≠ 0) {z : singularChain M n} {x : M}
    (hz : Represents o z x) :
    singularChainBoundary M n z ∈ singularChainsIn M {x}ᶜ (n - 1) := by
  obtain ⟨rfl, hz⟩ := represents_iff.1 hz
  have hO := Manifold.isOrientation_isLocalCycleAt o rfl hE fun _ =>
    BoundarylessManifold.isInteriorPoint
  obtain ⟨N, hN, z₀, hz₀, h₀⟩ := hO.exists_nhds x
  have hx := mem_of_mem_nhds hN
  obtain ⟨w, u, hu, hw⟩ := hO.homologousRel (h₀ x hx) hz
  have hww := singularChainBoundary_singularChainBoundary_succ (finrank ℝ E) w
  rw [hw, map_sub, map_sub, sub_sub, sub_eq_zero] at hww
  rw [hww]
  exact add_mem (singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 hx)) _ hz₀)
    (singularChainBoundary_mem_singularChainsIn hu)

/-- Property. A chain that represents the orientation at `x` generates `H_n(M, M ∖ {x})`: every
cycle modulo `M ∖ {x}` is homologous to one and only one of its multiples. -/
theorem existsUnique_zsmul_of_represents (hE : finrank ℝ E ≠ 0) {z c : singularChain M n} {x : M}
    (hz : Represents o z x)
    (hc : singularChainBoundary M n c ∈ singularChainsIn M {x}ᶜ (n - 1)) :
    ∃! m : ℤ, HomologousRel {x}ᶜ c (m • z) := by
  obtain ⟨rfl, hz⟩ := represents_iff.1 hz
  have hO := Manifold.isOrientation_isLocalCycleAt o rfl hE fun _ =>
    BoundarylessManifold.isInteriorPoint
  obtain ⟨m, hm⟩ := hO.exists_homologousRel_zsmul hE hz c hc
  refine ⟨m, hm, fun m' hm' => sub_eq_zero.1 (hO.eq_zero_of_homologousRel_zsmul hE hz ?_)⟩
  have h := (hm.symm.trans hm').add (HomologousRel.refl _ (-(m • z)))
  rw [add_neg_cancel, ← sub_eq_add_neg, ← sub_smul] at h
  exact h.symm

/-- Non-example. Of the multiples of a chain that represents the orientation at `x`, only the chain
itself represents it: not the zero chain, not the double, not the negative. -/
theorem represents_zsmul_iff (hE : finrank ℝ E ≠ 0) {z : singularChain M n} {x : M}
    (hz : Represents o z x) (m : ℤ) : Represents o (m • z) x ↔ m = 1 := by
  refine ⟨fun h => ?_, fun h => by rwa [h, one_smul]⟩
  obtain ⟨rfl, hz'⟩ := represents_iff.1 hz
  have hO := Manifold.isOrientation_isLocalCycleAt o rfl hE fun _ =>
    BoundarylessManifold.isInteriorPoint
  have h1 := (hO.homologousRel (represents_iff.1 h).2 hz').symm.add (HomologousRel.refl _ (-z))
  rw [add_neg_cancel] at h1
  refine sub_eq_zero.1 (hO.eq_zero_of_homologousRel_zsmul hE hz' ?_)
  rw [sub_smul, one_smul, sub_eq_add_neg]
  exact h1.symm

end Compact

section Euclidean

variable {d : ℕ}

/-- Example. In Euclidean space of positive dimension an affine simplex represents the orientation
at a point of its open interior exactly when the determinant of its edge vectors is positive. -/
theorem represents_affine_iff (a : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 1)))
    (ha : (Matrix.of fun i j : Fin (d + 1) => a j.succ i - a 0 i).det ≠ 0)
    (t : stdSimplex ℝ (Fin (d + 2))) (ht : ∀ k, 0 < t k) :
    Represents (Manifold.Orientation.euclidean (d + 1))
        (Finsupp.single (SingularSimplex.ofMap (SingularSimplex.affine a)) 1)
        (SingularSimplex.affine a t) ↔
      0 < (Matrix.of fun i j : Fin (d + 1) => a j.succ i - a 0 i).det := by
  classical
  set D := (Matrix.of fun i j : Fin (d + 1) => a j.succ i - a 0 i).det with hD
  have hn : d + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := finrank_euclideanSpace_fin.symm
  have hdet : (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis.det
      (fun j : Fin (d + 1) => a j.succ - a 0) = D := by
    rw [Basis.det_apply, hD]
    congr 1
  obtain ⟨hli, hspan⟩ := (Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis).2
    (hdet.symm ▸ ha.isUnit)
  let b := Basis.mk hli hspan.ge
  have hb : ∀ i, b i = a i.succ - a 0 := fun i => Basis.mk_apply _ _ i
  have hpos : (b.reindex (finCongr hn)).orientation =
      (Manifold.Orientation.euclidean (d + 1)).toFun (SingularSimplex.affine a t) ↔ 0 < D := by
    rw [Manifold.orientation_eq_euclidean_iff]
    simp [hb, hD, Basis.reindex_apply]
  have key : Represents (Manifold.Orientation.euclidean (d + 1))
      (Finsupp.single (SingularSimplex.ofMap (SingularSimplex.affine a)) (if 0 < D then 1 else -1))
      (SingularSimplex.affine a t) := by
    refine ⟨hn, a, b, t, SingularSimplex.ofMap (SingularSimplex.affine a), hb, ht, ?_,
      fun s => ⟨?_, ?_⟩, ?_⟩
    · rw [extChartAt_model_space_eq_id]
      rfl
    · rw [extChartAt_model_space_eq_id]
      trivial
    · rw [extChartAt_model_space_eq_id]
      exact congrArg (fun f => f s) (SingularSimplex.toMap_ofMap (SingularSimplex.affine a))
    · convert Submodule.zero_mem _
      exact sub_eq_zero.2 (congrArg _ (if_congr hpos.symm rfl rfl))
  refine ⟨fun h => ?_, fun h => by rwa [if_pos h] at key⟩
  by_contra hD0
  rw [if_neg hD0] at key
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := hn ▸ Nat.succ_ne_zero d
  have h1 := (represents_zsmul_iff hE h (-1)).1 (by rwa [Finsupp.smul_single, smul_eq_mul, mul_one])
  norm_num at h1

end Euclidean

end Published2.LocalOrientation.ChainsSanity
