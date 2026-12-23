/-
The trivial group of a diagram with fingers, from the reduction modulo two and path independence.
-/
import Canon.Lemmas.FloerApplications.Based.Sutured.NotTaut.Proofs.TailOrbit
import Canon.Lemmas.FloerApplications.Sutured.GenericPathsNear
import Canon.Lemmas.FloerApplications.Sutured.NotTaut.IntegralAcyclic
import Canon.Lemmas.FloerApplications.Sutured.PathIndependence
import Canon.Lemmas.Sutured.CountedNonneg
import Canon.Lemmas.Sutured.NotTaut.TailClass
import Canon.Sutured.Floer.Proofs.DetectionModTwo
import Canon.Sutured.Floer.Proofs.MovesInduction

/-!
# Diagrams with fingers have trivial homology

Near the complex structure each bigon beyond a crossing of a finger has one orbit of discs.  A
signed count of one orbit that is odd is plus or minus one, so at a generic path near the complex
structure the homology of a finger system is zero, for every system of orientations; as it does
not depend on the path it is zero for generic paths.

## Main results

* `FarFloer.SuturedNotTaut.signedCount_isUnit_of_cast`: one orbit and odd give a unit.
* `FarFloer.SuturedNotTaut.hasGroup_punit_of_fingerSystem`: the trivial group.
-/

noncomputable section

open Set Filter HeegaardFloer Sutured SymmetricProductSpace
open Manifold3 (circleSet)
open scoped Manifold ContDiff Topology

namespace FarFloer.SuturedNotTaut

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {E : BalancedDiagram γ} [Nonempty E.Surface]
  {T : SurfaceFloerData (range ∘ E.lower) (range ∘ E.upper)}

/-- Where the counted classes have one orbit of discs in all and the signed count reduces to the
count modulo two, the signed count is a unit. -/
theorem signedCount_isUnit_of_cast (or : T.Orientations) {J : T.Path} {x y : E.Generator}
    (hone : (⋃ φ ∈ {φ | E.IsCounted x y φ}, unparametrizedModuli 𝓘(ℝ, Fin E.size → ℂ) J.1
      (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) (x : E.SymProduct) (y : E.SymProduct)
      φ).ncard = 1)
    (hcast : (or.signedCount J.1 x y (E.IsCounted x y) : ZMod 2) =
      diskCount SymmetricProductSpace.mk (range ∘ E.lower) (range ∘ E.upper) J.1
        (x : E.SymProduct) (y : E.SymProduct) (E.IsCounted x y)) :
    IsUnit (or.signedCount J.1 x y (E.IsCounted x y)) := by
  classical
  obtain ⟨O, hO⟩ := ncard_eq_one.1 hone
  obtain ⟨φ, hφ, hOφ⟩ := mem_iUnion₂.1 (hO.ge (mem_singleton O))
  have honly : ∀ ψ, E.IsCounted x y ψ → ∀ O' ∈ unparametrizedModuli 𝓘(ℝ, Fin E.size → ℂ) J.1
      (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) (x : E.SymProduct) (y : E.SymProduct) ψ,
      O' = O := fun ψ hψ O' hO' => hO.le (mem_iUnion₂.2 ⟨ψ, hψ, hO'⟩)
  have hsum : or.signedCount J.1 x y (E.IsCounted x y) = or.diskSign J.1 φ O := by
    refine (finsum_eq_single _ φ fun ψ hψ => ?_).trans ?_
    · by_cases h : E.IsCounted x y ψ
      · rw [if_pos h]
        refine finsum_mem_eq_zero_of_forall_eq_zero fun O' hO' => absurd ?_ hψ
        exact FloerAnalysis.Stab.eq_of_mem_unparametrizedModuli (honly ψ h O' hO' ▸ hO') hOφ
      · rw [if_neg h]
    · rw [if_pos (show E.IsCounted x y φ from hφ),
        eq_singleton_iff_unique_mem.2 ⟨hOφ, honly φ hφ⟩, finsum_mem_singleton]
  have hcount : diskCount SymmetricProductSpace.mk (range ∘ E.lower) (range ∘ E.upper) J.1
      (x : E.SymProduct) (y : E.SymProduct) (E.IsCounted x y) = 1 := by
    obtain ⟨e⟩ := FloerAnalysis.Stab.nonempty_sigma_equiv (J := J.1)
      (fun ψ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1 =>
        HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ E.lower) (range ∘ E.upper) ψ 1 ∧
          E.IsCounted x y ψ)
    have hset : {O' | ∃ ψ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper))
        x.1 y.1, (HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ E.lower) (range ∘ E.upper)
          ψ 1 ∧ E.IsCounted x y ψ) ∧ O' ∈ unparametrizedModuli 𝓘(ℝ, Fin E.size → ℂ) J.1
          (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1 ψ} = {O} :=
      eq_singleton_iff_unique_mem.2 ⟨⟨φ, ⟨(hφ.1 1).2 rfl, hφ⟩, hOφ⟩,
        fun O' ⟨ψ, hψ, hO'⟩ => honly ψ hψ.2 O' hO'⟩
    have hfin := @Finite.of_equiv _ _ (hset ▸ finite_singleton O).to_subtype e.symm
    refine (FloerAnalysis.HatDifferential.diskCount_eq_natCard hfin).trans
      ((congrArg Nat.cast (Nat.card_congr e)).trans ?_)
    rw [Nat.card_coe_set_eq]
    exact (congrArg (fun s : Set _ => (s.ncard : ZMod 2)) hset).trans (by simp)
  rw [hcount, hsum] at hcast
  rw [hsum]
  have hne : or.diskSign J.1 φ O ≠ 0 := fun h => by simp [h] at hcast
  rw [CoherentOrientation.diskSign] at hne ⊢
  split_ifs at hne ⊢
  exacts [isUnit_one, isUnit_one.neg, absurd rfl hne]

/-- **A finger system has the trivial group**, once the signed counts reduce to those modulo two
and each system has one group for generic paths. -/
theorem hasGroup_punit_of_fingerSystem (hpath : FarFloer.Sutured.HasPathIndependence γ)
    (hred : FarFloer.Sutured.HasReductionModTwo γ) {Pl Pu : Finset (Fin E.size)}
    (F : FingerSystem E Pl Pu) (hE : E.IsAdmissible)
    (hχ : ∀ C, AlgebraicTopology.eulerCharacteristic ↥(F.piece C) +
      pieceEnds E.lower F.source Pl Pu (F.piece C) ≤ 0)
    (hdefect : ∀ x y f μ, E.IsClassDomain x y f μ → ∀ C,
      F.defect (x : E.SymProduct) C = F.defect (y : E.SymProduct) C)
    (hindex : ∀ x f μ, E.IsClassDomain x x f μ → ∀ m : Fin F.count → ℤ,
      (∀ p ∉ circleSet E.lower ∪ circleSet E.upper, f p = ∑ C, m C * F.dom C p) →
        μ = ∑ C, m C * F.pieceIndex (x : E.SymProduct) C) :
    FarFloer.Sutured.HasGroup PUnit E := by
  intro _ T or
  have hsize : 0 < E.size := by
    have h1 := Pl.card_le_univ
    have h2 := Pu.card_le_univ
    have h3 := F.size_lt
    simp only [Fintype.card_fin] at h1 h2
    omega
  obtain ⟨K₀, hK₀, hV₀, hout₀⟩ := E.exists_compact_inner T
  set K := K₀ ∪ ⋃ k, F.chart k '' closedFingerStrip
  have hK : IsCompact K := hK₀.union (isCompact_iUnion fun k =>
    isCompact_closedStrip.image_of_continuousOn
      ((F.isDisc k).contMDiffOn.continuousOn.mono closedStrip_subset_fingerBox))
  have hVK : ∀ x : E.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ T.nearDiagonal :=
    fun x ⟨a, ha, haK⟩ => hV₀ x ⟨a, ha, fun h => haK (Or.inl h)⟩
  have hout : ∀ p ∉ K, p ∉ circleSet E.lower ∪ circleSet E.upper → p ∈ E.outerRegions :=
    fun p hp => hout₀ p fun h => hp (Or.inl h)
  obtain ⟨C⟩ := E.exists_capping hK
  have hstrip : ∀ k, F.chart k '' closedFingerStrip ⊆ C.map.source := fun k =>
    ((subset_iUnion (fun i => F.chart i '' closedFingerStrip) k).trans subset_union_right).trans
      C.subset_source
  obtain ⟨A, _, hA⟩ := hpath E hE T or
  obtain ⟨J, L, hJL, ⟨⟨e⟩, hcast, hdd⟩, hL⟩ := (hA.and (hred E hE T or)).exists_near
    (FarFloer.Based.eventually_ncard_tail_eq_one C hK hVK F.toFingerPush hsize hout hstrip)
  have : Subsingleton (T.homology J or univ) :=
    subsingleton_homology F T J or hχ hdefect hindex
      (fun x y C _ ht hx hy => F.toFingerPush.isClassDomain_tail x y C ht hx hy)
      (fun x y C t ht hx hy h =>
        signedCount_isUnit_of_cast or (hL J hJL x y C t ht hx hy h) (hcast x y))
      (fun _ _ _ _ hne _ hf _ hp => E.domain_nonneg J hne hf hp) hdd
  have hsub : Subsingleton A := e.symm.toEquiv.subsingleton
  exact hA.mono fun _ ⟨e'⟩ =>
    ⟨e'.trans
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }⟩

end FarFloer.SuturedNotTaut

end
