import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.DisjointCurves
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.CrossingSwitch
import Canon.Other.Proofs.Lemmas.Skein.Diagram.Product
import Canon.Other.Proofs.Lemmas.Skein.Generation
import Canon.Other.Proofs.Lemmas.Skein.ThreadedBasis.InteriorPush
import Canon.Other.Proofs.Skein.ChebyshevFrobenius

/-!
# Threaded even skeins

Any simple closed curve is isotopic to one transverse to all components of a simple diagram: the
components are made transverse one at a time by moving a parallel of the component onto it away
from the others. A threaded simple curve commutes with a transverse one up to the sign `ζ^(2N)` to
the number of their common points, so the Chebyshev–Frobenius homomorphism takes even skeins to
central elements as soon as `ζ^(4N) = 1`.
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] (o : ManifoldOrientation (𝓡 2) F)

include o in
/-- A simple closed curve is isotopic to one transverse to all components of a given diagram. -/
theorem SimpleDiagram.exists_isIsotopic_isTransverse (D : SimpleDiagram (𝓡 2) F)
    (β : SimpleClosedCurve (𝓡 2) F) :
    ∃ β' : SimpleClosedCurve (𝓡 2) F,
      β.IsIsotopic β' ∧ ∀ i, (D.component i).IsTransverse β' := by
  classical
  suffices key : ∀ s : Finset (Fin D.numComponents), ∃ β' : SimpleClosedCurve (𝓡 2) F,
      β.IsIsotopic β' ∧ ∀ i ∈ s, (D.component i).IsTransverse β' by
    obtain ⟨β', h, ht⟩ := key Finset.univ
    exact ⟨β', h, fun i => ht i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨β, .refl β, fun i hi => absurd hi (by simp)⟩
  | @insert i s hi ih =>
    obtain ⟨β₁, hβ₁, ht⟩ := ih
    set U : Set F := (⋃ j : {j // j ≠ i}, (D.component j).range)ᶜ with hUdef
    have hU : IsOpen U :=
      (isClosed_iUnion_of_finite fun j : {j // j ≠ i} =>
        (D.component j).isCompact_range.isClosed).isOpen_compl
    have hiU : (D.component i).range ⊆ U := fun x hx hx' => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
      exact disjoint_left.1 (D.disjoint (Ne.symm j.2)) hx hj
    obtain ⟨e, he, hcore, heU⟩ := exists_annularBand_subset o hU hiU
    obtain ⟨r, -, -, hr⟩ := he.exists_isTransverse_parallel (fun _ : Unit => β₁) zero_lt_one
      finite_empty
    obtain ⟨h, hh, hmove⟩ := exists_isIsotopicToIdIn_parallel o hU he heU r 0
    have hT : IsTwistGenerated (𝓡 2) h := .of_isotopy hh.isCompactlyIsotopicToId
    have hfix : ∀ x ∉ U, h x = x := fun x => hh.apply_of_notMem
    obtain ⟨Φ, hΦ, -, hΦ0, hΦ1, -⟩ := hh
    let push : ℝ → SimpleClosedCurve (𝓡 2) F := fun t =>
      β₁.map (Φ t).contMDiff (Φ t).injective
        fun x => ((Φ t).mfderivToContinuousLinearEquiv (by simp) x).injective
    have hpush : (push 1).toFun = h ∘ β₁.toFun := by
      funext t
      exact congrFun hΦ1 (β₁ t)
    refine ⟨push 1, hβ₁.trans ⟨push, hΦ.comp (contMDiff_fst.prodMk
      (β₁.contMDiff_toFun.comp contMDiff_snd)), funext fun t => hΦ0 _, rfl⟩, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj'
    · refine (hr ()).map hT (funext fun t => ?_) hpush
      rw [← hcore]
      exact (hmove t).symm
    · refine (ht j hj').map hT (funext fun t => (hfix _ fun hx => hx ?_).symm) hpush
      exact mem_iUnion.2 ⟨⟨j, fun e => hi (e ▸ hj')⟩, t, rfl⟩

omit [T2Space F] in
/-- Transposing past a product, one factor at a time, costs the product of the factors. -/
private lemma mul_prod_ofFn_eq_smul {R B : Type*} [CommRing R] [Ring B] [Algebra R B] {b : B}
    {c : R} :
    ∀ {n : ℕ} {x : Fin n → B} {m : Fin n → ℕ}, (∀ i, b * x i = c ^ m i • (x i * b)) →
      b * (List.ofFn x).prod = c ^ (∑ i, m i) • ((List.ofFn x).prod * b)
  | 0, x, m, _ => by simp
  | n + 1, x, m, h => by
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, pow_add, ← mul_assoc, h 0,
      smul_mul_assoc, mul_assoc (x 0), mul_prod_ofFn_eq_smul (fun i => h i.succ), mul_smul_comm,
      smul_smul, ← mul_assoc]

/-- The Chebyshev–Frobenius homomorphism takes even skeins to central elements when
`ζ ^ (4 * N) = 1`, in particular when `N` is the order of `ζ ^ 4`. -/
theorem IsChebyshevThreading.map_evenSkeins_mem_center {ε ζ : ℂˣ} {N : ℕ}
    {Ch : SkeinAlgebra o ℂ ε →ₐ[ℂ] SkeinAlgebra o ℂ ζ} (hCh : IsChebyshevThreading N Ch)
    (hζ : (ζ : ℂ) ^ (4 * N) = 1) :
    ∀ x ∈ evenSkeins o ℂ ε, Ch x ∈ Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | zero => simp [map_zero]
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Subalgebra.smul_mem _ hx r
  | mem x hx =>
  obtain ⟨D, hD, rfl⟩ := hx
  -- it is enough to commute with the simple curves
  suffices hgen : ∀ β : SimpleClosedCurve (𝓡 2) F,
      SkeinAlgebra.mk o ℂ ζ β.flatLift * Ch (SkeinAlgebra.mk o ℂ ε D.flatLift) =
        Ch (SkeinAlgebra.mk o ℂ ε D.flatLift) * SkeinAlgebra.mk o ℂ ζ β.flatLift by
    refine Subalgebra.mem_center_iff.2 fun y => ?_
    have hy : y ∈ Algebra.adjoin ℂ (range fun γ : SimpleClosedCurve (𝓡 2) F =>
        SkeinAlgebra.mk o ℂ ζ γ.flatLift) := by
      rw [SkeinAlgebra.adjoin_simpleClosedCurve_eq_top o ℂ ζ finrank_euclideanSpace_fin]
      trivial
    induction hy using Algebra.adjoin_induction with
    | mem y hy => obtain ⟨β, rfl⟩ := hy; exact hgen β
    | algebraMap r => exact Algebra.commutes r _
    | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
    | mul a b _ _ ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  intro β
  obtain ⟨β', hββ', ht⟩ := D.exists_isIsotopic_isTransverse o β
  rw [SkeinAlgebra.mk_eq_of_isIsotopic o ℂ ζ hββ'.flatLift, D.mk_flatLift_eq_prod o ℂ ε,
    map_list_prod, List.map_ofFn]
  have hc : (ζ : ℂ) ^ (2 * N) * (ζ : ℂ) ^ (2 * N) = 1 := by
    rw [← pow_add, ← hζ]; ring_nf
  have hi : ∀ i, SkeinAlgebra.mk o ℂ ζ β'.flatLift * (⇑Ch ∘ fun j =>
      SkeinAlgebra.mk o ℂ ε (D.component j).flatLift) i =
      ((ζ : ℂ) ^ (2 * N)) ^ ((D.component i).range ∩ β'.range).ncard •
        ((⇑Ch ∘ fun j => SkeinAlgebra.mk o ℂ ε (D.component j).flatLift) i *
          SkeinAlgebra.mk o ℂ ζ β'.flatLift) := fun i => by
    rw [comp_apply, show Ch (SkeinAlgebra.mk o ℂ ε (D.component i).flatLift) =
      aeval (SkeinAlgebra.mk o ℂ ζ (D.component i).flatLift) (Chebyshev.C ℂ (N : ℤ)) from hCh _]
    exact SkeinAlgebra.skein_mul_aeval_flatLift finrank_euclideanSpace_fin hc
      (Skein.canPassThrough_chebyshev _ hζ) (ht i)
  have hsum : ∑ i, ((D.component i).range ∩ β'.range).ncard =
      (D.support ∩ β'.range).ncard := by
    rw [SimpleDiagram.support, iUnion_inter,
      ncard_iUnion_of_finite (fun i => finite_inter_range o (ht i))
        fun i j hij => (D.disjoint hij).mono inter_subset_left inter_subset_left,
      finsum_eq_sum_of_fintype]
  obtain ⟨k, hk⟩ := hD β' ht
  rw [mul_prod_ofFn_eq_smul hi, hsum, hk, pow_add, ← mul_pow, hc, one_pow, one_smul]

end Canon

end
