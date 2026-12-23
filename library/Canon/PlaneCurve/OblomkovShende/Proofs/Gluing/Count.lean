/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Orbit.Pieces
import Canon.PlaneCurve.OblomkovShende.Proofs.Gluing.GluedPieces

/-!
# The types of the ideals of a union with a deep branch

The ideals of colength `l` of `W (y ^ N - x)` split by the order `j` on the branch, the orbit
piece of the ideal `J` of `W` of colength `l - j` and the type of the covector.  So the series
of types of the union is the sum over `j` of `Q ^ j` times the orbit series of the weighted
types of the covectors.

## Main results

* `SkeinStructure.PlaneCurve.Gluing.coeff_typeSeries_mul_branchEq`.
-/

open Set Module Polynomial
open SkeinStructure.Constructible
open SymmetricFunction (complete)

noncomputable section

namespace SkeinStructure.PlaneCurve.Gluing

variable {W : Polynomial (PowerSeries ℂ)} {N : ℕ}

/-- An ideal frame gives a frame in the window. -/
theorem isFrame_of_idealFrame (hW : W.Monic)
    (hX : W.map PowerSeries.constantCoeff = Polynomial.X ^ W.natDegree) {m : ℕ}
    {M : Submodule ℂ (Fin (m + 1) × Fin W.natDegree → ℂ)} (hM : M ∈ idealSubspaces W m)
    {g : Matrix (Fin (m + 1) × Fin W.natDegree) (Fin W.natDegree) ℂ}
    {φ : Matrix (Fin W.natDegree) (Fin (m + 1) × Fin W.natDegree) ℂ}
    {a : End ℂ (Fin W.natDegree → ℂ)} {η : Dual ℂ (Fin W.natDegree → ℂ)}
    (h : IdealFrame W m M g φ a η) : IsFrame W M φ.toLin' a η where
  monic := hW
  map_eq := hX
  mem := hM
  surjOn c := ⟨_, h.mem c, by
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, h.leftInverse, Matrix.one_mulVec]⟩
  apply_eq_zero_iff := h.map_eq_zero_iff
  apply_mulY := h.map_mulY
  apply_topCoeff := h.map_topCoeff

/-- **The types of the union with a deep branch.** -/
theorem coeff_typeSeries_mul_branchEq (hW : W.Monic)
    (hX : W.map PowerSeries.constantCoeff = Polynomial.X ^ W.natDegree)
    (hN : 2 * W.natDegree < N) (l : ℕ) :
    PowerSeries.coeff l (typeSeries (W * branchEq N)) =
      ∑ j ∈ Finset.range (l + 1),
        PowerSeries.coeff (l - j) (orbitSeries (nilFibreValue N j) W) := by
  classical
  have hN' : W.natDegree < N := by omega
  choose K P a η g Φ hU hd hP hg hΦ hframe using
    fun j : Fin (l + 1) => exists_orbitPieces W hW (l - j)
  have hmem : ∀ {j k M}, M ∈ P j k → M ∈ idealSubspaces W (l - j) := fun hM =>
    (hU _).ge (mem_iUnion.2 ⟨_, hM⟩)
  have hF : ∀ (j : Fin (l + 1)) k, ∀ M ∈ P j k,
      IsFrame W M (Φ j k (subspaceCoord M)).toLin' (a j k) (η j k) := fun j k M hM =>
    isFrame_of_idealFrame hW hX (hmem hM) (hframe j k M hM)
  -- the pieces of the union
  let ι := (j : Fin (l + 1)) × Fin (K j) × {x // x ∈ typeSet (W.natDegree + N)}
  let Θ : ι → Set (Fin W.natDegree × Bool → ℝ) := fun p =>
    covectorStratum (a p.1 p.2.1) (η p.1 p.2.1) N p.1 p.2.2.1
  let S : ι → Set (Submodule ℂ (Fin (l + 1) × Fin (W * branchEq N).natDegree → ℂ)) := fun p =>
    gluedPiece W N (by omega) l p.1 (P p.1 p.2.1) (Φ p.1 p.2.1) (a p.1 p.2.1) (Θ p)
  have hchi : ∀ p : ι, IsConstructible (subspaceCoord '' S p) ∧
      subspaceChi (S p) = subspaceChi (P p.1 p.2.1) * chi (Θ p) := fun p => by
    rcases (P p.1 p.2.1).eq_empty_or_nonempty with h | ⟨M, hM⟩
    · have hS : S p = ∅ := eq_empty_of_forall_notMem fun U ⟨M, hM, _⟩ => by simp [h] at hM
      rw [hS, h]
      simp [subspaceChi, chi_empty, isConstructible_empty]
    · exact subspaceChi_gluedPiece hN' (Nat.sub_add_cancel (Nat.le_of_lt_succ p.1.isLt))
        (hP _ _) (hΦ _ _) (hF _ _)
        (isConstructible_covectorStratum (hF _ _ M hM).pow_natDegree_eq_zero _ _ _ _)
        fun z hz => hz.1
  -- disjoint
  have hdisj : Pairwise fun p q => Disjoint (S p) (S q) := by
    rintro ⟨j, k, x⟩ ⟨j', k', x'⟩ hne
    refine disjoint_left.2 fun U hU₁ hU₂ => hne ?_
    obtain ⟨M, hM, z, hz, e⟩ := hU₁
    obtain ⟨M', hM', z', hz', e'⟩ := hU₂
    obtain rfl : j = j' := Fin.ext <| (hF _ _ M hM).order_eq_of_gluedSubspace_eq hN'
      hz.1 (Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)) (hF _ _ M' hM') hz'.1
      (Nat.sub_add_cancel (Nat.le_of_lt_succ j'.isLt)) (e.symm.trans e')
    have hl := Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)
    obtain rfl : M = M' := by
      rw [← (hF _ _ M hM).map_windowRed_gluedSubspace hN' hz.1 hl,
        ← (hF _ _ M' hM').map_windowRed_gluedSubspace hN' hz'.1 hl, ← e, ← e']
    obtain rfl : k = k' := by
      by_contra hk
      exact disjoint_left.1 (hd j hk) hM hM'
    have hθ : covectorOfCoord z = covectorOfCoord z' :=
      (hF _ _ M hM).covector_eq_of_gluedSubspace_eq hN' hz.1 hl hz'.1 (e.symm.trans e')
    obtain rfl : x = x' := Subtype.ext (hz.2.symm.trans (hθ ▸ hz'.2))
    rfl
  -- everything
  have hcover : idealSubspaces (W * branchEq N) l = ⋃ p, S p := by
    refine Subset.antisymm (fun U hU' => ?_) (iUnion_subset fun p U hUp => ?_)
    · obtain ⟨m, t, M, hmt, hM, hglue⟩ := exists_gluedSubspace_eq hW hX hN' hU'
      obtain rfl : m = l - t := by omega
      obtain ⟨k, hk⟩ := mem_iUnion.1 ((hU ⟨t, by omega⟩).le hM)
      obtain ⟨θ, hθ, hU''⟩ := hglue _ _ _ (hF ⟨t, by omega⟩ k M hk)
      refine mem_iUnion.2 ⟨⟨⟨t, by omega⟩, k,
        ⟨_, blockProd_extensionOp_mem (a ⟨t, by omega⟩ k) θ N⟩⟩, M, hk, coordOfCovector θ, ?_, ?_⟩
      · show _ ∧ _
        rw [covectorOfCoord_coordOfCovector]
        exact ⟨hθ, rfl⟩
      · rw [covectorOfCoord_coordOfCovector]
        exact hU''
    · obtain ⟨M, hM, z, hz, rfl⟩ := hUp
      exact (hF _ _ M hM).gluedSubspace_mem hN' hz.1
        (Nat.sub_add_cancel (Nat.le_of_lt_succ p.1.isLt))
  -- sum
  let e := (Fintype.equivFin ι).symm
  rw [typeSeries, orbitSeries, PowerSeries.coeff_mk,
    subspaceSum_eq_sum (fun i => S (e i)) (fun i => (e i).2.2.1) (fun i => (hchi _).1)
      (fun i i' h => hdisj fun h' => h (e.injective h'))
      (hcover.trans (e.surjective.iUnion_comp S).symm) fun i U hUi => ?_,
    e.sum_comp fun p : ι => subspaceChi (S p) • (p.2.2.1 : MvPolynomial ℕ ℤ)]
  swap
  · obtain ⟨M, hM, z, hz, rfl⟩ := hUi
    exact ((hF _ _ M hM).idealValue_gluedSubspace hN hz.1
      (Nat.sub_add_cancel (Nat.le_of_lt_succ (e i).1.isLt)) _).trans hz.2
  rw [← Fin.sum_univ_eq_sum_range fun j : ℕ =>
    PowerSeries.coeff (l - j) (orbitSeries (nilFibreValue N j) W), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [orbitSeries, PowerSeries.coeff_mk, subspaceSum_eq_sum (P j)
    (fun k => nilFibreValue N j W.natDegree (a j k) (η j k)) (hP j) (hd j) (hU j)
    fun k M hM => (hframe j k M hM).idealValue_eq hW (hmem hM) (nilFibreValue_conj N j),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases (P j k).eq_empty_or_nonempty with h | ⟨M, hM⟩
  · have h0 : subspaceChi (P j k) = 0 := by simp [h, subspaceChi, chi_empty]
    rw [h0, zero_smul]
    exact Finset.sum_eq_zero fun x _ => by rw [(hchi ⟨j, k, x⟩).2, h0, zero_mul, zero_smul]
  · rw [nilFibreValue, if_pos (hF j k M hM).pow_natDegree_eq_zero, fibreValue, Finset.smul_sum,
      ← Finset.sum_coe_sort (typeSet (W.natDegree + N))]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [(hchi ⟨j, k, x⟩).2, mul_smul]

end SkeinStructure.PlaneCurve.Gluing

end
