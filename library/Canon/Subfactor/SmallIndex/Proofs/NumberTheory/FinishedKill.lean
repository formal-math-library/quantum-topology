import Canon.Lemmas.TopologicalTheories.Subfactor.NumberTheory.IntervalCertificate
import Canon.Lemmas.TopologicalTheories.Subfactor.NumberTheory.IrreducibleModPrime
import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Prefix
import Canon.Lemmas.SmallIndexSubfactors.NumberTheory.EigenCertificate
import Canon.Lemmas.SmallIndexSubfactors.NumberTheory.IntegralWeights
import Canon.Lemmas.SmallIndexSubfactors.NumberTheory.IrreducibleCheck
import Canon.Lemmas.SmallIndexSubfactors.NumberTheory.SmallDegree
import Canon.Lemmas.Subfactor.Gap.Graded
import Canon.Subfactor.SmallIndex.Proofs.NumberTheory.GlobalDimension
import Canon.Subfactor.SmallIndex.Proofs.TenOfParts

/-!
# Finished graphs excluded by number theory

A closed state is the whole principal graph. A certificate gives its squared modulus as a root of
a polynomial, a sum of squared weights as a polynomial in it, and the polynomial of that sum.
The graph is impossible if one squared weight is no algebraic integer, or if the even sum, the
dimension of the fusion category of even bimodules, is no d-number.

## Main definitions

* `SmallIndexSubfactors.FinishedCertificate`: the data.
* `FarTopology.Subfactor.intervalKill`: the check for squared moduli in an interval.
* `SmallIndexSubfactors.finishedKill`: the check for the interval `(4, 5)`.

## Main results

* `FarTopology.Subfactor.exists_equiv_of_closedState`: a closed state is the whole graph.
* `FarTopology.Subfactor.false_of_intervalKill`, `SmallIndexSubfactors.false_of_finishedKill`: no
  realised lattice has such a graph.
-/

open Polynomial Subfactor.Gap SmallIndexSubfactors.Enumeration

universe u

namespace SmallIndexSubfactors

/-- The data of a certificate: the modulus (`base`, `y`, `e`, `cofactor`, `f`), a sum of squared
weights (`D`, `g`, `q`, `u`, `v`, `r`) and its polynomial (`p`, `h`, `hq`). `index` is the vertex
whose weight is no algebraic integer, if `integrality` holds, and otherwise the failing
coefficient. -/
structure FinishedCertificate where
  /-- The position of the base. -/
  base : ℕ
  /-- The vector of polynomials in the modulus. -/
  y : List (List ℤ)
  /-- The multiplicity of the eigenvalue `0`. -/
  e : ℕ
  /-- The factor without roots in the interval. -/
  cofactor : List ℤ
  /-- The polynomial of the squared modulus. -/
  f : List ℤ
  /-- The denominator of the sum. -/
  D : ℤ
  /-- The numerator of the sum. -/
  g : List ℤ
  /-- The quotient of the identity of the sum. -/
  q : List ℤ
  /-- The Bezout coefficient of the value at the base. -/
  u : List ℤ
  /-- The Bezout coefficient of `f(t ^ 2)`. -/
  v : List ℤ
  /-- The Bezout constant. -/
  r : ℤ
  /-- The prime modulo which `h` has no root. -/
  p : ℕ
  /-- The polynomial of the sum. -/
  h : List ℤ
  /-- The quotient showing that `h` vanishes at the sum. -/
  hq : List ℤ
  /-- The choice of the test. -/
  integrality : Bool
  /-- The vertex or the coefficient of the test. -/
  index : ℕ

/-- The positions of the even depths of rows `T`. -/
def evenPositions (T : List (List (List ℕ))) : List ℕ :=
  (List.range (pieceLabels T).length).filter fun i =>
    decide (((pieceLabels T).getD i (1, 0)).1 % 2 = 0)

/-- The check of a certificate on the rows `T` of a closed state, for squared moduli between `a`
and `b`. -/
def _root_.FarTopology.Subfactor.intervalKill (a b : ℤ) (T : List (List (List ℕ)))
    (C : FinishedCertificate) : Bool :=
  endsEmpty T && ((pieceLabels T).getD C.base (1, 0)).1 == 0 &&
    (signCheck a b C.cofactor && decide (C.base < (pieceMatrix T).length) &&
      FarTopology.Subf.eigenCheck (pieceMatrix T) C.y C.base
        (List.replicate C.e 0 ++ mulCoeffs (expandSq C.cofactor) (expandSq C.f))) &&
      if C.integrality then
        noRootModCheck C.p C.h && decide (C.index < (pieceLabels T).length) &&
          scaledRootCheck C.f C.g C.D C.h C.hq &&
          C.h.any (fun c => c % C.h.getD (C.h.length - 1) 0 != 0) &&
          weightSumCheck C.y C.base C.f [C.index] C.D C.g C.q C.u C.v C.r
      else (irreducibleCheck C.h C.p || FarTopology.Subf.irreducibleModCheck C.h [C.p]) &&
        dNumberFailCheck C.f C.g C.D C.h C.hq C.index &&
        weightSumCheck C.y C.base C.f (evenPositions T) C.D C.g C.q C.u C.v C.r

/-- The check of a certificate on the rows `T` of a closed state of squared modulus in
`(4, 5)`. -/
def finishedKill (T : List (List (List ℕ))) (C : FinishedCertificate) : Bool :=
  FarTopology.Subfactor.intervalKill 4 5 T C

/-- The even positions are those of the vertices at even depths. -/
theorem map_val_filter_even_eq {T : List (List (List ℕ))} {k : ℕ}
    (hk : (pieceLabels T).length = k) (dep : Fin k → ℕ)
    (hdep : ∀ i : Fin k, dep i = ((pieceLabels T).getD i (1, 0)).1) :
    (Finset.univ.filter fun i : Fin k => Even (dep i)).val.map Fin.val =
      (evenPositions T : Multiset ℕ) := by
  have h : (Finset.univ.filter fun i : Fin k => Even (dep i)).map Fin.valEmbedding =
      (Finset.range k).filter fun i => ((pieceLabels T).getD i (1, 0)).1 % 2 = 0 := by
    ext n
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
      Fin.valEmbedding_apply]
    refine ⟨fun ⟨i, hi, hin⟩ => ?_, fun ⟨hn, hn'⟩ => ⟨⟨n, hn⟩, ?_, rfl⟩⟩
    · subst hin
      exact ⟨i.isLt, hdep i ▸ Nat.even_iff.1 hi⟩
    · rw [hdep]
      exact Nat.even_iff.2 hn'
  refine (congrArg Finset.val h).trans ?_
  subst hk
  rw [Finset.filter_val, Finset.range_val, ← Multiset.coe_range, Multiset.filter_coe,
    evenPositions]

variable {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **The vertices of a closed state are those of the whole graph.** The positions of the rows of
a closed state recorded from the even depth `m`, with the chain in front, number the vertices,
with their depths and edges, and the only position of depth `0` is that of the base. -/
theorem _root_.FarTopology.Subfactor.exists_equiv_of_closedState (hst : L.IsStandard)
    {D : DepthMatching L.wgraph L.dual.wgraph} {m : ℕ} {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (hs : IsTruncationFrom D m lv lv' s) {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf (m + 1) c)
    (hc' : L.dual.wgraph.IsChainOf (m + 1) c') {T : List (List (List ℕ))}
    (hT : T = (chainState m ++ s).map LevelUnits.leftRows) {b : ℕ}
    (hend : endsEmpty T = true) (hbase : ((pieceLabels T).getD b (1, 0)).1 = 0) :
    ∃ φ : Fin (pieceMatrix T).length ≃ L.PrincipalVertex,
      (∀ i, L.wgraph.depth (φ i) = ((pieceLabels T).getD i (1, 0)).1) ∧
      (∀ i j, nearAdj L.wgraph (φ i) (φ j) = ((pieceMatrix T).getD i []).getD j 0) ∧
      (φ.symm L.wgraph.base : ℕ) = b := by
  classical
  obtain ⟨l, l', ht⟩ := hs.exists_chainState_append hc hc'
  have hG := L.isGraded_wgraph hst
  have hrows : ∀ i, i < T.length → T.getD i [] = (l (i + 1)).map (levelRow L.wgraph (l i)) :=
    fun i hi => by
      have hi' : i < (chainState m ++ s).length := by rwa [hT, List.length_map] at hi
      rw [List.getD_eq_getElem _ _ hi]
      simp only [hT, List.getElem_map]
      exact (ht.describes i hi').rows_eq.1
  have hlv : ∀ i, i ≤ T.length → IsLevelList L.wgraph i (l i) := fun i hi => by
    simpa using ht.isLevelList_left i (by rwa [hT, List.length_map] at hi)
  obtain ⟨φ, hφ, hadj⟩ := exists_equiv_pieceLabels hG l ht.length_left hlv hrows
    (depth_le_of_endsEmpty hG l hlv hrows hend)
  have hlen : (pieceMatrix T).length = (pieceLabels T).length := List.length_map _
  let φ' : Fin (pieceMatrix T).length ≃ L.PrincipalVertex := (finCongr hlen).trans φ
  have hdep : ∀ i, L.wgraph.depth (φ' i) = ((pieceLabels T).getD i (1, 0)).1 := fun i => by
    change L.wgraph.depth (φ (finCongr hlen i)) = _
    rw [(hφ _).2, List.getD_eq_getElem _ _ (lt_of_lt_of_eq i.isLt hlen)]
    rfl
  have hA : ∀ i j, nearAdj L.wgraph (φ' i) (φ' j) = ((pieceMatrix T).getD i []).getD j 0 :=
    fun i j => by
      change nearAdj L.wgraph (φ (finCongr hlen i)) (φ (finCongr hlen j)) = _
      rw [hadj, List.getD_eq_getElem _ _ i.isLt]
      simp only [pieceMatrix, List.getElem_map]
      rw [List.getD_eq_getElem _ _ (by simpa using lt_of_lt_of_eq j.isLt hlen),
        List.getElem_map]
      rfl
  have hb : b < (pieceMatrix T).length := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by omega)] at hbase
    exact absurd hbase Nat.one_ne_zero
  have hφb : φ'.symm L.wgraph.base = ⟨b, hb⟩ :=
    φ'.symm_apply_eq.2 (hG.eq_base _ ((hdep _).trans hbase)).symm
  exact ⟨φ', hdep, hA, by rw [hφb]⟩

/-- **A certified finished graph does not occur.** If a state recorded from the even depth `m`
of a realised standard lattice of squared modulus between `a` and `b`, behind a chain of both
graphs, has rows that pass a certificate with the chain in front, there is no such lattice. -/
theorem _root_.FarTopology.Subfactor.false_of_intervalKill (hst : L.IsStandard)
    (hR : IsRealised.{u} L)
    {a b : ℤ} (ha : (a : ℝ) < L.modulus ^ 2) (hab : L.modulus ^ 2 < b)
    {D : DepthMatching L.wgraph L.dual.wgraph} {m : ℕ} {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (hs : IsTruncationFrom D m lv lv' s) {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf (m + 1) c)
    (hc' : L.dual.wgraph.IsChainOf (m + 1) c') {C : FinishedCertificate}
    (hkill : FarTopology.Subfactor.intervalKill a b
      ((chainState m ++ s).map LevelUnits.leftRows) C = true) : False := by
  classical
  set T := (chainState m ++ s).map LevelUnits.leftRows with hT
  have hG := L.isGraded_wgraph hst
  simp only [FarTopology.Subfactor.intervalKill, Bool.and_eq_true, beq_iff_eq] at hkill
  obtain ⟨⟨⟨hend, hbase⟩, ⟨hsign, -⟩, hmod⟩, htest⟩ := hkill
  obtain ⟨φ', hdep, hA, hφb⟩ := FarTopology.Subfactor.exists_equiv_of_closedState
    hst hs hc hc' hT hend hbase
  have hlen : (pieceMatrix T).length = (pieceLabels T).length := List.length_map _
  obtain ⟨hα, hw⟩ := FarTopology.Subf.aeval_sq_eq_zero_of_eigenCheck hG φ' hA
    hφb L.modulus_pos.ne' ha hab hsign hmod
  have hαC : aeval ((L.modulus ^ 2 : ℝ) : ℂ) (coeffPoly C.f) = 0 := by
    rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, hα, map_zero]
  have htoC : ∀ (S : ℝ), (C.D : ℝ) * S = aeval (L.modulus ^ 2) (coeffPoly C.g) →
      (C.D : ℂ) * (S : ℂ) = aeval ((L.modulus ^ 2 : ℝ) : ℂ) (coeffPoly C.g) := fun S hS => by
    rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, ← hS, map_mul, map_intCast]
  have hfin : L.HasFiniteDepth := Finite.of_equiv _ φ'
  split_ifs at htest with hint
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at htest
    obtain ⟨⟨⟨⟨hirr, hi⟩, hroot⟩, hndvd⟩, hsum⟩ := htest
    let i : Fin (pieceMatrix T).length := ⟨C.index, hlen ▸ hi⟩
    have h1 := mul_sum_sq_wt_eq_of_weightSumCheck ({i} : Finset (Fin (pieceMatrix T).length))
      (fun j => L.wgraph.wt (φ' j)) Fin.val hα (fun j _ => hw j) (S := [C.index])
      (by simp [i]) hsum
    rw [Finset.sum_singleton] at h1
    refine not_isIntegral_of_noRootModCheck hirr hndvd
      (aeval_eq_zero_of_scaledRootCheck hroot hαC (htoC _ h1)) ?_
    exact ((isIntegral_traceWeight hst hfin (φ' i)).pow 2).algebraMap
  · simp only [Bool.and_eq_true] at htest
    obtain ⟨⟨hirr, hd⟩, hsum⟩ := htest
    have h1 := mul_sum_sq_wt_eq_of_weightSumCheck
      (Finset.univ.filter fun i => Even (L.wgraph.depth (φ' i)))
      (fun j => L.wgraph.wt (φ' j)) Fin.val hα (fun j _ => hw j) (S := evenPositions T)
      (map_val_filter_even_eq hlen.symm _ hdep) hsum
    obtain ⟨K, _, _, _, P, Q, -, -, hPQ⟩ := hR
    let _ : Fintype L.PrincipalVertex := Fintype.ofEquiv _ φ'
    refine false_of_dNumberFailCheck hd (((Bool.or_eq_true _ _).mp hirr).elim
      irreducible_coeffPoly_of_irreducibleCheck
      FarTopology.Subf.irreducible_coeffPoly_of_irreducibleModCheck) hαC
      (htoC _ h1) fun σ => ?_
    have h2 : ∑ i ∈ Finset.univ.filter (fun i => Even (L.wgraph.depth (φ' i))),
        L.wgraph.wt (φ' i) ^ 2 =
        ∑ v ∈ Finset.univ.filter (fun v : L.PrincipalVertex => Even v.1),
          L.traceWeight v ^ 2 :=
      Finset.sum_equiv φ' (fun i => by simp; rfl) fun i _ => rfl
    rw [h2]
    exact isIntegral_evenWeightSum_div_map hPQ σ

/-- **A certified finished graph of squared modulus in `(4, 5)` does not occur.** -/
theorem false_of_finishedKill (hst : L.IsStandard) (hR : IsRealised.{u} L)
    (h4 : 4 < L.modulus ^ 2) (h5 : L.modulus ^ 2 < 5)
    {D : DepthMatching L.wgraph L.dual.wgraph} {m : ℕ} {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (hs : IsTruncationFrom D m lv lv' s) {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf (m + 1) c)
    (hc' : L.dual.wgraph.IsChainOf (m + 1) c') {C : FinishedCertificate}
    (hkill : finishedKill ((chainState m ++ s).map LevelUnits.leftRows) C = true) : False :=
  FarTopology.Subfactor.false_of_intervalKill hst hR (by exact_mod_cast h4) (by exact_mod_cast h5)
    hs hc hc' hkill

end SmallIndexSubfactors
