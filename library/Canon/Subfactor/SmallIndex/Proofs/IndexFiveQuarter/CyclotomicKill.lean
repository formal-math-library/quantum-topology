import Canon.Lemmas.TopologicalTheories.Subfactor.NumberTheory.IrreducibleModPrime
import Canon.Lemmas.SmallIndexSubfactors.Cyclotomic.OneLeafSpokesUpper
import Canon.Subfactor.SmallIndex.Proofs.NumberTheory.FinishedDead

/-!
# Index up to `21 / 4`: finished graphs of a squared modulus that is not cyclotomic

A closed state is the whole principal graph, so the squared modulus is cyclotomic. A certificate
shows that the graph has no squared modulus between `5` and `6`, or gives the one there as a
root of an irreducible polynomial with a simple root modulo a prime and fewer roots there than
its degree.

## Main definitions

* `FarTopology.Subfactor.CyclotomicCertificate`: the data.
* `FarTopology.Subfactor.cyclotomicKill`: the check.

## Main results

* `FarTopology.Subfactor.false_of_cyclotomicKill`: no realised lattice has such a graph.
-/

open Polynomial SmallIndexSubfactors SmallIndexSubfactors.Enumeration Subfactor.Gap

universe u

namespace FarTopology.Subfactor

/-- The data of a certificate: the modulus (`base`, `y`, `e`, `cofactor`, `f`), primes `qs`
showing that `f` is irreducible, and a prime `p` with a simple root `t` of `f`. With `f = [1]`
there is no squared modulus in the interval. -/
structure CyclotomicCertificate where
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
  /-- The primes showing that `f` is irreducible. -/
  qs : List ℕ
  /-- The prime modulo which `f` has simple roots only, fewer than its degree. -/
  p : ℕ
  /-- A root of `f` modulo `p`. -/
  t : ℕ

/-- The check of a certificate on the rows `T` of a closed state of squared modulus in
`(5, 6)`. -/
def cyclotomicKill (T : List (List (List ℕ))) (K : CyclotomicCertificate) : Bool :=
  endsEmpty T && ((pieceLabels T).getD K.base (1, 0)).1 == 0 &&
    (signCheck 5 6 K.cofactor && Subf.eigenCheck (pieceMatrix T) K.y K.base
      (List.replicate K.e 0 ++ mulCoeffs (expandSq K.cofactor) (expandSq K.f))) &&
    (K.f == [1] || Subf.irreducibleModCheck K.f K.qs && primeCheck K.p &&
      evalMod K.p K.t K.f % K.p == 0 && evalDerivMod K.p K.t K.f % K.p != 0 &&
      decide (((List.range K.p).filter fun u : ℕ => evalMod K.p u K.f % K.p == 0).length + 1 <
        K.f.length) &&
      (List.range K.p).all fun u : ℕ =>
        evalMod K.p u K.f % K.p != 0 || evalDerivMod K.p u K.f % K.p != 0)

variable {𝔄 : Type} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- **A certified finished graph of squared modulus in `(5, 6)` does not occur**, as the squared
modulus of a realised lattice of finite depth is cyclotomic. -/
theorem false_of_cyclotomicKill (hst : L.IsStandard) (hR : IsRealised.{u} L)
    (h5 : 5 < L.modulus ^ 2) (h6 : L.modulus ^ 2 < 6)
    {D : DepthMatching L.wgraph L.dual.wgraph} {m : ℕ} {lv : ℕ → List L.PrincipalVertex}
    {lv' : ℕ → List L.dual.PrincipalVertex} {s : List LevelUnits}
    (hs : IsTruncationFrom D m lv lv' s) {c : ℕ → L.PrincipalVertex}
    {c' : ℕ → L.dual.PrincipalVertex} (hc : L.wgraph.IsChainOf (m + 1) c)
    (hc' : L.dual.wgraph.IsChainOf (m + 1) c') {K : CyclotomicCertificate}
    (hkill : cyclotomicKill ((chainState m ++ s).map LevelUnits.leftRows) K = true) : False := by
  simp only [cyclotomicKill, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at hkill
  obtain ⟨⟨⟨hend, hbase⟩, hsign, hmod⟩, htest⟩ := hkill
  obtain ⟨φ, -, hA, hb⟩ := exists_equiv_of_closedState hst hs hc hc' rfl hend hbase
  obtain ⟨hα, -⟩ := Subf.aeval_sq_eq_zero_of_eigenCheck (L.isGraded_wgraph hst) φ hA hb
    L.modulus_pos.ne' (a := 5) (b := 6) (by exact_mod_cast h5) (by exact_mod_cast h6) hsign hmod
  rcases htest with hf | ⟨⟨⟨⟨⟨hirr, hp⟩, ht⟩, ht'⟩, hfew⟩, hsimple⟩
  · simp [hf, coeffPoly] at hα
  have : Fact K.p.Prime := ⟨prime_of_primeCheck hp⟩
  have hαC : aeval ((L.modulus ^ 2 : ℝ) : ℂ) (coeffPoly K.f) = 0 := by
    rw [← Complex.coe_algebraMap, aeval_algebraMap_apply, hα, map_zero]
  have hlast : K.f.getLast? = some 1 := by
    simp only [Subf.irreducibleModCheck, Bool.and_eq_true, beq_iff_eq] at hirr
    exact hirr.1.1
  refine notMem_maxCyclotomic_of_roots_mod hlast
    (Subf.irreducible_coeffPoly_of_irreducibleModCheck hirr) ht ht' hfew
    (fun u hu h0 => (hsimple u hu).resolve_left (not_not.2 h0)) hαC ?_
  obtain ⟨l, l', hl⟩ := hs.exists_chainState_append hc hc'
  exact sq_modulus_mem_maxCyclotomic_of_endsEmpty hst hR hl hend

end FarTopology.Subfactor
