/-
Tests of `Published3.componentAndParallel`.
-/
import Canon.Published3.Knot.ComponentAndParallel
import Canon.FoamCategories.Kirby.FramedTube
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SphereLinkingNumber

/-!
# Tests of the pairs of a component and a parallel

The two components; for different indices the parallel can be pushed back to its component; the
linking numbers of the pairs are the entries of the linking matrix.
-/

namespace Published3.ComponentAndParallelSanity

open scoped Manifold ContDiff

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- The two components of the pair. -/
theorem componentAndParallel_apply (T : Knot.Tube L) (i j : Fin n) (t : ℝ) :
    componentAndParallel T i j 0 t = L i t ∧ componentAndParallel T i j 1 t = T j (t, 1) :=
  ⟨congrFun (Fin.append_left (L.component i).toFun (T.parallel j).toFun 0) t,
    congrFun (Fin.append_right (L.component i).toFun (T.parallel j).toFun 0) t⟩

/-- For equal indices this is the pair of a component and its own parallel. -/
theorem componentAndParallel_self (T : Knot.Tube L) (i : Fin n) :
    componentAndParallel T i i = T.corePair i := by
  ext k t
  fin_cases k
  · exact (componentAndParallel_apply T i i t).1.trans (T.corePair_zero i t).symm
  · exact (componentAndParallel_apply T i i t).2.trans (T.corePair_one i t).symm

/-- The injection of index sets that names two different components. -/
def pairEmb {i j : Fin n} (h : i ≠ j) : Fin 2 ↪ Fin n :=
  ⟨![i, j], by simpa [Function.Injective, Fin.forall_fin_two, eq_comm] using h⟩

/-- The `i`-th component and the curve `t ↦ T j (t, 1 - u)` beside the `j`-th one, for different
indices. -/
def pushedPair (T : Knot.Tube L) {i j : Fin n} (h : i ≠ j) (u : ℝ) : Knot.Link (𝓡 3) M 2 where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun k t := T (pairEmb h k) (t, ((k : ℕ) * (1 - u) : ℝ))
  contMDiff' _ := Knot.Tube.contMDiff_comp_curve (T.contMDiff _) contDiff_id contDiff_const
  periodic' _ t := T.periodic _ t _
  mfderiv_ne_zero' _ t := Knot.Tube.mfderiv_comp_ne_zero (T.contMDiff _) (hasDerivAt_id t)
    (hasDerivAt_const t _) (Or.inl one_ne_zero) (T.mfderiv_injective _ _)
  injective' _ _ _ _ e := ⟨(pairEmb h).injective (T.injective e).1, (T.injective e).2.2⟩

/-- For different indices the parallel can be pushed back to its component, away from the other
component. -/
theorem componentAndParallel_isotopicB (T : Knot.Tube L) {i j : Fin n} (h : i ≠ j) :
    (componentAndParallel T i j).IsotopicB (L.sublink (pairEmb h)) := by
  refine ⟨pushedPair T h, fun k => ?_, ?_, ?_⟩
  · have hk : ContDiff ℝ ∞ fun u : ℝ => (((k : ℕ) * (1 - u) : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
    exact (T.contMDiff _).comp (contMDiff_snd.prodMk (hk.contMDiff.comp contMDiff_fst))
  · ext k t
    fin_cases k
    · refine Eq.trans ?_ (componentAndParallel_apply T i j t).1.symm
      simpa [pushedPair, pairEmb] using T.core i t
    · refine Eq.trans ?_ (componentAndParallel_apply T i j t).2.symm
      simp [pushedPair, pairEmb]
  · ext k t
    simpa [pushedPair] using T.core _ t

/-- The linking numbers of these pairs are the entries of the linking matrix of a framed link whose
framings are given by the tube. -/
theorem sphereLinkingNumber_componentAndParallel
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    {T : Knot.Tube L.toLink} (hT : L.IsFramedBy T) (i j : Fin n) :
    (componentAndParallel T i j).sphereLinkingNumber 0 1 =
      L.toLink.linkingMatrix L.framing i j := by
  rcases eq_or_ne i j with rfl | h
  · rw [componentAndParallel_self, hT i]
    simp [Knot.Link.linkingMatrix]
  · rw [(componentAndParallel_isotopicB T h).sphereLinkingNumber_eq,
      Knot.Link.sphereLinkingNumber_sublink, Knot.Link.linkingMatrix_apply_of_ne _ _ h]
    rfl

/-- The parallel of the great circle for the tube that turns `k` times about it has linking number
`k` with it. -/
theorem sphereLinkingNumber_greatCircle (k : ℤ) :
    (componentAndParallel (Knot.SphereTube.tube k) 0 0).sphereLinkingNumber 0 1 = k := by
  rw [componentAndParallel_self, Knot.SphereTube.sphereLinkingNumber_corePair_tube]

end Published3.ComponentAndParallelSanity
