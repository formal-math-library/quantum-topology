/-
Quotients PSL(N, q) of mapping class groups: proof of the theorem of Masbaum and Reid.
-/
import Canon.Surface.MasbaumReid.Proofs.PSL
import Canon.Surface.MasbaumReid.Statements
import Canon.WRT.LarsenWang.Proofs.Density

/-!
# Quotients `PSL(N, q)` of mapping class groups: proof

## Main results

* `Surface.exists_infinite_surjective_projectiveSpecialLinearGroup_proved`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Surface

/-- **Theorem of Masbaum and Reid** on the quotients `PSL(N, q)`; proved.

Route: at every prime level from five on the mapping class group acts projectively by unitary
operators for the positive form of Blanchet, Habegger, Masbaum and Vogel, written in an orthonormal
basis (`Surface.MasbaumReid.exists_orthonormal_basis`), and the image is dense, which is the theorem
of Larsen and Wang (`WRT.denseRange_so3QuantumRepresentation_proved`). The dimensions are unbounded
(`WRT.HeegaardSplitting.le_finrank_bhmvSpace`, a lower bound in place of the Verlinde formula), and
the group is perfect (`Surface.ClosedOriented.commutator_mod_eq_top`) and finitely generated
(`Surface.MasbaumReid.fg_mod`).
Departures. (1) The quotients follow from density alone
(`MasbaumReid.infinite_setOf_surjective_psl`). The paper makes the image an integral, Zariski dense
group over the adjoint trace field, by integral TQFT and the theorems of Chevalley, of Vinberg and
of Borel and Tits, and applies the strong approximation of Weisfeiler. None of this is used. Instead
finitely many conjugations by the image span the operators on the matrices of trace zero
(`MasbaumReid.exists_sum_conj_eq`), their entries are reduced modulo primes, and a subgroup of
`SL(N, q)` that still acts irreducibly and has many elements is everything
(`MasbaumReid.exists_specialLinear_criterion`). (2) The paper reduces modulo the primes that split
completely in the cyclotomic field, infinitely many by Chebotarev's theorem, where the unitary group
becomes `SL(N, q)`. In their place there are the infinitely many primes `q` for which the finitely
generated ring of these entries maps to the field with `q` elements
(`MasbaumReid.infinite_setOf_nonempty_ringHom_zmod`). (3) Projective representations are reduced as
they are, without a central extension of the mapping class group. -/
theorem exists_infinite_surjective_projectiveSpecialLinearGroup_proved
    {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ} (hg : 3 ≤ g) (Sg : ClosedOriented S g) :
    ∃ 𝒩 : Set ℕ, 𝒩.Infinite ∧ ∀ N ∈ 𝒩, 2 ≤ N ∧
      {q : ℕ | q.Prime ∧
        ∃ f : HomeoMod Sg.orientation (∅ : Set S) →*
          Matrix.ProjectiveSpecialLinearGroup (Fin N) (ZMod q),
            Function.Surjective f}.Infinite := by
  refine MasbaumReid.exists_infinite_surjective_of_denseLevels hg Sg fun r hr h5 => ?_
  obtain ⟨⟨A, hA, hpos⟩, hdense⟩ :=
    WRT.denseRange_so3QuantumRepresentation_proved hr h5 (g := g) (by omega)
  obtain ⟨⟨s⟩, hs⟩ := hdense A hA _ (Hyperelliptic.standardClosedOriented g)
  obtain ⟨B, hB, hBpos⟩ := hpos _ (Hyperelliptic.standardClosedOriented g) s
  obtain ⟨hfin, ⟨R, hR, -⟩, hρ⟩ := hs s B hB hBpos
  exact ⟨A, s, B, hA, hB, hBpos, hfin, fun n b hb => (hρ R hR n b hb).imp fun ρ h => h.2⟩

end Surface

end
