import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Balance
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.KernelChecker
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.PrimeWord
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Transfer

/-!
# A checked table finds the knot

* `VolumeConjecture.Expansion.SignedWord.exists_target_of_table`: a least word of a prime knot in
  normal form is carried by a checked table to a word of the list of targets.
-/

open scoped Manifold

namespace VolumeConjecture.Expansion.SignedWord

open Knot

/-- **A checked table finds the knot.** Let the table settle all shadows with `n` crossings.  A
word in normal form of a prime knot whose crossing number is `n` is then carried by the table to
one of the targets, and this is again a word of the knot. -/
theorem exists_target_of_table {n : ℕ} {targets : List SignedWord}
    {table : List ((List ℕ × List Bool) × List (List Bool × List Move))}
    (hall : ∀ s ∈ shadows n, s ∈ table.map Prod.fst)
    (hrows : ∀ row ∈ table, KernelChecker.rowTest n targets row = true)
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h₀ : K₀.toSphere.IsotopicB K)
    (hle : ∀ V : SignedWord, V.IsCodeOf K → crossingNumber K₀ ≤ V.size)
    (hn : crossingNumber K₀ = n) (hn0 : 0 < n) (hK : K.IsPrime) {p : List ℕ} {t o : List Bool}
    (hp : IsShadowPairing n p) (hl : IsLeastPairing p) (ht : t.length = n) (ho : o.length = n)
    (hpair : (ofShadow p t o).pairing = p) (hsenses : (ofShadow p t o).senses = t)
    (hcode : (ofShadow p t o).IsCodeOf K) :
    ∃ V ∈ targets, V.IsCodeOf K := by
  have hsize : (ofShadow p t o).size = n := by simp [size, ofShadow, ht, ho]
  obtain ⟨hv, L, hL, hor⟩ := hcode
  have hplanar : IsPlanarShadow p t := by
    have := (isPlanar_diagram_iff hv (hsize ▸ hn0)).1 hL.isPlanar
    rwa [hpair, hsenses] at this
  have hcode : (ofShadow p t o).IsCodeOf K := ⟨hv, L, hL, hor⟩
  have hbal : IsBalanced p t := by
    have := hcode.isBalanced
    rwa [hpair, hsenses] at this
  have hprime : IsPrimeShadow p t := by
    have := hcode.isPrimeShadow h₀ (hsize.trans hn.symm) hK
    rwa [hpair, hsenses] at this
  obtain ⟨ms, V, hV, hend⟩ := KernelChecker.exists_chainEnd?_of_rowTest hall hrows
    (mem_shadows hp hl ht hbal hplanar hprime) ho
  have hVK : V.IsCodeOf K :=
    hcode.of_chainEnd? ⟨hv, Or.inr (by rwa [hpair, hsenses])⟩ hV
  rcases hend with hlt | hmem
  · exact absurd (hle V hVK) (by omega)
  · exact ⟨V, hmem, hVK⟩

end VolumeConjecture.Expansion.SignedWord
