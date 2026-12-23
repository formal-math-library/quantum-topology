import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalModel
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CyclicExpansion.EigenMass
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.LetterTransport
import Canon.Other.Proofs.Lemmas.QuantumInvariant.QuantumRep.LetterGeneration
import Canon.Other.Proofs.QuantumInvariant.WRT.TracePolynomial
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Words of letters with a free image other than one

A class with image other than one under a map to the free group that sends the classes of a
generating set of letters to their generators is the product of a word of these letters with free
image other than one, and letters that push along their classes give conjugated letters that push
along theirs. A trace polynomial that is not a unit belongs to a colour at least two.

## Main results

* `Canon.QuantumRep.exists_word_freeImage_ne_one`
* `Canon.QuantumRep.exists_isPointPush_conjugateLetter`
* `Canon.QuantumRep.two_le_of_isTracePolynomial`
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.QuantumRep

open StrandShift

/-- A polynomial that is not a unit belongs to a colour at least two. -/
theorem two_le_of_isTracePolynomial {D : LinkDiagram} {S : Finset D.Component} {n : ℕ}
    {P : ℤ[T;T⁻¹]} (hP : D.IsTracePolynomial S n P) (hP1 : ¬ IsUnit P) : 2 ≤ n := by
  obtain ⟨t, ht, hexp⟩ := hP
  by_contra! hn
  have hn1 : n = 1 := by
    obtain ⟨a, ha⟩ : ∃ a : ℂˣ, IsPrimitiveRoot a (2 * 6) :=
      ⟨Units.mk0 _ (Complex.exp_ne_zero (2 * Real.pi * Complex.I / ((2 * 6 : ℕ) : ℂ))),
        IsPrimitiveRoot.coe_units_iff.1 (Complex.isPrimitiveRoot_exp (2 * 6) (by norm_num))⟩
    have := (ht 6 le_rfl ⟨3, rfl⟩ a ha).1.1
    omega
  subst hn1
  refine hP1 ?_
  rw [CyclicExpansion.eq_of_eventually (Q := 1) hexp 6 fun p hp he a ha => ?_]
  · exact isUnit_one
  obtain ⟨-, hne, hx⟩ := ht p hp he a ha
  rw [hx, div_self hne, map_one]

/-- Conjugating a letter whose diffeomorphism pushes along its class gives a push along the
conjugated class. -/
theorem exists_isPointPush_conjugateLetter {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    {o : ManifoldOrientation (𝓡 2) M} {x₀ : M} {g : ℕ}
    {fU : Fin g → Bool → markedDiffeomorphismGroup o (({x₀} : Finset M) : Set M)}
    {fD : Fin g → markedDiffeomorphismGroup o (({x₀} : Finset M) : Set M)}
    {c : Fin g → Bool → FundamentalGroup M x₀}
    (hU : ∀ i pos, ∃ φ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M, IsPointPush x₀ (c i pos) φ ∧
      ∀ x, (fU i pos : M ≃ₜ M) x = φ x)
    (p : (Fin g × Bool) × List (Fin g × ℤ)) :
    ∃ φ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ M, IsPointPush x₀ (conjugateClass c fD p) φ ∧
      ∀ x, ((conjugateLetter fU fD p : markedDiffeomorphismGroup o
        (({x₀} : Finset M) : Set M)) : M ≃ₜ M) x = φ x := by
  obtain ⟨⟨i, pos⟩, tw⟩ := p
  induction tw with
  | nil => exact hU i pos
  | cons kn tw ih =>
    obtain ⟨φ, hφ, hf⟩ := ih
    refine ⟨_, hφ.conj (markedToDiffeomorph (fD kn.1 ^ kn.2)) (apply_marked _), fun x => ?_⟩
    simp only [conjugateLetter, List.foldr_cons, zpow_neg] at hf ⊢
    exact congrArg (fD kn.1 ^ kn.2 : markedDiffeomorphismGroup o _).1 (hf _)

/-- A class whose image is not one is the product of a word of letters that generate and that the
map carries to conjugates, by one element, of their images; that word has free image other than
one. -/
theorem exists_word_freeImage_ne_one {G : Type*} [Group G] {g : ℕ} (W : G →* FreeGroup (Fin g))
    (cls : (Fin g × Bool) × List (Fin g × ℤ) → G) (s : Set ((Fin g × Bool) × List (Fin g × ℤ)))
    (hgen : Subgroup.closure (cls '' s) = ⊤) (hinv : ∀ p ∈ s, ∃ q ∈ s, cls q = (cls p)⁻¹)
    (c : FreeGroup (Fin g))
    (himage : ∀ p ∈ s, W (cls p) =
      c * (HandleLetter.upper p.1.1 p.1.2 : HandleLetter g).freeImage * c⁻¹)
    {γ : G} (hγ : W γ ≠ 1) :
    ∃ ps : List ((Fin g × Bool) × List (Fin g × ℤ)), (∀ p ∈ ps, p ∈ s) ∧ (ps.map cls).prod = γ ∧
      (ps.map fun p => (HandleLetter.upper p.1.1 p.1.2 : HandleLetter g).freeImage).prod ≠ 1 := by
  obtain ⟨ps, hps, rfl⟩ := exists_word_of_mem_closure cls s hinv (hgen ▸ Subgroup.mem_top γ)
  refine ⟨ps, hps, rfl, fun h => hγ ?_⟩
  rw [map_list_prod, List.map_map, List.map_congr_left fun p hp => (show (W ∘ cls) p = MulAut.conj c
      ((HandleLetter.upper p.1.1 p.1.2 : HandleLetter g).freeImage) from himage p (hps p hp)),
    ← Function.comp_def, ← List.map_map, ← map_list_prod, h, map_one]

end Canon.QuantumRep

end
