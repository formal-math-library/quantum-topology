/-
Shumakovitch's theorem on 2-torsion for all alternating links: proof.
-/
import Canon.Khovanov.Torsion.Proofs.Induction
import Canon.Lemmas.Khovanov.Torsion.LinkTorsion
import Canon.Lemmas.StandardForms.KhovanovTorsion.NonSplit
import Canon.Lemmas.StandardForms.KhovanovTorsion.Pieces
import Canon.StandardForms.KhovanovTorsion.Statements

/-!
# Proof of the theorem on 2-torsion for all alternating links

A diagram either carries a pairing modulo four or is a disjoint union of connected diagrams of
unknots and Hopf chains.  A non-split part of another splitting is then one of these.
-/

open scoped Manifold
open Diagram

namespace StandardForms.KhovanovTorsion

-- The statement is elaborated with this charted space on the model space; imports add another.
attribute [local instance high] chartedSpaceSelf

/-- Hopf chains are recognised on any numbering of their components by an embedding with the same
range. -/
theorem isHopfChain_sublink_of_range_eq {n m m' : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {f : Fin m ↪ Fin n} {g : Fin m' ↪ Fin n}
    (h : Set.range f = Set.range g) (hc : (L.sublink g).IsHopfChain) :
    (L.sublink f).IsHopfChain := by
  obtain rfl : m = m' := by
    simpa [Set.ncard_range_of_injective f.injective, Set.ncard_range_of_injective g.injective]
      using congrArg Set.ncard h
  choose τ hτ using fun i => show f i ∈ Set.range g from h ▸ Set.mem_range_self i
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective τ ((Finite.injective_iff_bijective).1
    fun i j e => f.injective (by rw [← hτ i, ← hτ j, e]))
  have he : ((L.sublink g).reindex σ).IsotopicB (L.sublink f) :=
    Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun i t => congrFun (congrArg L (hτ i)) t)
  have hu : (L.sublink g).UnorientedEquivalent (L.sublink f) :=
    Knot.Link.Equivalent.unorientedEquivalent ⟨σ, he⟩
  revert hu
  generalize L.sublink f = M
  intro hu
  cases hc with
  | hopf h' => exact .hopf (hu.symm.trans h')
  | connectedSum h₁ h₂ hs he' => exact .connectedSum h₁ h₂ hs (he'.trans hu)

/-- **Alternating links have 2-torsion in Khovanov homology, the disjoint unions of connected sums
of unknots and Hopf links excepted.**

Route: departs from Shumakovitch, who asserts the corollary from his theorem on thin links (Lee's
theorem and a comparison of ranks).  The curves of an alternating diagram fall into classes of
meeting curves; the link is split along them and each class has a connected alternating code
(`StandardForms.KhovanovTorsion.exists_pieces`).  A pairing modulo four of a class gives one of
the whole code by the tensor product with a class modulo two of the rest
(`StandardForms.KhovanovTorsion.exists_hasTwoTorsionPairing_of_decomposition`), and a pairing gives
the element of order two (`KhovanovB.exists_addOrderOf_eq_two_khovanovCohomology`).  Without one,
every class is an unknot or a Hopf chain (`KhovanovB.isUnknot_or_isHopfChain`).  For the
particular case, a non-split part of a splitting lies in one class, and an unknot or a Hopf chain
lies in one part (`StandardForms.KhovanovTorsion.eq_colour_of_not_isSplitLink`,
`StandardForms.KhovanovTorsion.eq_colour_of_isHopfChain`), so the two are equal. -/
theorem exists_addOrderOf_eq_two_of_isAlternating_standard_proved {n : ℕ}
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hA : L.IsAlternating) :
    ((¬∃ c : Fin n → Fin n, IsSplitAlong L c ∧
        ∀ a ∈ Set.range c, (∃ i, c ⁻¹' {a} = {i} ∧ (L.component i).IsUnknot) ∨
          ∃ (m : ℕ) (f : Fin m ↪ Fin n), Set.range f = c ⁻¹' {a} ∧ (L.sublink f).IsHopfChain) →
      ∃ i j : ℤ, ∃ x : L.khovanovCohomology i j, addOrderOf x = 2) ∧
    ((L.IsSplitLink ∧ ∃ (m : ℕ) (f : Fin m ↪ Fin n), IsSplitComponent L f ∧
          ¬(L.sublink f).IsHopfChain ∧
          ∀ i, Set.range f = {i} → ¬(L.component i).IsUnknot) →
      ∃ i j : ℤ, ∃ x : L.khovanovCohomology i j, addOrderOf x = 2) := by
  obtain ⟨P, o, hP, ha⟩ := hA
  by_cases ht : ∃ i j, KhovanovB.HasTwoTorsionPairing P i j
  · obtain ⟨i, j, ht⟩ := ht
    have h := KhovanovB.exists_addOrderOf_eq_two_khovanovCohomology L P o hP
      (KhovanovB.isMergeSplit_of_isPlanar P.isPlanar) ht
    exact ⟨fun _ => h, fun _ => h⟩
  -- without a pairing, the link is one of the exceptions
  obtain ⟨c, hc, hpieces⟩ := exists_pieces hP ha ht
  have hexc : ∀ a ∈ Set.range c, (∃ i, c ⁻¹' {a} = {i} ∧ (L.component i).IsUnknot) ∨
      ∃ (m : ℕ) (f : Fin m ↪ Fin n), Set.range f = c ⁻¹' {a} ∧ (L.sublink f).IsHopfChain := by
    intro a ha'
    obtain ⟨m, f, Q, oQ, hf, hQ, hQc, hQa, hQt⟩ := hpieces a ha'
    rcases KhovanovB.isUnknot_or_isHopfChain hQ hQc hQa hQt with ⟨h, hU⟩ | hH
    · subst h
      refine Or.inl ⟨f 0, hf ▸ ?_, ?_⟩
      · rw [Set.range_unique]
        rfl
      · have e : L.component (f 0) = L.sublink f :=
          Knot.Link.ext fun i t => by rw [Subsingleton.elim i 0]; rfl
        rwa [e]
    · exact Or.inr ⟨m, f, hf, hH⟩
  refine ⟨fun hn => absurd ⟨c, hc, hexc⟩ hn, ?_⟩
  rintro ⟨-, m, f, ⟨hm, hns, c', a', hc', hf'⟩, hnH, hnU⟩
  exfalso
  obtain ⟨x₀⟩ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hsub : ∀ z, c (f z) = c (f x₀) := fun z => eq_colour_of_not_isSplitLink hc hns z x₀
  rcases hexc _ ⟨f x₀, rfl⟩ with ⟨i, hi, hU⟩ | ⟨q, g, hg, hH⟩
  · refine hnU i ?_ hU
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact hi ▸ (hsub z : f z ∈ c ⁻¹' {c (f x₀)})
    · intro hy
      have hx : f x₀ = i := by
        have h : f x₀ ∈ c ⁻¹' {c (f x₀)} := rfl
        rwa [hi] at h
      exact ⟨x₀, hx.trans (Set.mem_singleton_iff.1 hy).symm⟩
  · refine hnH (isHopfChain_sublink_of_range_eq (g := g) ?_ hH)
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      rw [hg]
      exact hsub z
    · rintro ⟨w, rfl⟩
      obtain ⟨w₀, hw₀⟩ : f x₀ ∈ Set.range g := hg ▸ rfl
      have hw : c' (g w) = c' (g w₀) := eq_colour_of_isHopfChain hc' hH w w₀
      rw [hw₀] at hw
      rw [hf']
      exact hw.trans (show f x₀ ∈ c' ⁻¹' {a'} from hf' ▸ ⟨x₀, rfl⟩)

end StandardForms.KhovanovTorsion
