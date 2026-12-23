import Canon.Other.Proofs.LinkHomology.BarNatan.Dotted
import Canon.Other.Proofs.LinkHomology.Khovanov.Algebra

/-!
# Cobordisms made of discs

After the local relations of dotted cobordisms have removed tubes and handles, only cobordisms
remain in which each component is a disc with no dot or one dot. A disc without a dot on a circle
stands for the label `1 = v₊` there, one with a dot for `x = v₋`.
-/

namespace Canon.BarNatan

open ComponentData Sum LinkHomology

variable {n : ℕ} {S T : Smoothing n}

/-- A component is a disc: it contains its boundary curves whole, there is exactly one of them, and
its Euler characteristic is one, that is twice its degree plus its number of vertical segments is
two.

-/
def ComponentData.IsDisc (p : ComponentData (Atom S T)) : Prop :=
  (∀ i ∈ walls p, S.arc i ∈ walls p ∧ T.arc i ∈ walls p) ∧
    boundaryCircles p = 1 ∧ 2 * p.degree + (walls p).card = 2

/-- Every component of the cobordism is a disc that carries no dot or a single dot.

-/
def Cobordism.IsDottedDiscs (f : Cobordism S T) : Prop :=
  ∀ p ∈ f.components, p.IsDisc ∧ p.dots ≤ 1

namespace Cobordism

/-- A disc on each of the circles of two smoothings without ends, with `d c` dots on the disc at
the circle `c`. -/
def discs {S T : Smoothing 0} (d : S.Circle ⊕ T.Circle → ℕ) : Cobordism S T where
  components := (Finset.univ : Finset (S.Circle ⊕ T.Circle)).val.map fun c =>
    ⟨{c.map id inl}, 1, d c⟩
  countP_eq_one a := by
    rw [Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def]
    rcases a with c | c | i
    · rw [Finset.card_eq_one]
      exact ⟨inl c, Finset.ext fun x => by cases x <;> simp [eq_comm]⟩
    · rw [Finset.card_eq_one]
      exact ⟨inr c, Finset.ext fun x => by cases x <;> simp [eq_comm]⟩
    · exact i.elim0
  isSurface p hp := by
    rw [Multiset.mem_map] at hp
    obtain ⟨c, -, rfl⟩ := hp
    exact (ComponentData.isSurface_zero_iff _).2 ⟨0, by simp⟩

/-- The cobordism from nothing to the circles of a smoothing without ends that caps each circle
labelled `1` by a disc and each circle labelled `x` by a disc with one dot.

-/
def labelledDiscs (T : Smoothing 0) (l : T.Circle → KhovanovLabel) :
    Cobordism Smoothing.empty T :=
  discs (Sum.elim Fin.elim0 fun c => if l c = .x then 1 else 0)

end Cobordism

variable (k : Type*) [CommRing k]

/-- The linear map that sends a labelling of the circles of `T` to the disc cobordism that it
names, from the empty smoothing to `T` in the category of dotted cobordisms.

-/
noncomputable def discMap (T : DottedCob k 0) :
    ((T.smoothing.Circle → KhovanovLabel) → k) →ₗ[k] (LocalCob.mk Smoothing.empty ⟶ T) :=
  Fintype.linearCombination k fun l =>
    DottedCob.ofCobordism (Cobordism.labelledDiscs T.smoothing l)

end Canon.BarNatan
