import Canon.Published2.AlmostInvariant.Crossing.Sanity
import Canon.Published2.NestedSets.CrossComponent
import Canon.Published2.NestedSets.DualTree

/-!
# Tests for cross-connected components

The components are the classes of an equivalence relation on the family. The unordered pairs of a
member of the family and its complement are joined when the members cross, and the components are
the classes of the equivalence relation that this generates. Instead of the stabilisers one may take
any subgroups over which the members are nontrivial almost invariant sets.

If no two members cross, every component consists of one member and its complement. Two vertical
half-planes do not cross, but a horizontal half-plane joins them to one component. Two sets whose
intersection is inessential are in different components.
-/

namespace Published2.NestedSets.CrossComponentTests

open Relation Set
open AlmostInvariant.CrossingSanity
open scoped Pointwise

variable {G X : Type*} [Group G] [MulAction G X] {E : Set (Set X)}

/-- **Components are classes**: a member lies in its component, and two components with a common
member are equal. -/
theorem crossComponent_eq_iff (A B : E) :
    A ∈ crossComponent G E A ∧
      (B ∈ crossComponent G E A ↔ crossComponent G E A = crossComponent G E B) := by
  refine ⟨EqvGen.refl A, fun h => ?_, fun h => h ▸ EqvGen.refl B⟩
  ext C
  exact ⟨fun h' => (h.symm _ _).trans _ _ _ h', fun h' => h.trans _ _ _ h'⟩

/-- **The choice of the subgroups does not matter**: they may be any subgroups over which the
members are nontrivial almost invariant sets. -/
theorem crossComponent_eq_of_isNontrivial {H : E → Subgroup G}
    (hH : ∀ S : E, AlmostInvariant.IsNontrivial (H S) (S : Set X)) (A : E) :
    crossComponent G E A = {B | EqvGen (fun S T : E => (T : Set X) = (S : Set X)ᶜ ∨
      AlmostInvariant.Crosses (H S) (H T) (S : Set X) T) A B} := by
  simp only [crossComponent, AlmostInvariant.crosses_stabilizer_iff (hH _) (hH _)]

/-- **The definition by pairs.** The components are the classes of the equivalence relation that
crossing generates on the unordered pairs of a member of the family and its complement. -/
theorem mem_crossComponent_iff (A B : E) :
    B ∈ crossComponent G E A ↔
      EqvGen (fun e f : Edge E => ∃ (H K : Subgroup G) (S T : Set X), e.1 = s(S, Sᶜ) ∧
        f.1 = s(T, Tᶜ) ∧ AlmostInvariant.Crosses H K S T) ⟨s(A, (A : Set X)ᶜ), A, A.2, rfl⟩
          ⟨s(B, (B : Set X)ᶜ), B, B.2, rfl⟩ := by
  have pair {S T : Set X} (h : s(S, Sᶜ) = s(T, Tᶜ)) : S = T ∨ S = Tᶜ := by
    simpa using (Set.ext_iff.1 (congrArg SetLike.coe h) S).1 (Sym2.mem_mk_left S Sᶜ)
  constructor
  · intro h
    induction h with
    | rel S T h =>
      rcases h with e | h
      · have e' : (⟨s(T, (T : Set X)ᶜ), T, T.2, rfl⟩ : Edge E) =
            ⟨s(S, (S : Set X)ᶜ), S, S.2, rfl⟩ :=
          Subtype.ext (show s((T : Set X), (T : Set X)ᶜ) = s((S : Set X), (S : Set X)ᶜ) by
            rw [e, compl_compl, Sym2.eq_swap])
        exact e' ▸ EqvGen.refl _
      · exact EqvGen.rel _ _ ⟨_, _, S, T, rfl, rfl, h⟩
    | refl S => exact EqvGen.refl _
    | symm S T _ ih => exact ih.symm _ _
    | trans S T U _ _ ih ih' => exact ih.trans _ _ _ ih'
  · intro h
    have key {e f : Edge E} (h : EqvGen (fun e f : Edge E => ∃ (H K : Subgroup G) (S T : Set X),
        e.1 = s(S, Sᶜ) ∧ f.1 = s(T, Tᶜ) ∧ AlmostInvariant.Crosses H K S T) e f) :
        ∀ S T : E, e.1 = s((S : Set X), (S : Set X)ᶜ) → f.1 = s((T : Set X), (T : Set X)ᶜ) →
          T ∈ crossComponent G E S := by
      induction h with
      | rel e f h =>
        intro S T hS' hT'
        obtain ⟨H, K, S', T', hS, hT, h⟩ := h
        have h' : AlmostInvariant.Crosses H K (S : Set X) T := by
          rcases pair (hS'.symm.trans hS) with e | e <;>
            rcases pair (hT'.symm.trans hT) with e' | e' <;> rw [e, e']
          exacts [h, h.compl_right, h.compl_left, h.compl_right.compl_left]
        exact EqvGen.rel _ _ (Or.inr ((AlmostInvariant.crosses_stabilizer_iff h'.1 h'.2.1).2 h'))
      | refl e =>
        intro S T hS' hT'
        rcases pair (hT'.symm.trans hS') with e | e
        exacts [Subtype.ext e ▸ EqvGen.refl _, EqvGen.rel _ _ (Or.inl e)]
      | symm e f _ ih => exact fun S T hS' hT' => (ih T S hT' hS').symm _ _
      | trans e f g _ _ ih ih' =>
        intro S T hS' hT'
        obtain ⟨F, hF, hF'⟩ := f.2
        exact (ih S ⟨F, hF⟩ hS' hF').trans _ _ _ (ih' ⟨F, hF⟩ T hF' hT')
    exact key h A B rfl rfl

/-- In a family without crossings the component of a member consists of the member and its
complement. -/
theorem crossComponent_of_not_crosses
    (hE : ∀ S ∈ E, ∀ T ∈ E, ∀ H K : Subgroup G, ¬ AlmostInvariant.Crosses H K S T) (A A' : E)
    (hA : (A' : Set X) = (A : Set X)ᶜ) : crossComponent G E A = {A, A'} := by
  ext B
  constructor
  · intro hB
    have key (S T : E) (h : T ∈ crossComponent G E S) :
        (T : Set X) = S ∨ (T : Set X) = (S : Set X)ᶜ := by
      induction h with
      | rel S T h => exact Or.inr (h.resolve_right (hE S S.2 T T.2 _ _))
      | refl S => exact Or.inl rfl
      | symm S T _ ih => exact ih.imp Eq.symm fun e => by rw [e, compl_compl]
      | trans S T U _ _ ih ih' =>
        rcases ih with e | e <;> rcases ih' with e' | e' <;> simp [e, e']
    exact (key A B hB).imp Subtype.ext fun e => Subtype.ext (e.trans hA.symm)
  · rintro (rfl | rfl)
    exacts [EqvGen.refl _, EqvGen.rel _ _ (Or.inl hA)]

/-- In a nested family every component consists of one member and its complement. -/
theorem crossComponent_of_isNestedFamily (h : IsNestedFamily G E) (A : E) :
    crossComponent G E A = {A, ⟨(A : Set X)ᶜ, h.compl_mem A A.2⟩} := by
  refine crossComponent_of_not_crosses (fun S hS T hT H K hST => ?_) A _ rfl
  obtain ⟨h₁, h₂, h₃, h₄⟩ := wallsCross_of_crosses hST
  rcases h.isNested S hS T hT with e | e | e | e
  exacts [h₁.ne_empty e, h₂.ne_empty e, h₃.ne_empty (inter_comm T Sᶜ ▸ e),
    h₄.ne_empty (compl_union S T ▸ e)]

/-- Translates of components are components of translates. -/
theorem smul_mem_crossComponent (hE : ∀ (g : G), ∀ S ∈ E, g • S ∈ E) (g : G) {A B : E}
    (h : B ∈ crossComponent G E A) :
    (⟨g • (B : Set X), hE g B B.2⟩ : E) ∈ crossComponent G E ⟨g • (A : Set X), hE g A A.2⟩ := by
  induction h with
  | rel S T h =>
    refine EqvGen.rel _ _ (h.imp (fun e => ?_) fun h => ?_)
    · simp only [e, smul_set_compl]
    · have h' := h.smul g
      exact (AlmostInvariant.crosses_stabilizer_iff h'.1 h'.2.1).2 h'
  | refl S => exact EqvGen.refl _
  | symm S T _ ih => exact ih.symm _ _
  | trans S T U _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- **A chain of crossings.** Two vertical half-planes do not cross, but they are in one component
of every family that also contains a horizontal half-plane. -/
theorem mem_crossComponent_chain {E : Set (Set (ℤ × ℤ))} (A B C : E)
    (hA : (A : Set (ℤ × ℤ)) = {p | 0 ≤ p.1}) (hB : (B : Set (ℤ × ℤ)) = {p | 1 ≤ p.1})
    (hC : (C : Set (ℤ × ℤ)) = {p | 0 ≤ p.2}) :
    (∀ H K : Subgroup (Multiplicative (ℤ × ℤ)),
      ¬ AlmostInvariant.Crosses H K (A : Set (ℤ × ℤ)) B) ∧
      B ∈ crossComponent (Multiplicative (ℤ × ℤ)) E A := by
  refine ⟨fun H K => by rw [hA, hB]; exact not_crosses_parallel H K 0 1, ?_⟩
  have h₀ := crosses_halfPlane 0 0
  have h₁ := crosses_halfPlane 1 0
  rw [← hA, ← hC] at h₀
  rw [← hB, ← hC] at h₁
  exact (EqvGen.rel A C (Or.inr ((AlmostInvariant.crosses_stabilizer_iff h₀.1 h₀.2.1).2 h₀))).trans
    _ _ _ (EqvGen.symm _ _ (EqvGen.rel B C
      (Or.inr ((AlmostInvariant.crosses_stabilizer_iff h₁.1 h₁.2.1).2 h₁))))

/-- **Inessential intersections do not join components.** None of the four corners of the sets
`{0, 1, 2, …}` and `{-1, 1, 2, …}` of integers is empty, but two of them have one element only. The
sets are in different components of the family of these two sets and their complements. -/
theorem not_mem_crossComponent_inessential {A B : Set ℤ} (hA : A = Ici 0)
    (hB : B = insert (-1) (Ici 1)) (A' B' : ({A, Aᶜ, B, Bᶜ} : Set (Set ℤ))) (hA' : (A' : Set ℤ) = A)
    (hB' : (B' : Set ℤ) = B) :
    Published3.WallsCross A B ∧ B' ∉ crossComponent (Multiplicative ℤ) _ A' := by
  obtain ⟨-, -, hc, hX⟩ := not_crosses_inessential
  rw [← hA, ← hB] at hc hX
  have self (H K : Subgroup (Multiplicative ℤ)) (S : Set ℤ) :
      ¬ AlmostInvariant.Crosses H K S S := fun h => by
    simpa using (wallsCross_of_crosses h).2.1
  have hr {H K : Subgroup (Multiplicative ℤ)} {S T : Set ℤ} :
      AlmostInvariant.Crosses H K S Tᶜ ↔ AlmostInvariant.Crosses H K S T :=
    crosses_comm.trans (crosses_compl_left.trans crosses_comm)
  have hX' (H K : Subgroup (Multiplicative ℤ)) : ¬ AlmostInvariant.Crosses H K B A :=
    fun h => hX K H h.symm
  refine ⟨hc, fun h => ?_⟩
  rw [crossComponent_of_not_crosses ?_ A' ⟨Aᶜ, by simp⟩ (by rw [hA'])] at h
  · rcases h with h | h
    · obtain ⟨x, h₁, h₂⟩ := hc.2.1
      exact h₂ (by rwa [← hB', h, hA'])
    · obtain ⟨x, h₁, h₂⟩ := hc.1
      exact (show x ∉ B by rw [← hB', h]; exact fun h => h h₁) h₂
  · rintro _ (rfl | rfl | rfl | rfl) _ (rfl | rfl | rfl | rfl) <;>
      simp only [crosses_compl_left, hr, self, hX, hX', not_false_eq_true, implies_true]

end Published2.NestedSets.CrossComponentTests
