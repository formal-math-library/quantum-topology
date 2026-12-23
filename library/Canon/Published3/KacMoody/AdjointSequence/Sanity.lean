/-
Tests for the signed sequence of the adjoint of a 1-morphism.
-/
import Canon.KacMoody.BarPrime
import Canon.KacMoody.DividedPower.Idempotent
import Canon.KacMoody.TwoCategory.Sanity
import Canon.Published3.KacMoody.RightAdjoint

namespace Published3

open CategoryTheory KacMoody PresentedBicategory

universe u v w

variable {I : Type u}

/-- The adjoint of `E_i F_j` is `E_j F_i`. -/
theorem adjointSequence_pair (i j : I) :
    adjointSequence [(1, i), (-1, j)] = [(1, j), (-1, i)] := by
  simp [adjointSequence]

/-- The adjoint of `E_i E_j F_l` is `E_l F_j F_i`. -/
theorem adjointSequence_triple (i j l : I) :
    adjointSequence [(1, i), (1, j), (-1, l)] = [(1, l), (-1, j), (-1, i)] := by
  simp [adjointSequence]

/-- The sequence of the adjoint of a sequence with one more term. -/
theorem adjointSequence_cons (t : ℤˣ × I) (s : List (ℤˣ × I)) :
    adjointSequence (t :: s) = adjointSequence s ++ [(-t.1, t.2)] := by
  simp [adjointSequence]

/-- The adjoint of the adjoint is the 1-morphism itself. -/
theorem adjointSequence_adjointSequence (s : List (ℤˣ × I)) :
    adjointSequence (adjointSequence s) = s := by
  simp [adjointSequence, List.map_reverse, Function.comp_def]

/-- The adjoint of a composite is the composite of the adjoints in the opposite order. -/
theorem adjointSequence_append (s t : List (ℤˣ × I)) :
    adjointSequence (s ++ t) = adjointSequence t ++ adjointSequence s := by
  simp [adjointSequence]

/-- The sequence of the adjoint is the one that belongs to the right duals in the 2-category `Ā'`
of Rouquier. -/
theorem adjointSequence_eq_dualWord (s : List (ℤˣ × I)) : adjointSequence s = dualWord s :=
  rfl

variable {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]

/-- A single term is left adjoint to the opposite term. -/
theorem nonempty_adjunction_single (t : ℤˣ × I) (lam mu : X) (ht : wordAct (act α) [t] lam = mu)
    (ht' : wordAct (act α) [(-t.1, t.2)] mu = lam) :
    Nonempty (Bicategory.Adjunction
      (homMk [t] ht : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu) (homMk [(-t.1, t.2)] ht')) := by
  obtain ⟨ε, i⟩ := t
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have e1 : lam + α i = mu := by simpa [act, wordAct] using ht
    subst e1
    exact ⟨Sanity.U_adjunction k α h Q c i lam⟩
  · have e1 : mu + α i = lam := by simpa [act, wordAct] using ht'
    subst e1
    exact ⟨Sanity.U_adjunction' k α h Q c i mu⟩

/-- **The adjoint.**  In the 2-category of Khovanov and Lauda the 1-morphism of the sequence
`adjointSequence s` is right adjoint to the 1-morphism of `s`. -/
theorem nonempty_adjunction (s : List (ℤˣ × I)) (lam mu : X)
    (hs : wordAct (act α) s lam = mu) (hs' : wordAct (act α) (adjointSequence s) mu = lam) :
    Nonempty (Bicategory.Adjunction
      (homMk s hs : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu) (homMk (adjointSequence s) hs')) := by
  induction s generalizing mu with
  | nil =>
    subst hs
    exact ⟨Bicategory.Adjunction.id _⟩
  | cons t s ih =>
    obtain ⟨adj⟩ := ih (wordAct (act α) s lam) rfl (wordAct_adjointSequence α s lam)
    have h1 : wordAct (act α) [(-t.1, t.2)] mu = wordAct (act α) s lam := by
      rw [← hs]
      simp [act, wordAct]
    obtain ⟨adj'⟩ := nonempty_adjunction_single k α h Q c t (wordAct (act α) s lam) mu hs h1
    refine ⟨?_⟩
    convert adj.comp adj' using 1
    · exact Subtype.ext rfl
    · exact Subtype.ext (adjointSequence_cons t s)

/-- The 1-morphism of the sequence `adjointSequence s` is also left adjoint to that of `s`. -/
theorem nonempty_adjunction' (s : List (ℤˣ × I)) (lam mu : X)
    (hs : wordAct (act α) s lam = mu) (hs' : wordAct (act α) (adjointSequence s) mu = lam) :
    Nonempty (Bicategory.Adjunction
      (homMk (adjointSequence s) hs' : U.obj k α h Q c mu ⟶ U.obj k α h Q c lam) (homMk s hs)) := by
  have h1 : wordAct (act α) (adjointSequence (adjointSequence s)) lam = mu := by
    rw [adjointSequence_adjointSequence, hs]
  have h2 : (homMk (adjointSequence (adjointSequence s)) h1 :
      U.obj k α h Q c lam ⟶ U.obj k α h Q c mu) = homMk s hs :=
    Subtype.ext (adjointSequence_adjointSequence s)
  exact h2 ▸ nonempty_adjunction k α h Q c (adjointSequence s) mu lam hs' h1

end Published3
