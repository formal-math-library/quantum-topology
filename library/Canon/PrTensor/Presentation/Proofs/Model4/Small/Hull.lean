import Canon.PrTensor.Presentation.Proofs.Model4.Small.Approximation
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Closure
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Defs

/-!
# Small hulls in diagrams of homotopically small Kan complexes

In a diagram of homotopically `w`-small Kan complexes on a small category every `w`-small family
of simplices lies in a `w`-small subdiagram of Kan complexes whose inclusion is a levelwise weak
homotopy equivalence: close it under chosen fillers of horns and chosen extensions of boundaries.

## Main results

* `BraidedDualizability.BrTensModel.Small.exists_hull`
-/

universe w v

open CategoryTheory Simplicial Opposite HigherCat

namespace BraidedDualizability.BrTensModel.Small

variable {J : Type} [SmallCategory J] {D : J ⥤ SSet.{v}}

/-- Chosen fillers of horns and chosen extensions of boundaries, as rules. -/
noncomputable def hullRules [∀ j, SSet.KanComplex (D.obj j)]
    (hD : ∀ j, IsHoSmall.{w} (D.obj j)) : Rules.{w} D where
  Shape := (J × Σ n : ℕ, Fin (n + 2)) ⊕ (J × ℕ)
  arity _ := 1
  src q _ := q.elim (fun h => h.1) fun b => b.1
  dom q _ :=
    match q with
    | .inl h => (Λ[h.2.1 + 1, h.2.2] : SSet.{v})
    | .inr b => (∂Δ[b.2] : SSet.{v})
  finite q _ :=
    match q with
    | .inl _ => inferInstance
    | .inr _ => inferInstance
  out q :=
    match q with
    | .inl _ => fun p => simplexFamily {(SSet.KanComplex.hornFilling (p 0)).choose}
    | .inr b => fun p => simplexFamily (hD b.1 b.2 (p 0)).choose
  isSmall_out q :=
    match q with
    | .inl _ => fun _ => isSmall_simplexFamily _
    | .inr b => fun p =>
      have := (hD b.1 b.2 (p 0)).choose_spec.1
      isSmall_simplexFamily _

/-- A small family of simplices of a diagram of homotopically small Kan complexes lies in a small
subdiagram of Kan complexes whose inclusion is a levelwise weak homotopy equivalence. -/
theorem exists_hull [∀ j, SSet.KanComplex (D.obj j)] (hD : ∀ j, IsHoSmall.{w} (D.obj j))
    (T : Family D) (hT : T.IsSmall.{w}) :
    ∃ K : Subdiagram D, K.family.IsSmall.{w} ∧ (∀ j m, T j m ⊆ (K.sub j).obj m) ∧
      (∀ j, SSet.KanComplex (K.sub j : SSet)) ∧ ∀ j, IsWeakEquivalence (K.ι.app j) := by
  obtain ⟨K, hK, hTK, hρ⟩ := exists_small_closed (hullRules hD) T hT
  have hKan : ∀ j, SSet.KanComplex (K.sub j : SSet) := fun j => K.kanComplex j fun n i b hb =>
    ⟨_, (SSet.KanComplex.hornFilling b).choose_spec.symm,
      hρ (.inl (j, ⟨n, i⟩)) (fun _ => b) (fun _ => hb) j _
        (yonedaEquiv_mem_simplexFamily (Set.mem_singleton _))⟩
  refine ⟨K, hK, hTK, hKan, fun j => ?_⟩
  have : SSet.KanComplex (K.diagram.obj j) := hKan j
  refine isWeakEquivalence_of_approximates fun n a τ hτ => ?_
  obtain ⟨-, hS, hall⟩ := (hD j n (a ≫ (K.sub j).ι)).choose_spec
  obtain ⟨σ, hσS, R, h₀, h₁, hR⟩ := hall τ hτ
  obtain ⟨σ', hσ'⟩ := K.exists_lift σ
    (hρ (.inr (j, n)) (fun _ => a ≫ (K.sub j).ι) (fun _ m x => (a.app m x).2) j _
      (yonedaEquiv_mem_simplexFamily hσS))
  refine ⟨σ', R, ?_, h₀.trans hσ'.symm, h₁, hR.trans (Category.assoc _ _ _)⟩
  refine (cancel_mono (K.sub j).ι).1 ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hσ').trans (hS σ hσS))

end BraidedDualizability.BrTensModel.Small
