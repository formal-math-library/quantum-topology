import Canon.Bridge.Proofs.HigherBord.Comparison.Criterion
import Canon.TangleGeneral.Local.Proofs.Deformations

/-!
# Deforming continuous families into a class of members

The continuous families of a model over topological simplices pull back along continuous maps of
parameters.  So the families all of whose members lie in a class form a Kan complex, and they
include by a weak equivalence as soon as each family with members in the class over the boundary
extends to members over the simplex times the interval which form families along every simplex of
parameters, start at it and lie in the class at the end and over the boundary.

## Main definitions

* `TangleGeneral.Continuous.contPullbacks F`: the pullbacks of continuous families.
* `TangleGeneral.Continuous.pointwiseSub F Q`: the families with members in a class.

## Main results

* `TangleGeneral.Continuous.kanComplex_pointwiseSub`
* `TangleGeneral.Continuous.isWeakEquivalence_pointwiseSub_ι`: the criterion.
-/

open CategoryTheory Simplicial Opposite HigherBord
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Continuous

variable (F : FamilyModel)

/-- Pullbacks of continuous families along continuous maps of parameters. -/
def contPullbacks : Local.Pullbacks F.cont where
  pull u v := ⟨v.1 ∘ u, F.isFamily_comp v.2 u⟩
  pull_map _ _ := rfl
  pull_pull _ _ _ := rfl

/-- The families all of whose members lie in a class. -/
def pointwiseSub (Q : F.Member → Prop) : F.cont.Subcomplex where
  obj _ := {v | ∀ s, Q (v.1 s)}
  map f _ hv s := hv (Canon.TopologicalSimplex.map f.unop s)

/-- Membership is decided at each parameter. -/
theorem mem_pointwiseSub_iff {Q : F.Member → Prop} {l : ℕ} (v : F.cont _⦋l⦌) :
    v ∈ (pointwiseSub F Q).obj (op ⦋l⦌) ↔ ∀ s : Canon.TopologicalSimplex l,
      (contPullbacks F).pull (ContinuousMap.const (Canon.TopologicalSimplex 0) s) v ∈
        (pointwiseSub F Q).obj (op ⦋0⦌) :=
  ⟨fun h s _ ↦ h s, fun h s ↦ h s (stdSimplex.vertex 0)⟩

/-- The families with members in a class form a Kan complex. -/
theorem kanComplex_pointwiseSub (Q : F.Member → Prop) :
    SSet.KanComplex (pointwiseSub F Q : SSet.{0}) :=
  have := F.kanComplex_cont
  (contPullbacks F).kanComplex_of_pointwise _ (mem_pointwiseSub_iff F)

/-- Members over the simplex times the interval which form families along each simplex, start at
a family and lie in the class at the end and over the boundary deform it into the class. -/
theorem deforms_of_isFamily {Q : F.Member → Prop} {l : ℕ} (v : F.cont _⦋l⦌)
    {W : Canon.TopologicalSimplex l × I → F.Member}
    (hW : ∀ {a : ℕ} (w : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex l × I)),
      F.IsFamily (W ∘ w))
    (h₀ : ∀ s, W (s, 0) = v.1 s) (h₁ : ∀ s, Q (W (s, 1)))
    (hbd : ∀ s : Canon.TopologicalSimplex l, (∃ i, s.1 i = 0) → ∀ r, Q (W (s, r))) :
    (contPullbacks F).Deforms (pointwiseSub F Q) v := by
  refine ⟨fun w ↦ ⟨fun t ↦ W ((w t).2, (w t).1),
      hW ((ContinuousMap.snd.comp w).prodMk (ContinuousMap.fst.comp w))⟩,
    fun _ _ ↦ rfl, fun u ↦ Subtype.ext (funext fun t ↦ h₀ (u t)), fun {a} w hw t ↦ ?_⟩
  rcases hw t with h | h
  · change Q (W ((w t).2, (w t).1))
    rw [h]
    exact h₁ _
  · exact hbd _ h _

/-- **The criterion**: if each family with members in the class over the boundary extends to
members over the simplex times the interval which form families along each simplex, start at it
and lie in the class at the end and over the boundary, the class includes by a weak equivalence. -/
theorem isWeakEquivalence_pointwiseSub_ι (Q : F.Member → Prop)
    (h : ∀ {l : ℕ} (v : F.cont _⦋l⦌),
      (∀ s : Canon.TopologicalSimplex l, (∃ i, s.1 i = 0) → Q (v.1 s)) →
      ∃ W : Canon.TopologicalSimplex l × I → F.Member,
        (∀ {a : ℕ} (w : C(Canon.TopologicalSimplex a, Canon.TopologicalSimplex l × I)),
          F.IsFamily (W ∘ w)) ∧
        (∀ s, W (s, 0) = v.1 s) ∧ (∀ s, Q (W (s, 1))) ∧
        ∀ s : Canon.TopologicalSimplex l, (∃ i, s.1 i = 0) → ∀ r, Q (W (s, r))) :
    Canon.IsWeakEquivalence (pointwiseSub F Q).ι := by
  have := F.kanComplex_cont
  have := kanComplex_pointwiseSub F Q
  refine (contPullbacks F).isWeakEquivalence_ι_of_deformations _ fun {l} v hv ↦ ?_
  obtain ⟨W, hW, h₀, h₁, hbd⟩ := h v fun s ⟨i, hi⟩ ↦ by
    cases l with
    | zero =>
      have h₁ := s.2.2
      rw [Fin.sum_univ_one, Subsingleton.elim (α := Fin 1) 0 i] at h₁
      exact absurd (hi.symm.trans h₁) zero_ne_one
    | succ l =>
      obtain ⟨u, rfl⟩ := Canon.TopologicalSimplex.exists_map_δ_eq i s hi
      exact hv (SimplexCategory.δ i) (fun hs ↦ by
        obtain ⟨j, hj⟩ := hs i
        exact Fin.succAbove_ne i j hj) u
  exact deforms_of_isFamily F v hW h₀ h₁ hbd

end TangleGeneral.Continuous
