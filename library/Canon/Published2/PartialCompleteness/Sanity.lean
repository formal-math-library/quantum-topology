import Canon.Lemmas.FurtherTheory.Condensation.EvalNerveComplete
import Canon.Lemmas.HigherCat.UnderlyingSegalTwoComplete
import Canon.Lemmas.Links2.NUpleSegal.Examples
import Canon.Lemmas.Links2.NUpleSegal.SegalMaps
import Canon.Lemmas.SimplicialPresheaf.Discrete
import Canon.Published2.PartialCompleteness

/-!
# Tests for Segal spaces that are complete in the later directions

The extreme cases; the conditions for a 2-fold Segal space that is complete in its second direction;
and the nerve of a category, spread constantly along the other directions, which is always complete
after the first direction, and complete when the category has no isomorphisms but identities.
-/

namespace Published2.PartialCompletenessSanity

universe u

open CategoryTheory HigherCat Limits Opposite PartialCompleteness Simplicial

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} n}

/-- Completeness after fewer directions is the stronger condition. -/
theorem isCompleteAfter_mono {m m' : ℕ} (h : IsCompleteAfter m X) (hm : m ≤ m') :
    IsCompleteAfter m' X :=
  ⟨h.isFibrant, h.isNFoldSegal, fun i hi => h.satisfiesCSS i (hm.trans hi)⟩

/-- Complete after no direction means complete: these are the fibrant complete n-fold Segal
spaces. -/
theorem isCompleteAfter_zero_iff :
    IsCompleteAfter 0 X ↔
      SimplicialPresheaf.injectiveFibrations _ (terminal.from X) ∧ IsCompleteNFoldSegal X :=
  ⟨fun h => ⟨h.isFibrant, h.isNFoldSegal, fun _ => NUpleSegal.kanComplex_of_injectiveFibrations h.isFibrant _,
      fun i => h.satisfiesCSS i i.val.zero_le⟩,
    fun h => ⟨h.1, h.2.1, fun i _ => h.2.2.2 i⟩⟩

/-- After all `n` directions nothing is left to be asked: these are the fibrant n-fold Segal
spaces. -/
theorem isCompleteAfter_self_iff :
    IsCompleteAfter n X ↔
      SimplicialPresheaf.injectiveFibrations _ (terminal.from X) ∧ IsNFoldSegal X :=
  ⟨fun h => ⟨h.isFibrant, h.isNFoldSegal⟩, fun h => ⟨h.1, h.2, fun i hi => absurd i.2 hi.not_gt⟩⟩

/-- A 2-fold Segal space is complete in its second direction when for every `p` the simplicial space
`q ↦ X_{p, q}` is a complete Segal space. -/
theorem isCompleteAfter_one_iff {X : NUpleSimplicialSpace.{u} 2} :
    IsCompleteAfter 1 X ↔
      SimplicialPresheaf.injectiveFibrations _ (terminal.from X) ∧ IsNFoldSegal X ∧
        ∀ k : Fin 2 → SimplexCategory, IsCompleteSegalSpace (X.slice 1 k) := by
  have h1 : SatisfiesCSS X 1 ↔ ∀ k : Fin 2 → SimplexCategory, IsCompleteSegalSpace (X.slice 1 k) :=
    forall_congr' fun k => by rw [show zeroAfter 1 k = k from zeroAfter_last (n := 1) k]
  refine ⟨fun h => ⟨h.isFibrant, h.isNFoldSegal, h1.1 (h.satisfiesCSS 1 le_rfl)⟩,
    fun h => ⟨h.1, h.2.1, fun i hi => ?_⟩⟩
  obtain rfl : i = 1 := by omega
  exact h1.2 h.2.2

section nerve

variable (n) (C : Type u) [Category.{u} C]

/-- The nerve of `C` in the first of `n + 1` directions, constant along the others. -/
abbrev spread : NUpleSimplicialSpace.{u} (n + 1) :=
  ((Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0).op ⋙ nerve C) ⋙ HigherCat.discrete

/-- Example. The nerve of a category, constant along the other directions, is complete after the
first direction, whatever isomorphisms the category has. -/
theorem isCompleteAfter_one_spread : IsCompleteAfter 1 (spread n C) := by
  have hfix : ∀ (i : Fin n) (k : Fin (n + 1) → SimplexCategory),
      IsCompleteSegalSpace (((sliceFunctor i.succ k).op ⋙
        (Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0).op ⋙ nerve C) ⋙ HigherCat.discrete) :=
    fun i k => (FurtherTheory.Condensation.isCompleteSegalSpace_discrete_of_const
      ((nerve C).obj (op (k 0)))).of_iso (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        rfl)
  refine ⟨DiscretePresheaf.injectiveFibrations_disc _,
    (isNFoldSegal_comp_discrete_iff _).2 ⟨fun i k => ?_, fun i k l => ?_⟩, fun i hi => ?_⟩
  · induction i using Fin.cases with
    | zero => exact (inferInstance : SSet.IsStrictSegal (nerve C))
    | succ i => exact (isSegalSpace_comp_discrete_iff_isStrictSegal _).1 (hfix i k).1
  · induction i using Fin.cases with
    | zero =>
      have e : ∀ f : ⦋0⦌ ⟶ ⦋0⦌, Function.Bijective ((nerve C).map f.op) := fun f => by
        rw [Subsingleton.elim f (𝟙 _), op_id, (nerve C).map_id]
        exact Function.bijective_id
      exact e _
    | succ i => exact (Function.bijective_id : Function.Bijective (id : (nerve C).obj (op (k 0)) →
        _))
  · induction i using Fin.cases with
    | zero => exact absurd hi (by simp)
    | succ i => exact (satisfiesCSS_comp_discrete_iff _ i.succ).2 fun k => hfix i _

/-- It is complete exactly when the category has no isomorphisms but identities. -/
theorem isCompleteAfter_zero_spread_iff :
    IsCompleteAfter 0 (spread n C) ↔
      ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h := by
  have h := isCompleteAfter_one_spread n C
  rw [← isCompleteSegalSpace_nerve_comp_discrete_iff]
  refine ⟨fun h0 => ?_, fun h0 => ⟨h.isFibrant, h.isNFoldSegal, fun i _ => ?_⟩⟩
  · exact h0.satisfiesCSS 0 le_rfl (zeroIndex (n + 1))
  · induction i using Fin.cases with
    | zero => exact fun k => h0
    | succ i => exact h.satisfiesCSS i.succ (by simp)

end nerve

/-- Non-example. The category with two isomorphic objects and no other arrows than the necessary
ones gives a 2-fold Segal space that is complete in its second direction only. -/
theorem isCompleteAfter_codiscrete :
    IsCompleteAfter 1 (spread 1 (Codiscrete Bool)) ∧ ¬ IsCompleteAfter 0 (spread 1 (Codiscrete Bool)) :=
  ⟨isCompleteAfter_one_spread 1 _, fun h => not_forall_isIso_eq_eqToHom_codiscrete_bool
    ((isCompleteAfter_zero_spread_iff 1 _).1 h)⟩

end Published2.PartialCompletenessSanity
