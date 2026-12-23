/-
Tests for the branching rule of the Hecke algebras.
-/
import Canon.Lemmas.Links.Hecke.SeminormalRepresentation
import Canon.Lemmas.Links3.Hecke.Branching
import Canon.Published.Hecke.SeminormalRepresentation.Sanity

/-!
# Tests for `Published3.Hecke.branching`

* A tableau goes to its restriction, in the factor of its shape.
* The isomorphism commutes with the Hecke algebra on the smaller number of strands, which acts by
  `Published.Hecke.seminormalRepresentation`.
* The larger Hecke algebra does not respect the factors, if there are two of them.
-/

noncomputable section

namespace Published3
namespace HeckeBranchingSanity

open Hecke HeckeAlgebraB StandardTableau Published.Hecke Published.Links

variable {k : Type*} [Field k] {n : ℕ} {μ ν : YoungDiagram} (hν : ν.card = n + 1)

/-! ### The value at a tableau -/

/-- The diagram that is left when the largest number of a tableau is deleted. -/
abbrev smaller (t : StandardYoungTableau ν) : {μ : YoungDiagram // μ.card = n ∧ μ ≤ ν} :=
  ⟨shape t n, card_shape t (n.le_succ.trans hν.ge), shape_le t n⟩

/-- A tableau goes to its restriction to the numbers up to `n`, in the factor of the shape of this
restriction; the other factors of its image are zero. -/
theorem branching_tableau [DecidableEq {μ : YoungDiagram // μ.card = n ∧ μ ≤ ν}]
    (t : StandardYoungTableau ν) : branching k hν (Finsupp.single t 1) =
      Pi.single (smaller hν t) (Finsupp.single (restrict t (n.le_succ.trans hν.ge)) 1) := by
  have ht : restrictEquiv hν t = ⟨smaller hν t, restrict t (n.le_succ.trans hν.ge)⟩ := rfl
  funext ρ
  ext s
  change Finsupp.domLCongr (M := k) (R := k) (restrictEquiv hν) (Finsupp.single t 1) ⟨ρ, s⟩ = _
  rw [Finsupp.domLCongr_single, ht]
  by_cases h : ρ = smaller hν t
  · subst h
    rw [Pi.single_eq_same]
    classical simp [Finsupp.single_apply]
  · rw [Pi.single_eq_of_ne h]
    exact Finsupp.single_eq_of_ne fun h' => h (congrArg Sigma.fst h')

/-! ### The action of the Hecke algebras -/

/-- A standard tableau as a numbering of the cells. -/
def numbering (hμ : μ.card = n) :
    StandardYoungTableau μ ≃ Published.Young.StandardTableau μ.cells n :=
  (equivStd hμ).trans (StandardTableau.stdEquiv μ.isLowerSet.ordConnected).symm

/-- The numbers start at 1 in the tableau and at 0 in the numbering. -/
theorem numbering_apply (hμ : μ.card = n) (t : StandardYoungTableau μ) (c : μ.cells) :
    ((numbering hμ t).1 c : ℕ) + 1 = t.entry c.1.1 c.1.2 := by
  have h : (numbering hμ t).1.symm ((numbering hμ t).1 c) = c := Equiv.symm_apply_apply _ _
  have h₁ : (((numbering hμ t).1.symm ((numbering hμ t).1 c) : μ.cells) : ℕ × ℕ) =
      cell hμ t ((numbering hμ t).1 c) :=
    congrFun (congrArg Subtype.val ((StandardTableau.stdEquiv
      μ.isLowerSet.ordConnected).apply_symm_apply (equivStd hμ t))) _
  rw [← entry_cell hμ t, ← h₁, h]

/-- The seminormal representation of a Young diagram, on the span of its standard tableaux. -/
def rep {q : k} (hq : IsGeneric q) (hμ : μ.card = n) :
    HeckeAlgebraB k (q - 1) q n →ₐ[k] Module.End k (StandardYoungTableau μ →₀ k) :=
  ((Finsupp.domLCongr (numbering hμ)).symm.conjAlgEquiv k).toAlgHom.comp
    (seminormalRepresentation (s := 1) hq (by simp) (by simp) μ.cells μ.isLowerSet.ordConnected n)

/-- The representation on the sequences of the cells. -/
theorem equivStd_rep {q : k} (hq : IsGeneric q) (hμ : μ.card = n) (x : HeckeAlgebraB k (q - 1) q n)
    (f : StandardYoungTableau μ →₀ k) :
    Finsupp.domLCongr (R := k) (equivStd hμ) (rep hq hμ x f) =
      Seminormal.rep ((SeminormalQInt.isGeneric_iff q).2 hq) μ.isLowerSet.ordConnected n x
        (Finsupp.domLCongr (R := k) (equivStd hμ) f) := by
  have h (f : StandardYoungTableau μ →₀ k) :
      SeminormalRepresentation.tableauEquiv μ.isLowerSet.ordConnected
        (Finsupp.domLCongr (R := k) (numbering hμ) f) =
          Finsupp.domLCongr (R := k) (equivStd hμ) f := by
    ext s
    simp [SeminormalRepresentation.tableauEquiv, numbering]
  rw [← h, ← h, SeminormalRepresentation.rep_tableauEquiv]
  exact congrArg _ (LinearEquiv.apply_symm_apply _ _)

/-- The isomorphism is one of representations of the Hecke algebra on the smaller number of
strands. -/
theorem branching_rep {q : k} (hq : IsGeneric q) (x : HeckeAlgebraB k (q - 1) q n)
    (f : StandardYoungTableau ν →₀ k) (μ : {μ : YoungDiagram // μ.card = n ∧ μ ≤ ν}) :
    branching k hν (rep hq hν (incl _ _ n.le_succ x) f) μ =
      rep hq μ.2.1 x (branching k hν f μ) := by
  have hq' := (SeminormalQInt.isGeneric_iff q).2 hq
  refine (Finsupp.domLCongr (R := k) (equivStd μ.2.1)).injective ?_
  have h (f) := Links.HeckeBranching.branch_eq (ν := ⟨ν, hν⟩) ⟨⟨μ.1, μ.2.1⟩, μ.2.2⟩ hq' f
  rw [equivStd_rep]
  refine (h _).symm.trans ?_
  rw [equivStd_rep]
  refine (congrFun (Seminormal.Specht.branch_incl_smul hq' ⟨ν, hν⟩ x _) _).trans ?_
  exact congrArg (Seminormal.rep hq' _ n x) (h f)

/-- The larger Hecke algebra does not respect the factors: if there are two of them, it does not
keep the space of the elements that have no part in the first one. -/
theorem exists_branching_rep_ne_zero {q : k} (hq : IsGeneric q)
    {μ μ' : {μ : YoungDiagram // μ.card = n ∧ μ ≤ ν}} (h : μ ≠ μ') :
    ∃ (x : HeckeAlgebraB k (q - 1) q (n + 1)) (f : StandardYoungTableau ν →₀ k),
      branching k hν f μ = 0 ∧ branching k hν (rep hq hν x f) μ ≠ 0 := by
  classical
  by_contra! hW
  let e := Finsupp.domLCongr (M := k) (R := k) (numbering hν)
  let φ := LinearMap.proj (R := k) μ ∘ₗ (branching k hν).toLinearMap ∘ₗ e.symm.toLinearMap
  let ρ (m : ℕ) := seminormalRepresentation (a := q - 1) (b := q) (s := 1) hq (by simp) (by simp)
    ν.cells ν.isLowerSet.ordConnected m
  have hρ {m : ℕ} (hm : ν.card = m) : Hopf.IsIrreducibleRep (ρ m) := by
    subst hm
    exact SeminormalSanity.isIrreducibleRep hq _ _ ν
  have hφ (μ' : {μ : YoungDiagram // μ.card = n ∧ μ ≤ ν}) :
      ∃ w ≠ 0, φ w = (Pi.single μ' (Finsupp.single μ'.1.rowReadingTableau 1) :
        (μ : {μ : YoungDiagram // μ.card = n ∧ μ ≤ ν}) → StandardYoungTableau μ.1 →₀ k) μ :=
    ⟨e ((branching k hν).symm (Pi.single μ' (Finsupp.single μ'.1.rowReadingTableau 1))),
      by simp, by simp [φ]⟩
  obtain h₀ | h₀ := (hρ hν).2 (LinearMap.ker φ) fun x w hw => by
    have := hW x (e.symm w) hw
    rwa [show rep hq hν x (e.symm w) = e.symm (ρ (n + 1) x w) from
      congrArg (fun v => e.symm (ρ (n + 1) x v)) (e.apply_symm_apply w)] at this
  · obtain ⟨w, hw, h₁⟩ := hφ μ'
    rw [Pi.single_eq_of_ne h] at h₁
    exact hw ((Submodule.eq_bot_iff _).1 h₀ w h₁)
  · obtain ⟨w, -, h₁⟩ := hφ μ
    rw [Pi.single_eq_same, LinearMap.ker_eq_top.1 h₀] at h₁
    exact Finsupp.single_ne_zero.2 one_ne_zero h₁.symm

end HeckeBranchingSanity
end Published3

end
