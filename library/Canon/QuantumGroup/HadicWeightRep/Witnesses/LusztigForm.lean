/-
The weight representations of the h-adic quantum group, for every form, as representations of
Lusztig's integral form.
-/
import Canon.Lemmas.Checks.QuantumGroupReps.HadicRootDatum
import Canon.QuantumGroup.HadicWeightRep.Sanity

/-!
# Weight representations and Lusztig's integral form

Whatever the form, the weight representations of the h-adic quantum group are the category
`Rep_ħ^fd(G)` of a reductive group `G`: the representations of Lusztig's integral form over `ℂ⟦ħ⟧`
at `q = exp ħ` on free modules of finite rank. The coroots of `G` are those that the form gives to
the simple roots. Conversely every reductive group has such forms, and each of them gives its
category.
-/

namespace QuantumGroup.HadicWeightRep

open CategoryTheory Checks.QuantumGroupReps PowerSeries

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- **Every form gives the category `Rep_ħ^fd(G)` of a reductive group.** The weight lattice `X` of
`G` consists of the elements of `Λ` that are integral for the form, the simple roots are the `α i`,
and the form gives the coroots. The equivalence keeps the modules and their weights. -/
theorem exists_equivalence_formalLusztigRep (hΛ : Λ.FG) {D : CartanDatum ι} (hD : D.IsFiniteType)
    (hn : D.IsNormalized) (hB : ∀ i j, B (α i) (α j) = D.pairing i j) :
    ∃ (X : AddSubgroup (Module.Dual ℂ 𝔥)) (_ : Module.Free ℤ X) (_ : Module.Finite ℤ X)
      (G : ReductiveDatum ι X),
      (∀ l, l ∈ X ↔ l ∈ Λ ∧ ∀ i, ∃ k : ℤ, 2 / B (α i) (α i) * B (α i) l = k) ∧
        (∀ i, G.root i = α i) ∧ (∀ i (l : X), B (α i) l = G.rootPairing i l) ∧
        ∃ Φ : HadicWeightRep Λ B α ⥤ FormalLusztigRep G, Φ.IsEquivalence ∧
          ∀ M, ∃ e : M.M ≃ₗ[ℂ⟦X⟧] (Φ.obj M).obj.V, ∀ l : X,
            (weightSpace M.H l).map e.toLinearMap = (Φ.obj M).obj.weight l := by
  obtain ⟨hfree, hfin, G, Φ, hroot, hco, hΦ, he⟩ :=
    exists_isEquivalence_formalLusztigRep (B := B) (α := α) hΛ hD hn hB
  exact ⟨integralWeights Λ B α, hfree, hfin, G, fun _ => Iff.rfl, hroot, hco, Φ, hΦ,
    fun M => (he M).imp fun _ h => h.1⟩

/-- **Every reductive group has its category `Rep_ħ^fd(G)`, whatever the form.** For a reductive
group `G` with the weight lattice `X` there are forms that give its simple roots their coroots, and
with each of them the weight representations are the representations of Lusztig's integral form for
`G`. The equivalence keeps the modules and their weights. -/
theorem exists_equivalence_of_isRootForm {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*}
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (G : ReductiveDatum ι X) :
    (∃ B : LinearMap.BilinForm ℂ (Module.Dual ℂ (X →+ ℂ)), IsRootForm G B) ∧
      ∀ (B : LinearMap.BilinForm ℂ (Module.Dual ℂ (X →+ ℂ))) [IsRootForm G B],
        ∃ Φ : HadicWeightRep (weightForm (Λ := X)).range B (simpleRoot G) ⥤ FormalLusztigRep G,
          Φ.IsEquivalence ∧ ∀ M, ∃ e : M.M ≃ₗ[ℂ⟦X⟧] (Φ.obj M).obj.V, ∀ x : X,
            (weightSpace M.H (weightForm x)).map e.toLinearMap = (Φ.obj M).obj.weight x :=
  ⟨exists_isRootForm_of_isFiniteType G, fun B _ => ⟨toFormal G B, inferInstance, fun M =>
    ⟨LinearEquiv.refl ℂ⟦X⟧ M.M, fun _ => Submodule.map_id _⟩⟩⟩

end QuantumGroup.HadicWeightRep
