/-
The semisimple quotient of the tilting modules at a level: modularity and simple classes.
-/
import Canon.Lemmas.ReshetikhinTuraev.Tilting.LevelQuotient
import Canon.Tilting.Modular.Proofs

/-!
# The category of a quantum group at a level

Let `C` be the Cartan datum of a simple Lie algebra, `k` a level and
`s = exp(π i / (m (k + h^∨) D))`.  The modularity theorem for tilting modules at `κ = k + h^∨`,
in which the square of `q = s ^ D` has order `m κ`, gives the category of the level: its braiding
and twist act through the R-matrix and the ribbon element along every reduced word of the longest
element, its quotient by the negligible morphisms is modular, and the alcove at `m κ`, which is
the set of weights of level `k`, indexes the simple objects of the quotient.

## Main statements

* `ReshetikhinTuraev.exists_isModular_levelQuotient`: the modular category of a level.
-/

open QuantumGroup CategoryTheory MonoidalCategory

namespace ReshetikhinTuraev

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The tilting modules at the root of unity of level `k` have the braiding and the twist of the
R-matrix, their quotient by the negligible morphisms is a modular spherical fusion category, and
the weights of level `k` index its simple classes. -/
theorem exists_isModular_levelQuotient (hC : C.IsSimple) (k : ℕ) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.rootLengthRatio * (k + C.dualCoxeterNumber) * C.index))) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, Tilting.isTilting C (s ^ C.index) M → Tilting.isTilting C (s ^ C.index) Mᘁ))
      (_ : (Tilting.isTilting C (s ^ C.index)).IsMonoidal)
      (_ : BraidedCategory (Tilting.isTilting C (s ^ C.index)).FullSubcategory)
      (θ : 𝟭 (Tilting.isTilting C (s ^ C.index)).FullSubcategory ≅
        𝟭 (Tilting.isTilting C (s ^ C.index)).FullSubcategory),
      let N := TensorIdeal.negligible ℂ (Tilting.isTilting C (s ^ C.index)).FullSubcategory
      (∀ w, C.IsLongestWord w →
        ∀ (X Y : (Tilting.isTilting C (s ^ C.index)).FullSubcategory) (t : (X.obj ⊗ Y.obj).V),
          (β_ X Y).hom.hom t = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w t) ∧
      (∀ w, C.IsLongestWord w →
        ∀ (X : (Tilting.isTilting C (s ^ C.index)).FullSubcategory) (v : X.obj.V),
          (θ.hom.app X).hom v = RestrictedUq.twist C s X.obj.ρ w v) ∧
      TensorCat.IsRibbon θ ∧
      IsSpherical N.Quotient ∧
      TensorCat.IsModular ℂ (TensorIdeal.Quotient.natIsoId N θ) ∧
      TensorCat.IsFusion ℂ N.Quotient ∧
      ∃ e : C.levelWeights k ≃ TensorCat.SimpleClass N.Quotient,
        ∀ x : C.levelWeights k,
          ∃ T : (Tilting.isTilting C (s ^ C.index)).FullSubcategory,
          Tilting.IsIndecomposableTilting C (s ^ C.index) (x : I → ℤ) T.obj ∧
          Nonempty ((e x).out ≅ N.quotientMonoidalFunctor.1.obj T) := by
  have : Fact C.IsFiniteType := ⟨hC.1⟩
  have hκ : C.dualCoxeterNumber ≤ k + C.dualCoxeterNumber := Nat.le_add_left _ _
  have hs' : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber : ℕ) * C.index)) := by
    rw [hs, Nat.cast_add]
    rfl
  obtain ⟨hD, hM, br, θ, hrib, hfus, hsph, hmod, -⟩ :=
    Tilting.isModular_quotient_negligible_proved C hC (k + C.dualCoxeterNumber) hκ s hs'
  have hform := (Tilting.isRibbonStructure_iff_forall_isLongestWord C s).1 hrib
  refine ⟨hD, hM, br, θ, fun w hw X Y => (hform w hw X Y).1, fun w hw X => (hform w hw X X).2,
    hrib.isRibbon, hsph, hmod, hfus, ?_⟩
  have hord := (Tilting.orderOf_of_eq_exp C hC hκ hs').2
  obtain ⟨_, _, _, _, _, h1, h2, h3⟩ := Tilting.isFusion_quotient_negligible_proved C hC
    (s ^ C.index) (Tilting.isOfFinOrder_zpow_index_of_eq_exp hC hκ hs')
    (fun h => absurd (hord ▸ dvd_mul_right _ _) h)
    (fun _ => by rw [hord, Nat.mul_div_cancel_left _ hC.lacingNumber_pos]; exact hκ)
  rw [hord, Tilting.alcove_lacingNumber_mul_eq_levelWeights C hC k] at h1 h2 h3
  exact Tilting.exists_simpleClass_equiv_of_indexing C hC.1 _ _ h1 h2 h3

end ReshetikhinTuraev
