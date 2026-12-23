/-
Tests of the tensor-hom adjunction on homotopy categories.
-/
import Canon.Lemmas.Links3.PDG.BimoduleExamples
import Canon.Lemmas.PDG.Derived.ModCategory
import Canon.Published3.PDG.HomotopyAdjunction

/-!
# Tests of the tensor-hom adjunction on homotopy categories

* The bijection takes the class of a morphism to that of its transpose, and the unit and the counit
  are the classes of those for modules.
* An example over the field with three elements, in which a class that is not zero corresponds to
  the class of the identity.
-/

noncomputable section

open CategoryTheory

namespace Published3.PDG.HomotopyAdjunctionSanity

open _root_.PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A B : Alg k p δ}

/-- The class of a morphism `f : X ⊗_B N → M` corresponds to the class of its transpose. -/
theorem homEquiv_map (X : Bimodule A B) {N : Mod B} {M : Mod A} (f : X.tensorFunctor.obj N ⟶ M) :
    X.homotopyAdjunction.homEquiv ((toHomotopy B).obj N) ((toHomotopy A).obj M)
        ((toHomotopy A).map f) =
      (toHomotopy B).map (X.adjunction.homEquiv N M f) :=
  (X.homotopyAdjunction.homEquiv_unit _ _ _).trans <|
    ((toHomotopy B).map_comp (X.adjunction.unit.app N) (X.homFunctor.map f)).symm.trans <|
      congrArg (toHomotopy B).map (X.adjunction.homEquiv_unit N M f).symm

/-- The unit is the class of the unit for p-DG modules. -/
theorem unit_app (X : Bimodule A B) (N : Mod B) :
    X.homotopyAdjunction.unit.app ((toHomotopy B).obj N) =
      (toHomotopy B).map (X.adjunction.unit.app N) :=
  rfl

/-- The counit is the class of the evaluation `X ⊗_B HOM_A(X, M) → M`. -/
theorem counit_app (X : Bimodule A B) (M : Mod A) :
    X.homotopyAdjunction.counit.app ((toHomotopy A).obj M) =
      (toHomotopy A).map (X.adjunction.counit.app M) :=
  rfl

/-- Example. Over the field with three elements, for the field itself as a bimodule, the class of
the evaluation corresponds to the class of the identity, which is not zero. -/
theorem exists_homEquiv_ne_zero : ∃ (X : Bimodule (ground (ZMod 3) 3 0) (ground (ZMod 3) 3 0))
    (M : HomotopyCategory (ground (ZMod 3) 3 0)),
    X.homotopyAdjunction.homEquiv _ M (X.homotopyAdjunction.counit.app M) = 𝟙 _ ∧
      𝟙 (X.homotopyHom.obj M) ≠ 0 := by
  let A : Alg (ZMod 3) 3 0 := ground (ZMod 3) 3 0
  let M : Mod A := Mod.regular A
  let X : Bimodule A A := Bimodule.ofMod M
  refine ⟨X, (toHomotopy A).obj M, ?_, fun h => ?_⟩
  · rw [← Adjunction.homEquiv_symm_id, Equiv.apply_symm_apply]
  have hid : (LinearMap.id : M.carrier →ₗ[A.carrier] M.carrier) ∈ gradedHom M M :=
    le_iSup (mapsOfDegree M M) 0 fun j m hm => (add_zero j).symm ▸ hm
  have h₁ : (toHomotopy A).map (𝟙 (X.hom M)) = (toHomotopy A).map 0 :=
    h.trans ((toHomotopy A).map_zero _ _).symm
  rw [functor_map_eq_iff] at h₁
  obtain ⟨g, -, hg⟩ := h₁
  have hd : (X.hom M).d = 0 := LinearMap.ext fun f => Subtype.ext <| LinearMap.ext fun x =>
    (congrArg (fun y => 0 - y) (map_zero f.1)).trans (sub_zero _)
  have h₂ := hg ⟨LinearMap.id, hid⟩
  simp only [hd, Finset.sum_range_succ, Finset.sum_range_zero] at h₂
  have h₃ := congrArg (fun f : (X.hom M).carrier => f.1 (1 : ZMod 3)) h₂
  refine absurd (h₃.trans ?_) (show ¬ (1 : ZMod 3) - 0 = 0 by decide)
  simp only [pow_zero, pow_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Nat.add_one_sub_one, tsub_zero, LinearMap.zero_apply, add_zero, zero_add, Module.End.one_apply]
  exact congrArg (fun f : (X.hom M).carrier => f.1 (1 : ZMod 3)) (map_zero g)

end Published3.PDG.HomotopyAdjunctionSanity

end
