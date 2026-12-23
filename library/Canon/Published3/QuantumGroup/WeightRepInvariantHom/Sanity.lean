/-
Tests for the morphisms from the trivial representation.
-/
import Canon.Published3.QuantumGroup.WeightRepInvariantHom
import Canon.Lemmas.Links3.QuantumGroup.VectorRepBasis

/-!
# Tests for the morphisms from the trivial representation

The identity of the trivial representation belongs to the vector `1`, and the isomorphism is
natural.  There is no morphism but zero from the trivial representation of `U_q(sl₂)` to the vector
representation.
-/

noncomputable section

universe u

open CategoryTheory

namespace Published3.QuantumGroup.WeightRep.InvariantHomTest

open _root_.QuantumGroup

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [CommRing k] {q : kˣ} (M N : WeightRep D k q)

/-- The identity of the trivial representation belongs to the vector `1`. -/
theorem symm_id : (((invariantsEquivHom (trivial D k q)).symm (𝟙 _) :
    (trivial D k q).invariants) : (trivial D k q).V) = (1 : k) :=
  rfl

variable {M N}

/-- A morphism sends invariant vectors to invariant vectors. -/
theorem map_mem (f : M ⟶ N) {v : M.V} (hv : v ∈ M.invariants) : f.1 v ∈ N.invariants := by
  obtain ⟨h1, h2⟩ := mem_invariants.1 hv
  refine mem_invariants.2 ⟨f.2.2.2 0 v h1, fun i => ⟨?_, ?_⟩⟩
  · exact (LinearMap.congr_fun (f.2.1 i) v).symm.trans
      ((congrArg f.1 (h2 i).1).trans (map_zero f.1))
  · exact (LinearMap.congr_fun (f.2.2.1 i) v).symm.trans
      ((congrArg f.1 (h2 i).2).trans (map_zero f.1))

/-- **Naturality.**  A morphism `f` takes the morphism of `v` to the morphism of `f v`. -/
theorem invariantsEquivHom_comp (f : M ⟶ N) (v : M.invariants) :
    invariantsEquivHom M v ≫ f = invariantsEquivHom N ⟨f.1 v, map_mem f v.2⟩ :=
  (invariantsEquivHom N).symm.injective (Subtype.ext (by
    rw [LinearEquiv.symm_apply_apply]
    exact congrArg f.1 (one_smul k v.1)))

/-- A morphism that belongs to an invariant vector other than `0` of a representation over a field
is injective. -/
theorem injective_of_ne_zero {k : Type u} [Field k] {q : kˣ} (M : WeightRep D k q)
    {v : M.invariants} (hv : v ≠ 0) : Function.Injective (invariantsEquivHom M v).1 :=
  smul_left_injective k (fun h => hv (Subtype.ext h))

/-- The only morphism from the trivial representation of `U_q(sl₂)` to the vector representation is
zero. -/
theorem eq_zero_of_vectorRep (f : trivial slTwo_pairing k q ⟶ vectorRep k q) : f = 0 := by
  have h1 : (vectorRep k q).invariants = ⊥ := eq_bot_iff.2 fun v hv => by
    have h1 := (mem_vectorRep_weight k q).1 (mem_invariants.1 hv).1
    refine (Submodule.mem_bot k).2 (funext fun j => ?_)
    fin_cases j
    · exact h1.1 one_ne_zero
    · exact h1.2 (by decide)
  refine (invariantsEquivHom _).symm.injective ((Subtype.ext ?_).trans (map_zero _).symm)
  exact (Submodule.mem_bot k).1 (h1.le ((invariantsEquivHom _).symm f).2)

end Published3.QuantumGroup.WeightRep.InvariantHomTest

end
