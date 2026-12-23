import Canon.Published3.PDG.Regular

/-!
# Tests for the regular module

The regular module is free on `1`: the morphisms from `A` to a p-DG module `M` correspond to the
elements of `M` of degree zero with zero differential.
-/

namespace Published3.PDG.RegularSanity

open CategoryTheory

universe u

/-- The differential of a p-DG algebra kills `1`. -/
theorem d_one {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} (A : PDG.Alg k p δ) : A.d 1 = 0 := by
  simpa using A.isPDGAlgebra.leibniz 1 1

/-- **The regular module is free on `1`**: a morphism of p-DG modules from `A` to `M` is given by
its value at `1`, which is any element of `M` of degree zero whose differential is zero. -/
theorem eval_one : ∀ {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} {A : PDG.Alg k p δ} (M : PDG.Mod A),
    Function.Injective (fun f : regular A ⟶ M => f.toLinearMap (1 : A.carrier)) ∧
      ∀ m : M.carrier, (∃ f : regular A ⟶ M, f.toLinearMap (1 : A.carrier) = m) ↔
        m ∈ M.grading 0 ∧ M.d m = 0 := by
  intro k _ p δ A M
  refine ⟨fun f g h => PDG.Mod.Hom.ext (LinearMap.ext_ring h), fun m => ⟨?_, fun ⟨h₀, hd⟩ => ?_⟩⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f.map_mem 0 _ A.isPDGAlgebra.graded.one_mem,
      (f.map_d 1).symm.trans ((congrArg f.toLinearMap (d_one A)).trans (map_zero _))⟩
  · refine ⟨⟨LinearMap.toSpanSingleton A.carrier M.carrier m, fun i a ha => ?_, fun a => ?_⟩,
      one_smul _ m⟩
    · have := M.smul_mem ha h₀
      rwa [add_zero] at this
    · change A.d a • m = M.d (a • m)
      rw [M.leibniz, hd, smul_zero, add_zero]

end Published3.PDG.RegularSanity
