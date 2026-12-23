/-
The mapping classes that preserve a function of the punctures.
-/
import Canon.Lemmas.Published5.PunctureClasses
import Canon.Surface.MappingClassGroup
import Canon.Surface.Punctured

/-!
# Mapping classes that preserve a function of the punctures

A mapping class of a punctured surface permutes the punctures.  Those that preserve a given
function `lam` of the punctures form a subgroup of the mapping class group.  It acts on the
representations of quantum Teichmüller theory with central character `lam`.

## Main definition

* `Published5.cuspFunctionStabilizer hS o lam`: the subgroup of the mapping classes that preserve
  `lam`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Published5

variable {S Sbar X : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {j : S → Sbar}

/-- A homeomorphism of `Sbar` that extends one of `S` maps punctures to punctures. -/
theorem notMem_range_of_extends {φ : S ≃ₜ S} {φ' : Sbar ≃ₜ Sbar} (h : ∀ x, φ' (j x) = j (φ x))
    {P : Sbar} (hP : P ∉ Set.range j) : φ' P ∉ Set.range j := by
  rintro ⟨x, hx⟩
  exact hP ⟨φ.symm x, φ'.injective (by rw [h, φ.apply_symm_apply, hx])⟩

variable [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g n : ℕ}

/-- The mapping classes of a surface `S` of genus `g` with `n` punctures, oriented by `o`, that
**preserve the function** `lam` of the punctures.  The surface comes with its inclusion `j` into the
closed surface `Sbar`, and its punctures are the points of `Sbar` outside the image.  A
diffeomorphism `φ` of `S` extends in exactly one way to a homeomorphism `φ'` of `Sbar`, which
permutes the punctures.  Its class preserves `lam` when `lam Q = lam P` for all punctures `P` and
`Q` with `φ' P = Q`; the choice of `φ` in the class makes no difference
(`Published5.mk_mem_cuspFunctionStabilizer_iff`).

See more: standard textbooks
Convention: the values of `lam` may lie in any set; they are real numbers for a central character. -/
def cuspFunctionStabilizer (hS : Surface.IsPuncturedSurface j g n)
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) S) (lam : {P : Sbar // P ∉ Set.range j} → X) :
    Subgroup (Surface.Mod o (∅ : Set S)) :=
  Subgroup.map (QuotientGroup.mk' (Surface.smoothIsotopicToOne o (∅ : Set S)))
    { carrier := {φ | ∀ φ' : Sbar ≃ₜ Sbar, (∀ x, φ' (j x) = j ((φ : S ≃ₜ S) x)) →
        ∀ P Q : {P : Sbar // P ∉ Set.range j}, φ' P = Q → lam Q = lam P}
      one_mem' := fun φ' h P Q hQ => by
        have := hS.1.t2Space
        exact congrArg lam (Subtype.ext (hQ.symm.trans (congrFun
          (hS.denseRange.equalizer φ'.continuous continuous_id (funext h)) P)))
      mul_mem' := fun {φ ψ} hφ hψ χ hχ P Q hQ => by
        obtain ⟨ψ', hψ'⟩ := exists_homeomorph_extends hS (ψ : S ≃ₜ S)
        refine (hφ (ψ'.symm.trans χ) (fun x => ?_) ⟨ψ' P, notMem_range_of_extends hψ' P.2⟩ Q
          (by simpa using hQ)).trans (hψ ψ' hψ' P _ rfl)
        obtain ⟨y, rfl⟩ := (ψ : S ≃ₜ S).surjective x
        rw [← hψ', Homeomorph.trans_apply, ψ'.symm_apply_apply, hχ]
        rfl
      inv_mem' := fun {φ} hφ χ hχ P Q hQ => by
        refine (hφ χ.symm (fun x => χ.symm_apply_eq.2 ?_) Q P (χ.symm_apply_eq.2 hQ.symm)).symm
        rw [hχ]
        exact congrArg j ((φ : S ≃ₜ S).symm_apply_apply x).symm }

end Published5

end
