import Canon.Homology.SpectralSequence
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The first page of the spectral sequence of a filtered complex

The first page of the spectral sequence of a filtered complex is the homology of the associated
graded complex.  As in `Canon.Homology.SpectralSequence` this is a statement about three modules
`A → B → C` with decreasing families of submodules.

## Main definitions

* `Published2.SpectralSequence.gradedMap`: the map that a filtered map induces on the graded
  pieces.
* `Published2.SpectralSequence.pageOneEquiv`: the isomorphism of the term `E_1^p` with the homology
  of the graded pieces.
-/

namespace Published2.SpectralSequence

open FilteredComplex

variable {R A B C : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] {FA : ℤ → Submodule R A} {FB : ℤ → Submodule R B}
  {FC : ℤ → Submodule R C}

/-- The map `F^p B / F^(p+1) B → F^p C / F^(p+1) C` of the graded pieces that a filtered map `d`
from `B` to `C` induces: a part of the differential of the associated graded complex. -/
def gradedMap (d : B →ₗ[R] C) (hd : ∀ p, FB p ≤ (FC p).comap d) (p : ℤ) :
    FB p ⧸ (FB (p + 1)).submoduleOf (FB p) →ₗ[R] FC p ⧸ (FC (p + 1)).submoduleOf (FC p) :=
  Submodule.mapQ _ _ (d.restrict (hd p)) fun _ hx => hd (p + 1) hx

/-- The class in the homology of the graded pieces of an element of `F^p B` that `dOut` sends into
`F^(p+1) C`. -/
def classOfCycle (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C) (hA : ∀ p, FA p ≤ (FB p).comap dIn)
    (hB : ∀ p, FB p ≤ (FC p).comap dOut) (p : ℤ) :
    cycles dOut FB FC 1 p →ₗ[R] LinearMap.ker (gradedMap dOut hB p) ⧸
      (LinearMap.range (gradedMap dIn hA p)).submoduleOf (LinearMap.ker (gradedMap dOut hB p)) :=
  Submodule.mkQ _ ∘ₗ (Submodule.mkQ _ ∘ₗ Submodule.inclusion inf_le_left).codRestrict _
    fun z => (Submodule.Quotient.mk_eq_zero _).2 z.2.2

private theorem cycles_zero (d : B →ₗ[R] C) (hd : ∀ p, FB p ≤ (FC p).comap d) (p : ℤ) :
    cycles d FB FC (1 - 1) p = FB p := by
  rw [cycles, sub_self, add_zero, inf_eq_left.2 (hd p)]

private theorem ker_classOfCycle (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C)
    (hA : ∀ p, FA p ≤ (FB p).comap dIn) (hB : ∀ p, FB p ≤ (FC p).comap dOut) (p : ℤ) :
    (boundaries dIn dOut FA FB FC 1 p).submoduleOf (cycles dOut FB FC 1 p) =
      LinearMap.ker (classOfCycle dIn dOut hA hB p) := by
  ext ⟨z, hz⟩
  rw [boundaries, cycles_zero dOut hB, cycles_zero dIn hA, sub_add_cancel]
  refine Iff.trans ?_ (Submodule.Quotient.mk_eq_zero _).symm
  constructor
  · intro h
    obtain ⟨u, hu, _, ⟨a, ha, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
    refine ⟨Submodule.Quotient.mk ⟨a, ha⟩, (Submodule.Quotient.eq _).2 ?_⟩
    change dIn a - (u + dIn a) ∈ FB (p + 1)
    rw [sub_add_cancel_right]
    exact neg_mem hu
  · rintro ⟨⟨a⟩, h⟩
    have h' : dIn a - z ∈ FB (p + 1) :=
      (Submodule.Quotient.eq ((FB (p + 1)).submoduleOf (FB p))).1 h
    exact Submodule.mem_sup.2
      ⟨z - dIn a, neg_sub (dIn a) z ▸ neg_mem h', dIn a, ⟨a, a.2, rfl⟩, sub_add_cancel _ _⟩

private theorem classOfCycle_surjective (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C)
    (hA : ∀ p, FA p ≤ (FB p).comap dIn) (hB : ∀ p, FB p ≤ (FC p).comap dOut) (p : ℤ) :
    Function.Surjective (classOfCycle dIn dOut hA hB p) := by
  rintro ⟨⟨⟨x⟩, hx⟩⟩
  exact ⟨⟨x, x.2, (Submodule.Quotient.mk_eq_zero
    ((FC (p + 1)).submoduleOf (FC p))).1 hx⟩, rfl⟩

/-- The term `E_1^p` of the spectral sequence of a filtered complex is the homology of the
associated graded complex: the kernel of the map that `dOut` induces on the graded piece
`F^p B / F^(p+1) B` modulo the image of the map that `dIn` induces.  The class of an element of
`F^p B` goes to its class.

Original citation: May, Ponto (2012), More Concise Algebraic Topology: Localization, Completion, and Model Categories, p.511.
See more: Stacks Project, Tag 012M
Convention: the filtrations decrease, the usual `F_p` being `F^(-p)`; it is enough that the two maps are filtered. -/
noncomputable def pageOneEquiv (dIn : A →ₗ[R] B) (dOut : B →ₗ[R] C)
    (hA : ∀ p, FA p ≤ (FB p).comap dIn) (hB : ∀ p, FB p ≤ (FC p).comap dOut) (p : ℤ) :
    page dIn dOut FA FB FC 1 p ≃ₗ[R] LinearMap.ker (gradedMap dOut hB p) ⧸
      (LinearMap.range (gradedMap dIn hA p)).submoduleOf (LinearMap.ker (gradedMap dOut hB p)) :=
  (Submodule.quotEquivOfEq _ _ (ker_classOfCycle dIn dOut hA hB p)).trans
    (LinearMap.quotKerEquivOfSurjective _ (classOfCycle_surjective dIn dOut hA hB p))

end Published2.SpectralSequence
