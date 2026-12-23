import Canon.Homology.SpectralSequence

/-!
# Maps of spectral sequences induced by maps of filtered complexes

A chain map between filtered complexes that respects the filtrations induces a linear map on each
term `E_r^p` of their spectral sequences. As in `Canon.Homology.SpectralSequence`, everything is
local: three consecutive terms `A → B → C` of one complex, three consecutive terms
`A' → B' → C'` of the other, and the three components of the chain map between them.

## Main definitions

* `Published.SpectralSequence.pageMap`: the induced map `E_r^p → E'_r^p`.
-/

namespace Published.SpectralSequence

open FilteredComplex

variable {R : Type*} [Ring R] {A B C A' B' C' : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C'] [Module R C']
  {dIn : A →ₗ[R] B} {dOut : B →ₗ[R] C} {dIn' : A' →ₗ[R] B'} {dOut' : B' →ₗ[R] C'}
  {FA : ℤ → Submodule R A} {FB : ℤ → Submodule R B} {FC : ℤ → Submodule R C}
  {FA' : ℤ → Submodule R A'} {FB' : ℤ → Submodule R B'} {FC' : ℤ → Submodule R C'}
  {fA : A →ₗ[R] A'} {fB : B →ₗ[R] B'} {fC : C →ₗ[R] C'}

/-- A chain map that respects the filtrations carries the cycles up to filtration `r` of one
complex into those of the other. -/
theorem cycles_le_comap (hOut : fC ∘ₗ dOut = dOut' ∘ₗ fB) (hB : ∀ p, FB p ≤ (FB' p).comap fB)
    (hC : ∀ p, FC p ≤ (FC' p).comap fC) (r p : ℤ) :
    cycles dOut FB FC r p ≤ (cycles dOut' FB' FC' r p).comap fB := by
  intro z hz
  have h : fC (dOut z) = dOut' (fB z) := LinearMap.congr_fun hOut z
  exact ⟨hB p hz.1, (congrArg (· ∈ FC' (p + r)) h).mp (hC (p + r) hz.2)⟩

/-- A chain map that respects the filtrations carries the submodule by which `Z_r^p` is divided
for one complex into the one for the other. -/
theorem boundaries_le_comap (hIn : fB ∘ₗ dIn = dIn' ∘ₗ fA) (hOut : fC ∘ₗ dOut = dOut' ∘ₗ fB)
    (hA : ∀ p, FA p ≤ (FA' p).comap fA) (hB : ∀ p, FB p ≤ (FB' p).comap fB)
    (hC : ∀ p, FC p ≤ (FC' p).comap fC) (r p : ℤ) :
    boundaries dIn dOut FA FB FC r p ≤ (boundaries dIn' dOut' FA' FB' FC' r p).comap fB := by
  refine sup_le (fun z hz => Submodule.mem_sup_left (cycles_le_comap hOut hB hC _ _ hz)) ?_
  rintro _ ⟨a, ha, rfl⟩
  have h : fB (dIn a) = dIn' (fA a) := LinearMap.congr_fun hIn a
  exact Submodule.mem_sup_right ⟨fA a, cycles_le_comap hIn hA hB _ _ ha, h.symm⟩

/-- The map `f_r : E_r^p → E'_r^p` that a chain map `f` of filtered complexes induces on the terms
of their spectral sequences, at the middle one of three consecutive degrees. The components of the
chain map are `fA`, `fB` and `fC`; they commute with the differentials and carry the step `p` of
each filtration into the step `p` of the other. The class of an element `z` of `Z_r^p` goes to the
class of `fB z`.

See more: rasmussen-slice-genus p.15
See more: hedden-ni-khovanov-module-detection p.20
Convention: decreasing filtrations and the terms `E_r^p` of `FilteredComplex.page`, at three consecutive terms of each complex; formed for any families of submodules that the chain map respects and for any integer `r`. -/
def pageMap (hIn : fB ∘ₗ dIn = dIn' ∘ₗ fA) (hOut : fC ∘ₗ dOut = dOut' ∘ₗ fB)
    (hA : ∀ p, FA p ≤ (FA' p).comap fA) (hB : ∀ p, FB p ≤ (FB' p).comap fB)
    (hC : ∀ p, FC p ≤ (FC' p).comap fC) (r p : ℤ) :
    page dIn dOut FA FB FC r p →ₗ[R] page dIn' dOut' FA' FB' FC' r p :=
  Submodule.mapQ _ _ (fB.restrict (cycles_le_comap hOut hB hC r p))
    fun _ hz => boundaries_le_comap hIn hOut hA hB hC r p hz

end Published.SpectralSequence
