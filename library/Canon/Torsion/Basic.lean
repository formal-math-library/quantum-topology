/-
Torsion of based chain complexes over a field (Reidemeister, Franz, Milnor, Turaev).
-/
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.LinearAlgebra.Determinant

/-!
# Torsion of a based chain complex with based homology

`C` is a chain complex of vector spaces over a field `F`, in Mathlib's form
`ChainComplex (ModuleCat F) ℕ`, with differentials `C.d (i + 1) i : C_{i+1} → C_i`.
A basis is a finite sequence: `c i : Module.Basis (Fin (n i)) F (C.X i)` for the chains and
`h i : Module.Basis (Fin (k i)) F (C.homology i)` for the homology.

`Torsion.torsion C c h` is the torsion `τ(C) ∈ F`: the alternating product of the determinants
`[∂(b_{i+1}) h_i b_i / c_i]`, for auxiliary sequences `b_i` of vectors of `C_i` whose boundaries
form bases of the images of the differentials, and cycles representing the vectors of `h_i`
(`Torsion.IsSplitting`, `Torsion.IsTorsionValue`).

The determinant `[v / c]` is Mathlib's `Module.Basis.det c v`.
-/

open CategoryTheory

namespace Torsion

universe u v

variable {F : Type u} [Field F]

/-- The determinant `[v / c]` of the square matrix that expands the vectors of the sequence `v`
in the basis `c`. It is set to `0` when `v` does not have as many vectors as `c`. -/
noncomputable def bracket {V : Type v} [AddCommGroup V] [Module F V] {n N : ℕ}
    (c : Module.Basis (Fin n) F V) (v : Fin N → V) : F :=
  if h : n = N then c.det (v ∘ Fin.cast h) else 0

/-- The images `∂(b_j)` in `C_i` of the vectors of the sequence `b_j` under `∂ : C_j → C_i`. -/
def boundarySeq (C : ChainComplex (ModuleCat.{v} F) ℕ) {r : ℕ → ℕ} (b : ∀ i, Fin (r i) → C.X i)
    (j i : ℕ) : Fin (r j) → C.X i :=
  fun x => (C.d j i).hom (b j x)

/-- The sequence `∂(b_j) h_i b_i` of vectors of `C_i`, for `∂ : C_j → C_i`: the images of the
vectors `b_j`, followed by the cycles `z_i` (read in `C_i`), followed by the vectors `b_i`. -/
noncomputable def juxtaposed (C : ChainComplex (ModuleCat.{v} F) ℕ) {r k : ℕ → ℕ}
    (b : ∀ i, Fin (r i) → C.X i) (z : ∀ i, Fin (k i) → C.cycles i) (j i : ℕ) :
    Fin (r j + k i + r i) → C.X i :=
  Fin.append (Fin.append (boundarySeq C b j i) (fun x => (C.iCycles i).hom (z i x))) (b i)

/-- The alternating product `∏_{i=0}^{m} [∂(b_{i+1}) h_i b_i / c_i]^{(-1)^{i+1}}` for given
auxiliary sequences `b`, `z`. -/
noncomputable def torsionOf (C : ChainComplex (ModuleCat.{v} F) ℕ) {n : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) {r k : ℕ → ℕ}
    (b : ∀ i, Fin (r i) → C.X i) (z : ∀ i, Fin (k i) → C.cycles i) (m : ℕ) : F :=
  ∏ i ∈ Finset.range (m + 1), bracket (c i) (juxtaposed C b z (i + 1) i) ^ ((-1) ^ (i + 1) : ℤ)

/-- The auxiliary choices in the definition of the torsion: sequences `b_i` of vectors of `C_i`,
with `b_0` empty, such that the vectors `∂(b_{i+1})` form a basis of the image of
`∂ : C_{i+1} → C_i`, and cycles `z_i` whose homology classes are the vectors of the given basis
`h_i` of `H_i(C)`. -/
def IsSplitting (C : ChainComplex (ModuleCat.{v} F) ℕ) {k : ℕ → ℕ}
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) {r : ℕ → ℕ}
    (b : ∀ i, Fin (r i) → C.X i) (z : ∀ i, Fin (k i) → C.cycles i) : Prop :=
  r 0 = 0 ∧
  (∀ i, LinearIndependent F (boundarySeq C b (i + 1) i)) ∧
  (∀ i, LinearMap.range (C.d (i + 1) i).hom ≤
    Submodule.span F (Set.range (boundarySeq C b (i + 1) i))) ∧
  (∀ i j, (C.homologyπ i).hom (z i j) = h i j)

/-- `t ∈ F` is the alternating product of determinants that defines the torsion of `C`, for some
auxiliary choices: `C = (C_m → ⋯ → C_0)` has length `m`, and
`t = ∏_{i=0}^{m} [∂(b_{i+1}) h_i b_i / c_i]^{(-1)^{i+1}}`. -/
def IsTorsionValue (C : ChainComplex (ModuleCat.{v} F) ℕ) {n : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) {k : ℕ → ℕ}
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) (t : F) : Prop :=
  ∃ m r b z, (∀ i, m < i → Subsingleton (C.X i)) ∧ IsSplitting C h (r := r) b z ∧
    t = torsionOf C c b z m

open Classical in
/-- The torsion `τ(C) ∈ F` of a finite-dimensional chain complex `C = (C_m → ⋯ → C_0)` over a
field `F` whose chain spaces carry the bases `c i` and whose homology spaces carry the bases
`h i`: `τ(C) = ∏_{i=0}^{m} [∂(b_{i+1}) h_i b_i / c_i]^{(-1)^{i+1}}`, for sequences `b_i` of
vectors of `C_i` such that `∂(b_i)` is a basis of the image of `∂`, and cycles representing the
vectors of `h_i`. For an acyclic complex the bases `h i` are empty.

See more: turaev-surgery-formula-torsions-sw p.9

Convention: the value is `0` for a complex with infinitely many non-zero chain spaces; a sequence with another number of vectors than the basis gets the determinant `0`, which never occurs for the sequences `∂(b_{i+1}) h_i b_i` of auxiliary choices. -/
noncomputable def torsion (C : ChainComplex (ModuleCat.{v} F) ℕ) {n : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) {k : ℕ → ℕ}
    (h : ∀ i, Module.Basis (Fin (k i)) F (C.homology i)) : F :=
  if ht : ∃ t, IsTorsionValue C c h t then ht.choose else 0

end Torsion
