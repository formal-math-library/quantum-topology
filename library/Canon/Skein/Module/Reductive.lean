import Canon.RepresentationTheory.QuantumGroup.LusztigForm
import Mathlib.GroupTheory.Index

noncomputable section

universe u

open CategoryTheory

namespace QuantumGroup

variable {I : Type} (A : Matrix I I ℤ)

/-- The character lattice `X^*(T) ⊆ ℤ^I` of a maximal torus `T` of `G`, in fundamental-weight
coordinates: a subgroup of finite index containing every root `α_j = (a_ij)_i`. It determines `G`
among the groups with the given root datum of the simply connected cover.
See more: bzbj-integrating-quantum-groups, §1.3.2, unnumbered.
See more: bzbj-quantum-character-varieties, §2, unnumbered.
See more: ben-zvi-nadler-betti, §3.13, prose.
Catalogue: qt-def-category-of-integrable-type-1-representations-of-a-quantum-g. -/
structure CharacterLattice where
  /-- The lattice `X^*(T)`. -/
  toAddSubgroup : AddSubgroup (I → ℤ)
  /-- Every root `α_j = (a_ij)_i` is a character. -/
  root_mem (j : I) : (fun i => A i j) ∈ toAddSubgroup
  /-- `X^*(T)` has finite index in the weight lattice `ℤ^I`. -/
  finiteIndex : toAddSubgroup.FiniteIndex

/-- The character lattice of the simply connected group: all of `ℤ^I`.
See more: bzbj-integrating-quantum-groups, §1.3.2, unnumbered.
See more: bzbj-quantum-character-varieties, §2, unnumbered.
See more: ben-zvi-nadler-betti, §3.13, prose.
Catalogue: qt-def-category-of-integrable-type-1-representations-of-a-quantum-g. -/
def CharacterLattice.weightLattice : CharacterLattice A where
  toAddSubgroup := ⊤
  root_mem _ := AddSubgroup.mem_top _
  finiteIndex := inferInstance

/-- `A` is a Cartan matrix of finite type and `d` a symmetriser of it: `a_ii = 2`, `a_ij ≤ 0` for
`i ≠ j`, `d_i > 0`, `d_i a_ij = d_j a_ji`, `I` finite, and the symmetrised form `(d_i a_ij)`
positive definite. These are the data of `𝔤` and a Killing form `κ` that fix `U_q(𝔤)`.
See more: bzbj-integrating-quantum-groups, §1.3.2, unnumbered (auxiliary; the printed notion is the
quantum group associated to `𝔤` and `κ`).
Catalogue: qt-def-category-of-integrable-type-1-representations-of-a-quantum-g. -/
structure IsCartanSymmetriser (d : I → ℕ) : Prop where
  /-- The diagonal entries are `2`. -/
  diag (i : I) : A i i = 2
  /-- The entries off the diagonal are `≤ 0`. -/
  offDiag (i j : I) : i ≠ j → A i j ≤ 0
  /-- The symmetriser is positive. Implied by `diag` and `posDef` (take `v = single i 1`:
  `2 * d i > 0`); kept because the order names it. -/
  pos (i : I) : 0 < d i
  /-- `d_i a_ij = d_j a_ji`. -/
  symm (i j : I) : (d i : ℤ) * A i j = d j * A j i
  /-- The index set is finite. -/
  finite : Finite I
  /-- The symmetrised form `∑ v_i d_i a_ij v_j` is positive definite: `A` is of finite type. -/
  posDef (v : I →₀ ℤ) : v ≠ 0 → 0 < v.sum fun i a => v.sum fun j b => a * ((d i : ℤ) * A i j) * b

section TypeOne
variable {k : Type u} [CommRing k] (d : I → ℕ) (q : kˣ)

/-- Type 1 with weights in `X`: `M` is additively spanned by vectors `x` with
`K_i x = q^{d_i λ_i} x` for all `i`, for some `λ ∈ X`. The weight is read off the eigenvalues, so
the condition `λ ∈ X` is the sources' only for `q` not a root of unity.
See more: bzbj-integrating-quantum-groups, §1.3.2, unnumbered.
See more: bzbj-quantum-character-varieties, §2, unnumbered.
See more: ben-zvi-nadler-betti, §3.13, prose.
Catalogue: qt-def-category-of-integrable-type-1-representations-of-a-quantum-g. -/
def IsTypeOneIn (X : CharacterLattice A) (M : Type*) [AddCommGroup M] [Module (UqAt A d q) M] :
    Prop :=
  ∀ m : M, m ∈ AddSubmonoid.closure {x : M | ∃ l ∈ X.toAddSubgroup, ∀ i,
    UqAt.gen A d q (.K i) • x = algebraMap k (UqAt A d q) (((q ^ d i) ^ l i : kˣ) : k) • x}

end TypeOne

section LocallyFinite

variable {U : Type u} [Ring U]

/-- Every vector of the module `M` over the `R`-algebra `U` lies in a submodule that is finitely
generated over `R`. -/
def IsLocallyFiniteOver (R : Type u) [CommRing R] [Algebra R U] (M : ModuleCat.{u} U) : Prop :=
  ∀ m : M, ∃ N : Submodule U M, m ∈ N ∧
    Module.Finite R ((ModuleCat.restrictScalars (algebraMap R U)).obj (ModuleCat.of U N))

end LocallyFinite

section Integrable
variable (k : Type u) [Field k] (d : I → ℕ) (q : kˣ)

/-- The objects of `Rep_q(G)`: `U_q(𝔤)`-modules that are locally finite-dimensional (every vector
in a finite-dimensional submodule) and of type 1 with weights in the character lattice `X` of `G`,
for `A` a Cartan matrix of finite type symmetrised by `d` (`IsCartanSymmetriser A d`).
For the values of `q` considered in the sources this gives their `Rep_q(G)`; see `RepQ`.
See more: bzbj-integrating-quantum-groups, §1.3.2, unnumbered.
See more: bzbj-quantum-character-varieties, §2, unnumbered.
See more: ben-zvi-nadler-betti, §3.13, prose.
Catalogue: qt-def-category-of-integrable-type-1-representations-of-a-quantum-g. -/
def IsIntegrableRep (_hAd : IsCartanSymmetriser A d) (X : CharacterLattice A) :
    ObjectProperty (ModuleCat.{u} (UqAt A d q)) :=
  fun M => IsLocallyFiniteOver k M ∧ IsTypeOneIn A d q X M

/-- `Rep_q(G)`, for `q` not a root of unity and `A` a Cartan matrix of finite type symmetrised by
`d`: the full subcategory of `U_q(𝔤)`-modules on `IsIntegrableRep`; for `X = ℤ^I` (simply connected
`G`) all locally finite-dimensional type 1 modules.
See more: bzbj-integrating-quantum-groups, §1.3.2, unnumbered.
See more: bzbj-quantum-character-varieties, §2, unnumbered.
See more: ben-zvi-nadler-betti, §3.13, prose.
Catalogue: qt-def-category-of-integrable-type-1-representations-of-a-quantum-g. -/
abbrev IntegrableRep (hAd : IsCartanSymmetriser A d) (X : CharacterLattice A) : Type (u + 1) :=
  (IsIntegrableRep A k d q hAd X).FullSubcategory

end Integrable

end QuantumGroup
