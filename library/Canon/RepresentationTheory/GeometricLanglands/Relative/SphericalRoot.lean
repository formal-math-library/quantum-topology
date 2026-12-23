import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

open scoped MatrixGroups

namespace SphericalVariety

/-- The five types of a simple root `α ∈ Δ ∖ Δ(X)` of a spherical variety, named after the
homogeneous `PGL₂`-variety `X_α`: `U` (`R·U\PGL₂` with `Ψ_α` trivial), `(U,ψ)` (the same with
`Ψ_α` nontrivial), `N` (`N(𝔾_m)\PGL₂`), `T` (`𝔾_m\PGL₂`) and `G` (`PGL₂\PGL₂`).
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.3.3, unnumbered prose, p. 87-88.
Catalogue: rt-def-types-spherical-roots. -/
inductive SphericalRootType
  /-- Type `U`: `X_α ≅ R·U\PGL₂` with `Ψ_α` trivial. -/
  | u
  /-- Type `(U,ψ)`: `X_α ≅ R·U\PGL₂` with `Ψ_α` nontrivial. -/
  | uPsi
  /-- Type `N`: `X_α ≅ N(𝔾_m)\PGL₂`. -/
  | n
  /-- Type `T`: `X_α ≅ 𝔾_m\PGL₂`. -/
  | t
  /-- Type `G`: `X_α ≅ PGL₂\PGL₂`. -/
  | g
  deriving DecidableEq

variable (F : Type*) [Field F]

/-- The maximal torus `𝔾_m ⊂ PGL₂`: the image of the invertible diagonal matrices.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.3.3, unnumbered prose, p. 87-88.
Catalogue: rt-def-types-spherical-roots. -/
def pglTorus : Subgroup PGL(2, F) :=
  (Units.map (Matrix.diagonalRingHom (Fin 2) F).toMonoidHom).range.map Matrix.ProjGenLinGroup.mk

/-- The unipotent subgroup `U ≅ 𝔾_a ⊂ PGL₂`: the image of the matrices `[1, x; 0, 1]`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.3.3, unnumbered prose, p. 87-88.
Catalogue: rt-def-types-spherical-roots. -/
def pglUnipotent : Subgroup PGL(2, F) :=
  (Matrix.GeneralLinearGroup.upperRightHom (R := F)).toMonoidHom.range.map
    Matrix.ProjGenLinGroup.mk

variable {F} (H : Subgroup PGL(2, F)) (Y : Type*) [MulAction PGL(2, F) Y]

/-- `Y ≅ H\PGL₂` as a `PGL₂`-set: the action is transitive and some point has stabiliser `H`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.3.3, unnumbered prose, p. 87-88.
Catalogue: rt-def-types-spherical-roots. -/
def IsHomogeneousOf : Prop :=
  MulAction.IsPretransitive PGL(2, F) Y ∧ ∃ y : Y, MulAction.stabilizer PGL(2, F) y = H

variable (F)

/-- `Y ≅ R·U\PGL₂` with `R` a finite subgroup of the normaliser of `U`: some stabiliser `H`
satisfies `U ≤ H ≤ N(U)` with `U` of finite index in `H`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.3.3, unnumbered prose, p. 87-88.
Catalogue: rt-def-types-spherical-roots. -/
def IsUnipotentType : Prop :=
  ∃ H : Subgroup PGL(2, F), pglUnipotent F ≤ H ∧ H ≤ Subgroup.normalizer (pglUnipotent F : Set _) ∧
    (pglUnipotent F).relIndex H ≠ 0 ∧ IsHomogeneousOf H Y

variable {F Y} {Ψ : Type*} [MulAction PGL(2, F) Ψ] [AddAction F Ψ]

variable (F) in
/-- `π : Ψ → Y` is a `PGL₂`-equivariant `𝔾_a`-torsor on points: `π` is surjective and
equivariant, and `F` acts by `+ᵥ`, commuting with `PGL₂`, freely and transitively on the fibres.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.3.3, unnumbered prose, p. 87-88.
Catalogue: rt-def-types-spherical-roots. -/
structure IsEquivariantGaTorsor (π : Ψ → Y) : Prop where
  surjective : Function.Surjective π
  map_smul : ∀ (g : PGL(2, F)) (x : Ψ), π (g • x) = g • π x
  map_vadd : ∀ (a : F) (x : Ψ), π (a +ᵥ x) = π x
  smul_vadd : ∀ (g : PGL(2, F)) (a : F) (x : Ψ), g • (a +ᵥ x) = a +ᵥ g • x
  eq_zero_of_vadd_eq : ∀ (a : F) (x : Ψ), a +ᵥ x = x → a = 0
  exists_vadd_eq : ∀ x x' : Ψ, π x = π x' → ∃ a : F, a +ᵥ x = x'

variable (F) in
/-- The torsor `π : Ψ → Y` is trivial: it has a `PGL₂`-equivariant section.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.3.3, unnumbered prose, p. 87-88.
Catalogue: rt-def-types-spherical-roots. -/
def HasEquivariantSection (π : Ψ → Y) : Prop :=
  ∃ s : Y → Ψ, (∀ y, π (s y) = y) ∧ ∀ (g : PGL(2, F)) (y : Y), s (g • y) = g • s y

variable (F) in
/-- The simple root whose rank-one quotient is the transitive `PGL₂`-set `Y`, with reduced torsor
`π : Ψ_α → Y`, is of type `τ`. For `U` and `(U,ψ)` this requires `π` to be an equivariant torsor,
trivial or nontrivial respectively.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.3.3, unnumbered prose, p. 87-88.
Catalogue: rt-def-types-spherical-roots. -/
def HasSphericalRootType (π : Ψ → Y) : SphericalRootType → Prop
  | .u => IsUnipotentType F Y ∧ IsEquivariantGaTorsor F π ∧ HasEquivariantSection F π
  | .uPsi => IsUnipotentType F Y ∧ IsEquivariantGaTorsor F π ∧ ¬ HasEquivariantSection F π
  | .n => IsHomogeneousOf (Subgroup.normalizer (pglTorus F : Set PGL(2, F))) Y
  | .t => IsHomogeneousOf (pglTorus F) Y
  | .g => IsHomogeneousOf (⊤ : Subgroup PGL(2, F)) Y

variable (F) in
/-- `X` has a spherical root of type `N`: for some simple root `α ∈ Δ ∖ Δ(X)` (indexed by `ι`),
the rank-one quotient `X_α = X°P_α/R(P_α)`, given as the `PGL₂`-set `Y α`, is `N(𝔾_m)\PGL₂`.
See more: ben-zvi-sakellaridis-venkatesh-relative, Remark 4.2.1.
Catalogue: rt-def-spherical-root-type-n. -/
def HasSphericalRootOfTypeN {ι : Type*} (Y : ι → Type*) [∀ i, MulAction PGL(2, F) (Y i)] : Prop :=
  ∃ α : ι, IsHomogeneousOf (Subgroup.normalizer (pglTorus F : Set PGL(2, F))) (Y α)

variable {G X N : Type*} [Group G] [MulAction G X]

/-- A color `D ⊆ X` is of even sphere type if it meets `X°P = P • x₀` for some parabolic
`P ⊇ B` of even spherical type (`x₀` a point of the open `B`-orbit `X°`).
See more: ben-zvi-sakellaridis-venkatesh-relative, Definition 4.3.4.
Catalogue: rt-def-colors-even-sphere-type-spherical-roots-even-sphere-type. -/
def IsEvenSphereColor (B : Subgroup G) (x₀ : X) (IsEvenSphere : Subgroup G → Prop)
    (D : Set X) : Prop :=
  ∃ P : Subgroup G, B ≤ P ∧ IsEvenSphere P ∧ ∃ p ∈ P, p • x₀ ∈ D

variable (G) in
/-- A spherical root `γ` is of even sphere type: it is the spherical root `root P` attached to a
standard parabolic `P ⊇ B` of even spherical type.
See more: ben-zvi-sakellaridis-venkatesh-relative, Definition 4.3.4.
Catalogue: rt-def-colors-even-sphere-type-spherical-roots-even-sphere-type. -/
def IsEvenSphereRoot (B : Subgroup G) (IsEvenSphere : Subgroup G → Prop) (root : Subgroup G → N)
    (γ : N) : Prop :=
  ∃ P : Subgroup G, B ≤ P ∧ IsEvenSphere P ∧ root P = γ

end SphericalVariety
