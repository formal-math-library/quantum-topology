import Canon.KnotContact.DGA

/-!
# Augmentations and the matrices of the knot DGA

An augmentation of a differential graded algebra is a map of unital algebras that vanishes in
nonzero degrees and on the boundaries. An augmentation of the framed knot DGA of a braid is given by
its values on the cords. The equations that these satisfy are written with three matrices: two
matrices of weighted cords and the diagonal matrix of the longitude.

## Main definitions

* `Published3.KnotContact.IsAugmentation 𝒜 d ε`: the map of algebras `ε` is an augmentation.
* `Published3.KnotContact.HasAugmentation 𝒜 d`: there is an augmentation to the coefficients.
* `Published3.KnotContact.cordMatrix n μ V` and `Published3.KnotContact.hatCordMatrix n μ U`: the
  matrices `A` and `Â` of weighted cords.
* `Published3.KnotContact.longitudeMatrix n lam μ U V w`: the diagonal matrix `Λ`.
* `Published3.KnotContact.cordInclusion R n`: the inclusion of the cords on `n` strands among those
  on `n + 1` strands.
-/

noncomputable section

namespace Published3.KnotContact

open _root_.KnotContact

section Augmentation

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The map of unital algebras `ε`, from the algebra `A` over `R` to another one, is an augmentation
of the differential graded algebra that is given by `A` with the homogeneous parts `𝒜 k` and the
differential `d`: it vanishes on the elements of pure nonzero degree, and `ε ∘ d = 0`. Apart from
linearity no law of a differential graded algebra is asked of `𝒜` and `d`.

See more: ng-framed-knot-contact p.27
See more: aenv-topological-strings-d p.28 -/
structure IsAugmentation {M S : Type*} [Zero M] [Ring S] [Algebra R S] (𝒜 : M → Submodule R A)
    (d : A →ₗ[R] A) (ε : A →ₐ[R] S) : Prop where
  /-- The map vanishes in nonzero degrees. -/
  map_of_ne_zero : ∀ k ≠ 0, ∀ a ∈ 𝒜 k, ε a = 0
  /-- The map vanishes on boundaries. -/
  map_differential : ∀ a, ε (d a) = 0

/-- The differential graded algebra over `R` with the homogeneous parts `𝒜 k` and the differential
`d` has an augmentation to `R`.

See more: ng-framed-knot-contact p.28 -/
def HasAugmentation {M : Type*} [Zero M] (𝒜 : M → Submodule R A) (d : A →ₗ[R] A) : Prop :=
  ∃ ε : A →ₐ[R] R, IsAugmentation 𝒜 d ε

end Augmentation

variable {R : Type*} [CommRing R]

/-- The matrix `A` of the framed knot DGA on `n` strands, with entries in the algebra of cords: it
has `a i j` above the diagonal, `-V μ a i j` below it and `1 - V μ` on it, for any `μ` and `V` in
the coefficients.

See more: Ng, A topological introduction to knot contact homology (2014), Appendix
Convention: the weights of Ng's survey, as in `KnotContact.differential`; his framed knot DGA of 2004, without `U` and `V`, has `μ a i j`, `a i j` and `-1 - μ` instead. -/
def cordMatrix (n : ℕ) (μ V : R) : Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n)) :=
  triangleMatrix 1 (-(V * μ)) (1 - V * μ) (FreeAlgebra.ι R)

/-- The matrix `Â` of the framed knot DGA on `n` strands, with entries in the algebra of cords: it
has `U a i j` above the diagonal, `-μ a i j` below it and `U - μ` on it, for any `μ` and `U` in the
coefficients.

See more: Ng, A topological introduction to knot contact homology (2014), Appendix
Convention: the weights of Ng's survey, as in `KnotContact.differential`; his framed knot DGA of 2004, without `U` and `V`, has one matrix in place of `A` and `Â`. -/
def hatCordMatrix (n : ℕ) (μ U : R) : Matrix (Fin n) (Fin n) (CordAlgebra R (Fin n)) :=
  triangleMatrix U (-μ) (U - μ) (FreeAlgebra.ι R)

/-- The diagonal matrix `Λ` of the framed knot DGA of the braid word `w` on `n` strands, `e` being
its exponent sum: the first entry is `λ μ ^ e (U / V) ^ (-(e - n + 1) / 2)` and the others are `1`.

See more: Ng, A topological introduction to knot contact homology (2014), Appendix
Convention: framing `0`, as in `KnotContact.differential`; for a word that closes to a knot `e - n + 1` is even, and for others its half is rounded down. -/
def longitudeMatrix (n : ℕ) (lam μ U V : Rˣ) (w : List (Fin (n - 1) × Bool)) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun i => (longitudeDiagonal n lam μ U V w i : R)

/-- The inclusion of the algebra of cords on `n` strands in the one on `n + 1` strands, which has
one strand more after the others: the cord from `i` to `j` is sent to the cord from `i` to `j`.

See more: ng-knot-braid-invariants p.6 -/
def cordInclusion (R : Type*) [CommRing R] (n : ℕ) :
    CordAlgebra R (Fin n) →ₐ[R] CordAlgebra R (Fin (n + 1)) :=
  FreeAlgebra.lift R fun p => cord R p.1.1.castSucc p.1.2.castSucc

end Published3.KnotContact
