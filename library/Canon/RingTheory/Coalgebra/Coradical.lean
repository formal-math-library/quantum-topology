import Canon.RingTheory.Bialgebra.FilteredGraded
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.Coalgebra.GroupLike

noncomputable section

open Coalgebra TensorProduct

namespace TensorProduct

variable (R V W : Type*) [CommSemiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid W]
  [Module R W] [Module.Finite R V] [Module.Finite R W] [Module.Free R V] [Module.Free R W]

/-- The canonical isomorphism `Φ : W* ⊗ V* → (V ⊗ W)*`, `Φ(φ ⊗ ψ)(v ⊗ w) = ψ(v) φ(w)`, for finite
free modules `V`, `W` (finite-dimensional vector spaces in the source): Mathlib's `dualDistribEquiv`
precomposed with the flip `W* ⊗ V* ≅ V* ⊗ W*`.
See more: andruskiewitsch-schneider-pointed-hopf, §1.2, unnumbered, equation (1.6) (p. 6).
Catalogue: rt-not-canonical-isomorphism-w-v. -/
def dualDistribEquivRev :
    Module.Dual R W ⊗[R] Module.Dual R V ≃ₗ[R] Module.Dual R (V ⊗[R] W) :=
  (TensorProduct.comm R (Module.Dual R W) (Module.Dual R V)).trans (dualDistribEquiv R V W)

end TensorProduct

variable {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

namespace Submodule

/-- A subspace `D` of a coalgebra `C` is a subcoalgebra if `Δ(D) ⊆ D ⊗ D` (the image of `D ⊗ D` in
`C ⊗ C`, which over a field is `D ⊗ D` itself).
See more: andruskiewitsch-schneider-pointed-hopf, Definition 1.13.
Catalogue: rt-def-coradical-coalgebra. -/
def IsSubcoalgebra (D : Submodule k C) : Prop :=
  ∀ x ∈ D, comul (R := k) x ∈ Submodule.map₂ (TensorProduct.mk k C C) D D

/-- A simple subcoalgebra: a nonzero subcoalgebra whose only subcoalgebras are `0` and itself.
See more: andruskiewitsch-schneider-pointed-hopf, Definition 1.13.
Catalogue: rt-def-coradical-coalgebra. -/
structure IsSimpleSubcoalgebra (D : Submodule k C) : Prop where
  /-- `D` is a subcoalgebra. -/
  isSubcoalgebra : D.IsSubcoalgebra
  /-- `D` is nonzero. -/
  ne_bot : D ≠ ⊥
  /-- Every subcoalgebra contained in `D` is `0` or `D`. -/
  eq_bot_or_eq : ∀ E ≤ D, E.IsSubcoalgebra → E = ⊥ ∨ E = D

end Submodule

namespace Coalgebra

variable (k C)

/-- The coradical `C₀ = ∑ D` of a coalgebra `C`, the sum of all simple subcoalgebras `D` of `C`.
See more: andruskiewitsch-schneider-pointed-hopf, Definition 1.13.
Catalogue: rt-def-coradical-coalgebra. -/
def coradical : Submodule k C :=
  ⨆ (D : Submodule k C) (_ : D.IsSimpleSubcoalgebra), D

/-- A coalgebra `C` is pointed if its coradical is spanned by its group-like elements:
`C₀ = k G(C)`.
See more: andruskiewitsch-schneider-pointed-hopf, Definition 1.13.
See more: egno-tensor-categories, Definition 1.9.13.
Catalogue: rt-def-pointed-coalgebra. -/
def IsPointed : Prop :=
  coradical k C = Submodule.span k {g : C | IsGroupLikeElem k g}

/-- The coradical filtration `C₀ ⊆ C₁ ⊆ ⋯` of a coalgebra `C`: `C₀` is the coradical and
`C_{n+1} = {x ∈ C : Δ(x) ∈ C_n ⊗ C + C ⊗ C₀}`.
See more: andruskiewitsch-schneider-pointed-hopf, Definition 1.13.
See more: egno-tensor-categories, §1.13, unnumbered.
Catalogue: rt-def-coradical-filtration. -/
def coradicalFiltration : ℕ → Submodule k C
  | 0 => coradical k C
  | n + 1 => (Submodule.map₂ (TensorProduct.mk k C C) (coradicalFiltration n) ⊤ ⊔
      Submodule.map₂ (TensorProduct.mk k C C) ⊤ (coradical k C)).comap (comul (R := k))

/-- The term `C_{n-1}` below `C_n` in the coradical filtration, with `C_{-1} = 0`.
See more: andruskiewitsch-schneider-pointed-hopf, Definition 1.13 (final bullet).
See more: egno-tensor-categories, §1.13, unnumbered (equation 1.11).
Catalogue: rt-def-associated-graded. -/
def coradicalFiltrationPred : ℕ → Submodule k C
  | 0 => ⊥
  | n + 1 => coradicalFiltration k C n

/-- The degree-`n` piece `gr C(n) = C_n / C_{n-1}` of the associated graded of the coradical
filtration (so `gr C(0) = C₀`).
See more: andruskiewitsch-schneider-pointed-hopf, Definition 1.13 (final bullet).
See more: egno-tensor-categories, §1.13, unnumbered (equation 1.11).
Catalogue: rt-def-associated-graded. -/
abbrev AssociatedGradedPiece (n : ℕ) : Type _ :=
  coradicalFiltration k C n ⧸
    (coradicalFiltrationPred k C n).comap (coradicalFiltration k C n).subtype

/-- The associated graded `gr C = ⨁_{n ≥ 0} C_n / C_{n-1}` of the coradical filtration, as a graded
vector space (its coalgebra structure is not constructed here).
See more: andruskiewitsch-schneider-pointed-hopf, Definition 1.13 (final bullet).
See more: egno-tensor-categories, §1.13, unnumbered (equation 1.11).
Catalogue: rt-def-associated-graded. -/
abbrev AssociatedGraded : Type _ :=
  DirectSum ℕ (AssociatedGradedPiece k C)

variable {k C}

/-- A graded coalgebra `C = ⨁ₙ C(n)` is coradically graded if its coradical filtration is the
ascending filtration of the grading: `C_n = ⨁_{m ≤ n} C(m)` for every `n ≥ 0`. The sum of the
subspaces `C(m)`, `m ≤ n`, is written `⨆ m ≤ n, 𝒞 m`; it is a direct sum because `𝒞` is a grading.
See more: andruskiewitsch-schneider-pointed-hopf, Definition 1.13 (p. 14).
Catalogue: rt-def-strictly-graded-coalgebra. -/
structure IsCoradicallyGraded (𝒞 : ℕ → Submodule k C) [GradedCoalgebra 𝒞] : Prop where
  /-- `C_n = ⨁_{m ≤ n} C(m)` for every `n`. -/
  coradicalFiltration_eq : ∀ n, coradicalFiltration k C n = ⨆ m ≤ n, 𝒞 m

/-- A strictly graded coalgebra: a coradically graded coalgebra whose degree-zero part `C(0)` is
one-dimensional.
See more: andruskiewitsch-schneider-pointed-hopf, Definition 1.13.
Catalogue: rt-def-strictly-graded-coalgebra. -/
structure IsStrictlyGraded (𝒞 : ℕ → Submodule k C) [GradedCoalgebra 𝒞] : Prop
    extends IsCoradicallyGraded 𝒞 where
  /-- `dim C(0) = 1`. -/
  finrank_zero : Module.finrank k (𝒞 0) = 1

end Coalgebra

namespace GradedCoalgebra

variable (𝒞 : ℕ → Submodule k C) [GradedCoalgebra 𝒞]

/-- The graded component `Δ_{i,j} : C(i+j) → C(i) ⊗ C(j)` of the comultiplication of a graded
coalgebra: `Δ` restricted to `C(i+j)`, followed by the projection of `C ⊗ C` onto `C(i) ⊗ C(j)`.
See more: andruskiewitsch-schneider-pointed-hopf, §2.3, unnumbered, p. 21, prose.
Catalogue: rt-not-graded-components-comultiplication-graded-coalgebra. -/
def comulComponent (i j : ℕ) : 𝒞 (i + j) →ₗ[k] 𝒞 i ⊗[k] 𝒞 j :=
  TensorProduct.map
      (DirectSum.component k ℕ (fun n => 𝒞 n) i ∘ₗ (DirectSum.decomposeLinearEquiv 𝒞).toLinearMap)
      (DirectSum.component k ℕ (fun n => 𝒞 n) j ∘ₗ (DirectSum.decomposeLinearEquiv 𝒞).toLinearMap)
    ∘ₗ comul (R := k) ∘ₗ (𝒞 (i + j)).subtype

end GradedCoalgebra
