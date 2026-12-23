import Canon.LieSuper.Basic
import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.Prod

/-!
# Lie superalgebras from a pairing on a module

A Lie superalgebra consists of a Lie algebra, its even part, a module over it, the odd part, and the
bracket of two odd elements, a symmetric equivariant pairing of the module with values in the Lie
algebra.  Conversely such a pairing defines a Lie superalgebra if it satisfies the Jacobi identity
for three odd elements.
-/

namespace Published2.LieSuper

variable {R G M : Type*} [CommRing R] [LieRing G] [LieAlgebra R G] [AddCommGroup M] [Module R M]
  [LieRingModule G M] [LieModule R G M]

private theorem cases_two : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide

/-- The Lie superalgebra `G ⊕ M` with even part a Lie algebra `G` and odd part a `G`-module `M`, in
which the bracket of two odd elements is given by a symmetric `G`-equivariant pairing
`Φ : M × M → G` with `Φ(u, v) w + Φ(v, w) u + Φ(w, u) v = 0`:
`[(x, u), (y, v)] = ([x, y] + Φ(u, v), x v - y u)`.

See more: standard textbooks -/
def ofPairing (Φ : M →ₗ[R] M →ₗ[R] G) (symmetric : ∀ u v, Φ u v = Φ v u)
    (equivariant : ∀ (x : G) (u v : M), ⁅x, Φ u v⁆ = Φ ⁅x, u⁆ v + Φ u ⁅x, v⁆)
    (cyclic : ∀ u v w : M, ⁅Φ u v, w⁆ + ⁅Φ v w, u⁆ + ⁅Φ w u, v⁆ = 0) :
    LieSuperalgebraB R (G × M) where
  part i := if i = 0 then Submodule.prod ⊤ ⊥ else Submodule.prod ⊥ ⊤
  isCompl := by
    rw [if_pos rfl, if_neg one_ne_zero]
    exact ⟨Submodule.disjoint_def.2 fun p h h' => Prod.ext h'.1 h.2,
      codisjoint_iff.2 (by simp [Submodule.prod_sup_prod])⟩
  bracket := LinearMap.mk₂ R
    (fun p q => (⁅p.1, q.1⁆ + Φ p.2 q.2, ⁅p.1, q.2⁆ - ⁅q.1, p.2⁆))
    (fun p p' q => by ext <;> simp <;> abel)
    (fun c p q => by ext <;> simp [smul_sub])
    (fun p q q' => by ext <;> simp <;> abel)
    (fun c p q => by ext <;> simp [smul_sub])
  bracket_mem := by
    rintro i j ⟨x, u⟩ ⟨y, v⟩ hp hq
    rcases cases_two i with rfl | rfl <;> rcases cases_two j with rfl | rfl <;>
      simp_all [show (1 : ZMod 2) + 1 = 0 from rfl]
  bracket_skew := by
    rintro i j ⟨x, u⟩ ⟨y, v⟩ hp hq
    rcases cases_two i with rfl | rfl <;> rcases cases_two j with rfl | rfl <;>
      simp_all [ZMod.val_one]
  jacobi := by
    rintro i j k ⟨x, u⟩ ⟨y, v⟩ ⟨z, w⟩ hp hq hr
    rcases cases_two i with rfl | rfl <;> rcases cases_two j with rfl | rfl <;>
      rcases cases_two k with rfl | rfl <;> simp_all [ZMod.val_one]
    · rw [add_right_comm]
      exact lie_jacobi x y z
    · abel
    · rw [add_comm ⁅Φ v w, u⁆]
      exact cyclic u v w

end Published2.LieSuper
