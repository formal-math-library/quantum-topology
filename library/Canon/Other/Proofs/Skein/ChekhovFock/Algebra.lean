import Canon.Other.Proofs.Skein.BasedQuantumTorus
import Canon.Other.Proofs.Skein.ChekhovFock.Gluing
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Chekhov–Fock algebras

The quantum torus of the skew adjacency matrix of a triangle gluing, its square root version
spanned by the balanced monomials, and the inclusion `X_i ↦ Z_i ^ 2` for `q = ω ^ 4`.
-/

namespace Canon.TriangleGluing

variable {E F : Type*} {R : Type*} [CommRing R]

/--
The Chekhov–Fock algebra of a triangulation for a parameter `q`: the quantum torus with an
invertible generator `X_i` for each edge and the relations `X_i X_j = q ^ (2 σ i j) X_j X_i`. Its
monomials `M^a` are the Weyl ordered monomials, with `M^a M^b = q ^ (aᵀ σ b) M^(a + b)`.


-/
noncomputable abbrev ChekhovFockAlgebra [Fintype E] (G : TriangleGluing E F) (q : Rˣ) :=
  BasedQuantumTorus q G.skewAdjacency

noncomputable instance [Fintype E] (G : TriangleGluing E F) (q : Rˣ) :
    Ring (G.ChekhovFockAlgebra q) :=
  BasedQuantumTorus.instRing q _

noncomputable instance [Fintype E] (G : TriangleGluing E F) (q : Rˣ) :
    Algebra R (G.ChekhovFockAlgebra q) :=
  BasedQuantumTorus.instAlgebra q _

/--
A vector of exponents on the edges is balanced when, for each face, the exponents of its three
sides add up to an even number, an edge that is two sides of the face being counted twice.


-/
def IsBalanced (G : TriangleGluing E F) (k : E → ℤ) : Prop :=
  ∀ f, Even (k (G.side f 0) + k (G.side f 1) + k (G.side f 2))

theorem IsBalanced.zero (G : TriangleGluing E F) : G.IsBalanced 0 := fun _ => by simp

theorem IsBalanced.add {G : TriangleGluing E F} {k l : E → ℤ} (hk : G.IsBalanced k)
    (hl : G.IsBalanced l) : G.IsBalanced (k + l) := fun f => by
  simpa [add_add_add_comm] using (hk f).add (hl f)

theorem IsBalanced.two_nsmul (G : TriangleGluing E F) (k : E → ℤ) :
    G.IsBalanced ((2 : ℕ) • k) :=
  fun f => ⟨k (G.side f 0) + k (G.side f 1) + k (G.side f 2), by simp; ring⟩

variable [Fintype E]

/--
The balanced Chekhov–Fock algebra, or square root algebra, of a triangulation: the linear subspace
of the Chekhov–Fock algebra with parameter `ω` spanned by its balanced monomials, a subalgebra.


-/
noncomputable def balancedAlgebra (G : TriangleGluing E F) (ω : Rˣ) :
    Subalgebra R (G.ChekhovFockAlgebra ω) :=
  (Submodule.span R (BasedQuantumTorus.monomial ω _ '' {k | G.IsBalanced k})
    ).toSubalgebra
    (Submodule.subset_span ⟨0, IsBalanced.zero G, BasedQuantumTorus.monomial_zero _ _⟩)
    (fun x y hx hy => by
      induction hx, hy using Submodule.span_induction₂ with
      | mem_mem x y hx hy =>
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        rw [BasedQuantumTorus.monomial_mul_monomial]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a + b, IsBalanced.add ha hb, rfl⟩)
      | zero_left => simp
      | zero_right => simp
      | add_left x y z _ _ _ h₁ h₂ => simpa [add_mul] using add_mem h₁ h₂
      | add_right x y z _ _ _ h₁ h₂ => simpa [mul_add] using add_mem h₁ h₂
      | smul_left r x y _ _ h => simpa using Submodule.smul_mem _ r h
      | smul_right r x y _ _ h => simpa using Submodule.smul_mem _ r h)

/--
The inclusion of the Chekhov–Fock algebra for `q = ω ^ 4` into the one for `ω` that sends each
generator `X_i` to `Z_i ^ 2`, and so the monomial with exponent `a` to the one with exponent `2 a`.


-/
noncomputable def squareInclusion (G : TriangleGluing E F) (ω : Rˣ) :
    G.ChekhovFockAlgebra (ω ^ 4) →ₐ[R] G.ChekhovFockAlgebra ω :=
  BasedQuantumTorus.map (nsmulAddMonoidHom 2) fun a b => by
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    simp only [nsmulAddMonoidHom_apply, two_nsmul, Matrix.mulVec_add, add_dotProduct,
      dotProduct_add, Nat.cast_ofNat]
    ring

end Canon.TriangleGluing
