import Canon.Lemmas.Soergel.PolynomialExtension
import Canon.Soergel.TwistedAction

/-!
# y-ifications of complexes of Soergel bimodules

A y-ification of a complex of graded bimodules adjoins a variable `y i` for every strand and
deforms the differential to a curved one with curvature `∑ i, (x i - x' (σ i)) y i`. A twisted
action gives the strict y-ification `d + ∑ i, ξ i y i`, and on it the tautological operators
`F k = ∑ i, hTwo k (x i) (x' (σ i)) ∂/∂y i + u k`.

## Main definitions

* `Soergel.Yification M σ`: a y-ification of `M`.
* `Soergel.Yification.HomotopyEquivalent`: homotopy equivalence of y-ifications.
* `Soergel.TwistedAction.yification`: the strict y-ification.
* `Soergel.TwistedAction.tautological`: the operators `F k`.
-/

open TensorProduct

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

/-- A y-ification of a complex of graded bimodules `M` for the permutation `σ`: a differential on
`k[y_1, …, y_n] ⊗ M` that is linear over the polynomial ring in the `y i` and over both actions
of the variables `x`, preserves the internal degree and raises the homological degree by one,
each `y i` having internal degree `-2` and homological degree `2`, reduces to the differential of
`M` when all `y i` are set to zero, and squares to `∑ i, y i (x i - x' (σ i))`.

See more: hogancamp-mellit-torus-link-homology p.4
See more: ghm-tautological-classes-symmetry p.40
Convention: `σ` is the inverse of the permutation `w` of the source, and `y i` goes with the left strand `i`; the source's `y i` that pairs `x (w i)` with `x' i` is `y (w i)` here. -/
structure Yification (M : BimoduleComplex k n) (σ : Equiv.Perm (Fin n)) where
  /-- The curved differential. -/
  D : Module.End k (MvPolynomial (Fin n) k ⊗[k] M.carrier)
  commute_y : ∀ i, Commute (coeffMulX M.carrier i) D
  commute_xl : ∀ i, Commute (scalarEnd (Fin n) (M.xl i)) D
  commute_xr : ∀ i, Commute (scalarEnd (Fin n) (M.xr i)) D
  D_mem : ∀ a b, ∀ t ∈ extensionPiece (ι := Fin n) M.piece a b,
    D t ∈ extensionPiece M.piece a (b + 1)
  constantPart_D : ∀ t, constantPart (Fin n) M.carrier (D t) = M.d (constantPart (Fin n) M.carrier t)
  D_mul_D : D * D = ∑ i, coeffMulX M.carrier i * scalarEnd (Fin n) (M.xl i - M.xr (σ i))

namespace Yification

variable {M N : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}

/-- A map of y-ified modules that is linear over `k[y_1, …, y_n]` and over both actions of the
variables and raises the homological degree by `q`. -/
def IsLinearMap (M N : BimoduleComplex k n) (q : ℤ)
    (f : MvPolynomial (Fin n) k ⊗[k] M.carrier →ₗ[k] MvPolynomial (Fin n) k ⊗[k] N.carrier) :
    Prop :=
  (∀ i, f ∘ₗ coeffMulX M.carrier i = coeffMulX N.carrier i ∘ₗ f) ∧
    (∀ i, f ∘ₗ scalarEnd (Fin n) (M.xl i) = scalarEnd (Fin n) (N.xl i) ∘ₗ f) ∧
    (∀ i, f ∘ₗ scalarEnd (Fin n) (M.xr i) = scalarEnd (Fin n) (N.xr i) ∘ₗ f) ∧
    ∀ a b, ∀ t ∈ extensionPiece (ι := Fin n) M.piece a b, f t ∈ extensionPiece N.piece a (b + q)

/-- Two y-ifications are homotopy equivalent when there are degree zero maps in both directions,
linear over the variables `y`, `x` and `x'`, that commute with the curved differentials and whose
composites are homotopic to the identities.

See more: ghm-tautological-classes-symmetry p.41 -/
def HomotopyEquivalent (A : Yification M σ) (B : Yification N σ) : Prop :=
  ∃ (f : MvPolynomial (Fin n) k ⊗[k] M.carrier →ₗ[k] MvPolynomial (Fin n) k ⊗[k] N.carrier)
    (g : MvPolynomial (Fin n) k ⊗[k] N.carrier →ₗ[k] MvPolynomial (Fin n) k ⊗[k] M.carrier)
    (h : MvPolynomial (Fin n) k ⊗[k] M.carrier →ₗ[k] MvPolynomial (Fin n) k ⊗[k] M.carrier)
    (h' : MvPolynomial (Fin n) k ⊗[k] N.carrier →ₗ[k] MvPolynomial (Fin n) k ⊗[k] N.carrier),
    IsLinearMap M N 0 f ∧ IsLinearMap N M 0 g ∧ IsLinearMap M M (-1) h ∧
      IsLinearMap N N (-1) h' ∧ B.D ∘ₗ f = f ∘ₗ A.D ∧ A.D ∘ₗ g = g ∘ₗ B.D ∧
      g ∘ₗ f - LinearMap.id = A.D ∘ₗ h + h ∘ₗ A.D ∧
      f ∘ₗ g - LinearMap.id = B.D ∘ₗ h' + h' ∘ₗ B.D

end Yification

namespace TwistedAction

variable {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}

/-- The strict y-ification of a twisted action: the differential `d + ∑ i, y i ξ i`.

See more: ghm-tautological-classes-symmetry p.40
See more: hogancamp-mellit-torus-link-homology p.4
Convention: `y i` multiplies `ξ i` and so is indexed by the left strand. -/
def yification {N : ℕ∞} (T : TwistedAction M σ N) : Yification M σ where
  D := extensionDifferential id M.d T.ξ
  commute_y i := commute_coeffMulX_extensionDifferential i _ _ _
  commute_xl i := commute_scalarEnd_extensionDifferential (T.isTwistedAction.x_d i)
    (T.isTwistedAction.x_ξ i) _
  commute_xr i := commute_scalarEnd_extensionDifferential (T.isTwistedAction.y_d i)
    (T.isTwistedAction.y_ξ i) _
  D_mem a b t ht := by
    rw [extensionDifferential, LinearMap.add_apply, LinearMap.sum_apply]
    refine add_mem ?_ (sum_mem fun i _ => ?_)
    · have := scalarEnd_mem_extensionPiece BimoduleComplex.hasBidegree_d ht
      rwa [add_zero] at this
    · have := coeffMulX_mem_extensionPiece (id i)
        (scalarEnd_mem_extensionPiece (T.hasBidegree_ξ i) ht)
      rwa [show a + 2 - 2 = a by ring, show b + -1 + 2 = b + 1 by ring] at this
  constantPart_D t := by
    simp [extensionDifferential, LinearMap.sum_apply, constantPart_scalarEnd,
      constantPart_coeffMulX]
  D_mul_D := extensionDifferential_mul_self T.isTwistedAction id

/-- The tautological operator `F k = ∑ i, hTwo k (x i) (x' (σ i)) ∂/∂y i + u k` on the strict
y-ification of a twisted action with higher homotopies up to a bound `N`. It commutes with the
differential for `k ≤ N`.

See more: ghm-tautological-classes-symmetry p.41
See more: ghm-tautological-classes-symmetry p.5
Convention: `hTwo k` is the source's `h_{k-1}` and `σ` the inverse of its `w`; the source's `A_w` is `N = n` and its `F k` for all `k ≥ 1` are those of `N = ⊤`. The source's operators are those with `1 ≤ k ≤ N`; the default outside that range is the same formula with `u k = 0`, which is zero at `k = 0`. -/
def tautological {N : ℕ∞} (T : TwistedAction M σ N) (l : ℕ) :
    Module.End k (MvPolynomial (Fin n) k ⊗[k] M.carrier) :=
  extensionClass id (fun i => hTwo l (M.xl i : Module.End k M.carrier) (M.xr (σ i))) (T.u l)

end TwistedAction

end Soergel
