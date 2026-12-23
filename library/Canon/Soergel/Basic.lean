import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Canon.Lemmas.Soergel.Internal

/-!
# Complexes of graded bimodules over a polynomial ring

A complex of graded bimodules over `R = k[x_1, …, x_n]` is recorded as one bigraded module with
commuting left and right actions of the variables and a differential. This file contains the
structure `Soergel.BimoduleComplex`, the bimodule `R` itself (`Soergel.regular`) and the grading
shifts (`Soergel.BimoduleComplex.shift`).
-/

open TensorProduct

noncomputable section

namespace Soergel

/-- A complex of graded bimodules over the polynomial ring `R = k[x_1, …, x_n]`, whose variables
have degree two, recorded as the direct sum of its terms: a `k`-module with commuting left and
right actions of the variables, a decomposition into pieces indexed by an internal degree and a
homological degree, and a differential that commutes with both actions, preserves the internal
degree, raises the homological degree by one and squares to zero.

See more: hogancamp-mellit-torus-link-homology p.8
See more: hogancamp-mellit-torus-link-homology p.9
See more: elias-hogancamp-torus-link-homology p.17
Convention: `piece a b` is the part of internal degree `a` and homological degree `b`; an `R`-bimodule is given by the `2 n` commuting operators `xl i` (left) and `xr i` (right); no boundedness is imposed. -/
structure BimoduleComplex (k : Type) [CommRing k] (n : ℕ) where
  /-- The underlying module. -/
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  /-- Left multiplication by the `i`-th variable. -/
  xl : Fin n → carrier →ₗ[k] carrier
  /-- Right multiplication by the `i`-th variable. -/
  xr : Fin n → carrier →ₗ[k] carrier
  xl_comm : ∀ i j, xl i ∘ₗ xl j = xl j ∘ₗ xl i
  xr_comm : ∀ i j, xr i ∘ₗ xr j = xr j ∘ₗ xr i
  xl_xr_comm : ∀ i j, xl i ∘ₗ xr j = xr j ∘ₗ xl i
  /-- The part of internal degree `a` and homological degree `b`. -/
  piece : ℤ → ℤ → Submodule k carrier
  isInternal : DirectSum.IsInternal (fun p : ℤ × ℤ => piece p.1 p.2)
  xl_mem : ∀ i a b m, m ∈ piece a b → xl i m ∈ piece (a + 2) b
  xr_mem : ∀ i a b m, m ∈ piece a b → xr i m ∈ piece (a + 2) b
  /-- The differential. -/
  d : carrier →ₗ[k] carrier
  d_xl : ∀ i, d ∘ₗ xl i = xl i ∘ₗ d
  d_xr : ∀ i, d ∘ₗ xr i = xr i ∘ₗ d
  d_mem : ∀ a b m, m ∈ piece a b → d m ∈ piece a (b + 1)
  d_comp_d : d ∘ₗ d = 0

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

instance (M : BimoduleComplex k n) : AddCommGroup M.carrier := M.addCommGroup

instance (M : BimoduleComplex k n) : Module k M.carrier := M.module

/-- The sign operator: multiplication by `(-1)^b` on the part of homological degree `b`. -/
def sign (M : BimoduleComplex k n) : M.carrier →ₗ[k] M.carrier :=
  Internal.scale (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal
    (fun p => ((p.2.negOnePow : ℤ) : k))

theorem sign_of_mem (M : BimoduleComplex k n) {a b : ℤ} {m : M.carrier} (hm : m ∈ M.piece a b) :
    M.sign m = ((b.negOnePow : ℤ) : k) • m :=
  Internal.scale_of_mem (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal _ (i := (a, b)) hm

theorem xl_comm_apply (M : BimoduleComplex k n) (i j : Fin n) (m : M.carrier) :
    M.xl i (M.xl j m) = M.xl j (M.xl i m) :=
  LinearMap.congr_fun (M.xl_comm i j) m

theorem xr_comm_apply (M : BimoduleComplex k n) (i j : Fin n) (m : M.carrier) :
    M.xr i (M.xr j m) = M.xr j (M.xr i m) :=
  LinearMap.congr_fun (M.xr_comm i j) m

theorem xl_xr_comm_apply (M : BimoduleComplex k n) (i j : Fin n) (m : M.carrier) :
    M.xl i (M.xr j m) = M.xr j (M.xl i m) :=
  LinearMap.congr_fun (M.xl_xr_comm i j) m

theorem d_xl_apply (M : BimoduleComplex k n) (i : Fin n) (m : M.carrier) :
    M.d (M.xl i m) = M.xl i (M.d m) :=
  LinearMap.congr_fun (M.d_xl i) m

theorem d_xr_apply (M : BimoduleComplex k n) (i : Fin n) (m : M.carrier) :
    M.d (M.xr i m) = M.xr i (M.d m) :=
  LinearMap.congr_fun (M.d_xr i) m

theorem d_d_apply (M : BimoduleComplex k n) (m : M.carrier) : M.d (M.d m) = 0 :=
  LinearMap.congr_fun M.d_comp_d m

/-- A linear map is a homomorphism of bimodules of homological degree `q`: it commutes with the
left and right actions of the variables, preserves internal degrees and raises homological
degrees by `q`. -/
def IsHom (M N : BimoduleComplex k n) (q : ℤ) (f : M.carrier →ₗ[k] N.carrier) : Prop :=
  (∀ i, f ∘ₗ M.xl i = N.xl i ∘ₗ f) ∧ (∀ i, f ∘ₗ M.xr i = N.xr i ∘ₗ f) ∧
    ∀ a b m, m ∈ M.piece a b → f m ∈ N.piece a (b + q)

end BimoduleComplex

variable (k : Type) [CommRing k] (n : ℕ)

/-- The polynomials of internal degree `a`, every variable having degree two. -/
def polyPiece (a : ℤ) : Submodule k (MvPolynomial (Fin n) k) :=
  MvPolynomial.weightedHomogeneousSubmodule k (fun _ : Fin n => (2 : ℤ)) a

theorem isInternal_polyPiece : DirectSum.IsInternal (polyPiece k n) :=
  (MvPolynomial.weightedDecomposition k (fun _ : Fin n => (2 : ℤ))).isInternal

theorem X_mul_mem_polyPiece (i : Fin n) (a : ℤ) (f : MvPolynomial (Fin n) k)
    (hf : f ∈ polyPiece k n a) : MvPolynomial.X i * f ∈ polyPiece k n (a + 2) := by
  rw [polyPiece, MvPolynomial.mem_weightedHomogeneousSubmodule] at hf ⊢
  have := (MvPolynomial.isWeightedHomogeneous_X k (fun _ : Fin n => (2 : ℤ)) i).mul hf
  rwa [add_comm] at this

theorem mul_mem_polyPiece (a b : ℤ) (f g : MvPolynomial (Fin n) k) (hf : f ∈ polyPiece k n a)
    (hg : g ∈ polyPiece k n b) : f * g ∈ polyPiece k n (a + b) := by
  rw [polyPiece, MvPolynomial.mem_weightedHomogeneousSubmodule] at hf hg ⊢
  exact hf.mul hg

theorem one_mem_polyPiece : (1 : MvPolynomial (Fin n) k) ∈ polyPiece k n 0 := by
  rw [polyPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
  exact MvPolynomial.isWeightedHomogeneous_one k _

theorem X_mem_polyPiece (i : Fin n) : (MvPolynomial.X i : MvPolynomial (Fin n) k) ∈
    polyPiece k n 2 := by
  rw [polyPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
  exact MvPolynomial.isWeightedHomogeneous_X k _ i

/-- The polynomial ring `R` as a graded bimodule over itself, placed in homological degree zero
with zero differential.

See more: elias-hogancamp-torus-link-homology p.17
See more: hogancamp-mellit-torus-link-homology p.8 -/
def regular : BimoduleComplex k n where
  carrier := MvPolynomial (Fin n) k
  xl i := LinearMap.mulLeft k (MvPolynomial.X i)
  xr i := LinearMap.mulLeft k (MvPolynomial.X i)
  xl_comm i j := by ext f; simp [mul_left_comm]
  xr_comm i j := by ext f; simp [mul_left_comm]
  xl_xr_comm i j := by ext f; simp [mul_left_comm]
  piece a b := if b = 0 then polyPiece k n a else ⊥
  isInternal := Internal.isInternal_slice (polyPiece k n) (isInternal_polyPiece k n) 0
  xl_mem i a b m hm := by
    by_cases hb : b = 0
    · simp only [hb, if_true] at hm ⊢
      exact X_mul_mem_polyPiece k n i a m hm
    · simp only [hb, if_false, Submodule.mem_bot] at hm ⊢
      simp [hm]
  xr_mem i a b m hm := by
    by_cases hb : b = 0
    · simp only [hb, if_true] at hm ⊢
      exact X_mul_mem_polyPiece k n i a m hm
    · simp only [hb, if_false, Submodule.mem_bot] at hm ⊢
      simp [hm]
  d := 0
  d_xl i := by simp
  d_xr i := by simp
  d_mem a b m hm := by simp
  d_comp_d := by simp


variable {k n}

/-- The grading shift `Q^a T^b` of a complex of graded bimodules: the part of bidegree `(a', b')`
of the shifted complex is the part of bidegree `(a' - a, b' - b)` of the original one, and the
differential is multiplied by `(-1)^b`.

See more: hogancamp-mellit-torus-link-homology p.7
See more: elias-hogancamp-torus-link-homology p.17
Convention: `shift a b` is `Q^a T^b` of Hogancamp and Mellit, so the shift `(1)` of Elias and Hogancamp is `shift (-1) 0`. -/
def BimoduleComplex.shift (a b : ℤ) (M : BimoduleComplex k n) : BimoduleComplex k n where
  carrier := M.carrier
  xl := M.xl
  xr := M.xr
  xl_comm := M.xl_comm
  xr_comm := M.xr_comm
  xl_xr_comm := M.xl_xr_comm
  piece a' b' := M.piece (a' - a) (b' - b)
  isInternal := Internal.isInternal_comp_equiv (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal
    ⟨fun p => (p.1 - a, p.2 - b), fun p => (p.1 + a, p.2 + b), fun p => by simp, fun p => by simp⟩
  xl_mem i a' b' m hm := by
    have := M.xl_mem i _ _ m hm
    rwa [show a' - a + 2 = a' + 2 - a by ring] at this
  xr_mem i a' b' m hm := by
    have := M.xr_mem i _ _ m hm
    rwa [show a' - a + 2 = a' + 2 - a by ring] at this
  d := ((b.negOnePow : ℤ) : k) • M.d
  d_xl i := by rw [LinearMap.smul_comp, LinearMap.comp_smul, M.d_xl]
  d_xr i := by rw [LinearMap.smul_comp, LinearMap.comp_smul, M.d_xr]
  d_mem a' b' m hm := by
    have := M.d_mem _ _ m hm
    rw [show b' - b + 1 = b' + 1 - b by ring] at this
    exact Submodule.smul_mem _ _ this
  d_comp_d := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, M.d_comp_d, smul_zero, smul_zero]

end Soergel
