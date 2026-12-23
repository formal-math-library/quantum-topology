import Canon.Topology.Knot.Braid.Burau
import Canon.RepresentationTheory.Hecke.TypeA


noncomputable section

open BraidGroup

namespace BirmanWenzl

variable {R : Type*} [CommRing R] {n : ℕ}

def cap (m : Rˣ) (i : Fin (n - 1)) : MonoidAlgebra R (BraidGroup n) :=
  (↑m⁻¹ : R) • (MonoidAlgebra.of R _ (sigma i) + MonoidAlgebra.of R _ (sigma i)⁻¹) - 1

def delta (l m : Rˣ) : R := ((l : R) + ↑l⁻¹) * ↑m⁻¹ - 1

inductive Rel (l m : Rˣ) (n : ℕ) :
    MonoidAlgebra R (BraidGroup n) → MonoidAlgebra R (BraidGroup n) → Prop
  | cap_mul_sigma (i : Fin (n - 1)) :
      Rel l m n (cap m i * MonoidAlgebra.of R _ (sigma i)) ((↑l⁻¹ : R) • cap m i)
  | sigma_mul_cap (i : Fin (n - 1)) :
      Rel l m n (MonoidAlgebra.of R _ (sigma i) * cap m i) ((↑l⁻¹ : R) • cap m i)
  | cap_mul_cap (i : Fin (n - 1)) : Rel l m n (cap m i * cap m i) (delta l m • cap m i)
  | cap_sigma_cap (i j : Fin (n - 1)) (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      Rel l m n (cap m i * MonoidAlgebra.of R _ (sigma j) * cap m i) ((l : R) • cap m i)
  | cap_sigmaInv_cap (i j : Fin (n - 1)) (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      Rel l m n (cap m i * MonoidAlgebra.of R _ (sigma j)⁻¹ * cap m i) ((↑l⁻¹ : R) • cap m i)
  | cap_cap_cap (i j : Fin (n - 1)) (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      Rel l m n (cap m i * cap m j * cap m i) (cap m i)
  | sigma_sigma_cap (i j : Fin (n - 1)) (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      Rel l m n (MonoidAlgebra.of R _ (sigma j) * MonoidAlgebra.of R _ (sigma i) * cap m j)
        (cap m i * cap m j)
  | cap_sigma_sigma (i j : Fin (n - 1)) (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      Rel l m n (cap m i * MonoidAlgebra.of R _ (sigma j) * MonoidAlgebra.of R _ (sigma i))
        (cap m i * cap m j)

end BirmanWenzl

abbrev BirmanWenzlAlgebra (R : Type*) [CommRing R] (l m : Rˣ) (n : ℕ) : Type _ :=
  RingQuot (BirmanWenzl.Rel l m n)

namespace BirmanWenzlAlgebra

variable {R : Type*} [CommRing R] {l m : Rˣ} {n : ℕ}

def mk : MonoidAlgebra R (BraidGroup n) →ₐ[R] BirmanWenzlAlgebra R l m n :=
  RingQuot.mkAlgHom R (BirmanWenzl.Rel l m n)

def g (i : Fin (n - 1)) : BirmanWenzlAlgebra R l m n :=
  mk (MonoidAlgebra.of R (BraidGroup n) (sigma i))

def e (i : Fin (n - 1)) : BirmanWenzlAlgebra R l m n := mk (BirmanWenzl.cap m i)

def krammerQ (r : Rˣ) : R := -↑(r ^ 2)⁻¹

def krammerT (r l : Rˣ) : R := ↑(r ^ 3 * l⁻¹)

def krammerGen (r l : Rˣ) (n : ℕ) (k : Fin (n - 1)) : Module.End R (LKBIndex n →₀ R) :=
  (r : R) • lkbGenerator (krammerQ r) (krammerT r l) k

def IsKrammerAction (r l m : Rˣ) (_hm : (m : R) = r + ↑r⁻¹) (n : ℕ)
    (act : BirmanWenzlAlgebra R l m n →ₐ[R] Module.End R (LKBIndex n →₀ R)) : Prop :=
  ∀ k : Fin (n - 1), act (g k) = krammerGen r l n k

end BirmanWenzlAlgebra

end
