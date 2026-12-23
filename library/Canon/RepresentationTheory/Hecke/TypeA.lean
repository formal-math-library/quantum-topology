import Canon.Topology.Knot.Braid.Permutation
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.RingQuot


noncomputable section

namespace HeckeAlgebra

variable (Λ : Type*) [CommRing Λ]

inductive Rel (x : Λˣ) (z : Λ) (n : ℕ) :
    MonoidAlgebra Λ (BraidGroup n) → MonoidAlgebra Λ (BraidGroup n) → Prop
  | quadratic (i : Fin (n - 1)) :
      Rel x z n ((↑x⁻¹ : Λ) • MonoidAlgebra.of Λ _ (BraidGroup.sigma i) -
        (x : Λ) • MonoidAlgebra.of Λ _ (BraidGroup.sigma i)⁻¹) (algebraMap Λ _ z)

end HeckeAlgebra

def HeckeAlgebra (Λ : Type*) [CommRing Λ] (x : Λˣ) (z : Λ) (n : ℕ) : Type _ :=
  RingQuot (HeckeAlgebra.Rel Λ x z n)

namespace HeckeAlgebra

variable {Λ : Type*} [CommRing Λ] {x : Λˣ} {z : Λ} {n : ℕ}

instance : Ring (HeckeAlgebra Λ x z n) := inferInstanceAs (Ring (RingQuot _))

instance : Algebra Λ (HeckeAlgebra Λ x z n) := inferInstanceAs (Algebra Λ (RingQuot _))

def mk : MonoidAlgebra Λ (BraidGroup n) →ₐ[Λ] HeckeAlgebra Λ x z n :=
  RingQuot.mkAlgHom Λ (Rel Λ x z n)

def ofBraid : BraidGroup n →* HeckeAlgebra Λ x z n :=
  (mk : MonoidAlgebra Λ (BraidGroup n) →ₐ[Λ] HeckeAlgebra Λ x z n).toMonoidHom.comp
    (MonoidAlgebra.of Λ (BraidGroup n))

def T (i : Fin (n - 1)) : HeckeAlgebra Λ x z n := ofBraid (BraidGroup.sigma i)

abbrev SingleParam (Λ : Type*) [CommRing Λ] (z : Λ) (n : ℕ) : Type _ := HeckeAlgebra Λ 1 z n

def rootA (x s : Λˣ) : Λ := -((x : Λ) * ↑s⁻¹)

def rootB (x s : Λˣ) : Λ := (x : Λ) * s

def jucysMurphy (j : Fin n) : SingleParam Λ z n :=
  ∑ i ∈ Finset.univ.filter (· < j), ofBraid (BraidGroup.transpositionBraid i j)

def jucysMurphySum (Λ : Type*) [CommRing Λ] (z : Λ) (n : ℕ) : SingleParam Λ z n :=
  ∑ j, jucysMurphy j


@[simp]
theorem ofBraid_sigma (i : Fin (n - 1)) :
    (ofBraid (BraidGroup.sigma i) : HeckeAlgebra Λ x z n) = T i := rfl

end HeckeAlgebra

end
