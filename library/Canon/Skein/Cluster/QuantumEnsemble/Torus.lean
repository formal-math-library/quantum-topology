import Canon.Skein.Cluster.Double.Basic
import Canon.Skein.Cluster.FockGoncharov.QuantumTorus


noncomputable section

open CategoryTheory LinearMap.BilinForm LaurentPolynomial
open scoped TensorProduct

structure SkewFractionField (R A : Type) [CommRing R] [Ring A] [Algebra R A] where
  K : Type
  [divisionRing : DivisionRing K]
  [algebra : Algebra R K]
  ι : A →ₐ[R] K
  injective : Function.Injective ι
  closure_eq : Subfield.closure (Set.range ι) = ⊤

attribute [instance] SkewFractionField.divisionRing SkewFractionField.algebra

namespace SkewFractionField

theorem injective_numeratorRingHom (R A : Type) [CommRing R] [Ring A] [Algebra R A]
    [Nontrivial A] [NoZeroDivisors A] [OreLocalization.OreSet (nonZeroDivisors A)] :
    Function.Injective ((⟨OreLocalization.numeratorRingHom, fun _ => rfl⟩ :
      A →ₐ[R] OreLocalization (nonZeroDivisors A) A)) :=
  OreLocalization.numeratorHom_inj inf_le_left

theorem closure_range_numeratorRingHom (R A : Type) [CommRing R] [Ring A] [Algebra R A]
    [Nontrivial A] [NoZeroDivisors A] [OreLocalization.OreSet (nonZeroDivisors A)] :
    Subfield.closure (Set.range ((⟨OreLocalization.numeratorRingHom, fun _ => rfl⟩ :
      A →ₐ[R] OreLocalization (nonZeroDivisors A) A))) = ⊤ :=
  eq_top_iff.2 fun x _ => by
    induction x using OreLocalization.ind with
    | _ r s =>
      have hs : (s : A) /ₒ (1 : nonZeroDivisors A) * ((1 : A) /ₒ s) = 1 := by
        simpa only [OreLocalization.mul_cancel, OneMemClass.coe_one] using
          OreLocalization.mul_inv (S := nonZeroDivisors A) s 1
      have h : r /ₒ s =
          ((s : A) /ₒ (1 : nonZeroDivisors A))⁻¹ * (r /ₒ (1 : nonZeroDivisors A)) := by
        rw [← eq_inv_of_mul_eq_one_right hs, OreLocalization.one_div_mul, one_mul]
      rw [h]
      exact Subfield.mul_mem _ (Subfield.inv_mem _ (Subfield.subset_closure ⟨s, rfl⟩))
        (Subfield.subset_closure ⟨r, rfl⟩)

def oreLocalization (R A : Type) [CommRing R] [Ring A] [Algebra R A] [Nontrivial A]
    [NoZeroDivisors A] [OreLocalization.OreSet (nonZeroDivisors A)] : SkewFractionField R A where
  K := OreLocalization (nonZeroDivisors A) A
  ι := ⟨OreLocalization.numeratorRingHom, fun _ => rfl⟩
  injective := injective_numeratorRingHom R A
  closure_eq := closure_range_numeratorRingHom R A

variable {R A : Type} [CommRing R] [Ring A] [Algebra R A]

theorem injective_op (F : SkewFractionField R A) : Function.Injective (AlgHom.op F.ι) :=
  MulOpposite.op_injective.comp (F.injective.comp MulOpposite.unop_injective)

theorem closure_range_op (F : SkewFractionField R A) :
    Subfield.closure (Set.range (AlgHom.op F.ι)) = ⊤ :=
  eq_top_iff.2 fun x _ => by
    have key : ∀ y ∈ Subfield.closure (Set.range F.ι),
        MulOpposite.op y ∈ Subfield.closure (Set.range (AlgHom.op F.ι)) := fun y hy => by
      induction hy using Subfield.closure_induction with
      | mem y hy =>
        obtain ⟨a, rfl⟩ := hy
        exact Subfield.subset_closure ⟨MulOpposite.op a, rfl⟩
      | one => exact Subfield.one_mem _
      | add _ _ _ _ h1 h2 => exact Subfield.add_mem _ h1 h2
      | neg _ _ h => exact Subfield.neg_mem _ h
      | inv _ _ h => exact Subfield.inv_mem _ h
      | mul _ _ _ _ h1 h2 => exact Subfield.mul_mem _ h2 h1
    exact key x.unop (F.closure_eq ▸ Subfield.mem_top _)

def op (F : SkewFractionField R A) : SkewFractionField R Aᵐᵒᵖ where
  K := F.Kᵐᵒᵖ
  ι := AlgHom.op F.ι
  injective := F.injective_op
  closure_eq := F.closure_range_op

end SkewFractionField

namespace ClusterAlgebra

def quantumDilogRatio {K : Type*} [DivisionRing K] (qk x : K) (e : ℤ) : K :=
  if e ≤ 0 then ((List.range (-e).toNat).map fun s => 1 + qk ^ (2 * s + 1) * x).prod
  else ((List.range e.toNat).map fun s => 1 + qk⁻¹ ^ (2 * s + 1) * x).prod⁻¹

end ClusterAlgebra

namespace ClusterAlgebra.Feed

variable {I : Type} [Fintype I] [DecidableEq I] (R : Type) [CommRing R] (t : Rˣ)

def doubleQuantumForm (i : Feed I) : LinearMap.BilinForm ℤ i.toFeedLattice.DoubleLattice :=
  let g := Finsupp.lcoeFun ∘ₗ i.toFeedLattice.doubleBasis.repr.toLinearMap
  (Matrix.toBilin' (Matrix.fromBlocks (Matrix.of fun a b => i.ε a b * i.integralLanglandsDual.d b)
    (Matrix.diagonal i.integralLanglandsDual.d) (-Matrix.diagonal i.integralLanglandsDual.d) 0)).compl₁₂ g g

abbrev doubleQuantumTorus (i : Feed I) : Type := QuantumTorus R t i.doubleQuantumForm

def doubleQuantumTorusStar (i : Feed I) [StarRing R] (hσ : star (t : R) = ↑t⁻¹) :
    i.doubleQuantumTorus R t →+* (i.doubleQuantumTorus R t)ᵐᵒᵖ :=
  QuantumTorus.bar (starRingEnd R) hσ fun a b => by
    simp only [doubleQuantumForm, LinearMap.compl₁₂_apply, Matrix.toBilin'_apply,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_comm.trans
      (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)
    have h : ∀ x y, -i.ε y x * i.integralLanglandsDual.d x = -(-i.ε x y * i.integralLanglandsDual.d y) :=
      fun x y => i.integralLanglandsDual.skew x y
    rcases x with x | x <;> rcases y with y | y <;>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.neg_apply, Matrix.diagonal_apply,
        Matrix.zero_apply, eq_comm (a := x)]
    · let g := Finsupp.lcoeFun ∘ₗ
        (i.toFeedLattice.doubleBasis.repr : i.toFeedLattice.DoubleLattice →ₗ[ℤ] I ⊕ I →₀ ℤ)
      linear_combination (-(g b (Sum.inl y) * g a (Sum.inl x))) * h x y
    all_goals by_cases hxy : y = x <;> (try simp only [hxy, ↓reduceIte]) <;> ring

def doubleB (i : Feed I) (a : I) : i.doubleQuantumTorus R t :=
  QuantumTorus.monomial R t _ (i.toFeedLattice.doubleBasis (.inr a))

def doubleX (i : Feed I) (a : I) : i.doubleQuantumTorus R t :=
  QuantumTorus.monomial R t _ (i.toFeedLattice.doubleBasis (.inl a))

structure QuantumDoubleMutation (i : Feed I) (k : I)
    (F : SkewFractionField R (i.doubleQuantumTorus R t))
    (F' : SkewFractionField R ((i.mutate k).doubleQuantumTorus R t)) where
  sharp : F.K ≃ₐ[R] F.K
  prime : F'.K →ₐ[R] F.K
  prime_ι : ∀ v, prime (F'.ι (QuantumTorus.monomial R t _ v)) =
    F.ι (QuantumTorus.monomial R t _ (i.basisChangeD k v))
  sharp_B : ∀ a, sharp (F.ι (i.doubleB R t a)) = if a = k then F.ι (i.doubleB R t k) *
    (1 + algebraMap R F.K ↑(t ^ i.integralLanglandsDual.d k) * F.ι (i.doubleX R t k)) *
    (1 + algebraMap R F.K ↑(t ^ i.integralLanglandsDual.d k) * F.ι (QuantumTorus.monomial R t _
      (i.toFeedLattice.doubleBasis (.inl k) +
        ∑ j, i.ε k j • i.toFeedLattice.doubleBasis (.inr j))))⁻¹
    else F.ι (i.doubleB R t a)
  sharp_X : ∀ a, sharp (F.ι (i.doubleX R t a)) = F.ι (i.doubleX R t a) * quantumDilogRatio
    (algebraMap R F.K ↑(t ^ i.integralLanglandsDual.d k)) (F.ι (i.doubleX R t k)) (i.ε a k)

def QuantumDoubleMutation.toAlgHom {i : Feed I} {k : I} {F F'}
    (m : QuantumDoubleMutation R t i k F F') : F'.K →ₐ[R] F.K := m.sharp.toAlgHom.comp m.prime

end ClusterAlgebra.Feed

namespace ClusterAlgebra

variable {R : Type} [CommRing R] {t : Rˣ} {I : Type} [Fintype I] [DecidableEq I]

structure FeedFracSystem (R : Type) [CommRing R] (I : Type) [Fintype I] [DecidableEq I]
    (A : Feed I → Type) [∀ j, Ring (A j)] [∀ j, Algebra R (A j)] where
  frac : ∀ j, SkewFractionField R (A j)
  mutMap : ∀ j k, (frac (j.mutate k)).K →ₐ[R] (frac j).K
  relMap : ∀ j σ, (frac (j.relabel σ)).K →ₐ[R] (frac j).K

namespace FeedFracSystem

variable {A : Feed I → Type} [∀ j, Ring (A j)] [∀ j, Algebra R (A j)] (S : FeedFracSystem R I A)

def stepMap : {j j' : Feed I} → j.ClusterStep j' → ((S.frac j').K →ₐ[R] (S.frac j).K)
  | _, _, .mutate j k => S.mutMap j k
  | _, _, .relabel j σ => S.relMap j σ

def transformation {i : Feed I} : {j : Feed I} → i.ClusterTransformation j →
    ((S.frac j).K →ₐ[R] (S.frac i).K)
  | _, .nil => AlgHom.id R _
  | _, .cons c e => (transformation c).comp (S.stepMap (I := I) e)

/-- The algebra of *universally Laurent* elements, or regular functions, of a system of skew fields
of fractions over the feeds, seen from the feed `i`: the elements of the skew field of `i` that are
Laurent in every coordinate chart. There is one chart for each feed cluster transformation
`c : i → j`, and an element is Laurent in it if it comes from the algebra `A j` under the
homomorphism that `c` gives from the skew field of `j` to that of `i`.

Two transformations from `i` to one feed `j` are two charts: an element must be Laurent in both, but
it need not be the same expression in both. For the quantum double this is the algebra `L_q`, for
the quantum tori of the feeds the algebra of the quantum cluster `X`-variety.

See more: fock-goncharov-cluster-ensembles p.43
See more: fock-goncharov-quantum-dilogarithm p.35 -/
def regularFunctions (i : Feed I) : Subalgebra R (S.frac i).K :=
  ⨅ (j : Feed I) (c : i.ClusterTransformation j), ((S.transformation c).comp (S.frac j).ι).range

def op : FeedFracSystem R I fun j => (A j)ᵐᵒᵖ where
  frac j := (S.frac j).op
  mutMap j k := AlgHom.op (S.mutMap j k)
  relMap j σ := AlgHom.op (S.relMap j σ)

end FeedFracSystem

def modularParameter (ħ : ℂ) (D : ℤ) : ℂˣ :=
  Units.mk0 (Complex.exp (Real.pi * Complex.I * ħ / D)) (Complex.exp_ne_zero _)

namespace Feed

def ClusterStep.coordMap {K : Type*} (f : Feed I → I → (I → K) → I → K) :
    {j j' : Feed I} → j.ClusterStep j' → (I → K) → I → K
  | _, _, .mutate j k => f j k
  | _, _, .relabel _ σ => (· ∘ σ.symm)

def ClusterTransformation.coordMap {K : Type*} (f : Feed I → I → (I → K) → I → K) {i : Feed I} :
    {j : Feed I} → i.ClusterTransformation j → (I → K) → I → K
  | _, .nil => id
  | _, .cons c e => ClusterStep.coordMap (I := I) f e ∘ coordMap f c

abbrev ClusterTransformation.xMap (K : Type*) [Field K] {i j : Feed I}
    (c : i.ClusterTransformation j) : (I → K) → I → K :=
  ClusterTransformation.coordMap (fun j k => j.mutateXCluster k) c

abbrev ClusterTransformation.aMap (K : Type*) [Field K] {i j : Feed I}
    (c : i.ClusterTransformation j) : (I → K) → I → K :=
  ClusterTransformation.coordMap (fun j k => j.mutateACluster k) c

end Feed

end ClusterAlgebra
