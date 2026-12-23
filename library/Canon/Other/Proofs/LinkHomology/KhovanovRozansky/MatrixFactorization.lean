import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Graded matrix factorizations

Over a ring of polynomials whose variables have degree `2`, a graded factorization with potential
`w` is a free module graded by `ℤ` and by parity with an odd endomorphism of degree `n + 1` whose
square is `w`. Maps commute with the differentials.
-/

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology.KhovanovRozansky

variable (σ : Type)

/-- A free module over the polynomials in `σ` that is graded by `ℤ` and by parity, given with a
homogeneous basis: the monomial of degree `e` on the basis vector `i` has parity `parity i` and
degree `2 e + degree i`.


-/
structure GradedFreeModule where
  /-- The module. -/
  Carrier : Type
  [addCommGroup : AddCommGroup Carrier]
  [module : Module (MvPolynomial σ ℚ) Carrier]
  /-- The type that indexes the basis. -/
  Index : Type
  /-- A homogeneous basis. -/
  basis : Module.Basis Index (MvPolynomial σ ℚ) Carrier
  /-- The parity of a basis vector. -/
  parity : Index → ZMod 2
  /-- The degree of a basis vector. -/
  degree : Index → ℤ

variable {σ}

namespace GradedFreeModule

instance (M : GradedFreeModule σ) : AddCommGroup M.Carrier := M.addCommGroup

instance (M : GradedFreeModule σ) : Module (MvPolynomial σ ℚ) M.Carrier := M.module

variable {M N P : GradedFreeModule σ}

/-- A linear map is homogeneous of degree `k` and parity `p` if in its matrix in the homogeneous
bases every monomial raises the degree by `k` and the parity by `p`. -/
def IsHomogeneousMap (f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier) (k : ℤ) (p : ZMod 2) : Prop :=
  ∀ i j m, (N.basis.repr (f (M.basis i)) j).coeff m ≠ 0 →
    N.parity j = M.parity i + p ∧ 2 * (m.degree : ℤ) + N.degree j = M.degree i + k

lemma isHomogeneousMap_zero (k : ℤ) (p : ZMod 2) :
    IsHomogeneousMap (0 : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier) k p := fun i j m h => by
  simp at h

lemma isHomogeneousMap_id : IsHomogeneousMap (LinearMap.id (M := M.Carrier) (R := MvPolynomial σ ℚ))
    0 0 := fun i j m h => by
  classical
  rw [LinearMap.id_apply, Module.Basis.repr_self, Finsupp.single_apply] at h
  split at h
  · next hij =>
    subst hij
    rw [MvPolynomial.coeff_one] at h
    split at h
    · next hm => simp [← hm]
    · exact absurd rfl h
  · exact absurd (MvPolynomial.coeff_zero m) h

lemma IsHomogeneousMap.add {f g : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier} {k : ℤ} {p : ZMod 2}
    (hf : IsHomogeneousMap f k p) (hg : IsHomogeneousMap g k p) : IsHomogeneousMap (f + g) k p :=
  fun i j m h => by
  by_cases h' : (N.basis.repr (f (M.basis i)) j).coeff m = 0
  · exact hg i j m (by simpa [h'] using h)
  · exact hf i j m h'

lemma IsHomogeneousMap.neg {f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier} {k : ℤ} {p : ZMod 2}
    (hf : IsHomogeneousMap f k p) : IsHomogeneousMap (-f) k p :=
  fun i j m h => hf i j m fun h0 => h <| by
    rw [LinearMap.neg_apply, map_neg, Finsupp.neg_apply]
    exact ((MvPolynomial.lcoeff ℚ m).map_neg _).trans (neg_eq_zero.2 h0)

lemma IsHomogeneousMap.comp {f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier}
    {g : N.Carrier →ₗ[MvPolynomial σ ℚ] P.Carrier} {k l : ℤ} {p q : ZMod 2}
    (hf : IsHomogeneousMap f k p) (hg : IsHomogeneousMap g l q) :
    IsHomogeneousMap (g ∘ₗ f) (k + l) (p + q) := fun i j m h => by
  classical
  have hrepr : P.basis.repr (g (f (M.basis i))) j =
      ∑ a ∈ (N.basis.repr (f (M.basis i))).support,
        N.basis.repr (f (M.basis i)) a * P.basis.repr (g (N.basis a)) j := by
    conv_lhs => rw [← N.basis.linearCombination_repr (f (M.basis i))]
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  rw [LinearMap.comp_apply, hrepr, MvPolynomial.coeff_sum] at h
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [MvPolynomial.coeff_mul] at ha
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨hp, hk⟩ := hf i a _ (left_ne_zero_of_mul hne)
  obtain ⟨hq, hl⟩ := hg a j _ (right_ne_zero_of_mul hne)
  refine ⟨by rw [hq, hp, add_assoc], ?_⟩
  rw [← Finset.mem_antidiagonal.1 hx, map_add, Nat.cast_add]
  omega

end GradedFreeModule

open GradedFreeModule

/-- A graded matrix factorization with potential `w`: a free graded module with an odd
differential of degree `n + 1` whose square is multiplication by `w`. Its even and odd parts are
`M⁰` and `M¹`.



-/
structure MatrixFactorization (n : ℕ) (w : MvPolynomial σ ℚ) extends GradedFreeModule σ where
  /-- The differential. -/
  differential : Carrier →ₗ[MvPolynomial σ ℚ] Carrier
  differential_sq : ∀ v, differential (differential v) = w • v
  differential_isHomogeneous : toGradedFreeModule.IsHomogeneousMap
    (N := toGradedFreeModule) differential (n + 1) 1

namespace MatrixFactorization

variable {n : ℕ} {w : MvPolynomial σ ℚ}

/-- The maps of graded factorizations: linear maps of degree `0` that keep the parity and commute
with the differentials. -/
def homSubgroup (M N : MatrixFactorization n w) :
    AddSubgroup (M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier) where
  carrier := {f | IsHomogeneousMap f 0 0 ∧ N.differential ∘ₗ f = f ∘ₗ M.differential}
  zero_mem' := ⟨isHomogeneousMap_zero 0 0, by simp⟩
  add_mem' {f g} hf hg :=
    ⟨hf.1.add hg.1, by rw [LinearMap.comp_add, LinearMap.add_comp, hf.2, hg.2]⟩
  neg_mem' {f} hf := ⟨hf.1.neg, by rw [LinearMap.comp_neg, LinearMap.neg_comp, hf.2]⟩

/-- The category of graded factorizations with potential `w`.


-/
instance category : Category (MatrixFactorization n w) where
  Hom M N := homSubgroup M N
  id M := ⟨LinearMap.id, isHomogeneousMap_id, rfl⟩
  comp f g := ⟨g.1 ∘ₗ f.1, by simpa using f.2.1.comp g.2.1, by
    rw [← LinearMap.comp_assoc, g.2.2, LinearMap.comp_assoc, f.2.2, LinearMap.comp_assoc]⟩

@[ext]
lemma hom_ext {M N : MatrixFactorization n w} {f g : M ⟶ N} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

instance : Preadditive (MatrixFactorization n w) where
  homGroup M N := (homSubgroup M N).toAddCommGroup
  add_comp _ _ _ f f' g := hom_ext (LinearMap.comp_add f.1 f'.1 g.1)
  comp_add _ _ _ f g g' := hom_ext (LinearMap.add_comp f.1 g'.1 g.1)

/-- The differential of `M / 𝔪 M`, where `𝔪` is the ideal of the variables: the constant terms of
the matrix of the differential, acting on the rational span of the basis. -/
def reducedDifferential (M : MatrixFactorization n w) :
    (M.Index →₀ ℚ) →ₗ[ℚ] (M.Index →₀ ℚ) :=
  Finsupp.linearCombination ℚ fun i =>
    (M.basis.repr (M.differential (M.basis i))).mapRange MvPolynomial.constantCoeff
      (map_zero _)

/-- The cohomology `H(M)`, that of the complex of vector spaces `M / 𝔪 M`, is finite-dimensional.



-/
def HasFiniteCohomology (M : MatrixFactorization n w) : Prop :=
  Module.Finite ℚ (LinearMap.ker M.reducedDifferential ⧸
    (LinearMap.range M.reducedDifferential).comap (LinearMap.ker M.reducedDifferential).subtype)

/-- The shift `M⟨p⟩{q}`: the parity is raised by `p` and the degree by `q`, and `⟨1⟩` negates
the differential.


-/
def shift (M : MatrixFactorization n w) (p : ZMod 2) (q : ℤ) : MatrixFactorization n w where
  toGradedFreeModule :=
    { M.toGradedFreeModule with
      parity := fun i => M.parity i + p
      degree := fun i => M.degree i + q }
  differential := if p = 0 then M.differential else -M.differential
  differential_sq v := by
    split_ifs
    · exact M.differential_sq v
    · simpa using M.differential_sq v
  differential_isHomogeneous i j m h := by
    have hd : IsHomogeneousMap (M := M.toGradedFreeModule) (N := M.toGradedFreeModule)
        (if p = 0 then M.differential else -M.differential) (n + 1) 1 := by
      split_ifs
      exacts [M.differential_isHomogeneous, M.differential_isHomogeneous.neg]
    obtain ⟨h₁, h₂⟩ := hd i j m h
    exact ⟨show M.parity j + p = M.parity i + p + 1 by rw [h₁]; ring,
      show 2 * (m.degree : ℤ) + (M.degree j + q) = M.degree i + q + (n + 1) by omega⟩

lemma shift_differential (M : MatrixFactorization n w) (p : ZMod 2) (q : ℤ) :
    (M.shift p q).differential = if p = 0 then M.differential else -M.differential := rfl

lemma isHomogeneousMap_shift {M N : MatrixFactorization n w}
    {f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier} {k : ℤ} {a : ZMod 2}
    (hf : IsHomogeneousMap f k a) (p : ZMod 2) (q : ℤ) :
    IsHomogeneousMap (M := (M.shift p q).toGradedFreeModule) (N := (N.shift p q).toGradedFreeModule)
      f k a := fun i j m h => by
  obtain ⟨h₁, h₂⟩ := hf i j m h
  exact ⟨show N.parity j + p = M.parity i + p + a by rw [h₁]; ring,
    show 2 * (m.degree : ℤ) + (N.degree j + q) = M.degree i + q + k by omega⟩

lemma shift_comp {M N : MatrixFactorization n w}
    {f : M.Carrier →ₗ[MvPolynomial σ ℚ] N.Carrier}
    (hf : N.differential ∘ₗ f = f ∘ₗ M.differential) (p : ZMod 2) (q : ℤ) :
    (N.shift p q).differential ∘ₗ f = f ∘ₗ (M.shift p q).differential := by
  rw [shift_differential, shift_differential]
  split_ifs
  · exact hf
  · refine LinearMap.ext fun v => ?_
    show -N.differential (f v) = f (-M.differential v)
    rw [map_neg]
    exact congrArg Neg.neg (LinearMap.congr_fun hf v)

lemma hasFiniteCohomology_shift {M : MatrixFactorization n w} (hM : M.HasFiniteCohomology)
    (p : ZMod 2) (q : ℤ) : (M.shift p q).HasFiniteCohomology := by
  by_cases hp : p = 0
  · have h : (M.shift p q).reducedDifferential = M.reducedDifferential := by
      simp only [reducedDifferential, shift_differential, if_pos hp]
      rfl
    rw [HasFiniteCohomology, h]
    exact hM
  · have h : (M.shift p q).reducedDifferential = -M.reducedDifferential := by
      have : ∀ i j : M.Index, (Finsupp.linearCombination ℚ
          (fun i => (M.basis.repr ((if p = 0 then M.differential else -M.differential)
            (M.basis i))).mapRange MvPolynomial.constantCoeff (map_zero _))
          (Finsupp.single i 1)) j = (-M.reducedDifferential (Finsupp.single i 1)) j := fun i j => by
        simp [reducedDifferential, hp, Finsupp.linearCombination_single]
      exact Finsupp.lhom_ext' fun i => LinearMap.ext_ring (Finsupp.ext fun j => this i j)
    have key : ∀ g : (M.Index →₀ ℚ) →ₗ[ℚ] (M.Index →₀ ℚ), g = -M.reducedDifferential →
        Module.Finite ℚ (LinearMap.ker g ⧸ (LinearMap.range g).comap (LinearMap.ker g).subtype) := by
      rintro g rfl
      rw [LinearMap.ker_neg, LinearMap.range_neg]
      exact hM
    exact key _ h

/-- The direct sum of finitely many factorizations. -/
def pi {ι : Type} [Fintype ι] (M : ι → MatrixFactorization n w) : MatrixFactorization n w where
  Carrier := ∀ i, (M i).Carrier
  Index := Σ i, (M i).Index
  basis := Pi.basis fun i => (M i).basis
  parity x := (M x.1).parity x.2
  degree x := (M x.1).degree x.2
  differential := LinearMap.pi fun i => (M i).differential ∘ₗ LinearMap.proj i
  differential_sq v := funext fun i => (M i).differential_sq (v i)
  differential_isHomogeneous := fun ⟨i, a⟩ ⟨j, c⟩ m h => by
    classical
    simp only [Pi.basis_apply, Pi.basis_repr, LinearMap.pi_apply, LinearMap.comp_apply,
      LinearMap.proj_apply] at h
    by_cases hij : j = i
    · subst hij
      rw [Pi.single_eq_same] at h
      exact (M j).differential_isHomogeneous a c m h
    · simp [Pi.single_eq_of_ne hij] at h

end MatrixFactorization

end Canon.LinkHomology.KhovanovRozansky
