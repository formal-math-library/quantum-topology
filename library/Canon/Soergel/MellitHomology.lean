import Canon.Lemmas.Soergel.DirectSumPieces
import Canon.Soergel.Hochschild
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Triply graded homology in Mellit's normalisation

Let `R = k[x_1, …, x_n]` and let `R^S` be the symmetric polynomials. Mellit's bimodules are graded
modules over `R ⊗_{R^S} R`. He computes the Hochschild cohomology of a bimodule with the complex of
free modules `Λ^p V ⊗ R ⊗_{R^S} R`, where `V = ⊕ k e_i / ∑ e_i` and `e_i` goes to `x_i - x'_i`:
it is the cohomology of the bimodule maps from this complex to the bimodule. Applied to every term
of a complex of bimodules and followed by the homology of the induced differential it gives the
triply graded homology of Mellit.

The complex comes from a free resolution of `R`. Let `A = R ⊗ R` be the tensor product over
`k[x_1 + … + x_n]` in place of `R^S`. Over `A` the complex with terms `Λ^p V ⊗ A` is a resolution of
`R`, and the tensor product with `R ⊗_{R^S} R` turns it into the complex above. So the Hochschild
cohomology of a bimodule is `Ext` of `R` by the bimodule over `A`.

## Main definitions

* `Soergel.MellitRing k n`: the ring `A`.
* `Soergel.mellitSpace k n`: the space `V`.
* `Supplements.Mellit.Koszul k n p`, `Supplements.Mellit.koszulD k n p`: the free modules
  `Λ^p V ⊗ A` and the maps between them.
* `Supplements.Mellit.BimoduleRing k n`: the ring `R ⊗_{R^S} R`.
* `Supplements.Mellit.BimoduleKoszul k n p`: the free modules `Λ^p V ⊗ R ⊗_{R^S} R`.
* `Supplements.Mellit.hochschildCohomology M a j b`: the Hochschild cohomology of degree `j` of
  the term of `M` in homological degree `b`, in internal degree `a`.
* `Soergel.BimoduleComplex.mellitComplex M j`: these groups, for fixed `j`, as a complex of
  bigraded `k`-modules, that is, of graded bimodules over the polynomial ring in no variables.
* `Soergel.mellitHHH M a j b`: the homology of this complex.
-/

open TensorProduct

noncomputable section

/-- The ring `A = R ⊗ R` over `k[x_1 + … + x_n]`, for the polynomial ring `R = k[x_1, …, x_n]`. Its
modules are the `R`-bimodules on which `x_1 + … + x_n` acts in the same way from both sides. -/
def Soergel.MellitRing (k : Type) [CommRing k] (n : ℕ) : Type :=
  MvPolynomial (Fin n) k ⊗[Algebra.adjoin k {∑ i, (MvPolynomial.X i : MvPolynomial (Fin n) k)}]
    MvPolynomial (Fin n) k
deriving CommRing, Algebra k

/-- The tensor `f ⊗ g` of two polynomials, as an element of `A`. -/
def Soergel.MellitRing.tmul {k : Type} [CommRing k] {n : ℕ} (f g : MvPolynomial (Fin n) k) :
    MellitRing k n :=
  f ⊗ₜ g

set_option backward.inferInstanceAs.wrap false in
/-- The space `V = ⊕ k e_i / ∑ e_i`: the tuples `(c_1, …, c_n)`, which stand for `∑ c_i e_i`,
modulo the multiples of `(1, …, 1)`. -/
def Soergel.mellitSpace (k : Type) [CommRing k] (n : ℕ) : Type :=
  (Fin n → k) ⧸ Submodule.span k {(fun _ => 1 : Fin n → k)}
deriving AddCommGroup, Module k

namespace Supplements.Mellit

open Soergel

section Koszul

variable (k : Type) [CommRing k] (n : ℕ)

variable {k n} in
/-- The two copies in `A` of a polynomial in the sum of the variables are the same. -/
theorem tmul_one_eq {f : MvPolynomial (Fin n) k}
    (hf : f ∈ Algebra.adjoin k {∑ i, (.X i : MvPolynomial (Fin n) k)}) :
    (.tmul f 1 : MellitRing k n) = .tmul 1 f := by
  have h := TensorProduct.smul_tmul (R := Algebra.adjoin k {∑ i, (.X i : MvPolynomial (Fin n) k)})
    (⟨f, hf⟩ : Algebra.adjoin k {∑ i, (.X i : MvPolynomial (Fin n) k)})
    (1 : MvPolynomial (Fin n) k) (1 : MvPolynomial (Fin n) k)
  rw [Algebra.smul_def, mul_one] at h
  exact h

/-- The linear map from `V` to `A` that sends the class of `e_i` to `x_i - x'_i`, where
`x_i = x_i ⊗ 1` and `x'_i = 1 ⊗ x_i`. -/
def difference : mellitSpace k n →ₗ[k] MellitRing k n :=
  Submodule.liftQ _
    (Fintype.linearCombination k fun i => .tmul (.X i) 1 - .tmul 1 (.X i))
    (by
      rw [Submodule.span_le]
      rintro _ rfl
      rw [SetLike.mem_coe, LinearMap.mem_ker, Fintype.linearCombination_apply]
      simp only [one_smul, Finset.sum_sub_distrib, sub_eq_zero]
      exact (TensorProduct.sum_tmul _ _ _).symm.trans
        ((tmul_one_eq (Algebra.subset_adjoin rfl)).trans (TensorProduct.tmul_sum _ _ _)))

/-- The free module `Λ^p V ⊗ A` over `A`. -/
abbrev Koszul (p : ℕ) : Type :=
  MellitRing k n ⊗[k] ⋀[k]^p (mellitSpace k n)

/-- The map that sends `v` in `V` to the alternating map `(v_1, …, v_p) ↦ v · v_1 ∧ … ∧ v_p`, where
`v` acts by its image in `A`. -/
def wedge (p : ℕ) : mellitSpace k n →ₗ[k] mellitSpace k n [⋀^Fin p]→ₗ[k] Koszul k n p where
  toFun v := (TensorProduct.mk k (MellitRing k n) (⋀[k]^p (mellitSpace k n))
    (difference k n v)).compAlternatingMap (exteriorPower.ιMulti k p)
  map_add' v w := by ext u; simp
  map_smul' c v := by ext u; simp [TensorProduct.smul_tmul']

/-- The differential of the complex with terms `Λ^p V ⊗ A`, a map of modules over `A`: it sends
`v_0 ∧ … ∧ v_p` to the alternating sum of the `v_i · v_0 ∧ … ∧ v_p` with `v_i` left out of the
exterior product. So `e_i` goes to `x_i - x'_i`. The complex is a resolution of `R`. -/
def koszulD (p : ℕ) : Koszul k n (p + 1) →ₗ[MellitRing k n] Koszul k n p :=
  LinearMap.liftBaseChange _ <|
    exteriorPower.alternatingMapLinearEquiv (N := Koszul k n p) <|
      AlternatingMap.alternatizeUncurryFin (wedge k n p)

/-- The ring `R ⊗_{R^S} R`: the tensor product of the polynomial ring `R = k[x_1, …, x_n]` with
itself over the symmetric polynomials. -/
def BimoduleRing : Type :=
  MvPolynomial (Fin n) k ⊗[MvPolynomial.symmetricSubalgebra (Fin n) k] MvPolynomial (Fin n) k
deriving CommRing, Algebra k

/-- The polynomials in the sum of the variables are symmetric, so they may be moved from one factor
of a tensor product over the symmetric polynomials to the other. -/
theorem compatibleSMul : TensorProduct.CompatibleSMul (MvPolynomial.symmetricSubalgebra (Fin n) k)
    (Algebra.adjoin k {∑ i, (MvPolynomial.X i : MvPolynomial (Fin n) k)}) (MvPolynomial (Fin n) k)
    (MvPolynomial (Fin n) k) where
  smul_tmul r f g :=
    have h : Algebra.adjoin k {∑ i, (.X i : MvPolynomial (Fin n) k)} ≤
        MvPolynomial.symmetricSubalgebra (Fin n) k := Algebra.adjoin_le <| by
      rintro _ rfl
      exact MvPolynomial.psum_one (Fin n) k ▸ MvPolynomial.psum_isSymmetric _ _ 1
    TensorProduct.smul_tmul (⟨r, h r.2⟩ : MvPolynomial.symmetricSubalgebra (Fin n) k) f g

/-- The map from `A` to `R ⊗_{R^S} R` that sends `f ⊗ g` to `f ⊗ g`. -/
def toBimoduleRing : MellitRing k n →ₐ[k] BimoduleRing k n :=
  have := compatibleSMul k n
  Algebra.TensorProduct.mapOfCompatibleSMul (MvPolynomial.symmetricSubalgebra (Fin n) k)
    (Algebra.adjoin k {∑ i, (MvPolynomial.X i : MvPolynomial (Fin n) k)}) k _ _

/-- The ring `R ⊗_{R^S} R` is an algebra over `A`. -/
instance : Algebra (MellitRing k n) (BimoduleRing k n) :=
  (toBimoduleRing k n).toAlgebra

/-- The free module `Λ^p V ⊗ R ⊗_{R^S} R` over `R ⊗_{R^S} R`: the tensor product over `A` of
`R ⊗_{R^S} R` with `Λ^p V ⊗ A`. -/
abbrev BimoduleKoszul (p : ℕ) : Type :=
  BimoduleRing k n ⊗[MellitRing k n] Koszul k n p

end Koszul

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- The linear maps from the terms `Λ^p V ⊗ R ⊗_{R^S} R` to `M`, for all `p`. -/
abbrev Cochains : Type :=
  (p : ℕ) → BimoduleKoszul k n p →ₗ[k] M.carrier

/-- Composition of these maps with the differential of the complex with terms
`Λ^p V ⊗ R ⊗_{R^S} R`. -/
def cochainsD : Cochains M →ₗ[k] Cochains M where
  toFun φ
    | 0 => 0
    | p + 1 => φ p ∘ₗ ((koszulD k n p).baseChange (BimoduleRing k n)).restrictScalars k
  map_add' φ ψ := by
    funext p
    cases p with
    | zero => exact (add_zero 0).symm
    | succ p => exact LinearMap.add_comp _ _ _
  map_smul' c φ := by
    funext p
    cases p with
    | zero => exact (smul_zero c).symm
    | succ p => exact LinearMap.smul_comp _ _ _

/-- The bimodule maps from `Λ^j V ⊗ R ⊗_{R^S} R` to the term of `M` in homological degree `b`, of
internal degree `a`: they commute with the actions of the variables on both sides, and they send the
elements of `Λ^j V`, whose degree is `2 j`, to elements of degree `a + 2 j`. There is none but zero
unless `j` is a natural number. -/
def cochain (a j b : ℤ) : Submodule k (Cochains M) where
  carrier := {φ | ∀ p : ℕ, (∀ i t, φ p ((.tmul (.X i) 1 : MellitRing k n) • t) = M.xl i (φ p t) ∧
      φ p ((.tmul 1 (.X i) : MellitRing k n) • t) = M.xr i (φ p t)) ∧
    (∀ ω, φ p (1 ⊗ₜ (1 ⊗ₜ ω)) ∈ M.piece (a + 2 * j) b) ∧ ((p : ℤ) ≠ j → φ p = 0)}
  add_mem' hφ hψ p := by
    refine ⟨fun i t => ⟨?_, ?_⟩, fun ω => add_mem ((hφ p).2.1 ω) ((hψ p).2.1 ω), fun hp => ?_⟩
    · exact (congrArg₂ (· + ·) ((hφ p).1 i t).1 ((hψ p).1 i t).1).trans (map_add _ _ _).symm
    · exact (congrArg₂ (· + ·) ((hφ p).1 i t).2 ((hψ p).1 i t).2).trans (map_add _ _ _).symm
    · rw [Pi.add_apply, (hφ p).2.2 hp, (hψ p).2.2 hp, add_zero]
  zero_mem' p := ⟨fun i t => ⟨(map_zero _).symm, (map_zero _).symm⟩, fun ω => zero_mem _,
    fun _ => rfl⟩
  smul_mem' c φ hφ p := by
    refine ⟨fun i t => ⟨?_, ?_⟩, fun ω => Submodule.smul_mem _ c ((hφ p).2.1 ω), fun hp => ?_⟩
    · exact (congrArg (c • ·) ((hφ p).1 i t).1).trans (map_smul _ _ _).symm
    · exact (congrArg (c • ·) ((hφ p).1 i t).2).trans (map_smul _ _ _).symm
    · rw [Pi.smul_apply, (hφ p).2.2 hp, smul_zero]

/-- The bimodule maps whose composition with the differential is zero. -/
def cocycle (a j b : ℤ) : Submodule k (Cochains M) :=
  cochain M a j b ⊓ LinearMap.ker (cochainsD M)

/-- The compositions of the bimodule maps from `Λ^(j - 1) V ⊗ R ⊗_{R^S} R` with the differential. -/
def coboundary (a j b : ℤ) : Submodule k (Cochains M) :=
  (cochain M a (j - 1) b).map (cochainsD M)

set_option backward.inferInstanceAs.wrap false in
/-- The part of internal degree `a` of the Hochschild cohomology of degree `j` of the term of `M` in
homological degree `b`: the `j`-th cohomology of the bimodule maps from the complex with terms
`Λ^p V ⊗ R ⊗_{R^S} R` to this term. -/
def hochschildCohomology (a j b : ℤ) : Type :=
  ↥(cocycle M a j b) ⧸ (coboundary M a j b).submoduleOf (cocycle M a j b)
deriving AddCommGroup, Module k

/-- Composition with the differential of `M`. -/
def compD : Cochains M →ₗ[k] Cochains M :=
  LinearMap.pi fun p => LinearMap.compRight k M.d ∘ₗ LinearMap.proj p

/-- Composition with the differential of `M` commutes with composition with the differential of the
complex with terms `Λ^p V ⊗ R ⊗_{R^S} R`. -/
theorem compD_cochainsD (φ : Cochains M) : compD M (cochainsD M φ) = cochainsD M (compD M φ) := by
  funext p
  cases p with
  | zero => exact LinearMap.comp_zero _
  | succ p => rfl

/-- Composition with the differential of `M` raises the homological degree by one. -/
theorem compD_mem_cochain {a j b b' : ℤ} (h : b + 1 = b') {φ : Cochains M}
    (hφ : φ ∈ cochain M a j b) : compD M φ ∈ cochain M a j b' := by
  subst h
  refine fun p => ⟨fun i t => ⟨?_, ?_⟩, fun ω => M.d_mem _ _ _ ((hφ p).2.1 ω), fun hp => ?_⟩
  · exact (congrArg M.d ((hφ p).1 i t).1).trans (M.d_xl_apply i _)
  · exact (congrArg M.d ((hφ p).1 i t).2).trans (M.d_xr_apply i _)
  · change M.d ∘ₗ φ p = 0
    rw [(hφ p).2.2 hp, LinearMap.comp_zero]

/-- The map induced on the Hochschild cohomology by the differential of `M`, from homological
degree `b` to homological degree `b' = b + 1`. -/
def hochschildMap (a j b b' : ℤ) (h : b + 1 = b') :
    hochschildCohomology M a j b →ₗ[k] hochschildCohomology M a j b' :=
  Submodule.mapQ _ _
    ((compD M).restrict (p := cocycle M a j b) (q := cocycle M a j b') fun φ hφ =>
      ⟨compD_mem_cochain M h hφ.1, LinearMap.mem_ker.2 ((compD_cochainsD M φ).symm.trans (by
        rw [LinearMap.mem_ker.1 hφ.2, map_zero]))⟩)
    (by
      rintro ⟨_, _⟩ ⟨ψ, hψ, rfl⟩
      exact ⟨compD M ψ, compD_mem_cochain M h hψ, (compD_cochainsD M ψ).symm⟩)

/-- The induced maps compose to zero. -/
theorem hochschildMap_comp (a j b b' b'' : ℤ) (h : b + 1 = b') (h' : b' + 1 = b'') :
    hochschildMap M a j b' b'' h' ∘ₗ hochschildMap M a j b b' h = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun p => ?_) :
    (compD M).restrict _ ((compD M).restrict _ φ) = 0)).trans rfl
  exact LinearMap.ext fun t => M.d_d_apply _

end Supplements.Mellit

namespace Soergel

open Supplements

variable {k : Type} [CommRing k] {n : ℕ}

open DirectSum in
/-- For a fixed Hochschild degree `j`, the Hochschild cohomology of the terms of `M` as a complex
of bigraded `k`-modules, recorded as a complex of graded bimodules over the polynomial ring in no
variables: the direct sum over the internal degree `a` and the homological degree `b`, with the
maps that the differential of `M` induces. -/
def BimoduleComplex.mellitComplex (M : BimoduleComplex k n) (j : ℤ) : BimoduleComplex k 0 where
  carrier := ⨁ p : ℤ × ℤ, Mellit.hochschildCohomology M p.1 j p.2
  xl := Fin.elim0
  xr := Fin.elim0
  xl_comm i := i.elim0
  xr_comm i := i.elim0
  xl_xr_comm i := i.elim0
  piece a b := LinearMap.range
    (DirectSum.lof k (ℤ × ℤ) (fun p => Mellit.hochschildCohomology M p.1 j p.2) (a, b))
  isInternal := Internal.isInternal_range_lof _
  xl_mem i := i.elim0
  xr_mem i := i.elim0
  d := DirectSum.toModule k (ℤ × ℤ) _ fun p =>
    DirectSum.lof k (ℤ × ℤ) (fun p => Mellit.hochschildCohomology M p.1 j p.2) (p.1, p.2 + 1) ∘ₗ
      Mellit.hochschildMap M p.1 j p.2 (p.2 + 1) rfl
  d_xl i := i.elim0
  d_xr i := i.elim0
  d_mem := by
    rintro a b _ ⟨x, rfl⟩
    rw [DirectSum.toModule_lof]
    exact LinearMap.mem_range_self _ _
  d_comp_d := by
    refine DirectSum.linearMap_ext k fun p => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, DirectSum.toModule_lof, LinearMap.zero_apply]
    rw [← LinearMap.comp_apply (Mellit.hochschildMap M p.1 j (p.2 + 1) (p.2 + 1 + 1) rfl),
      Mellit.hochschildMap_comp, LinearMap.zero_apply, map_zero]

/-- The triply graded homology, in Mellit's normalisation, of a complex `M` of graded bimodules
over `R = k[x_1, …, x_n]`, in internal degree `a`, Hochschild degree `j` and homological degree
`b`. On every term of the complex take the Hochschild cohomology of degree `j`; then take the
homology, kernel modulo image, of the maps that the differential of `M` induces on these groups. For
each `j` they make up a complex of bigraded `k`-modules, that is, of graded bimodules over the
polynomial ring in no variables, whose triply graded homology in Hochschild degree zero is this
homology.

The Hochschild cohomology is computed as on page 2 of the source: it is the cohomology of the
bimodule maps from the complex of free modules `Λ^p V ⊗ R ⊗_{R^S} R`, where `R^S` is the ring of
symmetric polynomials, `V = ⊕ k e_i / ∑ e_i` and `e_i` goes to `x_i - x'_i`. So it has the values of
the source: on page 2 `HH(R_n) = (1 - a) ^ (n - 1) R_n`, by the same computation
(`RefinedNotions.MellitHomologyTests.exists_linearEquiv_hochschildCohomology_regular`), and on page 3
`HHH(T_1) = 1 / (1 - t)` for the braid `σ_1` on two strands
(`Soergel.MellitHomologyTests.finrank_mellitHHH_rouquierHM_crossing`). With rational coefficients,
the homology of a complex of modules over `R ⊗_{R^S} R` is its triply graded homology over the ring
of the differences `x_i - x_{i+1}`, which is the ring of Khovanov's construction, recalled by the
source (`Soergel.MellitHomologyTests.nonempty_linearEquiv_mellitHHH_differences`).

The source also calls the complex a resolution of `R`, and the Hochschild cohomology an `Ext` of `R`
over `R ⊗_{R^S} R`. For `n ≥ 2` the complex is no resolution, and this `Ext` does not have the
values of the source: `Ext¹` of `R_n` by `R_n` is zero, where page 2 has `n - 1` copies of `R_n`
(`RefinedNotions.MellitHomologyTests.hochschildCohomology_regular_ne_literal_ext`). With
`k[x_1 + … + x_n]` in place of `R^S` the complex is a resolution of `R`, and the complex of the
source is the tensor product of this resolution with `R ⊗_{R^S} R`. So the Hochschild cohomology is
an `Ext` of `R`, over the tensor product of `R` with itself over `k[x_1 + … + x_n]`.

The three integers are the exponents of `Q`, `A` and `T` (internal, Hochschild and homological
degree; the differential of `M` raises the last by one), and the variables of the source are
`t = Q²`, `-a = A Q⁻²` and `q = T² Q⁻²`. The source's coefficients are rational, and its complexes
are bounded, with terms that are modules over `R ⊗_{R^S} R`, free on either side; none of this is
needed to make the definition. The bimodule maps from `Λ^p V ⊗ R ⊗_{R^S} R` only see the elements
on which the symmetric polynomials act in the same way from both sides.

See more: mellit-homology-of-torus-knots p.2
See more: mellit-homology-of-torus-knots p.1
Convention: HH is computed as on p.2: bimodule maps from Λ^•V⊗R⊗_{R^S}R. The page calls this complex a resolution and HH an Ext over R⊗_{R^S}R; for n≥2 it is none, and Ext has not its HH(R_n) (n=2: Ext¹=0, proved). Outside Bim_n: value on the part where R^S acts alike on both sides. t=Q², −a=AQ⁻², q=T²Q⁻². -/
def mellitHHH (M : BimoduleComplex k n) (a j b : ℤ) : Type :=
  HHH (M.mellitComplex j) a 0 b
deriving AddCommGroup, Module k

end Soergel
