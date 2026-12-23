import Canon.RingTheory.HopfAlgebra.Nichols.CartanType
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Matrix.Cartan

noncomputable section

namespace BraidedVectorSpace.TypeAData

variable {k : Type*} [Field k] {n : ℕ}

/-- A realization of `V_n` over the group `Γ`: central `gᵢ ∈ Γ` and characters `χᵢ ∈ Γ̂` with
`qᵢⱼ = χⱼ(gᵢ)`; e.g. `Γ = (ℤ/P)^n` with `gᵢ` its canonical basis.
See more: andruskiewitsch-schneider-pointed-hopf, Remark 6.1.
Catalogue: rt-con-realization-v-n-yetter-drinfeld-module. -/
structure Realization (d : TypeAData k n) (Γ : Type*) [Group Γ] where
  /-- The group elements `gᵢ`. -/ g : Fin n → Γ
  /-- The characters `χᵢ`. -/ χ : Fin n → Γ →* kˣ
  /-- The `gᵢ` are central. -/ central : ∀ i, g i ∈ Subgroup.center Γ
  /-- `qᵢⱼ = χⱼ(gᵢ)`. -/ scalar_eq : ∀ i j, d.scalar i j = χ j (g i)

/-- The braiding matrix `(qᵢⱼ)` of `V_n`, with entries in `k`.
See more: andruskiewitsch-schneider-pointed-hopf, eqs. (6.7)-(6.8).
Catalogue: rt-con-pbw-root-vectors-nichols-algebra-type-n. -/
def braidingMatrix (d : TypeAData k n) : Matrix (Fin n) (Fin n) k :=
  Matrix.of fun i j => (d.scalar i j : k)

/-- The positive roots of `A_n`: pairs `i < j` in `Fin (n + 1)`, standing for `αᵢ + ⋯ + α_{j-1}`.
See more: andruskiewitsch-schneider-pointed-hopf, eqs. (6.7)-(6.8).
Catalogue: rt-con-pbw-root-vectors-nichols-algebra-type-n. -/
abbrev PositiveRoot (n : ℕ) := {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2}

namespace PositiveRoot

/-- The letters `i ≤ ℓ < j` of `(i, j)`; `B^{i,j}_{p,r}`, `g_{i,j}`, `χ_{i,j}` are products on them.
See more: andruskiewitsch-schneider-pointed-hopf, §6.1, unnumbered, eq. (6.1).
Catalogue: rt-not-scalar-b-i-j-p-r. -/
def support (r : PositiveRoot n) : Finset (Fin n) :=
  Finset.univ.filter fun ℓ => r.1.1 ≤ ℓ.castSucc ∧ ℓ.castSucc < r.1.2

/-- The bracketing `(⋯((xᵢ x_{i+1}) x_{i+2}) ⋯) x_{i+ℓ}` of the letters `i, …, i + ℓ`.
See more: andruskiewitsch-schneider-pointed-hopf, eqs. (6.7)-(6.8).
Catalogue: rt-con-pbw-root-vectors-nichols-algebra-type-n. -/
def wordAux (i : ℕ) : (ℓ : ℕ) → i + ℓ < n → FreeMagma (Fin n)
  | 0, h => .of ⟨i, by omega⟩
  | ℓ + 1, h => wordAux i ℓ (by omega) * .of ⟨i + ℓ + 1, by omega⟩

/-- The bracketing of `e_{i,j}`: `xᵢ` if `j = i + 1` (6.7), `[e_{i,j-1}, x_{j-1}]` else (6.8).
See more: andruskiewitsch-schneider-pointed-hopf, eqs. (6.7)-(6.8).
Catalogue: rt-con-pbw-root-vectors-nichols-algebra-type-n. -/
def word (r : PositiveRoot n) : FreeMagma (Fin n) :=
  wordAux r.1.1 (r.1.2 - r.1.1 - 1)
    (by have h : (r.1.1 : ℕ) < r.1.2 := r.2; have := r.1.2.isLt; omega)

/-- The positive roots in the source's lexicographic order `(1,2), (1,3), …, (2,3), …, (n,n+1)`.
See more: andruskiewitsch-schneider-pointed-hopf, p. 60, unnumbered (prose before Theorem 6.21).
Catalogue: rt-con-pbw-monomials-e-b-indexed-multi-exponents. -/
def lexList (n : ℕ) : List (PositiveRoot n) :=
  (List.finRange (n + 1)).flatMap fun i =>
    (List.finRange (n + 1)).filterMap fun j => if h : i < j then some ⟨(i, j), h⟩ else none

end PositiveRoot

/-- The root vector `e_{i,j}` in an algebra with images `xᵢ` of the basis of `V_n`: `e_{i,i+1} = xᵢ`
(6.7), `e_{i,j} = [e_{i,j-1}, e_{j-1,j}]_c` (6.8), `[u, w]_c = uw − χ(deg u, deg w) wu` for `(qᵢⱼ)`.
See more: andruskiewitsch-schneider-pointed-hopf, eqs. (6.7)-(6.8).
Catalogue: rt-con-pbw-root-vectors-nichols-algebra-type-n. -/
def rootVector {A : Type*} [Ring A] [Algebra k A] (d : TypeAData k n) (x : Fin n → A)
    (r : PositiveRoot n) : A :=
  r.word.braidedBracket d.braidingMatrix x

/-- `B^{i,j}_{p,r} = ∏ q_{ℓ,h}` over `i ≤ ℓ < j`, `p ≤ h < r`: the braiding scalar of `e_{i,j}`
past `e_{p,r}`, `c(e_{i,j} ⊗ e_{p,r}) = B^{i,j}_{p,r} e_{p,r} ⊗ e_{i,j}`.
See more: andruskiewitsch-schneider-pointed-hopf, §6.1, unnumbered, eq. (6.1).
Catalogue: rt-not-scalar-b-i-j-p-r. -/
def rootScalar (d : TypeAData k n) (r s : PositiveRoot n) : kˣ :=
  ∏ ℓ ∈ r.support, ∏ h ∈ s.support, d.scalar ℓ h

namespace Realization

variable {d : TypeAData k n} {Γ : Type*} [Group Γ] (R : d.Realization Γ)

/-- `V_n` in `_Γ^Γ YD` (6.6): the Yetter–Drinfeld module over `k[Γ]` with `xᵢ = single i 1` in
`V_{gᵢ}^{χᵢ}`: `γ·xᵢ = χᵢ(γ)xᵢ`, `δ(xᵢ) = gᵢ ⊗ xᵢ` (Yetter–Drinfeld as the `gᵢ` are central).
See more: andruskiewitsch-schneider-pointed-hopf, Remark 6.1.
Catalogue: rt-con-realization-v-n-yetter-drinfeld-module. -/
def yetterDrinfeldModule : YetterDrinfeldModule k (MonoidAlgebra k Γ) (Fin n →₀ k) where
  coact := Finsupp.lsum k fun i =>
    TensorProduct.mk k _ _ (MonoidAlgebra.single (R.g i) 1) ∘ₗ Finsupp.lsingle i
  coassoc := by
    ext i
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Finsupp.coe_lsum, Function.comp_apply,
      Finsupp.lsingle_apply, Finsupp.single_zero, TensorProduct.mk_apply, TensorProduct.tmul_zero,
      Finsupp.sum_single_index, LinearMap.rTensor_tmul, MonoidAlgebra.isGroupLikeElem_single_one,
      IsGroupLikeElem.comul_eq_tmul_self, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul]
  counit_coact := by
    ext i
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Finsupp.coe_lsum, Function.comp_apply,
      Finsupp.lsingle_apply, Finsupp.single_zero, TensorProduct.mk_apply, TensorProduct.tmul_zero,
      Finsupp.sum_single_index, LinearMap.rTensor_tmul, MonoidAlgebra.isGroupLikeElem_single_one,
      IsGroupLikeElem.counit_eq_one, TensorProduct.lid_tmul, one_smul, LinearMap.id_comp]
  act := MonoidAlgebra.lift k (Module.End k (Fin n →₀ k)) Γ
    { toFun := fun γ => Finsupp.lsum k fun i => (R.χ i γ : k) • Finsupp.lsingle i
      map_one' := by
        ext i
        simp only [map_one, Units.val_one, one_smul, Finsupp.lsum_comp_lsingle,
          Finsupp.lsingle_apply, LinearMap.coe_comp, Function.comp_apply, Module.End.one_apply]
      map_mul' := fun γ δ => by
        ext i
        simp only [map_mul, Units.val_mul, Finsupp.lsum_comp_lsingle, LinearMap.smul_apply,
          Finsupp.lsingle_apply, Finsupp.smul_single, smul_eq_mul, mul_comm, one_mul,
          LinearMap.coe_comp, Function.comp_apply, Module.End.mul_apply, Finsupp.coe_lsum,
          LinearMap.coe_smul, Pi.smul_apply, Finsupp.single_zero, smul_zero,
          Finsupp.sum_single_index] }
  coact_act := by
    have hc : ∀ (γ : Γ) i, γ * R.g i * γ⁻¹ = R.g i := fun γ i => by
      rw [Subgroup.mem_center_iff.mp (R.central i) γ, mul_inv_cancel_right]
    ext
    simp only [LinearMap.coe_comp, Function.comp_apply, MonoidAlgebra.lsingle_apply,
      TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.restrictScalars_self,
      Finsupp.lsingle_apply, TensorProduct.curry_apply, Finsupp.coe_lsum, TensorProduct.lift.tmul,
      AlgHom.toLinearMap_apply, MonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
      one_smul, LinearMap.coe_smul, Pi.smul_apply, Finsupp.single_zero, smul_zero,
      Finsupp.sum_single_index, Finsupp.smul_single, smul_eq_mul, mul_one, TensorProduct.mk_apply,
      TensorProduct.tmul_zero, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      MonoidAlgebra.isGroupLikeElem_single_one, IsGroupLikeElem.comul_eq_tmul_self,
      LinearMap.lTensor_tmul, TensorProduct.tensorTensorTensorComm_tmul, LinearMap.mul'_apply,
      MonoidAlgebra.single_mul_single, LinearMap.rTensor_tmul, TensorProduct.comm_tmul,
      TensorProduct.assoc_tmul, MonoidAlgebra.antipode_single, CommSemiring.antipode_eq_id,
      LinearMap.id_coe, id_eq, TensorProduct.assoc_symm_tmul, hc]

/-- `g_{i,j} = ∏ g_ℓ`, `i ≤ ℓ < j` (central, so commuting): `e_{i,j}` has degree `g_{i,j}` (6.10).
See more: andruskiewitsch-schneider-pointed-hopf, Remark 6.2, eq. (6.10).
Catalogue: rt-con-yetter-drinfeld-grading-root-vectors-e-i-j. -/
def rootGroupElement (r : PositiveRoot n) : Γ := (r.support.toList.map R.g).prod

/-- `χ_{i,j} = ∏ χ_ℓ` over `i ≤ ℓ < j`: `Γ` acts on `e_{i,j}` by `χ_{i,j}` (6.10).
See more: andruskiewitsch-schneider-pointed-hopf, Remark 6.2, eq. (6.10).
Catalogue: rt-con-yetter-drinfeld-grading-root-vectors-e-i-j. -/
def rootCharacter (r : PositiveRoot n) : Γ →* kˣ := ∏ ℓ ∈ r.support, R.χ ℓ

end Realization

/-- See more: andruskiewitsch-schneider-pointed-hopf, p. 54, unnumbered (between (6.31) and (6.32)).
Catalogue: rt-def-algebra-b-presented-quantum-serre-relations. -/
abbrev SerreAlgebra (d : TypeAData k n) :=
  QuantumSerreAlgebra d.braidingMatrix (CartanMatrix.A n) (Finsupp.basisSingleOne (R := k))

/-- The generators `xᵢ ∈ B̂(V)`: the images of the basis `xᵢ = single i 1` of `V_n` in
`T(V_n)/(6.12)–(6.14)`.
See more: andruskiewitsch-schneider-pointed-hopf, p. 54, unnumbered (between (6.31) and (6.32)).
Catalogue: rt-def-algebra-b-presented-quantum-serre-relations. -/
def serreGen (d : TypeAData k n) (i : Fin n) : d.SerreAlgebra :=
  RingQuot.mkAlgHom k _ (TensorAlgebra.ι k (Finsupp.single i 1))

/-- The PBW monomial `e^a = e_{1,2}^{a_{1,2}} e_{1,3}^{a_{1,3}} ⋯ e_{n,n+1}^{a_{n,n+1}}`, factors in
the lexicographic order of `(i, j)`, for `a ∈ ℕ^{Φ⁺}`, in a `k`-algebra with elements `xᵢ`.
See more: andruskiewitsch-schneider-pointed-hopf, p. 60, unnumbered (prose before Theorem 6.21).
Catalogue: rt-con-pbw-monomials-e-b-indexed-multi-exponents. -/
def pbwMonomial {A : Type*} [Ring A] [Algebra k A] (d : TypeAData k n) (x : Fin n → A)
    (a : PositiveRoot n → ℕ) : A :=
  ((PositiveRoot.lexList n).map fun r => d.rootVector x r ^ a r).prod

/-- The `e_{i,j}` (in lexicographic order) form a PBW-basis of `R` generated by `xᵢ`: the
monomials `e^a` with `0 ≤ a_{i,j} < N` form a `k`-basis of `R`.
See more: andruskiewitsch-schneider-pointed-hopf, p. 52, unnumbered (prose, before Theorem 6.13).
Catalogue: rt-def-poincar-birkhoff-witt-basis. -/
def IsPBWBasis {A : Type*} [Ring A] [Algebra k A] (d : TypeAData k n) (x : Fin n → A) : Prop :=
  LinearIndependent k (fun a : PositiveRoot n → Fin d.order => d.pbwMonomial x fun r => a r) ∧
    ⊤ ≤ Submodule.span k
      (Set.range fun a : PositiveRoot n → Fin d.order => d.pbwMonomial x fun r => a r)

end BraidedVectorSpace.TypeAData

/-- A `kΓ`-module algebra `R` (`Γ` abelian, acting `k`-linearly by ring automorphisms) with
`Nᵢ > 1`, `yᵢ ∈ R`, `hᵢ ∈ Γ`, `ηᵢ ∈ Γ̂` (`i < P`) such that `g·yᵢ = ηᵢ(g)yᵢ` (6.45),
`yᵢ y_j^{N_j} = η_j(hᵢ)^{N_j} y_j^{N_j} yᵢ` (6.46), and the `y^a = y₁^{a₁} ⋯ y_P^{a_P}`,
`a ∈ ℕ^P`, form a `k`-basis of `R` (6.47).
See more: andruskiewitsch-schneider-pointed-hopf, §6.3, unnumbered (conditions (6.45)-(6.47)).
Catalogue: rt-con-abstract-module-algebra-pbw-type-monomial-basis. -/
structure PBWModuleAlgebra (k Γ R : Type*) [Field k] [CommGroup Γ] [Ring R] [Algebra k R]
    [MulSemiringAction Γ R] [SMulCommClass Γ k R] where
  /-- The number `P` of root vectors. -/ P : ℕ
  /-- The exponents `Nᵢ`. -/ N : Fin P → ℕ
  one_lt : ∀ i, 1 < N i
  /-- The root vectors `yᵢ`. -/ y : Fin P → R
  /-- The group elements `hᵢ`. -/ h : Fin P → Γ
  /-- The characters `ηᵢ`. -/ η : Fin P → Γ →* kˣ
  smul_y : ∀ g i, g • y i = (η i g : k) • y i
  y_mul_pow : ∀ i j, y i * y j ^ N j = ((η j (h i) ^ N j : kˣ) : k) • (y j ^ N j * y i)
  linearIndependent : LinearIndependent k fun a : Fin P → ℕ => (List.ofFn fun i => y i ^ a i).prod
  span_eq :
    ⊤ ≤ Submodule.span k (Set.range fun a : Fin P → ℕ => (List.ofFn fun i => y i ^ a i).prod)

namespace PBWModuleAlgebra

variable {k Γ R : Type*} [Field k] [CommGroup Γ] [Ring R] [Algebra k R] [MulSemiringAction Γ R]
  [SMulCommClass Γ k R] (A : PBWModuleAlgebra k Γ R)

/-- `y^l y^{a^N}` for `l ∈ L` (`0 ≤ lᵢ < Nᵢ`) and `a ∈ ℕ^P`, `a^N = (aᵢNᵢ)`; these form a basis.
See more: andruskiewitsch-schneider-pointed-hopf, §6.3, unnumbered (conditions (6.45)-(6.47)).
Catalogue: rt-con-abstract-module-algebra-pbw-type-monomial-basis. -/
def splitMonomial (p : (∀ i, Fin (A.N i)) × (Fin A.P → ℕ)) : R :=
  (List.ofFn fun i => A.y i ^ (p.1 i : ℕ)).prod * (List.ofFn fun i => A.y i ^ (p.2 i * A.N i)).prod

/-- The right `kΓ`-linear `φ : R#kΓ → M`, `M` free on `m(l)`, `l ∈ L`, with
`φ(y^l y^{a^N} # v) = m(l) u^a v`, `u^a = ∏ uᵢ^{aᵢ}`; it is defined on the basis `y^l y^{a^N}`,
whose basis property (`hli`, `hsp`) the source derives from (6.45)-(6.47).
See more: andruskiewitsch-schneider-pointed-hopf, §6.3, unnumbered (just before Lemma 6.23).
Catalogue: rt-con-detecting-map-r-k-m-pbw-basis-quotient. -/
def detectingMap (u : Fin A.P → MonoidAlgebra k Γ) (hli : LinearIndependent k A.splitMonomial)
    (hsp : ⊤ ≤ Submodule.span k (Set.range A.splitMonomial)) :
    SkewMonoidAlgebra R Γ →ₗ[k] ((∀ i, Fin (A.N i)) →₀ MonoidAlgebra k Γ) :=
  Finsupp.lsum k (fun g => Finsupp.mapRange.linearMap
      (LinearMap.mulRight k (MonoidAlgebra.single g (1 : k))) ∘ₗ
    (Module.Basis.mk hli hsp).constr k fun p => Finsupp.single p.1 (∏ i, u i ^ p.2 i)) ∘ₗ
  (SkewMonoidAlgebra.coeffLinearEquiv (S := k)).toLinearMap

end PBWModuleAlgebra
