import Canon.RepresentationTheory.Smooth.HeckeAlgebra
import Canon.NumberTheory.Automorphic.LocallySymmetric
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

open NumberField IsDedekindDomain CategoryTheory Polynomial TensorProduct
open scoped RestrictedProduct Matrix

noncomputable section

namespace RestrictedProduct

variable {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))

/-- The product `Π_v K_v` of the subgroups `K_v`, a subgroup of `Π'_v (G_v, K_v)`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 81, prose.
Catalogue: nt-def-spherical-hecke-algebra-4. -/
def productSubgroup : Subgroup (Πʳ i, [G i, K i]) where
  carrier := {x | ∀ i, x i ∈ K i}
  one_mem' i := (K i).one_mem
  mul_mem' hx hy i := (K i).mul_mem (hx i) (hy i)
  inv_mem' hx i := (K i).inv_mem (hx i)

/-- The restricted tensor product `⊗'_v Ω[G_v//K_v]`, realised as `Ω[Π'_v (G_v, K_v)//Π_v K_v]`:
`Π_v K_v`-bi-invariant `f ∈ C_c^∞(Π'_v (G_v, K_v), Ω)`, product `sphericalConvolution`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 81, prose.
Catalogue: nt-def-spherical-hecke-algebra-4. -/
def heckeAlgebra [∀ i, TopologicalSpace (G i)] (Ω : Type*) [CommRing Ω] :
    Submodule Ω (Πʳ i, [G i, K i] → Ω) :=
  (productSubgroup G K).sphericalHeckeAlgebra Ω

end RestrictedProduct

namespace NumberField

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

/-- `GL_n(𝒪_{F_v}) ⊆ GL_n(F_v)`: the image of `GL_n` of the valuation ring of the completion.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 101, prose (§V.4).
Catalogue: nt-def-hecke-algebra-16. -/
def glIntegral (v : HeightOneSpectrum (𝓞 F)) : Subgroup (GL (Fin n) (v.adicCompletion F)) :=
  (Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype).range

/-- The abstract Hecke algebra away from `S` for `GL_n/F`, `T_{F,S} = ⊗'_{v ∉ S} T_v` with
`T_v = Ω[GL_n(F_v)//GL_n(𝒪_{F_v})]` (the source takes `Ω = ℤ_p`), over the finite places `v ∉ S`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 101, prose (§V.4).
Catalogue: nt-def-hecke-algebra-16. -/
def glHeckeAlgebraAway (S : Finset (HeightOneSpectrum (𝓞 F))) (Ω : Type*) [CommRing Ω] :
    Submodule Ω
      (Πʳ (v : {v // v ∉ S}), [GL (Fin n) (v.1.adicCompletion F), glIntegral F n v.1] → Ω) :=
  RestrictedProduct.heckeAlgebra (fun v : {v // v ∉ S} => GL (Fin n) (v.1.adicCompletion F))
    (fun v => glIntegral F n v.1) Ω

end NumberField

namespace AlgebraicGroup

variable {K : Type} [Field K] [NumberField K] (G₀ : CommAlgCat.{0} K ⥤ GrpCat.{0})
  [(G₀ ⋙ forget GrpCat).IsCorepresentable]

/-- The topology of `G₀(K_v)`: `G₀(K_v) = Hom_K(K[G₀], K_v) ⊆ K_v^{K[G₀]}`, product topology.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 81, prose.
Catalogue: nt-def-spherical-hecke-algebra-4. -/
@[instance_reducible]
def localTopology (v : HeightOneSpectrum (𝓞 K)) :
    TopologicalSpace (G₀.obj (.of K (v.adicCompletion K))) :=
  .induced (fun g (a : (G₀ ⋙ forget GrpCat).coreprX) => (show v.adicCompletion K from
    ((G₀ ⋙ forget GrpCat).corepresentableBy.homEquiv.symm g).hom a)) inferInstance

attribute [local instance] localTopology

/-- The unramified Hecke algebra `T_{K^{S+}} = ⊗'_{v ∉ S+} T_v` of `G₀/K`, `v` finite, with
`T_v = Ω[G₀(K_v)//K_v]` (`K_v` hyperspecial and `Ω = ℤ_p` in the source).
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 81, prose.
Catalogue: nt-def-spherical-hecke-algebra-4. -/
def unramifiedHeckeAlgebra (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Kv : ∀ v : {v // v ∉ S}, Subgroup (G₀.obj (.of K (v.1.adicCompletion K))))
    (Ω : Type*) [CommRing Ω] :
    Submodule Ω (Πʳ v, [G₀.obj (.of K (v.1.adicCompletion K)), Kv v] → Ω) :=
  RestrictedProduct.heckeAlgebra _ Kv Ω

end AlgebraicGroup

/-- The unnormalised Satake transform for `P = MN`: restriction to `P`, then integration along the
unipotent fibres, `(Sf)(m) = ∫_N f(mn) dn = Σ_{n ∈ N/(K ∩ N)} f(mn)` (`vol(K ∩ N) = 1`).
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 86, prose.
Catalogue: nt-con-satake-transform. -/
def Subgroup.satakeTransform {G : Type*} [Group G] (K M N : Subgroup G)
    {Ω : Type*} [CommRing Ω] (f : G → Ω) (m : M) : Ω :=
  ∑ᶠ n : N ⧸ K.subgroupOf N, f (m * (n.out : G))

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- `P_v(X) = Σ_{i=0}^n (-1)^i q_v^{i(n+1)/2} T_{i,v} X^i`, `s = q_v^{1/2}`,
`T_{i,v} = e_i(x_1, …, x_n)`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 89, prose.
Catalogue: nt-def-local-hecke-polynomials-p-v-p-v-dual-and-the-combined-polyno. -/
def localHecke (s : Rˣ) (x : Multiset Rˣ) : R[X] :=
  ∑ i ∈ Finset.range (Multiset.card x + 1),
    C ((-1) ^ i * (s : R) ^ (i * (Multiset.card x + 1)) * (x.map (↑)).esymm i) * X ^ i

/-- `P_v^∨(X) = Σ_{i=0}^n (-1)^i q_v^{-i(n+1)/2} (T_{n-i,v}/T_{n,v}) X^i`, `T_{n,v} = x_1 ⋯ x_n`:
constant term `1`, zeroes the inverses of those of `P_v`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 89, prose.
Catalogue: nt-def-local-hecke-polynomials-p-v-p-v-dual-and-the-combined-polyno. -/
def localHeckeDual (s : Rˣ) (x : Multiset Rˣ) : R[X] :=
  ∑ i ∈ Finset.range (Multiset.card x + 1),
    C ((-1) ^ i * ((s⁻¹ : Rˣ) : R) ^ (i * (Multiset.card x + 1)) *
      ((x.map (↑)).esymm (Multiset.card x - i) * ((x.prod⁻¹ : Rˣ) : R))) * X ^ i

/-- The combined polynomial for `F` totally real, `P̃_v(X) = (1 - X) P_v(X) P_v^∨(X)`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 89, prose.
Catalogue: nt-def-local-hecke-polynomials-p-v-p-v-dual-and-the-combined-polyno. -/
def combinedHeckeReal (s : Rˣ) (x : Multiset Rˣ) : R[X] :=
  (1 - X) * localHecke s x * localHeckeDual s x

/-- For `F` CM, `P̃_v(X) = P_v(X) P_{v^c}^∨(q_v X)`, `q_v = s²`, `x`/`xc` the parameters at
`v`/`v^c`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 89, prose.
Catalogue: nt-def-local-hecke-polynomials-p-v-p-v-dual-and-the-combined-polyno. -/
def combinedHeckeCM (s : Rˣ) (x xc : Multiset Rˣ) : R[X] :=
  localHecke s x * (localHeckeDual s xc).comp (C ((s : R) ^ 2) * X)

end Polynomial

namespace NumberField

variable (F : Type) [Field F] [NumberField F]

open Classical in
/-- The conjugation `c` of `F/F⁺`, `F⁺` the maximal totally real subfield: complex conjugation if
`F` is CM, the identity otherwise (for `F` totally real, `F⁺ = F`).
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 79, prose
(standing setup of §V.1).
Catalogue: nt-con-standing-group-theoretic-setup-for-galois-representations-at. -/
def conjPlus : F ≃ₐ[maximalRealSubfield F] F :=
  if h : IsCMField F then haveI := h; IsCMField.complexConj F else AlgEquiv.refl

/-- `G₀(A)`, `A` an `F⁺`-algebra: `g ∈ GL_{2n}(F ⊗_{F⁺} A)`, `(c ⊗ 1)(g)ᵀ J g = J` (`Sp_{2n}` for
`F` totally real, quasi-split unitary for `F` CM); `G = Res_{F⁺/ℚ} G₀` has
`G(R) = G₀(F⁺ ⊗_ℚ R)`. The functor structure is `symplecticUnitaryGroupFunctor`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 79, prose
(standing setup of §V.1).
Catalogue: nt-con-standing-group-theoretic-setup-for-galois-representations-at. -/
def symplecticUnitaryGroup (n : ℕ) (A : Type) [CommRing A] [Algebra (maximalRealSubfield F) A] :
    Subgroup (GL (Fin n ⊕ Fin n) (F ⊗[maximalRealSubfield F] A)) where
  carrier := {g | (g.val.map (Algebra.TensorProduct.map (conjPlus F).toAlgHom
    (AlgHom.id (maximalRealSubfield F) A)).toRingHom)ᵀ * Matrix.J (Fin n) _ * g.val =
      Matrix.J (Fin n) _}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  mul_mem' {a b} ha hb := by
    set σ := (Algebra.TensorProduct.map (conjPlus F).toAlgHom
      (AlgHom.id (maximalRealSubfield F) A)).toRingHom
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.map_mul, Matrix.transpose_mul] at *
    calc _ = (b.val.map σ)ᵀ * ((a.val.map σ)ᵀ * Matrix.J (Fin n) _ * a.val) * b.val := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [ha, hb]
  inv_mem' {g} hg := by
    set σ := (Algebra.TensorProduct.map (conjPlus F).toAlgHom
      (AlgHom.id (maximalRealSubfield F) A)).toRingHom
    simp only [Set.mem_ofPred_eq] at *
    calc _ = (g⁻¹.val.map σ)ᵀ * ((g.val.map σ)ᵀ * Matrix.J (Fin n) _ * g.val) * g⁻¹.val := by
          rw [hg]
      _ = ((g.val * g⁻¹.val).map σ)ᵀ * Matrix.J (Fin n) _ * (g.val * g⁻¹.val) := by
          rw [Matrix.map_mul, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [g.mul_inv, Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one,
            Matrix.one_mul, Matrix.mul_one]

/-- `G₀` as a group functor on commutative `F⁺`-algebras: `A ↦ G₀(A)`, and an `F⁺`-algebra map
`f : A → B` acts on `GL_{2n}(F ⊗_{F⁺} A)` entrywise by `1 ⊗ f`, which commutes with `c ⊗ 1` and
fixes `J`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 79, prose
(standing setup of §V.1).
Catalogue: nt-con-standing-group-theoretic-setup-for-galois-representations-at. -/
def symplecticUnitaryGroupFunctor (n : ℕ) :
    CommAlgCat.{0} (maximalRealSubfield F) ⥤ GrpCat.{0} where
  obj A := .of (symplecticUnitaryGroup F n A)
  map {A B} f := GrpCat.ofHom <| ((Matrix.GeneralLinearGroup.map
      (Algebra.TensorProduct.map (AlgHom.id (maximalRealSubfield F) F) f.hom).toRingHom).comp
    (symplecticUnitaryGroup F n A).subtype).codRestrict _ fun g => by
    set ρ := (Algebra.TensorProduct.map (AlgHom.id (maximalRealSubfield F) F) f.hom).toRingHom
    have hσ : ((Algebra.TensorProduct.map (conjPlus F).toAlgHom
        (AlgHom.id (maximalRealSubfield F) B)).toRingHom).comp ρ =
        ρ.comp (Algebra.TensorProduct.map (conjPlus F).toAlgHom
          (AlgHom.id (maximalRealSubfield F) A)).toRingHom :=
      congrArg AlgHom.toRingHom ((Algebra.TensorProduct.map_comp (conjPlus F).toAlgHom
        (AlgHom.id (maximalRealSubfield F) F) (AlgHom.id (maximalRealSubfield F) B)
          f.hom).symm.trans (Algebra.TensorProduct.map_comp (AlgHom.id (maximalRealSubfield F) F)
            (conjPlus F).toAlgHom f.hom (AlgHom.id (maximalRealSubfield F) A)))
    have hg := g.2
    change (g.val.val.map _)ᵀ * _ * _ = _ at hg
    change ((g.val.val.map ρ).map _)ᵀ * _ * g.val.val.map ρ = _
    rw [Matrix.map_map, ← RingHom.coe_comp, hσ, RingHom.coe_comp, ← Matrix.map_map,
      ← Matrix.transpose_map, ← Matrix.map_J (Fin n) ρ, ← Matrix.map_mul, ← Matrix.map_mul, hg]
  map_id A := by
    ext g i j
    simp only [CommAlgCat.hom_id, Algebra.TensorProduct.map_id, AlgHom.toRingHom_eq_coe,
      AlgHom.id_toRingHom, Matrix.GeneralLinearGroup.map_id, MonoidHom.CompTriple.comp_eq,
      ConcreteCategory.hom_ofHom, MonoidHom.codRestrict_apply, Subgroup.subtype_apply,
      Subtype.coe_eta, GrpCat.hom_id, MonoidHom.id_apply]
  map_comp f g := by
    ext x i j
    simp only [CommAlgCat.hom_comp, AlgHom.toRingHom_eq_coe, ConcreteCategory.hom_ofHom,
      MonoidHom.codRestrict_apply, MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply,
      Matrix.GeneralLinearGroup.map_apply, RingHom.coe_coe, GrpCat.hom_comp]
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]

open Classical in
/-- The rank `h` of `H₀ = GL_h/F` (`G` is twisted endoscopic for `Res H₀`): `2n` for CM `F`, else
`2n+1`.
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 79, prose
(standing setup of §V.1).
Catalogue: nt-con-standing-group-theoretic-setup-for-galois-representations-at. -/
def endoscopicRank (n : ℕ) : ℕ := if IsCMField F then 2 * n else 2 * n + 1

/-- An L-algebraic automorphic representation of `GL_n` is regular if its infinitesimal character
is regular: at each `φ : F → ℂ` its `n` eigenvalues are pairwise distinct (off every Weyl wall).
See more: Scholze, On torsion in the cohomology of locally symmetric varieties, p. 80, footnote 1.
Catalogue: nt-def-regular-l-algebraic-automorphic-representation. -/
def GLnInfinitesimalCharacter.IsRegularLAlgebraic {F : Type} [Field F] {n : ℕ}
    (χ : GLnInfinitesimalCharacter F n) : Prop :=
  χ.IsLAlgebraic ∧ ∀ φ, (χ.weight φ).Nodup

end NumberField

end
