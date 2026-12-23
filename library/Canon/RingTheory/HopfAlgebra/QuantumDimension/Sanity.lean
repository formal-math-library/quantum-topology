import Canon.RingTheory.HopfAlgebra.QuantumDimension
import Canon.RingTheory.HopfAlgebra.Representation
import Canon.Lemmas.Hopf.Ribbon
import Canon.Lemmas.Hopf.SweedlerRMatrix
import Canon.Lemmas.Hopf.Taft
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tests for the quantum dimension

* `HopfAlgebra.quantumDim` is the quantum trace of the identity, `Tr(ρ(g) ∘ id)`; at `g = 1` it
  is the rank of the module; it is additive on direct sums, multiplicative on tensor products
  (where `g` group-like is used), and the same for isomorphic representations.
* Computed values in the group algebra `K[t, t⁻¹]` of `ℤ`, where every group element is pivotal:
  the character `t ↦ a` has quantum dimension `a` for the pivotal element `t`, while its rank is
  one; over the integers the character `t ↦ -1` has quantum dimension `-1`.
* In a ribbon Hopf algebra the element `u v⁻¹` is pivotal and the quantum dimension for it is
  `Tr(ρ(u v⁻¹))`. Sweedler's four-dimensional Hopf algebra, neither commutative nor
  cocommutative and with `S² ≠ id`, is ribbon with `u v⁻¹ = g`; its regular representation, of
  rank four, has quantum dimension `0`.
* In the Taft algebra of dimension nine, where `x g = ζ g x`, the element `g²` is pivotal and
  its inverse `g` is not: the side of the conjugation in `S²(x) = g x g⁻¹` matters. The
  character `g ↦ c` has quantum dimension `c²`.
* Over a field it is the quantum dimension `HopfAlgebra.FDRep.quantumTrace` at `𝟙` of
  finite-dimensional representations; it is `Hopf.quantumDim` at a pivotal element.
-/

namespace HopfAlgebra.QuantumDimSanity

open TensorProduct

section General

variable {K U V W : Type*} [CommRing K] [Ring U] [HopfAlgebra K U]
  [AddCommGroup V] [Module K V] [Module.Free K V] [Module.Finite K V]
  [AddCommGroup W] [Module K W] [Module.Free K W] [Module.Finite K W]
  {g : U} (hg : IsGroupLikeElem K g)
  (hS : ∀ x : U, antipode K (antipode K x) = g * x * antipode K g)

/-- The quantum dimension is the quantum trace of the identity: `dim_q = Tr(ρ(g) ∘ id)`. -/
theorem quantumDim_eq_trace_comp_id (ρ : U →ₐ[K] Module.End K V) :
    quantumDim g hg hS ρ = LinearMap.trace K V (ρ g ∘ₗ LinearMap.id) := rfl

/-- The unit is pivotal when the antipode is an involution; the quantum dimension is then the
rank of the module. -/
theorem quantumDim_one (h1 : ∀ x : U, antipode K (antipode K x) = 1 * x * antipode K (1 : U))
    (ρ : U →ₐ[K] Module.End K V) :
    quantumDim (1 : U) IsGroupLikeElem.one h1 ρ = (Module.finrank K V : K) := by
  rw [quantumDim, map_one, LinearMap.trace_one]

/-- The direct sum of two representations. -/
def prodRep (ρ : U →ₐ[K] Module.End K V) (σ : U →ₐ[K] Module.End K W) :
    U →ₐ[K] Module.End K (V × W) :=
  (LinearMap.prodMapAlgHom K V W).comp (ρ.prod σ)

/-- The quantum dimension is additive on direct sums. -/
theorem quantumDim_prodRep (ρ : U →ₐ[K] Module.End K V) (σ : U →ₐ[K] Module.End K W) :
    quantumDim g hg hS (prodRep ρ σ) = quantumDim g hg hS ρ + quantumDim g hg hS σ :=
  LinearMap.trace_prodMap' (ρ g) (σ g)

/-- The tensor product of two representations: `x` acts by `(ρ ⊗ σ)(Δ x)`. -/
noncomputable def tensorRep (ρ : U →ₐ[K] Module.End K V) (σ : U →ₐ[K] Module.End K W) :
    U →ₐ[K] Module.End K (V ⊗[K] W) :=
  (Module.endTensorEndAlgHom (R := K) (S := K) (A := K) (M := V) (N := W)).comp
    ((Algebra.TensorProduct.map ρ σ).comp (Bialgebra.comulAlgHom K U))

/-- The quantum dimension is multiplicative on tensor products; this uses that `g` is
group-like. -/
theorem quantumDim_tensorRep (ρ : U →ₐ[K] Module.End K V) (σ : U →ₐ[K] Module.End K W) :
    quantumDim g hg hS (tensorRep ρ σ) = quantumDim g hg hS ρ * quantumDim g hg hS σ := by
  have h : tensorRep ρ σ g = TensorProduct.map (ρ g) (σ g) := by
    simp only [tensorRep, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, hg.comul_eq_tmul_self,
      Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply]
    rfl
  rw [quantumDim, h, LinearMap.trace_tensorProduct']
  rfl

/-- Isomorphic representations have the same quantum dimension. -/
theorem quantumDim_congr (ρ : U →ₐ[K] Module.End K V) (σ : U →ₐ[K] Module.End K W)
    (e : V ≃ₗ[K] W) (he : ∀ x v, e (ρ x v) = σ x (e v)) :
    quantumDim g hg hS ρ = quantumDim g hg hS σ := by
  have h : σ g = e.conj (ρ g) := by
    ext w
    simp [LinearEquiv.conj_apply, he]
  rw [quantumDim, quantumDim, h, LinearMap.trace_conj']

end General

section Examples

open MonoidAlgebra

/-- In the group algebra of a commutative group the antipode is an involution, and every group
element `m` is pivotal: `S² x = m x S(m)`. -/
theorem antipode_antipode_single {K G : Type*} [CommRing K] [CommGroup G] (m : G)
    (x : MonoidAlgebra K G) :
    antipode K (antipode K x) =
      single m (1 : K) * x * antipode K (single m (1 : K)) := by
  have h : single m (1 : K) * x * antipode K (single m (1 : K)) = x := by
    rw [mul_comm (single m (1 : K)) x, mul_assoc,
      (isGroupLikeElem_single_one (R := K) (A := K) m).mul_antipode_cancel, mul_one]
  have h2 : ∀ y : MonoidAlgebra K G, antipode K (antipode K y) = y := by
    intro y
    induction y using MonoidAlgebra.induction_on with
    | of g => simp [MonoidAlgebra.of_apply, antipode_single]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | smul r a ha => rw [map_smul, map_smul, ha]
  rw [h, h2]

/-- The character of the Laurent polynomial algebra `K[t, t⁻¹]`, the group algebra of `ℤ`, on
the module `K` in which `t` acts as the unit `a`. -/
noncomputable def unitChar {K : Type*} [CommRing K] (a : Kˣ) :
    MonoidAlgebra K (Multiplicative ℤ) →ₐ[K] Module.End K K :=
  MonoidAlgebra.lift K (Module.End K K) (Multiplicative ℤ)
    ((Units.coeHom (Module.End K K)).comp
      (zpowersHom (Module.End K K)ˣ (Units.map (algebraMap K (Module.End K K)).toMonoidHom a)))

/-- A computed value: on the character of `K[t, t⁻¹]` with `t ↦ a`, of rank one, the quantum
dimension for the pivotal element `t` is `a`. -/
theorem quantumDim_unitChar {K : Type*} [CommRing K] [Nontrivial K] (a : Kˣ) :
    quantumDim (single (Multiplicative.ofAdd (1 : ℤ)) (1 : K))
      (isGroupLikeElem_single_one _) (antipode_antipode_single _) (unitChar a) = a := by
  have h : unitChar a (single (Multiplicative.ofAdd (1 : ℤ)) (1 : K)) =
      algebraMap K (Module.End K K) a := by
    simp [unitChar]
  rw [quantumDim, h, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.trace_one,
    Module.finrank_self]
  simp

/-- Over the integers, which are not a field: the character `t ↦ -1` has quantum dimension
`-1`, while its rank is `1`. -/
theorem quantumDim_unitChar_int :
    quantumDim (single (Multiplicative.ofAdd (1 : ℤ)) (1 : ℤ))
      (isGroupLikeElem_single_one _) (antipode_antipode_single _) (unitChar (-1 : ℤˣ)) = -1 := by
  rw [quantumDim_unitChar]
  rfl

end Examples

section Ribbon

variable {K U V : Type*} [CommRing K] [Ring U] [HopfAlgebra K U]
  [AddCommGroup V] [Module K V] [Module.Free K V] [Module.Finite K V]

/-- In a ribbon Hopf algebra, with universal R-matrix `R`, Drinfel'd element `u` and ribbon
element `v`, the element `g = u v⁻¹` is pivotal, and the quantum dimension for it is
`Tr(ρ(u v⁻¹))`. -/
theorem quantumDim_balancingElement {R : U ⊗[K] U} {v : U} (hv : Hopf.IsRibbonElement K R v)
    (ρ : U →ₐ[K] Module.End K V) :
    quantumDim (Hopf.balancingElement K R v) hv.isPivotalElem_balancingElement.isGroupLikeElem
        hv.isPivotalElem_balancingElement.antipode_antipode ρ =
      LinearMap.trace K V (ρ (Hopf.drinfeldElement K R * Ring.inverse v)) :=
  rfl

/-- This is the quantum dimension `Hopf.quantumDim` taken at any element of an algebra. -/
theorem quantumDim_eq_hopf_quantumDim {g : U} (hg : IsGroupLikeElem K g)
    (hS : ∀ x : U, antipode K (antipode K x) = g * x * antipode K g)
    (ρ : U →ₐ[K] Module.End K V) : quantumDim g hg hS ρ = Hopf.quantumDim ρ g :=
  rfl

end Ribbon

section Sweedler

open Hopf

variable {K : Type*} [CommRing K] {h : K}

/-- Sweedler's four-dimensional Hopf algebra over a ring in which `2` is invertible, which is
neither commutative nor cocommutative, is a ribbon Hopf algebra: `R_a` is a universal R-matrix
with ribbon element `1`. -/
theorem isRibbonElement_sweedler (hh : 2 * h = 1) (a : K) :
    IsRibbonElement K (Sweedler.rMatrix h a) 1 :=
  isRibbonElement_one_iff.mpr
    { isUnit := ⟨⟨_, _, Sweedler.rMatrix_mul_comm hh a, Sweedler.comm_mul_rMatrix hh a⟩, rfl⟩
      mul_comul := Sweedler.rMatrix_mul_comul _ a
      comul_fst := Sweedler.rTensor_comul_rMatrix hh a
      comul_snd := Sweedler.lTensor_comul_rMatrix hh a
      flip_mul := Sweedler.comm_mul_rMatrix hh a }

/-- The canonical pivotal element `u v⁻¹` of Sweedler's ribbon Hopf algebra is the generator
`g`. -/
theorem balancingElement_sweedler (hh : 2 * h = 1) (a : K) :
    balancingElement K (Sweedler.rMatrix h a) 1 = Sweedler.g := by
  rw [balancingElement_one]
  exact Sweedler.mul'_comm_lTensor_antipode_rMatrix hh a

/-- The trace of left multiplication by `g` on Sweedler's algebra vanishes. -/
theorem trace_lmul_sweedler_g :
    LinearMap.trace K (Sweedler K) (Algebra.lmul K (Sweedler K) Sweedler.g) = 0 := by
  rw [LinearMap.trace_eq_matrix_trace K Sweedler.basis, Matrix.trace, Fin.sum_univ_four]
  simp [LinearMap.toMatrix_apply, Sweedler.basis_repr]

/-- A computed value in a ribbon Hopf algebra with `S² ≠ id`: the regular representation of
Sweedler's algebra, of rank four, has quantum dimension `0` for the canonical pivotal element
`u v⁻¹`. -/
theorem quantumDim_sweedler_regular (hh : 2 * h = 1) (a : K) :
    quantumDim (balancingElement K (Sweedler.rMatrix h a) 1)
        (isRibbonElement_sweedler hh a).isPivotalElem_balancingElement.isGroupLikeElem
        (isRibbonElement_sweedler hh a).isPivotalElem_balancingElement.antipode_antipode
        (Algebra.lmul K (Sweedler K)) = 0 := by
  rw [quantumDim, balancingElement_sweedler hh a, trace_lmul_sweedler_g]

end Sweedler

section Taft

open Hopf

variable {R : Type*} [CommRing R] (ζ : {ζ : R // ζ ^ 2 + ζ + 1 = 0})

/-- The generator `g` of the Taft algebra of dimension nine is group-like. -/
theorem isGroupLikeElem_taft_g : IsGroupLikeElem R (Taft.g ζ) :=
  ⟨Taft.counit_g ζ, Taft.comul_g ζ⟩

/-- In the Taft algebra, with `x g = ζ g x` for a primitive cube root of unity `ζ`, the square
of the antipode is conjugation by `g²`, whose inverse `S(g²)` is `g`: the element `g²` is
pivotal. -/
theorem antipode_antipode_taft (a : Taft ζ) :
    antipode R (antipode R a) = Taft.g ζ ^ 2 * a * antipode R (Taft.g ζ ^ 2) := by
  have h : antipode R (Taft.g ζ ^ 2) = Taft.g ζ := by
    rw [pow_two, Taft.antipode_mul, Taft.antipode_g, ← pow_add, pow_succ, Taft.g_pow_three,
      one_mul]
  rw [h, Taft.g_sq_mul_mul_g]

/-- The side of the conjugation matters: in the Taft algebra the group-like element `g`, the
inverse of the pivotal element `g²`, is not pivotal, that is, `S²(a) = g⁻¹ a g` fails for
`g² = g⁻¹`, when `ζ ≠ 1`. -/
theorem not_antipode_antipode_taft_g (hζ : (ζ : R) ≠ 1) :
    ¬ ∀ a : Taft ζ, antipode R (antipode R a) = Taft.g ζ * a * antipode R (Taft.g ζ) := by
  intro h
  have h1 := h (Taft.x ζ)
  have h3 : Taft.g ζ ^ 2 * Taft.g ζ = 1 := by rw [← pow_succ, Taft.g_pow_three]
  have h3' : Taft.g ζ * Taft.g ζ ^ 2 = 1 := by rw [← pow_succ', Taft.g_pow_three]
  have h2 : Taft.g ζ * Taft.x ζ * Taft.g ζ ^ 2 = ((ζ : R) * (ζ : R)) • Taft.x ζ := by
    have e : Taft.x ζ = (ζ : R) • (Taft.g ζ * Taft.x ζ * Taft.g ζ ^ 2) := by
      calc Taft.x ζ = Taft.x ζ * Taft.g ζ * Taft.g ζ ^ 2 := by rw [mul_assoc, h3', mul_one]
        _ = (ζ : R) • (Taft.g ζ * Taft.x ζ * Taft.g ζ ^ 2) := by
          rw [Taft.x_mul_g, smul_mul_assoc]
    calc Taft.g ζ * Taft.x ζ * Taft.g ζ ^ 2
        = ((ζ : R) * ((ζ : R) * (ζ : R))) • (Taft.g ζ * Taft.x ζ * Taft.g ζ ^ 2) := by
          rw [Taft.root_mul_root_mul_root, one_smul]
      _ = ((ζ : R) * (ζ : R)) • ((ζ : R) • (Taft.g ζ * Taft.x ζ * Taft.g ζ ^ 2)) := by
          rw [smul_smul]; congr 1; ring
      _ = ((ζ : R) * (ζ : R)) • Taft.x ζ := by rw [← e]
  rw [Taft.antipode_antipode_eq, Taft.scaleHom_x, Taft.antipode_g, h2] at h1
  have h4 : (ζ : R) = (ζ : R) * (ζ : R) := Taft.eq_one_of_smul_x_eq ζ h1
  apply hζ
  calc (ζ : R) = (ζ : R) * ((ζ : R) * (ζ : R)) * (ζ : R) := by
        rw [Taft.root_mul_root_mul_root, one_mul]
    _ = (ζ : R) * (ζ : R) * ((ζ : R) * (ζ : R)) := by ring
    _ = (ζ : R) * ((ζ : R) * (ζ : R)) := by rw [← h4]
    _ = 1 := Taft.root_mul_root_mul_root ζ

/-- The representation of the Taft algebra on the module `R` with `g ↦ c`, `x ↦ 0`, for a cube
root of unity `c`. -/
def taftChar (c : R) (hc : c ^ 3 = 1) : Taft ζ →ₐ[R] Module.End R R :=
  (Algebra.lmul R R).comp (Taft.character ζ c hc)

/-- A computed value in a Hopf algebra whose antipode is not an involution: on the
representation of the Taft algebra with `g ↦ c`, of rank one, the quantum dimension for the
pivotal element `g²` is `c²`. -/
theorem quantumDim_taftChar [Nontrivial R] (c : R) (hc : c ^ 3 = 1) :
    quantumDim (Taft.g ζ ^ 2) (isGroupLikeElem_taft_g ζ).pow (antipode_antipode_taft ζ)
      (taftChar ζ c hc) = c ^ 2 := by
  have h : taftChar ζ c hc (Taft.g ζ ^ 2) = (c ^ 2) • (1 : Module.End R R) := by
    rw [taftChar, AlgHom.comp_apply, map_pow, Taft.character_g]
    ext
    simp
  rw [quantumDim, h, map_smul, LinearMap.trace_one, Module.finrank_self]
  simp

end Taft

section Field

open CategoryTheory in
/-- Over a field, where every finite-dimensional module is free of finite rank, this is the
quantum dimension of a finite-dimensional representation for a pivotal element. -/
theorem quantumDim_eq_quantumDimension {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]
    (g : PivotalElement k U) (X : FDRep k U) :
    quantumDim g.val g.isGroupLikeElem g.antipode_antipode X.ρ = FDRep.quantumTrace g (𝟙 X) :=
  rfl

end Field

end HopfAlgebra.QuantumDimSanity
