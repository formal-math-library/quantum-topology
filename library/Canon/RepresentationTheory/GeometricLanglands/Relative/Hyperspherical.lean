import Canon.Geometry.Manifold.Symplectic.CoadjointOrbit
import Canon.LinearAlgebra.RootSystem.Parity
import Canon.RepresentationTheory.GeometricLanglands.Relative.Anomaly
import Canon.RepresentationTheory.GeometricLanglands.Relative.SphericalVariety
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Instances.Matrix

noncomputable section

universe u v

open CategoryTheory

open scoped TensorProduct

namespace LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- `ω` is symplectic: alternating, and the contraction `v ↦ ω(v, -)` in the first variable is a
bijection `M → M^*`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.10, unnumbered.
Catalogue: rt-def-symplectic-form-isomorphism-dual-hamiltonian-vector-field. -/
def IsSymplectic (ω : M →ₗ[R] M →ₗ[R] R) : Prop :=
  ω.IsAlt ∧ Function.Bijective ω

namespace IsSymplectic

variable {ω : M →ₗ[R] M →ₗ[R] R} (hω : ω.IsSymplectic)

/-- The identification `ι : M ≅ M^*` by contraction in the first variable, `⟨ι v, w⟩ = ω(v, w)`:
Mathlib's `LinearMap.toPerfPair` of `ω`, a perfect pairing since `ω.flip = -ω`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.10, unnumbered.
Catalogue: rt-def-symplectic-form-isomorphism-dual-hamiltonian-vector-field. -/
def toDual : M ≃ₗ[R] Module.Dual R M :=
  letI : ω.IsPerfPair := ⟨hω.2, by
    rw [show ω.flip = -ω from LinearMap.ext₂ fun v w => (hω.1.neg v w).symm]
    exact (LinearEquiv.neg R).bijective.comp hω.2⟩
  ω.toPerfPair

/-- The Hamiltonian vector `X_ξ = ι⁻¹ ξ` of a covector `ξ`: `ω(X_ξ, w) = ξ(w)` for all `w`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.10, unnumbered.
Catalogue: rt-def-symplectic-form-isomorphism-dual-hamiltonian-vector-field. -/
def hamiltonianVector (ξ : Module.Dual R M) : M := hω.toDual.symm ξ

end IsSymplectic

variable (R) (V : Type*) [AddCommGroup V] [Module R V]

/-- The standard symplectic form on `S = V ⊕ V^*`: `ω((v, ξ), (w, ζ)) = ξ(w) - ζ(v)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, equation (3.39), §3.9.1.
Catalogue: rt-def-polarized-hyperspherical-datum. -/
def standardSymplecticForm : (V × Module.Dual R V) →ₗ[R] (V × Module.Dual R V) →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y => x.2 y.1 - y.2 x.1)
    (fun x x' y => by simp only [Prod.fst_add, Prod.snd_add, add_apply, map_add]; ring)
    (fun c x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_apply, map_smul, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Prod.fst_add, Prod.snd_add, add_apply, map_add]; ring)
    (fun c x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_apply, map_smul, smul_eq_mul]; ring)

/-- The standard inclusion `GL(V) → Sp(V ⊕ V^*)`, `g ↦ g ⊕ (g⁻¹)^*`: `(v, ξ) ↦ (g v, ξ ∘ g⁻¹)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, equation (3.39), §3.9.1.
Catalogue: rt-def-polarized-hyperspherical-datum. -/
def glToSymplectic :
    (V ≃ₗ[R] V) →* ((V × Module.Dual R V) ≃ₗ[R] (V × Module.Dual R V)) where
  toFun g := g.prodCongr g.symm.dualMap
  map_one' := LinearEquiv.ext fun _ => Prod.ext rfl (LinearMap.ext fun _ => rfl)
  map_mul' _ _ := LinearEquiv.ext fun _ => Prod.ext rfl (LinearMap.ext fun _ => rfl)

end LinearMap

namespace Derivation

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- The differential `dH` of `H ∈ A` as a covector field on `X = Spec A`: `dH(Y) = Y(H)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.10, unnumbered.
Catalogue: rt-def-symplectic-form-isomorphism-dual-hamiltonian-vector-field. -/
def differential (H : A) : Module.Dual A (Derivation k A A) where
  toFun Y := Y H
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Hamiltonian vector field `X_H` of `H` for a symplectic form `ω` on the vector fields
`Der_k(A)`: the vector field with `dH(Y) = ω(X_H, Y)` for all `Y`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.10, unnumbered.
Catalogue: rt-def-symplectic-form-isomorphism-dual-hamiltonian-vector-field. -/
def hamiltonianVectorField {ω : Derivation k A A →ₗ[A] Derivation k A A →ₗ[A] A}
    (hω : ω.IsSymplectic) (H : A) : Derivation k A A :=
  hω.hamiltonianVector (differential H)

variable {Γ : Type*} [Group Γ] [MulSemiringAction Γ A] [SMulCommClass Γ k A]

/-- The pushforward `γ_* Y = γ ∘ Y ∘ γ⁻¹` of a vector field `Y` by `γ ∈ Γ` acting on `A`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.8, unnumbered, prose.
Catalogue: rt-def-eigenmeasure. -/
def conjAct (γ : Γ) (Y : Derivation k A A) : Derivation k A A :=
  Derivation.mk' ((MulSemiringAction.toAlgHom k A γ).toLinearMap ∘ₗ (Y : A →ₗ[k] A) ∘ₗ
      (MulSemiringAction.toAlgHom k A γ⁻¹).toLinearMap) fun a b => by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      MulSemiringAction.toAlgHom_apply, coeFn_coe, smul_mul', leibniz, smul_add, smul_eq_mul,
      smul_inv_smul]

end Derivation

namespace AlternatingMap

variable {k A G : Type*} [Field k] [CommRing A] [Algebra k A] [Group G]
  [MulSemiringAction (G × kˣ) A] [SMulCommClass (G × kˣ) k A]

/-- `ω` is an eigenmeasure on `X = Spec A`: a top-degree form (forms of degree `n + 1` vanish)
that vanishes nowhere (its values generate `A`) with `(g, λ)^* ω = η(g) λ^γ ω`, where `G × G_gr`
acts on `A`, `η : G → G_m` is the eigencharacter and `γ ∈ ℤ`. The groups are given by their
`k`-points, and `k` is infinite, so that these determine `γ`. In this section of the source `k` is
algebraically closed of characteristic zero.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.8, unnumbered, prose.
Catalogue: rt-def-eigenmeasure. -/
structure IsEigenmeasure [Infinite k] (n : ℕ) (ω : Derivation k A A [⋀^Fin n]→ₗ[A] A)
    (η : G →* kˣ) (γ : ℤ) : Prop where
  top_degree (ω' : Derivation k A A [⋀^Fin (n + 1)]→ₗ[A] A) : ω' = 0
  nowhere_vanishing : Ideal.span (Set.range ω) = ⊤
  eigen (g : G) (c : kˣ) (Y : Fin n → Derivation k A A) :
    (g, c)⁻¹ • ω (fun i => (Y i).conjAct (g, c)) = ((η g * c ^ γ : kˣ) : k) • ω Y

end AlternatingMap

namespace MulAction

variable {k P : Type*} (Y : Type*) [Field k] [Group P] [MulAction P Y]

/-- The `G_m`-cover `X̃ = Y / ker η` of `X = Y / P` (`Y = S₊ × G`, `P = HU`, `ker η = H₀U`).
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.8.2, unnumbered, prose.
Catalogue: rt-con-gm-cover-x-admitting-eigenmeasure. -/
abbrev GmCover (η : P →* kˣ) : Type _ := orbitRel.Quotient η.ker Y

variable {Y} (η : P →* kˣ)

/-- The action of `P` on `X̃`, through `P / ker η = H / H₀`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.8.2, unnumbered, prose.
Catalogue: rt-con-gm-cover-x-admitting-eigenmeasure. -/
instance GmCover.instMulAction : MulAction P (GmCover Y η) where
  smul p := Quotient.map' (p • ·) fun y y' ⟨n, hn⟩ =>
    ⟨⟨p * n * p⁻¹, Subgroup.Normal.conj_mem inferInstance _ n.2 p⟩, by
      simp only [← hn, mul_smul, inv_smul_smul, Subgroup.smul_def]⟩
  one_smul := Quotient.ind' fun y => congrArg Quotient.mk'' (one_smul P y)
  mul_smul p q := Quotient.ind' fun y => congrArg Quotient.mk'' (mul_smul p q y)

/-- The action on `X̃` of a group `Q` (`= G`) acting on `Y` commuting with `P`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.8.2, unnumbered, prose.
Catalogue: rt-con-gm-cover-x-admitting-eigenmeasure. -/
instance GmCover.instMulActionRight {Q : Type*} [Group Q] [MulAction Q Y] [SMulCommClass P Q Y] :
    MulAction Q (GmCover Y η) where
  smul q := Quotient.map' (q • ·) fun y y' ⟨n, hn⟩ =>
    ⟨n, by simp only [← hn, Subgroup.smul_def, smul_comm (n : P) q]⟩
  one_smul := Quotient.ind' fun y => congrArg Quotient.mk'' (one_smul Q y)
  mul_smul p q := Quotient.ind' fun y => congrArg Quotient.mk'' (mul_smul p q y)

/-- The covering map `X̃ = Y / ker η → X = Y / P`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.8.2, unnumbered, prose.
Catalogue: rt-con-gm-cover-x-admitting-eigenmeasure. -/
def GmCover.proj : GmCover Y η → orbitRel.Quotient P Y :=
  Quotient.map' id fun _ _ ⟨n, hn⟩ => ⟨(n : P), hn⟩

/-- The action on `X = Y / P` of a group `Q` (`= G`) acting on `Y` commuting with `P`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.8.2, unnumbered, prose.
Catalogue: rt-con-gm-cover-x-admitting-eigenmeasure. -/
instance orbitRel.Quotient.instMulActionOfSMulCommClass {Q : Type*} [Group Q] [MulAction Q Y]
    [SMulCommClass P Q Y] : MulAction Q (orbitRel.Quotient P Y) where
  smul q := Quotient.map' (q • ·) fun y y' ⟨p, hp⟩ =>
    ⟨p, by simp only [← hp, smul_comm p q]⟩
  one_smul := Quotient.ind' fun y => congrArg Quotient.mk'' (one_smul Q y)
  mul_smul p q := Quotient.ind' fun y => congrArg Quotient.mk'' (mul_smul p q y)

variable (Q B : Type*) [Group Q] [CommRing B] [Algebra k B] [MulSemiringAction ((P × Q) × kˣ) B]
  [SMulCommClass ((P × Q) × kˣ) k B]

/-- The coordinate ring `O(X̃) = O(Y)^{ker η}` of the `G_m`-cover, for `Y = Spec B` with an action
of `(P × Q) × G_gr` (`P = HU`, `Q = G`): the functions invariant under `ker η ⊆ P`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.8.2, unnumbered, prose.
Catalogue: rt-con-gm-cover-x-admitting-eigenmeasure. -/
def GmCover.coordRing : Subalgebra k B where
  carrier := {a | ∀ n ∈ η.ker, (((n, 1), 1) : (P × Q) × kˣ) • a = a}
  mul_mem' ha hb n hn := by rw [smul_mul', ha n hn, hb n hn]
  add_mem' ha hb n hn := by rw [smul_add, ha n hn, hb n hn]
  algebraMap_mem' c _ _ := smul_algebraMap _ c

/-- The residual action of `(P × Q) × G_gr` on `O(X̃)`, through `(P / ker η × Q) × G_gr`
(`= (H / H₀ × G) × G_gr`).
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.8.2, unnumbered, prose.
Catalogue: rt-con-gm-cover-x-admitting-eigenmeasure. -/
instance GmCover.coordRing.instMulSemiringAction :
    MulSemiringAction ((P × Q) × kˣ) (GmCover.coordRing η Q B) where
  smul g a := ⟨g • (a : B), fun n hn => by
    have hc : (((n, 1), 1) : (P × Q) × kˣ) * g = g * (((g.1.1⁻¹ * n * g.1.1, 1), 1)) := by
      ext <;> simp only [Prod.fst_mul, Prod.snd_mul, mul_one, one_mul, mul_assoc,
        mul_inv_cancel_left]
    rw [← mul_smul, hc, mul_smul, a.2 _ (Subgroup.Normal.conj_mem' inferInstance n hn g.1.1)]⟩
  one_smul a := Subtype.ext (one_smul _ (a : B))
  mul_smul g h a := Subtype.ext (mul_smul g h (a : B))
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g a b := Subtype.ext (smul_add g (a : B) b)
  smul_one g := Subtype.ext (smul_one g)
  smul_mul g a b := Subtype.ext (smul_mul' g (a : B) b)

/-- The residual action on `O(X̃)` is by `k`-algebra maps.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.8.2, unnumbered, prose.
Catalogue: rt-con-gm-cover-x-admitting-eigenmeasure. -/
instance GmCover.coordRing.instSMulCommClass :
    SMulCommClass ((P × Q) × kˣ) k (GmCover.coordRing η Q B) :=
  ⟨fun g c a => Subtype.ext (smul_comm g c (a : B))⟩

end MulAction

namespace AlgebraicGeometry.AffineGroupScheme

variable (k : Type u) [Field k]

/-- `SL_n` as a group functor on commutative `k`-algebras, `R ↦ SL_n(R)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, equation (3.39), §3.9.1.
Catalogue: rt-def-polarized-hyperspherical-datum. -/
def specialLinearGroupFunctor (n : Type) [Fintype n] [DecidableEq n] :
    CommAlgCat.{u} k ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Matrix.SpecialLinearGroup n R)
  map φ := GrpCat.ofHom (Matrix.SpecialLinearGroup.map φ.hom.toRingHom)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Subtype.ext (Matrix.ext fun _ _ => rfl))
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Subtype.ext (Matrix.ext fun _ _ => rfl))

variable {k}

/-- The diagonal torus of `SL_2`, `t ↦ diag(t, t⁻¹)`.
See more: ben-zvi-sakellaridis-venkatesh-relative, equation (3.39), §3.9.1.
Catalogue: rt-def-polarized-hyperspherical-datum. -/
def sl2Diag (R : Type*) [CommRing R] : Rˣ →* Matrix.SpecialLinearGroup (Fin 2) R where
  toFun t := ⟨!![(t : R), 0; 0, ((t⁻¹ : Rˣ) : R)], by
    simp only [Matrix.det_fin_two_of, Units.mul_inv, mul_zero, sub_zero]⟩
  map_one' := Subtype.ext (by
    rw [Matrix.SpecialLinearGroup.coe_one, Matrix.one_fin_two]; simp only [Units.val_one, inv_one])
  map_mul' s t := Matrix.SpecialLinearGroup.ext _ _ fun i j => by
    change _ = (!![(s : R), 0; 0, ((s⁻¹ : Rˣ) : R)] * !![(t : R), 0; 0, ((t⁻¹ : Rˣ) : R)]) i j
    fin_cases i <;> fin_cases j <;>
      simp only [Units.val_mul, mul_inv_rev, mul_comm, Fin.zero_eta, Fin.isValue, Fin.mk_one,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.mul_apply, Fin.sum_univ_two, mul_zero, add_zero, zero_add]

variable (k) in
/-- The point `1 + ε e₂₁ ∈ SL_2(k[ε])`, the tangent vector `e₂₁ = (0 0; 1 0)` at `1`.
See more: ben-zvi-sakellaridis-venkatesh-relative, equation (3.39), §3.9.1.
Catalogue: rt-def-polarized-hyperspherical-datum. -/
def sl2LowerEps : Matrix.SpecialLinearGroup (Fin 2) (DualNumber k) :=
  ⟨!![1, 0; DualNumber.eps, 1], by
    simp only [Matrix.det_fin_two_of, mul_one, zero_mul, sub_zero]⟩

/-- A polarized hyperspherical datum `D₊ = (ι : H ↪ G, (ϖ, f), ρ₊ : H → GL(S₊))`: the sl₂-pair
comes from `φ : SL_2 → G` commuting with `ι(H)`, and is even (`Ad ϖ(-1)` is trivial on `Lie G`);
`S₊` is finite-dimensional. `G` and `H` are any group functors on `k`-algebras. The reductive groups
of the source are asked for by `PolarizedHypersphericalDatum.IsSplit`, in their split form. As in the
source the datum is linear-algebraic: the space `T^*(X, Ψ)` that it defines is hyperspherical only
if `X` is spherical and its generic Borel stabilizers are connected (Proposition 3.7.4).
See more: ben-zvi-sakellaridis-venkatesh-relative, equation (3.39), §3.9.1.
Catalogue: rt-def-polarized-hyperspherical-datum. -/
structure PolarizedHypersphericalDatum (G H : CommAlgCat.{u} k ⥤ GrpCat.{u}) (S : Type u)
    [AddCommGroup S] [Module k S] [Module.Finite k S] where
  /-- The inclusion `ι : H → G` of the subgroup. -/
  ι : H ⟶ G
  /-- `ι` is injective on points. -/
  ι_injective (R : CommAlgCat.{u} k) : Function.Injective (ι.app R).hom
  /-- The homomorphism `φ : SL_2 → G` of the sl₂-pair. -/
  sl2 : specialLinearGroupFunctor k (Fin 2) ⟶ G
  commute (R : CommAlgCat.{u} k) (h : H.obj R) (s : Matrix.SpecialLinearGroup (Fin 2) R) :
    (ι.app R).hom h * (sl2.app R).hom s = (sl2.app R).hom s * (ι.app R).hom h
  even (x : lieAlgebra G) : (sl2.app (.of k (DualNumber k))).hom (sl2Diag _ (-1)) * x.1 *
    ((sl2.app (.of k (DualNumber k))).hom (sl2Diag _ (-1)))⁻¹ = x.1
  /-- The representation `ρ₊ : H → GL(S₊)`. -/
  rhoPlus : AffineGroupScheme.Representation H S

namespace PolarizedHypersphericalDatum

variable {G H : CommAlgCat.{u} k ⥤ GrpCat.{u}} {S : Type u} [AddCommGroup S] [Module k S]
  [Module.Finite k S] (D : PolarizedHypersphericalDatum G H S)

/-- The cocharacter `ϖ : G_m → G` of the sl₂-pair, `ϖ(t) = φ(diag(t, t⁻¹))` on `R`-points.
See more: ben-zvi-sakellaridis-venkatesh-relative, equation (3.39), §3.9.1.
Catalogue: rt-def-polarized-hyperspherical-datum. -/
def cocharacter (R : CommAlgCat.{u} k) : Rˣ →* G.obj R := (D.sl2.app R).hom.comp (sl2Diag R)

/-- The nilpotent `f = dφ(e₂₁)` of the sl₂-pair: the point `φ(1 + ε e₂₁)` of `Lie G`.
See more: ben-zvi-sakellaridis-venkatesh-relative, equation (3.39), §3.9.1.
Catalogue: rt-def-polarized-hyperspherical-datum. -/
def nilpotent : lieAlgebra G :=
  ⟨(D.sl2.app (.of k (DualNumber k))).hom (sl2LowerEps k), by
    have h := congrArg (fun f => GrpCat.Hom.hom f (sl2LowerEps k))
      (D.sl2.naturality (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k)))
    simp only [GrpCat.hom_comp, MonoidHom.coe_comp] at h
    rw [lieAlgebra, MonoidHom.mem_ker]
    refine h.symm.trans ((congrArg (D.sl2.app (.of k k)).hom ?_).trans (map_one _))
    exact Subtype.ext (Matrix.ext fun i j => by
      fin_cases i <;> fin_cases j <;> rfl)⟩

/-- The associated unpolarized datum's `ρ : H → Sp(S)`, `S = S₊ ⊕ S₊^*`: `ρ₊` followed by
`GL(S₊) → Sp(S)`, on `R`-points, acting on `(R ⊗ S₊) ⊕ (R ⊗ S₊)^* = R ⊗ (S₊ ⊕ S₊^*)`
(`S₊` finite-dimensional).
See more: ben-zvi-sakellaridis-venkatesh-relative, equation (3.39), §3.9.1.
Catalogue: rt-def-polarized-hyperspherical-datum. -/
def symplecticRep (R : CommAlgCat.{u} k) : H.obj R →*
    (((R ⊗[k] S) × Module.Dual R (R ⊗[k] S)) ≃ₗ[R] ((R ⊗[k] S) × Module.Dual R (R ⊗[k] S))) :=
  (LinearMap.glToSymplectic R (R ⊗[k] S)).comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv R (R ⊗[k] S)).toMonoidHom.comp
      (D.rhoPlus.app R).hom)

end PolarizedHypersphericalDatum

end AlgebraicGeometry.AffineGroupScheme

/-- The metaplectic cover of `Sp_{2r}(F)`: a Hausdorff topological central extension
`1 → {1, ε} → E → Sp_{2r}(F) → 1` by `ℤ/2` with no continuous splitting (so the kernel is
discrete and `π` is a topological double cover).
See more: ben-zvi-sakellaridis-venkatesh-relative, §E.3, p. 450, prose (in the proof of
Proposition 5.1.1).
Catalogue: rt-con-metaplectic-cover. -/
structure MetaplecticCover (F : Type u) [Field F] [TopologicalSpace F] (r : ℕ) where
  /-- The group `Mp_{2r}(F)`. -/
  E : Type v
  [group : Group E]
  [topologicalSpace : TopologicalSpace E]
  [isTopologicalGroup : IsTopologicalGroup E]
  [t2Space : T2Space E]
  /-- The projection `Mp_{2r}(F) → Sp_{2r}(F)`. -/
  π : E →* Matrix.symplecticGroup (Fin r) F
  isOpenQuotientMap : IsOpenQuotientMap π
  /-- The nontrivial element of the kernel. -/
  ε : E
  ε_ne_one : ε ≠ 1
  mem_ker (e : E) : π e = 1 ↔ e = 1 ∨ e = ε
  ε_central (e : E) : ε * e = e * ε
  not_split : ¬ ∃ s : Matrix.symplecticGroup (Fin r) F →* E, Continuous s ∧ ∀ g, π (s g) = g

attribute [instance] MetaplecticCover.group MetaplecticCover.topologicalSpace
  MetaplecticCover.isTopologicalGroup MetaplecticCover.t2Space

namespace RootPairing

variable {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)
  (b : P.Base)

/-- `z_X = (-1)^{η + 2ρ}`: the point `y ↦ (-1)^{⟨η + 2ρ, y⟩}` of the dual torus
`Ť(k) = Hom(X^*(Ť), kˣ) = Hom(X_*(T), kˣ) ⊆ Ǧ(k)`, for the eigencharacter `η ∈ X^*(T)`, with
`2ρ = b.twoRho` the sum of the positive roots for the base `b`. Central in `Ǧ` when `⟨η, α^∨⟩`
is even for every coroot `α^∨` (in the source `η` is a character of `G`, so `⟨η, α^∨⟩ = 0`).
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.6, eq. (4.17).
Catalogue: rt-def-central-element-z-x. -/
def parityElement (k : Type*) [Field k] (η : X) : Multiplicative Y →* kˣ :=
  (zpowersHom kˣ (-1)).comp
    (AddMonoidHom.toMultiplicative (P.toLinearMap (η + b.twoRho)).toAddMonoidHom)

end RootPairing
