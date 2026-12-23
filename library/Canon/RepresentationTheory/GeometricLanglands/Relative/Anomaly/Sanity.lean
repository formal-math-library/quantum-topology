import Canon.RepresentationTheory.GeometricLanglands.Relative.Anomaly
import Canon.Algebra.Lie.Bialgebra.QuasiPoisson
import Canon.Lemmas.ComplementaryLemmas.HamiltonianSpace.ComplexAction
import Canon.Lemmas.ComplementaryLemmas.HamiltonianSpace.WeightPlane
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.RingTheory.Unramified.Basic

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TensorProduct MvPolynomial
open HopfAlgebra AlgebraicTorus

namespace RelativeAnomalySanity

/-- `𝔾_m = Spec ℚ[ℤ]`. -/
abbrev Gm := AddMonoidAlgebra ℚ ℤ

/-- `T*𝔸¹ = Spec ℚ[x, y]`. -/
abbrev R2 := MvPolynomial (Fin 2) ℚ

/-- The scaling coaction of `𝔾_m` on `T*𝔸¹`: `x ↦ t ⊗ x`, `y ↦ t⁻¹ ⊗ y`. -/
def scaling : R2 →ₐ[ℚ] Gm ⊗[ℚ] R2 :=
  aeval ![AddMonoidAlgebra.single 1 1 ⊗ₜ X 0, AddMonoidAlgebra.single (-1) 1 ⊗ₜ X 1]

/-- The Darboux bracket of `T*𝔸¹`, `{x, y} = 1`. -/
def darbouxFun (f g : R2) : R2 := pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g

/-- The inversion `t ↦ t⁻¹` of `𝔾_m`, a bialgebra map of `ℚ[ℤ]`. -/
def inv : Gm →ₐc[ℚ] Gm := AddMonoidAlgebra.mapDomainBialgHom ℚ (negAddMonoidHom : ℤ →+ ℤ)

section Hamiltonian

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- An `ε`-derivation kills `1`. -/
theorem apply_one_eq_zero (ξ : tangentAtOne k H) : (ξ : H →ₗ[k] k) 1 = 0 := by
  have h := (mem_tangentAtOne k H).1 ξ.2 1 1
  simp only [mul_one, Bialgebra.counit_one, one_mul] at h
  linear_combination -h

/-- The point `Spec k` with trivial action, zero bracket and zero moment map. -/
def point : HamiltonianSpace k H k where
  coaction := Algebra.TensorProduct.includeRight
  coassoc := by ext; simp [Algebra.TensorProduct.one_def]
  counit := by ext; simp
  poisson :=
    { bracket := 0
      bracket_self _ := rfl
      jacobi _ _ _ := by simp
      leibniz _ _ _ := by simp }
  nondegenerate := by
    refine ⟨fun a b _ => Subsingleton.elim a b, fun D => ⟨0, ?_⟩⟩
    rw [map_zero]
    ext x
    exact (D.map_algebraMap x).symm
  symplectic _ _ := by
    have h : LinearMap.BilinMap.baseChange H (0 : k →ₗ[k] k →ₗ[k] k) = 0 := by ext; simp
    rw [h]
    simp
  comoment := 0
  isMoment ξ f := by simp [apply_one_eq_zero]
  equivariant _ _ _ _ := by simp
  equivariant_point _ _ _ _ _ _ _ := by simp

/-- Degenerate case: the point, with the trivial action and the zero moment map, is a
Hamiltonian `G`-space for every `G`.
Catalogue: rt-def-hamiltonian-g-variety. -/
theorem nonempty_hamiltonianSpace_point : Nonempty (HamiltonianSpace k H k) :=
  ⟨point⟩

/-- For the trivial action, every moment function `μ* ξ` Poisson-commutes with every function.
Catalogue: rt-def-hamiltonian-g-variety. -/
theorem bracket_comoment_eq_zero_of_trivial {A : Type*} [CommRing A] [Algebra k A]
    (M : HamiltonianSpace k H A) (hρ : M.coaction = Algebra.TensorProduct.includeRight)
    (ξ : tangentAtOne k H) (f : A) : M.poisson.bracket (M.comoment ξ) f = 0 := by
  rw [M.isMoment, hρ]
  simp [apply_one_eq_zero]

/-- For a commutative group the moment functions are invariant.
Catalogue: rt-def-hamiltonian-g-variety. -/
theorem coaction_comoment_of_isCocomm [Coalgebra.IsCocomm k H] {A : Type*} [CommRing A]
    [Algebra k A] (M : HamiltonianSpace k H A) (ξ : tangentAtOne k H) :
    M.coaction (M.comoment ξ) = 1 ⊗ₜ M.comoment ξ := by
  have h := M.equivariant_point H (AlgHom.id k H) ξ (1 ⊗ₜ ξ) (by
    rw [mul_comm]
    congr 2
    ext a
    simp [tangentAtOneForm, Algebra.algebraMap_eq_smul_one])
  simpa using h

/-- The group acts by symplectomorphisms: on the symplectic plane with `{x, y} = 1`, a diagonalizable
group with characters `Λ` acts on `x` and on `y` by inverse characters.
Catalogue: rt-def-hamiltonian-g-variety. -/
theorem add_eq_zero_of_weights {Λ : Type*} [AddCommGroup Λ] {v w : Λ}
    (M : HamiltonianSpace k (AddMonoidAlgebra k Λ) (MvPolynomial (Fin 2) k))
    (hM : M.toComoduleAlgebra = ComplementaryLemmas.weightVariety k v w)
    (h : M.poisson.bracket (X 0) (X 1) = 1) : v + w = 0 := by
  have e := M.symplectic (X 0) (X 1)
  have h0 : M.coaction (X 0) = AddMonoidAlgebra.single v 1 ⊗ₜ X 0 := by
    rw [hM]; exact ComplementaryLemmas.weightCoaction_X_zero k v w
  have h1 : M.coaction (X 1) = AddMonoidAlgebra.single w 1 ⊗ₜ X 1 := by
    rw [hM]; exact ComplementaryLemmas.weightCoaction_X_one k v w
  rw [h0, h1, LinearMap.BilinMap.baseChange_tmul, h, map_one, AddMonoidAlgebra.single_mul_single,
    mul_one] at e
  have e' := congrArg (fun z => Algebra.TensorProduct.rid k k _ (Algebra.TensorProduct.map
    (AlgHom.id k (AddMonoidAlgebra k Λ)) (MvPolynomial.aeval fun _ => (0 : k)) z)) e
  simp only [map_one, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Algebra.TensorProduct.rid_tmul, one_smul] at e'
  rw [AddMonoidAlgebra.one_def] at e'
  by_contra hne
  have := congrArg (fun f => f.coeff (v + w)) e'
  simp [Ne.symm hne] at this

/-- `𝔾_m` scales `T*𝔸¹`, `t · (x, y) = (t x, t⁻¹ y)`, with `{x, y} = 1` and moment map `x y`.
Catalogue: rt-def-hamiltonian-g-variety. -/
theorem exists_hamiltonianSpace_scaling : ∃ M : HamiltonianSpace ℚ Gm R2,
    M.coaction = scaling ∧ (∀ f g, M.poisson.bracket f g = darbouxFun f g) ∧
      ∀ ξ, M.comoment ξ = (ξ : Gm →ₗ[ℚ] ℚ) (AddMonoidAlgebra.single 1 1) • (X 0 * X 1) :=
  ⟨ComplementaryLemmas.weightPlane ℚ 1, rfl, fun f g => by
    change (PoissonPlane.planeBracket 1).bracket f g = _
    rw [PoissonPlane.planeBracket_apply, one_mul, darbouxFun], fun _ => rfl⟩

/-- A finite group: `μ₂` acts on the symplectic plane by `(x, y) ↦ (-x, -y)`, but not by
`(x, y) ↦ (-x, y)`, which changes the sign of the bracket.
Catalogue: rt-def-hamiltonian-g-variety. -/
theorem hamiltonianSpace_signs (v w : ZMod 2) :
    (∃ M : HamiltonianSpace ℚ (AddMonoidAlgebra ℚ (ZMod 2)) R2,
      M.toComoduleAlgebra = ComplementaryLemmas.weightVariety ℚ v w ∧
        M.poisson.bracket (X 0) (X 1) = 1) ↔ v = w := by
  have h (v : ZMod 2) : -v = v := by fin_cases v <;> rfl
  constructor
  · rintro ⟨M, hM, hb⟩
    rw [eq_neg_of_add_eq_zero_left (add_eq_zero_of_weights M hM hb), h]
  · rintro rfl
    refine ⟨ComplementaryLemmas.weightPlane ℚ v, ?_, PoissonPlane.planeBracket_X_X 1⟩
    change ComplementaryLemmas.weightVariety ℚ v (-v) = _
    rw [h]

/-- Over a complex algebraic group a Hamiltonian space is a Hamiltonian action in the sense of
`HamiltonianAction`, with the same bracket and the same moment functions.
Catalogue: rt-def-hamiltonian-g-variety. -/
theorem exists_hamiltonianAction (G : ComplexAlgebraicGroup) {A : Type} [CommRing A] [Algebra ℂ A]
    (M : HamiltonianSpace ℂ G.functions A) : ∃ a : HamiltonianAction M.poisson G,
      ∀ ξ, a.comoment ξ = M.comoment (ComplementaryLemmas.toTangent ℂ G.functions ξ) :=
  ⟨ComplementaryLemmas.hamiltonianAction G M, fun _ => rfl⟩

/-- Test, sign: for `𝔾_m` scaling `T*𝔸¹` with `{x, y} = 1`, the moment map is `ξ ↦ ξ(t) xy`, not
its negative: if `ξ(t) = 1` then `μ* ξ ≠ -xy`.
Catalogue: rt-def-hamiltonian-g-variety. -/
theorem comoment_ne_neg_xy (M : HamiltonianSpace ℚ Gm R2) (hρ : M.coaction = scaling)
    (hP : ∀ f g, M.poisson.bracket f g = darbouxFun f g) (ξ : tangentAtOne ℚ Gm)
    (hξ : (ξ : Gm →ₗ[ℚ] ℚ) (AddMonoidAlgebra.single 1 1) = 1) :
    M.comoment ξ ≠ -(X 0 * X 1) := by
  intro h
  have e := M.isMoment ξ (X 0)
  rw [h, hP, hρ] at e
  simp only [darbouxFun, scaling, aeval_X, Matrix.cons_val_zero] at e
  simp at hξ
  simp [hξ] at e
  all_goals
    have h2 := congrArg (MvPolynomial.coeff (Finsupp.single 0 1)) e
    simp [MvPolynomial.coeff_X] at h2
    try norm_num at h2

/-- `X^d` for `d` the inversion of `𝔾_m`: `x`, of weight `1` for the scaling action, has
weight `-1` in the twisted action.
Catalogue: rt-not-twisted-g-variety-x-d. -/
theorem twist_inv_scaling (Y : ComoduleAlgebra ℚ Gm R2) (hY : Y.coaction = scaling) :
    (Y.twist inv).coaction (X 0) = AddMonoidAlgebra.single (-1) 1 ⊗ₜ X 0 := by
  change Algebra.TensorProduct.map inv.toAlgHom (AlgHom.id ℚ R2) (Y.coaction (X 0)) = _
  simp [hY, scaling, inv]
  congr 1
  exact AddMonoidAlgebra.mapDomainBialgHom_single (R := ℚ) _ _ _

/-- Twisting by the identity of `G` changes nothing.
Catalogue: rt-not-twisted-g-variety-x-d. -/
theorem twist_id_coaction {A : Type*} [CommRing A] [Algebra k A] (Y : ComoduleAlgebra k H A) :
    (Y.twist (BialgHom.id k H)).coaction = Y.coaction := by
  change (Algebra.TensorProduct.map (AlgHom.id k H) (AlgHom.id k A)).comp Y.coaction = _
  rw [Algebra.TensorProduct.map_id, AlgHom.id_comp]

/-- `M̄ = M` forces the moment map to vanish (characteristic `0`).
Catalogue: rt-not-m-d-m-duality-involution-twist-negation-hamiltonian-space. -/
theorem comoment_eq_zero_of_neg_eq [CharZero k] {A : Type*} [CommRing A] [Algebra k A]
    (M : HamiltonianSpace k H A) (h : M.neg = M) : M.comoment = 0 := by
  have h1 : -M.comoment = M.comoment := congrArg HamiltonianSpace.comoment h
  refine LinearMap.ext fun ξ => ?_
  have h2 := LinearMap.congr_fun h1 ξ
  simp only [LinearMap.neg_apply] at h2
  have h3 : (2 : k) • M.comoment ξ = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h2]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

/-- In `M̄`, the moment functions generate the same Hamiltonian vector fields as in `M`.
Catalogue: rt-not-m-d-m-duality-involution-twist-negation-hamiltonian-space. -/
theorem neg_bracket_comoment {A : Type*} [CommRing A] [Algebra k A] (M : HamiltonianSpace k H A)
    (ξ : tangentAtOne k H) (f : A) :
    M.neg.poisson.bracket (M.neg.comoment ξ) f = M.poisson.bracket (M.comoment ξ) f := by
  change (-M.poisson.bracket) (-M.comoment ξ) f = _
  simp

/-- `M^d` for `d` the inversion of `𝔾_m` on the scaling `T*𝔸¹`: `x` has weight `-1`.
Catalogue: rt-not-m-d-m-duality-involution-twist-negation-hamiltonian-space. -/
theorem hamiltonian_twist_inv_scaling (M : HamiltonianSpace ℚ Gm R2) (hρ : M.coaction = scaling) :
    (M.twist inv).coaction (X 0) = AddMonoidAlgebra.single (-1) 1 ⊗ₜ X 0 := by
  change (M.toComoduleAlgebra.twist inv).coaction (X 0) = _
  exact twist_inv_scaling _ hρ

end Hamiltonian

section Agreement

variable {k : Type u} [Field k]

/-- `G_H = Spec H`: the group object `op (CommAlgCat.of k H)` of `(CommAlgCat k)ᵒᵖ` of a commutative
Hopf `k`-algebra `H` (Mathlib's `CommAlgCat.grpObjOpOf`, the object part of
`commHopfAlgCatEquivCogrpCommAlgCat`). `FunctionAlgebra k (specGrp k H)` is `H` as a type, and its
Hopf structure (Mathlib's, from the group object) is `H`'s own up to unfolding.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1, unnumbered (point (i)).
Catalogue: rt-def-hamiltonian-g-variety. -/
abbrev specGrp (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H] :
    Grp (CommAlgCat.{u} k)ᵒᵖ :=
  Grp.mk (Opposite.op (CommAlgCat.of k H))

/-- An affine `G`-variety in the library's other realisation, `HopfAlgebra.GVariety G A`
(notion qt-def-hamiltonian-g-space-multiplicative, over a group object `G` of `(CommAlgCat k)ᵒᵖ`),
is a `ComoduleAlgebra` over `H = FunctionAlgebra k G` with the same coaction: the three fields
`coaction`, `coassoc`, `counit` are transported unchanged in both directions. The two notions
agree wherever both apply (`k` a field, `H : Type u` in `k`'s universe), since every such `H` is
`FunctionAlgebra k G_H` for `G_H = Spec H` (`specGrp`, Mathlib's
`commHopfAlgCatEquivCogrpCommAlgCat`; see `comoduleAlgebraEquivGVariety`); `GVariety` alone also
allows a commutative base ring, `ComoduleAlgebra` alone an `H` in another universe.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1, unnumbered (point (i)).
Catalogue: rt-def-hamiltonian-g-variety. -/
def gVarietyEquivComoduleAlgebra (G : Grp (CommAlgCat.{u} k)ᵒᵖ) (A : Type w) [CommRing A]
    [Algebra k A] : GVariety G A ≃ ComoduleAlgebra k (FunctionAlgebra k G) A where
  toFun X := ⟨X.coaction, X.coassoc, X.counit⟩
  invFun X := ⟨X.coaction, X.coassoc, X.counit⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A `ComoduleAlgebra` over any commutative Hopf `k`-algebra `H : Type u` is a
`HopfAlgebra.GVariety` (notion qt-def-hamiltonian-g-space-multiplicative) over `G_H = Spec H`
(`specGrp k H`), with the same coaction: `gVarietyEquivComoduleAlgebra` at `G_H`, whose
`FunctionAlgebra k G_H` is `H` with its own Hopf structure up to unfolding (Mathlib's
`commHopfAlgCatEquivCogrpCommAlgCat`, the identification `FunctionAlgebra k (Spec H) ≅ H`).
See more: ben-zvi-sakellaridis-venkatesh-relative, §1, unnumbered (point (i)).
Catalogue: rt-def-hamiltonian-g-variety. -/
def comoduleAlgebraEquivGVariety (H : Type u) [CommRing H] [HopfAlgebra k H] (A : Type w)
    [CommRing A] [Algebra k A] : GVariety (specGrp k H) A ≃ ComoduleAlgebra k H A :=
  gVarietyEquivComoduleAlgebra (specGrp k H) A

/-- Agreement (1): for `G` a group object of `(CommAlgCat k)ᵒᵖ` over a field `k`, the library's
`HopfAlgebra.GVariety G A` (notion qt-def-hamiltonian-g-space-multiplicative) and this module's
`ComoduleAlgebra k (FunctionAlgebra k G) A` are equivalent by `gVarietyEquivComoduleAlgebra`, which
is the identity on the coaction in both directions. The notions agree wherever both apply (`k` a
field, `H : Type u`), every such `H` being `FunctionAlgebra k (Spec H)` by Mathlib's
`commHopfAlgCatEquivCogrpCommAlgCat` (`comoduleAlgebraEquivGVariety_coaction`); `GVariety` alone
also allows a commutative base ring, `ComoduleAlgebra` alone an `H` in another universe.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1, unnumbered (point (i)).
Catalogue: rt-def-hamiltonian-g-variety. -/
theorem gVarietyEquivComoduleAlgebra_coaction (G : Grp (CommAlgCat.{u} k)ᵒᵖ) (A : Type w)
    [CommRing A] [Algebra k A] :
    (∀ X : GVariety G A, (gVarietyEquivComoduleAlgebra G A X).coaction = X.coaction) ∧
      ∀ Y : ComoduleAlgebra k (FunctionAlgebra k G) A,
        ((gVarietyEquivComoduleAlgebra G A).symm Y).coaction = Y.coaction :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Agreement (1), every `H`: for any commutative Hopf algebra `H : Type u` over a field `k`, a
`ComoduleAlgebra k H A` is a `HopfAlgebra.GVariety` (notion qt-def-hamiltonian-g-space-multiplicative)
over `G_H = Spec H` (`specGrp k H`, Mathlib's `commHopfAlgCatEquivCogrpCommAlgCat`) with the same
coaction, in both directions. `ComoduleAlgebra` alone allows an `H` outside `k`'s universe, and
`GVariety` alone a commutative base ring.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1, unnumbered (point (i)).
Catalogue: rt-def-hamiltonian-g-variety. -/
theorem comoduleAlgebraEquivGVariety_coaction (H : Type u) [CommRing H] [HopfAlgebra k H]
    (A : Type w) [CommRing A] [Algebra k A] :
    (∀ X : GVariety (specGrp k H) A,
        ((comoduleAlgebraEquivGVariety H A X).coaction : A →ₐ[k] H ⊗[k] A) = X.coaction) ∧
      ∀ Y : ComoduleAlgebra k H A,
        ((comoduleAlgebraEquivGVariety H A).symm Y).coaction = Y.coaction :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- `Lie G` in the library's two realisations: this module's `tangentAtOne k (FunctionAlgebra k G)`
(`ξ (a b) = ε a ξ b + ε b ξ a`, inside `H →ₗ[k] k`) and `HopfAlgebra.TangentLieAlgebra k G`
(notion qt-con-tangent-lie-bialgebra-of-a-poisson-lie-group; `D (a b) = ε a D b + D a ε b`, inside
the convolution algebra `WithConv (FunctionAlgebra k G →ₗ[k] k)`) are the same `k`-module, through
`WithConv.toConv`/`WithConv.ofConv`; the two rules differ by commutativity of `k`. The notions
agree wherever both apply (`k` a field, `H : Type u`), every such `H` being
`FunctionAlgebra k (Spec H)` by Mathlib's `commHopfAlgCatEquivCogrpCommAlgCat` (at `specGrp k H`);
`TangentLieAlgebra` alone also allows a commutative base ring, `tangentAtOne` alone an `H` in
another universe.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1, unnumbered (point (i)).
Catalogue: rt-def-hamiltonian-g-variety. -/
def tangentAtOneEquiv (G : Grp (CommAlgCat.{u} k)ᵒᵖ) :
    tangentAtOne k (FunctionAlgebra k G) ≃ₗ[k] TangentLieAlgebra k G where
  toFun ξ := show tangentLieSubalgebra k G from ⟨WithConv.toConv ξ.1, fun a b => by
    change ξ.1 (a * b) = _ * ξ.1 b + ξ.1 a * _
    rw [(mem_tangentAtOne k _).1 ξ.2 a b, mul_comm (ξ.1 a)]⟩
  invFun D := ⟨WithConv.ofConv (show tangentLieSubalgebra k G from D).1,
    (mem_tangentAtOne k _).2 fun a b => by
      rw [(show tangentLieSubalgebra k G from D).2 a b]; ring⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Agreement (2): under `tangentAtOneEquiv`, this module's bracket `convBracket` (the convolution
commutator) is the Lie bracket of `HopfAlgebra.TangentLieAlgebra k G` (notion
qt-con-tangent-lie-bialgebra-of-a-poisson-lie-group, the convolution commutator in
`WithConv (FunctionAlgebra k G →ₗ[k] k)`). In particular, at `H = FunctionAlgebra k G`,
`convBracket` of two `ε`-derivations is again one (the closure proved for `TangentLieAlgebra`).
The notions agree wherever both apply (`k` a field, `H : Type u`), every such `H` being
`FunctionAlgebra k (Spec H)` by Mathlib's `commHopfAlgCatEquivCogrpCommAlgCat`
(`tangentAtOneEquiv_specGrp_convBracket`); `TangentLieAlgebra` alone also allows a commutative
base ring, `tangentAtOne` alone an `H` in another universe.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1, unnumbered (point (i)).
Catalogue: rt-def-hamiltonian-g-variety. -/
theorem tangentAtOneEquiv_convBracket (G : Grp (CommAlgCat.{u} k)ᵒᵖ)
    (ξ η : tangentAtOne k (FunctionAlgebra k G)) :
    ∃ h : convBracket k _ ξ η ∈ tangentAtOne k (FunctionAlgebra k G),
      tangentAtOneEquiv G ⟨_, h⟩ = ⁅tangentAtOneEquiv G ξ, tangentAtOneEquiv G η⁆ :=
  ⟨((tangentAtOneEquiv G).symm ⁅tangentAtOneEquiv G ξ, tangentAtOneEquiv G η⁆).2,
    (congrArg (tangentAtOneEquiv G) (Subtype.ext rfl)).trans
      ((tangentAtOneEquiv G).apply_symm_apply ⁅tangentAtOneEquiv G ξ, tangentAtOneEquiv G η⁆)⟩

/-- Agreement (2), every `H`: for any commutative Hopf algebra `H : Type u` over a field `k`,
`tangentAtOne k H` is `HopfAlgebra.TangentLieAlgebra k G_H` (notion
qt-con-tangent-lie-bialgebra-of-a-poisson-lie-group) for `G_H = Spec H` (`specGrp k H`, Mathlib's
`commHopfAlgCatEquivCogrpCommAlgCat`) by `tangentAtOneEquiv`, `convBracket k H` is carried to its
Lie bracket, and so `convBracket k H` of two `ε`-derivations of `H` is again one.
See more: ben-zvi-sakellaridis-venkatesh-relative, §1, unnumbered (point (i)).
Catalogue: rt-def-hamiltonian-g-variety. -/
theorem tangentAtOneEquiv_specGrp_convBracket (H : Type u) [CommRing H] [HopfAlgebra k H]
    (ξ η : tangentAtOne k H) :
    ∃ h : convBracket k H ξ η ∈ tangentAtOne k H,
      tangentAtOneEquiv (specGrp k H) ⟨_, h⟩ =
        ⁅tangentAtOneEquiv (specGrp k H) ξ, tangentAtOneEquiv (specGrp k H) η⁆ :=
  tangentAtOneEquiv_convBracket (specGrp k H) ξ η

end Agreement

section Anomaly

/-- `V` with `𝔾_m` acting through the single character `χ`. -/
def scalarRep (V : Type) [AddCommGroup V] [Module ℚ V] (χ : ℤ) : SplitTorusRep ℚ ℤ V where
  coaction := TensorProduct.mk ℚ _ V (AddMonoidAlgebra.single χ 1)
  counit_comp := by ext v; simp
  coassoc := by ext v; simp

variable (V : Type) [AddCommGroup V] [Module ℚ V]

/-- Every vector has weight `χ`. -/
theorem weightSpace_scalarRep_self (χ : ℤ) : (scalarRep V χ).weightSpace χ = ⊤ := by
  rw [SplitTorusRep.weightSpace, LinearMap.ker_eq_top]
  exact sub_self (TensorProduct.mk ℚ (AddMonoidAlgebra ℚ ℤ) V (AddMonoidAlgebra.single χ 1))

/-- No vector has a weight `χ' ≠ χ`. -/
theorem weightSpace_scalarRep_of_ne {χ χ' : ℤ} (h : χ' ≠ χ) :
    (scalarRep V χ).weightSpace χ' = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [SplitTorusRep.weightSpace, LinearMap.mem_ker] at hv
  simp only [scalarRep, LinearMap.sub_apply, TensorProduct.mk_apply, ← TensorProduct.sub_tmul] at hv
  let φ : Gm →ₗ[ℚ] ℚ := Finsupp.lapply χ ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap
  have hφ : ∀ c : ℤ, φ (LaurentPolynomial.T c) = Finsupp.single c (1 : ℚ) χ := fun _ => rfl
  have := congrArg ((TensorProduct.lid ℚ V).toLinearMap ∘ₗ LinearMap.rTensor V φ) hv
  simp only [map_sub, LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, map_zero] at this
  simpa [hφ, Finsupp.single_apply, h] using this

/-- The weights of `scalarRep V χ`: `χ`, `dim V` times. -/
theorem weightMultiset_scalarRep [FiniteDimensional ℚ V] (χ : ℤ) :
    (scalarRep V χ).weightMultiset = Module.finrank ℚ V • {SymmetricAlgebra.ι ℤ ℤ χ} := by
  rw [SplitTorusRep.weightMultiset, finsum_eq_single _ χ fun χ' h => by
    rw [weightSpace_scalarRep_of_ne V h]; simp, weightSpace_scalarRep_self, finrank_top]

/-- `e₂` of a weight repeated twice. -/
theorem esymm_two_nsmul {R : Type*} [CommRing R] (a : R) :
    (2 • ({a} : Multiset R)).esymm 2 = a * a := by
  simp [Multiset.esymm, two_nsmul, Multiset.singleton_add, Multiset.powersetCard_cons,
    Multiset.powersetCard_one]

/-- Degenerate case: the zero representation (the point) is anomaly-free, `c₂ = 0`.
Catalogue: rt-def-anomaly-vanishing-condition-bdf-22. -/
theorem isAnomalyFree_zero : (scalarRep (Fin 0 → ℚ) 1).IsAnomalyFree :=
  ⟨0, by
    simp [SplitTorusRep.secondChernClass, weightMultiset_scalarRep, Multiset.esymm]
    rfl⟩

/-- A line is anomaly-free: `c₂` of a one-dimensional representation is `0` (its `c₁ = χ` is not
even).
Catalogue: rt-def-anomaly-vanishing-condition-bdf-22. -/
theorem isAnomalyFree_line : (scalarRep ℚ 1).IsAnomalyFree :=
  ⟨0, by simp [SplitTorusRep.secondChernClass, weightMultiset_scalarRep, Multiset.esymm]⟩

/-- Non-instance: weight `1` with multiplicity `2` has `c₂ = x²`, not divisible by `2`.
Catalogue: rt-def-anomaly-vanishing-condition-bdf-22. -/
theorem not_isAnomalyFree_two : ¬ (scalarRep (Fin 2 → ℚ) 1).IsAnomalyFree := by
  rintro ⟨c, hc⟩
  rw [SplitTorusRep.secondChernClass, weightMultiset_scalarRep, Module.finrank_fin_fun,
    esymm_two_nsmul] at hc
  have := congrArg (SymmetricAlgebra.lift (Algebra.linearMap ℤ (ZMod 2))) hc
  simp only [map_mul, SymmetricAlgebra.lift_ι_apply, Algebra.linearMap_apply, map_one,
    map_ofNat] at this
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_mul] at this
  exact one_ne_zero this

/-- Weight `2` with multiplicity `2`: `c₂ = 4x² ≠ 0`, but `c₂ ≡ 0 mod 2`, so anomaly-free.
Catalogue: rt-def-anomaly-vanishing-condition-bdf-22. -/
theorem isAnomalyFree_two_weight_two : (scalarRep (Fin 2 → ℚ) 2).IsAnomalyFree := by
  refine ⟨2 * (SymmetricAlgebra.ι ℤ ℤ 1 * SymmetricAlgebra.ι ℤ ℤ 1), ?_⟩
  rw [SplitTorusRep.secondChernClass, weightMultiset_scalarRep, Module.finrank_fin_fun,
    esymm_two_nsmul]
  have : SymmetricAlgebra.ι ℤ ℤ 2 = SymmetricAlgebra.ι ℤ ℤ 1 + SymmetricAlgebra.ι ℤ ℤ 1 := by
    rw [← map_add]; rfl
  rw [this]; ring

/-- The coefficient of `t^c`: `k[ℤ] ⊗ W → W`, `t^a ⊗ w ↦ [a = c] w`. -/
def coeffAt (W : Type) [AddCommGroup W] [Module ℚ W] (c : ℤ) : Gm ⊗[ℚ] W →ₗ[ℚ] W :=
  (TensorProduct.lid ℚ W).toLinearMap ∘ₗ
    LinearMap.rTensor W (Finsupp.lapply c ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap)

theorem coeffAt_tmul (W : Type) [AddCommGroup W] [Module ℚ W] (c a : ℤ) (w : W) :
    coeffAt W c (AddMonoidAlgebra.single a 1 ⊗ₜ w) = if a = c then w else 0 := by
  simp only [coeffAt, LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul]
  change Finsupp.single a (1 : ℚ) c • w = _
  rw [Finsupp.single_apply]
  split_ifs <;> simp

/-- `W₁ × W₂` with `𝔾_m` acting on `W₁` by `t` and on `W₂` by `t⁻¹` (weights `1` and `-1`). -/
def pmRep (W₁ W₂ : Type) [AddCommGroup W₁] [Module ℚ W₁] [AddCommGroup W₂] [Module ℚ W₂] :
    SplitTorusRep ℚ ℤ (W₁ × W₂) where
  coaction := TensorProduct.mk ℚ Gm (W₁ × W₂) (AddMonoidAlgebra.single 1 1) ∘ₗ
      LinearMap.inl ℚ W₁ W₂ ∘ₗ LinearMap.fst ℚ W₁ W₂ +
    TensorProduct.mk ℚ Gm (W₁ × W₂) (AddMonoidAlgebra.single (-1) 1) ∘ₗ
      LinearMap.inr ℚ W₁ W₂ ∘ₗ LinearMap.snd ℚ W₁ W₂
  counit_comp := by ext v <;> simp
  coassoc := by ext v <;> simp [Prod.mk_zero_zero]

variable (W₁ W₂ : Type) [AddCommGroup W₁] [Module ℚ W₁] [AddCommGroup W₂] [Module ℚ W₂]

theorem pmRep_coaction (v : W₁ × W₂) : (pmRep W₁ W₂).coaction v =
    (AddMonoidAlgebra.single 1 1 : Gm) ⊗ₜ (v.1, 0) +
      (AddMonoidAlgebra.single (-1) 1 : Gm) ⊗ₜ (0, v.2) :=
  rfl

theorem mem_weightSpace_pmRep (χ : ℤ) (v : W₁ × W₂) : v ∈ (pmRep W₁ W₂).weightSpace χ ↔
    (AddMonoidAlgebra.single 1 1 : Gm) ⊗ₜ (v.1, 0) +
        (AddMonoidAlgebra.single (-1) 1 : Gm) ⊗ₜ (0, v.2) =
      (AddMonoidAlgebra.single χ 1 : Gm) ⊗ₜ[ℚ] v := by
  rw [SplitTorusRep.weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
    pmRep_coaction, TensorProduct.mk_apply]

/-- The weight-`1` space is `W₁`. -/
theorem weightSpace_pmRep_one :
    (pmRep W₁ W₂).weightSpace 1 = LinearMap.range (LinearMap.inl ℚ W₁ W₂) := by
  ext v
  rw [mem_weightSpace_pmRep, LinearMap.mem_range]
  constructor
  · intro h
    have := congrArg (coeffAt _ (-1)) h
    simp only [map_add, coeffAt_tmul] at this
    norm_num at this
    exact ⟨v.1, Prod.ext rfl (by simpa using this.symm)⟩
  · rintro ⟨w, rfl⟩
    simp [Prod.mk_zero_zero]

/-- The weight-`-1` space is `W₂`. -/
theorem weightSpace_pmRep_neg_one :
    (pmRep W₁ W₂).weightSpace (-1) = LinearMap.range (LinearMap.inr ℚ W₁ W₂) := by
  ext v
  rw [mem_weightSpace_pmRep, LinearMap.mem_range]
  constructor
  · intro h
    have := congrArg (coeffAt _ 1) h
    simp only [map_add, coeffAt_tmul] at this
    norm_num at this
    exact ⟨v.2, Prod.ext (by simpa using this.symm) rfl⟩
  · rintro ⟨w, rfl⟩
    simp [Prod.mk_zero_zero]

/-- No other weight occurs. -/
theorem weightSpace_pmRep_of_ne {χ : ℤ} (h1 : χ ≠ 1) (h2 : χ ≠ -1) :
    (pmRep W₁ W₂).weightSpace χ = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [mem_weightSpace_pmRep] at hv
  have := congrArg (coeffAt _ χ) hv
  simp only [map_add, coeffAt_tmul, if_neg h1.symm, if_neg h2.symm] at this
  simpa using this.symm

/-- The weights of `pmRep W₁ W₂`: `1`, `dim W₁` times, and `-1`, `dim W₂` times. -/
theorem weightMultiset_pmRep [FiniteDimensional ℚ W₁] [FiniteDimensional ℚ W₂] :
    (pmRep W₁ W₂).weightMultiset = Module.finrank ℚ W₁ • {SymmetricAlgebra.ι ℤ ℤ 1} +
      Module.finrank ℚ W₂ • {SymmetricAlgebra.ι ℤ ℤ (-1)} := by
  rw [SplitTorusRep.weightMultiset, finsum_eq_sum_of_support_subset _ (s := {1, -1}) ?_,
    Finset.sum_pair (by decide), weightSpace_pmRep_one, weightSpace_pmRep_neg_one,
    LinearMap.finrank_range_of_inj LinearMap.inl_injective,
    LinearMap.finrank_range_of_inj LinearMap.inr_injective]
  intro χ hχ
  by_contra h
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] at h
  rw [Function.mem_support, weightSpace_pmRep_of_ne _ _ h.1 h.2, finrank_bot, zero_smul] at hχ
  exact hχ rfl

/-- Test, the source's example (BZSV Definition 5.1.12, [BDF+22]): the standard representation
of `Sp(2) = SL₂` on `ℚ²`, restricted to its maximal torus `T_sc = 𝔾_m` (weights `1` and `-1`),
has `c₂ = -x²` and is not anomaly-free.
Catalogue: rt-def-anomaly-vanishing-condition-bdf-22. -/
theorem not_isAnomalyFree_sp_two : ¬ (pmRep ℚ ℚ).IsAnomalyFree := by
  rintro ⟨c, hc⟩
  rw [SplitTorusRep.secondChernClass, weightMultiset_pmRep, Module.finrank_self, one_nsmul,
    one_nsmul, Multiset.singleton_add] at hc
  have := congrArg (SymmetricAlgebra.lift (Algebra.linearMap ℤ (ZMod 2))) hc
  simp [Multiset.esymm, Multiset.powersetCard_one, SymmetricAlgebra.lift_ι_apply] at this
  rw [map_ofNat, show (2 : ZMod 2) = 0 from rfl, zero_mul] at this
  exact one_ne_zero (neg_eq_zero.mp this)

/-- Test, the source's example: the double `V ⊕ V` of the standard representation of `Sp(2)`
(weights `1, 1, -1, -1` on `ℚ⁴`) has `c₂ = -2x²` and is anomaly-free.
Catalogue: rt-def-anomaly-vanishing-condition-bdf-22. -/
theorem isAnomalyFree_sp_two_double : (pmRep (Fin 2 → ℚ) (Fin 2 → ℚ)).IsAnomalyFree := by
  refine ⟨-(SymmetricAlgebra.ι ℤ ℤ 1 * SymmetricAlgebra.ι ℤ ℤ 1), ?_⟩
  rw [SplitTorusRep.secondChernClass, weightMultiset_pmRep, Module.finrank_fin_fun, two_nsmul,
    two_nsmul, Multiset.singleton_add, Multiset.singleton_add]
  have : SymmetricAlgebra.ι ℤ ℤ (-1) = -SymmetricAlgebra.ι ℤ ℤ 1 := map_neg _ _
  rw [this]
  simp [Multiset.esymm, Multiset.powersetCard_one]
  ring

end Anomaly

section Sheaves

variable {C : Type*} [Category C] [CartesianMonoidalCategory C]

/-- Non-instance: the Whittaker period sheaf is twisted. With `Bun_{HU} = Bun_G × Bun_H = G_a`
and `π = id`, it is `L_ψ` itself, not the constant sheaf.
Catalogue: rt-con-whittaker-period-sheaf-p-uzg. -/
theorem whittakerPeriodSheaf_not_const (F : ShriekSheafFormalism C) {Ga : C} [AddMonObj Ga]
    (L : F.NontrivialCharacterSheaf Ga) :
    IsEmpty (F.whittakerPeriodSheaf (𝟙 (Ga ⊗ 𝟙_ C)) (ρ_ Ga).hom L ≅ 𝟙_ (F.D (Ga ⊗ 𝟙_ C))) := by
  refine ⟨fun e => L.nontrivial.false ?_⟩
  have e1 : (F.pull (ρ_ Ga).hom).obj L.obj ≅ 𝟙_ _ := ((F.pushShriekId _).app _).symm ≪≫ e
  exact ((F.pullId Ga).app L.obj).symm ≪≫ eqToIso (by rw [Iso.inv_hom_id]) ≪≫
    (F.pullComp (ρ_ Ga).inv (ρ_ Ga).hom).app L.obj ≪≫ (F.pull (ρ_ Ga).inv).mapIso e1 ≪≫
    (Functor.Monoidal.εIso (F.pull (ρ_ Ga).inv)).symm

/-- Degenerate case: for the zero twisting `Bun_{HU} → pt → G_a` the Whittaker period sheaf is
the untwisted `π_! ℚ_ℓ`.
Catalogue: rt-con-whittaker-period-sheaf-p-uzg. -/
theorem whittakerPeriodSheaf_zero (F : ShriekSheafFormalism C) {Ga : C} [AddMonObj Ga]
    (L : F.NontrivialCharacterSheaf Ga) {BunHU BunG BunH : C} (π : BunHU ⟶ BunG ⊗ BunH) :
    Nonempty (F.whittakerPeriodSheaf π (toUnit BunHU ≫ AddMonObj.zero) L ≅
      (F.pushShriek π).obj (𝟙_ _)) :=
  ⟨(F.pushShriek π).mapIso ((F.pullComp _ _).app L.obj ≪≫
    (F.pull (toUnit BunHU)).mapIso L.zeroIso ≪≫ (Functor.Monoidal.εIso _).symm)⟩

/-- An untwisted polarization (`ev` through the zero of `G_a`) has period sheaf `π_! ℚ_ℓ`, the
period sheaf of `X`.
Catalogue: rt-def-automorphic-quantization. -/
theorem periodSheaf_untwisted (F : ShriekSheafFormalism C) {Ga BunG : C} [AddMonObj Ga]
    (L : F.NontrivialCharacterSheaf Ga) (P : TwistedPolarization BunG Ga)
    (h : P.ev = toUnit P.BunGX ≫ AddMonObj.zero) :
    Nonempty (P.periodSheaf F L ≅ (F.pushShriek P.proj).obj (𝟙_ _)) :=
  ⟨(F.pushShriek P.proj).mapIso (eqToIso (by rw [h]) ≪≫ (F.pullComp _ _).app L.obj ≪≫
    (F.pull _).mapIso L.zeroIso ≪≫ (Functor.Monoidal.εIso _).symm)⟩

/-- Non-instance: the period sheaf sees the twisting. For `Bun_G^X = Bun_G = G_a` (as
`G_a × pt`), `π = id` and `ev` the projection, it is `L_ψ`, not the constant sheaf.
Catalogue: rt-def-automorphic-quantization. -/
theorem periodSheaf_not_const (F : ShriekSheafFormalism C) {Ga : C} [AddMonObj Ga]
    (L : F.NontrivialCharacterSheaf Ga) :
    IsEmpty ((⟨Ga ⊗ 𝟙_ C, 𝟙 _, (ρ_ Ga).hom⟩ : TwistedPolarization (Ga ⊗ 𝟙_ C) Ga).periodSheaf F L ≅
      𝟙_ (F.D (Ga ⊗ 𝟙_ C))) := by
  refine ⟨fun e => L.nontrivial.false ?_⟩
  have e1 : (F.pull (ρ_ Ga).hom).obj L.obj ≅ 𝟙_ _ := ((F.pushShriekId _).app _).symm ≪≫ e
  exact ((F.pullId Ga).app L.obj).symm ≪≫ eqToIso (by rw [Iso.inv_hom_id]) ≪≫
    (F.pullComp (ρ_ Ga).inv (ρ_ Ga).hom).app L.obj ≪≫ (F.pull (ρ_ Ga).inv).mapIso e1 ≪≫
    (Functor.Monoidal.εIso (F.pull (ρ_ Ga).inv)).symm

end Sheaves

namespace SheafModel

open ShriekSheafFormalism

/-- An additive monoid `M` as an additive monoid object of `Type`. -/
local instance addMonObjOfAddMonoid (M : Type) [AddMonoid M] : AddMonObj M where
  zero := ↾fun _ => 0
  add := ↾fun p => p.1 + p.2
  zero_add := by ext ⟨_, x⟩; exact zero_add x
  add_zero := by ext ⟨x, _⟩; exact add_zero x
  add_assoc := by ext ⟨⟨x, y⟩, z⟩; exact _root_.add_assoc x y z

/-- An object of the model over `X`: a degree `ofAdd d` and a trace function. -/
abbrev Model (X : Type) : Type := Multiplicative ℤ × (X → ℚ)

/-- `f^*` in the model, `(d, φ) ↦ (d, φ ∘ f)`, as a monoid map. -/
def modelPull {X Y : Type} (f : X ⟶ Y) : Model Y →* Model X :=
  (MonoidHom.id _).prodMap (MonoidHom.pi fun x => Pi.evalMonoidHom (fun _ : Y => ℚ) (f x))

/-- The shift `[n]` of the model, `(ofAdd d, φ) ↦ (ofAdd (d − n), φ)`. -/
def modelShift (X : Type) : ShiftMkCore (Discrete (Model X)) ℤ where
  F n := Discrete.functor fun p => ⟨(Multiplicative.ofAdd (-n) * p.1, p.2)⟩
  zero := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext
    (show Multiplicative.ofAdd (-(0 : ℤ)) * p.as.1 = p.as.1 by simp) rfl))
  add n m := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext
    (show Multiplicative.ofAdd (-(n + m)) * p.as.1 =
        Multiplicative.ofAdd (-m) * (Multiplicative.ofAdd (-n) * p.as.1) by
      rw [← mul_assoc, ← ofAdd_add, neg_add, add_comm]) rfl))
  assoc_hom_app _ _ _ _ := Subsingleton.elim _ _
  zero_add_hom_app _ _ := Subsingleton.elim _ _
  add_zero_hom_app _ _ := Subsingleton.elim _ _

/-- The function-level model of a sheaf formalism on finite sets (sheaf–function dictionary):
`D(X)` is degrees and trace functions, `⊗` adds degrees and multiplies functions, `f^*`
precomposes, `f_!` sums over the fibres. -/
def model : ShriekSheafFormalism (Type) where
  D X := Discrete (Model X)
  hasShift X := hasShiftMk _ _ (modelShift X)
  pull f := Discrete.monoidalFunctor (modelPull f)
  pushShriek f := Discrete.functor fun p => ⟨(p.1, fun y => ∑ᶠ x ∈ {x | f x = y}, p.2 x)⟩
  pullId _ := Discrete.natIso fun _ => Iso.refl _
  pullComp _ _ := Discrete.natIso fun _ => Iso.refl _
  pushShriekId _ := Discrete.natIso fun p => eqToIso (Discrete.ext (Prod.ext rfl
    (funext fun y => by simp)))

/-- The additive character `ψ(x) = (−1)^x` of `𝔽₂`. -/
def psi : Fin 2 → ℚ := fun x => if x = 0 then 1 else -1

theorem psi_add (a b : Fin 2) : psi (a + b) = psi a * psi b := by
  fin_cases a <;> fin_cases b
  all_goals norm_num [psi]
  all_goals rfl

/-- The Artin–Schreier sheaf `L_ψ` on `G_a = 𝔽₂` in the model. -/
def psiSheaf : model.NontrivialCharacterSheaf (Fin 2) where
  obj := (⟨(1, psi)⟩ : Discrete _)
  addIso := eqToIso (Discrete.ext (Prod.ext (mul_one 1).symm (funext fun p =>
    show psi (p.1 + p.2) = psi p.1 * psi p.2 from psi_add p.1 p.2)))
  zeroIso := eqToIso (Discrete.ext (Prod.ext rfl (funext fun _ => rfl)))
  nontrivial := ⟨fun e => by
    have h := congrFun (congrArg _root_.Prod.snd (Discrete.eq_of_hom e.hom)) 1
    change psi 1 = 1 at h
    norm_num [psi] at h⟩

/-- The projection `π = pr₁ : 𝔽₂ × 𝔽₂ → 𝔽₂`. -/
def proj : Fin 2 ⊗ Fin 2 ⟶ Fin 2 := ↾fun p => p.1

/-- The twisting `ev(x, a) = xa`. -/
def ev : Fin 2 ⊗ Fin 2 ⟶ Fin 2 := ↾fun p => p.1 * p.2

/-- The period sheaf `2 δ₀` on `𝔽₂`, in degree `0`. -/
def periodSheaf : model.D (Fin 2) := (⟨(1, fun x => if x = 0 then 2 else 0)⟩ : Discrete _)

theorem pushShriek_pull_psi :
    (model.pushShriek proj).obj ((model.pull ev).obj psiSheaf.obj) = periodSheaf := by
  refine Discrete.ext (Prod.ext rfl (funext fun y => ?_))
  change ∑ᶠ p ∈ {p : Fin 2 × Fin 2 | p.1 = y}, psi (p.1 * p.2) = if y = 0 then 2 else 0
  rw [finsum_mem_def, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  fin_cases y <;> norm_num [Fin.sum_univ_two, Set.indicator, psi]

end SheafModel

attribute [local instance] SheafModel.addMonObjOfAddMonoid

open SheafModel in
/-- A twisted polarization datum over `Bun_G = 𝔽₂` with `G_a = 𝔽₂`, in the category of types:
`Bun_G^X = 𝔽₂ × 𝔽₂`, `π = pr₁`, `ev(x, a) = xa` (the pairing). In the function-level sheaf
formalism its period sheaf `π_!ev^*L_ψ`, `ψ(x) = (-1)^x`, is `2 δ₀`
(`pairingQuantization_periodSheaf`). -/
def pairingQuantization : TwistedPolarization (Fin 2) (Fin 2) where
  BunGX := Fin 2 ⊗ Fin 2
  proj := proj
  ev := ev

open SheafModel in
/-- The period sheaf of `pairingQuantization` is `2 δ₀`. -/
theorem pairingQuantization_periodSheaf :
    pairingQuantization.periodSheaf model psiSheaf = periodSheaf :=
  pushShriek_pull_psi

end RelativeAnomalySanity

end
