import Canon.AlgebraicGeometry.Stack.LocalSystem.Moduli
import Canon.RepresentationTheory.GeometricLanglands.Oper.Basic
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Basis.Basic
import Mathlib.Algebra.Lie.Killing
import Mathlib.CategoryTheory.Groupoid
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

noncomputable section

universe u v w

open PowerSeries CategoryTheory TensorProduct

namespace ComplementaryLemmas

variable {k 𝔤 S S' : Type*} [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤] [CommRing S] [CommRing S']
  [Algebra k S] [Algebra k S']

/-- The map `φ ⊗ 𝔤` is linear over `φ : S → S'`. -/
theorem rTensor_smul (φ : S →ₐ[k] S') (s : S) (x : S ⊗[k] 𝔤) :
    φ.toLinearMap.rTensor 𝔤 (s • x) = φ s • φ.toLinearMap.rTensor 𝔤 x := by
  induction x with
  | zero => simp only [smul_zero, map_zero]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | tmul r x => simp only [smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, map_mul]

variable (𝔤) in
/-- The endomorphism of `S' ⊗ 𝔤` that an endomorphism of `S ⊗ 𝔤` induces along `φ : S → S'`. -/
def endMap (φ : S →ₐ[k] S') (g : Module.End S (S ⊗[k] 𝔤)) : Module.End S' (S' ⊗[k] 𝔤) :=
  LinearMap.liftBaseChange S'
    (φ.toLinearMap.rTensor 𝔤 ∘ₗ g.restrictScalars k ∘ₗ TensorProduct.mk k S 𝔤 1)

/-- The induced endomorphism is compatible with `S ⊗ 𝔤 → S' ⊗ 𝔤`. -/
theorem endMap_apply (φ : S →ₐ[k] S') (g : Module.End S (S ⊗[k] 𝔤)) (x : S ⊗[k] 𝔤) :
    endMap 𝔤 φ g (φ.toLinearMap.rTensor 𝔤 x) = φ.toLinearMap.rTensor 𝔤 (g x) := by
  induction x with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul s x =>
    have : s ⊗ₜ[k] x = s • (1 ⊗ₜ[k] x) := by rw [smul_tmul', smul_eq_mul, mul_one]
    rw [LinearMap.rTensor_tmul, endMap, LinearMap.liftBaseChange_tmul, this, map_smul, rTensor_smul]
    rfl

variable (𝔤) in
/-- The automorphism of `S' ⊗ 𝔤` that an automorphism of `S ⊗ 𝔤` induces along `φ : S → S'`. -/
def autMap (φ : S →ₐ[k] S') : LinearMap.GeneralLinearGroup S (S ⊗[k] 𝔤) →*
    LinearMap.GeneralLinearGroup S' (S' ⊗[k] 𝔤) :=
  Units.map
    { toFun := endMap 𝔤 φ
      map_one' := by
        ext x
        simp only [endMap, AlgebraTensorModule.curry_apply, curry_apply,
          LinearMap.liftBaseChange_tmul, LinearMap.coe_comp, Function.comp_apply, mk_apply,
          LinearMap.coe_restrictScalars, Module.End.one_apply, LinearMap.rTensor_tmul,
          AlgHom.toLinearMap_apply, map_one, one_smul]
      map_mul' g h := by
        ext x
        have := endMap_apply φ g (h (1 ⊗ₜ x))
        rw [← endMap_apply φ h] at this
        simpa [endMap] using this.symm }

/-- An element of `S ⊗ 𝔤` that commutes with everything is zero, for `𝔤` semisimple. -/
theorem eq_zero_of_forall_lie {k 𝔤 S : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [CommRing S]
    [Algebra k S] [FiniteDimensional k 𝔤] [LieAlgebra.IsKilling k 𝔤] (x : S ⊗[k] 𝔤)
    (hx : ∀ y : S ⊗[k] 𝔤, ⁅x, y⁆ = 0) : x = 0 := by
  let β := Module.finBasis k 𝔤
  let f : 𝔤 →ₗ[k] (Fin (Module.finrank k 𝔤) → 𝔤) :=
    LinearMap.pi fun j => (LieModule.toEnd k 𝔤 𝔤 : 𝔤 →ₗ[k] Module.End k 𝔤).flip (β j)
  have hf : LinearMap.ker f = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun m hm => ?_
    have h0 : LieAlgebra.ad k 𝔤 m = 0 := β.ext fun j => congrFun hm j
    have : m ∈ LieAlgebra.center k 𝔤 := (LieModule.mem_maxTrivSubmodule ..).2 fun y => by
      rw [← lie_skew, ← LieAlgebra.ad_apply (R := k), h0, LinearMap.zero_apply, neg_zero]
    rwa [LieAlgebra.center_eq_bot] at this
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective hf
  have key (x : S ⊗[k] 𝔤) :
      ∑ j, (r ∘ₗ LinearMap.single k _ j).lTensor S ⁅x, (1 : S) ⊗ₜ[k] β j⁆ = x := by
    induction x with
    | zero => simp only [zero_lie, map_zero, Finset.sum_const_zero]
    | add x y hx hy =>
      conv_rhs => rw [← hx, ← hy]
      simp only [add_lie, map_add, Finset.sum_add_distrib]
    | tmul s x =>
      simp only [LieAlgebra.ExtendScalars.bracket_tmul, mul_one, LinearMap.lTensor_tmul, ← tmul_sum]
      congr 1
      have h1 := LinearMap.congr_fun hr x
      rw [LinearMap.comp_apply, ← Finset.univ_sum_single (f x), map_sum] at h1
      exact h1
  rw [← key x]
  exact Finset.sum_eq_zero fun j _ => by rw [hx, map_zero]

variable (k) in
/-- The value `R⟦t⟧ → R` at `t = 0`. -/
def atZero (R : Type*) [CommRing R] [Algebra k R] : R⟦X⟧ →ₐ[k] R :=
  AlgHom.mk' constantCoeff fun c x => by
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
    rfl

/-- The connection `∇_{t∂_t} = t∂_t + A(t)` on the trivial bundle `R⟦t⟧ ⊗ 𝔤`. -/
def eulerConnection {k 𝔤 R : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [CommRing R]
    [Algebra k R] (A : R⟦X⟧ ⊗[k] 𝔤) : Module.End k (R⟦X⟧ ⊗[k] 𝔤) :=
  (((X : R⟦X⟧) • d⁄dX R : Derivation R R⟦X⟧ R⟦X⟧).toLinearMap.restrictScalars k).rTensor 𝔤 +
    LieModule.toEnd k (R⟦X⟧ ⊗[k] 𝔤) (R⟦X⟧ ⊗[k] 𝔤) A

end ComplementaryLemmas

open ComplementaryLemmas

section Arc

/-- The Lie algebra `𝔤` of a semisimple group `G` of adjoint type over a field `k` of characteristic
zero, by Chevalley generators `h_i`, `e_i`, `f_i`: the `h_i` and `e_i` generate the Borel subalgebra
`𝔟`, and `f_i` lies in the root space `𝔤_{-α_i}` of the negative of a simple root. The group `G` and
its Borel subgroup `B` are not further data: `BorelGaugeDatum.arcBorel` reads `B` off `𝔤`.
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.9, unnumbered.
Catalogue: rt-def-oper-lambda-nilpotent-singularity. -/
structure BorelGaugeDatum (ι : Type*) [Finite ι] {k 𝔤 : Type*} [Field k] [CharZero k] [LieRing 𝔤]
    [LieAlgebra k 𝔤] (H : LieSubalgebra k 𝔤) extends LieAlgebra.Basis ι H where
  /-- `𝔤` has finite dimension. -/
  finiteDimensional : FiniteDimensional k 𝔤
  /-- `𝔤` is semisimple. -/
  isKilling : LieAlgebra.IsKilling k 𝔤

variable {ι k 𝔤 : Type*} [Fintype ι] [Field k] [CharZero k] [LieRing 𝔤] [LieAlgebra k 𝔤]
  {H : LieSubalgebra k 𝔤} (D : BorelGaugeDatum ι H)

namespace BorelGaugeDatum

/-- The Borel subalgebra `𝔟 ⊆ 𝔤`.
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.9, unnumbered.
Catalogue: rt-def-oper-lambda-nilpotent-singularity. -/
def borel : LieSubalgebra k 𝔤 :=
  LieSubalgebra.lieSpan k 𝔤 (Set.range D.h ∪ Set.range D.e)

/-- The points `B(S)` of the Borel subgroup `B` of the group `G` of adjoint type, for a `k`-algebra
`S`: the automorphisms of the Lie algebra `S ⊗ 𝔤` that preserve `S ⊗ 𝔟` and, modulo `S ⊗ 𝔟`, the
line of each `f_i`. (Locally on `Spec S`, an automorphism that preserves `S ⊗ 𝔟` is an element of
`B(S)` followed by a symmetry of the Dynkin diagram.)
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.9, unnumbered.
Catalogue: rt-def-oper-lambda-nilpotent-singularity. -/
def arcBorel (S : Type*) [CommRing S] [Algebra k S] :
    Subgroup (LinearMap.GeneralLinearGroup S (S ⊗[k] 𝔤)) where
  carrier := {g | (∀ x y, g.1 ⁅x, y⁆ = ⁅g.1 x, g.1 y⁆) ∧
    (∀ x, g.1 x ∈ D.borel.toSubmodule.baseChange S ↔ x ∈ D.borel.toSubmodule.baseChange S) ∧
    ∀ i, ∃ c : Sˣ, g.1 (1 ⊗ₜ D.f i) - (c : S) ⊗ₜ D.f i ∈ D.borel.toSubmodule.baseChange S}
  one_mem' := ⟨fun _ _ => rfl, fun _ => Iff.rfl, fun _ => ⟨1, by
    rw [Units.val_one, Units.val_one, Module.End.one_apply, sub_self]
    exact zero_mem _⟩⟩
  mul_mem' := by
    intro g h hg hh
    refine ⟨fun x y => ?_, fun x => (hg.2.1 _).trans (hh.2.1 x), fun i => ?_⟩
    · rw [Units.val_mul, Module.End.mul_apply, hh.1, hg.1]
      rfl
    · obtain ⟨c, hc⟩ := hg.2.2 i
      obtain ⟨c', hc'⟩ := hh.2.2 i
      refine ⟨c' * c, ?_⟩
      have := add_mem ((hg.2.1 _).2 hc') (Submodule.smul_mem _ (c' : S) hc)
      have h1 : (c' : S) ⊗ₜ[k] D.f i = (c' : S) • (1 ⊗ₜ D.f i) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      rwa [map_sub, h1, map_smul, smul_sub, sub_add_sub_cancel, smul_tmul', smul_eq_mul] at this
  inv_mem' := by
    intro g hg
    have hi (x) : g.1 (g⁻¹.1 x) = x := LinearMap.congr_fun g.mul_inv x
    have hi' (x) : g⁻¹.1 (g.1 x) = x := LinearMap.congr_fun g.inv_mul x
    refine ⟨fun x y => ?_, fun x => ?_, fun i => ?_⟩
    · conv_lhs => rw [← hi x, ← hi y, ← hg.1, hi']
    · rw [← hg.2.1, hi]
    · obtain ⟨c, hc⟩ := hg.2.2 i
      refine ⟨c⁻¹, ?_⟩
      rw [← hg.2.1, map_sub, hi]
      have := Submodule.smul_mem _ (-(↑c⁻¹ : S)) hc
      have h1 : (↑c⁻¹ : S) ⊗ₜ[k] D.f i = (↑c⁻¹ : S) • (1 ⊗ₜ D.f i) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      rwa [neg_smul, smul_sub, neg_sub, smul_tmul', smul_eq_mul, Units.inv_mul, ← map_smul, ← h1]
        at this

end BorelGaugeDatum

/-- A connection of the form (2.9) over a `k`-algebra `R`, without the condition on its residue: the
series `φ_i(t)` and `q(t)` in `t∇_{∂_t} = t∂_t + Σ_i t^{d_i} φ_i(t) f_i + q(t)`.
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.9, unnumbered.
Catalogue: rt-def-oper-lambda-nilpotent-singularity. -/
structure ComplementaryLemmas.OperForm (R : Type*) [CommRing R] [Algebra k R] (d : ι → ℕ) where
  /-- The coefficients `φ_i(t)` of the `t^{d_i} f_i`. -/
  φ : ι → R⟦X⟧
  /-- `φ_i(0)` is a unit. -/
  isUnit_φ (i : ι) : IsUnit (constantCoeff (φ i))
  /-- The `𝔟`-valued part `q(t)`. -/
  q : R⟦X⟧ ⊗[k] 𝔤
  /-- `q ∈ 𝔟 ⊗ R⟦t⟧`. -/
  q_mem : q ∈ D.borel.toSubmodule.baseChange R⟦X⟧

namespace BorelGaugeDatum

section

variable {D} {R : Type*} [CommRing R] [Algebra k R] {d : ι → ℕ}

/-- `t∇_{∂_t} - t∂_t = Σ_i t^{d_i} φ_i(t) f_i + q(t)` for the connection (2.9).
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.9, unnumbered.
Catalogue: rt-def-oper-lambda-nilpotent-singularity. -/
def operMatrix (F : OperForm D R d) : R⟦X⟧ ⊗[k] 𝔤 :=
  ∑ i, (X ^ d i * F.φ i) ⊗ₜ D.f i + F.q

variable (D) in
/-- `t∂_t + A'` is the transform of `t∂_t + A` by a gauge transformation `g ∈ B(R⟦t⟧)`, that is,
`A' = g A - (t∂_t g) g⁻¹`.
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.9, unnumbered.
Catalogue: rt-def-oper-lambda-nilpotent-singularity. -/
def GaugeRel (A A' : R⟦X⟧ ⊗[k] 𝔤) : Prop :=
  ∃ g ∈ D.arcBorel R⟦X⟧, ∀ x, g.1 (eulerConnection A x) = eulerConnection A' (g.1 x)

end

variable (R : Type*) [CommRing R] [Algebra k R] (d : ι → ℕ)

/-- A connection (2.9): `φ_i(0)` units, `q ∈ 𝔟 ⊗ R⟦t⟧`, and `A(0) = Σ_{j∈J} φ_j(0) f_j + q(0)`
nilpotent (over reduced `R`: its image in `𝔪_J` is nilpotent).
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.9, unnumbered.
Catalogue: rt-def-oper-lambda-nilpotent-singularity. -/
structure LambdaNilpForm [IsReduced R] extends OperForm D R d where
  /-- The residue `A(0) = Σ_{j∈J} φ_j(0) f_j + q(0)` is nilpotent. -/
  isNilpotent_residue :
    IsNilpotent (LieAlgebra.ad R (R ⊗[k] 𝔤)
      ((atZero k R).toLinearMap.rTensor 𝔤 (operMatrix toOperForm)))

/-- `Op^{λ̌,nilp}_𝔤(R)`, for a reduced `k`-algebra `R`: the connections (2.9) modulo gauge
transformations by `B(R⟦t⟧)`, where `B` is the Borel subgroup of the group of adjoint type. The case
`d = 1` is `Op^nilp_𝔤`.
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.9, unnumbered.
Catalogue: rt-def-oper-lambda-nilpotent-singularity. -/
def LambdaNilpOper [IsReduced R] : Type _ :=
  Quot fun F F' : D.LambdaNilpForm R d =>
    D.GaugeRel (operMatrix F.toOperForm) (operMatrix F'.toOperForm)

/-- `O_J ⊆ 𝔭_J`: nilpotent `Σ_{j∈J} c_j f_j + q`, `c_j` units, `q ∈ 𝔟`; `O_∅ = 𝔫`.
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.9, unnumbered.
Catalogue: rt-con-smooth-residue-map-res-lambda-nilp. -/
def residueLocus [IsReduced R] : Set (R ⊗[k] 𝔤) :=
  {x | IsNilpotent (LieAlgebra.ad R (R ⊗[k] 𝔤) x) ∧ ∃ c : ι → R, (∀ i, d i = 0 → IsUnit (c i)) ∧
    (∀ i, d i ≠ 0 → c i = 0) ∧ x - ∑ i, c i ⊗ₜ D.f i ∈ D.borel.toSubmodule.baseChange R}

/-- The points of `O_J/B`: `O_J` modulo the adjoint action of `B(R)`.
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.9, unnumbered.
Catalogue: rt-con-smooth-residue-map-res-lambda-nilp. -/
def ResidueQuotient [IsReduced R] : Type _ :=
  Quot fun x y : D.residueLocus R d => ∃ g ∈ D.arcBorel R, g.1 (x : R ⊗[k] 𝔤) = y

section

variable {S S' : Type*} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']

/-- The map `φ ⊗ 𝔤` sends `S ⊗ 𝔟` to `S' ⊗ 𝔟`. -/
theorem rTensor_mem (φ : S →ₐ[k] S') {x : S ⊗[k] 𝔤} (hx : x ∈ D.borel.toSubmodule.baseChange S) :
    φ.toLinearMap.rTensor 𝔤 x ∈ D.borel.toSubmodule.baseChange S' := by
  rw [Submodule.baseChange_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    exact Submodule.tmul_mem_baseChange_of_mem _ hy
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul s x _ hx => rw [rTensor_smul]; exact Submodule.smul_mem _ _ hx

/-- `B` is a functor: `S → S'` induces `B(S) → B(S')`. -/
theorem autMap_mem (φ : S →ₐ[k] S') {g : LinearMap.GeneralLinearGroup S (S ⊗[k] 𝔤)}
    (hg : g ∈ D.arcBorel S) : autMap 𝔤 φ g ∈ D.arcBorel S' := by
  have h1 (g : LinearMap.GeneralLinearGroup S (S ⊗[k] 𝔤)) (x : S ⊗[k] 𝔤) :
      (autMap 𝔤 φ g).1 (φ.toLinearMap.rTensor 𝔤 x) = φ.toLinearMap.rTensor 𝔤 (g.1 x) :=
    endMap_apply φ g.1 x
  have h2 {g : LinearMap.GeneralLinearGroup S (S ⊗[k] 𝔤)} (hg : g ∈ D.arcBorel S) (x : S' ⊗[k] 𝔤)
      (hx : x ∈ D.borel.toSubmodule.baseChange S') :
      (autMap 𝔤 φ g).1 x ∈ D.borel.toSubmodule.baseChange S' := by
    rw [Submodule.baseChange_eq_span] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      have := D.rTensor_mem φ ((hg.2.1 (1 ⊗ₜ y)).2 (Submodule.tmul_mem_baseChange_of_mem _ hy))
      rwa [← h1, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one] at this
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul s x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  refine ⟨fun x y => ?_, fun x => ⟨fun hx => ?_, h2 hg x⟩, fun i => ?_⟩
  · have h3 (u v : S ⊗[k] 𝔤) : φ.toLinearMap.rTensor 𝔤 ⁅u, v⁆ =
        ⁅φ.toLinearMap.rTensor 𝔤 u, φ.toLinearMap.rTensor 𝔤 v⁆ :=
      (LieAlgebra.ExtendScalars.map φ (LieHom.id (R := k) (L₁ := 𝔤))).map_lie u v
    have h4 (s : S') (a : 𝔤) : (autMap 𝔤 φ g).1 (s ⊗ₜ a) =
        s • φ.toLinearMap.rTensor 𝔤 (g.1 (1 ⊗ₜ a)) := by
      rw [← h1, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one, ← map_smul, smul_tmul',
        smul_eq_mul, mul_one]
    induction x with
    | zero => simp only [zero_lie, map_zero]
    | add x y hx hy => rw [add_lie, map_add, hx, hy, map_add, add_lie]
    | tmul s a =>
      induction y with
      | zero => simp only [lie_zero, map_zero]
      | add x y hx hy => rw [lie_add, map_add, hx, hy, map_add, lie_add]
      | tmul t b =>
        have h5 := hg.1 (1 ⊗ₜ a) (1 ⊗ₜ b)
        rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one] at h5
        rw [LieAlgebra.ExtendScalars.bracket_tmul, h4, h4, h4, h5, h3, smul_lie, lie_smul,
          smul_smul]
  · have := h2 (inv_mem hg) _ hx
    rw [map_inv] at this
    rwa [← Module.End.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Module.End.one_apply] at this
  · obtain ⟨c, hc⟩ := hg.2.2 i
    refine ⟨Units.map φ c, ?_⟩
    have := D.rTensor_mem φ hc
    rwa [map_sub, ← h1, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      map_one] at this

end

variable {R} in
/-- At `t = 0` a gauge transformation acts by conjugation. -/
theorem exists_residue_eq {A A' : R⟦X⟧ ⊗[k] 𝔤} (h : D.GaugeRel A A') : ∃ g ∈ D.arcBorel R,
    g.1 ((atZero k R).toLinearMap.rTensor 𝔤 A) = (atZero k R).toLinearMap.rTensor 𝔤 A' := by
  obtain ⟨g, hg, h⟩ := h
  have := D.finiteDimensional
  have := D.isKilling
  have hg' := D.autMap_mem (atZero k R) hg
  refine ⟨_, hg', ?_⟩
  set ev := (atZero k R).toLinearMap.rTensor 𝔤
  have h0 (x : R⟦X⟧ ⊗[k] 𝔤) : (autMap 𝔤 (atZero k R) g).1 (ev x) = ev (g.1 x) :=
    endMap_apply _ g.1 x
  have h1 (A x : R⟦X⟧ ⊗[k] 𝔤) : ev (eulerConnection A x) = ⁅ev A, ev x⁆ := by
    have h2 : (atZero k R).toLinearMap ∘ₗ
        ((X : R⟦X⟧) • d⁄dX R : Derivation R R⟦X⟧ R⟦X⟧).toLinearMap.restrictScalars k = 0 :=
      LinearMap.ext fun a => (map_mul constantCoeff X (d⁄dX R a)).trans
        (by rw [constantCoeff_X, zero_mul, LinearMap.zero_apply])
    rw [eulerConnection, LinearMap.add_apply, map_add, ← LinearMap.comp_apply, ←
      LinearMap.rTensor_comp, h2, LinearMap.rTensor_zero, LinearMap.zero_apply, zero_add]
    exact (LieAlgebra.ExtendScalars.map (atZero k R) (LieHom.id (R := k) (L₁ := 𝔤))).map_lie A x
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_lie _ fun y => ?_
  obtain ⟨x, rfl⟩ : ∃ x, (autMap 𝔤 (atZero k R) g).1 (ev x) = y := by
    obtain ⟨x, hx⟩ := LinearMap.rTensor_surjective 𝔤 (g := (atZero k R).toLinearMap)
      (fun r => ⟨C r, constantCoeff_C r⟩) ((autMap 𝔤 (atZero k R) g)⁻¹.1 y)
    exact ⟨x, by rw [hx]; exact LinearMap.congr_fun (autMap 𝔤 (atZero k R) g).mul_inv y⟩
  rw [sub_lie, ← hg'.1, ← h1, h0, h, h1, h0, sub_self]

/-- `Res^{λ̌,nilp} : Op^{λ̌,nilp}_𝔤 → O_J/B`, the polar part `A(0)` of a connection (2.9).
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.9, unnumbered.
Catalogue: rt-con-smooth-residue-map-res-lambda-nilp. -/
def lambdaNilpResidue [IsReduced R] : D.LambdaNilpOper R d → D.ResidueQuotient R d :=
  Quot.lift (fun F => Quot.mk _ ⟨(atZero k R).toLinearMap.rTensor 𝔤 (operMatrix F.toOperForm),
    F.isNilpotent_residue, fun i => constantCoeff (X ^ d i * F.φ i),
    fun i hi => by simpa only [hi, pow_zero, one_mul] using F.isUnit_φ i,
    fun i hi => by simp only [map_mul, map_pow, constantCoeff_X, zero_pow hi, zero_mul], by
      have h : (atZero k R).toLinearMap.rTensor 𝔤 (operMatrix F.toOperForm) =
          ∑ i, constantCoeff (X ^ d i * F.φ i) ⊗ₜ D.f i +
            (atZero k R).toLinearMap.rTensor 𝔤 F.q := by
        rw [operMatrix, map_add, map_sum]
        rfl
      rw [h, add_sub_cancel_left]
      exact D.rTensor_mem _ F.q_mem⟩)
    fun _ _ h => Quot.sound (D.exists_residue_eq h)

/-- `Op^nilp_𝔤 = Op^{0,nilp}_𝔤`, nilpotent opers (the case `λ̌ = 0`, `d = 1`).
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.8, unnumbered.
Catalogue: rt-con-secondary-residue-map-res-nilp. -/
abbrev NilpOper [IsReduced R] : Type _ := D.LambdaNilpOper R 1

/-- The secondary residue map `Res^nilp : Op^nilp_𝔤 → 𝔫/B` (`O_∅ = 𝔫` over reduced `R`).
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.8, unnumbered.
Catalogue: rt-con-secondary-residue-map-res-nilp. -/
def nilpResidue [IsReduced R] : D.NilpOper R → D.ResidueQuotient R 1 := D.lambdaNilpResidue R 1

end BorelGaugeDatum

end Arc

section Curve

variable {k : Type u} {A : Type v} [CommRing k] [CommRing A] [Algebra k A]
  {E : Type w} [AddCommGroup E] [Module A E] (π : E →ₗ[A] Derivation k A A) (I : Ideal A)

/-- `Θ_X(-x) = I • Θ_X`, the vector fields vanishing on the divisor of `I` (dual to `ω_X(x)`).
See more: arinkin-gaitsgory-singular-support, §10.6.2.
Catalogue: rt-def-local-systems-most-simple-pole. -/
abbrev vanishingVectorFields (k : Type u) [CommRing k] [Algebra k A] (I : Ideal A) :
    Submodule A (Derivation k A A) := I • ⊤

/-- `Polar_{≤1}(G, x)` over `P`: `𝔤_P ⊗ ω_X(x)/ω_X = Hom(Θ_X(-x), 𝔤_P) / Hom(Θ_X, 𝔤_P)`.
See more: arinkin-gaitsgory-singular-support, §10.6.1.
Catalogue: rt-def-polar-1-connections-most-simple-pole. -/
abbrev PolarLeOne : Type _ :=
  (vanishingVectorFields k I →ₗ[A] LinearMap.ker π) ⧸
    LinearMap.range (LinearMap.lcomp A (LinearMap.ker π) (vanishingVectorFields k I).subtype)

/-- `LocSys^{R.S.}_G` over `P`: a connection with at most a simple pole at `x`, i.e.
`∇ : Θ_X(-x) → E_P` with `π ∘ ∇ = id`.
See more: arinkin-gaitsgory-singular-support, §10.6.2.
Catalogue: rt-def-local-systems-most-simple-pole. -/
structure LogConnection where
  /-- The `𝒪_X`-linear map `∇ : Θ_X(-x) → E_P`. -/
  toLinearMap : vanishingVectorFields k I →ₗ[A] E
  /-- `π ∘ ∇` is the inclusion `Θ_X(-x) ⊆ Θ_X`. -/
  anchor_comp : π ∘ₗ toLinearMap = (vanishingVectorFields k I).subtype

/-- The polar part `∇ - ∇'` of a log connection in `Polar_{≤1}(G, x)`, `∇'` regular.
See more: arinkin-gaitsgory-singular-support, §10.6.2.
Catalogue: rt-def-local-systems-most-simple-pole. -/
def LogConnection.polarPart [Module.Invertible A (Derivation k A A)] (L : LogConnection π I)
    (c : HConnection π (1 : k)) : PolarLeOne π I :=
  Submodule.Quotient.mk (LinearMap.codRestrict (LinearMap.ker π)
    (L.toLinearMap - c.toLinearMap ∘ₗ (vanishingVectorFields k I).subtype) fun ξ => by
      have h₁ := LinearMap.congr_fun L.anchor_comp ξ
      have h₂ := LinearMap.congr_fun c.anchor_comp ξ
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply, map_one,
        one_smul, LinearMap.id_coe, id_eq, LinearMap.sub_apply, Submodule.coe_subtype,
        LinearMap.mem_ker, map_sub] at h₁ h₂ ⊢
      simp only [h₁, h₂, sub_self])

end Curve

section OperIso

open AlgebraicGeometry

variable {k A H P P' P'' : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] [CommRing H]
  [HopfAlgebra k H] [CommRing P] [Algebra k P] [Algebra A P] [IsScalarTower k A P] [CommRing P']
  [Algebra k P'] [Algebra A P'] [IsScalarTower k A P'] [CommRing P''] [Algebra k P'']
  [Algebra A P''] [IsScalarTower k A P''] {F : AffineTorsor k A P H} {F' : AffineTorsor k A P' H}
  {F'' : AffineTorsor k A P'' H} [Module.Invertible A (Derivation k A A)] {I : Ideal H}
  {ι ι' ι'' : Type*}

/-- An isomorphism of `G`-opers `(F, F_B, ∇) ≅ (F', F'_B, ∇')`: an isomorphism of the `G`-torsors
`F ≅ F'` over `X` that carries `F_B` to `F'_B` and `∇` to `∇'`. The torsor `F = Spec P` is read by
its functions, so the isomorphism is a map `P' → P`.
See more: beilinson-drinfeld-hitchin, §3.1.3-3.1.4, unnumbered.
Catalogue: rt-con-moduli-opers. -/
@[ext]
structure Oper.Iso (O : Oper F I ι) (O' : Oper F' I ι') where
  /-- The isomorphism `F → F'` on functions. -/
  toEquiv : P' ≃ₐ[A] P
  /-- It respects the action of `G`. -/
  map_coaction (p : P') :
    F.coaction (toEquiv p) = ((toEquiv : P' →ₗ[A] P).restrictScalars k).rTensor H (F'.coaction p)
  /-- It carries `F_B` onto `F'_B`. -/
  mem_ideal (p : P') : toEquiv p ∈ O.bBundle.ideal ↔ p ∈ O'.bBundle.ideal
  /-- It carries `∇` to `∇'`. -/
  map_conn (ξ : Derivation k A A) (p : P') :
    (O.toLinearMap ξ : Derivation k P P) (toEquiv p) =
      toEquiv ((O'.toLinearMap ξ : Derivation k P' P') p)

variable (k A I ι) in
/-- A `G`-oper `(F, F_B, ∇)` on the curve `X = Spec A` together with its `G`-torsor `F = Spec P`.
See more: beilinson-drinfeld-hitchin, §3.1.3-3.1.4, unnumbered.
Catalogue: rt-con-moduli-opers. -/
structure ComplementaryLemmas.CurveOper where
  /-- The functions on `F`. -/
  P : Type w
  [commRing : CommRing P]
  [algebraField : Algebra k P]
  [algebra : Algebra A P]
  [isScalarTower : IsScalarTower k A P]
  /-- The `G`-torsor `F`. -/
  torsor : AffineTorsor k A P H
  /-- The reduction `F_B` and the connection `∇`. -/
  oper : Oper torsor I ι

attribute [local instance] CurveOper.commRing CurveOper.algebraField CurveOper.algebra
  CurveOper.isScalarTower

/-- The groupoid `Op_G(X)` of `G`-opers with their isomorphisms.
See more: beilinson-drinfeld-hitchin, §3.1.3-3.1.4, unnumbered.
Catalogue: rt-con-moduli-opers. -/
instance Oper.instGroupoid : Groupoid (CurveOper k A I ι) where
  Hom O O' := Oper.Iso O.oper O'.oper
  id O := ⟨AlgEquiv.refl, fun p => (LinearMap.congr_fun (LinearMap.rTensor_id H O.P) _).symm,
    fun _ => Iff.rfl, fun _ _ => rfl⟩
  comp {O O' O''} f g := ⟨g.toEquiv.trans f.toEquiv, fun p => by
      rw [AlgEquiv.trans_apply, f.map_coaction, g.map_coaction, ← LinearMap.comp_apply,
        ← LinearMap.rTensor_comp]
      rfl,
    fun p => (f.mem_ideal _).trans (g.mem_ideal p),
    fun ξ p => (f.map_conn ξ _).trans (congrArg f.toEquiv (g.map_conn ξ p))⟩
  inv {O O'} f := ⟨f.toEquiv.symm, fun p => by
      conv_rhs => rw [← f.toEquiv.apply_symm_apply p, f.map_coaction, ← LinearMap.comp_apply,
        ← LinearMap.rTensor_comp]
      have : (f.toEquiv.symm : O.P →ₗ[A] O'.P).restrictScalars k ∘ₗ
          (f.toEquiv : O'.P →ₗ[A] O.P).restrictScalars k = LinearMap.id :=
        LinearMap.ext fun x => f.toEquiv.symm_apply_apply x
      rw [this, LinearMap.rTensor_id, LinearMap.id_apply],
    fun p => by rw [← f.mem_ideal, f.toEquiv.apply_symm_apply],
    fun ξ p => f.toEquiv.injective (by
      rw [← f.map_conn, f.toEquiv.apply_symm_apply, f.toEquiv.apply_symm_apply])⟩
  id_comp _ := Oper.Iso.ext rfl
  comp_id _ := Oper.Iso.ext rfl
  assoc _ _ _ := Oper.Iso.ext rfl
  inv_comp f := Oper.Iso.ext (AlgEquiv.ext fun x => f.toEquiv.symm_apply_apply x)
  comp_inv f := Oper.Iso.ext (AlgEquiv.ext fun x => f.toEquiv.apply_symm_apply x)

end OperIso

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  {Y Y' : CommAlgCat.{u} k ⥤ Type u}

/-- A reduction of a torsor `σ` to `K ≤ G` as data: the subtorsor `Q ⊆ σ` of `ReducesTo`,
closed under fpqc descent (so distinct terms are distinct reductions).
See more: glc-iii-parabolic-induction, §13.3.2, equation (13.16).
Catalogue: rt-con-tautological-forgetful-map-translated-opers-zastava-correspo. -/
structure PrestackTorsor.Reduction (σ : PrestackTorsor G Y) (K : ∀ S, Subgroup (G.obj S)) where
  /-- The points `Q(S) ⊆ σ(S)` of the `K`-torsor `Q`. -/
  carrier (S : CommAlgCat.{u} k) : Set (σ.total.obj S)
  /-- `Q` is a sub-presheaf. -/
  map_mem {S T : CommAlgCat.{u} k} (f : S ⟶ T) (p) : p ∈ carrier S → σ.total.map f p ∈ carrier T
  /-- `Q` is `K`-stable. -/
  act_mem (S g p) : g ∈ K S → p ∈ carrier S → σ.act S g p ∈ carrier S
  /-- `K` acts transitively on the fibres of `Q`. -/
  transitive (S p p') : p ∈ carrier S → p' ∈ carrier S → σ.proj.app S p = σ.proj.app S p' →
    ∃ g ∈ K S, σ.act S g p = p'
  /-- `Q` meets every fibre fpqc-locally. -/
  locallyMeets (S y) : ∃ (T : CommAlgCat.{u} k) (f : S ⟶ T), (f.hom : S →+* T).FaithfullyFlat ∧
    ∃ p ∈ carrier T, σ.proj.app T p = Y.map f y
  /-- Descent closure: `p ∈ Q(S)` once its image along a faithfully flat `S → T` is in `Q(T)`. -/
  mem_of_map_mem {S T : CommAlgCat.{u} k} (f : S ⟶ T) (hf : (f.hom : S →+* T).FaithfullyFlat)
    (p) : σ.total.map f p ∈ carrier T → p ∈ carrier S

/-- The pull-back `φ*Q` of a reduction along `φ : Y' ⟶ Y`: a reduction of `φ*σ`.
See more: glc-iii-parabolic-induction, §13.3.2, equation (13.16).
Catalogue: rt-con-tautological-forgetful-map-translated-opers-zastava-correspo. -/
def PrestackTorsor.Reduction.pullback {σ : PrestackTorsor G Y} {K : ∀ S, Subgroup (G.obj S)}
    (Q : σ.Reduction K) (φ : Y' ⟶ Y) : (σ.pullback φ).Reduction K where
  carrier S := {q | q.1.2 ∈ Q.carrier S}
  map_mem f _ h := Q.map_mem f _ h
  act_mem S g _ hg h := Q.act_mem S g _ hg h
  transitive S q q' h h' e := by
    obtain ⟨g, hg, hq⟩ := Q.transitive S _ _ h h' (q.2.symm.trans
      ((congrArg (φ.app S) (e : q.1.1 = q'.1.1)).trans q'.2))
    exact ⟨g, hg, Subtype.ext (Prod.ext e hq)⟩
  locallyMeets S y := by
    obtain ⟨T, f, hf, p, hp, hpy⟩ := Q.locallyMeets S (φ.app S y)
    exact ⟨T, f, hf, ⟨(Y'.map f y, p), (NatTrans.naturality_apply φ f y).trans hpy.symm⟩, hp, rfl⟩
  mem_of_map_mem f hf _ h := Q.mem_of_map_mem f hf _ h

variable {X U : CommAlgCat.{u} k ⥤ Type u} (j : U ⟶ X) (R : CommAlgCat.{u} k)
  (Bsub Pm : ∀ S, Subgroup (G.obj S))

/-- `U × Spec R → X × Spec R` for `j : U → X` (here `U = X - x`).
See more: glc-iii-parabolic-induction, §13.3.2, equation (13.16).
Catalogue: rt-con-tautological-forgetful-map-translated-opers-zastava-correspo. -/
def relativePrestackMapLeft : relativePrestack (𝟭 _) U R ⟶ relativePrestack (𝟭 _) X R :=
  FunctorToTypes.prod.lift (FunctorToTypes.prod.fst ≫ Functor.whiskerLeft (𝟭 _) j)
    FunctorToTypes.prod.snd

/-- A point of `Bun^{mer,glob}_{B̌,Z} ×_{Bun^{mer,glob}_{Ǧ,Z}} Bun_{P̌⁻}`: a `Ǧ`-bundle on `X`,
a `B̌`-reduction on `U`, a `P̌⁻`-reduction.
See more: glc-iii-parabolic-induction, §13.3.2, equation (13.16).
Catalogue: rt-con-tautological-forgetful-map-translated-opers-zastava-correspo. -/
structure BorelParabolicBundle where
  /-- The `Ǧ`-bundle on `X × Spec R`. -/
  bundle : PrestackTorsor G (relativePrestack (𝟭 _) X R)
  /-- A `B̌`-reduction of it on `U × Spec R`. -/
  borel : (bundle.pullback (relativePrestackMapLeft j R)).Reduction Bsub
  /-- A `P̌⁻`-reduction of it. -/
  parabolic : bundle.Reduction Pm

end AlgebraicGeometry
