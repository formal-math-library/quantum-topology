import Canon.RepresentationTheory.GeometricLanglands.Oper.Basic
import Canon.NumberTheory.GaloisRepresentation.WeilDeligne
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Vertex.VertexOperator
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Kaehler.Basic

noncomputable section

open scoped TensorProduct LaurentPolynomial

universe u v w

variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]

/-- A `PGL₂`-oper on `U = Spec A`: a flat `PGL₂`-bundle `F`, given by its adjoint bundle
`𝔤_F = L` with the connection `∇` acting by derivations, and a section `s` of `P¹_F` (the Borel
subbundle `𝔟_s`) with nowhere vanishing derivative: `𝔟_s + ∇(𝔟_s) = 𝔤_F`.
See more: frenkel-langlands-loop-groups, §4.1.2, p. 104, prose (unnumbered).
Catalogue: rt-def-oper-7. -/
structure PGLTwoOper [Algebra ℚ k] [Module.Invertible A (Derivation k A A)] (L : Type w)
    [LieRing L] [LieAlgebra A L] extends ModuleConnection k A L where
  /-- `∇` comes from a connection on `F`: it is a derivation of the bracket of `𝔤_F`. -/
  lie_right (ξ : Derivation k A A) (x y : L) : toFun ξ ⁅x, y⁆ = ⁅toFun ξ x, y⁆ + ⁅x, toFun ξ y⁆
  /-- The Borel subbundle `𝔟_s ⊆ 𝔤_F` of the section `s` of `P¹_F`. -/
  borel : Submodule A L
  /-- `(𝔤_F, 𝔟_s) ≅ (𝔰𝔩₂ ⊗ 𝒪, 𝔟 ⊗ 𝒪)` on the chart, `𝔟` the upper triangular matrices. -/
  exists_trivialization : ∃ e : L ≃ₗ⁅A⁆ LieAlgebra.SpecialLinear.sl (Fin 2) A,
    ∀ x, x ∈ borel ↔ (e x : Matrix (Fin 2) (Fin 2) A) 1 0 = 0
  /-- The derivative of `s` is nowhere vanishing. -/
  transversal : borel ⊔ Submodule.span A {y | ∃ ξ, ∃ x ∈ borel, y = toFun ξ x} = ⊤

namespace LieAlgebra

variable {k} {𝔤 : Type w} [LieRing 𝔤] [LieAlgebra k 𝔤]

/-- The centraliser `a(𝔤) = 𝔤^{N₀} = ker ad e` of the nilpotent `e` of an `𝔰𝔩₂`-triple (regular
for a principal triple), a Lie subalgebra.
See more: glc-ii-kac-moody-fle, 3.1.7.
See more: beilinson-drinfeld-hitchin, §3.1.9, unnumbered.
Catalogue: rt-def-centralizer-regular-nilpotent-twisted-x.
Catalogue: rt-con-vector-space-v-g-g-n0-twisted-bundle-v-x. -/
def centralizerOf (e : 𝔤) : LieSubalgebra k 𝔤 :=
  { LinearMap.ker (ad k 𝔤 e) with
    lie_mem' := fun {x y} (hx : ⁅e, x⁆ = 0) (hy : ⁅e, y⁆ = 0) =>
      show ⁅e, ⁅x, y⁆⁆ = 0 by rw [leibniz_lie, hx, hy, zero_lie, lie_zero, add_zero] }

/-- The weight-`n` part `Vₙ` of `V = ker ad e` for the `𝔾_m`-action `a(t) v = t · Ad(t) v`: the
`ad h`-eigenvalue `2(n - 1)` (`t = s²` acts through `diag(s, s⁻¹) = exp(log s · h)`), over a
`ℚ`-algebra `k`, where the eigenvalues `2(n - 1)` are distinct.
See more: beilinson-drinfeld-hitchin, §3.1.9, unnumbered.
See more: glc-ii-kac-moody-fle, 3.1.7.
Catalogue: rt-con-vector-space-v-g-g-n0-twisted-bundle-v-x.
Catalogue: rt-def-centralizer-regular-nilpotent-twisted-x. -/
def centralizerWeight [Algebra ℚ k] (h e : 𝔤) (n : ℕ) : Submodule k 𝔤 :=
  (centralizerOf (k := k) e).toSubmodule ⊓ Module.End.eigenspace (ad k 𝔤 h) (2 * ((n : k) - 1))

variable (k) in
/-- The `ω_X`-twist `V_{ω_X} = a(𝔤)_{ω_X} = ⨁ₙ ω_X^{⊗n} ⊗ Vₙ` of `V` for the action `a`, on the
chart `U = Spec A` (`ω_X = Ω[A⁄k]`), over a `ℚ`-algebra `k`.
See more: beilinson-drinfeld-hitchin, §3.1.9, unnumbered.
See more: glc-ii-kac-moody-fle, 3.1.7.
Catalogue: rt-con-vector-space-v-g-g-n0-twisted-bundle-v-x.
Catalogue: rt-def-centralizer-regular-nilpotent-twisted-x. -/
abbrev centralizerTwist [Algebra ℚ k] (h e : 𝔤) : Type _ :=
  DirectSum ℕ fun n => (⨂[A]^n Ω[A⁄k]) ⊗[A] (A ⊗[k] centralizerWeight (k := k) h e n)

end LieAlgebra

namespace WeilDeligneRep

variable {K : Type*} {Ω : Type*} [Field K] [Fintype K] [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] [IsAlgClosed Ω] {G : Type*} [Group G] [TopologicalSpace G]
  {π : G →* Gal(Ω/K)} {E : Type*}
  [Field E] {V : Type*} [AddCommGroup V] [Module E V]

/-- A WD representation `(σ, u)` (`σ` continuous, `u σ(w) = q^{ν(w)} σ(w) u`) is admissible: `σ`
is semisimple and `u` is nilpotent.
See more: frenkel-langlands-loop-groups, §1.1.4, unnumbered.
Catalogue: rt-def-admissible-representation-weil-deligne-group. -/
def IsAdmissible (D : WeilDeligneRep π E V) : Prop :=
  D.ρ.IsSemisimpleRepresentation ∧ IsNilpotent D.N

end WeilDeligneRep

namespace LaurentPolynomial

variable (R : Type*) [CommRing R]

/-- The `j`-th Hasse derivative `∂^{(j)} = ∂ʲ/j!` on `R[t, t⁻¹]`: `tᵐ ↦ C(m, j) t^{m-j}`, so that
`f(t + z) = Σⱼ (∂^{(j)} f) zʲ` for `|z| < |t|` (as `Polynomial.hasseDeriv` on `R[X]` and
`LaurentSeries.hasseDeriv` on `R((X))`).
See more: frenkel-langlands-loop-groups, p. 72, prose.
Catalogue: rt-con-tensor-product-vertex-algebra-w-v-c-t-t-1. -/
def hasseDeriv (j : ℕ) : R[T;T⁻¹] →ₗ[R] R[T;T⁻¹] :=
  (AddMonoidAlgebra.basis ℤ R).constr R fun m => ((Ring.choose m j : ℤ) : R) • T (m - j)

end LaurentPolynomial

namespace VertexOperator

open LaurentPolynomial

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (Y : V →ₗ[R] VertexOperator R V)

/-- The `j`-th term `(f ⊗ a) ↦ ∂^{(j)} f · (-) ⊗ coeff_{k-j} Y(a)` of the `zᵏ`-coefficient of the
fields of `W = R[t, t⁻¹] ⊗ V`.
See more: frenkel-langlands-loop-groups, p. 72, prose.
Catalogue: rt-con-tensor-product-vertex-algebra-w-v-c-t-t-1. -/
def laurentTensorTerm (n : ℤ) (j : ℕ) : R[T;T⁻¹] ⊗[R] V →ₗ[R] Module.End R (R[T;T⁻¹] ⊗[R] V) :=
  TensorProduct.lift <| (TensorProduct.mapBilinear (σ₁₂ := RingHom.id R) (M := R[T;T⁻¹]) (N := V)
    (M₂ := R[T;T⁻¹]) (N₂ := V)).compl₁₂
    (LinearMap.mul R R[T;T⁻¹] ∘ₗ hasseDeriv R j)
    (LinearMap.proj (n - j) ∘ₗ HVertexOperator.coeff ∘ₗ Y)

/-- The fields `Y_W` of `W = R[t, t⁻¹] ⊗ V`, the tensor product of `V` with the commutative vertex
algebra `R[t, t⁻¹]` (`T = ∂_t`, `Y(f, z) = f(t + z)`): `Y_W(f ⊗ a, z) = Y(a, z) ⊗ f(t + z)`, i.e.
the `zᵏ`-coefficient of `Y_W(f ⊗ a)(g ⊗ b)` is `Σⱼ (∂^{(j)} f · g) ⊗ coeff_{k-j}(Y(a) b)`.
See more: frenkel-langlands-loop-groups, p. 72, prose.
Catalogue: rt-con-tensor-product-vertex-algebra-w-v-c-t-t-1. -/
def laurentTensorField : R[T;T⁻¹] ⊗[R] V →ₗ[R] VertexOperator R (R[T;T⁻¹] ⊗[R] V) := by
  have tm : ∀ (k : ℤ) (j : ℕ) (f g : R[T;T⁻¹]) (a b : V), laurentTensorTerm Y k j (f ⊗ₜ a) (g ⊗ₜ b)
      = (hasseDeriv R j f * g) ⊗ₜ HVertexOperator.coeff (Y a) (k - j) b := fun _ _ _ _ _ _ => by
    simp only [laurentTensorTerm, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj, Function.eval, coeff_eq_ncoeff,
      neg_sub, TensorProduct.mapBilinear_apply, TensorProduct.map_tmul, LinearMap.mul_apply_apply]
  have fin : ∀ k w x, (Function.support fun j => laurentTensorTerm Y k j w x).Finite := by
    intro k w x
    induction w using TensorProduct.induction_on with
    | zero =>
      simp only [map_zero, LinearMap.zero_apply, Function.support_fun_zero, Set.finite_empty]
    | tmul f a =>
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero, Function.support_fun_zero, Set.finite_empty]
      | tmul g b =>
        refine (Set.finite_Iic (k - HahnSeries.order ((HahnModule.of R).symm (Y a b))).toNat).subset
          fun j hj => ?_
        by_contra hlt
        simp only [Set.mem_Iic, not_le] at hlt
        exact hj (by dsimp only; rw [tm, coeff_eq_zero_of_lt_order (Y a) (k - j) b (by omega),
          TensorProduct.tmul_zero])
      | add x x' hx hx' =>
        exact (hx.union hx').subset (by simpa only [map_add] using Function.support_add _ _)
    | add w w' hw hw' =>
      exact (hw.union hw').subset (by
        simpa only [map_add, LinearMap.add_apply] using Function.support_add _ _)
  let c : R[T;T⁻¹] ⊗[R] V → ℤ → Module.End R (R[T;T⁻¹] ⊗[R] V) := fun w k =>
    { toFun := fun x => ∑ᶠ j, laurentTensorTerm Y k j w x
      map_add' := fun x x' => by
        simp only [map_add]; exact finsum_add_distrib (fin k w x) (fin k w x')
      map_smul' := fun r x => by simp only [map_smul]; exact (smul_finsum' r (fin k w x)).symm }
  have cadd : ∀ w w' k, c (w + w') k = c w k + c w' k := fun w w' k => LinearMap.ext fun x => by
    simp only [c, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
    exact finsum_add_distrib (fin k w x) (fin k w' x)
  have csmul : ∀ (r : R) w k, c (r • w) k = r • c w k := fun r w k => LinearMap.ext fun x => by
    simp only [c, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul]
    exact (smul_finsum' r (fin k w x)).symm
  have bdd : ∀ w x, BddBelow (Function.support fun k => c w k x) := by
    intro w x
    induction w using TensorProduct.induction_on with
    | zero =>
      simp only [map_zero, LinearMap.zero_apply, finsum_zero, LinearMap.coe_mk, AddHom.coe_mk,
        Function.support_fun_zero, bddBelow_empty, c]
    | tmul f a =>
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero, Function.support_fun_zero, bddBelow_empty]
      | tmul g b =>
        refine ⟨HahnSeries.order ((HahnModule.of R).symm (Y a b)), fun k hk => ?_⟩
        by_contra hlt
        exact hk (finsum_eq_zero_of_forall_eq_zero fun j => by
          rw [tm, coeff_eq_zero_of_lt_order (Y a) (k - j) b (by omega), TensorProduct.tmul_zero])
      | add x x' hx hx' =>
        exact BddBelow.mono (by simpa only [map_add] using Function.support_add _ _)
          (hx.union hx')
    | add w w' hw hw' =>
      exact BddBelow.mono (by simpa only [cadd, LinearMap.add_apply] using Function.support_add _ _)
        (hw.union hw')
  exact
    { toFun := fun w => HVertexOperator.of_coeff (c w) fun x => (bdd w x).isWF.isPWO
      map_add' := fun w w' => HVertexOperator.coeff_inj <| by
        rw [map_add, HVertexOperator.coeff_of_coeff, HVertexOperator.coeff_of_coeff,
          HVertexOperator.coeff_of_coeff]
        funext k; exact cadd w w' k
      map_smul' := fun r w => HVertexOperator.coeff_inj <| by
        rw [map_smul, HVertexOperator.coeff_of_coeff, HVertexOperator.coeff_of_coeff]
        funext k; exact csmul r w k }

end VertexOperator
