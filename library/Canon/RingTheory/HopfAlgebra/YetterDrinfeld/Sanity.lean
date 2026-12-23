import Canon.RingTheory.HopfAlgebra.YetterDrinfeld
import Canon.RingTheory.Coalgebra.Comodule
import Mathlib.Algebra.Field.Rat
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra

namespace Given_70dd3af8

namespace GivenExample

def target : Prop :=
    ∃ (k : Type)
      (Γ : Type)
      (inst2 : CommSemiring.{0} k)
      (inst3 : Group.{0} Γ)
      (s : YetterDrinfeldRepresentationCat.{0, 0, 0} k Γ),
      Nontrivial.{0} k ∧
      Nontrivial.{0} Γ ∧
      Nontrivial.{0} (YetterDrinfeldRepresentationCat.carrier.{0, 0, 0} s)

end GivenExample

namespace GivenExampleSol

universe u v

/-- The conjugation representation of the group `Γ` on `Γ →₀ k`, the free `k`-module on the
elements of `Γ`: the element `g` sends the basis vector at `x` to the basis vector at
`g * x * g⁻¹`. -/
noncomputable def conjRep (k : Type u) (Γ : Type v) [CommSemiring k] [Group Γ] :
    Representation k Γ (Γ →₀ k) where
  toFun g := Finsupp.lmapDomain k k fun x => g * x * g⁻¹
  map_one' := Finsupp.lhom_ext fun x c => by
    simp only [one_mul, inv_one, mul_one, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Module.End.one_apply]
  map_mul' g h := Finsupp.lhom_ext fun x c => by
    simp only [mul_assoc, mul_inv_rev, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Module.End.mul_apply]

theorem conjRep_single (k : Type u) (Γ : Type v) [CommSemiring k] [Group Γ] (g x : Γ) (c : k) :
    conjRep k Γ g (Finsupp.single x c) = Finsupp.single (g * x * g⁻¹) c :=
  Finsupp.mapDomain_single

/-- The diagonal coaction on `Γ →₀ k`: the vector `single x c` is sent to
`single x (single x c)`, so that the basis vector at `x` is homogeneous of degree `x`. -/
noncomputable def diagCoaction (k : Type u) (Γ : Type v) [CommSemiring k] :
    (Γ →₀ k) →ₗ[k] Γ →₀ (Γ →₀ k) :=
  Finsupp.lsum ℕ fun x => Finsupp.lsingle x ∘ₗ Finsupp.lsingle x

theorem diagCoaction_single (k : Type u) (Γ : Type v) [CommSemiring k] (x : Γ) (c : k) :
    diagCoaction k Γ (Finsupp.single x c) = Finsupp.single x (Finsupp.single x c) :=
  Finsupp.lsum_single ℕ _ x c

/-- Counit: the components of `δ v` add up to `v`. -/
theorem sum_diagCoaction (k : Type u) (Γ : Type v) [CommSemiring k] (v : Γ →₀ k) :
    (diagCoaction k Γ v).sum (fun _ w => w) = v := by
  induction v using Finsupp.induction_linear with
  | zero =>
    rw [map_zero]
    exact Finsupp.sum_zero_index
  | add v₁ v₂ ih₁ ih₂ =>
    rw [map_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ih₁, ih₂]
  | single x c =>
    rw [diagCoaction_single]
    exact Finsupp.sum_single_index rfl

/-- Coassociativity: the component of `δ v` in degree `g` is homogeneous of degree `g`. -/
theorem diagCoaction_diagCoaction (k : Type u) (Γ : Type v) [CommSemiring k] (v : Γ →₀ k)
    (g : Γ) :
    diagCoaction k Γ (diagCoaction k Γ v g) = Finsupp.single g (diagCoaction k Γ v g) := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, Finsupp.zero_apply, map_zero, Finsupp.single_zero]
  | add v₁ v₂ ih₁ ih₂ =>
    rw [map_add, Finsupp.add_apply, map_add, Finsupp.single_add, ih₁, ih₂]
  | single x c =>
    rw [diagCoaction_single]
    rcases eq_or_ne g x with rfl | hg
    · rw [Finsupp.single_eq_same, diagCoaction_single]
    · rw [Finsupp.single_eq_of_ne hg, map_zero, Finsupp.single_zero]

/-- The Yetter-Drinfeld condition: the action of `g` sends the component of degree `h` to the
component of degree `g * h * g⁻¹`. -/
theorem diagCoaction_conjRep (k : Type u) (Γ : Type v) [CommSemiring k] [Group Γ] (g h : Γ)
    (v : Γ →₀ k) :
    diagCoaction k Γ (conjRep k Γ g v) (g * h * g⁻¹) = conjRep k Γ g (diagCoaction k Γ v h) := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, Finsupp.zero_apply, Finsupp.zero_apply, map_zero]
  | add v₁ v₂ ih₁ ih₂ =>
    rw [map_add, map_add, Finsupp.add_apply, map_add, Finsupp.add_apply, map_add, ih₁, ih₂]
  | single x c =>
    rw [conjRep_single, diagCoaction_single, diagCoaction_single]
    rcases eq_or_ne h x with rfl | hx
    · rw [Finsupp.single_eq_same, Finsupp.single_eq_same, conjRep_single]
    · have hc : g * h * g⁻¹ ≠ g * x * g⁻¹ := fun e => hx (mul_left_cancel (mul_right_cancel e))
      rw [Finsupp.single_eq_of_ne hx, Finsupp.single_eq_of_ne hc, map_zero]

/-- The Yetter-Drinfeld module structure on `Γ →₀ k` given by the conjugation action and the
diagonal coaction. -/
noncomputable def conjYD (k : Type u) (Γ : Type v) [CommSemiring k] [Group Γ] :
    YetterDrinfeldRepresentation k Γ (Γ →₀ k) where
  ρ := conjRep k Γ
  coaction := diagCoaction k Γ
  sum_coaction := sum_diagCoaction k Γ
  coaction_coaction := diagCoaction_diagCoaction k Γ
  coaction_ρ := diagCoaction_conjRep k Γ

end GivenExampleSol

theorem GivenExample.solution : GivenExample.target :=
  ⟨ℤ, Equiv.Perm (Fin 3), inferInstance, inferInstance,
    { carrier := Equiv.Perm (Fin 3) →₀ ℤ, str := GivenExampleSol.conjYD ℤ (Equiv.Perm (Fin 3)) },
    inferInstance, inferInstance, (inferInstance : Nontrivial (Equiv.Perm (Fin 3) →₀ ℤ))⟩

/-- The closed term that `GivenExample.solution` above gives for `YetterDrinfeldRepresentationCat`,
written out explicitly. -/
noncomputable def example_YetterDrinfeldRepresentationCat :=
  Exists.choose (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (Exists.choose_spec (GivenExample.solution)))))

end Given_70dd3af8

open Finsupp Representation
open scoped TensorProduct

namespace YetterDrinfeldRepresentation

section Basic

variable {k Γ V : Type*} [CommSemiring k] [Group Γ] [AddCommMonoid V] [Module k V]
  (Y : YetterDrinfeldRepresentation k Γ V)

/-- The action of `g` maps `V_h` into `V_{ghg⁻¹}`.
Catalogue: rt-def-yetter-drinfeld-module-group. -/
theorem ρ_mem_component {g h : Γ} {v : V} (hv : v ∈ Y.component h) :
    Y.ρ g v ∈ Y.component (g * h * g⁻¹) := by
  classical
  have hv' : Y.coaction v = single h v := hv
  show Y.coaction (Y.ρ g v) = single (g * h * g⁻¹) (Y.ρ g v)
  ext x
  have e := Y.coaction_ρ g (g⁻¹ * x * g) v
  rw [show g * (g⁻¹ * x * g) * g⁻¹ = x by simp [mul_assoc]] at e
  rw [e, hv']
  by_cases hx : g * h * g⁻¹ = x
  · subst hx; simp [mul_assoc]
  · have hne : h ≠ g⁻¹ * x * g := fun e => hx (by rw [e]; simp [mul_assoc])
    rw [single_apply, if_neg hne, map_zero, single_apply, if_neg hx]

/-- A Yetter–Drinfeld module over a nontrivial ring structure on `k` itself never has zero
coaction (the counit law).
Catalogue: rt-def-yetter-drinfeld-module-group. -/
theorem coaction_ne_zero [Nontrivial k] (Y : YetterDrinfeldRepresentation k Γ k) :
    Y.coaction ≠ 0 := fun h => by
  have := Y.sum_coaction 1
  rw [h, LinearMap.zero_apply, sum_zero_index] at this
  exact zero_ne_one this

end Basic

section Comodule

variable {k Γ V : Type*} [CommSemiring k] [Group Γ] [DecidableEq Γ] [AddCommMonoid V]
  [Module k V] (Y : YetterDrinfeldRepresentation k Γ V)

variable (k Γ V) in
/-- `kΓ ⊗ V ≃ Γ →₀ V`, `g ⊗ w ↦ single g w`. -/
noncomputable def monoidAlgebraTensorEquiv : MonoidAlgebra k Γ ⊗[k] V ≃ₗ[k] Γ →₀ V :=
  LinearEquiv.rTensor V (MonoidAlgebra.coeffLinearEquiv k) ≪≫ₗ
    TensorProduct.finsuppScalarLeft k V Γ

omit [Group Γ] in
/-- `single g w ↦ g ⊗ w`. -/
theorem monoidAlgebraTensorEquiv_symm_single (g : Γ) (w : V) :
    (monoidAlgebraTensorEquiv k Γ V).symm (single g w) = MonoidAlgebra.single g 1 ⊗ₜ[k] w := by
  simp [monoidAlgebraTensorEquiv]

/-- The `kΓ`-coaction of a Yetter–Drinfeld module as a left comodule over Mathlib's coalgebra
`MonoidAlgebra k Γ` (the library's `LeftComodule`, qt-def-comodule), with coaction
`v ↦ Σ_g g ⊗ v_g`; the comodule laws come from `sum_coaction` and `coaction_coaction`.
Catalogue: rt-def-yetter-drinfeld-module-group. -/
noncomputable def toLeftComodule : LeftComodule k (MonoidAlgebra k Γ) V where
  coact := (monoidAlgebraTensorEquiv k Γ V).symm.toLinearMap ∘ₗ Y.coaction
  coassoc := by
    ext v
    conv_lhs => rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      ← sum_single (Y.coaction v)]
    conv_rhs => rw [LinearMap.comp_apply, LinearMap.comp_apply, ← sum_single (Y.coaction v)]
    simp only [LinearEquiv.coe_coe, map_finsuppSum, monoidAlgebraTensorEquiv_symm_single,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply]
    refine sum_congr fun g _ => ?_
    rw [Y.coaction_coaction, monoidAlgebraTensorEquiv_symm_single]
    simp [MonoidAlgebra.comul_single]
  counit_coact := by
    ext v
    conv_lhs => rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      ← sum_single (Y.coaction v)]
    simp only [LinearEquiv.coe_coe, map_finsuppSum, monoidAlgebraTensorEquiv_symm_single,
      LinearMap.rTensor_tmul, MonoidAlgebra.counit_single]
    simpa using Y.sum_coaction v

/-- Agreement with the library's comodules: the coaction of a Yetter–Drinfeld module over `Γ` is,
under `kΓ ⊗ V ≃ Γ →₀ V`, the coaction of a left `MonoidAlgebra k Γ`-comodule (`LeftComodule`).
Catalogue: rt-def-yetter-drinfeld-module-group. -/
theorem exists_leftComodule : ∃ P : LeftComodule k (MonoidAlgebra k Γ) V,
    ∀ v, monoidAlgebraTensorEquiv k Γ V (P.coact v) = Y.coaction v :=
  ⟨Y.toLeftComodule, fun v => by simp [toLeftComodule]⟩

end Comodule

/-- Non-instance: over `S_3` the line `ℚ` with trivial action cannot sit in the degree of the
non-central transposition `(0 1)`.
Catalogue: rt-def-yetter-drinfeld-module-group. -/
theorem not_exists_trivial_swap :
    ¬ ∃ Y : YetterDrinfeldRepresentation ℚ (Equiv.Perm (Fin 3)) ℚ,
      Y.ρ = Representation.trivial ℚ _ ℚ ∧ ∀ a, Y.coaction a = single (Equiv.swap 0 1) a := by
  rintro ⟨Y, hρ, hδ⟩
  have hne : (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) ≠
      Equiv.swap 1 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ :=
    fun h => absurd (DFunLike.congr_fun h 0) (by decide)
  have e := Y.coaction_ρ (Equiv.swap 1 2) (Equiv.swap 0 1) 1
  rw [hρ, hδ, hδ, single_eq_same, single_apply, if_neg hne] at e
  exact zero_ne_one (e.trans (Representation.trivial_apply _ _ _))

section Dual

variable {k Γ V : Type*} [Field k] [Group Γ] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] (Y : YetterDrinfeldRepresentation k Γ V)

/-- The defining formula `f_(-1) f_(0)(v) = S⁻¹(v_(-1)) f(v_(0))`: the `x`-component of `δ f`
evaluates `f` on the `x⁻¹`-component of `v`.
Catalogue: rt-con-dual-finite-dimensional-yetter-drinfeld-module-rigidity-h-h-. -/
theorem dual_coaction_apply (f : Module.Dual k V) (x : Γ) (v : V) :
    Y.dual.coaction f x v = f (Y.coaction v x⁻¹) := rfl

/-- If `V` is concentrated in degree `g`, then `V*` is concentrated in degree `g⁻¹`.
Catalogue: rt-con-dual-finite-dimensional-yetter-drinfeld-module-rigidity-h-h-. -/
theorem dual_coaction_of_concentrated {g : Γ} (hY : ∀ v, Y.coaction v = single g v)
    (f : Module.Dual k V) : Y.dual.coaction f = single g⁻¹ f := by
  classical
  ext x v
  rw [dual_coaction_apply, hY]
  by_cases hx : g = x⁻¹
  · subst hx; simp
  · have hx' : g⁻¹ ≠ x := fun e => hx (by rw [← e, inv_inv])
    rw [single_apply, if_neg hx, map_zero, single_apply, if_neg hx', LinearMap.zero_apply]

/-- Rigidity, coordinate form: the evaluation `ev : V* ⊗ V → k`, `f ⊗ v ↦ f v`, is `Γ`-linear,
`(g·f)(g·v) = f(v)`.
Catalogue: rt-con-dual-finite-dimensional-yetter-drinfeld-module-rigidity-h-h-. -/
theorem dual_ev_ρ (g : Γ) (f : Module.Dual k V) (v : V) : Y.dual.ρ g f (Y.ρ g v) = f v := by
  show f (Y.ρ g⁻¹ (Y.ρ g v)) = f v
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

/-- Rigidity, coordinate form: `ev` is colinear (`k` in degree `1`), i.e. `(V*)_x` pairs
nontrivially with `V_y` only when `x y = 1`.
Catalogue: rt-con-dual-finite-dimensional-yetter-drinfeld-module-rigidity-h-h-. -/
theorem dual_ev_coaction (f : Module.Dual k V) (v : V) (x y : Γ)
    (h : Y.dual.coaction f x (Y.coaction v y) ≠ 0) : x * y = 1 := by
  classical
  change f (Y.coaction (Y.coaction v y) x⁻¹) ≠ 0 at h
  rw [Y.coaction_coaction, single_apply] at h
  by_contra hxy
  rw [if_neg (fun e => hxy (by rw [e, mul_inv_cancel])), map_zero] at h
  exact h rfl

end Dual

section Induced

/-- In `M(t,U)` the element `g ⊗ u` (Mathlib's `⟦g⁻¹ ⊗ u⟧`) has degree `gtg⁻¹`.
Catalogue: rt-con-induced-yetter-drinfeld-module-m-centralizer-representation. -/
theorem induced_coaction_mk {k Γ U : Type*} [CommRing k] [Group Γ] [AddCommGroup U] [Module k U]
    (t : Γ) (σ : Representation k (Subgroup.centralizer {t}) U) (g : Γ) (u : U) :
    (induced t σ).coaction (IndV.mk _ σ g⁻¹ u) = single (g * t * g⁻¹) (IndV.mk _ σ g⁻¹ u) := by
  simp [induced, MonoidAlgebra.coeff_single]

/-- Over an abelian group, `M(t,U)` is concentrated in degree `t`.
Catalogue: rt-con-induced-yetter-drinfeld-module-m-centralizer-representation. -/
theorem induced_coaction_of_comm {k Γ U : Type*} [CommRing k] [CommGroup Γ] [AddCommGroup U]
    [Module k U] (t : Γ) (σ : Representation k (Subgroup.centralizer {t}) U) :
    (induced t σ).coaction = lsingle t :=
  IndV.hom_ext _ _ fun x => LinearMap.ext fun u => by
    simp [induced, MonoidAlgebra.coeff_single]

end Induced

end YetterDrinfeldRepresentation

namespace ConjugationCocycle

variable {k Γ : Type*} [Monoid k] [Group Γ] {T : SubMulAction (ConjAct Γ) Γ}

/-- `φ(g⁻¹, gtg⁻¹) φ(g,t) = 1`.
Catalogue: rt-def-cocycle-function-conjugation-stable-subset-group. -/
theorem toFun_inv_mul (φ : ConjugationCocycle k T) (g : Γ) (t : T) :
    φ.toFun g⁻¹ (ConjAct.toConjAct g • t) * φ.toFun g t = 1 := by
  rw [← φ.map_mul, inv_mul_cancel, φ.map_one]

/-- Over an abelian group every `φ(·,t)` is a character.
Catalogue: rt-def-cocycle-function-conjugation-stable-subset-group. -/
theorem toFun_mul_of_comm {Γ : Type*} [CommGroup Γ] {T : SubMulAction (ConjAct Γ) Γ}
    (φ : ConjugationCocycle k T) (g h : Γ) (t : T) :
    φ.toFun (g * h) t = φ.toFun g t * φ.toFun h t := by
  have ht : ConjAct.toConjAct h • t = t := Subtype.ext (by
    rw [SubMulAction.val_smul, ConjAct.toConjAct_smul, mul_comm h, mul_inv_cancel_right])
  rw [φ.map_mul, ht]

/-- Admission: over an abelian group every character `χ : Γ →* kˣ` is a cocycle,
`φ(g,t) = χ(g)`.
Catalogue: rt-def-cocycle-function-conjugation-stable-subset-group. -/
theorem exists_of_character {Γ : Type*} [CommGroup Γ] {T : SubMulAction (ConjAct Γ) Γ}
    (χ : Γ →* kˣ) : ∃ φ : ConjugationCocycle k T, ∀ g t, φ.toFun g t = χ g :=
  ⟨{ toFun := fun g _ => χ g
     map_one := fun _ => χ.map_one
     map_mul := fun g h _ => χ.map_mul g h }, fun _ _ => rfl⟩

/-- Cocycles need not be `±1`-valued: on `Γ = T = ℚˣ` the identity character is a cocycle with
`φ(2,1) = 2`, whose square is not `1`.
Catalogue: rt-def-cocycle-function-conjugation-stable-subset-group. -/
theorem exists_mul_self_ne_one :
    ∃ φ : ConjugationCocycle ℚ (⊤ : SubMulAction (ConjAct ℚˣ) ℚˣ), ∃ g t,
      φ.toFun g t * φ.toFun g t ≠ 1 := by
  refine ⟨⟨fun g _ => g, fun _ => rfl, fun _ _ _ => rfl⟩, Units.mk0 2 two_ne_zero, ⟨1, trivial⟩,
    fun h => ?_⟩
  have := congrArg ((↑) : ℚˣ → ℚ) h
  norm_num at this

end ConjugationCocycle

/-- The transposition `(0 1)` of `S_3`. -/
def t01 : Equiv.Perm.transpositions 3 :=
  ⟨Equiv.swap 0 1, show Equiv.Perm.IsSwap _ from ⟨0, 1, by decide, rfl⟩⟩

/-- The transposition `(0 2)` of `S_3`. -/
def t02 : Equiv.Perm.transpositions 3 :=
  ⟨Equiv.swap 0 2, show Equiv.Perm.IsSwap _ from ⟨0, 2, by decide, rfl⟩⟩

/-- `φ((0 1),(0 1)) = -1`: `(0 1)` reverses the pair `0 < 1`.
Catalogue: rt-def-order-cocycle-conjugacy-class-transpositions-s-n. -/
theorem orderCocycle_swap01_t01 :
    (Equiv.Perm.orderCocycle ℚ 3).toFun (Equiv.swap 0 1) t01 = -1 := by
  show (if ∃ i j, i < j ∧ (t01 : Equiv.Perm (Fin 3)) i = j ∧ Equiv.swap 0 1 j < Equiv.swap 0 1 i
    then -1 else 1) = (-1 : ℚˣ)
  exact if_pos ⟨0, 1, by decide, by decide, by decide⟩

/-- `φ((0 1),(0 2)) = 1`: `(0 1)` keeps the pair `0 < 2` in order (`1 < 2`), although the sign of
`(0 1)` is `-1`.
Catalogue: rt-def-order-cocycle-conjugacy-class-transpositions-s-n. -/
theorem orderCocycle_swap01_t02 :
    (Equiv.Perm.orderCocycle ℚ 3).toFun (Equiv.swap 0 1) t02 = 1 := by
  show (if ∃ i j, i < j ∧ (t02 : Equiv.Perm (Fin 3)) i = j ∧ Equiv.swap 0 1 j < Equiv.swap 0 1 i
    then -1 else 1) = (1 : ℚˣ)
  exact if_neg (by decide)

namespace Equiv.Perm

open Equiv

/-- Test, coordinate form (Definition 3.12): with representatives `s` of `(a b)` and `s'` of
`g(a b)g⁻¹ = (g a, g b)` normalised so that `s 0 < s 1` and `s' 0 < s' 1`, the order cocycle is
the cocycle `φ_χ(g,(a b)) = χ(s'⁻¹ g s)` of `M((0 1), χ)`, `χ(c) = -1` iff `c` swaps `0` and `1`.
Catalogue: rt-def-order-cocycle-conjugacy-class-transpositions-s-n. -/
theorem orderCocycle_eq_inducedCocycle {k : Type*} [Ring k] (n : ℕ) (g : Perm (Fin (n + 2)))
    {a b : Fin (n + 2)} (hab : a < b) (s s' : Perm (Fin (n + 2))) (hs0 : s 0 = a)
    (hs1 : s 1 = b) (hs'0 : s' 0 = min (g a) (g b)) (hs'1 : s' 1 = max (g a) (g b)) :
    (orderCocycle k (n + 2)).toFun g ⟨swap a b, a, b, hab.ne, rfl⟩ =
      if (s'⁻¹ * g * s) 0 = 1 then -1 else 1 := by
  have hne : g a ≠ g b := g.injective.ne hab.ne
  have hL : (∃ i j, i < j ∧ swap a b i = j ∧ g j < g i) ↔ g b < g a := by
    constructor
    · rintro ⟨i, j, hij, rfl, hg⟩
      rcases (swap_apply_ne_self_iff.1 hij.ne').2 with rfl | rfl
      · rwa [swap_apply_left] at hg
      · rw [swap_apply_right] at hij; exact absurd hij (lt_asymm hab)
    · exact fun h => ⟨a, b, hab, swap_apply_left a b, h⟩
  have hR : (s'⁻¹ * g * s) 0 = 1 ↔ g b < g a := by
    rw [Perm.mul_apply, Perm.mul_apply, hs0, Perm.inv_eq_iff_eq, hs'1]
    constructor
    · intro h; exact lt_of_le_of_ne (max_eq_left_iff.1 h.symm) (Ne.symm hne)
    · intro h; exact (max_eq_left h.le).symm
  show (if ∃ i j, i < j ∧ swap a b i = j ∧ g j < g i then -1 else 1) = _
  simp only [hL, hR]

/-- Degenerate case: `S_1` has no transpositions, so `T` is empty for `n < 2`.
Catalogue: rt-def-order-cocycle-conjugacy-class-transpositions-s-n. -/
theorem isEmpty_transpositions_one : IsEmpty (transpositions 1) :=
  ⟨fun ⟨_, x, y, hxy, _⟩ => hxy (Subsingleton.elim x y)⟩

end Equiv.Perm

/-- In `V(Γ,T,φ)` the basis vector `x_t` has degree `t`.
Catalogue: rt-con-yetter-drinfeld-module-v-attached-conjugation-cocycle. -/
theorem ConjugationCocycle.single_mem_component {k Γ : Type*} [CommSemiring k] [Group Γ]
    {T : SubMulAction (ConjAct Γ) Γ} (φ : ConjugationCocycle k T) (t : T) :
    single t (1 : k) ∈ φ.yetterDrinfeld.component t := by
  show ConjugationCocycle.coaction (single t (1 : k)) = single (t : Γ) (single t 1)
  simp [ConjugationCocycle.coaction]

/-- In the Fomin–Kirillov module `V(S_3, transpositions, order cocycle)`,
`(0 1)·x_(0 1) = -x_(0 1)`.
Catalogue: rt-con-yetter-drinfeld-module-v-attached-conjugation-cocycle. -/
theorem orderCocycle_yetterDrinfeld_swap :
    (Equiv.Perm.orderCocycle ℚ 3).yetterDrinfeld.ρ (Equiv.swap 0 1) (single t01 1) =
      -single t01 1 := by
  have hc : ConjAct.toConjAct (Equiv.swap (0 : Fin 3) 1) • t01 = t01 :=
    Subtype.ext (by simp [t01, ConjAct.toConjAct_smul])
  simp [ConjugationCocycle.yetterDrinfeld, ConjugationCocycle.representation, hc,
    orderCocycle_swap01_t01]

/-- Converse of (3.14)-(3.15): if `g·x_t = f(g,t) x_{gtg⁻¹}` defines a representation of `Γ` on
the space with basis `(x_t)_{t∈T}`, then `f` satisfies (3.12)-(3.13), i.e. is a cocycle.
Catalogue: rt-con-yetter-drinfeld-module-v-attached-conjugation-cocycle. -/
theorem ConjugationCocycle.exists_of_representation {k Γ : Type*} [CommSemiring k] [Nontrivial k]
    [Group Γ] {T : SubMulAction (ConjAct Γ) Γ} (f : Γ → T → kˣ)
    (ρ : Representation k Γ (T →₀ k))
    (hρ : ∀ g t, ρ g (single t 1) = ((f g t : kˣ) : k) • single (ConjAct.toConjAct g • t) 1) :
    ∃ φ : ConjugationCocycle k T, φ.toFun = f := by
  refine ⟨{ toFun := f, map_one := fun t => ?_, map_mul := fun g h t => ?_ }, rfl⟩
  · have e := congrArg (· t) (hρ 1 t)
    simp only [_root_.map_one, Module.End.one_apply, one_smul, smul_apply, single_eq_same,
      smul_eq_mul, mul_one] at e
    exact Units.ext (by rw [Units.val_one, ← e])
  · have e := congrArg (· (ConjAct.toConjAct (g * h) • t)) (hρ (g * h) t)
    rw [_root_.map_mul ρ, Module.End.mul_apply, hρ, LinearMap.map_smul, hρ,
      _root_.map_mul ConjAct.toConjAct, mul_smul] at e
    simp only [smul_apply, single_eq_same, smul_eq_mul, mul_one] at e
    exact Units.ext (by rw [Units.val_mul, ← e, mul_comm])

