import Canon.Topology.Algebra.Module.TopologicalAction
import Canon.Topology.Algebra.Module.TopologicalAction.Sanity
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology

open TensorProduct Topology Filter

universe u v w w₁

attribute [local instance] LieRing.ofAssociativeRing

namespace RT.Witnesses.Topology.Algebra.Module.TopologicalAction

open TopologicalActionSanity

variable (k : Type u) [Field k]

section Taylor

/-- `k[[t]]`, to be given the `t`-adic (product) topology with `k` discrete. -/
def Taylor : Type u := PowerSeries k

noncomputable instance : CommRing (Taylor k) := inferInstanceAs (CommRing (PowerSeries k))

noncomputable instance : Algebra k (Taylor k) := inferInstanceAs (Algebra k (PowerSeries k))

/-- The `t`-adic uniformity on `k[[t]]`: the product uniformity with `k` discrete. -/
instance : UniformSpace (Taylor k) := @PowerSeries.WithPiTopology.instUniformSpace k ⊥

/-- The `n`-th coefficient of a series. -/
noncomputable def Taylor.coeff (n : ℕ) : Taylor k →ₗ[k] k := PowerSeries.coeff (R := k) n

section Instances

open PowerSeries.WithPiTopology

/-- `k` with the discrete uniformity, used to transport Mathlib's instances. -/
private abbrev discreteUniformityK : UniformSpace k := ⊥

attribute [local instance] discreteUniformityK

private instance : DiscreteUniformity k := ⟨rfl⟩

instance : IsUniformAddGroup (Taylor k) := inferInstanceAs (IsUniformAddGroup (PowerSeries k))

instance : T2Space (Taylor k) := inferInstanceAs (T2Space (PowerSeries k))

instance : CompleteSpace (Taylor k) := inferInstanceAs (CompleteSpace (PowerSeries k))

instance : IsTopologicalRing (Taylor k) := inferInstanceAs (IsTopologicalRing (PowerSeries k))

/-- The open ideals `t^n k[[t]]` form a basis at `0`. -/
instance : IsLinearTopology (Taylor k) (Taylor k) :=
  inferInstanceAs (IsLinearTopology (MvPowerSeries Unit k) (MvPowerSeries Unit k))

/-- The topology of `k[[t]]` is `k`-linear. -/
instance : IsLinearTopology k (Taylor k) :=
  IsLinearTopology.mk_of_hasBasis' k (IsLinearTopology.hasBasis_submodule (Taylor k))
    fun N r f hf => by
      rw [Algebra.smul_def]
      exact N.smul_mem _ hf

/-- Each coefficient has open kernel. -/
theorem Taylor.isOpen_ker_coeff (n : ℕ) :
    IsOpen (LinearMap.ker (Taylor.coeff k n) : Set (Taylor k)) :=
  (continuous_coeff k n).isOpen_preimage {0} (isOpen_discrete _)

end Instances

/-- `k[[t]]` is a commutative topological associative algebra. -/
theorem Taylor.isCommTopologicalAssocAlgebra : IsCommTopologicalAssocAlgebra k (Taylor k) where
  isLinearTopology_left := inferInstance
  continuous_mul_right a := continuous_mul_const a
  mul_comm := mul_comm

end Taylor

section LoopGl2

/-- A ring whose open two-sided ideals form a basis at `0` has a commutator bracket
that is continuous for `⊗*` (an open ideal `I` has `⁅U₁, U₂⁆`, `⁅x, U₂⁆`, `⁅U₁, y⁆ ⊆ I` for
`U₁ = U₂ = I`). -/
theorem continuous_lie_of_isLinearTopology (A : Type v) [Ring A] [Algebra k A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsLinearTopology A A] [IsLinearTopology Aᵐᵒᵖ A] :
    Continuous[TensorProduct.starTopology (k := k) A A, _]
      (TensorProduct.lift (LinearMap.mk₂ k (fun x y : A => ⁅x, y⁆) add_lie smul_lie lie_add
        lie_smul)) := by
  let _ := TensorProduct.starTopology (k := k) A A
  have _ : IsTopologicalAddGroup (A ⊗[k] A) :=
    Submodule.isTopologicalAddGroup_linearTopologyOf k _
  let B := TensorProduct.lift (LinearMap.mk₂ k (fun x y : A => ⁅x, y⁆) add_lie smul_lie lie_add
    lie_smul)
  refine continuous_of_continuousAt_zero B.toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, IsLinearTopology.hasBasis_twoSidedIdeal.tendsto_right_iff]
  intro I hI
  have hIo : IsOpen (I : Set A) := I.asIdeal.toAddSubgroup.isOpen_of_mem_nhds hI
  let J : Submodule k A := I.asIdeal.restrictScalars k
  have hJ : IsOpen (J : Set A) := hIo
  have hmem : ∀ x y : A, x ∈ I ∨ y ∈ I → B (x ⊗ₜ y) ∈ J := by
    intro x y hxy
    show x * y - y * x ∈ I
    rcases hxy with hx | hy
    · exact I.sub_mem (I.mul_mem_right _ _ hx) (I.mul_mem_left _ _ hx)
    · exact I.sub_mem (I.mul_mem_left _ _ hy) (I.mul_mem_right _ _ hy)
  let L : Submodule k (A ⊗[k] A) := J.comap B
  have hL : IsOpen (L : Set (A ⊗[k] A)) := by
    refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨L, ⟨⟨J, J, hJ, hJ,
      fun x hx y _ => hmem x y (Or.inl hx)⟩, fun x => ⟨J, hJ, fun y hy => hmem x y (Or.inr hy)⟩,
      fun y => ⟨J, hJ, fun x hx => hmem x y (Or.inl hx)⟩⟩, 0, by ext z; simp⟩
  exact Filter.mem_of_superset (hL.mem_nhds L.zero_mem) fun z hz => hz

def LoopGl2 : Type u := PowerSeries (Mat2 k)

noncomputable instance : Ring (LoopGl2 k) := inferInstanceAs (Ring (PowerSeries (Mat2 k)))

noncomputable instance : Algebra k (LoopGl2 k) :=
  inferInstanceAs (Algebra k (PowerSeries (Mat2 k)))

/-- The `t`-adic uniformity on `gl₂(k)[[t]]` (`Mat2 k` carries the discrete uniformity). -/
instance : UniformSpace (LoopGl2 k) := PowerSeries.WithPiTopology.instUniformSpace (Mat2 k)

/-- The constant coefficient `gl₂(k)[[t]] → gl₂(k)`, evaluation at `t = 0`. -/
noncomputable def LoopGl2.evalZero : LoopGl2 k →+* Mat2 k := PowerSeries.constantCoeff (R := Mat2 k)

section Instances

open PowerSeries.WithPiTopology

instance : IsUniformAddGroup (LoopGl2 k) :=
  inferInstanceAs (IsUniformAddGroup (PowerSeries (Mat2 k)))

instance : T2Space (LoopGl2 k) :=
  inferInstanceAs (T2Space (PowerSeries (Mat2 k)))

instance : CompleteSpace (LoopGl2 k) :=
  inferInstanceAs (CompleteSpace (PowerSeries (Mat2 k)))

instance : IsTopologicalRing (LoopGl2 k) :=
  inferInstanceAs (IsTopologicalRing (PowerSeries (Mat2 k)))

/-- The open left ideals `tⁿ gl₂(k)[[t]]` form a basis at `0`. -/
instance : IsLinearTopology (LoopGl2 k) (LoopGl2 k) :=
  inferInstanceAs (IsLinearTopology (MvPowerSeries Unit (Mat2 k))
    (MvPowerSeries Unit (Mat2 k)))

/-- The open right ideals `tⁿ gl₂(k)[[t]]` form a basis at `0`. -/
instance : IsLinearTopology (LoopGl2 k)ᵐᵒᵖ (LoopGl2 k) :=
  inferInstanceAs (IsLinearTopology (MvPowerSeries Unit (Mat2 k))ᵐᵒᵖ
    (MvPowerSeries Unit (Mat2 k)))

/-- The topology of `gl₂(k)[[t]]` is `k`-linear. -/
instance : IsLinearTopology k (LoopGl2 k) :=
  IsLinearTopology.mk_of_hasBasis' k (IsLinearTopology.hasBasis_submodule (LoopGl2 k))
    fun N r f hf => by
      rw [Algebra.smul_def]
      exact N.smul_mem _ hf

/-- Evaluation at `t = 0` is continuous (its target is discrete). -/
theorem LoopGl2.continuous_evalZero : Continuous (LoopGl2.evalZero k) :=
  continuous_constantCoeff (Mat2 k)

end Instances

/-- `gl₂(k)[[t]]` is a topological Lie algebra. -/
theorem LoopGl2.isTopologicalLieAlgebra : IsTopologicalLieAlgebra k (LoopGl2 k) where
  continuous_lie := continuous_lie_of_isLinearTopology k (LoopGl2 k)

end LoopGl2

section EvalRep

/-- `gl₂(k)[[t]]` acts on `k²` by `f · v = f(0) v`. -/
noncomputable instance : Module (LoopGl2 k) (Fin 2 → k) :=
  Module.compHom (Fin 2 → k)
    ((Matrix.toLinAlgEquiv' (R := k) (n := Fin 2)).toRingEquiv.toRingHom.comp (LoopGl2.evalZero k))

theorem LoopGl2.smul_def (f : LoopGl2 k) (v : Fin 2 → k) :
    f • v = Matrix.mulVec (LoopGl2.evalZero k f) v := rfl

instance : IsScalarTower k (LoopGl2 k) (Fin 2 → k) :=
  ⟨fun c f v => by
    rw [LoopGl2.smul_def, LoopGl2.smul_def,
      show LoopGl2.evalZero k (c • f) = c • LoopGl2.evalZero k f from rfl]
    exact Matrix.smul_mulVec c _ v⟩

noncomputable instance : LieRingModule (LoopGl2 k) (Fin 2 → k) :=
  LieRingModule.ofAssociativeModule

instance : LieModule k (LoopGl2 k) (Fin 2 → k) := LieModule.ofAssociativeModule

theorem LoopGl2.lie_def (f : LoopGl2 k) (v : Fin 2 → k) :
    ⁅f, v⁆ = Matrix.mulVec (LoopGl2.evalZero k f) v := rfl

/-- The evaluation representation `k²` of `gl₂(k)[[t]]` is a discrete module: the stabiliser of
`v` is the preimage under the continuous `f ↦ f(0)` of a subset of the discrete `gl₂(k)`. -/
theorem LoopGl2.isDiscrete_evalRep : LieModule.IsDiscrete k (LoopGl2 k) (Fin 2 → k) :=
  ⟨fun v => (LoopGl2.continuous_evalZero k).isOpen_preimage {M : Mat2 k | Matrix.mulVec M v = 0}
    (isOpen_discrete _)⟩

end EvalRep

section Actions

/-- For `C = Vect_k` (`R = k`), an action of `V` from the discrete `X` to the discrete
`Y` in the sense of §19.1 is an action `V × X → Y`: on `X' = span S`, `S` finite, it factors
through `V/U` for `U` the intersection of the open kernels of `v ↦ a(v, s)`, `s ∈ S`. -/
def topologicalActionOfDiscrete {V : Type v} {X : Type w} {Y : Type w} [AddCommGroup V]
    [Module k V] [TopologicalSpace V] [IsTopologicalAddGroup V] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (d : DiscreteAction k V X Y) :
    ModuleTopologicalAction k k V X Y where
  toLinearMap := d.toLinearMap
  map_smul v r x := (d.toLinearMap v).map_smul r x
  exists_isOpen X' hX' := by
    classical
    have hfin := TopologicalActionSanity.finite_of_isDirectSumCompact k hX'
    obtain ⟨S, rfl⟩ : X'.FG := Module.Finite.iff_fg.1 hfin
    refine ⟨⨅ s ∈ S, LinearMap.ker (d.toLinearMap.flip s), ?_, fun v hv x hx => ?_⟩
    · simp only [Submodule.coe_iInf]
      exact isOpen_biInter_finset fun s _ => d.isOpen_ker s
    · simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.flip_apply] at hv
      exact (Submodule.span_le (p := LinearMap.ker (d.toLinearMap v)).2 fun s hs => hv s hs) hx

/-- The evaluation pairing `k[[t]] × k^(ℕ) → k`, `(f, w) ↦ Σ_n w_n f_n`. -/
noncomputable def Taylor.evalPairing : Taylor k →ₗ[k] (ℕ →₀ k) →ₗ[k] k :=
  (Finsupp.linearCombination k fun n => Taylor.coeff k n).flip

/-- The evaluation pairing is an action of `k[[t]]` from the discrete `k^(ℕ)` to `k`: for each
`w`, it kills the open subspace `t^N k[[t]]`, `N` past the support of `w`. -/
noncomputable def Taylor.evalAction : DiscreteAction k (Taylor k) (ℕ →₀ k) k where
  toLinearMap := Taylor.evalPairing k
  isOpen_ker w := by
    classical
    let U : Submodule k (Taylor k) := ⨅ n ∈ w.support, LinearMap.ker (Taylor.coeff k n)
    have hU : IsOpen (U : Set (Taylor k)) := by
      simp only [U, Submodule.coe_iInf]
      exact isOpen_biInter_finset fun n _ => Taylor.isOpen_ker_coeff k n
    refine Submodule.isOpen_mono (U := U) (fun f hf => ?_) hU
    simp only [U, Submodule.mem_iInf, LinearMap.mem_ker] at hf
    simp only [LinearMap.mem_ker, Taylor.evalPairing, LinearMap.flip_flip,
      Finsupp.linearCombination_apply, Finsupp.sum]
    simp only [LinearMap.coe_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun n hn => by rw [LinearMap.smul_apply, hf n hn, smul_zero]

/-- The action of `gl₂(k)[[t]]` on `k²` through `t = 0`, as an action on an object of
`Vect_k`. -/
noncomputable def LoopGl2.evalLieAction :
    ModuleTopologicalLieAction k k (LoopGl2 k) (Fin 2 → k) where
  toModuleTopologicalAction := topologicalActionOfDiscrete k
    ⟨lieBilin k (LoopGl2 k) (Fin 2 → k),
      fun m => (LoopGl2.isDiscrete_evalRep k).isOpen_setOf_lie_eq_zero m⟩
  map_lie x y m := lie_lie x y m

end Actions

section SignRep

open TensorProduct.completedShriek

/-- The sign character `χ`, `χ 0 = 1`, `χ 1 = -1`. -/
def Z2Sign : Z2Fun k := fun g => if g = 0 then 1 else -1

/-- `χ = δ₀ - δ₁`. -/
theorem Z2Sign.eq_delta_sub_delta : Z2Sign k = Z2Fun.delta k 0 - Z2Fun.delta k 1 := by
  rw [Z2Fun.ext_iff']
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  refine ⟨?_, ?_⟩ <;>
    simp [Z2Sign, Z2Fun.delta_apply, h10, sub_eq_add_neg, Z2Fun.add_apply,
      show ∀ f : Z2Fun k, ∀ g, (-f) g = -f g from fun _ _ => rfl]

theorem Z2Sign.apply_zero : Z2Sign k 0 = 1 := if_pos rfl

theorem Z2Sign.apply_one : Z2Sign k 1 = -1 := if_neg (by decide)

/-- The sign character is group-like: `Δ χ = χ ⊗ χ`. -/
theorem Z2Sign.comulAlg :
    Z2Fun.comulAlg k (Z2Sign k) = Z2Sign k ⊗ₜ[k] Z2Sign k := by
  simp only [Z2Fun.comulAlg, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Z2Sign.apply_zero, Z2Sign.apply_one, Z2Sign.eq_delta_sub_delta, TensorProduct.sub_tmul,
    TensorProduct.tmul_sub, TensorProduct.tmul_sub, one_smul, neg_one_smul]
  abel

/-- The coaction `v ↦ χ ⊗ v` of the sign representation. -/
noncomputable def signCoact :
    DiscreteLine k →L[k] (TensorProduct.completedShriek k (Z2Fun k) (DiscreteLine k)).carrier :=
  ⟨shriekCoe (Z2Fun k) (DiscreteLine k) ∘ₗ TensorProduct.mk k (Z2Fun k) (DiscreteLine k)
    (Z2Sign k), continuous_of_discreteTopology⟩

theorem signCoact_apply (v : DiscreteLine k) :
    signCoact k v = shriekCoe (Z2Fun k) (DiscreteLine k) (Z2Sign k ⊗ₜ v) := rfl

/-- The sign representation of `ℤ/2`, as an action of the group ind-scheme `ℤ/2`. -/
noncomputable def signAction :
    IndAffineGroup.Action k (Z2Fun k) (Z2Fun.comul k) (Z2Fun.counit k) (DiscreteLine k) where
  coact := signCoact k
  coassoc φ₁ φ₂ ψ v := by
    rw [signCoact_apply, rslant_shriekCoe_tmul, lslant_shriekCoe_tmul, signCoact_apply,
      rslant_shriekCoe_tmul]
    have hΔ : Z2Fun.comul k (ψ.1 v • Z2Sign k) =
        shriekCoe (Z2Fun k) (Z2Fun k) ((ψ.1 v • Z2Sign k) ⊗ₜ Z2Sign k) := by
      rw [Z2Fun.comul_apply, map_smul, Z2Sign.comulAlg, TensorProduct.smul_tmul']
    rw [hΔ, rslant_shriekCoe_tmul]
    simp only [map_smul, smul_eq_mul]
    ring
  counit_coact v := by
    rw [signCoact_apply, lslant_shriekCoe_tmul, Z2Fun.counit, Z2Fun.evalAt_apply,
      Z2Sign.apply_zero, one_smul]

end SignRep

section Models

open TensorProduct.completedShriek

/-- `ℚ[[t]]` with its `t`-adic topology, the functions on the formal disc, is a commutative
topological associative algebra.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.1 (p. 112). -/
theorem isCommTopAssocAlg_taylorRat : IsCommTopologicalAssocAlgebra ℚ (Taylor ℚ) :=
  Taylor.isCommTopologicalAssocAlgebra ℚ

/-- `gl₂(ℚ)[[t]]` with its `t`-adic topology and commutator bracket is a topological Lie
algebra.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.1 (p. 112). -/
theorem isTopologicalLieAlgebra_loopGl2Rat : IsTopologicalLieAlgebra ℚ (LoopGl2 ℚ) :=
  LoopGl2.isTopologicalLieAlgebra ℚ

/-- The evaluation representation `ℚ²` of `gl₂(ℚ)[[t]]` (`f · v = f(0) v`) is a discrete module.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.1 (p. 112). -/
theorem isDiscrete_loopGl2Rat_evalRep : LieModule.IsDiscrete ℚ (LoopGl2 ℚ) (Fin 2 → ℚ) :=
  LoopGl2.isDiscrete_evalRep ℚ

/-- The evaluation pairing `ℚ[[t]] × ℚ^(ℕ) → ℚ`, `(f, w) ↦ Σ_n w_n f_n`, is an action `V × X → Y`
in `C = Vect_ℚ`, in the module form.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.6 (p. 116). -/
noncomputable def moduleTopologicalAction_evalPairingRat :
    ModuleTopologicalAction ℚ ℚ (Taylor ℚ) (ℕ →₀ ℚ) ℚ :=
  topologicalActionOfDiscrete ℚ (Taylor.evalAction ℚ)

/-- The action of `gl₂(ℚ)[[t]]` on `ℚ² ∈ Vect_ℚ` through evaluation at `t = 0`, in the module
form.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.8 (p. 118). -/
noncomputable def moduleTopLieAction_loopGl2Rat_evalRep :
    ModuleTopologicalLieAction ℚ ℚ (LoopGl2 ℚ) (Fin 2 → ℚ) :=
  LoopGl2.evalLieAction ℚ

/-- The evaluation pairing `ℚ[[t]] × ℚ^(ℕ) → ℚ` as an action `V × X → Y` in the general sense,
at `C = Vect_ℚ = ModuleCat ℚ` (which satisfies (*)).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.6 (p. 116). -/
theorem nonempty_topAction_evalPairingRat :
    Nonempty (TopologicalAction ℚ (ModuleCat.{0} ℚ)
      (TopologicalActionSanity.isGeneratedByCompactSubobjects_moduleCat ℚ) (Taylor ℚ)
      (ModuleCat.of ℚ (ℕ →₀ ℚ)) (ModuleCat.of ℚ ℚ)) :=
  ((topologicalAction_moduleCat_iff ℚ ℚ (Taylor ℚ) (ℕ →₀ ℚ) ℚ
    (TopologicalActionSanity.isGeneratedByCompactSubobjects_moduleCat ℚ)
    (Taylor.evalPairing ℚ)).2 ⟨moduleTopologicalAction_evalPairingRat, rfl⟩).elim fun a _ => ⟨a⟩

/-- The action of `gl₂(ℚ)[[t]]` on `ℚ²` through evaluation at `t = 0`, viewed as an action, in
the general sense, of a topological Lie algebra on an object of `C = Vect_ℚ = ModuleCat ℚ`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.8 (p. 118). -/
theorem nonempty_topLieAction_loopGl2Rat :
    Nonempty (TopologicalLieAction ℚ (ModuleCat.{0} ℚ)
      (TopologicalActionSanity.isGeneratedByCompactSubobjects_moduleCat ℚ) (LoopGl2 ℚ)
      (ModuleCat.of ℚ (Fin 2 → ℚ))) :=
  ((topologicalLieAction_moduleCat_iff ℚ ℚ (LoopGl2 ℚ) (Fin 2 → ℚ)
    (TopologicalActionSanity.isGeneratedByCompactSubobjects_moduleCat ℚ)
    moduleTopLieAction_loopGl2Rat_evalRep.toLinearMap).2
      ⟨moduleTopLieAction_loopGl2Rat_evalRep, rfl⟩).elim fun a _ => ⟨a⟩

/-- The constant group scheme `ℤ/2` over `ℚ`: `O_G = ℚ^{ℤ/2}` (discrete), comultiplication
`Δ f (g, h) = f (g + h)` and counit `ε f = f 0`, is co-associative and co-unital.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.2 (p. 112). -/
theorem isCoassocCounital_z2Rat :
    IndAffineGroup.IsCoassocCounital ℚ (Z2Fun ℚ) (Z2Fun.comul ℚ) (Z2Fun.counit ℚ) :=
  TopologicalActionSanity.Z2Fun.isCoassocCounital ℚ

/-- The constant group scheme `ℤ/2` over `ℚ` (`O_G = ℚ^{ℤ/2}`, `Δ f (g, h) = f (g + h)`,
`ε f = f 0`) acting on the sign line by the coaction `v ↦ χ ⊗ v`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.2 (pp. 112–113). -/
noncomputable def indAffineGroupAction_z2Rat_sign :
    IndAffineGroup.Action ℚ (Z2Fun ℚ) (Z2Fun.comul ℚ) (Z2Fun.counit ℚ) (DiscreteLine ℚ) :=
  signAction ℚ

/-- The sign action is not the trivial action: slanting its coaction with evaluation at
`1 ∈ ℤ/2` gives `-v` (slanting with the counit gives `v`). -/
theorem indAffineGroupAction_z2Rat_sign_nontrivial (v : DiscreteLine ℚ) :
    TensorProduct.completedShriek.lslant (Z2Fun ℚ) (DiscreteLine ℚ) (Z2Fun.evalAt ℚ 1)
      (indAffineGroupAction_z2Rat_sign.coact v) = -v := by
  rw [show indAffineGroupAction_z2Rat_sign.coact v =
    shriekCoe (Z2Fun ℚ) (DiscreteLine ℚ) (Z2Sign ℚ ⊗ₜ v) from rfl, lslant_shriekCoe_tmul,
    Z2Fun.evalAt_apply, Z2Sign.apply_one, neg_one_smul]

end Models

end RT.Witnesses.Topology.Algebra.Module.TopologicalAction
