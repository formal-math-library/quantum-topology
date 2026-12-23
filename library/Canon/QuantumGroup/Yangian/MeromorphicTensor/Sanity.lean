import Canon.Lemmas.QuantumGroup.GTL.Tensor.TwistEquation
import Canon.Lemmas.QuantumGroup.TCartanInverse
import Canon.Lemmas.QuantumGroup.Yangian.EvalPairSlTwoScale
import Canon.Lemmas.QuantumGroup.Yangian.GTLEvalSlTwo
import Canon.Lemmas.QuantumGroup.Yangian.MeromorphicTensorClauses
import Canon.Lemmas.QuantumGroup.Yangian.TrivialActions
import Canon.QuantumGroup.Yangian.GautamToledanoLaredo.Sanity
import Canon.QuantumGroup.Yangian.MeromorphicTensor
import Canon.QuantumGroup.Yangian.Poles.Sanity
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Tactic

/-!
# Tests of meromorphic tensor structures

On the trivial modules of the Yangian of `sl(2)`, `ħ = i`, the identity is a meromorphic tensor
structure, also with another value at `s = 0`, and neither `0` nor `exp` times it is one.  On killed
two-dimensional modules, none of whose tensor products is two-dimensional, meromorphy and naturality
are seen alone; in all dimensions, naturality for maps that are no isomorphisms.  At a wrong
parameter `q` the functor has no values, so there is no tensor structure.  These use the auxiliary
form for a class of modules.  On the whole domain of the functor a structure exists, and the
identity is none: it fails on two evaluation modules.  There too the direction of the operators is
seen: the twists, which solve the difference equation of the commutative R-matrix, are a structure
and their inverses are none.
-/

noncomputable section

open CategoryTheory Filter Topology TensorProduct
open scoped ModuleCat

namespace QuantumGroup.MeromorphicTensorSanity

open Yangian YangianTrivial YangianEvalSlTwo LoopEvalSlTwo YangianEvalPair

/-- A constant nonzero scalar is a meromorphic tensor structure on the trivial modules. -/
theorem isMeromorphicTensorStructure_scalar (a : ℂ) (ha : a ≠ 0) (c : Bool → Fin 1 → ℂ)
    (hc : ∀ i, c true i * c false i =
      CartanDatum.slTwo.d i * Complex.Gamma (Complex.I * CartanDatum.slTwo.d i) ^ 2) :
    IsMeromorphicTensorStructureOn CartanDatum.slTwo Complex.I qI c
      (fun V => IsTrivialModule CartanDatum.slTwo Complex.I V) (fun _ _ _ => a • 1) :=
  ⟨I_ne_ratCast,
   rfl,
   hc,
   fun V hV => (exists_image_of_isKilled (n := 0) hV.2 hV.1 hc).1,
   fun V W _ _ φ t => fun _ _ => analyticAt_const.meromorphicAt,
   fun V V' W W' _ _ _ _ f g => Eventually.of_forall fun s t => by simp,
   fun V W _ _ => Eventually.of_forall fun s => by
    simpa [Algebra.smul_def] using (Ne.isUnit ha).map (algebraMap ℂ (Module.End ℂ (V ⊗[ℂ] W))),
   fun V W hV hW => Eventually.of_forall fun s U e GV GW GU T gV gW gU t _ hU hgV hgW hgU
      hT b x => by
    have := Module.finite_of_finrank_eq_succ (n := 0) hV.1
    have := Module.finite_of_finrank_eq_succ (n := 0) hW.1
    have := Module.finite_of_finrank_eq_succ (n := 0) hU.1
    have := Module.Finite.equiv gV
    have := Module.Finite.equiv gW
    have hGV := isAugmented_of_isGTLAction hV.2 hgV
    have hGW := isAugmented_of_isGTLAction hW.2 hgW
    exact (hGV.tensor hGW hT).comm_smul qPow_sub_inv_ne_zero (isAugmented_of_isGTLAction hU.2 hgU)
      (gU.toLinearMap ∘ₗ e.toLinearMap ∘ₗ (a • 1 : Module.End ℂ (V ⊗[ℂ] W)) ∘ₗ
        (TensorProduct.congr gV gW).symm.toLinearMap ∘ₗ t.symm.toLinearMap) b x,
   fun U V W _ _ _ => Eventually.of_forall fun s₁ => Eventually.of_forall fun s₂ UV VW e₁ e₂ _ _
      _ _ x => by
    simp [LinearMap.rTensor_smul, LinearMap.lTensor_smul, Module.End.one_eq_id, smul_smul]⟩

/-- **Example.** The identity is a meromorphic tensor structure on the trivial modules, with the
constants `Γ(ħ)`. -/
theorem exists_isMeromorphicTensorStructure_trivial :
    ∃ J, IsMeromorphicTensorStructureOn CartanDatum.slTwo Complex.I qI
      (fun _ _ => Complex.Gamma Complex.I)
      (fun V => IsTrivialModule CartanDatum.slTwo Complex.I V) J :=
  ⟨_, isMeromorphicTensorStructure_scalar 1 one_ne_zero _ gamma_const⟩

/-- The clauses are asked for generic `s`: the operators may be changed on a discrete set. -/
theorem isMeromorphicTensorStructureOn_congr {I : Type} {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ}
    {c : Bool → I → ℂ} {P : ObjectProperty (ModuleCat.{0} (Yangian C ħ))}
    {J J' : ∀ V W : ModuleCat.{0} (Yangian C ħ), ℂ → Module.End ℂ (V ⊗[ℂ] W)}
    (h : IsMeromorphicTensorStructureOn C ħ q c P J)
    (hJ : ∀ᶠ s in codiscrete ℂ, ∀ V W, J' V W s = J V W s) :
    IsMeromorphicTensorStructureOn C ħ q c P J' := by
  refine ⟨h.irrational, h.q_eq, h.const, h.domain, fun V W hV hW φ t z hz => ?_,
    fun V V' W W' hV hV' hW hW' f g => ?_, fun V W hV hW => ?_, fun V W hV hW => ?_,
    fun U V W hU hV hW => ?_⟩
  · exact (h.meromorphic V W hV hW φ t z hz).congr
      ((YangianTrivial.eventually_nhdsNE hJ z).mono fun s hs => by simp only [hs])
  · filter_upwards [h.natural V V' W W' hV hV' hW hW' f g, hJ] with s hs hs'
    simpa only [hs'] using hs
  · filter_upwards [h.isUnit V W hV hW, hJ] with s hs hs'
    rwa [hs']
  · filter_upwards [h.intertwines V W hV hW, hJ] with s hs hs'
    simpa only [hs'] using hs
  · filter_upwards [h.hexagon U V W hU hV hW, hJ] with s₁ hs₁ hs₁'
    filter_upwards [hs₁, hJ, (GTL.tendsto_add_codiscrete s₁).eventually hJ] with s₂ hs₂ hs₂' hs
    rw [add_comm s₂] at hs
    simpa only [hs₁', hs₂', hs] using hs₂

/-- **Example.** On the trivial modules the identity, with `0` in its place at `s = 0`, is a
meromorphic tensor structure. -/
theorem isMeromorphicTensorStructure_off_zero :
    IsMeromorphicTensorStructureOn CartanDatum.slTwo Complex.I qI
      (fun _ _ => Complex.Gamma Complex.I)
      (fun V => IsTrivialModule CartanDatum.slTwo Complex.I V)
      (fun _ _ s => if s = 0 then 0 else 1) := by
  refine isMeromorphicTensorStructureOn_congr
    (isMeromorphicTensorStructure_scalar 1 one_ne_zero _ gamma_const) ?_
  filter_upwards [(Set.finite_singleton (0 : ℂ)).compl_mem_codiscrete] with s hs V W
  rw [if_neg (show s ≠ 0 from hs), one_smul]

/-- The intertwining clause is not empty on this class: the trivial line, its image under the
functor and their tensor products exist at every `s`. -/
theorem exists_trivial_graph (s : ℂ) :
    let V := YangianTrivial.module 1
    let G := loopModule 1
    IsTrivialModule CartanDatum.slTwo Complex.I V ∧
      (∃ g : V ≃ₗ[ℂ] G,
        IsGTLAction (q := qI) CartanDatum.slTwo Complex.I (fun _ _ => Complex.Gamma Complex.I) g) ∧
      (∃ e : V ⊗[ℂ] V ≃ₗ[ℂ] V, IsDrinfeldTensor CartanDatum.slTwo Complex.I s e) ∧
      ∃ t : G ⊗[ℂ] G ≃ₗ[ℂ] G, QuantumAffine.IsDrinfeldTensor CartanDatum.slTwo qI
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * s)) (Complex.exp_ne_zero _)) t := by
  intro V G
  let line : (Fin 1 → ℂ) ≃ₗ[ℂ] ℂ := LinearEquiv.funUnique (Fin 1) ℂ ℂ
  have hV := isKilled_module 1
  have hG := isAugmented_loopModule 1
  refine ⟨isTrivialModule_module, ⟨_, isGTLAction_of_isAugmented hV I_ne_ratCast rfl (fun i => ?_) hG
    ((moduleEquiv 1).symm.trans (loopModuleEquiv 1))⟩, ⟨_, YangianTrivial.isDrinfeldTensor hV hV hV
      s ((TensorProduct.congr ((moduleEquiv 1).symm.trans line)
        ((moduleEquiv 1).symm.trans line)).trans ((TensorProduct.lid ℂ ℂ).trans
          (line.symm.trans (moduleEquiv 1))))⟩, ⟨_, hG.isDrinfeldTensor hG hG _
      ((TensorProduct.congr ((loopModuleEquiv 1).symm.trans line)
        ((loopModuleEquiv 1).symm.trans line)).trans ((TensorProduct.lid ℂ ℂ).trans
          (line.symm.trans (loopModuleEquiv 1))))⟩⟩
  simp [show CartanDatum.slTwo.d i = 1 from Subsingleton.elim 0 i ▸ rfl, sq]

/-- For generic `s` a meromorphic tensor structure gives an isomorphism of modules of the quantum
loop algebra from `Γ(V) ⊗_ζ Γ(W)` to `Γ(V ⊗_s W)`. -/
theorem eventually_nonempty_equiv {I : Type} {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ}
    {c : Bool → I → ℂ} {P : ObjectProperty (ModuleCat.{0} (Yangian C ħ))}
    {J : ∀ V W : ModuleCat.{0} (Yangian C ħ), ℂ → Module.End ℂ (V ⊗[ℂ] W)}
    (h : IsMeromorphicTensorStructureOn C ħ q c P J) {V W : ModuleCat.{0} (Yangian C ħ)}
    (hV : P V) (hW : P W) :
    ∀ᶠ s in codiscrete ℂ, ∀ (U : ModuleCat.{0} (Yangian C ħ)) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U)
      (GV GW GU T : ModuleCat.{0} (QuantumAffine C q)) (gV : V ≃ₗ[ℂ] GV) (gW : W ≃ₗ[ℂ] GW)
      (gU : U ≃ₗ[ℂ] GU) (t : GV ⊗[ℂ] GW ≃ₗ[ℂ] T),
      IsDrinfeldTensor C ħ s e → P U → IsGTLAction (q := q) C ħ c gV →
      IsGTLAction (q := q) C ħ c gW → IsGTLAction (q := q) C ħ c gU →
      QuantumAffine.IsDrinfeldTensor C q
        (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * s)) (Complex.exp_ne_zero _)) t →
      Nonempty (T ≃ₗ[QuantumAffine C q] GU) := by
  filter_upwards [h.isUnit V W hV hW, h.intertwines V W hV hW] with s hs hi U e GV GW GU T gV gW gU
    t he hU hgV hgW hgU ht
  have hb : Function.Bijective (J V W s) := (Module.End.isUnit_iff _).1 hs
  let Θ : T ≃ₗ[ℂ] GU := t.symm ≪≫ₗ (TensorProduct.congr gV gW).symm ≪≫ₗ
    LinearEquiv.ofBijective (J V W s) hb ≪≫ₗ e ≪≫ₗ gU
  exact ⟨{ Θ with map_smul' := hi U e GV GW GU T gV gW gU t he hU hgV hgW hgU ht }⟩

/-- **Example.** For every finite-type datum, parameter and constants there is a meromorphic tensor
structure on the functor, whose domain is all non-congruent modules. -/
theorem exists_isMeromorphicTensorStructure {I : Type} [Fintype I]
    {C : CartanDatum I} (hC : C.IsFiniteType) {ħ : ℂ} (hħ : ∀ r : ℚ, ħ ≠ r) {q : ℂˣ}
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * ħ)) {c : Bool → I → ℂ}
    (hc : ∀ i, c true i * c false i = C.d i * Complex.Gamma (ħ * C.d i) ^ 2) :
    ∃ J, IsMeromorphicTensorStructure C ħ q c J := by
  classical
  obtain ⟨l, cT, hcT⟩ := CartanDatum.exists_isTCartanInverse hC
  exact ⟨_, GTL.isMeromorphicTensorStructure_twistStructure hħ hq hc hcT
    (GTL.stepShift_ne_of_ne_zero hcT.1 (GTL.ne_zero_of_irrational hħ))⟩

/-- Every module of the class has an image under the functor, and only one: two images give the
same action on the underlying space.  So the intertwining clause compares definite modules. -/
theorem exists_image_unique {I : Type} [Fintype I] {C : CartanDatum I} {ħ : ℂ} {q : ℂˣ}
    {c : Bool → I → ℂ} {P : ObjectProperty (ModuleCat.{0} (Yangian C ħ))}
    {J : ∀ V W : ModuleCat.{0} (Yangian C ħ), ℂ → Module.End ℂ (V ⊗[ℂ] W)}
    (h : IsMeromorphicTensorStructureOn C ħ q c P J) (V : ModuleCat.{0} (Yangian C ħ)) (hV : P V) :
    ∃ (G : ModuleCat.{0} (QuantumAffine C q)) (g : V ≃ₗ[ℂ] G),
      IsGTLAction (q := q) C ħ c g ∧
      ∀ (G' : ModuleCat.{0} (QuantumAffine C q)) (g' : V ≃ₗ[ℂ] G'),
        IsGTLAction (q := q) C ħ c g' → ∀ (a : QuantumAffine C q) (v : V),
          g'.symm (a • g' v) = g.symm (a • g v) := by
  have := (h.domain V hV).1
  have hx := (YangianPolesTests.isNonCongruentModule_iff C ħ V).1 (h.domain V hV)
  obtain ⟨G, g, hg⟩ := GTL.exists_isGTLAction h.q_eq h.irrational h.const V hx
  have hb : GTL.HasBoundIn C ħ V (xiPoles C ħ V) :=
    GTL.hasBoundIn_xiPoles (by simpa using h.irrational 0) V
  refine ⟨G, g, hg, fun G' g' hg' a v => ?_⟩
  exact (GTL.eq_gtlHom hx h.q_eq h.irrational h.const hb G' g' hg' a v).trans
    (GTL.eq_gtlHom hx h.q_eq h.irrational h.const hb G g hg a v).symm

/-- At a rational parameter there is no functor, so there is no tensor structure, for any class. -/
theorem not_isMeromorphicTensorStructure_rational {I : Type} {C : CartanDatum I} {q : ℂˣ}
    {c : Bool → I → ℂ} {r : ℚ} {P : ObjectProperty (ModuleCat.{0} (Yangian C (r : ℂ)))}
    {J : ∀ V W : ModuleCat.{0} (Yangian C (r : ℂ)), ℂ → Module.End ℂ (V ⊗[ℂ] W)} :
    ¬ IsMeromorphicTensorStructureOn C (r : ℂ) q c P J := fun h => h.irrational r rfl

/-- The constants are a datum of the functor: with `c = 0` for `sl₂`, `ħ = i`, there is no tensor
structure. -/
theorem not_isMeromorphicTensorStructure_zero_const
    {P : ObjectProperty (ModuleCat.{0} (Yangian CartanDatum.slTwo Complex.I))}
    {J : ∀ V W : ModuleCat.{0} (Yangian CartanDatum.slTwo Complex.I),
      ℂ → Module.End ℂ (V ⊗[ℂ] W)} :
    ¬ IsMeromorphicTensorStructureOn CartanDatum.slTwo Complex.I qI (fun _ _ => 0) P J := fun h => by
  have h1 := h.const 0
  have hI : Complex.Gamma Complex.I ≠ 0 :=
    Complex.Gamma_ne_zero fun m e => by simpa using congrArg Complex.im e
  exact hI (by simpa [show CartanDatum.slTwo.d 0 = 1 from rfl] using h1.symm)

/-- **Non-example.** The zero maps are not generically invertible. -/
theorem not_isMeromorphicTensorStructure_zero :
    ¬ IsMeromorphicTensorStructureOn CartanDatum.slTwo Complex.I qI
      (fun _ _ => Complex.Gamma Complex.I)
      (fun V => IsTrivialModule CartanDatum.slTwo Complex.I V) (fun _ _ _ => 0) := by
  intro h
  obtain ⟨s, hs⟩ := (YangianTrivial.eventually_nhdsNE
    (h.isUnit _ _ isTrivialModule_module isTrivialModule_module) 0).exists
  have : Nontrivial (YangianTrivial.module 1) := (moduleEquiv 1).injective.nontrivial
  have : Module.Finite ℂ (YangianTrivial.module 1) := Module.Finite.equiv (moduleEquiv 1)
  rw [isUnit_zero_iff] at hs
  have h2 := LinearMap.congr_fun hs
  have h1 : Subsingleton (YangianTrivial.module 1 ⊗[ℂ] YangianTrivial.module 1) :=
    ⟨fun x y => (h2 x).symm.trans (h2 y)⟩
  have := Module.finrank_zero_of_subsingleton (R := ℂ)
    (M := YangianTrivial.module 1 ⊗[ℂ] YangianTrivial.module 1)
  rw [Module.finrank_tensorProduct, finrank_module] at this
  omega

/-- **Non-example.** `exp` times the identity is natural, meromorphic and invertible, but the two
ways round the hexagon differ by the factor `exp s₂`. -/
theorem not_isMeromorphicTensorStructure_exp :
    ¬ IsMeromorphicTensorStructureOn CartanDatum.slTwo Complex.I qI
      (fun _ _ => Complex.Gamma Complex.I)
      (fun V => IsTrivialModule CartanDatum.slTwo Complex.I V)
      (fun _ _ s => Complex.exp s • 1) := by
  intro h
  have hV := isKilled_module 1
  have hT := isTrivialModule_module
  let line : YangianTrivial.module 1 ≃ₗ[ℂ] ℂ :=
    (moduleEquiv 1).symm.trans (LinearEquiv.funUnique (Fin 1) ℂ ℂ)
  let e : YangianTrivial.module 1 ⊗[ℂ] YangianTrivial.module 1 ≃ₗ[ℂ] YangianTrivial.module 1 :=
    (TensorProduct.congr line line).trans ((TensorProduct.lid ℂ ℂ).trans line.symm)
  obtain ⟨s₁, h₁⟩ := (YangianTrivial.eventually_nhdsNE (h.hexagon _ _ _ hT hT hT) 0).exists
  have h2 : ∀ᶠ s₂ in codiscrete ℂ, Complex.exp s₂ = 1 := by
    filter_upwards [h₁] with s₂ hs
    have hx := hs _ _ e e (YangianTrivial.isDrinfeldTensor hV hV hV _ e)
      (YangianTrivial.isDrinfeldTensor hV hV hV _ e) hT hT
      ((line.symm 1 ⊗ₜ line.symm 1) ⊗ₜ line.symm 1)
    simp only [LinearMap.rTensor, LinearMap.lTensor, map_smul, LinearMap.smul_apply,
      Module.End.one_apply, map_tmul, LinearMap.id_apply, assoc_tmul, congr_tmul, congr_symm_tmul,
      LinearEquiv.refl_apply, LinearEquiv.refl_symm, LinearEquiv.symm_apply_apply, tmul_smul,
      ← smul_tmul', smul_smul] at hx
    have hx' := congrArg (fun z => TensorProduct.lid ℂ ℂ ((TensorProduct.map line.toLinearMap
      ((TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ
        (TensorProduct.congr line line).toLinearMap)) z)) hx
    simp [Complex.exp_add] at hx'
    exact hx'
  have h3 : Tendsto Complex.exp (𝓝[≠] (1 : ℂ)) (𝓝 1) :=
    tendsto_const_nhds.congr' ((YangianTrivial.eventually_nhdsNE h2 1).mono fun s hs => hs.symm)
  have h4 := tendsto_nhds_unique h3
    (Complex.continuous_exp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [← Complex.exp_zero, Complex.exp_eq_exp_iff_exists_int] at h4
  obtain ⟨n, hn⟩ := h4
  have h5 := congrArg Complex.re hn
  simp at h5

/-- **Non-example.** At `q = 1`, which is not `exp(πiħ)`, the functor has no values, so the
identity is no tensor structure on it. -/
theorem not_isMeromorphicTensorStructure_wrong_parameter :
    ¬ IsMeromorphicTensorStructureOn CartanDatum.slTwo Complex.I (1 : ℂˣ)
      (fun _ _ => Complex.Gamma Complex.I)
      (fun V => IsTrivialModule CartanDatum.slTwo Complex.I V) (fun _ _ _ => 1) := by
  intro h
  have h2 := congrArg (fun z : ℂ => ‖z‖) h.q_eq
  simp [Complex.norm_exp] at h2
  linarith [Real.exp_lt_one_iff.2 (neg_lt_zero.2 Real.pi_pos)]

/-- **Non-example.** A scalar that is `1` on the real axis and `2` off it is not meromorphic. -/
theorem not_isMeromorphicTensorStructure_step :
    ¬ IsMeromorphicTensorStructureOn CartanDatum.slTwo Complex.I qI
      (fun _ _ => Complex.Gamma Complex.I) (fun V => Module.finrank ℂ V = 2 ∧ IsKilled CartanDatum.slTwo Complex.I V)
      (fun _ _ s => (if s.im = 0 then 1 else 2 : ℂ) • 1) := by
  intro h
  let v : YangianTrivial.module 2 := moduleEquiv 2 ![1, 0]
  let p : YangianTrivial.module 2 →ₗ[ℂ] ℂ :=
    (LinearMap.proj 0).comp (moduleEquiv 2).symm.toLinearMap
  have hf := h.meromorphic _ _ ⟨finrank_module 2, isKilled_module 2⟩ ⟨finrank_module 2, isKilled_module 2⟩
    ((TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map p p) (v ⊗ₜ v) (0 : ℂ)
    (Set.mem_univ _)
  have hp : p v = 1 := by simp [p, v]
  simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul, LinearMap.comp_apply,
    TensorProduct.map_tmul, hp, LinearEquiv.coe_coe, TensorProduct.lid_tmul, smul_eq_mul,
    mul_one] at hf
  rcases (hf.sub (analyticAt_const (v := (2 : ℂ))).meromorphicAt)
    |>.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h0)
    have := @hball ((ε / 2 : ℝ) : ℂ) (by simp [abs_of_pos hε]; linarith) (by simp [hε.ne'])
    simp at this
    norm_num at this
  · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h0)
    have := @hball ((ε / 2 : ℝ) * Complex.I) (by simp [abs_of_pos hε]; linarith) (by simp [hε.ne'])
    simp [hε.ne'] at this

/-- Every linear map between trivial modules is a homomorphism. -/
theorem exists_hom_eq {m n : ℕ}
    (σ : YangianTrivial.module m →ₗ[ℂ] YangianTrivial.module n) :
    ∃ f : YangianTrivial.module m ⟶ YangianTrivial.module n, ∀ v, f v = σ v := by
  let χ : Yangian CartanDatum.slTwo Complex.I →ₐ[ℂ] ℂ :=
    RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ fun _ => (0 : ℂ), zero_rel⟩
  have hs : ∀ (k : ℕ) (a : Yangian CartanDatum.slTwo Complex.I) (v : YangianTrivial.module k),
      a • v = χ a • v := fun k a v => by
    obtain ⟨u, rfl⟩ := (moduleEquiv k).surjective v
    rw [← LinearEquiv.map_smul]
    rfl
  exact ⟨ModuleCat.ofHom
    { toFun := σ
      map_add' := σ.map_add
      map_smul' := fun a v => (congrArg σ (hs m a v)).trans
        ((map_smul σ _ _).trans (hs n a (σ v)).symm) }, fun _ => rfl⟩

/-- There are invertible operators, one on each module, that do not commute with the homomorphisms
of some killed plane. -/
theorem exists_isUnit_not_comm :
    ∃ A : ∀ V : ModuleCat.{0} (Yangian CartanDatum.slTwo Complex.I), Module.End ℂ V,
      (∀ V, IsUnit (A V)) ∧
      ∃ (V : ModuleCat.{0} (Yangian CartanDatum.slTwo Complex.I)) (f : V ⟶ V) (v : V)
        (φ : Module.Dual ℂ V),
        (Module.finrank ℂ V = 2 ∧ IsKilled CartanDatum.slTwo Complex.I V) ∧ φ v = 1 ∧
          A V (f v) ≠ f (A V v) := by
  classical
  let A : ∀ V : ModuleCat.{0} (Yangian CartanDatum.slTwo Complex.I), Module.End ℂ V := fun V =>
    if hV : Module.finrank ℂ V = 2 then
      have := Module.finite_of_finrank_eq_succ (n := 1) hV
      1 + ((Module.finBasisOfFinrankEq ℂ V hV).coord 0).smulRight
        (Module.finBasisOfFinrankEq ℂ V hV 0)
    else 1
  have hA : ∀ V, IsUnit (A V) := fun V => by
    by_cases hV : Module.finrank ℂ V = 2
    · simp only [A, dif_pos hV]
      set b := @Module.finBasisOfFinrankEq ℂ V _ _ _ _ _
        (Module.finite_of_finrank_eq_succ (n := 1) hV) 2 hV
      set P := (b.coord 0).smulRight (b 0)
      have hP : P * P = P := LinearMap.ext fun v => by simp [P]
      exact ⟨⟨1 + P, 1 - (2 : ℂ)⁻¹ • P,
        by simp [mul_sub, add_mul, hP]; module, by simp [sub_mul, mul_add, hP]; module⟩, rfl⟩
    · simp [A, dif_neg hV]
  set V := YangianTrivial.module 2
  have hV : Module.finrank ℂ V = 2 := finrank_module 2
  have := Module.finite_of_finrank_eq_succ (n := 1) hV
  set b := Module.finBasisOfFinrankEq ℂ V hV
  let σ : V →ₗ[ℂ] V := b.constr ℂ ![b 1, b 0]
  obtain ⟨f, hf⟩ := exists_hom_eq σ
  refine ⟨A, hA, V, f, b 0, b.coord 0, ⟨hV, isKilled_module 2⟩, by simp, fun h => ?_⟩
  have hx := congrArg (b.coord 1) h
  simp [hf, σ, A, dif_pos hV, b] at hx

/-- **Non-example.** Invertible operators independent of `s` that are natural in the second factor
alone are no meromorphic tensor structure. -/
theorem exists_natural_right_not_left :
    ∃ J : ∀ V W : ModuleCat.{0} (Yangian CartanDatum.slTwo Complex.I),
        ℂ → Module.End ℂ (V ⊗[ℂ] W),
      (∀ V W s, IsUnit (J V W s) ∧ J V W s = J V W 0) ∧
      (∀ (V W W' : ModuleCat.{0} (Yangian CartanDatum.slTwo Complex.I)) (s : ℂ) (g : W ⟶ W'),
        J V W' s ∘ₗ LinearMap.lTensor V (g.hom.restrictScalars ℂ) =
          LinearMap.lTensor V (g.hom.restrictScalars ℂ) ∘ₗ J V W s) ∧
      ¬ IsMeromorphicTensorStructureOn CartanDatum.slTwo Complex.I qI
        (fun _ _ => Complex.Gamma Complex.I)
        (fun V => Module.finrank ℂ V = 2 ∧ IsKilled CartanDatum.slTwo Complex.I V) J := by
  obtain ⟨A, hA, V, f, v, φ, hP, hφ, hv⟩ := exists_isUnit_not_comm
  refine ⟨fun V W _ => LinearMap.rTensor W (A V),
    fun V W _ => ⟨(hA V).map (Module.End.rTensorAlgHom ℂ V W), rfl⟩,
    fun V W W' _ g => by
      rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor], fun h => hv ?_⟩
  obtain ⟨s, hs⟩ :=
    (YangianTrivial.eventually_nhdsNE (h.natural V V V V hP hP hP hP f (𝟙 V)) 0).exists
  have hx := congrArg (fun z => TensorProduct.rid ℂ V (LinearMap.lTensor V φ z)) (hs (v ⊗ₜ v))
  simpa [hφ] using hx

/-- **Non-example.** Invertible operators independent of `s` that are natural in the first factor
alone are no meromorphic tensor structure. -/
theorem exists_natural_left_not_right :
    ∃ J : ∀ V W : ModuleCat.{0} (Yangian CartanDatum.slTwo Complex.I),
        ℂ → Module.End ℂ (V ⊗[ℂ] W),
      (∀ V W s, IsUnit (J V W s) ∧ J V W s = J V W 0) ∧
      (∀ (V V' W : ModuleCat.{0} (Yangian CartanDatum.slTwo Complex.I)) (s : ℂ) (f : V ⟶ V'),
        J V' W s ∘ₗ LinearMap.rTensor W (f.hom.restrictScalars ℂ) =
          LinearMap.rTensor W (f.hom.restrictScalars ℂ) ∘ₗ J V W s) ∧
      ¬ IsMeromorphicTensorStructureOn CartanDatum.slTwo Complex.I qI
        (fun _ _ => Complex.Gamma Complex.I)
        (fun V => Module.finrank ℂ V = 2 ∧ IsKilled CartanDatum.slTwo Complex.I V) J := by
  obtain ⟨A, hA, V, f, v, φ, hP, hφ, hv⟩ := exists_isUnit_not_comm
  refine ⟨fun V W _ => LinearMap.lTensor V (A W),
    fun V W _ => ⟨(hA W).map (Module.End.lTensorAlgHom ℂ W V), rfl⟩,
    fun V V' W _ f => by
      rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor], fun h => hv ?_⟩
  obtain ⟨s, hs⟩ :=
    (YangianTrivial.eventually_nhdsNE (h.natural V V V V hP hP hP hP (𝟙 V) f) 0).exists
  have hx := congrArg (fun z => TensorProduct.lid ℂ V (LinearMap.rTensor V φ z)) (hs (v ⊗ₜ v))
  simpa [hφ] using hx

/-- **Non-example.** Invertible operators independent of `s` that are not natural are no
meromorphic tensor structure. -/
theorem exists_constant_not_natural :
    ∃ J : ∀ V W : ModuleCat.{0} (Yangian CartanDatum.slTwo Complex.I),
        ℂ → Module.End ℂ (V ⊗[ℂ] W),
      (∀ V W s, IsUnit (J V W s) ∧ J V W s = J V W 0) ∧
      ¬ IsMeromorphicTensorStructureOn CartanDatum.slTwo Complex.I qI
        (fun _ _ => Complex.Gamma Complex.I) (fun V => Module.finrank ℂ V = 2 ∧ IsKilled CartanDatum.slTwo Complex.I V) J :=
  let ⟨J, h, _, h'⟩ := exists_natural_right_not_left
  ⟨J, h, h'⟩

/-- **Non-example.** Constant nonzero scalars that depend on the dimensions alone commute with all
isomorphisms, and those of the form `h(mn) / (h(m)h(n))` satisfy the hexagon identity; but they need
not commute with the inclusion of a line in a plane. -/
theorem exists_dimension_not_natural :
    ∃ h : ℕ → ℂ, (∀ n, h n ≠ 0) ∧
      ¬ IsMeromorphicTensorStructureOn CartanDatum.slTwo Complex.I qI
        (fun _ _ => Complex.Gamma Complex.I)
        (fun V => Module.finrank ℂ V ≠ 0 ∧ IsKilled CartanDatum.slTwo Complex.I V)
        (fun V W _ => (h (Module.finrank ℂ V * Module.finrank ℂ W) /
          (h (Module.finrank ℂ V) * h (Module.finrank ℂ W))) • 1) := by
  refine ⟨fun n => if n = 2 then 2 else 1, fun n => by dsimp only; split <;> norm_num, fun h => ?_⟩
  have hP : ∀ n : ℕ, n ≠ 0 → Module.finrank ℂ (YangianTrivial.module n) ≠ 0 ∧
      IsKilled CartanDatum.slTwo Complex.I (YangianTrivial.module n) := fun n hn =>
    ⟨by rwa [finrank_module], isKilled_module n⟩
  obtain ⟨f, hf⟩ := exists_hom_eq (m := 1) (n := 2) ((moduleEquiv 2).toLinearMap ∘ₗ
    (LinearMap.pi fun _ => LinearMap.proj 0) ∘ₗ (moduleEquiv 1).symm.toLinearMap)
  obtain ⟨s, hs⟩ := (YangianTrivial.eventually_nhdsNE
    (h.natural _ _ _ _ (hP 1 one_ne_zero) (hP 2 two_ne_zero) (hP 2 two_ne_zero)
      (hP 2 two_ne_zero) f (𝟙 _)) 0).exists
  let p : YangianTrivial.module 2 →ₗ[ℂ] ℂ := LinearMap.proj 0 ∘ₗ (moduleEquiv 2).symm.toLinearMap
  have hx := congrArg (fun z => TensorProduct.lid ℂ ℂ (TensorProduct.map p p z))
    (hs (moduleEquiv 1 1 ⊗ₜ moduleEquiv 2 1))
  simp [finrank_module, hf, p] at hx
  norm_num at hx

/-- The action does not depend on which of two equal scalar multiplications is used. -/
theorem isGTLAction_of_module_eq {V W : Type} [AddCommGroup V] (m₀ m : Module ℂ V)
    [Module (Yangian CartanDatum.slTwo Complex.I) V]
    (i₀ : @IsScalarTower ℂ (Yangian CartanDatum.slTwo Complex.I) V _ _ m₀.toSMul)
    (i : @IsScalarTower ℂ (Yangian CartanDatum.slTwo Complex.I) V _ _ m.toSMul)
    [AddCommGroup W] (n₀ n : Module ℂ W) [Module (QuantumAffine CartanDatum.slTwo (qOf Complex.I)) W]
    (j₀ : @IsScalarTower ℂ (QuantumAffine CartanDatum.slTwo (qOf Complex.I)) W _ _ n₀.toSMul)
    (_j : @IsScalarTower ℂ (QuantumAffine CartanDatum.slTwo (qOf Complex.I)) W _ _ n.toSMul)
    (hm : m = m₀) (hn : n = n₀) {c : Bool → Fin 1 → ℂ}
    (e₀ : letI := m₀; letI := n₀; V ≃ₗ[ℂ] W) (e : letI := m; letI := n; V ≃ₗ[ℂ] W)
    (he : ∀ v, e v = e₀ v)
    (h : letI := m₀; letI := n₀; IsGTLAction (q := qOf Complex.I) CartanDatum.slTwo Complex.I c e₀) :
    letI := m; letI := n; IsGTLAction (q := qOf Complex.I) CartanDatum.slTwo Complex.I c e := by
  subst hm hn
  rwa [show e = e₀ from LinearEquiv.ext he]

/-- `i` is no integer. -/
theorem I_ne_intCast (n : ℤ) : Complex.I ≠ n := fun e => by
  simpa using congrArg Complex.im e

/-- The evaluation module at `1` of the loop algebra as an object of the category. -/
def loopEvalModule : ModuleCat.{0} (QuantumAffine CartanDatum.slTwo (qOf Complex.I)) :=
  ModuleCat.of _ (LoopEval I_ne_intCast 0)

/-- The image of the evaluation module. -/
def evalImage : evalModule Complex.I 0 ≃ₗ[ℂ] loopEvalModule where
  toFun v := evalEquiv I_ne_intCast 0 0 v
  invFun w := (evalEquiv I_ne_intCast 0 0).symm w
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r v := by
    obtain ⟨v, rfl⟩ := (evalModuleEquiv Complex.I 0).surjective v
    rw [← map_smul (evalModuleEquiv Complex.I 0)]
    exact ((map_smul (evalEquiv I_ne_intCast 0 0) r v).trans (algebraMap_smul
      (QuantumAffine CartanDatum.slTwo (qOf Complex.I)) r _).symm).trans (algebraMap_smul
      (QuantumAffine CartanDatum.slTwo (qOf Complex.I)) r (M := loopEvalModule) _)

/-- The image of the evaluation module is the action of Gautam and Toledano Laredo. -/
theorem isGTLAction_evalImage :
    IsGTLAction (q := qOf Complex.I) CartanDatum.slTwo Complex.I (fun _ _ => Complex.Gamma Complex.I)
      evalImage :=
  isGTLAction_of_module_eq (V := Eval Complex.I 0) (W := LoopEval I_ne_intCast 0) inferInstance
    (evalModule Complex.I 0).moduleOfAlgebraModule inferInstance
    (ModuleCat.isScalarTower_of_algebra_moduleCat (evalModule Complex.I 0)) inferInstance
    loopEvalModule.moduleOfAlgebraModule inferInstance
    (ModuleCat.isScalarTower_of_algebra_moduleCat loopEvalModule)
    (Module.ext' _ _ fun r v => (evalModuleEquiv Complex.I 0).map_smul r v |>.symm)
    (Module.ext' _ _ fun r v => ((algebraMap_smul (QuantumAffine CartanDatum.slTwo (qOf Complex.I)) r
      (M := loopEvalModule) v).symm.trans (algebraMap_smul
      (QuantumAffine CartanDatum.slTwo (qOf Complex.I)) r (M := LoopEval I_ne_intCast 0) v)))
    (evalEquiv I_ne_intCast 0 0) evalImage (fun _ => rfl)
    (GTLActionTests.isGTLAction_eval I_ne_intCast I_ne_ratCast)

/-- The twists of Gautam and Toledano Laredo for `sl(2)` and `ħ = i`. -/
def twist : ∀ V W : ModuleCat.{0} (Yangian CartanDatum.slTwo Complex.I),
    ℂ → Module.End ℂ (V ⊗[ℂ] W) :=
  GTL.twistStructure CartanDatum.slTwo Complex.I 2 (fun _ _ => 1) false

/-- The inverse of the quantum Cartan matrix of `sl(2)`. -/
theorem isTCartanInverse_slTwo : CartanDatum.slTwo.IsTCartanInverse 2 (fun _ _ => 1) := by
  refine ⟨two_pos, fun i k => ?_⟩
  obtain rfl := Fin.eq_zero i
  obtain rfl := Fin.eq_zero k
  have h2 : CartanDatum.slTwo.pairing 0 0 = 2 := by decide
  simp [h2]

/-- The shift of the twists is not on the closed negative half-line. -/
theorem stepShift_ne (t : ℝ) (_ : t ≤ 0) : GTL.stepShift Complex.I 2 false ≠ t := fun e => by
  simpa [GTL.stepShift, sgn] using congrArg Complex.im e

/-- The twists are a tensor structure on the modules whose `ξ`-currents have non-congruent poles. -/
theorem isMeromorphicTensorStructureOn_twist :
    IsMeromorphicTensorStructureOn CartanDatum.slTwo Complex.I (qOf Complex.I)
      (fun _ _ => Complex.Gamma Complex.I)
      (fun W => FiniteDimensional ℂ W ∧
        ∀ i, Complex.IsNonCongruent (xiPoles CartanDatum.slTwo Complex.I W i)) twist :=
  GTL.isMeromorphicTensorStructureOn_twistStructure I_ne_ratCast rfl gamma_const
    isTCartanInverse_slTwo stepShift_ne _ fun _ hW => hW

/-- The eigenvalues of the commutative R-matrix on `v₊ ⊗ v₋` and `v₋ ⊗ v₋` have the ratio
`(1 - z) : -z`. -/
theorem gammaRatio_pair {z : ℂ} (hz : ∀ n : ℤ, z ≠ n) :
    gammaRatio false (1, 1) z ≠ 0 ∧
      gammaRatio false (0, 1) z * -z = gammaRatio false (1, 1) z * (1 - z) := by
  obtain ⟨x, rfl⟩ : ∃ x, z = 1 - 2 * x := ⟨(1 - z) / 2, by ring⟩
  have hn : ∀ (d : ℤ) (m : ℕ), x + (d : ℂ) / 2 ≠ -(m : ℂ) := fun d m e => hz (1 + d + 2 * m) (by
    push_cast
    linear_combination (-2 : ℂ) * e)
  have g0 : Complex.Gamma x ≠ 0 := Complex.Gamma_ne_zero fun m => by simpa using hn 0 m
  have g1 : Complex.Gamma (x - 1 / 2) ≠ 0 := Complex.Gamma_ne_zero fun m e =>
    hn (-1) m (by push_cast; linear_combination e)
  have h0 : x ≠ 0 := fun e => hn 0 0 (by simp [e])
  have h1 : x - 1 / 2 ≠ 0 := fun e => hn (-1) 0 (by push_cast; linear_combination e)
  have e1 : gammaRatio false (1, 1) (1 - 2 * x) =
      Complex.Gamma x ^ 2 / ((x - 1 / 2) * Complex.Gamma (x - 1 / 2) ^ 2) := by
    simp only [gammaRatio, weightSign, Bool.false_eq_true, if_false, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [show (1 - (1 - 2 * x)) / 2 = x by ring, show (1 - (1 - 2 * x) + -1 - -1) / 2 = x by ring,
      show (1 - (1 - 2 * x) - -1) / 2 = x - 1 / 2 + 1 by ring,
      show (1 - (1 - 2 * x) + -1) / 2 = x - 1 / 2 by ring, Complex.Gamma_add_one _ h1]
    ring
  refine ⟨e1 ▸ div_ne_zero (pow_ne_zero 2 g0) (mul_ne_zero h1 (pow_ne_zero 2 g1)), ?_⟩
  rw [e1]
  simp only [gammaRatio, weightSign, Bool.false_eq_true, if_false, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [show (1 - (1 - 2 * x)) / 2 = x by ring, show (1 - (1 - 2 * x) + 1 - -1) / 2 = x + 1 by ring,
    show (1 - (1 - 2 * x) - -1) / 2 = x - 1 / 2 + 1 by ring,
    show (1 - (1 - 2 * x) + 1) / 2 = x - 1 / 2 + 1 by ring,
    Complex.Gamma_add_one _ h1, Complex.Gamma_add_one x h0, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero h1 g1) (mul_ne_zero h1 g1))
      (mul_ne_zero h1 (pow_ne_zero 2 g1))]
  ring

/-- On two evaluation modules the square of the twist does not commute with the action of the loop
algebra on the product of their images: the square of the commutative R-matrix would commute too,
but its eigenvalues on `v₋ ⊗ v₋` and `v₊ ⊗ v₋` differ. -/
theorem false_of_twist_sq_comm (hcom : ∀ᶠ s in codiscrete ℂ,
    ∀ (T : ModuleCat.{0} (QuantumAffine CartanDatum.slTwo (qOf Complex.I)))
      (t : loopEvalModule ⊗[ℂ] loopEvalModule ≃ₗ[ℂ] T),
      QuantumAffine.IsDrinfeldTensor CartanDatum.slTwo (qOf Complex.I)
        (Units.mk0 (GTL.cycExp s) (GTL.cycExp_ne_zero s)) t →
      ∀ (b : QuantumAffine CartanDatum.slTwo (qOf Complex.I))
        (z : evalModule Complex.I 0 ⊗[ℂ] evalModule Complex.I 0),
        twist _ _ s (twist _ _ s ((TensorProduct.congr evalImage evalImage).symm
            (t.symm (b • t (TensorProduct.congr evalImage evalImage z))))) =
          (TensorProduct.congr evalImage evalImage).symm (t.symm (b •
            t (TensorProduct.congr evalImage evalImage (twist _ _ s (twist _ _ s z)))))) :
    False := by
  classical
  set V := evalModule Complex.I 0
  set G := loopEvalModule
  set g := evalImage
  have : FiniteDimensional ℂ V := finiteDimensional_eval
  have hg := isGTLAction_evalImage
  have hVx := isNonCongruent_xiPoles (V := V) xiOp_evalModule Complex.I_ne_zero
  have hħ0 : Complex.I ≠ 0 := Complex.I_ne_zero
  have hcT := isTCartanInverse_slTwo
  have hω := stepShift_ne
  set K := twist V V
  set e₀ : Eval 1 0 ≃ₗ[ℂ] V :=
    ({ LinearEquiv.refl ℂ (Fin 2 → ℂ) with } : Eval 1 0 ≃ₗ[ℂ] Eval Complex.I 0).trans
      (evalModuleEquiv Complex.I 0)
  have hξ : ∀ r : ℕ, xiOp CartanDatum.slTwo Complex.I V 0 r =
      (0 : ℂ) ^ r • e₀.conjAlgEquiv ℂ (evalDiag 1 0 weightSign) := fun r => by
    refine LinearMap.ext fun v => (evalModuleEquiv Complex.I 0).symm.injective ?_
    obtain ⟨v, rfl⟩ := e₀.surjective v
    rw [LinearMap.smul_apply, map_smul, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, e₀.symm_apply_apply]
    change (xiOp CartanDatum.slTwo Complex.I (Eval Complex.I 0) 0 r v : Fin 2 → ℂ) =
      (0 : ℂ) ^ r • Matrix.mulVec (Matrix.diagonal weightSign) (v : Fin 2 → ℂ)
    have key : ∀ w : Fin 2 → ℂ, ![(0 : ℂ) ^ r * w 0, -((0 : ℂ) ^ r * w 1)] =
        (0 : ℂ) ^ r • Matrix.mulVec (Matrix.diagonal weightSign) w := fun w => by
      funext j
      fin_cases j <;> simp [weightSign, Matrix.mulVec_diagonal]
    exact (xiOp_eval_apply (h := Complex.I) (a := 0) r v).trans (key v)
  set α : ∀ j : Fin 2 × Fin 2, ℂ → ℂ := fun j s => gammaRatio false j (s / Complex.I)
  have hRm := GTL.isCommutativeRMatrix_rMatrixOp (V := V) (W := V) hcT hω
  obtain ⟨s, ⟨⟨⟨⟨⟨hs, hs'⟩, hu⟩, hR⟩, hτ⟩, hp⟩, hz⟩ := (YangianEvalPair.eventually_nhdsNE
    ((((((hcom.and ((GTL.tendsto_add_codiscrete (-1)).eventually hcom)).and
      (isMeromorphicTensorStructureOn_twist.isUnit V V ⟨‹_›, hVx⟩ ⟨‹_›, hVx⟩)).and
      (eventually_eq_isCommutativeRMatrix e₀ hξ hħ0 hRm)).and
      (GTL.eventually_twistStructure_sub_one hcT hω V V hRm)).and
      (GTL.eventually_exists_gammaTensor V V I_ne_ratCast (q := qOf Complex.I)
        (c := fun _ _ => Complex.Gamma Complex.I) rfl gamma_const hcT hω hVx hVx)).and
      ((GTL.tendsto_codiscrete_of_hasDerivAt (fun s => (hasDerivAt_id s).div_const (Complex.I / 2))
        fun _ => div_ne_zero one_ne_zero (div_ne_zero hħ0 two_ne_zero)).eventually
          eventually_ne_intCast)) 0).exists
  obtain ⟨U, e, GU, gU, t, -, -, ht⟩ := hp G G g g hg hg
  have ht' : QuantumAffine.IsDrinfeldTensor CartanDatum.slTwo (qOf Complex.I)
      (Units.mk0 (GTL.cycExp (s + -1)) (GTL.cycExp_ne_zero _)) t := by
    have e1 : GTL.cycExp (s + -1) = GTL.cycExp s := by
      rw [GTL.cycExp_add, GTL.cycExp_neg,
        (GTL.cycExp_eq_one_iff (u := 1)).2 ⟨1, by simp⟩, inv_one, mul_one]
    exact (Units.ext (by exact e1.symm) :
      Units.mk0 (GTL.cycExp s) (GTL.cycExp_ne_zero s) = Units.mk0 _ (GTL.cycExp_ne_zero _)) ▸ ht
  set R : Module.End ℂ (V ⊗[ℂ] V) :=
    GTL.rMatrixOp CartanDatum.slTwo Complex.I V V 2 (fun _ _ => 1) false s
  set b := QuantumAffine.x CartanDatum.slTwo (qOf Complex.I) 1 0 0
  set X : Module.End ℂ (V ⊗[ℂ] V) := ((TensorProduct.congr g g).trans t).symm.toLinearMap ∘ₗ
    Algebra.lsmul ℂ ℂ GU b ∘ₗ ((TensorProduct.congr g g).trans t).toLinearMap
  have hKR : ∀ z, K s (R z) = R (K s z) := fun z => by
    have e : K s * R = R * K s := by
      rw [show K s = GTL.twistOp CartanDatum.slTwo Complex.I V V 2 (fun _ _ => 1) false s from
        GTL.twistStructure_eq V V s]
      simp only [R, GTL.twistOp, GTL.rMatrixOp, ← map_mul, ← Subalgebra.coe_mul]
      rw [mul_comm]
    exact LinearMap.congr_fun e z
  have hKX : ∀ z, K s (K s (X z)) = X (K s (K s z)) := hs GU t ht b
  have hKX' : ∀ z, K (s + -1) (K (s + -1) (X z)) = X (K (s + -1) (K (s + -1) z)) := hs' GU t ht' b
  have hτ' : ∀ z, K (s + -1) z = K s (R z) := LinearMap.congr_fun (sub_eq_add_neg s 1 ▸ hτ)
  have hRX : ∀ z, R (R (X z)) = X (R (R z)) := fun z => by
    have hi : Function.Injective (K s) := ((Module.End.isUnit_iff _).1 hu).1
    have e := hKX' z
    rw [hτ', hτ', hτ', hτ', ← hKR, ← hKR] at e
    exact hi (hi (e.trans (hKX _).symm))
  -- the component at `v₊ ⊗ v₋` of the image of `v₋ ⊗ v₋`
  set bot := evalModuleEquiv Complex.I 0 (bottomVector Complex.I 0)
  set φ : Module.Dual ℂ V := (evalBasis 1 0).coord 0 ∘ₗ e₀.symm.toLinearMap
  set ψ : Module.Dual ℂ V := (evalBasis 1 0).coord 1 ∘ₗ e₀.symm.toLinearMap
  have hdiag : ∀ f k, pairDiag f (pairBasis k) = f k • pairBasis k := fun f k => by
    change Matrix.toLin pairBasis pairBasis (Matrix.diagonal f) (pairBasis k) = _
    rw [Matrix.toLin_self, Finset.sum_eq_single k (fun i _ hi => by
      rw [Matrix.diagonal_apply_ne _ hi, zero_smul]) (by simp), Matrix.diagonal_apply_eq]
  have hφψ : ∀ z, dualDistrib ℂ V V (φ ⊗ₜ ψ) (TensorProduct.congr e₀ e₀ z) =
      pairBasis.coord (0, 1) z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v w => simp [φ, ψ, pairBasis, mul_comm]
  have hRe : ∀ y, R (TensorProduct.congr e₀ e₀ y) =
      TensorProduct.congr e₀ e₀ (pairDiag (fun j => α j s) y) := fun y => by
    rw [show R = _ from hR, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
  have hL : ∀ z, dualDistrib ℂ V V (φ ⊗ₜ ψ) (R z) =
      α (0, 1) s * dualDistrib ℂ V V (φ ⊗ₜ ψ) z := fun z => by
    obtain ⟨y, rfl⟩ := (TensorProduct.congr e₀ e₀).surjective z
    rw [hRe, hφψ, hφψ]
    refine LinearMap.congr_fun (f := pairBasis.coord (0, 1) ∘ₗ pairDiag (fun j => α j s))
      (g := α (0, 1) s • pairBasis.coord (0, 1)) (pairBasis.ext fun k => ?_) y
    rw [LinearMap.comp_apply, hdiag, map_smul]
    rcases eq_or_ne k (0, 1) with rfl | hk
    · simp
    · simp [hk]
  have hb : R (bot ⊗ₜ bot) = α (1, 1) s • (bot ⊗ₜ bot) := by
    have e1 : bot ⊗ₜ[ℂ] bot = TensorProduct.congr e₀ e₀ (pairBasis (1, 1)) := by
      have e2 : evalBasis 1 0 1 = bottomVector 1 0 := by
        change Pi.basisFun ℂ (Fin 2) 1 = (![0, 1] : Fin 2 → ℂ)
        funext j
        fin_cases j <;> simp
      rw [pairBasis, Module.Basis.tensorProduct_apply, TensorProduct.congr_tmul, e2]
      rfl
    rw [e1, hRe, hdiag, map_smul]
  have hc : dualDistrib ℂ V V (φ ⊗ₜ ψ) (X (bot ⊗ₜ bot)) = 1 := by
    have hgg : ∀ y : G ⊗[ℂ] G,
        dualDistrib ℂ V V (φ ⊗ₜ ψ) ((TensorProduct.congr g g).symm y) =
          dualDistrib ℂ G G ((φ ∘ₗ g.symm.toLinearMap) ⊗ₜ (ψ ∘ₗ g.symm.toLinearMap)) y :=
      fun y => by
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul v w => simp
    have hmat : ∀ (k : ℤ) (v : Eval Complex.I 0), g.symm (QuantumAffine.x CartanDatum.slTwo
        (qOf Complex.I) 1 0 k • g (evalModuleEquiv Complex.I 0 v)) = evalModuleEquiv Complex.I 0
          (evalEnd Complex.I 0 !![0, 1; 0, 0] v) := fun k v => by
      refine congrArg (evalModuleEquiv Complex.I 0)
        ((evalEquiv_smul I_ne_intCast 0 0 _ v).trans ?_)
      have e3 := evalRep_x I_ne_intCast 0 true k
      simp only [if_true, mul_zero, Complex.exp_zero, one_smul] at e3
      rw [e3]
    have hbot : φ (g.symm (QuantumAffine.x CartanDatum.slTwo (qOf Complex.I) 1 0 0 • g bot)) = 1 ∧
        ψ (g.symm (QuantumAffine.x CartanDatum.slTwo (qOf Complex.I) 1 0 0 • g bot)) = 0 ∧
        ψ bot = 1 := by
      rw [hmat]
      change (evalBasis 1 0).coord 0 (evalEnd Complex.I 0 !![0, 1; 0, 0]
          (bottomVector Complex.I 0) : Fin 2 → ℂ) = 1 ∧
        (evalBasis 1 0).coord 1 (evalEnd Complex.I 0 !![0, 1; 0, 0]
          (bottomVector Complex.I 0) : Fin 2 → ℂ) = 0 ∧
        (evalBasis 1 0).coord 1 (bottomVector Complex.I 0 : Fin 2 → ℂ) = 1
      refine ⟨?_, ?_, ?_⟩
      · change Matrix.mulVec !![(0 : ℂ), 1; 0, 0] ![0, 1] 0 = 1
        simp [Matrix.mulVec, dotProduct]
      · change Matrix.mulVec !![(0 : ℂ), 1; 0, 0] ![0, 1] 1 = 0
        simp [Matrix.mulVec, dotProduct]
      · change (![0, 1] : Fin 2 → ℂ) 1 = 1
        simp
    have hmode : QuantumAffine.xModeOp CartanDatum.slTwo (qOf Complex.I) G 1 0 =
        fun r => (1 : ℂ) ^ r • QuantumAffine.xModeOp CartanDatum.slTwo (qOf Complex.I) G 1 0 0 :=
      funext fun r => LinearMap.ext fun w => by
        obtain ⟨w, rfl⟩ := g.surjective w
        obtain ⟨w, rfl⟩ := (evalModuleEquiv Complex.I 0).surjective w
        rw [one_pow, one_smul]
        refine g.symm.injective ?_
        exact (hmat r w).trans (hmat 0 w).symm
    obtain ⟨ε, hε, hε0⟩ := ((ht.xPlus_apply 0 0 (φ ∘ₗ g.symm.toLinearMap)
      (ψ ∘ₗ g.symm.toLinearMap) (g bot) (g bot)).and self_mem_nhdsWithin).exists
    refine (hgg _).trans (hε.trans ?_)
    rw [finsum_eq_zero_of_forall_eq_zero fun p => ?_]
    · simp [hbot.1, hbot.2.2]
    rw [finsum_eq_if]
    split_ifs with hp
    swap
    · rfl
    have hne : QuantumAffine.xModeOp CartanDatum.slTwo (qOf Complex.I) G 1 0 0 ≠ 0 := fun e => by
      have := congrArg (fun f : Module.End ℂ G => φ (g.symm (f (g bot)))) e
      simp [QuantumAffine.xModeOp, hbot.1] at this
    rw [hmode, RationalSeries.poles_pow_smul 1 hne, Set.mem_singleton_iff] at hp
    subst hp
    refine mul_eq_zero_of_right _ ?_
    rw [circleIntegral.integral_congr (g := fun _ => (0 : ℂ)) (le_of_lt hε0) fun z hz => ?_]
    · simp [circleIntegral]
    have hz1 : z ≠ 1 := fun e => by
      rw [e, Metric.mem_sphere, dist_self] at hz
      exact (ne_of_gt hε0) hz.symm
    rw [hmode, RationalSeries.value_pow_smul 1 _ hz1]
    simp [QuantumAffine.xModeOp, hbot.2.1]
  have key := (hL (R (X (bot ⊗ₜ bot)))).symm.trans (congrArg _ (hRX (bot ⊗ₜ bot)))
  rw [hL, hc, hb, map_smul, hb, map_smul, map_smul, map_smul, map_smul, hc, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, mul_self_eq_mul_self_iff] at key
  have hz1 : ∀ n : ℤ, s / Complex.I ≠ n / 2 := fun n e => hz n (by
    simp only [id]
    rw [div_div_eq_mul_div, mul_div_right_comm, e]
    ring)
  obtain ⟨hα, hα0⟩ := gammaRatio_pair (z := s / Complex.I) fun n e =>
    hz1 (2 * n) (by rw [e]; push_cast; ring)
  simp only [α] at key
  rcases key with e | e <;> rw [e] at hα0
  · exact hα (by linear_combination -hα0)
  · refine hz1 1 ?_
    have : gammaRatio false (1, 1) (s / Complex.I) * (2 * (s / Complex.I) - 1) = 0 := by
      linear_combination hα0
    have := (mul_eq_zero.1 this).resolve_left hα
    push_cast
    linear_combination this / 2

/-- For generic `s` the operators of a tensor structure and the twist of two evaluation modules
carry the action of the loop algebra on the product of the images to the same action on the image
of the product. -/
theorem eventually_exists_common_action
    {J : ∀ V W : ModuleCat.{0} (Yangian CartanDatum.slTwo Complex.I), ℂ → Module.End ℂ (V ⊗[ℂ] W)}
    (h : IsMeromorphicTensorStructure CartanDatum.slTwo Complex.I (qOf Complex.I)
      (fun _ _ => Complex.Gamma Complex.I) J) :
    ∀ᶠ s in codiscrete ℂ,
      ∀ (T : ModuleCat.{0} (QuantumAffine CartanDatum.slTwo (qOf Complex.I)))
        (t : loopEvalModule ⊗[ℂ] loopEvalModule ≃ₗ[ℂ] T),
        QuantumAffine.IsDrinfeldTensor CartanDatum.slTwo (qOf Complex.I)
          (Units.mk0 (GTL.cycExp s) (GTL.cycExp_ne_zero s)) t →
        ∀ b : QuantumAffine CartanDatum.slTwo (qOf Complex.I),
          ∃ B : evalModule Complex.I 0 ⊗[ℂ] evalModule Complex.I 0 →
              evalModule Complex.I 0 ⊗[ℂ] evalModule Complex.I 0,
            ∀ K ∈ ({J _ _ s, twist _ _ s} : Set (Module.End ℂ
                (evalModule Complex.I 0 ⊗[ℂ] evalModule Complex.I 0))), ∀ z,
              K ((TensorProduct.congr evalImage evalImage).symm
                (t.symm (b • t (TensorProduct.congr evalImage evalImage z)))) = B (K z) := by
  classical
  set V := evalModule Complex.I 0
  have : FiniteDimensional ℂ V := finiteDimensional_eval
  have hg := isGTLAction_evalImage
  have hVx := isNonCongruent_xiPoles (V := V) xiOp_evalModule Complex.I_ne_zero
  filter_upwards [h.intertwines V V hg.nonCongruent hg.nonCongruent,
    isMeromorphicTensorStructureOn_twist.intertwines V V ⟨‹_›, hVx⟩ ⟨‹_›, hVx⟩,
    GTL.eventually_exists_gammaTensor V V I_ne_ratCast (q := qOf Complex.I)
      (c := fun _ _ => Complex.Gamma Complex.I) rfl gamma_const isTCartanInverse_slTwo stepShift_ne
        hVx hVx,
    GTL.eventually_isNonCongruent_isDrinfeldTensor V V Complex.I_ne_zero hVx hVx]
    with s hs hs' hp hnc T t ht b
  obtain ⟨U, e, GU, gU, -, he, hgU, -⟩ := hp loopEvalModule loopEvalModule evalImage evalImage hg hg
  refine ⟨fun z => e.symm (gU.symm (b • gU (e z))), ?_⟩
  rintro K (rfl | rfl) z <;> apply e.injective <;> apply gU.injective
  · have f := hs U e _ _ GU T evalImage evalImage gU t he hgU.nonCongruent hg hg hgU ht b
      (t (TensorProduct.congr evalImage evalImage z))
    simpa only [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply] using f
  · have f := hs' U e _ _ GU T evalImage evalImage gU t he ⟨Module.Finite.equiv e, hnc U e he⟩ hg hg
      hgU ht b (t (TensorProduct.congr evalImage evalImage z))
    simpa only [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply] using f

/-- **Non-example.** On two evaluation modules the identity is no tensor structure: the twist would
commute with the action of the loop algebra. -/
theorem not_isMeromorphicTensorStructure_one :
    ¬ IsMeromorphicTensorStructure CartanDatum.slTwo Complex.I (qOf Complex.I)
      (fun _ _ => Complex.Gamma Complex.I) (fun _ _ _ => 1) := by
  intro h
  refine false_of_twist_sq_comm ?_
  filter_upwards [eventually_exists_common_action h] with s hs T t ht b z
  obtain ⟨B, hB⟩ := hs T t ht b
  have h1 := fun z => hB 1 (.inl rfl) z
  have h2 := fun z => hB _ (.inr rfl) z
  simp only [Module.End.one_apply] at h1
  rw [h2, ← h1, h2, ← h1]

/-- **The direction.**  For `sl(2)` and `ħ = i` there is a tensor structure whose value at `s - 1`
is that at `s` times the commutative R-matrix, and its inverse is none: the operators go from the
product of the images to the image of the product. -/
theorem exists_inverse_not_isMeromorphicTensorStructure :
    ∃ J, IsMeromorphicTensorStructure CartanDatum.slTwo Complex.I (qOf Complex.I)
        (fun _ _ => Complex.Gamma Complex.I) J ∧
      (∀ (V W : ModuleCat.{0} (Yangian CartanDatum.slTwo Complex.I)) [FiniteDimensional ℂ V]
        [FiniteDimensional ℂ W] (R : ℂ → Module.End ℂ (V ⊗[ℂ] W)),
        IsCommutativeRMatrix CartanDatum.slTwo Complex.I 2 (fun _ _ => 1) false R →
          ∀ᶠ s in codiscrete ℂ, J V W (s - 1) = J V W s * R s) ∧
      ¬ IsMeromorphicTensorStructure CartanDatum.slTwo Complex.I (qOf Complex.I)
        (fun _ _ => Complex.Gamma Complex.I) fun V W s => Ring.inverse (J V W s) := by
  refine ⟨twist, GTL.isMeromorphicTensorStructure_twistStructure I_ne_ratCast rfl gamma_const
    isTCartanInverse_slTwo stepShift_ne, fun V W _ _ R hR =>
      GTL.eventually_twistStructure_sub_one isTCartanInverse_slTwo stepShift_ne V W hR, fun h => ?_⟩
  refine false_of_twist_sq_comm ?_
  have : FiniteDimensional ℂ (evalModule Complex.I 0) := finiteDimensional_eval
  have hVx := isNonCongruent_xiPoles (V := evalModule Complex.I 0) xiOp_evalModule Complex.I_ne_zero
  filter_upwards [eventually_exists_common_action h,
    isMeromorphicTensorStructureOn_twist.isUnit _ _ ⟨‹_›, hVx⟩ ⟨‹_›, hVx⟩] with s hs hu T t ht b z
  obtain ⟨B, hB⟩ := hs T t ht b
  have h1 := fun z => hB _ (.inl rfl) z
  have h2 := fun z => hB _ (.inr rfl) z
  have h3 : ∀ z, Ring.inverse (twist (evalModule Complex.I 0) (evalModule Complex.I 0) s)
      (twist _ _ s z) = z := LinearMap.congr_fun (Ring.inverse_mul_cancel _ hu)
  have h4 : ∀ z, twist (evalModule Complex.I 0) (evalModule Complex.I 0) s
      (Ring.inverse (twist _ _ s) z) = z := LinearMap.congr_fun (Ring.mul_inverse_cancel _ hu)
  have e := h1 (twist _ _ s (twist _ _ s z))
  rw [h3, ← h2] at e
  exact ((h4 _).symm.trans (congrArg _ e)).symm

end QuantumGroup.MeromorphicTensorSanity

end
