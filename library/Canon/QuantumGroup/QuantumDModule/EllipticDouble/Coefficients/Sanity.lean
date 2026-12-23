/-
Tests for the matrix coefficients of a ribbon Hopf algebra.
-/
import Canon.Lemmas.Hopf.CyclicThreeFactorizable
import Canon.Lemmas.Supplements.RossoMap
import Canon.Lemmas.QuantumGroup.QuantumDModule.CanonicalMatrix
import Canon.Lemmas.QuantumGroup.QuantumDModule.CyclicThreeCompletion
import Canon.Lemmas.QuantumGroup.QuantumDModule.LOperators
import Canon.Lemmas.QuantumGroup.QuantumDModule.TrivialCompletion
import Canon.Lemmas.QuantumGroup.QuantumDModule.TrivialModules
import Canon.Lemmas.StatementNotions.JosephLetzter.LocallyFinite
import Canon.QuantumGroup.QuantumDModule.EllipticDouble.Coefficients
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Tests for the matrix coefficients of a ribbon Hopf algebra

Matrix coefficients and the Hopf structure they inherit, the naturality of the canonical elements,
Rosso's map by its values, and factorizability: for `R` in `U ⊗ U` it is the usual one, it holds for
`ℤ/3` with a non-degenerate bicharacter and for `U_t(sl_N)`, and it fails for `R = 1` and for a
class that sees less of `U` than all modules do.

Rosso's map is an algebra map on the braided dual. For `R = 1` it is `f ↦ f(1) 1`, for `ℤ/3` it
takes the character `g ↦ ζ` to `g²`, and for `U_t(sl_N)` its image is the locally finite part. The
zero map and the contraction of `R ≠ 1` alone are not Rosso maps.
-/

noncomputable section

namespace Hopf.RibbonCompletion.EllipticDouble.Sanity

universe u v

open TensorProduct
open scoped Coalgebra

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)

/-- The entries of the canonical element are the matrix coefficients. -/
theorem entry_canonicalElement (W : FDRep k U) (hW : 𝓡.category W)
    (ω : Module.Dual k (Module.End k W.V)) :
    entry 𝓡.coefficientSpace ω (𝓡.canonicalElement W hW) = 𝓡.coefficient W hW ω := by
  have h := 𝓡.lid_rTensor_canonicalElement (Y := 𝓡.coefficientSpace) LinearMap.id W hW ω
  rwa [LinearMap.lTensor_id] at h

/-- The value of an entry of the canonical element at `x` is the entry of `ρ x`. -/
theorem entry_canonicalElement_apply (W : FDRep k U) (hW : 𝓡.category W)
    (ω : Module.Dual k (Module.End k W.V)) (x : U) :
    (entry 𝓡.coefficientSpace ω (𝓡.canonicalElement W hW) : Module.Dual k U) x = ω (W.ρ x) := by
  rw [entry_canonicalElement]
  rfl

/-- `O` is exactly the set of matrix coefficients of the modules of the class. -/
theorem mem_coefficientSpace_iff (f : Module.Dual k U) :
    f ∈ 𝓡.coefficientSpace ↔ ∃ (W : FDRep k U) (_ : 𝓡.category W)
      (ω : Module.Dual k (Module.End k W.V)), f = ω ∘ₗ W.ρ.toLinearMap := by
  constructor
  · intro hf
    refine Submodule.iSup_induction _ (motive := fun f => ∃ (W : FDRep k U) (_ : 𝓡.category W)
      (ω : Module.Dual k (Module.End k W.V)), f = ω ∘ₗ W.ρ.toLinearMap) hf ?_ ?_ ?_
    · rintro W x ⟨ω, rfl⟩
      exact ⟨W.1, W.2, ω, rfl⟩
    · exact ⟨_, 𝓡.trivial_mem, 0, by simp⟩
    · rintro x y ⟨V, hV, ω, rfl⟩ ⟨W, hW, η, rfl⟩
      refine ⟨⟨V.V × W.V, prodRep V.ρ W.ρ⟩, 𝓡.prod_mem V W hV hW,
        ω ∘ₗ (LinearMap.lcomp k V.V (LinearMap.inl k V.V W.V) ∘ₗ
            LinearMap.llcomp k (V.V × W.V) (V.V × W.V) V.V (LinearMap.fst k V.V W.V)) +
          η ∘ₗ (LinearMap.lcomp k W.V (LinearMap.inr k V.V W.V) ∘ₗ
            LinearMap.llcomp k (V.V × W.V) (V.V × W.V) W.V (LinearMap.snd k V.V W.V)), ?_⟩
      refine LinearMap.ext fun u => ?_
      simp only [LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      congr 1
  · rintro ⟨W, hW, ω, rfl⟩
    exact (𝓡.coefficient W hW ω).2

/-- With every module in the class, the linear forms of a finite-dimensional `U` are all matrix
coefficients. -/
theorem coefficientSpace_eq_top {U : Type u} [Ring U] [HopfAlgebra k U] [Module.Finite k U]
    (𝓡 : RibbonCompletion k U) (hall : ∀ W, 𝓡.category W) : 𝓡.coefficientSpace = ⊤ := by
  refine eq_top_iff.2 fun f _ => (mem_coefficientSpace_iff 𝓡 f).2
    ⟨⟨U, Algebra.lmul k U⟩, hall _, f ∘ₗ LinearMap.applyₗ (1 : U), ?_⟩
  refine LinearMap.ext fun u => ?_
  change f u = f (u * 1)
  rw [mul_one]

/-- The trivial module's coefficient is the counit. -/
theorem coefficient_trivial_apply (ω : Module.Dual k (Module.End k k)) (x : U) :
    (𝓡.coefficient (FDRep.trivial k U) 𝓡.trivial_mem ω : Module.Dual k U) x =
      Coalgebra.counit (R := k) x * ω 1 := by
  change ω ((trivialRep k U) x) = _
  rw [show trivialRep k U x = Coalgebra.counit (R := k) x • (1 : Module.End k k) from
    LinearMap.ext fun c => by simp [trivialRep], map_smul, smul_eq_mul]

/-- The counit is a matrix coefficient. -/
theorem counit_mem_coefficientSpace :
    (Coalgebra.counit (R := k) : U →ₗ[k] k) ∈ 𝓡.coefficientSpace := by
  refine (mem_coefficientSpace_iff 𝓡 _).2 ⟨FDRep.trivial k U, 𝓡.trivial_mem,
    LinearMap.applyₗ (1 : k), LinearMap.ext fun x => ?_⟩
  simp [trivialRep_apply]

/-- The form `ω ⊗ η` on the endomorphisms of a tensor product. -/
def tensorForm {V W : FDRep k U} (ω : Module.Dual k (Module.End k V.V))
    (η : Module.Dual k (Module.End k W.V)) : Module.Dual k (Module.End k (V.V ⊗[k] W.V)) :=
  ((TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map ω η) ∘ₗ
    (homTensorHomEquiv k V.V W.V V.V W.V).symm.toLinearMap

theorem tensorForm_map {V W : FDRep k U} (ω : Module.Dual k (Module.End k V.V))
    (η : Module.Dual k (Module.End k W.V)) (f : Module.End k V.V) (g : Module.End k W.V) :
    tensorForm ω η (TensorProduct.map f g) = ω f * η g := by
  have h : (homTensorHomEquiv k V.V W.V V.V W.V).symm (TensorProduct.map f g) = f ⊗ₜ[k] g := by
    rw [LinearEquiv.symm_apply_eq, homTensorHomEquiv_apply]
    rfl
  simp [tensorForm, h]

/-- The product of two coefficients in the dual of `U` is a coefficient of the tensor product:
`c_{ω} c_{η} = c_{ω ⊗ η}`. -/
theorem coefficient_mul (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)
    (ω : Module.Dual k (Module.End k V.V)) (η : Module.Dual k (Module.End k W.V)) :
    (TensorProduct.lid k k).toLinearMap ∘ₗ
        TensorProduct.map (𝓡.coefficient V hV ω : Module.Dual k U)
          (𝓡.coefficient W hW η : Module.Dual k U) ∘ₗ Coalgebra.comul =
      (𝓡.coefficient (V.tensor W) (𝓡.tensor_mem V W hV hW) (tensorForm ω η) :
        Module.Dual k U) := by
  refine LinearMap.ext fun x => ?_
  change _ = tensorForm ω η (tensorRep V.ρ W.ρ x)
  conv_lhs => rw [LinearMap.comp_apply, LinearMap.comp_apply, ← (ℛ k x).eq]
  simp only [tensorRep_eq_sum, map_sum, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, smul_eq_mul, tensorForm_map]
  rfl

/-- `O` is closed under the product of the dual of `U`. -/
theorem coefficientSpace_mul_mem {f g : Module.Dual k U} (hf : f ∈ 𝓡.coefficientSpace)
    (hg : g ∈ 𝓡.coefficientSpace) :
    (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map f g ∘ₗ Coalgebra.comul ∈
      𝓡.coefficientSpace := by
  obtain ⟨V, hV, ω, rfl⟩ := (mem_coefficientSpace_iff 𝓡 f).1 hf
  obtain ⟨W, hW, η, rfl⟩ := (mem_coefficientSpace_iff 𝓡 g).1 hg
  exact (coefficient_mul 𝓡 V W hV hW ω η).symm ▸
    (𝓡.coefficient (V.tensor W) (𝓡.tensor_mem V W hV hW) (tensorForm ω η)).2

/-- `O` is closed under the antipode: `f ∘ S` is a coefficient of the dual module. -/
theorem coefficientSpace_antipode_mem {f : Module.Dual k U} (hf : f ∈ 𝓡.coefficientSpace) :
    f ∘ₗ HopfAlgebra.antipode k ∈ 𝓡.coefficientSpace := by
  obtain ⟨W, hW, ω, rfl⟩ := (mem_coefficientSpace_iff 𝓡 f).1 hf
  refine (mem_coefficientSpace_iff 𝓡 _).2 ⟨W.dual, 𝓡.dual_mem W hW,
    ω ∘ₗ ((Module.evalEquiv k W.V).symm.conj).toLinearMap ∘ₗ Module.Dual.transpose,
    LinearMap.ext fun x => congrArg ω (LinearMap.ext fun v => ?_)⟩
  exact ((Module.evalEquiv k W.V).symm_apply_eq.2 (LinearMap.ext fun φ => rfl)).symm

/-- The coproduct of `O`: `x, y ↦ f (x y)` is a sum of products of two coefficients. -/
theorem coefficientSpace_comul {f : Module.Dual k U} (hf : f ∈ 𝓡.coefficientSpace) :
    ∃ (n : ℕ) (g h : Fin n → 𝓡.coefficientSpace),
      ∀ x y : U, f (x * y) =
        ∑ i, (g i : Module.Dual k U) x * (h i : Module.Dual k U) y := by
  obtain ⟨W, hW, ω, rfl⟩ := (mem_coefficientSpace_iff 𝓡 f).1 hf
  let b := Module.finBasis k (Module.End k W.V)
  refine ⟨_, fun i => 𝓡.coefficient W hW (b.coord i),
    fun i => 𝓡.coefficient W hW (ω ∘ₗ LinearMap.mulLeft k (b i)), fun x y => ?_⟩
  change ω (W.ρ (x * y)) = ∑ i, b.coord i (W.ρ x) * ω (b i * W.ρ y)
  conv_lhs => rw [map_mul, ← b.sum_repr (W.ρ x), Finset.sum_mul, map_sum]
  simp

/-- For the symmetric group on three letters the coordinate at a transposition times a three-cycle
is a matrix coefficient. -/
theorem coord_mem_coefficientSpace_perm :
    (MonoidAlgebra.basis (Equiv.Perm (Fin 3)) ℚ).coord (Equiv.swap 0 1 * finRotate 3) ∈
      (RibbonCompletion.Sanity.trivialCompletion ℚ
        (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).coefficientSpace := by
  rw [coefficientSpace_eq_top _ fun _ => trivial]
  exact Submodule.mem_top

/-- The canonical elements are natural in the module. -/
theorem canonicalElement_natural (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)
    (f : V.V →ₗ[k] W.V) (hf : IsRepHom V.ρ W.ρ f) :
    (LinearMap.llcomp k V.V V.V W.V f).rTensor _ (𝓡.canonicalElement V hV) =
      (LinearMap.lcomp k W.V f).rTensor _ (𝓡.canonicalElement W hW) := by
  have h := 𝓡.canonicalElement_natural (Y := 𝓡.coefficientSpace) LinearMap.id V W hV hW f hf
  rwa [LinearMap.lTensor_id, LinearMap.lTensor_id] at h

section Rosso

/-- With L-operators Rosso's map is given by its values on the matrix coefficients: these are the
entries of the monodromy matrices `(ρ_W ⊗ id) (R₂₁ R)`. -/
theorem isRossoMap_iff [𝓡.LOperators] (e : 𝓡.coefficientSpace →ₗ[k] U) :
    𝓡.IsRossoMap e ↔ ∀ (W : FDRep k U) (hW : 𝓡.category W) (ω : Module.Dual k (Module.End k W.V)),
      e (𝓡.coefficient W hW ω) = entry U ω (𝓡.monodromy W hW) := by
  have h₀ : ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W), actOn k V.V U W.ρ (𝓡.monodromy V hV) =
      (𝓡.rMatrixSwap V W hV hW : Module.End k (V.V ⊗[k] W.V)) *
        (𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) := fun V W hV hW => by
    rw [monodromy, map_mul, LOperators.actOn_lMinus V W hV hW, LOperators.actOn_lPlus V W hV hW]
  refine ⟨fun h W hW ω => ?_, fun h V W hV hW => ?_⟩
  · rw [← 𝓡.lid_rTensor_canonicalElement e W hW ω]
    refine congrArg (entry U ω) (LOperators.hasEnoughModules.ext_of_actOn (𝓡 := 𝓡) fun Z hZ => ?_)
    rw [h W Z hW hZ, h₀]
  · rw [← h₀ V W hV hW]
    refine congrArg (actOn k V.V U W.ρ) (lid_rTensor_ext fun ω => ?_)
    exact (𝓡.lid_rTensor_canonicalElement e V hV ω).trans (h V hV ω)

/-- If the modules of the class separate the elements of `U`, there is at most one Rosso map. -/
theorem isRossoMap_unique (h : 𝓡.HasEnoughModules) {e e' : 𝓡.coefficientSpace →ₗ[k] U}
    (he : 𝓡.IsRossoMap e) (he' : 𝓡.IsRossoMap e') : e = e' := by
  have key : ∀ (W : FDRep k U) (hW : 𝓡.category W) (ω : Module.Dual k (Module.End k W.V)),
      e (𝓡.coefficient W hW ω) = e' (𝓡.coefficient W hW ω) := fun W hW ω => by
    rw [← 𝓡.lid_rTensor_canonicalElement e W hW ω, ← 𝓡.lid_rTensor_canonicalElement e' W hW ω]
    exact congrArg (entry U ω)
      (h.ext_of_actOn fun Z hZ => (he W Z hW hZ).trans (he' W Z hW hZ).symm)
  refine LinearMap.ext fun f => ?_
  obtain ⟨W, hW, ω, hω⟩ := (mem_coefficientSpace_iff 𝓡 f).1 f.2
  rw [show f = 𝓡.coefficient W hW ω from Subtype.ext hω, key]

/-- For a universal R-matrix `R` in `U ⊗ U`, `U` finite-dimensional, Rosso's map is
`f ↦ (f ⊗ id) (R₂₁ R)`. -/
theorem isRossoMap_ofRibbonElement_iff {U : Type u} [Ring U] [HopfAlgebra k U] [Module.Finite k U]
    {R : U ⊗[k] U} {v : U} (hv : IsRibbonElement k R v)
    (e : (ofRibbonElement hv).coefficientSpace →ₗ[k] U) :
    (ofRibbonElement hv).IsRossoMap e ↔ ∀ f, e f = TensorProduct.lid k U
      ((f : Module.Dual k U).rTensor U (TensorProduct.comm k U U R * R)) := by
  let _ := ofRibbonElement.lOperators hv (ofRibbonElement.hasEnoughModules hv)
  have h₀ : ∀ (W : FDRep k U) (ω : Module.Dual k (Module.End k W.V)),
      entry U ω ((ofRibbonElement hv).monodromy W trivial) = TensorProduct.lid k U
        ((ω ∘ₗ W.ρ.toLinearMap).rTensor U (TensorProduct.comm k U U R * R)) := fun W ω => by
    have h₁ : (ofRibbonElement hv).monodromy W trivial =
        OfRibbonElement.leg W (TensorProduct.comm k U U R * R) :=
      (map_mul (OfRibbonElement.leg W) _ _).symm
    rw [h₁]
    generalize TensorProduct.comm k U U R * R = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a c ha hc => simp only [map_add, ha, hc]
    | tmul a c => rfl
  rw [isRossoMap_iff]
  refine ⟨fun h f => ?_, fun h W hW ω => (h _).trans (h₀ W ω).symm⟩
  obtain ⟨W, hW, ω, hω⟩ := (mem_coefficientSpace_iff _ _).1 f.2
  rw [show f = (ofRibbonElement hv).coefficient W hW ω from Subtype.ext hω, h W hW ω]
  exact h₀ W ω

end Rosso

section Factorizable

/-- With L-operators `U` is factorizable exactly when Rosso's map, which takes the matrix
coefficients of `W` to the entries of `(ρ_W ⊗ id) (R₂₁ R)`, is well defined and injective. -/
theorem isFactorizable_iff [𝓡.LOperators] :
    𝓡.IsFactorizable ↔ ∃ e : 𝓡.coefficientSpace →ₗ[k] U, Function.Injective e ∧
      ∀ (W : FDRep k U) (hW : 𝓡.category W) (ω : Module.Dual k (Module.End k W.V)),
        e (𝓡.coefficient W hW ω) = entry U ω (𝓡.monodromy W hW) := by
  refine ⟨fun ⟨_, e, he, hinj⟩ => ⟨e, fun f g h => sub_eq_zero.1 (hinj _ fun W _ => ?_),
    (isRossoMap_iff 𝓡 e).1 he⟩, fun ⟨e, hinj, he⟩ => ⟨fun x hx W => ?_, e,
      (isRossoMap_iff 𝓡 e).2 he, fun f hf => hinj ?_⟩⟩
  · rw [map_sub, h, sub_self, map_zero]
  · rw [LOperators.hasEnoughModules (𝓡 := 𝓡) x hx, map_zero]
  · exact (LOperators.hasEnoughModules (𝓡 := 𝓡) _ hf).trans (map_zero e).symm

/-- For `R` in `U ⊗ U` and `U` finite-dimensional, factorizability is the bijectivity of
`f ↦ (f ⊗ id)(R₂₁ R)` from `U*` to `U`. -/
theorem isFactorizable_ofRibbonElement_iff {U : Type u} [Ring U] [HopfAlgebra k U]
    [Module.Finite k U] {R : U ⊗[k] U} {v : U} (hv : IsRibbonElement k R v) :
    (ofRibbonElement hv).IsFactorizable ↔
      Function.Bijective fun f : Module.Dual k U =>
        TensorProduct.lid k U (f.rTensor U (TensorProduct.comm k U U R * R)) := by
  let F : Module.Dual k U →ₗ[k] U := (TensorProduct.lid k U).toLinearMap ∘ₗ
    (LinearMap.applyₗ (TensorProduct.comm k U U R * R)) ∘ₗ LinearMap.rTensorHom (R := k) U
  have hO : (ofRibbonElement hv).coefficientSpace = ⊤ := coefficientSpace_eq_top _ fun _ => trivial
  have hsep := ofRibbonElement.hasEnoughModules hv
  constructor
  · rintro ⟨-, e, he, hinj⟩
    have key := (isRossoMap_ofRibbonElement_iff hv e).1 he
    have hF : Function.Injective F := (injective_iff_map_eq_zero F).2 fun f hf =>
      congrArg Subtype.val (hinj ⟨f, hO ▸ Submodule.mem_top⟩ fun W _ => by
        rw [key]
        exact (congrArg W.ρ hf).trans (map_zero W.ρ))
    exact ⟨hF, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := k) (V := U))).1 hF⟩
  · intro hb
    refine ⟨fun x hx W => hx W trivial, F ∘ₗ (ofRibbonElement hv).coefficientSpace.subtype,
      (isRossoMap_ofRibbonElement_iff hv _).2 fun f => rfl, fun f hf => Subtype.ext (hb.1 ?_)⟩
    exact (hsep _ hf).trans (map_zero F).symm

/-- For a finite-dimensional `U` the modules of the class of a factorizable ribbon structure have
all linear forms on `U` as matrix coefficients. -/
theorem coefficientSpace_eq_top_of_isFactorizable {U : Type u} [Ring U] [HopfAlgebra k U]
    [Module.Finite k U] {𝓡 : RibbonCompletion k U} (h : 𝓡.IsFactorizable) :
    𝓡.coefficientSpace = ⊤ := by
  have h0 : 𝓡.coefficientSpace.dualCoannihilator = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have h1 : Algebra.lmul k U x = 0 := h.1 x (fun W hW => ?_) ⟨U, Algebra.lmul k U⟩
    · exact (mul_one x).symm.trans (LinearMap.congr_fun h1 1)
    · refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun ω => ?_
      exact (Submodule.mem_dualCoannihilator x).1 hx _ (𝓡.coefficient W hW ω).2
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := 𝓡.coefficientSpace), h0,
    Submodule.dualAnnihilator_bot]

/-- The trivial modules see nothing of a non-trivial group: with them alone as the class its group
algebra is not factorizable, although Rosso's map is injective on their coefficients. -/
theorem not_isFactorizable_trivialModules {k : Type} [Field k] {G : Type} [Group G] [Finite G]
    [Nontrivial G] : ¬ (trivialModules k (MonoidAlgebra k G)).IsFactorizable := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h1 := h.1 (MonoidAlgebra.of k G g - 1) (fun W hW => by
    rw [map_sub, map_one, hW, (MonoidAlgebra.isGroupLikeElem_of g).counit_eq_one, one_smul,
      sub_self])
    ⟨MonoidAlgebra k G, Algebra.lmul k _⟩
  have h2 : MonoidAlgebra.of k G g = 1 :=
    sub_eq_zero.1 ((mul_one _).symm.trans (LinearMap.congr_fun h1 1))
  exact hg (MonoidAlgebra.of_injective (h2.trans (map_one (MonoidAlgebra.of k G)).symm))

open Hopf.RibbonCompletion.Sanity in
/-- With `R = 1` Rosso's map takes the matrix coefficients to scalars, so only the ground field
is factorizable: the group algebra of a non-trivial finite group is not. -/
theorem not_isFactorizable_monoidAlgebra {k : Type} [Field k] {G : Type} [CommGroup G] [Finite G]
    [Nontrivial G] : ¬ (trivialCompletion k (MonoidAlgebra k G)).IsFactorizable := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨f, hf⟩ := ((isFactorizable_ofRibbonElement_iff _).1 h).2 (MonoidAlgebra.of k G g)
  simp only [show TensorProduct.comm k (MonoidAlgebra k G) (MonoidAlgebra k G) 1 * 1 =
    (1 : MonoidAlgebra k G) ⊗ₜ[k] (1 : MonoidAlgebra k G) by
      simp [Algebra.TensorProduct.one_def], LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at hf
  have h₁ := congrArg (fun z => (MonoidAlgebra.basis G k).repr z g) hf
  classical
  simp [MonoidAlgebra.one_def, ← MonoidAlgebra.basis_apply, hg.symm] at h₁

/-- If `R₂₁ R` is `1`, as for cocommutative `U` and `R = 1`, Rosso's map takes a coefficient `f` to
an element that acts as `f 1`: then `U` is factorizable exactly when all its finite-dimensional
modules are trivial. -/
theorem isFactorizable_iff_of_monodromy_eq_one
    (h : ∀ V W hV hW, (𝓡.rMatrixSwap V W hV hW : Module.End k (V.V ⊗[k] W.V)) *
      (𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) = 1) :
    𝓡.IsFactorizable ↔ ∀ (W : FDRep k U) (x : U),
      W.ρ x = Coalgebra.counit (R := k) x • (1 : Module.End k W.V) := by
  refine ⟨fun ⟨hall, e, he, hinj⟩ => ?_, fun hW => ?_⟩
  · have key (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) (φ : Module.Dual k V.V)
        (v : V.V) : W.ρ (e (𝓡.coefficient V hV (φ ∘ₗ LinearMap.applyₗ v))) = φ v • 1 := by
      refine LinearMap.ext fun w => ?_
      have h2 := congrArg (fun t => TensorProduct.lid k W.V (φ.rTensor W.V t))
        ((actOn_apply_tmul W.ρ _ v w).symm.trans
          (LinearMap.congr_fun ((he V W hV hW).trans (h V W hV hW)) (v ⊗ₜ w)))
      rw [lid_rTensor_lTensor, lid_rTensor_rTensor, 𝓡.lid_rTensor_canonicalElement] at h2
      simpa using h2
    let ε : 𝓡.coefficientSpace := ⟨_, counit_mem_coefficientSpace 𝓡⟩
    have hε : ε = 𝓡.coefficient (FDRep.trivial k U) 𝓡.trivial_mem
        (LinearMap.id ∘ₗ LinearMap.applyₗ (1 : k)) := Subtype.ext (LinearMap.ext fun x =>
      ((coefficient_trivial_apply 𝓡 _ x).trans (mul_one _)).symm)
    have hV (V : FDRep k U) (hV : 𝓡.category V) (x : U) :
        V.ρ x = Coalgebra.counit (R := k) x • (1 : Module.End k V.V) := by
      refine LinearMap.ext fun v =>
        sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_)
      have h1 : 𝓡.coefficient V hV (φ ∘ₗ LinearMap.applyₗ v) = φ v • ε :=
        sub_eq_zero.1 (hinj _ fun W hW => by
          rw [map_sub, map_smul, map_sub, map_smul, hε, key _ _ _ hW, key _ _ _ hW]
          simp)
      have h2 : φ (V.ρ x v) = φ v * Coalgebra.counit (R := k) x :=
        LinearMap.congr_fun (congrArg Subtype.val h1) x
      simp [h2, mul_comm]
    intro W x
    have h1 := hall (x - algebraMap k U (Coalgebra.counit (R := k) x)) (fun V hV' => by
      rw [map_sub, hV V hV', AlgHom.commutes, Algebra.algebraMap_eq_smul_one, sub_self]) W
    rwa [map_sub, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, sub_eq_zero] at h1
  · let e : 𝓡.coefficientSpace →ₗ[k] U :=
      (LinearMap.applyₗ 1 ∘ₗ 𝓡.coefficientSpace.subtype).smulRight 1
    refine ⟨fun x hx W => ?_, e, fun V W hV hW => ?_, fun f hf => ?_⟩
    · have h1 := LinearMap.congr_fun (hx _ 𝓡.trivial_mem) (1 : k)
      rw [hW, show Coalgebra.counit (R := k) x = 0 by simpa [trivialRep_apply] using h1, zero_smul]
    · have h1 : e.lTensor _ (𝓡.canonicalElement V hV) = 1 := lid_rTensor_ext fun ω =>
        (𝓡.lid_rTensor_canonicalElement e V hV ω).trans (by
          have h : (𝓡.coefficient V hV ω).1 1 = ω 1 := congrArg ω (map_one V.ρ)
          simp [e, Algebra.TensorProduct.one_def, h])
      rw [h1, map_one, h]
    · have h1 : f.1 1 = 0 := by
        simpa [e] using LinearMap.congr_fun (hf _ 𝓡.trivial_mem) (1 : k)
      obtain ⟨W, _, ω, hω⟩ := (mem_coefficientSpace_iff 𝓡 f).1 f.2
      refine Subtype.ext (LinearMap.ext fun x => ?_)
      rw [hω] at h1 ⊢
      simp_all

/-- The divisible group `ℚ` acts trivially on a finite-dimensional module over the field with two
elements, which is a finite set. -/
theorem rho_eq_counit_smul_one (W : FDRep (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative ℚ)))
    (x : MonoidAlgebra (ZMod 2) (Multiplicative ℚ)) :
    W.ρ x = Coalgebra.counit (R := ZMod 2) x • (1 : Module.End (ZMod 2) W.V) := by
  have : Finite (Module.End (ZMod 2) W.V) := Module.finite_of_finite (ZMod 2)
  let φ := (W.ρ.toMonoidHom.comp (MonoidAlgebra.of (ZMod 2) (Multiplicative ℚ))).toHomUnits
  have hφ (g : Multiplicative ℚ) : φ g = 1 := by
    have hn : (Nat.card (Module.End (ZMod 2) W.V)ˣ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    rw [show g = Multiplicative.ofAdd (g.toAdd / Nat.card (Module.End (ZMod 2) W.V)ˣ) ^
        Nat.card (Module.End (ZMod 2) W.V)ˣ by
      rw [← ofAdd_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn, ofAdd_toAdd], map_pow,
      pow_card_eq_one']
  have h : W.ρ = (Algebra.ofId _ _).comp (Bialgebra.counitAlgHom (ZMod 2) _) :=
    MonoidAlgebra.algHom_ext (fun g => (congrArg Units.val (hφ g)).trans (by simp))
      (Subsingleton.elim _ _)
  rw [h, AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
  rfl

open Hopf.RibbonCompletion.Sanity in
/-- Factorizability asks nothing of elements that no finite-dimensional module sees: over the field
with two elements the group algebra of `ℚ` is factorizable with `R = 1`. -/
theorem isFactorizable_monoidAlgebra_rat :
    (trivialCompletion (ZMod 2) (MonoidAlgebra (ZMod 2) (Multiplicative ℚ))).IsFactorizable :=
  (isFactorizable_iff_of_monodromy_eq_one _ fun V W _ _ =>
    congrArg₂ (· * ·) (trivialCompletion_values V W).2.1 (trivialCompletion_values V W).1).2
      rho_eq_counit_smul_one

open Hopf.RibbonCompletion.Sanity in
/-- The values of Rosso's map count by their action only: for the group `ℚ × ℤ/3` over the field
with two elements and `R = 1` it can be chosen injective, by means of elements that no
finite-dimensional module sees, but the group algebra is not factorizable, since `ℤ/3` acts. -/
theorem not_isFactorizable_monoidAlgebra_prod :
    ¬ (trivialCompletion (ZMod 2) (MonoidAlgebra (ZMod 2)
      (Multiplicative (ℚ × ZMod 3)))).IsFactorizable := by
  intro h
  have h1 := (isFactorizable_iff_of_monodromy_eq_one _ fun V W _ _ =>
    congrArg₂ (· * ·) (trivialCompletion_values V W).2.1 (trivialCompletion_values V W).1).1 h
      ⟨MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 3)), (Algebra.lmul _ _).comp
        (MonoidAlgebra.mapDomainAlgHom _ _ (AddMonoidHom.snd ℚ (ZMod 3)).toMultiplicative)⟩
      (MonoidAlgebra.of _ _ (Multiplicative.ofAdd (0, 1)))
  have h2 : MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 3)) (1 : ZMod 2) = 1 := by
    simpa using LinearMap.congr_fun h1 1
  exact absurd (MonoidAlgebra.of_injective h2) (by decide)

/-- For `R` in `U ⊗ U` and `U` finite-dimensional this is the factorizability of `R`: the
contraction of `R₂₁ R` in its first leg is the transpose of the one in its second leg. -/
theorem isFactorizable_ofRibbonElement_iff_isFactorizable {U : Type u} [Ring U] [HopfAlgebra k U]
    [Module.Finite k U] {R : U ⊗[k] U} {v : U} (hv : IsRibbonElement k R v) :
    (ofRibbonElement hv).IsFactorizable ↔ Hopf.IsFactorizable k R := by
  rw [isFactorizable_ofRibbonElement_iff hv,
    isFactorizable_iff_bijective_contractSnd hv.toIsUniversalRMatrix]
  generalize TensorProduct.comm k U U R * R = t
  let L : Module.Dual k U →ₗ[k] U :=
    (TensorProduct.lid k U).toLinearMap ∘ₗ LinearMap.applyₗ t ∘ₗ LinearMap.rTensorHom (R := k) U
  have hLR : contractSnd k t = (Module.evalEquiv k U).symm.toLinearMap ∘ₗ L.dualMap := by
    refine LinearMap.ext fun g => (Module.evalEquiv k U).injective ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    refine LinearMap.ext fun f => ?_
    change f (TensorProduct.rid k U (g.lTensor U t)) = g (TensorProduct.lid k U (f.rTensor U t))
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a c ha hc => simp only [map_add, ha, hc]
    | tmul a c => simp [mul_comm]
  change Function.Bijective L ↔ _
  rw [hLR, LinearMap.coe_comp]
  exact (LinearMap.dualMap_bijective_iff (f := L)).symm.trans
    (Function.Bijective.of_comp_iff' (Module.evalEquiv k U).symm.bijective L.dualMap).symm

/-- The group algebra of `ℤ/3` is factorizable for the R-matrix of a non-degenerate bicharacter,
which is not trivial. -/
theorem exists_isFactorizable_cyclicThree {k : Type} [Field k] [Invertible (3 : k)] {ζ : k}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∃ 𝓡 : RibbonCompletion k (MonoidAlgebra k (Multiplicative (ZMod 3))),
      (∀ W, 𝓡.category W) ∧ 𝓡.IsFactorizable :=
  ⟨CyclicThree.completion hζ, fun _ => trivial,
    (isFactorizable_ofRibbonElement_iff_isFactorizable _).2
      (Hopf.CyclicThree.isFactorizable_rMatrix_gen hζ)⟩

/-- Quantum groups are factorizable: for `t` not a root of unity so is every standard ribbon
structure on `U_t(sl_N)`, whose class are the modules of type 1. -/
theorem isFactorizable_slN {m : ℕ} {q : kˣ}
    {𝓡 : RibbonCompletion k (QuantumGroup.SlN.Algebra m (q ^ (m + 1)))} [𝓡.LOperators]
    (h : QuantumGroup.SlN.IsStandard m q 𝓡) (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) :
    𝓡.IsFactorizable := by
  obtain ⟨e, he⟩ := StatementNotions.exists_rossoEquiv_slN h hq
  exact (isFactorizable_iff 𝓡).2 ⟨(locallyFinitePart k _).1.val.toLinearMap ∘ₗ e.toLinearMap,
    Subtype.val_injective.comp e.injective, he⟩

end Factorizable

end Hopf.RibbonCompletion.EllipticDouble.Sanity

namespace Supplements.RossoMapSanity

universe u v

open Hopf Hopf.RibbonCompletion Hopf.RibbonCompletion.EllipticDouble.Sanity TensorProduct

/-- Rosso's map is a homomorphism of algebras on the braided dual: if a linear bijection `i` of `O`
with an algebra gives it the braided product, whose relations are `A_k = 1` and
`A₁ R₁₂ A₂ = R₁₂ A_{V ⊗ W}`, then `e` is an algebra map on it. -/
theorem exists_algHom_of_isRossoMap {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]
    {𝓡 : RibbonCompletion k U} (hU : 𝓡.HasEnoughModules) {e : 𝓡.coefficientSpace →ₗ[k] U}
    (he : 𝓡.IsRossoMap e) {A : Type*} [Ring A] [Algebra k A] (i : 𝓡.coefficientSpace ≃ₗ[k] A)
    (h₁ : i.toLinearMap.lTensor _ (𝓡.canonicalElement (FDRep.trivial k U) 𝓡.trivial_mem) = 1)
    (h₂ : ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W),
      firstLeg k V.V W.V A (i.toLinearMap.lTensor _ (𝓡.canonicalElement V hV)) *
          ((𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] 1) *
          secondLeg k V.V W.V A (i.toLinearMap.lTensor _ (𝓡.canonicalElement W hW)) =
        ((𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) ⊗ₜ[k] 1) *
          i.toLinearMap.lTensor _ (𝓡.canonicalElement (V.tensor W) (𝓡.tensor_mem V W hV hW))) :
    ∃ f : A →ₐ[k] U, ∀ c, f (i c) = e c := by
  obtain ⟨f, hf⟩ := FurtherNotions.QuantumDModule.exists_algHom_of_isFusionFamily i
    ⟨h₁, fun V W hV hW => 𝓡.canonicalElement_natural i.toLinearMap V W hV hW, h₂⟩
    (isFusionFamily_of_isRossoMap hU he)
  refine ⟨f, fun c => ?_⟩
  obtain ⟨W, hW, ω, hω⟩ := (mem_coefficientSpace_iff 𝓡 c).1 c.2
  rw [show c = 𝓡.coefficient W hW ω from Subtype.ext hω,
    ← 𝓡.lid_rTensor_canonicalElement e W hW ω, ← hf W hW, 𝓡.lid_rTensor_canonicalElement]
  rfl

/-- The zero map is not a Rosso map: `R₂₁ R` is invertible. -/
theorem not_isRossoMap_zero {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]
    (𝓡 : RibbonCompletion k U) : ¬ 𝓡.IsRossoMap 0 :=
  Supplements.not_isRossoMap_zero

open Hopf.RibbonCompletion.Sanity in
/-- For the symmetric group on three letters with `R = 1` Rosso's map is `f ↦ f(1) 1`. It is not
injective: the counit and the coordinate at `1` have the same value. -/
theorem exists_isRossoMap_perm :
    ∃ e : (trivialCompletion ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).coefficientSpace →ₗ[ℚ]
        MonoidAlgebra ℚ (Equiv.Perm (Fin 3)),
      (trivialCompletion ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3)))).IsRossoMap e ∧
        (∀ f, e f = f.1 1 • 1) ∧ ¬ Function.Injective e := by
  let A := MonoidAlgebra ℚ (Equiv.Perm (Fin 3))
  have hO : (trivialCompletion ℚ A).coefficientSpace = ⊤ :=
    coefficientSpace_eq_top _ fun _ => trivial
  refine ⟨_, isRossoMap_evalOne, fun f => Algebra.algebraMap_eq_smul_one (A := A) (f.1 1),
    fun h => ?_⟩
  let b := MonoidAlgebra.basis (Equiv.Perm (Fin 3)) ℚ
  have h₁ := @h ⟨b.coord 1, hO ▸ Submodule.mem_top⟩ ⟨Coalgebra.counit, hO ▸ Submodule.mem_top⟩ ?_
  · have h₂ := LinearMap.congr_fun (congrArg Subtype.val h₁) (b (Equiv.swap 0 1))
    have h₃ : (Coalgebra.counit (b (Equiv.swap 0 1)) : ℚ) = 1 := by
      simp [b, MonoidAlgebra.basis_apply]
    rw [h₃, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne (by decide)] at h₂
    exact zero_ne_one h₂
  · change algebraMap ℚ A (b.coord 1 1) = algebraMap ℚ A (Coalgebra.counit (1 : A))
    simp [b, MonoidAlgebra.one_def, ← MonoidAlgebra.basis_apply]

/-- The contraction of `R` in place of that of `R₂₁ R` is a Rosso map only if `R = 1`. -/
theorem isRossoMap_contract_iff {k U : Type u} [Field k] [Ring U] [HopfAlgebra k U]
    [Module.Finite k U] {R : U ⊗[k] U} {v : U} (hv : IsRibbonElement k R v)
    (e : (ofRibbonElement hv).coefficientSpace →ₗ[k] U)
    (he : ∀ f, e f = TensorProduct.lid k U ((f : Module.Dual k U).rTensor U R)) :
    (ofRibbonElement hv).IsRossoMap e ↔ R = 1 := by
  have hO : (ofRibbonElement hv).coefficientSpace = ⊤ := coefficientSpace_eq_top _ fun _ => trivial
  rw [isRossoMap_ofRibbonElement_iff]
  refine ⟨fun h => ?_, fun h f => (he f).trans ?_⟩
  · let b := Module.finBasis k U
    have h₁ : ∀ i (t : U ⊗[k] U), TensorProduct.equivFinsuppOfBasisLeft b t i =
        TensorProduct.lid k U ((b.coord i).rTensor U t) := fun i t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
      | tmul x y => simp [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul]
    have h₂ : 1 * R = TensorProduct.comm k U U R * R :=
      (TensorProduct.equivFinsuppOfBasisLeft b).injective <| Finsupp.ext fun i => by
        rw [one_mul, h₁, h₁]
        exact (he ⟨b.coord i, hO ▸ Submodule.mem_top⟩).symm.trans (h _)
    simpa [Algebra.TensorProduct.one_def] using
      congrArg (TensorProduct.comm k U U) (hv.isUnit.mul_right_cancel h₂).symm
  · rw [show TensorProduct.comm k U U R * R = R by simp [h, Algebra.TensorProduct.one_def]]

/-- For `ℤ/3` with `R = ⅓ ∑ ζ^(-a b) g^a ⊗ g^b` Rosso's map takes the character `g ↦ ζ` to `g²`; the
contraction of `R` alone would take it to `g`. -/
theorem isRossoMap_cyclicThree {k : Type} [Field k] [Invertible (3 : k)] {ζ : k}
    (hζ : ζ ^ 2 + ζ + 1 = 0) {e : (CyclicThree.completion hζ).coefficientSpace →ₗ[k]
      MonoidAlgebra k (Multiplicative (ZMod 3))} (he : (CyclicThree.completion hζ).IsRossoMap e) :
    e ((CyclicThree.completion hζ).coefficient (CyclicThree.characterModule hζ) trivial
      (CyclicThree.scalar hζ)) = Hopf.CyclicThree.gen k ^ 2 :=
  ((isRossoMap_iff _ e).1 he _ _ _).trans (CyclicThree.lid_rTensor_monodromy hζ)

/-- For `U_t(sl_N)`, `t` not a root of unity, Rosso's map exists, it is injective, and its image is
the ad-locally finite part. -/
theorem exists_isRossoMap_slN {k : Type u} [Field k] {m : ℕ} {q : kˣ}
    {𝓡 : RibbonCompletion k (QuantumGroup.SlN.Algebra m (q ^ (m + 1)))} [𝓡.LOperators]
    (h : QuantumGroup.SlN.IsStandard m q 𝓡) (hq : ∀ r : ℕ, 0 < r → q ^ r ≠ 1) :
    ∃ e, 𝓡.IsRossoMap e ∧ Function.Injective e ∧ LinearMap.range e =
      HopfAlgebra.adLocallyFinitePart k (QuantumGroup.SlN.Algebra m (q ^ (m + 1))) := by
  obtain ⟨e, he⟩ := StatementNotions.exists_rossoEquiv_slN h hq
  refine ⟨(locallyFinitePart k _).1.val.toLinearMap ∘ₗ e.toLinearMap, (isRossoMap_iff 𝓡 _).2 he,
    Subtype.val_injective.comp e.injective, ?_⟩
  rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  ext x
  exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

end Supplements.RossoMapSanity

end
