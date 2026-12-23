import Canon.RepresentationTheory.Soergel.Hodge
import Canon.RepresentationTheory.Soergel.Bimodule.Dihedral.Sanity
import Canon.RepresentationTheory.Soergel.Diagrammatic.Generators
import Canon.Lemmas.RepresentationTheory.Soergel.BottSamelsonGrading
import Canon.Lemmas.RepresentationTheory.Soergel.RankOne
import Canon.Lemmas.RepresentationTheory.Soergel.RankTwo
import Canon.RingTheory.BottSamelsonCategory
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Category.ModuleCat.Abelian

universe u₁ u₂

open Module TensorProduct CategoryTheory Limits
open scoped ChangeOfRings

namespace CoxeterMatrix.Realization.HodgeSanity

variable {B : Type*} {M : CoxeterMatrix B} {k : Type u₁} {h : Type u₂} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

/-- `f₀ ⊗ ⋯ ⊗ fₙ ↦ ∏ gᵢ(fᵢ)` on `R^{⊗(n+1)}`. -/
noncomputable def evalTensor (n : ℕ) (g : Fin (n + 1) → 𝓡 →ₐ[k] 𝓡) :
    (PiTensorProduct k fun _ : Fin (n + 1) ↦ 𝓡) →ₐ[k] 𝓡 :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra k (Fin (n + 1)) 𝓡).compLinearMap fun i ↦ (g i).toLinearMap)
    (by simp) (fun x y ↦ by simp [Finset.prod_mul_distrib])

omit [Module.Free k h] [Module.Finite k h] in
/-- `evalTensor` on `1 ⊗ ⋯ ⊗ f ⊗ ⋯ ⊗ 1`. -/
theorem evalTensor_single (n : ℕ) (g : Fin (n + 1) → 𝓡 →ₐ[k] 𝓡) (i : Fin (n + 1)) (f : 𝓡) :
    evalTensor n g (PiTensorProduct.singleAlgHom (A := fun _ ↦ 𝓡) i f) = g i f := by
  show PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin (n + 1)) 𝓡).compLinearMap
    fun i ↦ (g i).toLinearMap) (PiTensorProduct.tprod k (Pi.mulSingle i f)) = g i f
  rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fintype.prod_eq_single i fun j hj ↦ by
      simp [Pi.mulSingle_eq_of_ne hj]]
  simp

/-- The ring map `B_w → R`, `f₀ ⊗ ⋯ ⊗ fₙ ↦ ∏ gᵢ(fᵢ)`, when `g_{i-1} = g_i` on `R^{sᵢ}`. -/
noncomputable def evalBS (w : List B) (g : Fin (w.length + 1) → 𝓡 →ₐ[k] 𝓡)
    (hg : ∀ (i : Fin w.length) (f : 𝓡), P.polyAction cs (cs.simple w[i]) f = f →
      g i.castSucc f = g i.succ f) : P.BottSamelson cs w →+* 𝓡 :=
  Ideal.Quotient.lift _ (evalTensor _ g).toRingHom fun a ha ↦ RingHom.mem_ker.mp
    ((Ideal.span_le (I := RingHom.ker (evalTensor _ g).toRingHom)).mpr (by
      rintro _ ⟨i, f, hf, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      show evalTensor w.length g _ = 0
      rw [map_sub, evalTensor_single, evalTensor_single,
        hg i f ((AlgHom.mem_equalizer _ _ _).mp hf), sub_self]) ha)

/-- `evalBS` on `1 ⊗ ⋯ ⊗ f ⊗ ⋯ ⊗ 1`. -/
theorem evalBS_single (w : List B) (g : Fin (w.length + 1) → 𝓡 →ₐ[k] 𝓡) (hg) (i) (f : 𝓡) :
    evalBS P cs w g hg (P.bottSamelsonSingle cs w i f) = g i f :=
  evalTensor_single _ g i f

/-- The action map `R ⊗ R → B_w`, with values in `B_w`. -/
noncomputable def act (w : List B) : 𝓡 ⊗[k] 𝓡 →+* P.BottSamelson cs w :=
  (Ideal.Quotient.mk (P.bottSamelsonIdeal cs w)).comp (Algebra.TensorProduct.productMap
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ ↦ 𝓡) 0)
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ ↦ 𝓡) (Fin.last w.length))).toRingHom

/-- Sanity (characterisation of the bimodule structure): `(f ⊗ g) · m = (f ⊗ 1 ⊗ ⋯ ⊗ g) m` in
`B_w`, the left action on the first tensor factor and the right action on the last; fails if
either action is put on the wrong factor.
Catalogue: rt-def-category-bott-samelson-bimodules-bsbim. -/
theorem tmul_smul (w : List B) (f g : 𝓡) (m : P.BottSamelson cs w) :
    (f ⊗ₜ[k] g) • m =
      P.bottSamelsonSingle cs w 0 f * P.bottSamelsonSingle cs w (Fin.last _) g * m := by
  show act P cs w (f ⊗ₜ[k] g) * m = _
  simp only [act]
  rfl

/-- Sanity (characterisation, `B_s = R ⊗_{R^s} R`): an `s`-invariant polynomial acts on the
1-tensor of `B_s` in the same way from the left and from the right.
Catalogue: rt-def-category-bott-samelson-bimodules-bsbim. -/
theorem invariant_smul_one (s : B) (f : 𝓡) (hf : P.polyAction cs (cs.simple s) f = f) :
    (f ⊗ₜ[k] (1 : 𝓡)) • (1 : P.BottSamelson cs [s]) = ((1 : 𝓡) ⊗ₜ[k] f) • 1 := by
  rw [tmul_smul, tmul_smul]
  simp only [bottSamelsonSingle, map_one, mul_one]
  exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨0, f, (AlgHom.mem_equalizer _ _ _).mpr hf,
    by simp only [mul_one, one_mul]; rfl⟩)

/-- Sanity (non-instance of `B_s ≅ R`): `B_s` maps onto `R_s`, `f ⊗ g ↦ f s(g)`, so left and right
actions on `B_s` are not identified beyond `R^s`.
Catalogue: rt-def-category-bott-samelson-bimodules-bsbim. -/
theorem exists_hom_to_twisted (s : B) : ∃ ψ : P.BottSamelson cs [s] →+* 𝓡, ∀ f,
    ψ (P.bottSamelsonSingle cs [s] 0 f) = f ∧
      ψ (P.bottSamelsonSingle cs [s] 1 f) = P.polyAction cs (cs.simple s) f :=
  ⟨evalBS P cs [s] ![AlgHom.id k 𝓡, P.polyAction cs (cs.simple s)]
      (fun i f hf ↦ by fin_cases i; simpa using hf.symm),
    fun f ↦ ⟨by simp [evalBS_single], by simp [evalBS_single]⟩⟩

/-- The ring map `B_s → R`, `f ⊗ g ↦ f s(g)`. -/
noncomputable def twistHom (s : B) : P.BottSamelson cs [s] →+* 𝓡 :=
  evalBS P cs [s] ![AlgHom.id k 𝓡, P.polyAction cs (cs.simple s)]
    (fun i f hf ↦ by fin_cases i; simpa using hf.symm)

/-- Sanity (`B_s → R_s`): `(f ⊗ g) · 1 ∈ B_s` maps to `f s(g)` under `f ⊗ g ↦ f s(g)`;
fails if the right action of `R` is put on the first tensor factor (it would give `f g`).
Catalogue: rt-def-category-bott-samelson-bimodules-bsbim. -/
theorem twistHom_tmul_smul_one (s : B) (f g : 𝓡) :
    twistHom P cs s ((f ⊗ₜ[k] g) • (1 : P.BottSamelson cs [s])) =
      f * P.polyAction cs (cs.simple s) g := by
  rw [tmul_smul, mul_one, map_mul, twistHom, evalBS_single, evalBS_single]
  rfl

omit [Module.Free k h] [Module.Finite k h] in
/-- `1 ≠ 0` in `R` over a nontrivial `k`. -/
theorem one_ne_zero' [Nontrivial k] : (1 : 𝓡) ≠ 0 := fun h0 ↦
  one_ne_zero ((SymmetricAlgebra.algebraMap_inj (M := Dual k h) (1 : k) 0).mp
    (by rw [map_one, map_zero]; exact h0))

/-- Sanity: `merge ∘ split` kills the 1-tensor, since `∂_s(1) = 0`.
Catalogue: rt-def-trivalent-vertex-generators. -/
theorem merge_split_one (s : B) (V : P.TrivalentVertices cs s) : V.merge (V.split 1) = 0 := by
  rw [V.split_one]
  have h1 := V.merge_single 1 0 (by simp)
  simp only [bottSamelsonSingle, map_one, map_zero] at h1
  exact h1

/-- Sanity (non-instance): the split vertex is non-zero: `B_sB_s → R`, `f ⊗ g ⊗ h ↦ fgh`, sends
`split(1)` to `1`.
Catalogue: rt-def-trivalent-vertex-generators. -/
theorem split_one_ne_zero [Nontrivial k] (s : B) (V : P.TrivalentVertices cs s) :
    V.split 1 ≠ 0 := by
  intro h0
  have := congrArg (evalBS P cs [s, s] (fun _ ↦ AlgHom.id k 𝓡) (fun _ _ _ ↦ rfl)) h0
  rw [V.split_one, map_one, map_zero] at this
  exact one_ne_zero' this

omit [Module.Free k h] [Module.Finite k h] in
/-- Sanity (characterisation): `1 ⊗ v ∈ R_{>0}` on the right for a linear form `v`; fails if the
ideal is generated by `R_{>0}` on the left (`includeLeft`).
Catalogue: rt-con-canonically-normalised-isomorphism-x-b-x-b-x-1. -/
theorem one_tmul_ι_mem_rightPositive (v : Dual k h) :
    (1 : 𝓡) ⊗ₜ[k] SymmetricAlgebra.ι k (Dual k h) v ∈
      SymmetricAlgebra.rightPositive k (Dual k h) :=
  Ideal.mem_map_of_mem Algebra.TensorProduct.includeRight
    (RingHom.mem_ker.mpr (SymmetricAlgebra.algebraMapInv_ι v))

omit [Module.Free k h] [Module.Finite k h] in
/-- Sanity (characterisation): `♯` exchanges the two actions, `(f ⊗ g) ·♯ n = (g ⊗ f) · n`.
Catalogue: rt-con-canonically-normalised-isomorphism-x-b-x-b-x-1. -/
theorem sharp_tmul_smul (N : ModuleCat.{u₂} (𝓡 ⊗[k] 𝓡)) (f g : 𝓡) (n : N) :
    (f ⊗ₜ[k] g) • (show (Bimodule.sharp k 𝓡).obj N from n) = (g ⊗ₜ[k] f) • n :=
  congrArg (· • n) (Algebra.TensorProduct.comm_tmul (R := k) (A := 𝓡) (B := 𝓡) f g)

/-- Sanity (non-instance): a normalisation is never by the zero generator.
Catalogue: rt-con-canonically-normalised-isomorphism-x-b-x-b-x-1. -/
theorem SharpNormalisation.c_ne_zero {x : W} {Bx Bx' : ModuleCat.{max u₁ u₂} (𝓡 ⊗[k] 𝓡)}
    {c : Bx ⟶ ModuleCat.of _ (P.StandardBimodule cs x)}
    {c' : Bx' ⟶ ModuleCat.of _ (P.StandardBimodule cs x⁻¹)} {hc}
    (_N : SharpNormalisation x c c' hc) : c ≠ 0 := by
  intro h0
  apply hc
  rw [h0, ModuleCat.hom_zero]
  exact Submodule.zero_mem _

/-- `W` preserves constant terms. -/
theorem algebraMapInv_polyAction (w : W) (f : 𝓡) :
    SymmetricAlgebra.algebraMapInv (P.polyAction cs w f) = SymmetricAlgebra.algebraMapInv f := by
  have : (SymmetricAlgebra.algebraMapInv (R := k) (M := Dual k h)).comp (P.polyAction cs w) =
      SymmetricAlgebra.algebraMapInv := by
    apply SymmetricAlgebra.algHom_ext
    refine LinearMap.ext fun φ ↦ ?_
    simp [CoxeterMatrix.Realization.polyAction, SymmetricAlgebra.algebraMapInv_ι]
  exact AlgHom.congr_fun this f

/-- Elements of `R ⊗ R_{>0}` act on `R_w` by elements with zero constant term. -/
theorem algebraMapInv_productMap (w : W) {r : 𝓡 ⊗[k] 𝓡}
    (hr : r ∈ SymmetricAlgebra.rightPositive k (Dual k h)) :
    SymmetricAlgebra.algebraMapInv
      (Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs w) r) = 0 := by
  have : SymmetricAlgebra.rightPositive k (Dual k h) ≤ RingHom.ker
      ((SymmetricAlgebra.algebraMapInv.comp (Algebra.TensorProduct.productMap (AlgHom.id k 𝓡)
        (P.polyAction cs w))).toRingHom) := by
    refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
    rw [Ideal.mem_comap, RingHom.mem_ker]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_comp, Function.comp_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.productMap_apply_tmul,
      AlgHom.id_apply, one_mul, algebraMapInv_polyAction]
    exact RingHom.mem_ker.mp ha
  exact this hr

/-- Maps in `R_{>0} · Hom(N, R_w)` take values with zero constant term. -/
theorem algebraMapInv_apply_of_mem (w : W) {N : ModuleCat.{max u₁ u₂} (𝓡 ⊗[k] 𝓡)}
    {ψ : N →ₗ[𝓡 ⊗[k] 𝓡] P.StandardBimodule cs w}
    (hψ : ψ ∈ SymmetricAlgebra.rightPositive k (Dual k h) •
      (⊤ : Submodule (𝓡 ⊗[k] 𝓡) (N →ₗ[𝓡 ⊗[k] 𝓡] P.StandardBimodule cs w))) (m : N) :
    SymmetricAlgebra.algebraMapInv (show 𝓡 from ψ m) = 0 := by
  refine Submodule.smul_induction_on (p := fun ψ : N →ₗ[𝓡 ⊗[k] 𝓡] P.StandardBimodule cs w ↦
    SymmetricAlgebra.algebraMapInv (show 𝓡 from ψ m) = 0) hψ ?_ ?_
  · intro r hr n _
    show SymmetricAlgebra.algebraMapInv (Algebra.TensorProduct.productMap (AlgHom.id k 𝓡)
      (P.polyAction cs w) r * (show 𝓡 from n m)) = 0
    rw [map_mul, algebraMapInv_productMap P cs w hr, zero_mul]
  · intro x y hx hy
    show SymmetricAlgebra.algebraMapInv ((show 𝓡 from x m) + (show 𝓡 from y m)) = 0
    rw [map_add, hx, hy, add_zero]

/-- Sanity (`λ = 1` pins the scalar): if `φ` is normalised and some `c(m)` has non-zero
constant term, no multiple `a • φ` with `a ≠ 1` is normalised for the same generators `c`, `c'`;
fails if `c'` (or `c`) is chosen together with `φ` (then every multiple is normalised).
Catalogue: rt-con-canonically-normalised-isomorphism-x-b-x-b-x-1. -/
theorem SharpNormalisation.not_exists_smul [IsDomain k] {x : W}
    {Bx Bx' : ModuleCat.{max u₁ u₂} (𝓡 ⊗[k] 𝓡)} {c : Bx ⟶ ModuleCat.of _ (P.StandardBimodule cs x)}
    {c' : Bx' ⟶ ModuleCat.of _ (P.StandardBimodule cs x⁻¹)} {hc}
    (N : SharpNormalisation x c c' hc) (m : (Bimodule.sharp k 𝓡).obj Bx)
    (hm : SymmetricAlgebra.algebraMapInv (show 𝓡 from c.hom m) ≠ 0) (a : k) (ha : a ≠ 1) :
    ¬ ∃ N' : SharpNormalisation x c c' hc, N'.φ.hom = algebraMap k (𝓡 ⊗[k] 𝓡) a • N.φ.hom := by
  rintro ⟨N', hN'⟩
  obtain ⟨d, hd, hdm⟩ := N.normalised
  obtain ⟨d', hd', hdm'⟩ := N'.normalised
  have hsum : ∀ d₀ : (Bimodule.sharp k 𝓡).obj Bx →ₗ[𝓡 ⊗[k] 𝓡] P.StandardBimodule cs x⁻¹,
      d₀ ∈ SymmetricAlgebra.rightPositive k (Dual k h) • ⊤ →
      SymmetricAlgebra.algebraMapInv (P.polyAction cs x⁻¹ (c.hom m) + show 𝓡 from d₀ m) =
        SymmetricAlgebra.algebraMapInv (show 𝓡 from c.hom m) := fun d₀ hd₀ ↦ by
    rw [map_add, algebraMapInv_apply_of_mem P cs x⁻¹ hd₀, add_zero]
    exact algebraMapInv_polyAction P cs x⁻¹ _
  let ev : P.StandardBimodule cs x⁻¹ → k := fun v ↦ SymmetricAlgebra.algebraMapInv (show 𝓡 from v)
  have e : ev (c'.hom (N.φ.hom.hom m)) = SymmetricAlgebra.algebraMapInv (show 𝓡 from c.hom m) :=
    (congrArg ev (hdm m)).trans (hsum d hd)
  have e' : a * ev (c'.hom (N.φ.hom.hom m)) =
      SymmetricAlgebra.algebraMapInv (show 𝓡 from c.hom m) := by
    refine Eq.trans ?_ ((congrArg ev (hdm' m)).trans (hsum d' hd'))
    rw [hN', ModuleCat.hom_smul, LinearMap.smul_apply, map_smul]
    change _ = SymmetricAlgebra.algebraMapInv (Algebra.TensorProduct.productMap (AlgHom.id k 𝓡)
      (P.polyAction cs x⁻¹) (algebraMap k (𝓡 ⊗[k] 𝓡) a) * (show 𝓡 from c'.hom (N.φ.hom.hom m)))
    rw [map_mul, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
  rw [e] at e'
  exact ha (mul_right_cancel₀ hm (e'.trans (one_mul _).symm))

theorem polyAction_mul' (w w' : W) :
    P.polyAction cs (w * w') = (P.polyAction cs w).comp (P.polyAction cs w') := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun φ ↦ ?_
  show P.polyAction cs (w * w') (SymmetricAlgebra.ι k _ φ) =
    P.polyAction cs w (P.polyAction cs w' (SymmetricAlgebra.ι k _ φ))
  simp only [Realization.polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
  congr 1
  refine LinearMap.ext fun v ↦ ?_
  simp only [mul_inv_rev, map_mul, LinearMap.dualMap_apply, End.mul_apply]

theorem polyAction_one' : P.polyAction cs 1 = AlgHom.id k 𝓡 := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun φ ↦ ?_
  simp [Realization.polyAction, Module.End.one_eq_id, LinearMap.dualMap_id]

theorem polyAction_inv_apply (x : W) (f : 𝓡) : P.polyAction cs x⁻¹ (P.polyAction cs x f) = f := by
  rw [← AlgHom.comp_apply, ← polyAction_mul', inv_mul_cancel, polyAction_one', AlgHom.id_apply]

theorem polyAction_apply_inv (x : W) (f : 𝓡) : P.polyAction cs x (P.polyAction cs x⁻¹ f) = f := by
  rw [← AlgHom.comp_apply, ← polyAction_mul', mul_inv_cancel, polyAction_one', AlgHom.id_apply]

theorem polyAction_inv_productMap_comm (x : W) :
    (P.polyAction cs x⁻¹).comp ((Algebra.TensorProduct.productMap (AlgHom.id k 𝓡)
      (P.polyAction cs x)).comp (Algebra.TensorProduct.comm k 𝓡 𝓡).toAlgHom) =
    Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs x⁻¹) := by
  apply Algebra.TensorProduct.ext'
  intro f g
  show P.polyAction cs x⁻¹ (Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs x)
    (Algebra.TensorProduct.comm k 𝓡 𝓡 (f ⊗ₜ g))) = _
  rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.productMap_apply_tmul,
    Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, AlgHom.id_apply, map_mul,
    polyAction_inv_apply, mul_comm]

/-- `m ↦ x⁻¹(m)`, `R_x♯ ≅ R_{x⁻¹}`. -/
noncomputable def sharpStandardEquiv (x : W) :
    (Bimodule.sharp k 𝓡).obj (ModuleCat.of (𝓡 ⊗[k] 𝓡) (P.StandardBimodule cs x)) ≃ₗ[𝓡 ⊗[k] 𝓡]
      P.StandardBimodule cs x⁻¹ where
  toFun m := (P.polyAction cs x⁻¹ (show 𝓡 from m) : 𝓡)
  invFun m := (P.polyAction cs x (show 𝓡 from m) : 𝓡)
  map_add' m m' := map_add (P.polyAction cs x⁻¹) (show 𝓡 from m) (show 𝓡 from m')
  map_smul' r m := by
    show P.polyAction cs x⁻¹ (Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs x)
        (Algebra.TensorProduct.comm k 𝓡 𝓡 r) * (show 𝓡 from m)) =
      Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs x⁻¹) r *
        P.polyAction cs x⁻¹ (show 𝓡 from m)
    rw [map_mul]
    congr 1
    exact AlgHom.congr_fun (polyAction_inv_productMap_comm P cs x) r
  left_inv m := polyAction_apply_inv P cs x (show 𝓡 from m)
  right_inv m := polyAction_inv_apply P cs x (show 𝓡 from m)

/-- The identity of `R_x` is not in `R_{>0} · End(R_x)`. -/
theorem id_not_mem [Nontrivial k] (x : W) :
    ModuleCat.Hom.hom (𝟙 (ModuleCat.of (𝓡 ⊗[k] 𝓡) (P.StandardBimodule cs x))) ∉
      SymmetricAlgebra.rightPositive k (Dual k h) • (⊤ : Submodule (𝓡 ⊗[k] 𝓡)
        (ModuleCat.of (𝓡 ⊗[k] 𝓡) (P.StandardBimodule cs x) →ₗ[𝓡 ⊗[k] 𝓡]
          ModuleCat.of (𝓡 ⊗[k] 𝓡) (P.StandardBimodule cs x))) := fun hm ↦ by
  have h1 := algebraMapInv_apply_of_mem P cs x hm ((1 : 𝓡) : P.StandardBimodule cs x)
  change SymmetricAlgebra.algebraMapInv (1 : 𝓡) = 0 at h1
  rw [map_one] at h1
  exact one_ne_zero h1

/-- Sanity (instance, and `x⁻¹` in `λ = 1`): the standard bimodule `R_x` with the identity
generators is normalised by `φ = x⁻¹ : R_x♯ ≅ R_{x⁻¹}`, `c' ∘ φ = x⁻¹ ∘ c` on the nose; fails if
the transport of `c` uses `x` in place of `x⁻¹`.
Catalogue: rt-con-canonically-normalised-isomorphism-x-b-x-b-x-1. -/
theorem nonempty_sharpNormalisation_standard [Nontrivial k] (x : W) :
    Nonempty (SharpNormalisation x (𝟙 (ModuleCat.of (𝓡 ⊗[k] 𝓡) (P.StandardBimodule cs x)))
      (𝟙 (ModuleCat.of (𝓡 ⊗[k] 𝓡) (P.StandardBimodule cs x⁻¹))) (id_not_mem P cs x)) :=
  ⟨{ φ := (sharpStandardEquiv P cs x).toModuleIso
     normalised := ⟨0, Submodule.zero_mem _, fun m ↦ by
       rw [LinearMap.zero_apply, add_zero]
       rfl⟩ }⟩

set_option hygiene false in
/-- `φ_s : R^s ⊗ R → R ⊗ R`, along which Dihedral's `B_s ⊗_R -` is restriction then extension. -/
local notation "φ[" s "]" => ((Algebra.TensorProduct.map (P.invariantSubalgebra cs s).val
  (AlgHom.id k (SymmetricAlgebra k (Dual k h)))).toRingHom :
    P.invariantSubalgebra cs s ⊗[k] SymmetricAlgebra k (Dual k h) →+*
      SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h))

set_option backward.isDefEq.respectTransparency false in
/-- `(x f(a)) ⊗ n = x ⊗ (a n)` in `S ⊗_{A, f} N`. -/
theorem extendScalars_mul_tmul {A S : Type*} [CommRing A] [CommRing S] (f : A →+* S)
    {N : ModuleCat.{u₁} A} (x : S) (a : A) (n : N) :
    (x * f a) ⊗ₜ[A,f] n = x ⊗ₜ[A,f] (a • n) := by
  let _ : Module A S := Module.compHom S f
  rw [mul_comm]
  exact TensorProduct.smul_tmul (R := A) a x n

/-- `bottSamelsonSingle` is a ring map in the polynomial. -/
noncomputable def singleHom (w : List B) (i : Fin (w.length + 1)) : 𝓡 →+* P.BottSamelson cs w :=
  (Ideal.Quotient.mk (P.bottSamelsonIdeal cs w)).comp
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ ↦ 𝓡) i).toRingHom

theorem singleHom_apply (w : List B) (i : Fin (w.length + 1)) (f : 𝓡) :
    singleHom P cs w i f = P.bottSamelsonSingle cs w i f := rfl

theorem single_eq_of_mem (w : List B) (i : Fin w.length) (f : 𝓡)
    (hf : f ∈ P.invariantSubalgebra cs w[i]) :
    P.bottSamelsonSingle cs w i.castSucc f = P.bottSamelsonSingle cs w i.succ f :=
  Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i, f, hf, rfl⟩)

theorem act_tmul (w : List B) (f g : 𝓡) :
    act P cs w (f ⊗ₜ[k] g) =
      P.bottSamelsonSingle cs w 0 f * P.bottSamelsonSingle cs w (Fin.last _) g := by
  simp only [act]
  rfl

theorem smul_eq_act_mul (w : List B) (r : 𝓡 ⊗[k] 𝓡) (m : P.BottSamelson cs w) :
    r • m = act P cs w r * m := rfl

/-- Bott–Samelson bimodules are closed under the tensor product over `R`: `B_v ⊗_R B_w` is the
bimodule of the joined word `vw`, and the elements `1 ⊗ ⋯ ⊗ f ⊗ ⋯ ⊗ 1` of both factors go to
elements of this form, in the same place. Here `R` acts on `B_v` from the right and on `B_w` from
the left. -/
theorem exists_tensor_equiv (v w : List B) :
    let _ : Algebra 𝓡 (P.BottSamelson cs v) := (singleHom P cs v (Fin.last _)).toAlgebra
    let _ : Algebra 𝓡 (P.BottSamelson cs w) := (singleHom P cs w 0).toAlgebra
    ∃ e : P.BottSamelson cs v ⊗[𝓡] P.BottSamelson cs w ≃+* P.BottSamelson cs (v ++ w),
      (∀ (i : Fin (v.length + 1)) (i' : Fin ((v ++ w).length + 1)) (f : 𝓡), (i' : ℕ) = i →
        e (P.bottSamelsonSingle cs v i f ⊗ₜ 1) = P.bottSamelsonSingle cs (v ++ w) i' f) ∧
      ∀ (j : Fin (w.length + 1)) (j' : Fin ((v ++ w).length + 1)) (f : 𝓡),
        (j' : ℕ) = v.length + j →
        e (1 ⊗ₜ P.bottSamelsonSingle cs w j f) = P.bottSamelsonSingle cs (v ++ w) j' f := by
  intro _ _
  obtain ⟨e, h, h'⟩ := P.exists_bottSamelson_tensor_equiv cs v w
  refine ⟨e, fun i i' f hi ↦ ?_, fun j j' f hj ↦ ?_⟩
  · obtain rfl : i' = appendLeft w i := Fin.ext hi
    exact h i f
  · obtain rfl : j' = appendRight v j := Fin.ext hj
    exact h' j f

/-- The graded bimodule `B_w`: with polynomials of degree `n` in degree `2n` and the shift by the
length of `w`, the element `1 ⊗ ⋯ ⊗ f ⊗ ⋯ ⊗ 1` has degree `2n - ℓ` for `f` homogeneous of degree
`n`, the homogeneous elements of all degrees span `B_w`, and each element is in one way the sum of
its homogeneous parts. -/
theorem exists_grading (w : List B) : ∃ G : ℤ → AddSubgroup (P.BottSamelson cs w),
    DirectSum.IsInternal G ∧
      (∀ (i : Fin (w.length + 1)) (n : ℕ),
        ∀ f ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n,
          P.bottSamelsonSingle cs w i f ∈ G (2 * n - w.length)) ∧
      ∀ a b, ∀ x ∈ G a, ∀ y ∈ G b, x * y ∈ G (a + b + w.length) :=
  ⟨P.bottSamelsonGrading cs w, P.isInternal_bottSamelsonGrading cs w,
    fun i _ _ hf ↦ P.bottSamelsonSingle_mem_grading cs w i hf,
    fun _ _ _ hx _ hy ↦ P.mul_mem_bottSamelsonGrading cs hx hy⟩

omit [Module.Free k h] [Module.Finite k h] in
/-- A polynomial of degree `i`, where linear forms have degree two, is `0` or homogeneous of
polynomial degree `i / 2`. -/
theorem eq_zero_or_mem_pow {i : ℤ} {f : 𝓡}
    (hf : f ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) i) :
    f = 0 ∨ ∃ n : ℕ, 2 * (n : ℤ) = i ∧
      f ∈ LinearMap.range (SymmetricAlgebra.ι k (Dual k h)) ^ n := by
  by_cases hi : ∃ n : ℕ, 2 * (n : ℤ) = i
  · obtain ⟨n, rfl⟩ := hi
    refine .inr ⟨n, rfl, (iSup₂_le fun m hm ↦ ?_ :
      SymmetricAlgebra.doubledIntGrading k (Dual k h) (2 * n) ≤ _) hf⟩
    obtain rfl : m = n := by omega
    exact le_rfl
  · exact .inl ((Submodule.mem_bot k).1 ((iSup₂_le fun n hn ↦ (hi ⟨n, hn⟩).elim :
      SymmetricAlgebra.doubledIntGrading k (Dual k h) i ≤ ⊥) hf))

open BottSamelsonBimodule in
/-- `B_w` is the bimodule of the object `w` of the category of Bott–Samelson bimodules, with the
same elements `1 ⊗ ⋯ ⊗ f ⊗ ⋯ ⊗ 1` and the same homogeneous elements of each degree. -/
theorem exists_equiv_expression (w : List B) :
    ∃ e : P.BottSamelson cs w ≃+* Expression (simpleReflection P cs) w.get,
      (∀ i f, e (P.bottSamelsonSingle cs w i f) = Expression.slot _ w.get i f) ∧
      ∀ d, (P.bottSamelsonGrading cs w d).map e.toRingHom.toAddMonoidHom =
        Expression.piece _ w.get (SymmetricAlgebra.doubledIntGrading k (Dual k h)) d := by
  have hconst : ∀ (i : Fin (w.length + 1)) (c : k),
      Expression.slot (simpleReflection P cs) w.get i (algebraMap k _ c) =
        Expression.slot _ w.get 0 (algebraMap k _ c) := fun i c ↦ by
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      exact (SlotTensor.slotHom_castSucc_eq_succ j
        (simpleReflection_algebraMap P cs _ c)).symm.trans ih
  obtain ⟨φ, hφ⟩ := P.exists_bottSamelson_ringHom cs (w := w)
    (fun i ↦ Expression.slot (simpleReflection P cs) w.get i) hconst
    fun i f hf ↦ SlotTensor.slotHom_castSucc_eq_succ i ((AlgHom.mem_equalizer _ _ _).mp hf)
  let ψ : Expression (simpleReflection P cs) w.get →+* P.BottSamelson cs w :=
    SlotTensor.quotientLift _ w.get (fun i ↦ P.bottSamelsonHom cs w i)
      fun j r hr ↦ P.bottSamelsonHom_eq cs j ((AlgHom.mem_equalizer _ _ _).mpr hr)
  have hψ : ∀ i f, ψ (Expression.slot _ w.get i f) = P.bottSamelsonSingle cs w i f :=
    SlotTensor.quotientLift_slotHom _ _ _ _
  let e : P.BottSamelson cs w ≃+* Expression (simpleReflection P cs) w.get :=
    RingEquiv.ofRingHom φ ψ
      (SlotTensor.quotient_ringHom_ext _ _ fun i f ↦ (congrArg φ (hψ i f)).trans (hφ i f))
      (P.bottSamelson_ringHom_ext cs fun i f ↦ (congrArg ψ (hφ i f)).trans (hψ i f))
  have he : ∀ f : Fin (w.length + 1) → 𝓡,
      e (Ideal.Quotient.mk (P.bottSamelsonIdeal cs w) (PiTensorProduct.tprod k f)) =
        ∏ i, Expression.slot _ w.get i (f i) := fun f ↦ by
    rw [P.mk_tprod_eq_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ hφ i (f i)
  refine ⟨e, hφ, fun d ↦ ?_⟩
  rw [bottSamelsonGrading, AddMonoidHom.map_closure, Expression.piece]
  refine le_antisymm ((AddSubgroup.closure_le _).mpr ?_) ((AddSubgroup.closure_le _).mpr ?_)
  · rintro _ ⟨_, ⟨f, n, hf, hd, rfl⟩, rfl⟩
    refine AddSubgroup.subset_closure ⟨f, fun i ↦ 2 * n i, fun i ↦ ?_, ?_, he f⟩
    · exact Submodule.mem_iSup_of_mem (n i) (Submodule.mem_iSup_of_mem rfl (hf i))
    · rw [← Finset.mul_sum]
      omega
  · rintro _ ⟨f, n, hf, hd, rfl⟩
    by_cases h0 : ∃ i, f i = 0
    · obtain ⟨i, hi⟩ := h0
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, map_zero])]
      exact zero_mem _
    · choose m hm hf' using fun i ↦ (eq_zero_or_mem_pow (hf i)).resolve_left fun hi ↦ h0 ⟨i, hi⟩
      refine AddSubgroup.subset_closure ⟨_, ⟨f, m, hf', ?_, rfl⟩, he f⟩
      rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ ↦ hm i, hd, add_sub_cancel_right]

/-- `f₀ ⊗ ⋯ ⊗ fₙ ↦ ∏ gᵢ(fᵢ)` into a commutative `k`-algebra. -/
noncomputable def evalTensorTo (n : ℕ) {A : Type*} [CommRing A] [Algebra k A]
    (g : Fin (n + 1) → 𝓡 →ₐ[k] A) : (PiTensorProduct k fun _ : Fin (n + 1) ↦ 𝓡) →ₐ[k] A :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra k (Fin (n + 1)) A).compLinearMap fun i ↦ (g i).toLinearMap)
    (by simp) (fun x y ↦ by simp [Finset.prod_mul_distrib])

omit [Module.Free k h] [Module.Finite k h] in
theorem evalTensorTo_single (n : ℕ) {A : Type*} [CommRing A] [Algebra k A]
    (g : Fin (n + 1) → 𝓡 →ₐ[k] A) (i : Fin (n + 1)) (f : 𝓡) :
    evalTensorTo n g (PiTensorProduct.singleAlgHom (A := fun _ ↦ 𝓡) i f) = g i f := by
  show PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin (n + 1)) A).compLinearMap
    fun i ↦ (g i).toLinearMap) (PiTensorProduct.tprod k (Pi.mulSingle i f)) = g i f
  rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fintype.prod_eq_single i fun j hj ↦ by
      simp [Pi.mulSingle_eq_of_ne hj]]
  simp

set_option maxSynthPendingDepth 3 in
set_option backward.isDefEq.respectTransparency false in
/-- `1 ⊗ 1 ∈` Dihedral's `B_s`. -/
noncomputable def e₁ (s : B) : P.bottSamelson cs [s] :=
  ((1 : 𝓡 ⊗[k] 𝓡) ⊗ₜ[_, φ[s]] (1 : 𝓡) : P.bottSamelson cs [s])

set_option maxSynthPendingDepth 3 in
set_option backward.isDefEq.respectTransparency false in
/-- A polynomial as an element of `R` restricted to `R^s ⊗ R`. -/
def asR₀ (s : B) (x : 𝓡) : (ModuleCat.restrictScalars φ[s]).obj (P.bottSamelson cs []) := x

theorem smul_one_restrict (s : B) (c : P.invariantSubalgebra cs s ⊗[k] 𝓡) :
    c • asR₀ P cs s 1 = asR₀ P cs s (Algebra.TensorProduct.lmul' k (φ[s] c)) := by
  change Algebra.TensorProduct.lmul' k (φ[s] c) * 1 = _
  exact mul_one _

set_option maxSynthPendingDepth 3 in
set_option backward.isDefEq.respectTransparency false in
/-- `1 ⊗ n = (1 ⊗ n) · (1 ⊗ 1)` in Dihedral's `B_s`. -/
theorem one_tmul_eq_smul_e₁ (s : B) (n : 𝓡) :
    ((1 : 𝓡 ⊗[k] 𝓡) ⊗ₜ[_, φ[s]] n : P.bottSamelson cs [s]) =
      ((1 : 𝓡) ⊗ₜ[k] n) • e₁ P cs s := by
  have hφ : φ[s] ((1 : P.invariantSubalgebra cs s) ⊗ₜ[k] n) = (1 : 𝓡) ⊗ₜ[k] n := by simp
  have h1 := extendScalars_mul_tmul φ[s] (N := (ModuleCat.restrictScalars φ[s]).obj
    (P.bottSamelson cs [])) 1 (1 ⊗ₜ n) (1 : 𝓡)
  have h2 := smul_one_restrict P cs s ((1 : P.invariantSubalgebra cs s) ⊗ₜ[k] n)
  have hn : Algebra.TensorProduct.lmul' k (φ[s] ((1 : P.invariantSubalgebra cs s) ⊗ₜ[k] n)) =
      n := by simp
  have hz : (1 : 𝓡 ⊗[k] 𝓡) * φ[s] ((1 : P.invariantSubalgebra cs s) ⊗ₜ[k] n) =
      (1 : 𝓡) ⊗ₜ[k] n * 1 := by rw [hφ, one_mul, mul_one]
  refine Eq.trans ?_ (h1.symm.trans
    (congrArg (fun z : 𝓡 ⊗[k] 𝓡 ↦ (z ⊗ₜ[_, φ[s]] (1 : 𝓡) : P.bottSamelson cs [s])) hz))
  refine congrArg (fun m : (ModuleCat.restrictScalars φ[s]).obj (P.bottSamelson cs []) ↦
    ((1 : 𝓡 ⊗[k] 𝓡) ⊗ₜ[_, φ[s]] m : P.bottSamelson cs [s])) ?_
  exact (h2.trans (congrArg (asR₀ P cs s) hn)).symm

set_option maxSynthPendingDepth 3 in
set_option backward.isDefEq.respectTransparency false in
theorem tmul_eq_smul_e₁ (s : B) (y : 𝓡 ⊗[k] 𝓡) (n : 𝓡) :
    (y ⊗ₜ[_, φ[s]] n : P.bottSamelson cs [s]) = (y * ((1 : 𝓡) ⊗ₜ[k] n)) • e₁ P cs s := by
  refine Eq.trans ?_ ((congrArg (y • ·) (one_tmul_eq_smul_e₁ P cs s n)).trans (mul_smul _ _ _).symm)
  exact (congrArg (fun z : 𝓡 ⊗[k] 𝓡 ↦ (z ⊗ₜ[_, φ[s]] n : P.bottSamelson cs [s])) (mul_one y)).symm

set_option maxSynthPendingDepth 3 in
set_option backward.isDefEq.respectTransparency false in
theorem invariant_smul_e₁ (s : B) (u : 𝓡) (hu : u ∈ P.invariantSubalgebra cs s) :
    (u ⊗ₜ[k] (1 : 𝓡)) • e₁ P cs s = ((1 : 𝓡) ⊗ₜ[k] u) • e₁ P cs s := by
  have h₁ := extendScalars_mul_tmul φ[s] (N := (ModuleCat.restrictScalars φ[s]).obj
    (P.bottSamelson cs [])) 1 (⟨u, hu⟩ ⊗ₜ 1) (1 : 𝓡)
  have h₂ := extendScalars_mul_tmul φ[s] (N := (ModuleCat.restrictScalars φ[s]).obj
    (P.bottSamelson cs [])) 1 (1 ⊗ₜ u) (1 : 𝓡)
  have hz₁ : u ⊗ₜ[k] (1 : 𝓡) * 1 = 1 * φ[s] (⟨u, hu⟩ ⊗ₜ[k] (1 : 𝓡)) := by simp
  have hz₂ : (1 : 𝓡) ⊗ₜ[k] u * 1 = 1 * φ[s] ((1 : P.invariantSubalgebra cs s) ⊗ₜ[k] u) := by
    simp
  have hm : Algebra.TensorProduct.lmul' k (φ[s] (⟨u, hu⟩ ⊗ₜ[k] (1 : 𝓡))) =
      Algebra.TensorProduct.lmul' k (φ[s] ((1 : P.invariantSubalgebra cs s) ⊗ₜ[k] u)) := by simp
  have hmid := (smul_one_restrict P cs s (⟨u, hu⟩ ⊗ₜ[k] (1 : 𝓡))).trans
    ((congrArg (asR₀ P cs s) hm).trans
    (smul_one_restrict P cs s ((1 : P.invariantSubalgebra cs s) ⊗ₜ[k] u)).symm)
  refine (congrArg (fun z : 𝓡 ⊗[k] 𝓡 ↦ (z ⊗ₜ[_, φ[s]] (1 : 𝓡) : P.bottSamelson cs [s])) hz₁).trans
    (h₁.trans (Eq.trans ?_ (h₂.symm.trans (congrArg (fun z : 𝓡 ⊗[k] 𝓡 ↦
      (z ⊗ₜ[_, φ[s]] (1 : 𝓡) : P.bottSamelson cs [s])) hz₂.symm))))
  exact congrArg (fun m : (ModuleCat.restrictScalars φ[s]).obj (P.bottSamelson cs []) ↦
    ((1 : 𝓡 ⊗[k] 𝓡) ⊗ₜ[_, φ[s]] m : P.bottSamelson cs [s])) hmid

set_option maxSynthPendingDepth 3 in
set_option backward.isDefEq.respectTransparency false in
/-- Dihedral's `B_s` is generated by `1 ⊗ 1`. -/
theorem exists_eq_smul_e₁ (s : B) (x : P.bottSamelson cs [s]) :
    ∃ a : 𝓡 ⊗[k] 𝓡, x = a • e₁ P cs s := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, (zero_smul _ _).symm⟩
  | tmul y n => exact ⟨_, tmul_eq_smul_e₁ P cs s y n⟩
  | add x x' hx hx' =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨a', rfl⟩ := hx'
    exact ⟨a + a', (add_smul _ _ _).symm⟩

theorem single_mul_act_one (s : B) (c : P.invariantSubalgebra cs s ⊗[k] 𝓡) (n : 𝓡) :
    P.bottSamelsonSingle cs [s] 1 (Algebra.TensorProduct.lmul' k (φ[s] c) * n) =
      act P cs [s] (φ[s] c) * P.bottSamelsonSingle cs [s] 1 n := by
  simp only [← singleHom_apply]
  induction c using TensorProduct.induction_on with
  | zero => simp only [map_zero, zero_mul]
  | tmul r g =>
    simp only [RingHom.coe_coe, AlgHom.toRingHom_eq_coe, Algebra.TensorProduct.map_tmul,
      Subalgebra.coe_val, AlgHom.id_apply, Algebra.TensorProduct.lmul'_apply_tmul, map_mul,
      act_tmul, ← singleHom_apply]
    rw [show singleHom P cs [s] 0 r = singleHom P cs [s] 1 r from single_eq_of_mem P cs [s] 0 r r.2]
    rfl
  | add c c' hc hc' => simp only [map_add, add_mul, hc, hc']

set_option maxSynthPendingDepth 3 in
/-- `n ↦ 1 ⊗ n`, `R → B_s` (quotient presentation), `R^s ⊗ R`-linear. -/
noncomputable def toQuot₁Aux (s : B) :
    (ModuleCat.restrictScalars (R := P.invariantSubalgebra cs s ⊗[k] 𝓡) (S := 𝓡 ⊗[k] 𝓡)
      φ[s]).obj (P.bottSamelson cs []) ⟶
    (ModuleCat.restrictScalars (R := P.invariantSubalgebra cs s ⊗[k] 𝓡) (S := 𝓡 ⊗[k] 𝓡)
      φ[s]).obj (ModuleCat.of (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs [s])) :=
  ConcreteCategory.ofHom
    { toFun := fun n ↦ (P.bottSamelsonSingle cs [s] 1 (@id 𝓡 n) : P.BottSamelson cs [s])
      map_add' := fun n n' ↦ (singleHom P cs [s] 1).map_add (@id 𝓡 n) (@id 𝓡 n')
      map_smul' := fun c n ↦ single_mul_act_one P cs s c (@id 𝓡 n) }

set_option maxSynthPendingDepth 3 in
/-- Dihedral's `B_s` to the quotient presentation, `f ⊗ g ↦ f ⊗ g`. -/
noncomputable def toQuot₁ (s : B) : P.bottSamelson cs [s] ⟶ ModuleCat.of (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs [s]) :=
  ((ModuleCat.extendRestrictScalarsAdj (R := P.invariantSubalgebra cs s ⊗[k] 𝓡)
    (S := 𝓡 ⊗[k] 𝓡) φ[s]).homEquiv _ _).symm (toQuot₁Aux P cs s)

set_option maxSynthPendingDepth 3 in
set_option backward.isDefEq.respectTransparency false in
theorem toQuot₁_one_tmul (s : B) (n : 𝓡) :
    (toQuot₁ P cs s).hom ((1 : 𝓡 ⊗[k] 𝓡) ⊗ₜ[_, φ[s]] n : P.bottSamelson cs [s]) =
      (P.bottSamelsonSingle cs [s] 1 n : P.BottSamelson cs [s]) :=
  congrArg (fun g ↦ g.hom (asR₀ P cs s n))
    (((ModuleCat.extendRestrictScalarsAdj (R := P.invariantSubalgebra cs s ⊗[k] 𝓡)
      (S := 𝓡 ⊗[k] 𝓡) φ[s]).homEquiv _ _).apply_symm_apply (toQuot₁Aux P cs s))

set_option maxSynthPendingDepth 3 in
set_option backward.isDefEq.respectTransparency false in
theorem toQuot₁_tmul (s : B) (y : 𝓡 ⊗[k] 𝓡) (n : 𝓡) :
    (toQuot₁ P cs s).hom (y ⊗ₜ[_, φ[s]] n : P.bottSamelson cs [s]) =
      y • (P.bottSamelsonSingle cs [s] 1 n : P.BottSamelson cs [s]) := by
  have e : (y ⊗ₜ[_, φ[s]] n : P.bottSamelson cs [s]) =
      y • ((1 : 𝓡 ⊗[k] 𝓡) ⊗ₜ[_, φ[s]] n : P.bottSamelson cs [s]) :=
    (congrArg (fun z : 𝓡 ⊗[k] 𝓡 ↦ (z ⊗ₜ[_, φ[s]] n : P.bottSamelson cs [s])) (mul_one y)).symm
  rw [e, map_smul, toQuot₁_one_tmul]

theorem toQuot₁_e₁ (s : B) : (toQuot₁ P cs s).hom (e₁ P cs s) = (1 : P.BottSamelson cs [s]) := by
  unfold e₁
  rw [toQuot₁_tmul, one_smul]
  exact map_one (singleHom P cs [s] 1)

omit [Module.Free k h] [Module.Finite k h] in
/-- `R^{⊗ 2} → R ⊗ R`, `f ⊗ g ↦ f ⊗ g`. -/
noncomputable def ψ₂ (k h : Type*) [CommRing k] [AddCommGroup h] [Module k h] :
    (PiTensorProduct k fun _ : Fin 2 ↦ SymmetricAlgebra k (Dual k h)) →ₐ[k]
      SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h) :=
  evalTensorTo 1 ![Algebra.TensorProduct.includeLeft, Algebra.TensorProduct.includeRight]

/-- `R ⊗ R → R^{⊗ 2}`, the map through which `R ⊗ R` acts on `B_s`. -/
noncomputable def pm (w : List B) :
    𝓡 ⊗[k] 𝓡 →ₐ[k] PiTensorProduct k fun _ : Fin (w.length + 1) ↦ 𝓡 :=
  Algebra.TensorProduct.productMap (PiTensorProduct.singleAlgHom (R := k) (A := fun _ ↦ 𝓡) 0)
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ ↦ 𝓡) (Fin.last w.length))

theorem act_eq_mk_pm (w : List B) (r : 𝓡 ⊗[k] 𝓡) :
    act P cs w r = Ideal.Quotient.mk (P.bottSamelsonIdeal cs w) (pm (B := B) w r) := rfl

omit [Module.Free k h] [Module.Finite k h] in
theorem ψ₂_pm (s : B) (r : 𝓡 ⊗[k] 𝓡) : ψ₂ k h (pm [s] r) = r := by
  induction r using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul f g =>
    rw [pm, Algebra.TensorProduct.productMap_apply_tmul, map_mul, ψ₂, evalTensorTo_single,
      evalTensorTo_single]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add r r' hr hr' => rw [map_add, map_add, hr, hr']

omit [Module.Free k h] [Module.Finite k h] in
theorem pm_ψ₂ (s : B) (t : PiTensorProduct k fun _ : Fin 2 ↦ 𝓡) : pm [s] (ψ₂ k h t) = t := by
  have : (pm (B := B) [s]).comp (ψ₂ k h) = AlgHom.id k _ := by
    refine PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun f ↦ ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply, ψ₂, evalTensorTo_single]
    fin_cases i
    · show pm [s] (f ⊗ₜ[k] (1 : 𝓡)) = _
      rw [pm, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one]
      try rfl
    · show pm [s] ((1 : 𝓡) ⊗ₜ[k] f) = _
      rw [pm, Algebra.TensorProduct.productMap_apply_tmul, map_one, one_mul]
      try rfl
  exact AlgHom.congr_fun this t

theorem ψ₂_smul_e₁_of_mem (s : B) {t : PiTensorProduct k fun _ : Fin 2 ↦ 𝓡}
    (ht : t ∈ P.bottSamelsonIdeal cs [s]) : ψ₂ k h t • e₁ P cs s = 0 := by
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, f, hf, rfl⟩ := hx
    have hf' : f ∈ P.invariantSubalgebra cs s := by simpa using hf
    fin_cases i
    rw [map_sub, sub_smul]
    simp only [ψ₂, evalTensorTo_single]
    try exact sub_eq_zero.mpr (invariant_smul_e₁ P cs s f hf')
  | zero => rw [map_zero]; try exact zero_smul (𝓡 ⊗[k] 𝓡) (e₁ P cs s)
  | add x y _ _ hx hy => rw [map_add, add_smul, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_eq_mul, map_mul, mul_smul, hx, smul_zero]

/-- The quotient presentation of `B_s` to Dihedral's, additively. -/
noncomputable def fromQuot₁Add (s : B) : P.BottSamelson cs [s] →+ P.bottSamelson cs [s] :=
  QuotientAddGroup.lift (P.bottSamelsonIdeal cs [s]).toAddSubgroup
    { toFun := fun t ↦ ψ₂ k h t • e₁ P cs s
      map_zero' := by rw [map_zero]; exact zero_smul (𝓡 ⊗[k] 𝓡) (e₁ P cs s)
      map_add' := fun a b ↦ by rw [map_add, add_smul] }
    (fun _ ht ↦ ψ₂_smul_e₁_of_mem P cs s ht)

theorem fromQuot₁Add_mk (s : B) (t : PiTensorProduct k fun _ : Fin 2 ↦ 𝓡) :
    fromQuot₁Add P cs s (Ideal.Quotient.mk _ t) = ψ₂ k h t • e₁ P cs s := rfl

/-- The quotient presentation of `B_s` to Dihedral's, `f ⊗ g ↦ f ⊗ g`. -/
noncomputable def fromQuot₁ (s : B) : ModuleCat.of (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs [s]) ⟶ P.bottSamelson cs [s] :=
  ConcreteCategory.ofHom
    { toFun := fromQuot₁Add P cs s
      map_add' := (fromQuot₁Add P cs s).map_add
      map_smul' := fun r q ↦ by
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective (show P.BottSamelson cs [s] from q)
        change fromQuot₁Add P cs s (Ideal.Quotient.mk _ (pm [s] r * t)) =
          r • fromQuot₁Add P cs s (Ideal.Quotient.mk _ t)
        rw [fromQuot₁Add_mk, fromQuot₁Add_mk, map_mul, ψ₂_pm, mul_smul] }

/-- The quotient presentation of `B_s` is isomorphic to Dihedral's `B_s`. -/
noncomputable def iso₁ (s : B) : ModuleCat.of (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs [s]) ≅ P.bottSamelson cs [s] where
  hom := fromQuot₁ P cs s
  inv := toQuot₁ P cs s
  hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun q ↦ by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective (show P.BottSamelson cs [s] from q)
    change (toQuot₁ P cs s).hom (ψ₂ k h t • e₁ P cs s) = Ideal.Quotient.mk _ t
    rw [map_smul, toQuot₁_e₁]
    exact (smul_eq_act_mul P cs [s] _ 1).trans (by rw [mul_one, act_eq_mk_pm, pm_ψ₂]))
  inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
    obtain ⟨a, rfl⟩ := exists_eq_smul_e₁ P cs s x
    change (fromQuot₁ P cs s).hom ((toQuot₁ P cs s).hom (a • e₁ P cs s)) = a • e₁ P cs s
    rw [map_smul, map_smul, toQuot₁_e₁]
    change a • fromQuot₁Add P cs s (Ideal.Quotient.mk _ 1) = a • e₁ P cs s
    rw [fromQuot₁Add_mk, map_one, one_smul])

/-- `s(α_s) = -α_s` on `R`. -/
theorem polyAction_simple_ι_root (s : B) :
    P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ (P.root s)) =
      -SymmetricAlgebra.ι k _ (P.root s) := by
  have e : P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ (P.root s)) =
      SymmetricAlgebra.ι k _ (P.root s - P.root s (P.coroot s) • P.root s) := by
    simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
      CoxeterSystem.inv_simple, representation_simple]
    congr 1
    ext v
    simp only [LinearMap.dualMap_apply, Module.preReflection_apply, map_sub, map_smul,
      smul_eq_mul, LinearMap.sub_apply, LinearMap.smul_apply, mul_comm]
  rw [e, P.root_coroot, two_smul, sub_add_cancel_left, map_neg]

/-- The merge off the invariants: `merge(1 ⊗ α_s ⊗ 1) = 2 ⊗ 1`.
Catalogue: rt-def-trivalent-vertex-generators. -/
theorem merge_single_root (s : B) (V : P.TrivalentVertices cs s) :
    V.merge (P.bottSamelsonSingle cs [s, s] 1 (SymmetricAlgebra.ι k _ (P.root s))) =
      P.bottSamelsonSingle cs [s] 0 2 :=
  V.merge_single _ 2 (by rw [polyAction_simple_ι_root, sub_neg_eq_add, mul_two])

section Pair

set_option maxSynthPendingDepth 3

set_option maxSynthPendingDepth 3 in
/-- `m ↦ 1 ⊗ m`, Dihedral's `B_s → B_sB_s`, `R^s ⊗ R`-linear. -/
noncomputable def jHom (s : B) :
    (ModuleCat.restrictScalars (R := P.invariantSubalgebra cs s ⊗[k] 𝓡) (S := 𝓡 ⊗[k] 𝓡)
      φ[s]).obj (P.bottSamelson cs [s]) ⟶
    (ModuleCat.restrictScalars (R := P.invariantSubalgebra cs s ⊗[k] 𝓡) (S := 𝓡 ⊗[k] 𝓡)
      φ[s]).obj (P.bottSamelson cs [s, s]) :=
  (ModuleCat.extendRestrictScalarsAdj (R := P.invariantSubalgebra cs s ⊗[k] 𝓡)
    (S := 𝓡 ⊗[k] 𝓡) φ[s]).unit.app _

/-- `m ↦ 1 ⊗ m`, additively. -/
noncomputable def j (s : B) : P.bottSamelson cs [s] →+ P.bottSamelson cs [s, s] :=
  (jHom P cs s).hom.toAddMonoidHom

set_option maxSynthPendingDepth 3 in
theorem j_smul (s : B) (c : P.invariantSubalgebra cs s ⊗[k] 𝓡) (m : P.bottSamelson cs [s]) :
    j P cs s (φ[s] c • m) = φ[s] c • j P cs s m :=
  (jHom P cs s).hom.map_smul c m

theorem j_one_tmul_smul (s : B) (g : 𝓡) (m : P.bottSamelson cs [s]) :
    j P cs s (((1 : 𝓡) ⊗ₜ[k] g) • m) = ((1 : 𝓡) ⊗ₜ[k] g) • j P cs s m := by
  have hφ : φ[s] ((1 : P.invariantSubalgebra cs s) ⊗ₜ[k] g) = (1 : 𝓡) ⊗ₜ[k] g := by simp
  rw [← hφ, j_smul]

theorem j_invariant_smul (s : B) (f : 𝓡) (hf : f ∈ P.invariantSubalgebra cs s)
    (m : P.bottSamelson cs [s]) :
    j P cs s ((f ⊗ₜ[k] (1 : 𝓡)) • m) = (f ⊗ₜ[k] (1 : 𝓡)) • j P cs s m := by
  have hφ : φ[s] (⟨f, hf⟩ ⊗ₜ[k] (1 : 𝓡)) = f ⊗ₜ[k] (1 : 𝓡) := by simp
  rw [← hφ, j_smul]

set_option maxSynthPendingDepth 3 in
set_option backward.isDefEq.respectTransparency false in
theorem j_e₁ (s : B) :
    j P cs s (e₁ P cs s) = ((1 : 𝓡 ⊗[k] 𝓡) ⊗ₜ[_, φ[s]] e₁ P cs s : P.bottSamelson cs [s, s]) := rfl

/-- `f ⊗ g ↦ 1 ⊗ f ⊗ g`, `R^{⊗ 2} → R^{⊗ 3}`. -/
noncomputable def shiftT :
    (PiTensorProduct k fun _ : Fin 2 ↦ 𝓡) →ₐ[k] PiTensorProduct k fun _ : Fin 3 ↦ 𝓡 :=
  evalTensorTo (A := PiTensorProduct k fun _ : Fin 3 ↦ 𝓡) 1
    ![PiTensorProduct.singleAlgHom (A := fun _ ↦ 𝓡) 1,
      PiTensorProduct.singleAlgHom (A := fun _ ↦ 𝓡) 2]

/-- `f ⊗ g ↦ 1 ⊗ f ⊗ g`, `B_s → B_sB_s` (quotient presentations), a ring map. -/
noncomputable def σ (s : B) : P.BottSamelson cs [s] →+* P.BottSamelson cs [s, s] :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk (P.bottSamelsonIdeal cs [s, s])).comp
      (shiftT (k := k) (h := h)).toRingHom) fun a ha ↦ RingHom.mem_ker.mp
    ((Ideal.span_le (I := RingHom.ker ((Ideal.Quotient.mk (P.bottSamelsonIdeal cs [s, s])).comp
      (shiftT (k := k) (h := h)).toRingHom))).mpr (by
      rintro _ ⟨i, f, hf, rfl⟩
      have hf' : f ∈ P.invariantSubalgebra cs s := by simpa using hf
      fin_cases i
      rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, shiftT, evalTensorTo_single]
      exact Ideal.subset_span ⟨1, f, hf', rfl⟩) ha)

theorem σ_single_zero (s : B) (f : 𝓡) :
    σ P cs s (P.bottSamelsonSingle cs [s] 0 f) = P.bottSamelsonSingle cs [s, s] 1 f :=
  congrArg (Ideal.Quotient.mk _) (evalTensorTo_single _ _ 0 f)

theorem σ_single_one (s : B) (f : 𝓡) :
    σ P cs s (P.bottSamelsonSingle cs [s] 1 f) = P.bottSamelsonSingle cs [s, s] 2 f :=
  congrArg (Ideal.Quotient.mk _) (evalTensorTo_single _ _ 1 f)

theorem σ_act (s : B) (c : P.invariantSubalgebra cs s ⊗[k] 𝓡) :
    σ P cs s (act P cs [s] (φ[s] c)) = act P cs [s, s] (φ[s] c) := by
  induction c using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | tmul r g =>
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul,
      Subalgebra.coe_val, AlgHom.id_apply, act_tmul]
    rw [map_mul, σ_single_zero]
    erw [σ_single_one]
    rw [← singleHom_apply, ← singleHom_apply P cs [s, s] 0,
      show singleHom P cs [s, s] 1 r = singleHom P cs [s, s] 0 r from
        (single_eq_of_mem P cs [s, s] 0 r r.2).symm]
    rfl
  | add c c' hc hc' => rw [map_add, map_add, map_add, map_add, hc, hc']

set_option backward.isDefEq.respectTransparency false in
/-- `m ↦ 1 ⊗ m`, Dihedral's `B_s` into `B_sB_s` (quotient presentation), `R^s ⊗ R`-linear. -/
noncomputable def toQuot₂Aux (s : B) :
    (ModuleCat.restrictScalars (R := P.invariantSubalgebra cs s ⊗[k] 𝓡) (S := 𝓡 ⊗[k] 𝓡)
      φ[s]).obj (P.bottSamelson cs [s]) ⟶
    (ModuleCat.restrictScalars (R := P.invariantSubalgebra cs s ⊗[k] 𝓡) (S := 𝓡 ⊗[k] 𝓡)
      φ[s]).obj (ModuleCat.of (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs [s, s])) :=
  ConcreteCategory.ofHom
    { toFun := fun m ↦ (σ P cs s ((toQuot₁ P cs s).hom m) : P.BottSamelson cs [s, s])
      map_add' := fun m m' ↦ (congrArg (σ P cs s) ((toQuot₁ P cs s).hom.map_add m m')).trans
        ((σ P cs s).map_add _ _)
      map_smul' := fun c m ↦ (congrArg (σ P cs s)
        ((toQuot₁ P cs s).hom.map_smul (φ[s] c) m)).trans (by
          rw [smul_eq_act_mul, map_mul, σ_act]
          rfl) }

set_option maxSynthPendingDepth 3 in
/-- Dihedral's `B_sB_s` to the quotient presentation. -/
noncomputable def toQuot₂ (s : B) :
    P.bottSamelson cs [s, s] ⟶ ModuleCat.of (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs [s, s]) :=
  ((ModuleCat.extendRestrictScalarsAdj (R := P.invariantSubalgebra cs s ⊗[k] 𝓡)
    (S := 𝓡 ⊗[k] 𝓡) φ[s]).homEquiv _ _).symm (toQuot₂Aux P cs s)

set_option maxSynthPendingDepth 3 in
set_option backward.isDefEq.respectTransparency false in
theorem toQuot₂_j (s : B) (m : P.bottSamelson cs [s]) :
    (toQuot₂ P cs s).hom (j P cs s m) = σ P cs s ((toQuot₁ P cs s).hom m) :=
  congrArg (fun g ↦ g.hom m)
    (((ModuleCat.extendRestrictScalarsAdj (R := P.invariantSubalgebra cs s ⊗[k] 𝓡)
      (S := 𝓡 ⊗[k] 𝓡) φ[s]).homEquiv _ _).apply_symm_apply (toQuot₂Aux P cs s))

theorem toQuot₂_j_smul_e₁ (s : B) (f g : 𝓡) :
    (toQuot₂ P cs s).hom (j P cs s ((f ⊗ₜ[k] g) • e₁ P cs s)) =
      P.bottSamelsonSingle cs [s, s] 1 f * P.bottSamelsonSingle cs [s, s] 2 g := by
  rw [toQuot₂_j, map_smul, toQuot₁_e₁]
  change σ P cs s (act P cs [s] (f ⊗ₜ[k] g) * 1) = _
  rw [mul_one, act_tmul, map_mul, σ_single_zero]
  erw [σ_single_one]

/-- `R ⊗ (R ⊗ R)`. -/
local notation "𝓐" => SymmetricAlgebra k (Dual k h) ⊗[k]
  (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h))

omit [Module.Free k h] [Module.Finite k h] in
/-- `R^{⊗ 3} → R ⊗ (R ⊗ R)`. -/
noncomputable def ψ₃ (k h : Type*) [CommRing k] [AddCommGroup h] [Module k h] :
    (PiTensorProduct k fun _ : Fin 3 ↦ SymmetricAlgebra k (Dual k h)) →ₐ[k]
      SymmetricAlgebra k (Dual k h) ⊗[k]
        (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) :=
  evalTensorTo (k := k) (h := h) (A := SymmetricAlgebra k (Dual k h) ⊗[k]
    (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h))) 2
    ![Algebra.TensorProduct.includeLeft,
    Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft,
    Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight]

omit [Module.Free k h] [Module.Finite k h] in
theorem A_zero_mul (x : 𝓐) : 0 * x = 0 := zero_mul x
omit [Module.Free k h] [Module.Finite k h] in
theorem A_mul_zero (x : 𝓐) : x * 0 = 0 := mul_zero x
omit [Module.Free k h] [Module.Finite k h] in
theorem A_add_mul (x y z : 𝓐) : (x + y) * z = x * z + y * z := add_mul x y z
omit [Module.Free k h] [Module.Finite k h] in
theorem A_mul_add (x y z : 𝓐) : x * (y + z) = x * y + x * z := mul_add x y z
omit [Module.Free k h] [Module.Finite k h] in
theorem A_mul_sub (x y z : 𝓐) : x * (y - z) = x * y - x * z := mul_sub x y z
omit [Module.Free k h] [Module.Finite k h] in
theorem A_tmul_mul_tmul (a b : 𝓡) (y z : 𝓡 ⊗[k] 𝓡) :
    (a ⊗ₜ[k] y : 𝓐) * (b ⊗ₜ[k] z) = (a * b) ⊗ₜ[k] (y * z) :=
  Algebra.TensorProduct.tmul_mul_tmul a b y z

omit [Module.Free k h] [Module.Finite k h] in
theorem ψ₃_triple (a b c : 𝓡) :
    ψ₃ k h (PiTensorProduct.singleAlgHom (A := fun _ ↦ 𝓡) 0 a *
      PiTensorProduct.singleAlgHom (A := fun _ ↦ 𝓡) 1 b *
        PiTensorProduct.singleAlgHom (A := fun _ ↦ 𝓡) 2 c) = a ⊗ₜ[k] (b ⊗ₜ[k] c) := by
  rw [map_mul, map_mul, ψ₃, evalTensorTo_single, evalTensorTo_single, evalTensorTo_single]
  show (a ⊗ₜ[k] ((1 : 𝓡) ⊗ₜ[k] (1 : 𝓡)) : 𝓐) * ((1 : 𝓡) ⊗ₜ[k] (b ⊗ₜ[k] (1 : 𝓡))) *
    ((1 : 𝓡) ⊗ₜ[k] ((1 : 𝓡) ⊗ₜ[k] c)) = _
  rw [A_tmul_mul_tmul, A_tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul]
  simp only [mul_one, one_mul]
/-- `a ⊗ y ↦ (a ⊗ 1) · (1 ⊗ (y · (1 ⊗ 1)))`, `R ⊗ (R ⊗ R) → B_sB_s`, additively. -/
noncomputable def L₂ (s : B) : 𝓐 →+ P.bottSamelson cs [s, s] :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun a : 𝓡 ↦ AddMonoidHom.mk'
      (fun y : 𝓡 ⊗[k] 𝓡 ↦ (a ⊗ₜ[k] (1 : 𝓡)) • j P cs s (y • e₁ P cs s))
      (fun y y' ↦ by rw [add_smul, map_add, smul_add]))
      (fun a a' ↦ by ext y; simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply,
        TensorProduct.add_tmul, add_smul]))
    (fun r a y ↦ by
      simp only [AddMonoidHom.mk'_apply]
      have hr : algebraMap k (𝓡 ⊗[k] 𝓡) r =
          φ[s] (algebraMap k (P.invariantSubalgebra cs s ⊗[k] 𝓡) r) :=
        ((Algebra.TensorProduct.map (P.invariantSubalgebra cs s).val
          (AlgHom.id k 𝓡)).commutes r).symm
      rw [show (r • a) ⊗ₜ[k] (1 : 𝓡) = algebraMap k (𝓡 ⊗[k] 𝓡) r * (a ⊗ₜ[k] (1 : 𝓡)) by
          rw [← Algebra.smul_def, TensorProduct.smul_tmul'],
        show r • y = algebraMap k (𝓡 ⊗[k] 𝓡) r * y from Algebra.smul_def r y, mul_smul, mul_smul,
        hr, j_smul]
      exact smul_comm _ _ _)

theorem L₂_tmul (s : B) (a : 𝓡) (y : 𝓡 ⊗[k] 𝓡) :
    L₂ P cs s (a ⊗ₜ[k] y) = (a ⊗ₜ[k] (1 : 𝓡)) • j P cs s (y • e₁ P cs s) := rfl

theorem L₂_mul_G₀ (s : B) (f : 𝓡) (hf : f ∈ P.invariantSubalgebra cs s) (x : 𝓐) :
    L₂ P cs s (x * (f ⊗ₜ[k] ((1 : 𝓡) ⊗ₜ[k] (1 : 𝓡)) - (1 : 𝓡) ⊗ₜ[k] (f ⊗ₜ[k] (1 : 𝓡)))) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rw [A_zero_mul, map_zero]
  | tmul a z =>
    rw [A_mul_sub, map_sub, A_tmul_mul_tmul, A_tmul_mul_tmul, L₂_tmul, L₂_tmul,
      ← Algebra.TensorProduct.one_def, mul_one, mul_one, sub_eq_zero, mul_comm z, mul_smul,
      j_invariant_smul P cs s f hf, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  | add x y hx hy => rw [A_add_mul, map_add, hx, hy, add_zero]

theorem L₂_mul_G₁ (s : B) (f : 𝓡) (hf : f ∈ P.invariantSubalgebra cs s) (x : 𝓐) :
    L₂ P cs s (x * ((1 : 𝓡) ⊗ₜ[k] (f ⊗ₜ[k] (1 : 𝓡)) - (1 : 𝓡) ⊗ₜ[k] ((1 : 𝓡) ⊗ₜ[k] f))) = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rw [A_zero_mul, map_zero]
  | tmul a z =>
    rw [A_mul_sub, map_sub, A_tmul_mul_tmul, A_tmul_mul_tmul, mul_one, L₂_tmul, L₂_tmul,
      sub_eq_zero, mul_smul, mul_smul, invariant_smul_e₁ P cs s f hf]
  | add x y hx hy => rw [A_add_mul, map_add, hx, hy, add_zero]

theorem L₂_ψ₃_mul_of_mem (s : B) {t : PiTensorProduct k fun _ : Fin 3 ↦ 𝓡}
    (ht : t ∈ P.bottSamelsonIdeal cs [s, s]) (x : PiTensorProduct k fun _ : Fin 3 ↦ 𝓡) :
    L₂ P cs s (ψ₃ k h (x * t)) = 0 := by
  induction ht using Submodule.span_induction generalizing x with
  | mem t ht =>
    obtain ⟨i, f, hf, rfl⟩ := ht
    have hf' : f ∈ P.invariantSubalgebra cs s := by fin_cases i <;> simpa using hf
    rw [map_mul]
    fin_cases i
    · simp only [ψ₃, map_sub, evalTensorTo_single]
      exact L₂_mul_G₀ P cs s f hf' _
    · simp only [ψ₃, map_sub, evalTensorTo_single]
      exact L₂_mul_G₁ P cs s f hf' _
  | zero => rw [mul_zero, map_zero, map_zero]
  | add a b _ _ ha hb => rw [mul_add, map_add, map_add, ha, hb, add_zero]
  | smul a b _ hb => rw [smul_eq_mul, ← mul_assoc]; exact hb _

/-- The quotient presentation of `B_sB_s` to Dihedral's, additively. -/
noncomputable def fromQuot₂Add (s : B) : P.BottSamelson cs [s, s] →+ P.bottSamelson cs [s, s] :=
  QuotientAddGroup.lift (P.bottSamelsonIdeal cs [s, s]).toAddSubgroup
    ((L₂ P cs s).comp (ψ₃ k h).toRingHom.toAddMonoidHom)
    (fun t ht ↦ by
      have := L₂_ψ₃_mul_of_mem P cs s ht 1
      rwa [one_mul] at this)

theorem fromQuot₂Add_mk (s : B) (t : PiTensorProduct k fun _ : Fin 3 ↦ 𝓡) :
    fromQuot₂Add P cs s (Ideal.Quotient.mk _ t) = L₂ P cs s (ψ₃ k h t) := rfl

omit [Module.Free k h] [Module.Finite k h] in
theorem B_tmul_mul_tmul (a b c d : 𝓡) :
    (a ⊗ₜ[k] b : 𝓡 ⊗[k] 𝓡) * (c ⊗ₜ[k] d) = (a * c) ⊗ₜ[k] (b * d) :=
  Algebra.TensorProduct.tmul_mul_tmul a c b d

/-- The `tmul a z` case of `L₂_left`, with the nested products ascribed. -/
theorem L₂_tmul_mul_tmul (s : B) (f g a : 𝓡) (z : 𝓡 ⊗[k] 𝓡) :
    L₂ P cs s ((f ⊗ₜ[k] ((1 : 𝓡) ⊗ₜ[k] g) : 𝓐) * (a ⊗ₜ[k] z)) =
      (f ⊗ₜ[k] g : 𝓡 ⊗[k] 𝓡) • L₂ P cs s (a ⊗ₜ[k] z) := by
  rw [A_tmul_mul_tmul, L₂_tmul, L₂_tmul, mul_smul, j_one_tmul_smul, ← mul_smul, smul_smul,
    B_tmul_mul_tmul, B_tmul_mul_tmul, mul_one, one_mul, mul_one]

theorem L₂_left (s : B) (r : 𝓡 ⊗[k] 𝓡) (x : 𝓐) :
    L₂ P cs s (ψ₃ k h (pm [s, s] r) * x) = r • L₂ P cs s x := by
  induction r using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, A_zero_mul, map_zero, zero_smul]
  | add r r' hr hr' => rw [map_add, map_add, A_add_mul, map_add, hr, hr', add_smul]
  | tmul f g =>
    have e : ψ₃ k h (pm [s, s] (f ⊗ₜ[k] g)) = f ⊗ₜ[k] ((1 : 𝓡) ⊗ₜ[k] g) := by
      rw [pm, Algebra.TensorProduct.productMap_apply_tmul, map_mul, ψ₃, evalTensorTo_single,
        evalTensorTo_single]
      show (f ⊗ₜ[k] ((1 : 𝓡) ⊗ₜ[k] (1 : 𝓡)) : 𝓐) * ((1 : 𝓡) ⊗ₜ[k] ((1 : 𝓡) ⊗ₜ[k] g)) = _
      rw [A_tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      simp only [mul_one, one_mul]
    rw [e]
    induction x using TensorProduct.induction_on with
    | zero => rw [A_mul_zero, map_zero, smul_zero]
    | add x y hx hy => rw [A_mul_add, map_add, hx, hy, map_add, smul_add]
    | tmul a z => exact L₂_tmul_mul_tmul P cs s f g a z

/-- The quotient presentation of `B_sB_s` to Dihedral's, `f ⊗ g ⊗ h ↦ f ⊗ g ⊗ h`. -/
noncomputable def fromQuot₂ (s : B) :
    ModuleCat.of (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs [s, s]) ⟶ P.bottSamelson cs [s, s] :=
  ConcreteCategory.ofHom
    { toFun := fromQuot₂Add P cs s
      map_add' := (fromQuot₂Add P cs s).map_add
      map_smul' := fun r q ↦ by
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective (show P.BottSamelson cs [s, s] from q)
        change fromQuot₂Add P cs s (Ideal.Quotient.mk _ (pm [s, s] r * t)) =
          r • fromQuot₂Add P cs s (Ideal.Quotient.mk _ t)
        rw [fromQuot₂Add_mk, fromQuot₂Add_mk, map_mul, L₂_left] }

theorem fromQuot₂_triple (s : B) (a b c : 𝓡) :
    (fromQuot₂ P cs s).hom (P.bottSamelsonSingle cs [s, s] 0 a *
      P.bottSamelsonSingle cs [s, s] 1 b * P.bottSamelsonSingle cs [s, s] 2 c) =
      (a ⊗ₜ[k] (1 : 𝓡)) • j P cs s ((b ⊗ₜ[k] c) • e₁ P cs s) := by
  change fromQuot₂Add P cs s (Ideal.Quotient.mk _ (PiTensorProduct.singleAlgHom 0 a *
    PiTensorProduct.singleAlgHom 1 b * PiTensorProduct.singleAlgHom 2 c)) = _
  rw [fromQuot₂Add_mk, ψ₃_triple, L₂_tmul]

theorem toQuot₂_fromQuot₂_triple (s : B) (a b c : 𝓡) :
    (toQuot₂ P cs s).hom ((fromQuot₂ P cs s).hom (P.bottSamelsonSingle cs [s, s] 0 a *
      P.bottSamelsonSingle cs [s, s] 1 b * P.bottSamelsonSingle cs [s, s] 2 c)) =
      P.bottSamelsonSingle cs [s, s] 0 a * P.bottSamelsonSingle cs [s, s] 1 b *
        P.bottSamelsonSingle cs [s, s] 2 c := by
  rw [fromQuot₂_triple, map_smul, toQuot₂_j_smul_e₁]
  change act P cs [s, s] (a ⊗ₜ[k] 1) * (P.bottSamelsonSingle cs [s, s] 1 b *
    P.bottSamelsonSingle cs [s, s] 2 c) = _
  rw [act_tmul, ← singleHom_apply P cs [s, s] (Fin.last _) 1, map_one, mul_one, mul_assoc]

theorem fromQuot₂_toQuot₂_j_smul (s : B) (a : 𝓡 ⊗[k] 𝓡) :
    (fromQuot₂ P cs s).hom ((toQuot₂ P cs s).hom (j P cs s (a • e₁ P cs s))) =
      j P cs s (a • e₁ P cs s) := by
  induction a using TensorProduct.induction_on with
  | zero => rw [zero_smul, map_zero, map_zero, map_zero]
  | add a a' ha ha' => rw [add_smul, map_add, map_add, map_add, ha, ha']
  | tmul f g =>
    rw [toQuot₂_j_smul_e₁,
      show P.bottSamelsonSingle cs [s, s] 1 f * P.bottSamelsonSingle cs [s, s] 2 g =
        P.bottSamelsonSingle cs [s, s] 0 1 * P.bottSamelsonSingle cs [s, s] 1 f *
          P.bottSamelsonSingle cs [s, s] 2 g by
        rw [← singleHom_apply P cs [s, s] 0 1, map_one, one_mul],
      fromQuot₂_triple, ← Algebra.TensorProduct.one_def, one_smul]

set_option maxSynthPendingDepth 3 in
set_option backward.isDefEq.respectTransparency false in
theorem tmul_eq_smul_j (s : B) (y : 𝓡 ⊗[k] 𝓡) (m : P.bottSamelson cs [s]) :
    (y ⊗ₜ[_, φ[s]] m : P.bottSamelson cs [s, s]) = y • j P cs s m :=
  (congrArg (fun z : 𝓡 ⊗[k] 𝓡 ↦ (z ⊗ₜ[_, φ[s]] m : P.bottSamelson cs [s, s])) (mul_one y)).symm

omit [Module.Free k h] [Module.Finite k h] in
theorem tprod_eq_triple (b : Fin 3 → 𝓡) :
    PiTensorProduct.tprod k b = PiTensorProduct.singleAlgHom (A := fun _ ↦ 𝓡) 0 (b 0) *
      PiTensorProduct.singleAlgHom (A := fun _ ↦ 𝓡) 1 (b 1) *
        PiTensorProduct.singleAlgHom (A := fun _ ↦ 𝓡) 2 (b 2) := by
  simp only [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
  congr 1
  funext i
  fin_cases i <;> simp

set_option maxSynthPendingDepth 3 in
set_option backward.isDefEq.respectTransparency false in
theorem toQuot₂_fromQuot₂ (s : B) : toQuot₂ P cs s ≫ fromQuot₂ P cs s = 𝟙 _ := by
  apply ((ModuleCat.extendRestrictScalarsAdj (R := P.invariantSubalgebra cs s ⊗[k] 𝓡)
    (S := 𝓡 ⊗[k] 𝓡) φ[s]).homEquiv _ _).injective
  refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
  change (fromQuot₂ P cs s).hom ((toQuot₂ P cs s).hom (j P cs s m)) = j P cs s m
  obtain ⟨a, rfl⟩ := exists_eq_smul_e₁ P cs s m
  exact fromQuot₂_toQuot₂_j_smul P cs s a

/-- The quotient presentation of `B_sB_s` is isomorphic to Dihedral's `B_sB_s`. -/
noncomputable def iso₂ (s : B) :
    ModuleCat.of (SymmetricAlgebra k (Dual k h) ⊗[k] SymmetricAlgebra k (Dual k h)) (P.BottSamelson cs [s, s]) ≅ P.bottSamelson cs [s, s] where
  hom := fromQuot₂ P cs s
  inv := toQuot₂ P cs s
  hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun q ↦ by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective (show P.BottSamelson cs [s, s] from q)
    change (toQuot₂ P cs s).hom ((fromQuot₂ P cs s).hom (Ideal.Quotient.mk _ t)) =
      Ideal.Quotient.mk _ t
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r b =>
      have e : r • PiTensorProduct.tprod k b =
          PiTensorProduct.tprod k (Function.update b 0 (r • b 0)) := by
        rw [MultilinearMap.map_update_smul, Function.update_eq_self]
      rw [e, tprod_eq_triple, map_mul, map_mul]
      exact toQuot₂_fromQuot₂_triple P cs s _ _ _
    | add x y hx hy =>
      rw [map_add]
      erw [map_add, map_add, hx, hy]
      rfl)
  inv_hom_id := toQuot₂_fromQuot₂ P cs s

/-- `1 ⊗ 1 ⊗ 1 ↦ 1 ⊗ (1 ⊗ 1)`. -/
theorem fromQuot₂_one (s : B) :
    (fromQuot₂ P cs s).hom (1 : P.BottSamelson cs [s, s]) = j P cs s (e₁ P cs s) := by
  have h1 := fromQuot₂_triple P cs s 1 1 1
  rw [← singleHom_apply, ← singleHom_apply, ← singleHom_apply, map_one, map_one, map_one,
    one_mul, one_mul, ← Algebra.TensorProduct.one_def, one_smul, one_smul] at h1
  exact h1

set_option maxSynthPendingDepth 3 in
set_option backward.isDefEq.respectTransparency false in
/-- `bottSamelsonSplit (1 ⊗ 1) = 1 ⊗ (1 ⊗ 1)`. -/
theorem bottSamelsonSplit_e₁ (s : B) :
    (P.bottSamelsonSplit cs s).hom (e₁ P cs s) = j P cs s (e₁ P cs s) := rfl

/-- Sanity (agreement of the split vertex with the library's): for every
`V : TrivalentVertices s`, `V.split` transported along `iso₁ : B_s ≅ B_s` and
`iso₂ : B_sB_s ≅ B_sB_s` is `Realization.bottSamelsonSplit s` (`f ⊗ g ↦ f ⊗ 1 ⊗ g` on Dihedral's
`B_w`); so both vertices are maps of Bott–Samelson bimodules. Fails if `split_one` is
dropped or moved (`split 1 = 0`, or `1 ↦ α_s ⊗ 1 ⊗ 1`).
Catalogue: rt-def-trivalent-vertex-generators. -/
theorem split_eq_bottSamelsonSplit (s : B) (V : P.TrivalentVertices cs s) :
    (iso₁ P cs s).inv ≫ ModuleCat.ofHom V.split ≫ (iso₂ P cs s).hom =
      P.bottSamelsonSplit cs s := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  obtain ⟨a, rfl⟩ := exists_eq_smul_e₁ P cs s x
  rw [map_smul, map_smul]
  congr 1
  change (fromQuot₂ P cs s).hom (V.split ((toQuot₁ P cs s).hom (e₁ P cs s))) = _
  rw [toQuot₁_e₁, V.split_one, fromQuot₂_one, bottSamelsonSplit_e₁]

end Pair

section RankOne

/-! The bimodule `B_s = R ⊗_{R^s} R` of the realization of `A₁` on the line `h = ℚ`, where
`R = ℚ[α]` and `s` sends the root `α` to `-α`, so that `R^s = ℚ[α²]`. -/

/-- Sanity (value, `B_s` in type `A₁`): the root is not `s`-invariant, and in `B_s` it acts
differently from the left and from the right: `α ⊗ 1 ≠ 1 ⊗ α`. Fails if the relations of `B_w`
are imposed for all polynomials instead of the invariant ones (then `B_s = R`), and if the
element `1 ⊗ ⋯ ⊗ f ⊗ ⋯ ⊗ 1` has `f` in a fixed tensor factor. -/
theorem rankOne_single_root_ne :
    rankOne.bottSamelsonSingle (CoxeterMatrix.A 1).toCoxeterSystem [0] 0 rankOneRoot ≠
      rankOne.bottSamelsonSingle (CoxeterMatrix.A 1).toCoxeterSystem [0] 1 rankOneRoot := by
  intro heq
  have h := congrArg (twistHom rankOne (CoxeterMatrix.A 1).toCoxeterSystem 0) heq
  rw [twistHom, evalBS_single, evalBS_single] at h
  have h2 := congrArg (pointEval (1 : ℚ)) h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, AlgHom.coe_id, id_eq,
    rankOne_polyAction_simple_root, map_neg, pointEval_rankOneRoot] at h2
  norm_num at h2

/-- Sanity (value, `B_s` in type `A₁`): the square of the root is `s`-invariant, and in `B_s` it
acts in the same way from the left and from the right: `α² ⊗ 1 = 1 ⊗ α²`. Fails if no relation
is imposed on `R ⊗ R`. -/
theorem rankOne_single_root_sq_eq :
    rankOne.bottSamelsonSingle (CoxeterMatrix.A 1).toCoxeterSystem [0] 0
        (rankOneRoot * rankOneRoot) =
      rankOne.bottSamelsonSingle (CoxeterMatrix.A 1).toCoxeterSystem [0] 1
        (rankOneRoot * rankOneRoot) :=
  single_eq_of_mem rankOne _ [0] 0 _ ((AlgHom.mem_equalizer _ _ _).mpr
    (rankOne_polyAction_simple_root_sq _))

/-- In type `A₁`: `B_s` has zero divisors, although `R` and `R ⊗ R` have
none: `(α ⊗ 1 - 1 ⊗ α)(α ⊗ 1 + 1 ⊗ α) = 0` and neither factor is zero. So `B_s` is neither `R`
nor `R ⊗ R`. -/
theorem rankOne_exists_zero_divisor :
    ∃ a b : rankOne.BottSamelson (CoxeterMatrix.A 1).toCoxeterSystem [0],
      a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 := by
  refine ⟨rankOne.bottSamelsonSingle _ [0] 0 rankOneRoot -
      rankOne.bottSamelsonSingle _ [0] 1 rankOneRoot,
    rankOne.bottSamelsonSingle _ [0] 0 rankOneRoot +
      rankOne.bottSamelsonSingle _ [0] 1 rankOneRoot, ?_, ?_, ?_⟩
  · exact sub_ne_zero.mpr rankOne_single_root_ne
  · intro h0
    have h := congrArg (evalBS rankOne (CoxeterMatrix.A 1).toCoxeterSystem [0]
      (fun _ ↦ AlgHom.id ℚ _) (fun _ _ _ ↦ rfl)) h0
    rw [map_add, evalBS_single, evalBS_single, map_zero] at h
    have h2 := congrArg (pointEval (1 : ℚ)) h
    simp only [AlgHom.coe_id, id_eq, map_add, pointEval_rankOneRoot, map_zero] at h2
    norm_num at h2
  · have h := rankOne_single_root_sq_eq
    rw [← singleHom_apply, ← singleHom_apply, map_mul, map_mul, singleHom_apply,
      singleHom_apply] at h
    linear_combination h

/-- Sanity (value, the empty expression): no relation is imposed for the empty expression, so
that `B_∅` is `R` itself. -/
theorem bottSamelsonIdeal_nil : P.bottSamelsonIdeal cs [] = ⊥ :=
  Ideal.span_eq_bot.mpr fun _ ⟨i, _⟩ ↦ i.elim0

end RankOne

end CoxeterMatrix.Realization.HodgeSanity

namespace GradedBimodule.HodgeSanity

open MvPolynomial

/-- The test ring `ℚ[x]`. -/
abbrev A : Type := MvPolynomial Unit ℚ

/-- The grading of `ℚ[x]` by degree. -/
abbrev 𝒜 : ℤ → Submodule ℚ A := weightedHomogeneousSubmodule ℚ fun _ => (1 : ℤ)

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- `a ⊗ op b ↦ ab`. -/
noncomputable def mulHom : A ⊗[ℚ] Aᵐᵒᵖ →ₐ[ℚ] A :=
  Algebra.TensorProduct.lift (AlgHom.id ℚ A)
    ((AlgHom.id ℚ A).comp (AlgEquiv.toOpposite ℚ A).symm.toAlgHom) fun _ _ => Commute.all _ _

/-- `ℚ[x]` as a bimodule over itself. -/
noncomputable def regularBimod : ModuleCat.{0} (A ⊗[ℚ] Aᵐᵒᵖ) :=
  letI := Module.compHom A mulHom.toRingHom
  ModuleCat.of _ A

/-- The action on `ℚ[x]`. -/
theorem regular_smul (x : A ⊗[ℚ] Aᵐᵒᵖ) (m : regularBimod) :
    @id A (x • m) = mulHom x * @id A m := rfl

/-- `mulHom` on pure tensors. -/
theorem mulHom_tmul (a : A) (b : Aᵐᵒᵖ) : mulHom (a ⊗ₜ b) = a * b.unop := by
  rw [mulHom, Algebra.TensorProduct.lift_tmul]; rfl

/-- The degree grading of `ℚ[x]`. -/
noncomputable def degGrading : ℤ → AddSubgroup regularBimod := fun i => (𝒜 i).toAddSubgroup

/-- Membership in the degree grading. -/
theorem mem_degGrading {i : ℤ} {m : regularBimod} : m ∈ degGrading i ↔ @id A m ∈ 𝒜 i := Iff.rfl

/-- `ℚ[x]` as a graded bimodule over itself. -/
noncomputable def regular : GradedBimodule.{0, 0} 𝒜 where
  bimod := regularBimod
  grading := degGrading
  isGrading :=
    { isInternal := DirectSum.Decomposition.isInternal 𝒜
      left_mem := fun {i j r m} hr hm => by
        rw [mem_degGrading, regular_smul, mulHom_tmul]
        rw [mem_degGrading] at hm
        simpa using SetLike.mul_mem_graded hr hm
      right_mem := fun {i j r m} hr hm => by
        rw [mem_degGrading, regular_smul, mulHom_tmul]
        rw [mem_degGrading] at hm
        simpa [mul_comm] using SetLike.mul_mem_graded hm hr }

/-- The element `1` of `ℚ[x]`. -/
noncomputable def oneR : regular.bimod := (1 : A)

/-- Polynomials with zero constant term, a sub-bimodule of `ℚ[x]`. -/
def constZero : Submodule (A ⊗[ℚ] Aᵐᵒᵖ) regularBimod where
  carrier := {p | constantCoeff (@id A p) = 0}
  zero_mem' := map_zero _
  add_mem' {a b} ha hb := show constantCoeff (@id A a + @id A b) = 0 by
    rw [map_add, show constantCoeff (@id A a) = 0 from ha, show constantCoeff (@id A b) = 0 from hb,
      add_zero]
  smul_mem' x p hp := show constantCoeff (mulHom x * @id A p) = 0 by
    rw [map_mul, show constantCoeff (@id A p) = 0 from hp, mul_zero]

/-- Sanity (characterisation): positive-degree polynomials acting on the right die in `B̄`.
Catalogue: rt-def-quotient-bimodule-b-bar-graded-pieces. -/
theorem mk_smul_positive {k R : Type*} [CommRing k] [Ring R] [Algebra k R]
    {𝒜' : ℤ → Submodule k R} [GradedAlgebra 𝒜'] (Bm : GradedBimodule 𝒜') {i : ℤ} (hi : 0 < i)
    {r : R} (hr : r ∈ 𝒜' i) (b : Bm.bimod) :
    (Submodule.Quotient.mk (p := Bm.rightPositive) (((1 : R) ⊗ₜ[k] MulOpposite.op r) • b) :
      Bm.bar) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨i, r, b, hi, hr, rfl⟩)

/-- Sanity (`R R₊ = (x)` for `R = ℚ[x]`): the sub-bimodule `B R₊` of `B = R` consists of
polynomials with zero constant term; fails if `R₊` is taken to include degree `0`.
Catalogue: rt-def-quotient-bimodule-b-bar-graded-pieces. -/
theorem rightPositive_le_constZero : regular.rightPositive ≤ constZero :=
  Submodule.span_le.mpr (by
    rintro _ ⟨i, r, b, hi, hr, rfl⟩
    show constantCoeff (mulHom ((1 : A) ⊗ₜ[ℚ] MulOpposite.op r) * @id A b) = 0
    rw [mulHom_tmul, MulOpposite.unop_op, one_mul, map_mul, constantCoeff_eq]
    have hw : IsWeightedHomogeneous (fun _ : Unit ↦ (1 : ℤ)) r i := hr
    rw [hw.coeff_eq_zero 0 (by simp only [map_zero]; exact hi.ne), zero_mul])

/-- Sanity (`R̄ = R/R₊ = ℚ` for `R = ℚ[x]`): `1 ≠ 0` in `R̄`; fails if `R₊` is taken to
include degree `0` (then `B̄ = 0`).
Catalogue: rt-def-quotient-bimodule-b-bar-graded-pieces. -/
theorem regular_bar_one_ne_zero :
    (Submodule.Quotient.mk (p := regular.rightPositive) oneR : regular.bar) ≠ 0 := by
  intro h0
  rw [Submodule.Quotient.mk_eq_zero] at h0
  have h1 : constantCoeff (1 : A) = 0 := rightPositive_le_constZero h0
  simp at h1

/-- Sanity (graded pieces, `(R̄)₁ = 0` for `R = ℚ[x]`): the class of `1` is not in `(R̄)₁`; fails if
the graded piece ignores the degree (the whole of `B̄`, or `(B̄)₀` for every `i`).
Catalogue: rt-def-quotient-bimodule-b-bar-graded-pieces. -/
theorem one_not_mem_barPiece_one :
    (Submodule.Quotient.mk (p := regular.rightPositive) oneR : regular.bar) ∉
      regular.barPiece 1 := by
  rintro ⟨m, hm, he⟩
  have he' : (Submodule.Quotient.mk m : regular.bar) = Submodule.Quotient.mk oneR := he
  have hc : constantCoeff (@id A m - 1) = 0 :=
    rightPositive_le_constZero ((Submodule.Quotient.eq _).mp he')
  have hw : IsWeightedHomogeneous (fun _ : Unit ↦ (1 : ℤ)) (@id A m) 1 := hm
  rw [map_sub, constantCoeff_eq, hw.coeff_eq_zero 0 (by simp)] at hc
  simp at hc

/-- The class of `1` lies in `(R̄)₀`.
Catalogue: rt-def-quotient-bimodule-b-bar-graded-pieces. -/
theorem one_mem_barPiece_zero :
    (Submodule.Quotient.mk (p := regular.rightPositive) oneR : regular.bar) ∈ regular.barPiece 0 :=
  ⟨oneR, SetLike.one_mem_graded 𝒜, rfl⟩

end GradedBimodule.HodgeSanity

namespace CategoryTheory.PerverseDecomposition.HodgeSanity

/-- A biproduct over an empty index type is zero. -/
theorem isZero_biproduct {C : Type*} [Category C] [HasZeroMorphisms C] {J : Type*} [IsEmpty J]
    (f : J → C) [HasBiproduct f] : IsZero (⨁ f) :=
  (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext _ _ fun j ↦ isEmptyElim j)

variable {C : Type*} [Category C] [Preadditive C] [HasFiniteBiproducts C]
  [HasShift C ℤ] {IsPerverse : ObjectProperty C} {X : C} (D : PerverseDecomposition IsPerverse X)

/-- Sanity (the sign of the filtration): summands `B_x(i)` with `i < -j` are not in
`τ≤j`.
Catalogue: rt-con-perverse-filtration-p-split-soergel-bimodule. -/
theorem truncLE_isZero (j : ℤ) (h : ∀ a, D.shift a < -j) : IsZero (D.truncLE j) :=
  haveI : IsEmpty {a // -j ≤ D.shift a} := ⟨fun a ↦ absurd a.2 (not_le.mpr (h a.1))⟩
  isZero_biproduct _

/-- The sign of the filtration: if every summand `B_x(i)` has `i ≥ -j`, the
inclusion `τ≤j X ⟶ X` is an isomorphism; fails if `τ≤j` keeps the summands with `i ≥ j`.
Catalogue: rt-con-perverse-filtration-p-split-soergel-bimodule. -/
theorem isIso_truncLEι (j : ℤ) (h : ∀ a, -j ≤ D.shift a) : IsIso (D.truncLEι j) := by
  have : IsIso (biproduct.fromSubtype D.summand fun a ↦ -j ≤ D.shift a) :=
    ⟨⟨biproduct.toSubtype _ _, biproduct.fromSubtype_toSubtype _ _, by ext a; simp [h]⟩⟩
  unfold PerverseDecomposition.truncLEι
  exact IsIso.comp_isIso' this inferInstance

/-- Sanity (`τ<j = τ≤(j-1)`): summands of shift `-j` are not in `τ<j`.
Catalogue: rt-con-perverse-truncation-functors-tau-j-tau-j-h-j-p-split-soergel. -/
theorem truncLT_isZero (j : ℤ) (h : ∀ a, D.shift a ≤ -j) : IsZero (D.truncLT j) :=
  haveI : IsEmpty {a // -(j - 1) ≤ D.shift a} := ⟨fun a ↦ by have := h a.1; have := a.2; omega⟩
  isZero_biproduct _

/-- Sanity (`τ≥j = X/τ<j`): if every summand has shift `-j`, `X → τ≥j X` is an iso.
Catalogue: rt-con-perverse-truncation-functors-tau-j-tau-j-h-j-p-split-soergel. -/
theorem isIso_truncGEπ (j : ℤ) (h : ∀ a, D.shift a = -j) : IsIso (D.truncGEπ j) := by
  have hp : ∀ a, D.shift a + j < 1 := fun a ↦ by have := h a; omega
  have : IsIso (biproduct.toSubtype D.summand fun a ↦ ¬ -(j - 1) ≤ D.shift a) :=
    ⟨⟨biproduct.fromSubtype _ _, by ext a; simp [hp], biproduct.fromSubtype_toSubtype _ _⟩⟩
  unfold PerverseDecomposition.truncGEπ
  exact IsIso.comp_isIso' inferInstance this

/-- `H^j = 0` when no summand has shift `-j`.
Catalogue: rt-con-perverse-truncation-functors-tau-j-tau-j-h-j-p-split-soergel. -/
theorem perverseCohomology_isZero (j : ℤ) (h : ∀ a, D.shift a ≠ -j) :
    IsZero (D.perverseCohomology j) :=
  haveI : IsEmpty {a // D.shift a = -j} := ⟨fun a ↦ h a.1 a.2⟩
  Functor.map_isZero _ (isZero_biproduct _)

end CategoryTheory.PerverseDecomposition.HodgeSanity

namespace HomotopyCategory.HodgeSanity

/-- The complex with `ℤ` in every degree and zero differentials. -/
noncomputable def constZ : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ ℤ
  d _ _ := 0

/-- Sanity (non-instance): the unbounded complex `⋯ → ℤ → ℤ → ⋯` is not an object of `K^b`.
Catalogue: rt-def-bounded-complexes-soergel-bimodules-their-homotopy-category. -/
theorem not_bounded_constZ :
    ¬ HomotopyCategory.bounded (ModuleCat.{0} ℤ)
      ((HomotopyCategory.quotient _ _).obj constZ) := by
  intro hK
  obtain ⟨a, b, _, hb⟩ : CochainComplex.bounded (ModuleCat.{0} ℤ) constZ := hK
  have hz := constZ.isZero_of_isStrictlyLE b (b + 1)
  have : Subsingleton ℤ := ModuleCat.subsingleton_of_isZero hz
  exact one_ne_zero (Subsingleton.elim (1 : ℤ) 0)

/-- Sanity (degree convention): an object of `C` sits in cohomological degree `0` of `K^b(C)`,
so degree `1` is zero.
Catalogue: rt-def-bounded-complexes-soergel-bimodules-their-homotopy-category. -/
theorem single₀_isZero_one {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] (X : C) :
    IsZero (Quotient.as ((HomotopyCategory.Bounded.single₀ C).obj X).obj |>.X 1) :=
  HomologicalComplex.isZero_single_obj_X _ _ _ _ (by decide)

/-- Sanity (non-instance of the zero functor): `single₀ ℤ` has `ℤ ≠ 0` in degree `0`; fails for
the zero functor, which `single₀_isZero_one` does not see.
Catalogue: rt-def-bounded-complexes-soergel-bimodules-their-homotopy-category. -/
theorem single₀_X_zero_not_isZero :
    ¬ IsZero (Quotient.as ((HomotopyCategory.Bounded.single₀ (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ ℤ)).obj |>.X 0) := by
  intro hz
  have h0 : IsZero (ModuleCat.of ℤ ℤ) :=
    hz.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)).symm
  have : Subsingleton ℤ := ModuleCat.subsingleton_of_isZero h0
  exact one_ne_zero (Subsingleton.elim (1 : ℤ) 0)

end HomotopyCategory.HodgeSanity

namespace CategoryTheory.PerverseDecomposition.HodgeSanity.Q

/-- Graded `ℚ`-vector spaces, as cochain complexes of `ℚ`-modules, with the shift
`(X⟦n⟧)ᵢ = X_{i+n}` (`B(1)ᵢ = Bᵢ₊₁`). -/
abbrev CQ : Type 1 := CochainComplex (ModuleCat.{0} ℚ) ℤ

instance instHasFiniteBiproductsCQ' : HasFiniteBiproducts CQ :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- `ℚ` in degree `0`. -/
noncomputable abbrev qPt : CQ :=
  (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℚ ℚ)

/-- Perverse objects: those concentrated in degree `0` (for `R = ℚ`, `B̄ = B`). -/
def IsPure : ObjectProperty CQ := fun K ↦ ∀ n, n ≠ 0 → IsZero (K.X n)

theorem qPt_isPure : IsPure qPt := fun _ hn ↦
  HomologicalComplex.isZero_single_obj_X _ _ _ _ hn

theorem isZero_of_X (K : CQ) (h : ∀ n, IsZero (K.X n)) : IsZero K := by
  rw [IsZero.iff_id_eq_zero]
  exact HomologicalComplex.hom_ext _ _ fun n ↦ (h n).eq_of_src _ _

theorem isZero_X_of_biprod {K L : CQ} (n : ℤ) (h : IsZero ((K ⊞ L).X n)) :
    IsZero (K.X n) ∧ IsZero (L.X n) := by
  constructor
  · rw [IsZero.iff_id_eq_zero]
    have : 𝟙 (K.X n) = (biprod.inl (X := K) (Y := L) ≫ biprod.fst).f n := by
      rw [biprod.inl_fst, HomologicalComplex.id_f]
    rw [this, HomologicalComplex.comp_f, h.eq_zero_of_tgt ((biprod.inl : K ⟶ K ⊞ L).f n),
      zero_comp]
  · rw [IsZero.iff_id_eq_zero]
    have : 𝟙 (L.X n) = (biprod.inr (X := K) (Y := L) ≫ biprod.snd).f n := by
      rw [biprod.inr_snd, HomologicalComplex.id_f]
    rw [this, HomologicalComplex.comp_f, h.eq_zero_of_tgt ((biprod.inr : L ⟶ K ⊞ L).f n),
      zero_comp]

/-- `ℚ` in degree `0` is indecomposable. -/
theorem indecomposable_qPt : Indecomposable qPt := by
  have hQ : Indecomposable (ModuleCat.of ℚ ℚ) := indecomposable_of_simple _
  have eQ : ModuleCat.of ℚ ℚ ≅ qPt.X 0 :=
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)).symm
  refine ⟨fun h ↦ ?_, fun Y Z e ↦ ?_⟩
  · have h0 : IsZero (qPt.X 0) := by
      rw [IsZero.iff_id_eq_zero, ← HomologicalComplex.id_f, h.eq_of_src (𝟙 qPt) 0,
        HomologicalComplex.zero_f]
    exact hQ.1 (h0.of_iso eQ)
  have eX : ∀ n, qPt.X n ≅ (Y ⊞ Z).X n := fun n ↦ (HomologicalComplex.eval _ _ n).mapIso e
  have hn : ∀ n, n ≠ 0 → IsZero (Y.X n) ∧ IsZero (Z.X n) := fun n hn ↦
    isZero_X_of_biprod n ((qPt_isPure n hn).of_iso (eX n).symm)
  have eB : (Y ⊞ Z).X 0 ≅ Y.X 0 ⊞ Z.X 0 := (HomologicalComplex.eval _ _ 0).mapBiprod Y Z
  have e0 : ModuleCat.of ℚ ℚ ≅ Y.X 0 ⊞ Z.X 0 := eQ ≪≫ eX 0 ≪≫ eB
  rcases hQ.2 _ _ e0 with h0 | h0
  · left
    exact isZero_of_X Y fun n ↦ if h : n = 0 then h ▸ h0 else (hn n h).1
  · right
    exact isZero_of_X Z fun n ↦ if h : n = 0 then h ▸ h0 else (hn n h).2

/-- The shifts `1, -1`. -/
def qShifts : Fin 2 → ℤ := ![1, -1]

/-- `X = ℚ⟦1⟧ ⊕ ℚ⟦-1⟧`. -/
noncomputable def Xq : CQ := ⨁ fun a : Fin 2 ↦ qPt⟦qShifts a⟧

/-- The decomposition (6.2) `X ≅ ℚ(1) ⊕ ℚ(-1)` of the graded `ℚ`-vector space `X = ℚ⟦1⟧ ⊕ ℚ⟦-1⟧`
into the indecomposable perverse object `ℚ` (degree `0`) shifted by `1` and `-1`: Soergel bimodules
for the trivial Coxeter system with `𝔥 = 0` (`R = ℚ`, `B_e = ℚ`) (Elias–Williamson, *The Hodge
theory of Soergel bimodules*, §6.2). -/
noncomputable def perverseDecompositionQ : PerverseDecomposition IsPure Xq where
  ι := Fin 2
  obj _ := qPt
  shift := qShifts
  indecomposable _ := indecomposable_qPt
  perverse _ := qPt_isPure
  iso := Iso.refl _

/-- Sanity (the outer shift `(j)` in `H^j`): for `X = ℚ⟦1⟧ ⊕ ℚ⟦-1⟧`,
`H^{-1}(X) = (ℚ⟦1⟧)⟦-1⟧ ≅ ℚ` is non-zero in degree `0`; fails if the outer `⟦j⟧` is dropped
(`ℚ⟦1⟧`, zero in degree `0`) or negated (`ℚ⟦2⟧`).
Catalogue: rt-con-perverse-truncation-functors-tau-j-tau-j-h-j-p-split-soergel. -/
theorem perverseCohomology_Q_X_zero :
    ¬ IsZero ((perverseDecompositionQ.perverseCohomology (-1)).X 0) := by
  intro hz
  let F := Subtype.restrict (fun a ↦ perverseDecompositionQ.shift a = -(-1 : ℤ))
    perverseDecompositionQ.summand
  let a₀ : {a // perverseDecompositionQ.shift a = -(-1 : ℤ)} := ⟨(0 : Fin 2), rfl⟩
  have h1 : IsZero ((⨁ F).X (-1)) :=
    hz.of_iso (CochainComplex.shiftFunctorObjXIso (⨁ F) (-1) 0 (-1) (by norm_num)).symm
  have h2 : IsZero ((F a₀).X (-1)) := by
    rw [IsZero.iff_id_eq_zero]
    have e := congrArg (fun g ↦ HomologicalComplex.Hom.f g (-1)) (biproduct.ι_π_self F a₀)
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at e
    rw [← e, h1.eq_of_tgt ((biproduct.ι F a₀).f (-1)) 0, zero_comp]
  have h3 : IsZero (ModuleCat.of ℚ ℚ) :=
    (h2.of_iso (CochainComplex.shiftFunctorObjXIso qPt 1 (-1) 0 (by norm_num)).symm).of_iso
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)).symm
  have : Subsingleton ℚ := ModuleCat.subsingleton_of_isZero h3
  exact one_ne_zero (Subsingleton.elim (1 : ℚ) 0)

end CategoryTheory.PerverseDecomposition.HodgeSanity.Q

namespace HodgeSanity

open ZeroObject

/-- The homotopy category `K(ℚ-Mod)`, a preadditive category with finite biproducts and a shift. -/
abbrev KQ : Type 1 := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)

/-- The decomposition of the zero object with no summands. -/
noncomputable def zeroDecomposition :
    CategoryTheory.PerverseDecomposition (fun _ : KQ ↦ True) (0 : KQ) where
  ι := Empty
  obj := Empty.elim
  shift := Empty.elim
  indecomposable a := a.elim
  perverse a := a.elim
  iso := (isZero_zero KQ).iso (PerverseDecomposition.HodgeSanity.isZero_biproduct _)

end HodgeSanity

namespace CoxeterMatrix.Realization.HodgeSanity.A1

open CoxeterMatrix

/-- The Coxeter system of `A₁`. -/
abbrev cs₁ : CoxeterSystem (CoxeterMatrix.A 1) (CoxeterMatrix.A 1).Group :=
  (CoxeterMatrix.A 1).toCoxeterSystem

theorem preReflection_mul_self {x : ℚ} {f : Dual ℚ ℚ} (hf : f x = 2) :
    preReflection x f * preReflection x f = 1 :=
  LinearMap.ext fun v ↦ involutive_preReflection hf v

/-- The realization `𝔥 = ℚ`, `α_s^∨ = 1`, `α_s = 2 · id` of `A₁`. -/
def realA1 : (CoxeterMatrix.A 1).Realization ℚ ℚ where
  coroot _ := 1
  root _ := 2 • LinearMap.id
  root_coroot _ := by norm_num
  isLiftable i i' := by
    rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
    exact preReflection_mul_self (by norm_num)
  twoColorQuantum_eq_zero s t hst := (hst (Subsingleton.elim s t)).elim

local notation "R₁" => SymmetricAlgebra ℚ (Dual ℚ ℚ)

/-- The simple reflection acting on `R`. -/
noncomputable abbrev ps : R₁ →ₐ[ℚ] R₁ := realA1.polyAction cs₁ (cs₁.simple 0)

theorem ps_ι (φ : Dual ℚ ℚ) :
    ps (SymmetricAlgebra.ι ℚ _ φ) = -SymmetricAlgebra.ι ℚ _ φ := by
  simp only [ps, CoxeterMatrix.Realization.polyAction, SymmetricAlgebra.lift_ι_apply,
    LinearMap.comp_apply, CoxeterSystem.inv_simple, CoxeterMatrix.Realization.representation_simple]
  rw [← map_neg]
  congr 1
  ext
  simp [realA1, Module.preReflection_apply]
  have h2 : φ 2 = 2 * φ 1 := by rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  linarith

theorem ps_ps (f : R₁) : ps (ps f) = f := by
  induction f using SymmetricAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]
  | ι φ => rw [ps_ι, map_neg, ps_ι, neg_neg]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- The expression `s`. -/
abbrev ws : List (Fin 1) := [0]

/-- `R^{⊗ n}`. -/
abbrev Tn (n : ℕ) : Type := PiTensorProduct ℚ fun _ : Fin n ↦ R₁

instance (n : ℕ) : IsScalarTower ℚ (Tn n) (Tn n) :=
  ⟨fun r x y ↦ Algebra.smul_mul_assoc r x y⟩

instance (n : ℕ) : SMulCommClass ℚ (Tn n) (Tn n) :=
  ⟨fun r x y ↦ (Algebra.mul_smul_comm r x y).symm⟩

/-- `1 ⊗ ⋯ ⊗ f ⊗ ⋯ ⊗ 1 ∈ R^{⊗ n}`. -/
abbrev sAH (n : ℕ) (i : Fin n) : R₁ →ₐ[ℚ] Tn n :=
  PiTensorProduct.singleAlgHom (R := ℚ) (A := fun _ : Fin n ↦ R₁) i

/-- `f₀ ⊗ ⋯ ⊗ fₙ ↦ ∏ gᵢ(fᵢ)` into a commutative `ℚ`-algebra. -/
noncomputable def evalT {A : Type} [CommRing A] [Algebra ℚ A] (n : ℕ)
    (g : Fin n → R₁ →ₐ[ℚ] A) : Tn n →ₐ[ℚ] A :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra ℚ (Fin n) A).compLinearMap fun i ↦ (g i).toLinearMap)
    (by simp) (fun x y ↦ by simp [Finset.prod_mul_distrib])

theorem evalT_single {A : Type} [CommRing A] [Algebra ℚ A] (n : ℕ) (g : Fin n → R₁ →ₐ[ℚ] A)
    (i : Fin n) (f : R₁) : evalT n g (sAH n i f) = g i f := by
  show PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℚ (Fin n) A).compLinearMap
    fun i ↦ (g i).toLinearMap) (PiTensorProduct.tprod ℚ (Pi.mulSingle i f)) = g i f
  rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fintype.prod_eq_single i fun j hj ↦ by
      simp [Pi.mulSingle_eq_of_ne hj]]
  simp

/-- The ideal of `B_s` in `R^{⊗ 2}`. -/
abbrev I₁ : Ideal (Tn 2) := realA1.bottSamelsonIdeal cs₁ ws

theorem ps_eq_of_mem {w : List (Fin 1)} {i : Fin w.length} {f : R₁}
    (hf : f ∈ realA1.invariantSubalgebra cs₁ w[i]) : ps f = f := by
  rw [Subsingleton.elim w[i] 0] at hf
  exact (AlgHom.mem_equalizer _ _ _).mp hf

theorem gen_mem₁ (f : R₁) (hf : ps f = f) : sAH 2 0 f - sAH 2 1 f ∈ I₁ :=
  Ideal.subset_span ⟨0, f, (AlgHom.mem_equalizer _ _ _).mpr hf, rfl⟩

/-- `f ⊗ g ↦ g ⊗ f` on `R^{⊗ 2}`. -/
noncomputable def swapT : Tn 2 →ₐ[ℚ] Tn 2 := evalT 2 ![sAH 2 1, sAH 2 0]

theorem swapT_zero (f : R₁) : swapT (sAH 2 0 f) = sAH 2 1 f := evalT_single _ _ 0 f

theorem swapT_one (f : R₁) : swapT (sAH 2 1 f) = sAH 2 0 f := evalT_single _ _ 1 f

theorem swapT_swapT (a : Tn 2) : swapT (swapT a) = a := by
  have : swapT.comp swapT = AlgHom.id ℚ (Tn 2) := by
    refine PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun f ↦ ?_
    fin_cases i
    · exact (congrArg swapT (swapT_zero f)).trans (swapT_one f)
    · exact (congrArg swapT (swapT_one f)).trans (swapT_zero f)
  exact AlgHom.congr_fun this a

theorem I₁_le_comap_swap : I₁ ≤ I₁.comap swapT := by
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨i, f, hf, rfl⟩
  have hf' : ps f = f := ps_eq_of_mem hf
  fin_cases i
  show swapT (sAH 2 0 f - sAH 2 1 f) ∈ I₁
  rw [map_sub, swapT, evalT_single, evalT_single]
  have h := I₁.neg_mem (gen_mem₁ f hf')
  rw [neg_sub] at h
  exact h

/-- `B_s → B_s`, `f ⊗ g ↦ g ⊗ f`, a ring map. -/
noncomputable def swapR : realA1.BottSamelson cs₁ ws →+* realA1.BottSamelson cs₁ ws :=
  Ideal.Quotient.lift I₁ ((Ideal.Quotient.mk I₁).comp swapT.toRingHom)
    (fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (I₁_le_comap_swap ha))

theorem swapR_swapR (m : realA1.BottSamelson cs₁ ws) : swapR (swapR m) = m := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective m
  exact congrArg (Ideal.Quotient.mk I₁) (swapT_swapT a)

/-- `B_s` as an object of `R`-Bim. -/
noncomputable abbrev Bs : ModuleCat.{0} (R₁ ⊗[ℚ] R₁) := ModuleCat.of (R₁ ⊗[ℚ] R₁) (realA1.BottSamelson cs₁ ws)

theorem swapR_act (r : R₁ ⊗[ℚ] R₁) :
    swapR (HodgeSanity.act realA1 cs₁ ws r) =
      HodgeSanity.act realA1 cs₁ ws (Algebra.TensorProduct.comm ℚ R₁ R₁ r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul f g =>
    rw [Algebra.TensorProduct.comm_tmul]
    show Ideal.Quotient.mk I₁ (swapT (sAH 2 0 f * sAH 2 1 g)) =
      Ideal.Quotient.mk I₁ (sAH 2 0 g * sAH 2 1 f)
    rw [map_mul, swapT_zero, swapT_one, mul_comm]
  | add r r' hr hr' => rw [map_add, map_add, map_add, hr, hr', map_add]

theorem act_comm_comm (r : R₁ ⊗[ℚ] R₁) :
    Algebra.TensorProduct.comm ℚ R₁ R₁ (Algebra.TensorProduct.comm ℚ R₁ R₁ r) = r := by
  induction r using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul f g => rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.comm_tmul]
  | add r r' hr hr' => rw [map_add, map_add, hr, hr']

/-- `f ⊗ g ↦ g ⊗ f` as a bimodule map `B_s♯ → B_s`. -/
noncomputable def swapLin : (Bimodule.sharp ℚ R₁).obj Bs →ₗ[R₁ ⊗[ℚ] R₁] Bs where
  toFun m := swapR m
  map_add' m m' := swapR.map_add m m'
  map_smul' r m := by
    show swapR (HodgeSanity.act realA1 cs₁ ws (Algebra.TensorProduct.comm ℚ R₁ R₁ r) *
      (show realA1.BottSamelson cs₁ ws from m)) = HodgeSanity.act realA1 cs₁ ws r * swapR m
    rw [map_mul, swapR_act, act_comm_comm]

/-- `f ⊗ g ↦ g ⊗ f` as a bimodule map `B_s → B_s♯`. -/
noncomputable def swapLinInv : Bs →ₗ[R₁ ⊗[ℚ] R₁] (Bimodule.sharp ℚ R₁).obj Bs where
  toFun m := swapR m
  map_add' m m' := swapR.map_add m m'
  map_smul' r m := by
    show swapR (HodgeSanity.act realA1 cs₁ ws r * (show realA1.BottSamelson cs₁ ws from m)) =
      HodgeSanity.act realA1 cs₁ ws (Algebra.TensorProduct.comm ℚ R₁ R₁ r) * swapR m
    rw [map_mul, swapR_act]

/-- `φ_s : B_s♯ ≅ B_s`, `f ⊗ g ↦ g ⊗ f`. -/
noncomputable def sharpIso : (Bimodule.sharp ℚ R₁).obj Bs ≅ Bs where
  hom := ConcreteCategory.ofHom (C := ModuleCat (R₁ ⊗[ℚ] R₁)) swapLin
  inv := ConcreteCategory.ofHom (C := ModuleCat (R₁ ⊗[ℚ] R₁)) swapLinInv
  hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun m ↦ swapR_swapR m)
  inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun m ↦ swapR_swapR m)

theorem twist_act (w : (CoxeterMatrix.A 1).Group) (hw : realA1.polyAction cs₁ w = ps)
    (r : R₁ ⊗[ℚ] R₁) : HodgeSanity.twistHom realA1 cs₁ 0 (HodgeSanity.act realA1 cs₁ ws r) =
      Algebra.TensorProduct.productMap (AlgHom.id ℚ R₁) (realA1.polyAction cs₁ w) r := by
  induction r using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul f g =>
    rw [Algebra.TensorProduct.productMap_apply_tmul, hw]
    show HodgeSanity.evalTensor 1 ![AlgHom.id ℚ R₁, ps] (sAH 2 0 f * sAH 2 1 g) = _
    rw [map_mul, HodgeSanity.evalTensor_single, HodgeSanity.evalTensor_single]
    rfl
  | add r r' hr hr' => rw [map_add, map_add, map_add, hr, hr']

/-- `B_s → R_w`, `f ⊗ g ↦ f s(g)`, for `w` acting on `R` as `s`. -/
noncomputable def twistLin (w : (CoxeterMatrix.A 1).Group) (hw : realA1.polyAction cs₁ w = ps) :
    realA1.BottSamelson cs₁ ws →ₗ[R₁ ⊗[ℚ] R₁] realA1.StandardBimodule cs₁ w where
  toFun m := HodgeSanity.twistHom realA1 cs₁ 0 m
  map_add' m m' := map_add _ m m'
  map_smul' r m := by
    show HodgeSanity.twistHom realA1 cs₁ 0 (HodgeSanity.act realA1 cs₁ ws r * m) =
      Algebra.TensorProduct.productMap (AlgHom.id ℚ R₁) (realA1.polyAction cs₁ w) r *
        HodgeSanity.twistHom realA1 cs₁ 0 m
    rw [map_mul, twist_act w hw]

/-- The simple reflection `s ∈ W`. -/
abbrev sA1 : (CoxeterMatrix.A 1).Group := cs₁.simple 0

/-- The generator `c : B_s → R_s`, `f ⊗ g ↦ f s(g)`, of the line of `B_s`. -/
noncomputable abbrev cA1 : Bs ⟶ ModuleCat.of _ (realA1.StandardBimodule cs₁ sA1) :=
  ModuleCat.ofHom (twistLin sA1 rfl)

/-- The generator `c' : B_{s⁻¹} = B_s → R_{s⁻¹}`, `f ⊗ g ↦ f s(g)`. -/
noncomputable abbrev cA1' : Bs ⟶ ModuleCat.of _ (realA1.StandardBimodule cs₁ sA1⁻¹) :=
  ModuleCat.ofHom (twistLin sA1⁻¹ (by rw [CoxeterSystem.inv_simple]))

theorem cA1_one : (show R₁ from cA1.hom (1 : realA1.BottSamelson cs₁ ws)) = 1 :=
  map_one (HodgeSanity.twistHom realA1 cs₁ 0)

/-- `c` is not in `R_{>0} · Hom(B_s, R_s)`: `c(1) = 1` has constant term `1`. -/
theorem cA1_not_mem : cA1.hom ∉ SymmetricAlgebra.rightPositive ℚ (Dual ℚ ℚ) •
    (⊤ : Submodule (R₁ ⊗[ℚ] R₁) (Bs →ₗ[_] ModuleCat.of _ (realA1.StandardBimodule cs₁ sA1))) :=
  fun hm ↦ by
    have h1 := HodgeSanity.algebraMapInv_apply_of_mem realA1 cs₁ sA1 hm
      (1 : realA1.BottSamelson cs₁ ws)
    change SymmetricAlgebra.algebraMapInv (show R₁ from cA1.hom (1 : realA1.BottSamelson cs₁ ws))
      = 0 at h1
    rw [cA1_one, map_one] at h1
    exact one_ne_zero h1

/-- The canonically normalised isomorphism `φ_s : B_s♯ ≅ B_{s⁻¹} = B_s` for `A₁` over `ℚ`:
`φ_s(f ⊗ g) = g ⊗ f`, with `c = c' : B_s → R_s`, `f ⊗ g ↦ f s(g)`; `c' ∘ φ_s = s ∘ c` on the nose
(`λ = 1`, Lusztig, *Hecke algebras with unequal parameters*, §18.16). -/
noncomputable def sharpNormalisationA1 : SharpNormalisation sA1 cA1 cA1' cA1_not_mem where
  φ := sharpIso
  normalised := ⟨0, Submodule.zero_mem _, fun m ↦ by
    rw [LinearMap.zero_apply, add_zero]
    show HodgeSanity.twistHom realA1 cs₁ 0 (swapR m) =
      realA1.polyAction cs₁ sA1⁻¹ (HodgeSanity.twistHom realA1 cs₁ 0 m)
    rw [CoxeterSystem.inv_simple]
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (show realA1.BottSamelson cs₁ ws from m)
    show HodgeSanity.evalTensor 1 ![AlgHom.id ℚ R₁, ps] (swapT a) =
      ps (HodgeSanity.evalTensor 1 ![AlgHom.id ℚ R₁, ps] a)
    have : (HodgeSanity.evalTensor 1 ![AlgHom.id ℚ R₁, ps]).comp swapT =
        ps.comp (HodgeSanity.evalTensor 1 ![AlgHom.id ℚ R₁, ps]) := by
      refine PiTensorProduct.algHom_ext fun i ↦ AlgHom.ext fun f ↦ ?_
      fin_cases i
      · show HodgeSanity.evalTensor 1 _ (swapT (sAH 2 0 f)) =
          ps (HodgeSanity.evalTensor 1 _ (sAH 2 0 f))
        rw [swapT_zero]
        erw [HodgeSanity.evalTensor_single, HodgeSanity.evalTensor_single]
        rfl
      · show HodgeSanity.evalTensor 1 _ (swapT (sAH 2 1 f)) =
          ps (HodgeSanity.evalTensor 1 _ (sAH 2 1 f))
        rw [swapT_one]
        erw [HodgeSanity.evalTensor_single, HodgeSanity.evalTensor_single]
        exact (ps_ps f).symm
    exact AlgHom.congr_fun this a⟩

/-- Sanity (non-instance, `λ = 2`): for `A₁` over `ℚ`, `(2 : ℚ) • φ_s` is not normalised for the
generators `c = c' : f ⊗ g ↦ f s(g)` of `φ_s`; fails if `c'` is chosen together with `φ` (then
every multiple of `φ_s` is normalised).
Catalogue: rt-con-canonically-normalised-isomorphism-x-b-x-b-x-1. -/
theorem not_normalised_two_smul :
    ¬ ∃ N : SharpNormalisation sA1 cA1 cA1' cA1_not_mem,
      N.φ.hom = algebraMap ℚ (R₁ ⊗[ℚ] R₁) 2 • sharpIso.hom :=
  HodgeSanity.SharpNormalisation.not_exists_smul realA1 cs₁ sharpNormalisationA1
    (1 : realA1.BottSamelson cs₁ ws) (by
      change SymmetricAlgebra.algebraMapInv
        (show R₁ from cA1.hom (1 : realA1.BottSamelson cs₁ ws)) ≠ 0
      rw [cA1_one, map_one]
      exact one_ne_zero) 2 (by norm_num)

end CoxeterMatrix.Realization.HodgeSanity.A1


namespace CoxeterMatrix.Realization.HodgeSanity

open Module

section TwoReflections

/-- The coordinate `x₂` on `𝔥 = ℚ³`, a polynomial function. -/
noncomputable def coordTwo : SymmetricAlgebra ℚ (Dual ℚ (Fin 3 → ℚ)) :=
  SymmetricAlgebra.ι ℚ _ (LinearMap.proj (R := ℚ) (φ := fun _ ↦ ℚ) (2 : Fin 3))

/-- Evaluation at a point is insensitive to the reflection `s` on the invariants of `s`. -/
theorem pointEval_eq_of_mem (i : Fin 2) (p : Fin 3 → ℚ)
    {f : SymmetricAlgebra ℚ (Dual ℚ (Fin 3 → ℚ))}
    (hf : f ∈ rankTwo.invariantSubalgebra (CoxeterMatrix.A 2).toCoxeterSystem i) :
    pointEval p f = pointEval (rankTwo.representation
      (CoxeterMatrix.A 2).toCoxeterSystem ((CoxeterMatrix.A 2).toCoxeterSystem.simple i) p) f := by
  have h : rankTwo.polyAction (CoxeterMatrix.A 2).toCoxeterSystem
      ((CoxeterMatrix.A 2).toCoxeterSystem.simple i) f = f := (AlgHom.mem_equalizer _ _ _).mp hf
  conv_lhs => rw [← h]
  rw [pointEval_polyAction, CoxeterSystem.inv_simple]

/-- Sanity (two distinct reflections, in type `A₂`): `R^{s₀}` passes through the first tensor
sign of `B_{(s₀, s₁)} = R ⊗_{R^{s₀}} R ⊗_{R^{s₁}} R` and not through the second. The coordinate
`x₂` is fixed by `s₀` and moved by `s₁`, so `x₂ ⊗ 1 ⊗ 1 = 1 ⊗ x₂ ⊗ 1 ≠ 1 ⊗ 1 ⊗ x₂`. Catches a
pairing of the signs with the letters read in the reverse order.
Catalogue: rt-def-category-bott-samelson-bimodules-bsbim. -/
theorem coordTwo_first_sign_only :
    rankTwo.bottSamelsonSingle (CoxeterMatrix.A 2).toCoxeterSystem [0, 1]
        (0 : Fin 3) coordTwo =
      rankTwo.bottSamelsonSingle (CoxeterMatrix.A 2).toCoxeterSystem [0, 1]
        (1 : Fin 3) coordTwo ∧
    rankTwo.bottSamelsonSingle (CoxeterMatrix.A 2).toCoxeterSystem [0, 1]
        (1 : Fin 3) coordTwo ≠
      rankTwo.bottSamelsonSingle (CoxeterMatrix.A 2).toCoxeterSystem [0, 1]
        (2 : Fin 3) coordTwo := by
  refine ⟨Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨(0 : Fin 2), coordTwo, ?_, rfl⟩), fun h ↦ ?_⟩
  · refine (AlgHom.mem_equalizer _ _ _).mpr ?_
    simp only [coordTwo, polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
      AlgHom.id_apply, CoxeterSystem.inv_simple, representation_simple]
    congr 1
    ext v
    simp [rankTwo, preReflection_apply]
  · have key : ∀ t ∈ rankTwo.bottSamelsonIdeal (CoxeterMatrix.A 2).toCoxeterSystem
        [0, 1], PiTensorProduct.evalAlgHom ![pointEval (Pi.single 2 1), pointEval (Pi.single 2 1),
          pointEval (rankTwo.representation (CoxeterMatrix.A 2).toCoxeterSystem
            ((CoxeterMatrix.A 2).toCoxeterSystem.simple 1) (Pi.single 2 1))] t = 0 := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, f, hf, rfl⟩ := hx
        rw [map_sub, PiTensorProduct.evalAlgHom_single, PiTensorProduct.evalAlgHom_single,
          sub_eq_zero]
        fin_cases i
        · rfl
        · exact pointEval_eq_of_mem 1 _ hf
      | zero => exact map_zero _
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul c x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]
    have h1 := key _ (Ideal.Quotient.eq.mp h)
    rw [map_sub, PiTensorProduct.evalAlgHom_single, PiTensorProduct.evalAlgHom_single,
      representation_simple] at h1
    simp [coordTwo, rankTwo, preReflection_apply] at h1

end TwoReflections

end CoxeterMatrix.Realization.HodgeSanity
