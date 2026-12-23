import Canon.RepresentationTheory.Soergel.HodgeTheory.Grading
import Canon.RepresentationTheory.Soergel.BottSamelson

universe u₁ u₂ u v

open Module CategoryTheory Limits
open scoped TensorProduct
open CoxeterSystem (braidWord)

namespace RingHom

variable {A B : Type*} [Ring A] [Ring B]

def LeftBimod (_f : A →+* B) : Type _ := B

def RightBimod (_f : A →+* B) : Type _ := B

variable (f : A →+* B)

instance : AddCommGroup f.LeftBimod := inferInstanceAs (AddCommGroup B)

instance : Module A f.LeftBimod := Module.compHom B f

instance : Module Bᵐᵒᵖ f.LeftBimod := inferInstanceAs (Module Bᵐᵒᵖ B)

instance : SMulCommClass A Bᵐᵒᵖ f.LeftBimod :=
  ⟨fun a c (b : B) ↦ (mul_assoc (f a) b c.unop).symm⟩

instance : AddCommGroup f.RightBimod := inferInstanceAs (AddCommGroup B)

instance : Module B f.RightBimod := inferInstanceAs (Module B B)

instance : Module Aᵐᵒᵖ f.RightBimod := Module.compHom B (RingHom.op f)

instance : SMulCommClass B Aᵐᵒᵖ f.RightBimod :=
  ⟨fun c a (b : B) ↦ (mul_assoc c b (f a.unop)).symm⟩

end RingHom

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k : Type u₁} {h : Type u₂} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)
local notation "ι" => SymmetricAlgebra.ι k (Dual k h)

def bottSamelsonObj (x : List B) : P.BottSamelsonSum cs := ⟨Unit, fun _ ↦ x, fun _ ↦ 0⟩

abbrev simpleBimodule (s : B) : P.BottSamelsonSum cs := P.bottSamelsonObj cs [s]

noncomputable def bottSamelsonToStandard (s : B) (w : W)
    (hw : ∀ f ∈ P.invariantSubalgebra cs s, P.polyAction cs w f = f) :
    P.BottSamelson cs [s] →ₗ[𝓡 ⊗[k] 𝓡] P.StandardBimodule cs w :=
  let T : (⨂[k] _ : Fin 2, 𝓡) →ₐ[k] 𝓡 := PiTensorProduct.liftAlgHom ((MultilinearMap.mkPiAlgebra
      k (Fin 2) 𝓡).compLinearMap ![LinearMap.id, (P.polyAction cs w).toLinearMap])
    (by simp only [MultilinearMap.compLinearMap_apply, Pi.one_apply,
      MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero,
      LinearMap.id_coe, id_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      AlgHom.toLinearMap_apply, map_one, mul_one])
    (fun x y ↦ by simp only [MultilinearMap.compLinearMap_apply, Pi.mul_apply,
      MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero,
      LinearMap.id_coe, id_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      AlgHom.toLinearMap_apply, map_mul, mul_mul_mul_comm])
  let σ := PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ 𝓡)
  have h0 (g : 𝓡) : T (σ 0 g) = g := by
    simp only [Fin.isValue, PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
      PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod,
      MultilinearMap.compLinearMap_apply, Pi.mulSingle_apply, MultilinearMap.mkPiAlgebra_apply,
      Fin.prod_univ_two, Matrix.cons_val_zero, ↓reduceIte, LinearMap.id_coe, id_eq,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero, AlgHom.toLinearMap_apply,
      map_one, mul_one, T, σ]
  have h1 (g : 𝓡) : T (σ 1 g) = P.polyAction cs w g := by
    simp only [Fin.isValue, PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
      PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod,
      MultilinearMap.compLinearMap_apply, Pi.mulSingle_apply, MultilinearMap.mkPiAlgebra_apply,
      Fin.prod_univ_two, Matrix.cons_val_zero, zero_ne_one, ↓reduceIte, LinearMap.id_coe, id_eq,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, AlgHom.toLinearMap_apply, one_mul, T, σ]
  have hT : T.comp (Algebra.TensorProduct.productMap (σ 0) (σ 1)) =
      Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs w) :=
    Algebra.TensorProduct.ext' fun a b ↦ by simp only [AlgHom.comp_apply,
      Algebra.TensorProduct.productMap_apply_tmul, map_mul, h0, h1, AlgHom.id_apply]
  let Φ := Ideal.Quotient.lift (P.bottSamelsonIdeal cs [s]) T.toRingHom fun a ha ↦ by
    refine (Ideal.span_le.mpr ?_ : P.bottSamelsonIdeal cs [s] ≤ RingHom.ker T.toRingHom) ha
    rintro _ ⟨i, f, hf, rfl⟩
    obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub]
    exact sub_eq_zero.mpr ((h0 f).trans ((hw f hf).symm.trans (h1 f).symm))
  { toFun := Φ
    map_add' := map_add Φ
    map_smul' := fun t x ↦ (map_mul Φ _ x).trans (congrArg (· * Φ x) (congrArg (· t) hT)) }

structure BottSamelsonInclusions (s : B) (δ : Dual k h) (_hδ : δ (P.coroot s) = 1) where
  fromUnit : P.StandardBimodule cs 1 →ₗ[𝓡 ⊗[k] 𝓡] P.BottSamelson cs [s]
  fromUnit_one : fromUnit ((1 : 𝓡) : P.StandardBimodule cs 1) =
    P.bottSamelsonSingle cs [s] 0 (ι δ) -
      P.bottSamelsonSingle cs [s] 1 (P.polyAction cs (cs.simple s) (ι δ))
  fromSimple : P.StandardBimodule cs (cs.simple s) →ₗ[𝓡 ⊗[k] 𝓡] P.BottSamelson cs [s]
  fromSimple_one : fromSimple ((1 : 𝓡) : P.StandardBimodule cs (cs.simple s)) =
    P.bottSamelsonSingle cs [s] 0 (ι δ) - P.bottSamelsonSingle cs [s] 1 (ι δ)

noncomputable def bottSamelsonInclusions (s : B) (δ : Dual k h) (hδ : δ (P.coroot s) = 1) :
    P.BottSamelsonInclusions cs s δ hδ :=
  let sg (i : Fin 2) : 𝓡 →+* P.BottSamelson cs [s] := (Ideal.Quotient.mk
    (P.bottSamelsonIdeal cs [s])).comp (PiTensorProduct.singleAlgHom (R := k) (A := fun _ ↦ 𝓡) i)
  have hs (ξ : Dual k h) :
      P.polyAction cs (cs.simple s) (ι ξ) = ι ξ - ξ (P.coroot s) • ι (P.root s) := by
    simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
      CoxeterSystem.inv_simple, representation_simple]
    rw [← map_smul, ← map_sub]
    congr 1
    ext v
    simp only [LinearMap.dualMap_apply, preReflection_apply, map_sub, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  have h1 (f : 𝓡) : P.polyAction cs 1 f = f := by
    have e : P.polyAction cs 1 = AlgHom.id k 𝓡 := by
      refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ ↦ ?_)
      show P.polyAction cs 1 (ι ξ) = ι ξ
      simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
      congr 1; ext v; simp only [inv_one, map_one, LinearMap.dualMap_apply, End.one_apply]
    rw [e]; rfl
  have hinv (f : 𝓡) (hf : P.polyAction cs (cs.simple s) f = f) : sg 0 f = sg 1 f :=
    Ideal.Quotient.eq.mpr (Ideal.subset_span
      ⟨⟨0, Nat.zero_lt_one⟩, f, (AlgHom.mem_equalizer _ _ _).mpr hf, rfl⟩)
  have hss : P.polyAction cs (cs.simple s) (P.polyAction cs (cs.simple s) (ι δ)) = ι δ := by
    rw [hs, map_sub, map_smul, hs, hs, P.root_coroot, hδ]
    module
  have hsym : sg 0 (ι δ) + sg 0 (P.polyAction cs (cs.simple s) (ι δ)) =
        sg 1 (ι δ) + sg 1 (P.polyAction cs (cs.simple s) (ι δ)) ∧
      sg 0 (ι δ) * sg 0 (P.polyAction cs (cs.simple s) (ι δ)) =
        sg 1 (ι δ) * sg 1 (P.polyAction cs (cs.simple s) (ι δ)) := by
    constructor
    · rw [← map_add, ← map_add]
      exact hinv _ (by rw [map_add, hss, add_comm])
    · rw [← map_mul, ← map_mul]
      exact hinv _ (by rw [map_mul, hss, mul_comm])
  have hm (w : W) (hw : ∀ f, P.polyAction cs (cs.simple s) f = f → P.polyAction cs w f = f)
      (m : P.BottSamelson cs [s])
      (h0 : sg 0 (P.polyAction cs w (ι δ)) * m = sg 1 (ι δ) * m) (g : 𝓡) :
      sg 0 (P.polyAction cs w g) * m = sg 1 g * m := by
    induction g using SymmetricAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes, hinv _ (AlgHom.commutes _ r)]
    | mul a b ha hb =>
      rw [map_mul, map_mul, map_mul]
      linear_combination sg 0 (P.polyAction cs w a) * hb + sg 1 b * ha
    | add a b ha hb => rw [map_add, map_add, map_add, add_mul, add_mul, ha, hb]
    | _ ξ =>
      set c := ξ (P.coroot s)
      have hξ : ι ξ = ι (ξ - c • δ) + algebraMap k 𝓡 c * ι δ := by
        rw [map_sub, map_smul, Algebra.smul_def]; ring
      have hi : P.polyAction cs (cs.simple s) (ι (ξ - c • δ)) = ι (ξ - c • δ) := by
        rw [hs]
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hδ, smul_eq_mul,
          mul_one, sub_self, zero_smul, sub_zero, c]
      rw [hξ, map_add, map_mul, AlgHom.commutes, hw _ hi, map_add, map_add, map_mul, map_mul,
        hinv _ hi, hinv _ (AlgHom.commutes _ c)]
      linear_combination sg 1 (algebraMap k 𝓡 c) * h0
  let fromStd (w : W) (m : P.BottSamelson cs [s])
      (hm : ∀ g, sg 0 (P.polyAction cs w g) * m = sg 1 g * m) :
      P.StandardBimodule cs w →ₗ[𝓡 ⊗[k] 𝓡] P.BottSamelson cs [s] :=
    have key (t : 𝓡 ⊗[k] 𝓡) :
        sg 0 (Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs w) t) * m =
          t • m := by
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero, zero_mul]; exact (zero_smul (𝓡 ⊗[k] 𝓡) m).symm
      | tmul a b =>
        show _ = (sg 0 a * sg 1 b) * m
        rw [Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, map_mul, mul_assoc,
          hm b, mul_assoc]
      | add x y hx hy => rw [map_add, map_add, add_mul, hx, hy, add_smul]
    { toFun := fun r ↦ sg 0 (show 𝓡 from r) * m
      map_add' := fun a b ↦ by
        show sg 0 ((show 𝓡 from a) + (show 𝓡 from b)) * m = _
        rw [map_add, add_mul]
      map_smul' := fun t r ↦ by
        have hl (x y : P.BottSamelson cs [s]) : t • (x * y) = x * (t • y) := by
          show _ * (x * y) = x * (_ * y)
          exact mul_left_comm _ x y
        show sg 0 (Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs w) t *
          (show 𝓡 from r)) * m = t • (sg 0 (show 𝓡 from r) * m)
        rw [map_mul, mul_right_comm, key, hl, mul_comm] }
  { fromUnit := fromStd 1 (sg 0 (ι δ) - sg 1 (P.polyAction cs (cs.simple s) (ι δ)))
      (hm 1 (fun f _ ↦ h1 f) _ (by
        obtain ⟨e1, e2⟩ := hsym
        rw [h1]
        linear_combination sg 0 (ι δ) * e1 - e2))
    fromUnit_one := by
      show sg 0 1 * _ = _
      rw [map_one, one_mul]
      rfl
    fromSimple := fromStd (cs.simple s) (sg 0 (ι δ) - sg 1 (ι δ))
      (hm _ (fun _ hf ↦ hf) _ (by
        obtain ⟨e1, e2⟩ := hsym
        linear_combination e2 - sg 1 (ι δ) * e1))
    fromSimple_one := by
      show sg 0 1 * _ = _
      rw [map_one, one_mul]
      rfl }

noncomputable def bottSamelsonCId (s : B) : P.BottSamelson cs [s] := 1

noncomputable def bottSamelsonCS [Invertible (2 : k)] (s : B) : P.BottSamelson cs [s] :=
  P.bottSamelsonSingle cs [s] 0 ((⅟2 : k) • ι (P.root s)) +
    P.bottSamelsonSingle cs [s] 1 ((⅟2 : k) • ι (P.root s))

noncomputable def dihedralRootProduct (s t : B) : 𝓡 :=
  let w := (braidWord M t s).reverse
  ∏ i ∈ Finset.range w.length, P.polyAction cs (cs.wordProd (w.take i)) (ι (P.root (w.getD i s)))

def birdcageLength [DecidableEq B] (s : B) {x : List B} {N : Type*} [AddCommGroup N]
    [Module (𝓡 ⊗[k] 𝓡) N] (_f : P.BottSamelson cs x →ₗ[𝓡 ⊗[k] 𝓡] N) : ℕ := x.count s

structure IsIndecomposableSoergel (x : W) (X : ModuleCat.{max u₁ u₂} (𝓡 ⊗[k] 𝓡)) : Prop where
  indecomposable : Indecomposable X
  summand (w : List B) : cs.IsReduced w → cs.wordProd w = x →
    IsDirectSummand X (P.bottSamelson cs w)
  not_summand (w : List B) : w.length < cs.length x → ¬ IsDirectSummand X (P.bottSamelson cs w)

structure IsIndecomposableProjector (x : List B)
    (e : P.bottSamelsonObj cs x ⟶ P.bottSamelsonObj cs x) : Prop where
  reduced : cs.IsReduced x
  idem : e ≫ e = e
  range : P.IsIndecomposableSoergel cs (cs.wordProd x) (ModuleCat.of _ (LinearMap.range e.1))

end CoxeterMatrix.Realization

namespace CategoryTheory.PerverseDecomposition
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] [HasShift C ℤ]
  {IsPerverse : ObjectProperty C} {X : C}

/-- The `j`-th graded piece `τ≤j X / τ<j X` of the perverse filtration, on the object of a chosen
decomposition: the sum `⨁_{i = -j} B_x(i)` of the summands in which `τ≤j X` and `τ<j X` differ. It
carries no shift of its own; shifted by `j` it is the perverse cohomology `H^j(X)`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §6.2, unnumbered (p. 31). -/
noncomputable def gradedPiece (D : PerverseDecomposition IsPerverse X) (j : ℤ) : C :=
  ⨁ Subtype.restrict (fun a ↦ D.shift a = -j) D.summand

end CategoryTheory.PerverseDecomposition
