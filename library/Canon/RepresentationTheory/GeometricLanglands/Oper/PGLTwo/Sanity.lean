import Canon.RepresentationTheory.GeometricLanglands.Oper.PGLTwo
import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.RepresentationTheory.Maschke

noncomputable section

open scoped TensorProduct

open Polynomial LieAlgebra.SpecialLinear

namespace PGLTwoOper

/-- `ξ ↦ ξ(X)`, the coordinate `Θ_{𝔸¹} ≅ 𝒪`. -/
def affineLineDX : Derivation ℚ ℚ[X] ℚ[X] →ₗ[ℚ[X]] ℚ[X] where
  toFun ξ := ξ X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `𝔸¹` is a curve, `Θ_{𝔸¹} ≅ 𝒪`. -/
instance invertible_affineLine : Module.Invertible ℚ[X] (Derivation ℚ ℚ[X] ℚ[X]) :=
  Module.Invertible.congr (LinearEquiv.ofBijective affineLineDX
    ⟨fun _ _ h => derivation_ext h, fun a => ⟨a • derivative', by simp [affineLineDX]⟩⟩).symm

/-- The connection `d + P dX` on `𝔰𝔩₂ ⊗ 𝒪` over `𝔸¹`, `∇_ξ x = ξ(x) + ξ(X) [P, x]`. -/
def slConn (P : Matrix (Fin 2) (Fin 2) ℚ[X]) : ModuleConnection ℚ ℚ[X] (sl (Fin 2) ℚ[X]) where
  toFun ξ x := ⟨(x : Matrix (Fin 2) (Fin 2) ℚ[X]).map ξ +
      ξ X • (P * (x : Matrix (Fin 2) (Fin 2) ℚ[X]) -
        (x : Matrix (Fin 2) (Fin 2) ℚ[X]) * P), by
    have hx : Matrix.trace (x : Matrix (Fin 2) (Fin 2) ℚ[X]) = 0 := x.2
    rw [Matrix.trace_fin_two] at hx
    show Matrix.trace ((x : Matrix (Fin 2) (Fin 2) ℚ[X]).map ξ +
      ξ X • (P * (x : Matrix (Fin 2) (Fin 2) ℚ[X]) -
        (x : Matrix (Fin 2) (Fin 2) ℚ[X]) * P)) = 0
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm P, sub_self,
      smul_zero, add_zero, Matrix.trace_fin_two]
    simp only [Matrix.map_apply, ← map_add, hx, map_zero]⟩
  add_left ξ η x := Subtype.ext <| Matrix.ext fun i j => by simp [add_smul]; ring
  smul_left a ξ x := Subtype.ext <| Matrix.ext fun i j => by simp [mul_smul]
  add_right ξ x y := Subtype.ext <| Matrix.ext fun i j => by
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  leibniz ξ a x := Subtype.ext <| Matrix.ext fun i j => by
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- `d + P dX` acts on `𝔰𝔩₂ ⊗ 𝒪` by derivations. -/
theorem slConn_lie (P : Matrix (Fin 2) (Fin 2) ℚ[X]) (ξ : Derivation ℚ ℚ[X] ℚ[X])
    (x y : sl (Fin 2) ℚ[X]) :
    (slConn P).toFun ξ ⁅x, y⁆ = ⁅(slConn P).toFun ξ x, y⁆ + ⁅x, (slConn P).toFun ξ y⁆ :=
  Subtype.ext <| Matrix.ext fun i j => by
    simp [slConn, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- The Borel subbundle `𝔟 ⊗ 𝒪` (upper triangular) of `𝔰𝔩₂ ⊗ 𝒪`. -/
def upperBorel : Submodule ℚ[X] (sl (Fin 2) ℚ[X]) where
  carrier := {x | (x : Matrix (Fin 2) (Fin 2) ℚ[X]) 1 0 = 0}
  add_mem' hx hy := by simp_all
  zero_mem' := by simp
  smul_mem' c x hx := by simp_all

/-- `h = diag(1, -1)`. -/
def slH : sl (Fin 2) ℚ[X] :=
  ⟨!![1, 0; 0, -1],
    show Matrix.trace (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℚ[X]) = 0 by
      simp [Matrix.trace_fin_two]⟩

/-- `f = E₂₁`. -/
def slF : sl (Fin 2) ℚ[X] := single 1 0 (by decide) 1

/-- The `PGL₂`-oper `∂ + (0 v; 1 0)` of the projective connection `∂² - v` on `𝔸¹`. -/
def projectiveOper (v : ℚ[X]) : PGLTwoOper ℚ ℚ[X] (sl (Fin 2) ℚ[X]) where
  toModuleConnection := slConn !![0, v; 1, 0]
  lie_right := slConn_lie _
  borel := upperBorel
  exists_trivialization := ⟨LieEquiv.refl, fun _ => Iff.rfl⟩
  transversal := by
    refine eq_top_iff.2 fun y _ => ?_
    set g := (slConn !![0, v; 1, 0]).toFun derivative' slH
    have hH : slH ∈ upperBorel :=
      show (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℚ[X]) 1 0 = 0 by simp
    have hg : (g : Matrix (Fin 2) (Fin 2) ℚ[X]) 1 0 = 2 := by
      norm_num [g, slConn, slH, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, Matrix.mulVec,
        dotProduct]
    have h2 : (C (1 / 2 : ℚ) : ℚ[X]) * 2 = 1 := by
      rw [← map_ofNat C 2, ← C_mul]; norm_num
    set c : ℚ[X] := C (1 / 2 : ℚ) * (y : Matrix (Fin 2) (Fin 2) ℚ[X]) 1 0 with hc
    rw [← sub_add_cancel y (c • g)]
    refine Submodule.add_mem_sup ?_ (Submodule.smul_mem _ c (Submodule.subset_span
      ⟨derivative', slH, hH, rfl⟩))
    show ((y - c • g : sl (Fin 2) ℚ[X]) : Matrix (Fin 2) (Fin 2) ℚ[X]) 1 0 = 0
    simp [Matrix.sub_apply, hg]
    linear_combination (-2 : ℚ[X]) * hc - (y : Matrix (Fin 2) (Fin 2) ℚ[X]) 1 0 * h2

/-- Test (projective structures give `PGL₂`-opers): for every `v`, the connection
`∂ + (0 v; 1 0)` of the projective connection `∂² - v`, with the upper Borel, is a `PGL₂`-oper. -/
theorem exists_projective (v : ℚ[X]) :
    ∃ O : PGLTwoOper ℚ ℚ[X] (sl (Fin 2) ℚ[X]),
      O.toModuleConnection = slConn !![0, v; 1, 0] ∧ O.borel = upperBorel :=
  ⟨projectiveOper v, rfl, rfl⟩

/-- Non-instance (derivative vanishing at a point): `d + X f dX` with the upper Borel is not a
`PGL₂`-oper; the derivative of the constant section vanishes at `X = 0`. -/
theorem not_exists_vanishing :
    ¬ ∃ O : PGLTwoOper ℚ ℚ[X] (sl (Fin 2) ℚ[X]),
      O.toModuleConnection = slConn !![0, 0; X, 0] ∧ O.borel = upperBorel := by
  rintro ⟨O, hO, hb⟩
  let S : Submodule ℚ[X] (sl (Fin 2) ℚ[X]) :=
    { carrier := {x | eval 0 ((x : Matrix (Fin 2) (Fin 2) ℚ[X]) 1 0) = 0}
      add_mem' := by intros; simp_all
      zero_mem' := by simp
      smul_mem' := by intros; simp_all }
  have hle : O.borel ⊔ Submodule.span ℚ[X] {y | ∃ ξ, ∃ x ∈ O.borel, y = O.toFun ξ x} ≤ S := by
    refine sup_le (fun x hx => ?_) (Submodule.span_le.2 ?_)
    · rw [hb] at hx
      show eval 0 _ = 0
      rw [show (x : Matrix (Fin 2) (Fin 2) ℚ[X]) 1 0 = 0 from hx, eval_zero]
    · rintro _ ⟨ξ, x, hx, rfl⟩
      rw [hb] at hx
      have hx' : (x : Matrix (Fin 2) (Fin 2) ℚ[X]) 1 0 = 0 := hx
      have he : O.toFun ξ x = (slConn !![0, 0; X, 0]).toFun ξ x := by rw [← hO]
      show eval 0 _ = 0
      rw [he]
      simp [slConn, Matrix.mul_apply, Fin.sum_univ_two, hx', Matrix.vecMul, dotProduct]
  have hf : slF ∈ S := hle (by rw [O.transversal]; exact Submodule.mem_top)
  change eval 0 ((slF : Matrix (Fin 2) (Fin 2) ℚ[X]) 1 0) = 0 at hf
  simp [slF] at hf

/-- The section is a proper reduction: `𝔟_s ≠ 𝔤_F` (over a nonzero ring). -/
theorem borel_ne_top {k A L : Type*} [CommRing k] [CommRing A] [Algebra k A] [Algebra ℚ k]
    [Module.Invertible A (Derivation k A A)] [Nontrivial A] [LieRing L] [LieAlgebra A L]
    (O : PGLTwoOper k A L) : O.borel ≠ ⊤ := by
  obtain ⟨e, he⟩ := O.exists_trivialization
  intro h
  have := (he (e.symm (single 1 0 (by decide) 1))).1 (by rw [h]; exact Submodule.mem_top)
  simp at this

/-- The Airy `PGL₂`-oper on `𝔸¹`: `∂ + (0 X; 1 0) dX` on `𝔰𝔩₂ ⊗ 𝒪` with the upper Borel, the
oper of the projective connection (Schrödinger operator) `∂² - X` (Frenkel, §4.1.2, p. 104: a
projective structure gives a `PGL₂`-oper). -/
def airy : PGLTwoOper ℚ ℚ[X] (sl (Fin 2) ℚ[X]) := projectiveOper X

end PGLTwoOper

section Centralizer

variable {k A 𝔤 : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] [LieRing 𝔤]
  [LieAlgebra k 𝔤] {h e f : 𝔤}

/-- `n₀ = k e ⊆ V` has `a`-weight `2`, so twisting gives `ω_X^{⊗2} ↪ V_{ω_X}`. -/
theorem IsSl2Triple.mem_centralizerWeight_two (ht : IsSl2Triple h e f) :
    e ∈ LieAlgebra.centralizerWeight (k := k) h e 2 := by
  refine Submodule.mem_inf.2 ⟨show ⁅e, e⁆ = 0 from lie_self e, ?_⟩
  rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply, ht.lie_h_e_nsmul,
    show (2 * (((2 : ℕ) : k) - 1)) = 2 by norm_num, two_smul, two_smul]

omit [CharZero k] in
/-- Non-instance: `f ∉ 𝔤^{N₀}`, since `[e, f] = h ≠ 0`. -/
theorem IsSl2Triple.not_mem_centralizerOf (ht : IsSl2Triple h e f) :
    f ∉ LieAlgebra.centralizerOf (k := k) e :=
  fun hf => ht.h_ne_zero (by rw [← ht.lie_e_f]; exact hf)

/-- `h ∉ 𝔤^{N₀}` (char `0`): `[e, h] = -2e ≠ 0`; `V ⊆ 𝔫` misses the Cartan. -/
theorem IsSl2Triple.not_mem_centralizerOf_h (ht : IsSl2Triple h e f) :
    h ∉ LieAlgebra.centralizerOf (k := k) e := by
  intro hh
  have hh' : ⁅e, h⁆ = 0 := hh
  have he : e ≠ 0 := fun h0 => ht.h_ne_zero (by rw [← ht.lie_e_f, h0, zero_lie])
  rw [← lie_skew, ht.lie_h_e_nsmul, neg_eq_zero, two_nsmul, ← two_smul k e] at hh'
  · exact he ((smul_eq_zero.1 hh').resolve_left two_ne_zero)

/-- Twisting `k ≅ n₀ ↪ V` by `ω_X` gives an embedding `ω_X^{⊗2} ↪ V_{ω_X}`: `ω ↦ ω ⊗ (1 ⊗ e)` in
the summand `n = 2` is injective (`A ⊗ k e` is a free rank-one direct summand of `A ⊗ V₂`). -/
theorem IsSl2Triple.injective_lof_two_centralizerTwist (ht : IsSl2Triple h e f) :
    Function.Injective fun ω : ⨂[A]^2 Ω[A⁄k] =>
      (DirectSum.lof A ℕ (fun n => (⨂[A]^n Ω[A⁄k]) ⊗[A]
        (A ⊗[k] LieAlgebra.centralizerWeight (k := k) h e n)) 2
        (ω ⊗ₜ ((1 : A) ⊗ₜ ⟨e, ht.mem_centralizerWeight_two⟩)) :
          LieAlgebra.centralizerTwist k A h e) := by
  set e' : LieAlgebra.centralizerWeight (k := k) h e 2 := ⟨e, ht.mem_centralizerWeight_two⟩
  have he' : e' ≠ 0 := fun h0 => ht.e_ne_zero (congrArg Subtype.val h0)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k (LieAlgebra.centralizerWeight (k := k) h e 2), φ e' ≠ 0 := by
    by_contra! H
    exact he' ((Module.forall_dual_apply_eq_zero_iff k e').1 H)
  let r : LieAlgebra.centralizerTwist k A h e →ₗ[A] ⨂[A]^2 Ω[A⁄k] :=
    (TensorProduct.rid A _).toLinearMap ∘ₗ LinearMap.lTensor _
      ((TensorProduct.AlgebraTensorModule.rid k A A).toLinearMap ∘ₗ
        ((φ e')⁻¹ • φ).baseChange A) ∘ₗ DirectSum.component A ℕ _ 2
  refine Function.LeftInverse.injective (g := r) fun ω => ?_
  have h1 : ((φ e')⁻¹ • φ) e' = 1 := inv_mul_cancel₀ hφ
  simp only [r, LinearMap.coe_comp, Function.comp_apply, DirectSum.component.lof_self,
    LinearMap.lTensor_tmul, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
    TensorProduct.AlgebraTensorModule.rid_tmul, TensorProduct.rid_tmul]
  rw [show ((φ e')⁻¹ • φ) ⟨e, ht.mem_centralizerWeight_two⟩ = 1 from h1, one_smul, one_smul]

/-- `h = diag(1, -1)` in `𝔰𝔩₂(k)`. -/
def sl2H (k : Type*) [Field k] : sl (Fin 2) k :=
  ⟨!![1, 0; 0, -1], show Matrix.trace (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) k) = 0 by
    simp [Matrix.trace_fin_two]⟩

/-- `e = E₁₂` in `𝔰𝔩₂(k)`. -/
def sl2E (k : Type*) [Field k] : sl (Fin 2) k := single 0 1 (by decide) 1

/-- Boundary case: for the standard triple of `𝔰𝔩₂` (char `0`), `Vₙ = ⊥` for `n ≠ 2`; in particular
`V₀ = V₁ = ⊥` (`V = k e` sits in the single weight `2`, the exponent `1` plus one). -/
theorem centralizerWeight_sl2_eq_bot {n : ℕ} (hn : n ≠ 2) :
    LieAlgebra.centralizerWeight (k := k) (sl2H k) (sl2E k) n = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  obtain ⟨he, hh⟩ := Submodule.mem_inf.1 hx
  have he : ⁅sl2E k, x⁆ = 0 := he
  rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply] at hh
  have hxtr : (x : Matrix (Fin 2) (Fin 2) k) 0 0 + (x : Matrix (Fin 2) (Fin 2) k) 1 1 = 0 := by
    have hx : Matrix.trace (x : Matrix (Fin 2) (Fin 2) k) = 0 := x.2
    rwa [Matrix.trace_fin_two] at hx
  have ent : ∀ i j, ((⁅sl2E k, x⁆ : sl (Fin 2) k) : Matrix (Fin 2) (Fin 2) k) i j = 0 := by
    simp [he]
  have e00 := ent 0 0
  have e01 := ent 0 1
  have h01 := congrArg (fun y : sl (Fin 2) k => (y : Matrix (Fin 2) (Fin 2) k) 0 1) hh
  simp [sl2E, sl2H, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul,
    dotProduct] at e00 e01 h01
  have hn' : (n : k) - 2 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hn)
  have x01 : (x : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 := by
    have : ((n : k) - 2) * (x : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 := by linear_combination -h01 / 2
    exact (mul_eq_zero.1 this).resolve_left hn'
  have x00 : (x : Matrix (Fin 2) (Fin 2) k) 0 0 = 0 := by
    have : (2 : k) * (x : Matrix (Fin 2) (Fin 2) k) 0 0 = 0 := by linear_combination hxtr - e01
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j
  · exact x00
  · exact x01
  · exact e00
  · show (x : Matrix (Fin 2) (Fin 2) k) 1 1 = 0
    linear_combination e01 + x00

/-- Boundary case: for the standard triple of `𝔰𝔩₂`, `V_ω` is concentrated in degree `2`, every
element is `lof 2` of its degree-`2` component, so `V_ω ≅ ω^{⊗2} ⊗ (A ⊗ k e) ≅ ω^{⊗2}`. -/
theorem centralizerTwist_sl2_eq_lof_two
    (x : LieAlgebra.centralizerTwist k A (sl2H k) (sl2E k)) :
    x = DirectSum.lof A ℕ _ 2 (DirectSum.component A ℕ _ 2 x) := by
  refine DirectSum.ext_component A fun i => ?_
  by_cases hi : i = 2
  · subst hi; rw [DirectSum.component.lof_self]
  · have : Subsingleton (LieAlgebra.centralizerWeight (k := k) (sl2H k) (sl2E k) i) :=
      Submodule.subsingleton_iff_eq_bot.2 (centralizerWeight_sl2_eq_bot hi)
    exact Subsingleton.elim _ _

end Centralizer

section WeilDeligne

/-- `Gal(𝔽̄₂/𝔽₂)`. -/
abbrev GalTwo := AlgebraicClosure (ZMod 2) ≃ₐ[ZMod 2] AlgebraicClosure (ZMod 2)

/-- The trivial group with the trivial map to `Gal(𝔽̄₂/𝔽₂)` (`W_K = 1`, `ν = 0`). -/
abbrev trivGal : Unit →* GalTwo := 1

/-- The trivial representation on `ℚ` with `N = id`, a WD representation of `W_K = 1`. -/
def wdId : WeilDeligneRep trivGal ℚ ℚ where
  ρ := Representation.trivial ℚ _ ℚ
  finiteDimensional := inferInstance
  isWeilContinuous := ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ _ => by ext; simp⟩
  N := 1
  N_comp g := by
    have h1 : trivGal.weilDegree g = 1 := by rw [Subsingleton.elim g 1]; exact map_one _
    simp [h1]

/-- The trivial representation on `ℚ` with `N = 0`. -/
def wdZero : WeilDeligneRep trivGal ℚ ℚ := { wdId with N := 0, N_comp := fun _ => by simp }

/-- Non-instance: `u = id` is not nilpotent, so `(1, id)` is not admissible. -/
theorem not_isAdmissible_wdId : ¬ wdId.IsAdmissible := fun h => by
  obtain ⟨n, hn⟩ := h.2
  simp [wdId] at hn

/-- The trivial representation with `u = 0` is admissible (semisimple by Maschke). -/
theorem isAdmissible_wdZero : wdZero.IsAdmissible := by
  have : NeZero (Nat.card trivGal.weilGroup : ℚ) := ⟨Nat.cast_ne_zero.2 Nat.card_pos.ne'⟩
  exact ⟨inferInstance, ⟨1, by simp [wdZero]⟩⟩

end WeilDeligne

section Vertex

open LaurentPolynomial VertexOperator

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- `tⁿ` is the basis vector `n`. -/
theorem T_eq_basis (n : ℤ) : (T n : R[T;T⁻¹]) = AddMonoidAlgebra.basis ℤ R n := by
  rw [AddMonoidAlgebra.basis_apply]; rfl

/-- `∂ t⁻¹ = -t⁻²`: the expansion of `(t + z)⁻¹` for `|z| < |t|`. -/
theorem hasseDeriv_one_T_neg_one : LaurentPolynomial.hasseDeriv R 1 (T (-1)) = -T (-2) := by
  rw [T_eq_basis, LaurentPolynomial.hasseDeriv, Module.Basis.constr_basis]
  norm_num

/-- Test (Mathlib's `LaurentSeries.hasseDeriv_coeff`): the coefficients of the Hasse derivative,
`(∂^{(j)} f)ₙ = C(n + j, j) f_{n+j}`. -/
theorem LaurentPolynomial.hasseDeriv_coeff (j : ℕ) (f : R[T;T⁻¹]) (n : ℤ) :
    (hasseDeriv R j f).coeff n = Ring.choose (n + j) j • f.coeff (n + j) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hp, hq, smul_add]
  | C_mul_T m a =>
    rw [show C a * T m = a • T m by rw [Algebra.smul_def]; rfl, map_smul, hasseDeriv,
      T_eq_basis, Module.Basis.constr_basis, ← T_eq_basis]
    simp only [AddMonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, T_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, smul_ite, zsmul_eq_mul, smul_zero]
    by_cases h : m = n + j
    · subst h
      rw [if_pos (add_sub_cancel_right n (j : ℤ)), if_pos rfl, mul_comm]
    · rw [if_neg (by omega), if_neg h]

/-- Test (Frenkel p. 72): the `z⁻¹`-coefficient of `Y_W(tᵐ ⊗ A)` on `1 ⊗ B` is
`Σ_{n ≥ 0} C(m, n) t^{m-n} ⊗ A_{(n)} B`. -/
theorem laurentTensorField_ncoeff_zero (Y : V →ₗ[R] VertexOperator R V) (m : ℤ) (a b : V) :
    ((laurentTensorField Y (T m ⊗ₜ a))[[0]]) (1 ⊗ₜ b) =
      ∑ᶠ j : ℕ, (((Ring.choose m j : ℤ) : R) • T (m - j)) ⊗ₜ ((Y a)[[(j : ℤ)]]) b := by
  show ∑ᶠ j, laurentTensorTerm Y (-0 - 1) j (T m ⊗ₜ a) (1 ⊗ₜ b) = _
  refine finsum_congr fun j => ?_
  simp [laurentTensorTerm, LaurentPolynomial.hasseDeriv]
  rw [T_eq_basis m, Module.Basis.constr_basis]

end Vertex
