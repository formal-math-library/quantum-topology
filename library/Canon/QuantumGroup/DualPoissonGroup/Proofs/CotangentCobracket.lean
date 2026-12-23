/-
The cobracket of the l-centre at the identity.
-/
import Canon.QuantumGroup.DualPoissonGroup.Proofs.CotangentLie
import Canon.Lemmas.RingTheory.InfinitesimalTranslation
import Canon.QuantumGroup.DualPoissonGroup.Proofs.Classical.RMatrix

/-!
# The cobracket of `Z₀` at the identity is the coboundary of the r-matrix

Transported to `𝔤` by the isomorphism with the cotangent space, the skew quadratic part of a
comultiplication of `Z₀` that is Poisson and takes the classical values on the simple generators
is a cocycle with the values of `a ↦ [a, r]` on the Chevalley generators.

## Main definitions

* `Uq.cotangentEquiv`: the isomorphism of `𝔤` with the cotangent space.
* `Uq.lieCobracket`: the transported cobracket.

## Main results

* `Uq.cotangentEquiv_lie`, `Uq.exists_cotangentEquiv_gen`: the properties of the isomorphism.
* `Uq.lieCobracket_eq_of_values`: a cocycle is determined by its values on `E i` and `F i`.
-/

noncomputable section

open AddMonoidAlgebra LaurentCotangent InfinitesimalTranslation
open scoped TensorProduct

namespace QuantumGroup

namespace Uq

universe u

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ : ℂˣ} {l : ℕ}
  (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hζ : IsPrimitiveRoot (ζ : ℂ) l) {w : List I} (hw : C.IsLongestWord w)

/-- The isomorphism of `𝔤` with the cotangent space of `Z₀` at the identity. -/
def cotangentEquiv :
    Matrix.ToLieAlgebra ℂ C.cartan ≃ₗ[ℂ] (Fin w.length → ℂ) × (I → ℂ) × (Fin w.length → ℂ) :=
  (exists_linearEquiv_cotangent hC hl hodd hd hζ hw).choose

/-- It carries the Lie bracket to the bracket of the cotangent space. -/
theorem cotangentEquiv_lie (a b : Matrix.ToLieAlgebra ℂ C.cartan) :
    cotangentEquiv hC hl hodd hd hζ hw ⁅a, b⁆ =
      linBracket hC hl hodd hd hζ hw (cotangentEquiv hC hl hodd hd hζ hw a)
        (cotangentEquiv hC hl hodd hd hζ hw b) :=
  (exists_linearEquiv_cotangent hC hl hodd hd hζ hw).choose_spec.1 a b

/-- Its values on the generators. -/
theorem exists_cotangentEquiv_gen (i : I) :
    ∃ (r : Fin w.length) (b : ℂ), C.wordRoot w r = Finsupp.single i 1 ∧ b ≠ 0 ∧
      cotangentEquiv hC hl hodd hd hζ hw (CartanMatrix.serreE C.cartan i) =
          rootVec ℂ w (.inl r) ∧
        cotangentEquiv hC hl hodd hd hζ hw (CartanMatrix.serreF C.cartan i) =
            b • rootVec ℂ w (.inr r) ∧
          cotangentEquiv hC hl hodd hd hζ hw (CartanMatrix.serreH C.cartan i) =
            ((ζ : ℂ) / ((l : ℂ) * l * C.d i)) • torusVector ℂ w (Finsupp.single i 1) :=
  (exists_linearEquiv_cotangent hC hl hodd hd hζ hw).choose_spec.2 i

omit [Fintype I] in
/-- A cocycle of `𝔤` with values in `𝔤 ⊗ 𝔤` that has the values of a coboundary on all `E i`,
`F i` is that coboundary. -/
theorem lieCobracket_eq_of_values
    (T : Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ]
      Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan)
    (hT : ∀ a b, T ⁅a, b⁆ = ⁅a, T b⁆ - ⁅b, T a⁆)
    (z : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan)
    (hE : ∀ i, T (CartanMatrix.serreE C.cartan i) = ⁅CartanMatrix.serreE C.cartan i, z⁆)
    (hF : ∀ i, T (CartanMatrix.serreF C.cartan i) = ⁅CartanMatrix.serreF C.cartan i, z⁆)
    (a : Matrix.ToLieAlgebra ℂ C.cartan) : T a = ⁅a, z⁆ := by
  let W : Submodule ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
    { carrier := {a | T a = ⁅a, z⁆}
      add_mem' := fun {a b} (ha : T a = _) (hb : T b = _) => by
        show T (a + b) = _
        rw [map_add, ha, hb, add_lie]
      zero_mem' := by
        show T 0 = _
        rw [map_zero, zero_lie]
      smul_mem' := fun c a (ha : T a = _) => by
        show T (c • a) = _
        rw [map_smul, ha, smul_lie] }
  have hlie : ∀ x ∈ W, ∀ y ∈ W, ⁅x, y⁆ ∈ W := fun x (hx : T x = _) y (hy : T y = _) => by
    show T ⁅x, y⁆ = _
    rw [hT, hx, hy, lie_lie]
  have hW : W = ⊤ := CartanMatrix.serre_eq_top C.cartan W (fun i => by
    rw [show CartanMatrix.serreH C.cartan i =
        ⁅CartanMatrix.serreE C.cartan i, CartanMatrix.serreF C.cartan i⁆ by
      rw [CartanMatrix.serre_lie_E_F, if_pos rfl]]
    exact hlie _ (hE i) _ (hF i)) hE hF hlie
  exact (hW.ge Submodule.mem_top : a ∈ W)

/-- The cobracket of a comultiplication, transported to `𝔤`. -/
def lieCobracket
    (Δ : AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) →ₐ[ℂ]
      AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) ⊗[ℂ]
        AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :
    Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ]
      Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan :=
  TensorProduct.map (cotangentEquiv hC hl hodd hd hζ hw).symm.toLinearMap
      (cotangentEquiv hC hl hodd hd hζ hw).symm.toLinearMap ∘ₗ
    cobracketOf (lin ℂ (Fin w.length) I (Fin w.length)) Δ ∘ₗ
      LaurentCotangent.lift ℂ (Fin w.length) I (Fin w.length) ∘ₗ
        (cotangentEquiv hC hl hodd hd hζ hw).toLinearMap

variable {Δ : AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) →ₐ[ℂ]
      AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) ⊗[ℂ]
        AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))}
  (hε : ∀ f, contractRight (aug ℂ (Fin w.length) I (Fin w.length)).toLinearMap (Δ f) = f)
  (hε' : ∀ f, contractLeft (aug ℂ (Fin w.length) I (Fin w.length)).toLinearMap (Δ f) = f)
include hε hε'

/-- The transported cobracket on the class of any function. -/
theorem lieCobracket_lin
    (f : AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :
    lieCobracket hC hl hodd hd hζ hw Δ
        ((cotangentEquiv hC hl hodd hd hζ hw).symm (lin ℂ (Fin w.length) I (Fin w.length) f)) =
      TensorProduct.map (cotangentEquiv hC hl hodd hd hζ hw).symm.toLinearMap
        (cotangentEquiv hC hl hodd hd hζ hw).symm.toLinearMap
        (cobracketOf (lin ℂ (Fin w.length) I (Fin w.length)) Δ f) := by
  simp only [lieCobracket, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  exact congrArg _ (apply_eq_apply_lift _ (cobracketOf_mul lin_mul Δ hε hε') f).symm

/-- **The transported cobracket is a cocycle.** -/
theorem lieCobracket_lie
    (hP : ∀ f g, Δ ((lCenterBracket hC hl hodd hd hζ hw).bracket f g) =
      (lCenterBracket hC hl hodd hd hζ hw).tensorBracket (Δ f) (Δ g))
    (a b : Matrix.ToLieAlgebra ℂ C.cartan) :
    lieCobracket hC hl hodd hd hζ hw Δ ⁅a, b⁆ =
      ⁅a, lieCobracket hC hl hodd hd hζ hw Δ b⁆ - ⁅b, lieCobracket hC hl hodd hd hζ hw Δ a⁆ := by
  set e := cotangentEquiv hC hl hodd hd hζ hw with he
  set P := lCenterBracket hC hl hodd hd hζ hw with hPdef
  set L := linBracket hC hl hodd hd hζ hw with hLdef
  set s := LaurentCotangent.lift ℂ (Fin w.length) I (Fin w.length) with hs
  have hlin : ∀ x, lin ℂ (Fin w.length) I (Fin w.length) (s (e x)) = e x := fun x => lin_lift _
  have key : ∀ (x : Matrix.ToLieAlgebra ℂ C.cartan)
      (Y : ((Fin w.length → ℂ) × (I → ℂ) × (Fin w.length → ℂ)) ⊗[ℂ]
        ((Fin w.length → ℂ) × (I → ℂ) × (Fin w.length → ℂ))),
      TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap
          (TensorProduct.map (L (e x)) LinearMap.id Y + TensorProduct.map LinearMap.id (L (e x)) Y) =
        ⁅x, TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap Y⁆ := fun x Y => by
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      have hL : ∀ p, e.symm (L (e x) p) = ⁅x, e.symm p⁆ := fun p => by
        rw [LinearEquiv.symm_apply_eq, cotangentEquiv_lie, ← he, ← hLdef,
          LinearEquiv.apply_symm_apply]
      simp [TensorProduct.LieModule.lie_tmul_right, hL]
    | add Y Y' h h' =>
      rw [map_add (TensorProduct.map (L (e x)) LinearMap.id),
        map_add (TensorProduct.map LinearMap.id (L (e x))), add_add_add_comm, map_add, h, h',
        map_add, lie_add]
  conv_lhs =>
    rw [show ⁅a, b⁆ = e.symm (lin ℂ (Fin w.length) I (Fin w.length)
      (P.bracket (s (e a)) (s (e b)))) by
        rw [lin_lCenterBracket, hlin, hlin, ← cotangentEquiv_lie, LinearEquiv.symm_apply_apply]]
  rw [lieCobracket_lin hC hl hodd hd hζ hw hε hε',
    cobracketOf_bracket lin_mul Δ hε hε' P hP (lin_lCenterBracket hC hl hodd hd hζ hw)
      (fun x y => linBracket_swap hC hl hodd hd hζ hw x y), hlin, hlin, ← hLdef, map_sub, key, key]
  rfl

/-- The value on `E i` when `Δ x = x ⊗ z + 1 ⊗ x`. -/
theorem lieCobracket_serreE (i : I)
    (hx : ∀ r, C.wordRoot w r = Finsupp.single i 1 → Δ (rootCoordinate ℂ w (.inl r)) =
      rootCoordinate ℂ w (.inl r) ⊗ₜ single (0, Finsupp.single i 1, 0) 1 +
        1 ⊗ₜ rootCoordinate ℂ w (.inl r)) :
    lieCobracket hC hl hodd hd hζ hw Δ (CartanMatrix.serreE C.cartan i) =
      ((l : ℂ) * l * C.d i / (ζ : ℂ)) •
        (CartanMatrix.serreE C.cartan i ⊗ₜ CartanMatrix.serreH C.cartan i -
          CartanMatrix.serreH C.cartan i ⊗ₜ CartanMatrix.serreE C.cartan i) := by
  obtain ⟨r, b, hr, -, hE, -, hH⟩ := exists_cotangentEquiv_gen hC hl hodd hd hζ hw i
  set e := cotangentEquiv hC hl hodd hd hζ hw
  have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hd0 : (C.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have hα : e.symm (torusVector ℂ w (Finsupp.single i 1)) =
      ((l : ℂ) * l * C.d i / (ζ : ℂ)) • CartanMatrix.serreH C.cartan i := by
    rw [LinearEquiv.symm_apply_eq, map_smul, hH, smul_smul]
    conv_lhs => rw [← one_smul ℂ (torusVector ℂ w (Finsupp.single i 1))]
    congr 1
    have := ζ.ne_zero
    field_simp
  have hx' : e.symm (lin ℂ (Fin w.length) I (Fin w.length) (rootCoordinate ℂ w (.inl r))) =
      CartanMatrix.serreE C.cartan i := by
    rw [LinearEquiv.symm_apply_eq, hE, rootVec]
  rw [← hx', lieCobracket_lin hC hl hodd hd hζ hw hε hε', cobracketOf_apply]
  simp only [quadraticPart, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hx r hr, map_add,
    TensorProduct.map_tmul, lin_one, TensorProduct.zero_tmul, add_zero, TensorProduct.comm_tmul,
    map_sub, lin_single_torus, LinearEquiv.coe_coe]
  rw [hx', hα, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_sub]

/-- The value on `F i` when `Δ y = y ⊗ 1 + z⁻¹ ⊗ y`. -/
theorem lieCobracket_serreF (i : I)
    (hy : ∀ r, C.wordRoot w r = Finsupp.single i 1 → Δ (rootCoordinate ℂ w (.inr r)) =
      rootCoordinate ℂ w (.inr r) ⊗ₜ 1 +
        single (0, -Finsupp.single i 1, 0) 1 ⊗ₜ rootCoordinate ℂ w (.inr r)) :
    lieCobracket hC hl hodd hd hζ hw Δ (CartanMatrix.serreF C.cartan i) =
      ((l : ℂ) * l * C.d i / (ζ : ℂ)) •
        (CartanMatrix.serreF C.cartan i ⊗ₜ CartanMatrix.serreH C.cartan i -
          CartanMatrix.serreH C.cartan i ⊗ₜ CartanMatrix.serreF C.cartan i) := by
  obtain ⟨r, b, hr, hb, -, hF, hH⟩ := exists_cotangentEquiv_gen hC hl hodd hd hζ hw i
  set e := cotangentEquiv hC hl hodd hd hζ hw
  have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hd0 : (C.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have hα : e.symm (torusVector ℂ w (-Finsupp.single i 1)) =
      -(((l : ℂ) * l * C.d i / (ζ : ℂ)) • CartanMatrix.serreH C.cartan i) := by
    rw [show torusVector ℂ w (-Finsupp.single i (1 : ℤ)) =
        -torusVector ℂ w (Finsupp.single i 1) by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext s <;> simp [torusVector]]
    rw [LinearEquiv.symm_apply_eq, map_neg, map_smul, hH, smul_smul]
    conv_lhs => rw [← one_smul ℂ (torusVector ℂ w (Finsupp.single i 1))]
    congr 2
    have := ζ.ne_zero
    field_simp
  have hy' : CartanMatrix.serreF C.cartan i = b • e.symm
      (lin ℂ (Fin w.length) I (Fin w.length) (rootCoordinate ℂ w (.inr r))) := by
    rw [← map_smul, eq_comm, LinearEquiv.symm_apply_eq, hF, rootVec]
  rw [hy', map_smul, lieCobracket_lin hC hl hodd hd hζ hw hε hε', cobracketOf_apply]
  simp only [quadraticPart, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hy r hr, map_add,
    TensorProduct.map_tmul, lin_one, TensorProduct.tmul_zero, zero_add,
    TensorProduct.comm_tmul, map_sub, lin_single_torus, LinearEquiv.coe_coe]
  rw [hα]
  simp only [TensorProduct.neg_tmul, TensorProduct.tmul_neg, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul']
  module

end Uq

end QuantumGroup
