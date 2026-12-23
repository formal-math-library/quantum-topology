import Canon.RepresentationTheory.Hecke.UnequalParameters
import Canon.RepresentationTheory.Hecke.UnequalParameters.Sanity
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.IntervalCases
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.RingTheory.SimpleModule.Rank

noncomputable section

namespace RT.Witnesses.RepresentationTheory.Hecke.UnequalParameters

open SymplecticSpaceOfRank

/-- The permutation-module functor `U ↦ (U → ℂ)`, `e ↦ (f ↦ f ∘ e⁻¹)`, over a finite field `K`:
the functions on the (finite) points of a symplectic space, transported along isometries. -/
def permFunctor (K : Type*) [Field K] [Finite K] (n : ℕ) : ModuleFunctor.{0} K n where
  obj U := U → ℂ
  finiteDimensional U := by
    have : Finite U := Module.finite_of_finite K
    infer_instance
  map e := LinearEquiv.funCongrLeft ℂ ℂ e.toLinearEquiv.toEquiv.symm
  map_refl _ := rfl
  map_trans _ _ := rfl

/-- The permutation-module functor `U ↦ ℂ[U]` on rank-`1` symplectic `𝔽₅`-spaces (symplectic
planes over `𝔽₅`); at the standard plane it is the `25`-dimensional permutation module of
`Sp_2(𝔽₅)`. -/
def permFunctorPlane : ModuleFunctor.{0} (ZMod 5) 1 := permFunctor (ZMod 5) 1

/-- The permutation module of the standard plane `𝔽₅²` is `25`-dimensional. -/
theorem finrank_permFunctorPlane_obj_plane :
    Module.finrank ℂ (permFunctorPlane.obj SymplecticSpaceOfRank.Sanity.plane) = 25 := by
  show Module.finrank ℂ ((Fin 2 → ZMod 5) → ℂ) = 25
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num

open Polynomial

/-- The characteristic polynomial of a symplectic automorphism over `𝔽₂` is palindromic
(`g⁻¹ = J⁻¹ gᵀ J` and `det g = 1`). -/
theorem reverse_charpoly_eq {n : ℕ} (U : SymplecticSpaceOfRank.{0} (ZMod 2) n)
    (g : U ≃ₗ[ZMod 2] U) (hg : g ∈ U.symplecticGroup) :
    (LinearMap.charpoly (g : U →ₗ[ZMod 2] U)).reverse =
      LinearMap.charpoly (g : U →ₗ[ZMod 2] U) := by
  classical
  let b := Module.finBasis (ZMod 2) U
  set A := LinearMap.toMatrix b b (g : U →ₗ[ZMod 2] U) with hAdef
  set J := LinearMap.BilinForm.toMatrix b U.form with hJdef
  have hJ : J.det ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp U.nondegenerate
  have hAJA : A.transpose * J * A = J := by
    rw [hAdef, hJdef, ← LinearMap.BilinForm.toMatrix_comp]
    congr 1
    ext x y
    exact hg x y
  have hdetA : A.det ≠ 0 := by
    intro h0
    apply hJ
    have := congrArg Matrix.det hAJA
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0] at this
    simpa using this.symm
  have hA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdetA)
  have hdet : A.det = 1 := by
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) A.det with h | h
    · exact absurd h hdetA
    · exact h
  have hJu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have hinv : A⁻¹ = J⁻¹ * (A.transpose * J) := by
    rw [Matrix.inv_eq_left_inv]
    simp only [Matrix.mul_assoc] at hAJA ⊢
    rw [hAJA, Matrix.nonsing_inv_mul _ hJu]
  have h1 : A⁻¹.charpoly = A.charpoly := by
    rw [hinv, Matrix.charpoly_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hJu,
      Matrix.mul_one, Matrix.charpoly_transpose]
  rw [Matrix.charpoly_inv A hA, hdet] at h1
  rw [← LinearMap.charpoly_toMatrix _ b, ← hAdef, Matrix.reverse_charpoly, ← h1]
  simp [CharTwo.neg_eq]

/-- A monic palindromic separable quartic over `𝔽₂` is `X⁴ + X³ + X² + X + 1`. -/
theorem eq_of_reverse_eq (p : (ZMod 2)[X]) (hm : p.Monic) (hd : p.natDegree = 4)
    (hr : p.reverse = p) (hs : p.Separable) : p = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 := by
  have hc : ∀ i, p.coeff i = p.coeff (revAt 4 i) := fun i ↦ by
    rw [← hd, ← coeff_reverse, hr]
  have h4 : p.coeff 4 = 1 := hd ▸ hm.coeff_natDegree
  have h0 : p.coeff 0 = 1 := by rw [hc 0]; exact h4
  have h31 : p.coeff 3 = p.coeff 1 := hc 3
  have hp : p = C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X ^ 2 +
      C (p.coeff 3) * X ^ 3 + C (p.coeff 4) * X ^ 4 := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow p]
    simp [hd, Finset.sum_range_succ]
  obtain ⟨a, ha⟩ : ∃ a, p.coeff 1 = a := ⟨_, rfl⟩
  obtain ⟨c, hc2⟩ : ∃ c, p.coeff 2 = c := ⟨_, rfl⟩
  rw [h0, h31, ha, hc2, h4] at hp
  subst hp
  clear hc h4 h0 h31 ha hc2 hr hm
  have key : ∀ q : (ZMod 2)[X], q.Separable → q.IsRoot 1 → q.derivative.IsRoot 1 → False :=
    fun q hq h1 h2 ↦ by
      obtain ⟨u, v, huv⟩ := hq
      have := congrArg (eval 1) huv
      simp [h1.eq_zero, h2.eq_zero] at this
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  obtain rfl | rfl := h01 a <;> obtain rfl | rfl := h01 c
  · exact (key _ hs (by simp; decide) (by simp; decide)).elim
  · exfalso
    have h0 : derivative (C (1 : ZMod 2) + C 0 * X + C 1 * X ^ 2 + C 0 * X ^ 3 + C 1 * X ^ 4)
        = 0 := by
      have h3 : (C 3 : (ZMod 2)[X]) = 1 := by rw [show (3 : ZMod 2) = 1 by decide, map_one]
      simp
      rw [h3, CharTwo.add_self_eq_zero]
      simp
    rw [Polynomial.Separable, h0, isCoprime_zero_right] at hs
    have := natDegree_eq_zero_of_isUnit hs
    omega
  · exact (key _ hs (by simp; decide) (by simp; decide)).elim
  · simp
    ring

variable {n : ℕ} (U : SymplecticSpaceOfRank.{0} (ZMod 2) n)

/-- A regular semisimple element of `Sp₄(𝔽₂)` has characteristic polynomial
`X⁴ + X³ + X² + X + 1` (a Coxeter element). -/
theorem charpoly_eq_of_isRegularSemisimple (hn : n = 2) {g : U ≃ₗ[ZMod 2] U}
    (hg : g ∈ U.symplecticGroup) (hr : U.IsRegularSemisimple g) :
    LinearMap.charpoly (g : U →ₗ[ZMod 2] U) = X ^ 4 + X ^ 3 + X ^ 2 + X + 1 :=
  eq_of_reverse_eq _ (LinearMap.charpoly_monic _)
    (by rw [LinearMap.charpoly_natDegree, U.finrank_eq, hn]) (reverse_charpoly_eq U g hg) hr

/-- A regular semisimple element of `Sp₄(𝔽₂)` has order dividing `5`. -/
theorem iterate_five_of_isRegularSemisimple (hn : n = 2) {g : U ≃ₗ[ZMod 2] U}
    (hg : g ∈ U.symplecticGroup) (hr : U.IsRegularSemisimple g) (x : U) : g^[5] x = x := by
  have h := LinearMap.aeval_self_charpoly (g : U →ₗ[ZMod 2] U)
  rw [charpoly_eq_of_isRegularSemisimple U hn hg hr] at h
  have hX : (X ^ 5 - 1 : (ZMod 2)[X]) = (X - 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by ring
  have h5 := congrArg (aeval (g : U →ₗ[ZMod 2] U)) hX
  rw [map_mul, h, mul_zero, map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at h5
  have := LinearMap.congr_fun h5 x
  rwa [Module.End.pow_apply] at this

/-- A regular semisimple element of `Sp₄(𝔽₂)` fixes no nonzero vector. -/
theorem eq_zero_of_apply_eq_self (hn : n = 2) {g : U ≃ₗ[ZMod 2] U}
    (hg : g ∈ U.symplecticGroup) (hr : U.IsRegularSemisimple g) {x : U} (hx : g x = x) :
    x = 0 := by
  by_contra hx0
  have h := LinearMap.aeval_self_charpoly (g : U →ₗ[ZMod 2] U)
  rw [charpoly_eq_of_isRegularSemisimple U hn hg hr] at h
  have hev : Module.End.HasEigenvector (g : U →ₗ[ZMod 2] U) 1 x :=
    Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hx), hx0⟩
  have := Module.End.aeval_apply_of_hasEigenvector (p := X ^ 4 + X ^ 3 + X ^ 2 + X + 1) hev
  rw [h, LinearMap.zero_apply] at this
  apply hx0
  have h1 : eval 1 (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]) = 1 := by simp; decide
  rw [h1, one_smul] at this
  exact this.symm

/-- A regular semisimple element of `Sp₄(𝔽₂)` lies in no proper parabolic subgroup: a
nonzero stable subspace `W` would carry a fixed-point-free action of order `5`, so
`|W| = 2^d ≡ 1 (mod 5)`, forcing `W = U`, which is not isotropic. -/
theorem not_isInProperParabolic (hn : n = 2) {g : U ≃ₗ[ZMod 2] U}
    (hg : g ∈ U.symplecticGroup) (hr : U.IsRegularSemisimple g) : ¬ U.IsInProperParabolic g := by
  classical
  rintro ⟨W, hW0, hiso, hgW⟩
  have : Finite U := Module.finite_of_finite (ZMod 2)
  have : Fintype U := Fintype.ofFinite U
  let f : Function.End W := fun w ↦ ⟨g w, hgW w w.2⟩
  have hf : f ^ 5 ^ 1 = 1 := by
    funext w
    exact Subtype.ext (iterate_five_of_isRegularSemisimple U hn hg hr w.1)
  have hmod := Equiv.Perm.card_fixedPoints_modEq (p := 5) (n := 1) hf
  have hfix : Fintype.card (Function.fixedPoints f) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨0, Subtype.ext (by simp [f])⟩, fun y ↦ Subtype.ext (Subtype.ext ?_)⟩
    exact eq_zero_of_apply_eq_self U hn hg hr (congrArg Subtype.val y.2)
  have hcard : Fintype.card W = 2 ^ Module.finrank (ZMod 2) W := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card]
  have hle : Module.finrank (ZMod 2) W ≤ 4 := by
    have := Submodule.finrank_le W
    have h2 := U.finrank_eq
    omega
  have hne0 : Module.finrank (ZMod 2) W ≠ 0 := fun h ↦ hW0 (Submodule.finrank_eq_zero.mp h)
  have hne4 : Module.finrank (ZMod 2) W ≠ 4 := by
    intro h4
    have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h4, U.finrank_eq, hn])
    have : Nontrivial U := Module.nontrivial_of_finrank_pos (by rw [U.finrank_eq]; omega)
    obtain ⟨x, hx⟩ := exists_ne (0 : U)
    exact hx (U.nondegenerate.1 x fun y ↦ hiso x (htop ▸ trivial) y (htop ▸ trivial))
  rw [hfix, hcard] at hmod
  interval_cases h : Module.finrank (ZMod 2) W <;> simp_all [Nat.ModEq]

/-- The sign line of a finite set `X` (a model of `Λ^top ℂ[X]`): the functions `f` on the
orderings `σ : Fin |X| ≃ X` with `f (τ.trans σ) = sign τ · f σ`. -/
def signLine (X : Type) [Finite X] : Submodule ℂ ((Fin (Nat.card X) ≃ X) → ℂ) where
  carrier := {f | ∀ (τ : Equiv.Perm (Fin (Nat.card X))) σ,
    f (τ.trans σ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) * f σ}
  add_mem' {f g} hf hg τ σ := by simp only [Pi.add_apply, hf τ σ, hg τ σ]; ring
  zero_mem' τ σ := by simp
  smul_mem' c f hf τ σ := by simp only [Pi.smul_apply, smul_eq_mul, hf τ σ]; ring

theorem mem_signLine {X : Type} [Finite X] (f : (Fin (Nat.card X) ≃ X) → ℂ) :
    f ∈ signLine X ↔ ∀ (τ : Equiv.Perm (Fin (Nat.card X))) σ,
      f (τ.trans σ) = ((Equiv.Perm.sign τ : ℤ) : ℂ) * f σ := Iff.rfl

/-- Transport of sign lines along a bijection. -/
def signLineMap {X Y : Type} [Finite X] [Finite Y] (φ : X ≃ Y) : signLine X →ₗ[ℂ] signLine Y where
  toFun f := ⟨fun σ ↦ f.1 ((finCongr (Nat.card_congr φ)).trans (σ.trans φ.symm)),
    (mem_signLine _).mpr fun τ σ ↦ by
      have key := (mem_signLine _).mp f.2
        ((((finCongr (Nat.card_congr φ)).symm).symm.trans τ).trans
          (finCongr (Nat.card_congr φ)).symm)
        ((finCongr (Nat.card_congr φ)).trans (σ.trans φ.symm))
      rw [Equiv.Perm.sign_symm_trans_trans] at key
      rw [← key]
      congr 1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Transport of sign lines along a bijection, as a linear isomorphism. -/
def signLineEquiv {X Y : Type} [Finite X] [Finite Y] (φ : X ≃ Y) : signLine X ≃ₗ[ℂ] signLine Y :=
  LinearEquiv.ofLinearMap (f := signLineMap φ) (g := signLineMap φ.symm)
    (LinearMap.ext fun f ↦ Subtype.ext (funext fun σ ↦ congrArg f.1 (Equiv.ext fun i ↦ by simp)))
    (LinearMap.ext fun f ↦ Subtype.ext (funext fun σ ↦ congrArg f.1 (Equiv.ext fun i ↦ by simp)))

/-- A sign line is a line. -/
def signLineEquivC (X : Type) [Finite X] : signLine X ≃ₗ[ℂ] ℂ where
  toFun f := f.1 (Finite.equivFin X).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨fun σ ↦ ((Equiv.Perm.sign (σ.trans (Finite.equivFin X)) : ℤ) : ℂ) * c,
    (mem_signLine _).mpr fun τ σ ↦ by
      rw [Equiv.trans_assoc, Equiv.Perm.sign_trans]
      push_cast
      ring⟩
  left_inv f := Subtype.ext (funext fun σ ↦ by
    have := (mem_signLine _).mp f.2 (σ.trans (Finite.equivFin X)) (Finite.equivFin X).symm
    rw [show (σ.trans (Finite.equivFin X)).trans (Finite.equivFin X).symm = σ by ext; simp]
      at this
    exact this.symm)
  right_inv c := by simp

theorem finrank_signLine (X : Type) [Finite X] : Module.finrank ℂ (signLine X) = 1 := by
  rw [(signLineEquivC X).finrank_eq, Module.finrank_self]

/-- For a representation acting by scalars, subrepresentations are subspaces. -/
def subrepOrderIso {G E : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ G E) (c : G → ℂ) (h : ∀ g, ρ g = c g • LinearMap.id) :
    Subrepresentation ρ ≃o Submodule ℂ E where
  toFun σ := σ.toSubmodule
  invFun p := ⟨p, fun g ⦃v⦄ hv ↦ by rw [h g]; exact p.smul_mem (c g) hv⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- A representation on a line acting by scalars is irreducible. -/
theorem isIrreducible_of_scalar {G E : Type*} [Group G] [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ G E) (c : G → ℂ) (h : ∀ g, ρ g = c g • LinearMap.id)
    (hE : Module.finrank ℂ E = 1) : ρ.IsIrreducible := by
  show IsSimpleOrder (Subrepresentation ρ)
  rw [(subrepOrderIso ρ c h).isSimpleOrder_iff, ← isSimpleModule_iff,
    isSimpleModule_iff_finrank_eq_one]
  exact hE

/-- The quadratic forms `Q` on `U` polarising to `ω` (`Q(x + y) = Q x + Q y + ω(x, y)`) of minus
type, i.e. with exactly `2^(2n-1) - 2^(n-1)` zeros. For `n = 2` there are six of them, and
`Sp₄(𝔽₂) ≅ S₆` acts on them as `S₆` on six letters. -/
@[ext]
structure MinusForm where
  /-- The quadratic form. -/
  toFun : U → ZMod 2
  polar : ∀ x y, toFun (x + y) = toFun x + toFun y + U.form x y
  card_zeros : Nat.card {x // toFun x = 0} = 2 ^ (2 * n - 1) - 2 ^ (n - 1)

instance : Finite (MinusForm U) := by
  have : Finite U := Module.finite_of_finite (ZMod 2)
  exact Finite.of_injective MinusForm.toFun fun _ _ h ↦ MinusForm.ext h

noncomputable instance : Fintype (MinusForm U) := Fintype.ofFinite _

noncomputable instance : DecidableEq (MinusForm U) := Classical.decEq _

/-- Transport of minus-type forms along an isometry, `Q ↦ Q ∘ e⁻¹`. -/
def MinusForm.map {U U' : SymplecticSpaceOfRank.{0} (ZMod 2) n}
    (e : U.form.IsometryEquiv U'.form) : MinusForm U ≃ MinusForm U' where
  toFun Q :=
    { toFun := fun x ↦ Q.toFun (e.toLinearEquiv.symm x)
      polar := fun x y ↦ by
        have hiso : ∀ a b, U'.form (e.toLinearEquiv a) (e.toLinearEquiv b) = U.form a b :=
          e.map_app'
        show Q.toFun (e.toLinearEquiv.symm (x + y)) = Q.toFun (e.toLinearEquiv.symm x) +
          Q.toFun (e.toLinearEquiv.symm y) + U'.form x y
        rw [map_add, Q.polar, ← hiso, e.toLinearEquiv.apply_symm_apply,
          e.toLinearEquiv.apply_symm_apply]
      card_zeros := by
        rw [← Q.card_zeros]
        exact Nat.card_congr (e.toLinearEquiv.symm.toEquiv.subtypeEquiv fun _ ↦ Iff.rfl) }
  invFun Q :=
    { toFun := fun x ↦ Q.toFun (e.toLinearEquiv x)
      polar := fun x y ↦ by
        have hiso : ∀ a b, U'.form (e.toLinearEquiv a) (e.toLinearEquiv b) = U.form a b :=
          e.map_app'
        show Q.toFun (e.toLinearEquiv (x + y)) = Q.toFun (e.toLinearEquiv x) +
          Q.toFun (e.toLinearEquiv y) + U.form x y
        rw [map_add, Q.polar, hiso]
      card_zeros := by
        rw [← Q.card_zeros]
        exact Nat.card_congr (e.toLinearEquiv.toEquiv.subtypeEquiv fun _ ↦ Iff.rfl) }
  left_inv Q := MinusForm.ext (funext fun x ↦ by
    show Q.toFun (e.toLinearEquiv.symm (e.toLinearEquiv x)) = _
    rw [LinearEquiv.symm_apply_apply])
  right_inv Q := MinusForm.ext (funext fun x ↦ by
    show Q.toFun (e.toLinearEquiv (e.toLinearEquiv.symm x)) = _
    rw [LinearEquiv.apply_symm_apply])

/-- The functor `U ↦ Λ^top ℂ[MinusForm U]`, the sign line of the set of minus-type quadratic
forms of `U`, on symplectic `𝔽₂`-spaces of rank `n`. -/
def thetaFunctor (n : ℕ) : ModuleFunctor.{0} (ZMod 2) n where
  obj U := signLine (MinusForm U)
  map e := signLineEquiv (MinusForm.map e)
  map_refl _ := LinearEquiv.ext fun f ↦
    Subtype.ext (funext fun _ ↦ congrArg f.1 (Equiv.ext fun _ ↦ rfl))
  map_trans _ _ := LinearEquiv.ext fun f ↦
    Subtype.ext (funext fun _ ↦ congrArg f.1 (Equiv.ext fun _ ↦ rfl))

/-- `g ∈ Sp(U)` acts on the sign line by the sign of its permutation of the minus-type
forms. -/
theorem thetaFunctor_rep_eq (g : U.symplecticGroup) :
    (thetaFunctor n).rep U g = ((Equiv.Perm.sign
      (MinusForm.map (⟨g.1, g.2⟩ : U.form.IsometryEquiv U.form)) : ℤ) : ℂ) •
      LinearMap.id := by
  set φ := MinusForm.map (⟨g.1, g.2⟩ : U.form.IsometryEquiv U.form)
  refine LinearMap.ext fun f ↦ Subtype.ext (funext fun σ ↦ ?_)
  change f.1 ((finCongr (Nat.card_congr φ)).trans (σ.trans φ.symm)) = _
  have key := (mem_signLine _).mp f.2 ((σ.symm.symm.trans φ.symm).trans σ.symm) σ
  rw [Equiv.Perm.sign_symm_trans_trans, Equiv.Perm.sign_symm] at key
  rw [show (finCongr (Nat.card_congr φ)).trans (σ.trans φ.symm) =
      ((σ.symm.symm.trans φ.symm).trans σ.symm).trans σ by ext; simp, key]
  rfl

/-- A regular semisimple element of `Sp₄(𝔽₂)` permutes the minus-type forms evenly (its
order divides `5`). -/
theorem sign_map_eq_one (hn : n = 2) (g : U.symplecticGroup) (hr : U.IsRegularSemisimple g.1) :
    Equiv.Perm.sign (MinusForm.map (⟨g.1, g.2⟩ : U.form.IsometryEquiv U.form)) = 1 := by
  set φ := MinusForm.map (⟨g.1, g.2⟩ : U.form.IsometryEquiv U.form)
  have hit : ∀ k (Q : MinusForm U) x, (φ^[k] Q).toFun x = Q.toFun (g.1.symm^[k] x) := by
    intro k
    induction k with
    | zero => intro Q x; rfl
    | succ k ih =>
      intro Q x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
      exact ih Q _
  have hsymm : ∀ x, g.1.symm^[5] x = x := fun x ↦ by
    conv_lhs => rw [← iterate_five_of_isRegularSemisimple U hn g.2 hr x]
    exact Function.LeftInverse.iterate (fun y ↦ g.1.symm_apply_apply y) 5 x
  have h5 : φ ^ 5 = 1 := by
    ext Q x
    rw [Equiv.Perm.coe_pow, hit, hsymm]
    rfl
  have := congrArg Equiv.Perm.sign h5
  rw [map_pow, map_one] at this
  rcases Int.units_eq_one_or (Equiv.Perm.sign φ) with h | h
  · exact h
  · rw [h] at this
    exact absurd this (by decide)

/-- **Lusztig's `D₁` over `𝔽₂`.** For `k = 1` and `K = 𝔽₂` (so `Sp(U) = Sp₄(𝔽₂) ≅ S₆`), the
functor `U ↦ Λ^top ℂ[MinusForm U]` is a functorial unipotent cuspidal module: each `D₁(U)` is a
line on which `Sp(U)` acts by the sign of its permutation of the six minus-type quadratic forms,
the sign character of `S₆`, which is the unipotent cuspidal character `θ₁₀` of `Sp₄(2)`
(degree `q(q-1)²/2 = 1`). Regular semisimple elements are Coxeter elements of order `5`, so the
character is `1` on them and no proper parabolic contains one.
See more: Lusztig, *Hecke algebras with unequal parameters*, §0.5 (`D_k`, here `k = 1`, `q = 2`).
Catalogue: rt-con-functorial-unipotent-cuspidal-module-symplectic-groups. -/
def thetaTen : FunctorialUnipotentCuspidalModule.{0} (ZMod 2) 1 where
  toFunctor := thetaFunctor (1 ^ 2 + 1)
  isUnipotentCuspidal U := by
    have hn : 1 ^ 2 + 1 = 2 := by norm_num
    refine ⟨isIrreducible_of_scalar _ _ (thetaFunctor_rep_eq U) (finrank_signLine _), ?_, ?_⟩
    · intro s _
      refine ⟨1, fun t _ ht ↦ ?_⟩
      rw [thetaFunctor_rep_eq, map_smul, LinearMap.trace_id, sign_map_eq_one U hn t ht]
      change (((1 : ℤˣ) : ℤ) : ℂ) • (Module.finrank ℂ (signLine (MinusForm U)) : ℂ) = _
      rw [finrank_signLine]
      simp
    · intro s hs hp
      exact (not_isInProperParabolic U hn s.2 hs hp).elim

/-- The form `ω(x, y) = x₀y₂ + x₁y₃ + x₂y₀ + x₃y₁` on `𝔽₂⁴`. -/
def form4 : LinearMap.BilinForm (ZMod 2) (Fin 4 → ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (fun x y ↦ x 0 * y 2 + x 1 * y 3 + x 2 * y 0 + x 3 * y 1)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

@[simp]
theorem form4_apply (x y : Fin 4 → ZMod 2) :
    form4 x y = x 0 * y 2 + x 1 * y 3 + x 2 * y 0 + x 3 * y 1 := rfl

/-- The standard symplectic space `𝔽₂⁴` of rank `2`. -/
abbrev space4 : SymplecticSpaceOfRank.{0} (ZMod 2) 2 where
  carrier := Fin 4 → ZMod 2
  form := form4
  isAlt := by
    intro x
    simp only [form4_apply]
    linear_combination (x 0 * x 2 + x 1 * x 3) * (CharTwo.two_eq_zero (R := ZMod 2))
  nondegenerate := by
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have h0 := hx ![0, 0, 1, 0]
      have h1 := hx ![0, 0, 0, 1]
      have h2 := hx ![1, 0, 0, 0]
      have h3 := hx ![0, 1, 0, 0]
      simp at h0 h1 h2 h3
      ext i; fin_cases i <;> simp [h0, h1, h2, h3]
    · have h0 := hy ![0, 0, 1, 0]
      have h1 := hy ![0, 0, 0, 1]
      have h2 := hy ![1, 0, 0, 0]
      have h3 := hy ![0, 1, 0, 0]
      simp at h0 h1 h2 h3
      ext i; fin_cases i <;> simp [h0, h1, h2, h3]
  finrank_eq := by simp

/-- The quadratic form `Q_a(x) = Σ aᵢxᵢ + x₀x₂ + x₁x₃`, which polarises to `ω`. -/
def qf (a x : Fin 4 → ZMod 2) : ZMod 2 :=
  a 0 * x 0 + a 1 * x 1 + a 2 * x 2 + a 3 * x 3 + x 0 * x 2 + x 1 * x 3

theorem qf_polar (a x y : Fin 4 → ZMod 2) : qf a (x + y) = qf a x + qf a y + form4 x y := by
  simp only [qf, form4_apply, Pi.add_apply]
  ring

/-- Every form polarising to `ω` on `𝔽₂⁴` is some `Q_a`. -/
theorem minusForm_apply (Q : MinusForm space4) (x : Fin 4 → ZMod 2) :
    Q.toFun x = qf (fun i ↦ Q.toFun (Pi.single i 1)) x := by
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have h0 : Q.toFun 0 = 0 := by
    have := Q.polar 0 0
    simpa using this
  have hs : ∀ (c : ZMod 2) (i : Fin 4),
      Q.toFun (c • Pi.single i 1) = c * Q.toFun (Pi.single i 1) := by
    intro c i
    rcases h01 c with rfl | rfl <;> simp [h0]
  have hx : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 + x 2 • Pi.single 2 1 +
      x 3 • Pi.single 3 1 := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hx]
  rw [Q.polar, Q.polar, Q.polar, hs, hs, hs, hs]
  simp [qf]
  ring

/-- Among the `Q_a` with `a₀ = 0`, exactly `a = (0, 1, 0, 1)` and `a = (0, 1, 1, 1)` have
six zeros (are of minus type). -/
theorem qf_classify : ∀ a : Fin 4 → ZMod 2, a 0 = 0 → Fintype.card {x // qf a x = 0} = 6 →
    a = ![0, 1, 0, 1] ∨ a = ![0, 1, 1, 1] := by
  decide

/-- The minus-type form `Q_{(0,1,0,1)}`. -/
def minusQ₁ : MinusForm space4 where
  toFun := qf ![0, 1, 0, 1]
  polar := qf_polar _
  card_zeros := by rw [Nat.card_eq_fintype_card]; decide

/-- The minus-type form `Q_{(0,1,1,1)}`. -/
def minusQ₂ : MinusForm space4 where
  toFun := qf ![0, 1, 1, 1]
  polar := qf_polar _
  card_zeros := by rw [Nat.card_eq_fintype_card]; decide

/-- The transvection `x ↦ x + ω(x, e₀) e₀ = (x₀ + x₂, x₁, x₂, x₃)` of `𝔽₂⁴`. -/
def transv : (Fin 4 → ZMod 2) ≃ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun x := ![x 0 + x 2, x 1, x 2, x 3]
  invFun x := ![x 0 + x 2, x 1, x 2, x 3]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  left_inv x := by ext i; fin_cases i <;> simp [add_assoc, CharTwo.add_self_eq_zero]
  right_inv x := by ext i; fin_cases i <;> simp [add_assoc, CharTwo.add_self_eq_zero]

theorem transv_mem : (transv : space4 ≃ₗ[ZMod 2] space4) ∈ space4.symplecticGroup := by
  intro x y
  change form4 ![x 0 + x 2, x 1, x 2, x 3] ![y 0 + y 2, y 1, y 2, y 3] = form4 x y
  simp only [form4_apply, Matrix.cons_val]
  simp
  linear_combination (x 2 * y 2) * (CharTwo.two_eq_zero (R := ZMod 2))

theorem qf_transv (a x : Fin 4 → ZMod 2) :
    qf a ![x 0 + x 2, x 1, x 2, x 3] = qf a x + (a 0 + 1) * x 2 := by
  have hx2 : x 2 * x 2 = x 2 := by
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (x 2) with h | h <;> simp [h]
  simp [qf]
  linear_combination hx2

/-- The transvection permutes the six minus-type forms of `𝔽₂⁴` by a transposition: it swaps
`Q_{(0,1,0,1)}` and `Q_{(0,1,1,1)}` and fixes the four forms with `Q(e₀) = 1`. -/
theorem map_transv_eq_swap :
    MinusForm.map (⟨transv, transv_mem⟩ : space4.form.IsometryEquiv space4.form) =
      Equiv.swap minusQ₁ minusQ₂ := by
  have hmap : ∀ Q : MinusForm space4, ∀ x,
      (MinusForm.map (⟨transv, transv_mem⟩ : space4.form.IsometryEquiv space4.form) Q).toFun x =
        Q.toFun ![x 0 + x 2, x 1, x 2, x 3] := fun _ _ ↦ rfl
  have h12 : minusQ₁ ≠ minusQ₂ := fun h ↦ by
    have := congrFun (congrArg MinusForm.toFun h) ![0, 0, 1, 0]
    revert this
    decide
  ext1 Q
  set a : Fin 4 → ZMod 2 := fun i ↦ Q.toFun (Pi.single i 1) with ha
  have hQ : Q.toFun = qf a := funext (minusForm_apply Q)
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (a 0) with h | h
  · have hc := Q.card_zeros
    rw [hQ, Nat.card_eq_fintype_card] at hc
    rcases qf_classify a h hc with h' | h'
    · have hQ1 : Q = minusQ₁ := MinusForm.ext (hQ.trans (congrArg qf h'))
      subst hQ1
      rw [Equiv.swap_apply_left]
      exact MinusForm.ext (funext fun x ↦ by
        rw [hmap]
        show qf ![0, 1, 0, 1] _ = qf ![0, 1, 1, 1] x
        rw [qf_transv]
        simp [qf]
        ring)
    · have hQ2 : Q = minusQ₂ := MinusForm.ext (hQ.trans (congrArg qf h'))
      subst hQ2
      rw [Equiv.swap_apply_right]
      exact MinusForm.ext (funext fun x ↦ by
        rw [hmap]
        show qf ![0, 1, 1, 1] _ = qf ![0, 1, 0, 1] x
        rw [qf_transv]
        simp [qf]
        linear_combination x 2 * (CharTwo.two_eq_zero (R := ZMod 2)))
  · have hne : ∀ Q' : MinusForm space4, Q'.toFun (Pi.single 0 1) = 0 → Q ≠ Q' :=
      fun Q' hQ' hQQ' ↦ by
        subst hQQ'
        rw [ha] at h
        simp only at h
        rw [hQ'] at h
        exact absurd h (by decide)
    rw [Equiv.swap_apply_of_ne_of_ne (hne _ (by decide)) (hne _ (by decide))]
    exact MinusForm.ext (funext fun x ↦ by
      rw [hmap, hQ, qf_transv, h, show (1 : ZMod 2) + 1 = 0 by decide, zero_mul, add_zero])

/-- **`D₁` is the sign character, not the trivial one.** On the standard space `𝔽₂⁴` the
transvection `x ↦ x + ω(x, e₀) e₀` acts on `D₁(𝔽₂⁴)` by `-1`, as a transposition of `S₆` does
under the sign character `θ₁₀`. -/
theorem thetaTen_rep_transv :
    thetaTen.toFunctor.rep space4 ⟨transv, transv_mem⟩ = -LinearMap.id := by
  change (thetaFunctor 2).rep space4 ⟨transv, transv_mem⟩ = _
  rw [thetaFunctor_rep_eq]
  change ((Equiv.Perm.sign (MinusForm.map
    (⟨transv, transv_mem⟩ : space4.form.IsometryEquiv space4.form)) : ℤ) : ℂ) • _ = _
  rw [map_transv_eq_swap, Equiv.Perm.sign_swap (fun h ↦ by
    have := congrFun (congrArg MinusForm.toFun h) ![0, 0, 1, 0]
    revert this
    decide)]
  simp
  rfl

end RT.Witnesses.RepresentationTheory.Hecke.UnequalParameters

