import Canon.RingTheory.WittVector.Big.HopfRing
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.WittVector.Basic

noncomputable section

open CategoryTheory Coalgebra TensorProduct AddMonoidAlgebra

attribute [-simp] LaurentPolynomial.single_eq_C_mul_T

namespace HopfRing

/-- The identity of coefficients `ℤ[ℤ] ≃ ℤ[(ℤ, ·)]`, from the additive to the multiplicative
monoid algebra of `ℤ`. -/
def toMulAlg : AddMonoidAlgebra ℤ ℤ ≃ₗ[ℤ] MonoidAlgebra ℤ ℤ :=
  (AddMonoidAlgebra.coeffLinearEquiv ℤ).trans (MonoidAlgebra.coeffLinearEquiv ℤ).symm

/-- The product `[a] ∘ [b] = [ab]` on `ℤ[ℤ]`, the multiplication of `ℤ[(ℤ, ·)]`. -/
def intCirc : AddMonoidAlgebra ℤ ℤ →ₗ[ℤ] AddMonoidAlgebra ℤ ℤ →ₗ[ℤ] AddMonoidAlgebra ℤ ℤ :=
  ((LinearMap.mul ℤ (MonoidAlgebra ℤ ℤ)).compl₁₂ toMulAlg.toLinearMap
    toMulAlg.toLinearMap).compr₂ toMulAlg.symm.toLinearMap

lemma intCirc_apply (x y : AddMonoidAlgebra ℤ ℤ) :
    intCirc x y = toMulAlg.symm (toMulAlg x * toMulAlg y) := rfl

@[simp] lemma intCirc_single (a b r s : ℤ) :
    intCirc (single a r) (single b s) = single (a * b) (r * s) := by
  rw [intCirc_apply]
  exact congrArg toMulAlg.symm (MonoidAlgebra.single_mul_single a b r s)

lemma comul_single_int (a r : ℤ) :
    comul (R := ℤ) (single a r : AddMonoidAlgebra ℤ ℤ) = single a 1 ⊗ₜ single a r := by
  simp

/-- `intCirc` is comultiplicative: `Δ(x ∘ y) = Σ (x' ∘ y') ⊗ (x'' ∘ y'')`. -/
lemma intCirc_comul (x y : AddMonoidAlgebra ℤ ℤ) : comul (R := ℤ) (intCirc x y) =
    map (lift intCirc) (lift intCirc) (tensorTensorTensorComm ℤ _ _ _ _ (comul x ⊗ₜ comul y)) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, add_tmul, hx, hx']
  | single a r =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, tmul_add, hy, hy']
    | single b s => simp

/-- `intCirc` is counital: `ε(x ∘ y) = ε(x) ε(y)`. -/
lemma intCirc_counit (x y : AddMonoidAlgebra ℤ ℤ) :
    counit (R := ℤ) (intCirc x y) = counit x * counit y := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, add_mul, hx, hx']
  | single a r =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']
    | single b s => simp

/-- The unit `[1]` of `intCirc` is group-like. -/
lemma isGroupLikeElem_intCircOne : IsGroupLikeElem ℤ (single 1 1 : AddMonoidAlgebra ℤ ℤ) :=
  isGroupLikeElem_single_one 1

/-- `intCirc` is associative. -/
lemma intCirc_assoc (x y z : AddMonoidAlgebra ℤ ℤ) :
    intCirc (intCirc x y) z = intCirc x (intCirc y z) := by
  simp only [intCirc_apply, LinearEquiv.apply_symm_apply, mul_assoc]

/-- `[1] ∘ x = x`. -/
lemma intCircOne_circ (x : AddMonoidAlgebra ℤ ℤ) : intCirc (single 1 1) x = x := by
  rw [intCirc_apply, show toMulAlg (single 1 1) = 1 from rfl, one_mul,
    LinearEquiv.symm_apply_apply]

/-- `x ∘ [1] = x`. -/
lemma intCirc_circOne (x : AddMonoidAlgebra ℤ ℤ) : intCirc x (single 1 1) = x := by
  rw [intCirc_apply, show toMulAlg (single 1 1) = 1 from rfl, mul_one,
    LinearEquiv.symm_apply_apply]

/-- Left distributivity of `intCirc`: `x ∘ (y * z) = Σ (x' ∘ y) * (x'' ∘ z)`. -/
lemma intCirc_mul (x y z : AddMonoidAlgebra ℤ ℤ) :
    intCirc x (y * z) = LinearMap.mul' ℤ _ (map (intCirc.flip y) (intCirc.flip z) (comul x)) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | single a r =>
    rw [comul_single_int, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.flip_apply,
      LinearMap.flip_apply]
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [add_mul, map_add, hy, hy']
    | single b s =>
      induction z using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add z z' hz hz' => simp only [mul_add, map_add, hz, hz']
      | single c t => simp [single_mul_single, mul_add, mul_comm, mul_left_comm]

/-- Right distributivity of `intCirc`: `(x * y) ∘ z = Σ (x ∘ z') * (y ∘ z'')`. -/
lemma mul_intCirc (x y z : AddMonoidAlgebra ℤ ℤ) :
    intCirc (x * y) z = LinearMap.mul' ℤ _ (map (intCirc x) (intCirc y) (comul z)) := by
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | single c t =>
    rw [comul_single_int, TensorProduct.map_tmul, LinearMap.mul'_apply]
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x x' hx hx' => simp only [add_mul, map_add, LinearMap.add_apply, hx, hx']
    | single a r =>
      induction y using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add y y' hy hy' => simp only [mul_add, map_add, LinearMap.add_apply, hy, hy']
      | single b s => simp [single_mul_single, mul_add, mul_comm, mul_left_comm]

/-- The Hopf ring `ℤ[ℤ]`, `[a] ∘ [b] = [ab]`, unit `[1]` (Ravenel–Wilson's ring-ring `k[S]` for
`k = S = ℤ`).
Catalogue: ht-def-hopf-ring. -/
def intGroupRing : HopfRing ℤ (AddMonoidAlgebra ℤ ℤ) where
  circ := intCirc
  circOne := single 1 1
  comul_circ := intCirc_comul
  counit_circ := intCirc_counit
  isGroupLikeElem_circOne := isGroupLikeElem_intCircOne
  circ_assoc := intCirc_assoc
  circOne_circ := intCircOne_circ
  circ_circOne := intCirc_circOne
  circ_mul := intCirc_mul
  mul_circ := mul_intCirc

/-- Test (the Hopf ring `k[S]` of a ring `S`, for `k = S = ℤ`): the group ring `ℤ[ℤ]` with
`[a] ∘ [b] = [ab]` is a Hopf ring. The structure is built here from the laws of `intCirc`, so
every field of `HopfRing` is checked in this proof. -/
theorem exists_intGroupRing : ∃ h : HopfRing ℤ (AddMonoidAlgebra ℤ ℤ),
    ∀ a b : ℤ, h.circ (single a 1) (single b 1) = single (a * b) 1 :=
  ⟨{ circ := intCirc
     circOne := single 1 1
     comul_circ := intCirc_comul
     counit_circ := intCirc_counit
     isGroupLikeElem_circOne := isGroupLikeElem_intCircOne
     circ_assoc := intCirc_assoc
     circOne_circ := intCircOne_circ
     circ_circOne := intCirc_circOne
     circ_mul := intCirc_mul
     mul_circ := mul_intCirc }, fun a b ↦ by simp⟩

/-- Non-instance: the Hopf algebra product `*` of `ℤ[ℤ]` is not the product of a Hopf ring
(`[1] ∘ ([0] * [0]) = [1]`, while `([1] ∘ [0]) * ([1] ∘ [0]) = [2]`). -/
theorem not_exists_circ_eq_mul :
    ¬ ∃ h : HopfRing ℤ (AddMonoidAlgebra ℤ ℤ), ∀ x y, h.circ x y = x * y := by
  rintro ⟨h, hc⟩
  have := h.circ_mul (single 1 1) 1 1
  rw [comul_single_int, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.flip_apply] at this
  simp only [hc, mul_one, single_mul_single] at this
  exact absurd ((single_left_inj one_ne_zero).1 this) (by norm_num)

/-- Degenerate case: on the trivial coalgebra `R` (the zero ring object), every Hopf ring product
is the multiplication of `R`. -/
theorem circ_eq_mul_of_self {R : Type*} [CommRing R] (h : HopfRing R R) (x y : R) :
    h.circ x y = x * y := by
  have h1 : h.circOne = 1 := isGroupLikeElem_self.1 h.isGroupLikeElem_circOne
  have := h.circOne_circ y
  rw [h1] at this
  calc h.circ x y = h.circ (x • 1) y := by rw [smul_eq_mul, mul_one]
    _ = x • h.circ 1 y := LinearMap.map_smul₂ _ _ _ _
    _ = x * y := by rw [this, smul_eq_mul]

end HopfRing

namespace RamifiedWittVector

variable (p : ℕ) [Fact p.Prime]

/-- The `p`-typical Witt vector functor `B ↦ 𝕎 B` on commutative `ℤ`-algebras (Mathlib's
`WittVector p`; the unramified case `A = ℤ`, `π = q = p`). -/
def wittFunctor : CommAlgCat.{0} ℤ ⥤ CommAlgCat.{0} ℤ where
  obj B := CommAlgCat.of ℤ (WittVector p B)
  map f := CommAlgCat.ofHom (WittVector.map f.hom.toRingHom).toIntAlgHom
  map_id _ := rfl
  map_comp _ _ := rfl

lemma ghostComponent_map {B C : Type*} [CommRing B] [CommRing C] (g : B →+* C) (n : ℕ)
    (x : WittVector p B) :
    WittVector.ghostComponent n (WittVector.map g x) = g (WittVector.ghostComponent n x) := by
  rw [WittVector.ghostComponent_apply, WittVector.ghostComponent_apply]
  exact (MvPolynomial.comp_aeval_apply x.coeff g.toIntAlgHom _).symm

/-- The ghost map `w_n = WittVector.ghostComponent n : 𝕎 B → B` at `B`. -/
def wittGhostApp (n : ℕ) (B : CommAlgCat.{0} ℤ) : (wittFunctor p).obj B ⟶ B :=
  CommAlgCat.ofHom
    { WittVector.ghostComponent n with
      commutes' r := by
        change WittVector.ghostComponent n (algebraMap ℤ (WittVector p B) r) = algebraMap ℤ B r
        rw [eq_intCast, eq_intCast, map_intCast] }

/-- The ghost maps `w_n = WittVector.ghostComponent n : 𝕎 B → B`, natural in `B`. -/
def wittGhost (n : ℕ) : wittFunctor p ⟶ 𝟭 _ where
  app B := wittGhostApp p n B
  naturality B C f := by
    ext x
    exact ghostComponent_map p f.hom.toRingHom n x

/-- `W(w_i)` applies `w_i` coordinatewise: `W(w_i)(x)_n = w_i(x_n)` for `x ∈ 𝕎(𝕎 B)`. -/
theorem mapGhost_wittFunctor_coeff (i : ℕ) (B : CommAlgCat.{0} ℤ)
    (x : WittVector p (WittVector p B)) (n : ℕ) :
    (((mapGhost (wittFunctor p) (wittGhost p) i).app B).hom x).coeff n =
      WittVector.ghostComponent i (x.coeff n) := rfl

/-- Interchange: `w_n ∘ W(w_i) = w_i ∘ w_{n, W(B)}` on `W(W(B))`, for any functor with natural
ghost maps. -/
theorem mapGhost_comp_ghost {A : Type*} [CommRing A] (W : CommAlgCat.{0} A ⥤ CommAlgCat.{0} A)
    (w : ℕ → (W ⟶ 𝟭 _)) (i n : ℕ) (B : CommAlgCat.{0} A) :
    (mapGhost W w i).app B ≫ (w n).app B = (w n).app (W.obj B) ≫ (w i).app B :=
  (w n).naturality ((w i).app B)

/-- `W(w_0)` is not the component `w_{0, W(ℤ)}` of `w_0` at `W(ℤ)` (`p = 2`): at the vector with
every coordinate `1 ∈ 𝕎 ℤ` they differ in coordinate `1`. -/
theorem mapGhost_zero_ne_ghost :
    (mapGhost (wittFunctor 2) (wittGhost 2) 0).app (CommAlgCat.of ℤ ℤ) ≠
      (wittGhost 2 0).app ((wittFunctor 2).obj (CommAlgCat.of ℤ ℤ)) := by
  intro h
  set x : WittVector 2 (WittVector 2 ℤ) := WittVector.mk 2 fun _ ↦ 1 with hx
  have := congrArg (fun φ ↦ (φ.hom x).coeff 1) h
  dsimp only at this
  have h2 : ((wittGhost 2 0).app ((wittFunctor 2).obj (CommAlgCat.of ℤ ℤ))).hom x =
      WittVector.ghostComponent 0 x := rfl
  have g0 : ∀ {R : Type} [CommRing R] (y : WittVector 2 R),
      WittVector.ghostComponent 0 y = y.coeff 0 := by
    intro R _ y
    rw [WittVector.ghostComponent_apply, wittPolynomial_zero, MvPolynomial.aeval_X]
  rw [mapGhost_wittFunctor_coeff, h2] at this
  simp only [g0, hx, WittVector.coeff_mk, WittVector.one_coeff_zero] at this
  exact one_ne_zero (this.trans (WittVector.one_coeff_eq_of_pos (p := 2) ℤ 1 one_pos))

end RamifiedWittVector
