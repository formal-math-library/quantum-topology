import Canon.RingTheory.HopfAlgebra.Connected
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra

open Coalgebra TensorProduct

namespace ConnectedSanity

section Field

variable (κ : Type*) [Field κ]

/-- The coefficient of `a` in an element of `κ[M]`, as a linear form. -/
noncomputable abbrev coeffAt {M : Type*} (a : M) : MonoidAlgebra κ M →ₗ[κ] κ :=
  Finsupp.lapply a ∘ₗ (MonoidAlgebra.coeffLinearEquiv κ).toLinearMap

/-- The coefficient of `a` in the basis element `[m]` of `κ[M]`. -/
lemma coeffAt_single {M : Type*} [DecidableEq M] (a m : M) (r : κ) :
    coeffAt κ a (MonoidAlgebra.single m r) = if m = a then r else 0 := by
  simp only [coeffAt, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, Finsupp.lapply_apply,
    Finsupp.single_apply]

/-- The grouplike elements of the group algebra `κ[M]` of
an abelian group `M` form a group isomorphic to `M`, by `m ↦ [m]`. -/
theorem groupLike_monoidAlgebra (M : Type*) [CommGroup M] :
    ∃ e : GroupLike κ (MonoidAlgebra κ M) ≃* M,
      ∀ m, ((e.symm m : GroupLike κ (MonoidAlgebra κ M)) : MonoidAlgebra κ M) =
        MonoidAlgebra.of κ M m := by
  let f : M →* GroupLike κ (MonoidAlgebra κ M) :=
    { toFun := fun m => ⟨MonoidAlgebra.of κ M m, MonoidAlgebra.isGroupLikeElem_of m⟩
      map_one' := GroupLike.ext (by simp only [MonoidAlgebra.of_apply, GroupLike.val_one,
        MonoidAlgebra.one_def])
      map_mul' := fun a b => GroupLike.ext (by simp only [MonoidAlgebra.of_apply, GroupLike.val_mul,
        MonoidAlgebra.single_mul_single, mul_one]) }
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => MonoidAlgebra.of_injective (congrArg GroupLike.val h), fun g => ?_⟩
    obtain ⟨m, hm⟩ := MonoidAlgebra.isGroupLikeElem_iff_mem_range_of.1 g.isGroupLikeElem_val
    exact ⟨m, GroupLike.ext hm⟩
  refine ⟨(MulEquiv.ofBijective f hf).symm, fun m => ?_⟩
  simp only [MulEquiv.symm_symm, MulEquiv.ofBijective_apply]
  rfl

/-- Every element of `κ̄ ⊗_κ κ` is `ε(x) ⊗ 1`. -/
lemma eq_counit_tmul_one (x : AlgebraicClosure κ ⊗[κ] κ) :
    x = counit (R := AlgebraicClosure κ) x ⊗ₜ[κ] (1 : κ) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, zero_tmul]
  | tmul a b =>
    rw [counit_tmul, CommSemiring.counit_apply, CommSemiring.counit_apply, TensorProduct.smul_tmul,
      smul_eq_mul, mul_one]
  | add x y hx hy => rw [map_add, TensorProduct.add_tmul, ← hx, ← hy]

/-- Degenerate case of `ht-def-connected-hopf-algebra`: the trivial Hopf algebra `κ` is connected
(the only grouplike element of `κ̄ ⊗_κ κ ≅ κ̄` is `1`). -/
theorem isConnected_self : Bialgebra.IsConnected κ κ := by
  intro x hx
  rw [eq_counit_tmul_one κ x, hx.counit_eq_one, Algebra.TensorProduct.one_def]

/-- Non-instance for `ht-def-connected-hopf-algebra`: the group algebra `κ[M]` of a nontrivial
group is not connected (each `1 ⊗ [m]` is grouplike in `κ̄ ⊗_κ κ[M]`). -/
theorem not_isConnected_monoidAlgebra (M : Type*) [CommGroup M] [Nontrivial M] :
    ¬ Bialgebra.IsConnected κ (MonoidAlgebra κ M) := by
  classical
  obtain ⟨m, hm⟩ := exists_ne (1 : M)
  have hs := MonoidAlgebra.isGroupLikeElem_single_one (R := κ) (A := κ) m
  intro h
  have hg : IsGroupLikeElem (AlgebraicClosure κ)
      ((1 : AlgebraicClosure κ) ⊗ₜ[κ] MonoidAlgebra.single m (1 : κ)) := by
    constructor
    · rw [counit_tmul, hs.counit_eq_one, CommSemiring.counit_apply, one_smul]
    · rw [comul_tmul, hs.comul_eq_tmul_self, CommSemiring.comul_apply,
        AlgebraTensorModule.tensorTensorTensorComm_tmul]
  have h1 := congrArg
    ((TensorProduct.rid κ (AlgebraicClosure κ)).toLinearMap ∘ₗ (coeffAt κ m).lTensor _) (h _ hg)
  rw [Algebra.TensorProduct.one_def, MonoidAlgebra.one_def] at h1
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.lTensor_tmul,
    coeffAt_single, ↓reduceIte, TensorProduct.rid_tmul, one_smul, hm.symm, tmul_zero, map_zero,
    one_ne_zero] at h1

/-- Membership in `Prim(H)`, unfolded. -/
lemma mem_primitives_iff {A : Type*} [Semiring A] [Bialgebra κ A] (x : A) :
    x ∈ Bialgebra.primitives κ A ↔ comul (R := κ) x = x ⊗ₜ[κ] (1 : A) + (1 : A) ⊗ₜ[κ] x := by
  simp only [Bialgebra.primitives, LinearMap.mem_eqLocus, LinearMap.add_apply, LinearMap.flip_apply,
    mk_apply]

/-- Degenerate case of `ht-def-multiplicative-hopf-algebra`: the trivial Hopf algebra `κ` is
multiplicative (in `κ`, `1 ⊗ x = x ⊗ 1 + 1 ⊗ x` forces `x = 0`). -/
theorem isMultiplicative_self : Bialgebra.IsMultiplicative κ κ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  rw [mem_primitives_iff, CommSemiring.comul_apply] at hx
  have h := congrArg (TensorProduct.lid κ κ) hx
  simp only [map_add, TensorProduct.lid_tmul, smul_eq_mul, mul_one, one_mul] at h
  linear_combination -h

/-- `(c_a ⊗ c_b) Δ x` for `x ∈ κ[M]`: `Δ` is diagonal on the basis `[m]`. -/
lemma coeff_comul_monoidAlgebra {M : Type*} [Monoid M] [DecidableEq M] (a b : M)
    (x : MonoidAlgebra κ M) :
    LinearMap.mul' κ κ (TensorProduct.map (coeffAt κ a) (coeffAt κ b) (comul (R := κ) x)) =
      if a = b then coeffAt κ a x else 0 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, ite_self]
  | add x y hx hy => simp only [map_add, hx, hy]; split_ifs <;> simp only [LinearMap.coe_comp,
    LinearEquiv.coe_coe, Function.comp_apply, MonoidAlgebra.coeffLinearEquiv_apply,
    Finsupp.lapply_apply, add_zero]
  | single m r =>
    rw [MonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul,
      TensorProduct.map_tmul, LinearMap.mul'_apply]
    simp only [MonoidAlgebra.lsingle_apply, coeffAt_single]
    by_cases hma : m = a <;> by_cases hmb : m = b <;> subst_vars <;> simp_all only [↓reduceIte,
      one_mul, eq_comm, mul_zero, zero_mul, ite_self]

/-- The group algebra `κ[M]` of an abelian group
`M` is multiplicative, `Prim(κ[M]) = 0`. -/
theorem isMultiplicative_monoidAlgebra (M : Type*) [CommGroup M] :
    Bialgebra.IsMultiplicative κ (MonoidAlgebra κ M) := by
  classical
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  rw [mem_primitives_iff] at hx
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun a => ?_)
  have h := congrArg (fun t => LinearMap.mul' κ κ (TensorProduct.map (coeffAt κ a)
    (coeffAt κ a) t)) hx
  simp only [coeff_comul_monoidAlgebra, map_add, TensorProduct.map_tmul,
    LinearMap.mul'_apply] at h
  rw [if_pos trivial, MonoidAlgebra.one_def, coeffAt_single] at h
  have h' : coeffAt κ a x = x.coeff a := rfl
  rw [← h', MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases ha : (1 : M) = a
  · rw [if_pos ha] at h
    linear_combination -h
  · rw [if_neg ha] at h
    linear_combination h

/-- Non-instance for `ht-def-multiplicative-hopf-algebra`: `Sym*(κ) = κ[x]` with `x` primitive
(the additive group) is not multiplicative: `x ≠ 0` is primitive. -/
theorem not_isMultiplicative_symmetricAlgebra :
    ¬ Bialgebra.IsMultiplicative κ (SymmetricAlgebra κ κ) := by
  intro h
  have hx : SymmetricAlgebra.ι κ κ 1 ∈ Bialgebra.primitives κ (SymmetricAlgebra κ κ) := by
    rw [mem_primitives_iff, SymmetricAlgebra.comul_ι]
  rw [Bialgebra.IsMultiplicative, Submodule.eq_bot_iff] at h
  have h1 := congrArg (SymmetricAlgebra.lift (LinearMap.id : κ →ₗ[κ] κ)) (h _ hx)
  rw [SymmetricAlgebra.lift_ι_apply, map_zero, LinearMap.id_apply] at h1
  exact one_ne_zero h1

section SymmetricAlgebra

open Polynomial

variable (L : Type*) [Field L] [Algebra κ L]

/-- `L ⊗_κ Sym*(κ) → L[X]`, `1 ⊗ x ↦ X`. -/
noncomputable abbrev symToPoly : L ⊗[κ] SymmetricAlgebra κ κ →ₐ[L] L[X] :=
  Algebra.TensorProduct.lift (Algebra.ofId L L[X])
    (SymmetricAlgebra.lift (LinearMap.toSpanSingleton κ L[X] X)) fun _ _ => Commute.all _ _

/-- `L[X] → L ⊗_κ Sym*(κ)`, `X ↦ 1 ⊗ x`. -/
noncomputable abbrev polyToSym : L[X] →ₐ[L] L ⊗[κ] SymmetricAlgebra κ κ :=
  aeval (1 ⊗ₜ SymmetricAlgebra.ι κ κ 1)

/-- `polyToSym` is a left inverse of `symToPoly`. -/
lemma polyToSym_comp_symToPoly :
    (polyToSym κ L).comp (symToPoly κ L) = AlgHom.id L _ := by
  apply Algebra.TensorProduct.ext (Subsingleton.elim _ _)
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext_ring
  simp only [LinearMap.coe_comp, LinearMap.coe_coe, AlgHom.coe_comp, AlgHom.coe_restrictScalars',
    Function.comp_apply, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul,
    map_one, SymmetricAlgebra.lift_ι_apply, LinearMap.toSpanSingleton_apply, one_smul, one_mul,
    aeval_X, AlgHom.coe_id, CompTriple.comp_eq]

/-- `(L ⊗_κ Sym*(κ)) ⊗_L (L ⊗_κ Sym*(κ)) → L[X][X]`, `a ⊗ b ↦ a(Y) b(X)` with `Y = C X`. -/
noncomputable abbrev symToPoly₂ :
    (L ⊗[κ] SymmetricAlgebra κ κ) ⊗[L] (L ⊗[κ] SymmetricAlgebra κ κ) →ₐ[L] L[X][X] :=
  Algebra.TensorProduct.lift ((IsScalarTower.toAlgHom L L[X] L[X][X]).comp (symToPoly κ L))
    ((mapAlgHom (Algebra.ofId L L[X])).comp (symToPoly κ L)) fun _ _ => Commute.all _ _

/-- `p ↦ p(X + Y)`. -/
noncomputable abbrev shift : L[X] →ₐ[L] L[X][X] :=
  ((aeval (R := L[X]) (X + C X)).restrictScalars L).comp (mapAlgHom (Algebra.ofId L L[X]))

/-- Under `symToPoly` and `symToPoly₂`, the comultiplication becomes `p ↦ p(X + Y)`. -/
lemma symToPoly₂_comp_comul :
    (symToPoly₂ κ L).comp (Bialgebra.comulAlgHom L (L ⊗[κ] SymmetricAlgebra κ κ)) =
      (shift L).comp (symToPoly κ L) := by
  apply Algebra.TensorProduct.ext (Subsingleton.elim _ _)
  apply SymmetricAlgebra.algHom_ext
  apply LinearMap.ext_ring
  simp only [LinearMap.coe_comp, LinearMap.coe_coe, AlgHom.coe_comp, AlgHom.coe_restrictScalars',
    Function.comp_apply, Algebra.TensorProduct.includeRight_apply, Bialgebra.comulAlgHom_apply,
    comul_tmul, CommSemiring.comul_apply, SymmetricAlgebra.comul_ι, coe_mapAlgHom,
    Algebra.toRingHom_ofId, algebraMap_eq, Algebra.TensorProduct.lift_tmul, map_one,
    SymmetricAlgebra.lift_ι_apply, LinearMap.toSpanSingleton_apply, one_smul, one_mul, map_X,
    aeval_X]
  rw [tmul_add, map_add, AlgebraTensorModule.tensorTensorTensorComm_tmul,
    AlgebraTensorModule.tensorTensorTensorComm_tmul]
  simp only [add_comm, map_add, Algebra.TensorProduct.lift_tmul, AlgHom.coe_comp,
    IsScalarTower.coe_toAlgHom', algebraMap_eq, Function.comp_apply, map_one, mul_one,
    coe_mapAlgHom, Algebra.toRingHom_ofId, SymmetricAlgebra.lift_ι_apply,
    LinearMap.toSpanSingleton_apply, one_smul, one_mul, map_X, Polynomial.map_one]

/-- In `L[X]`, `p(X + Y) = p(X) p(Y)` forces `p = 1` (compare leading coefficients in `X`). -/
lemma eq_one_of_shift {p : L[X]} (hp : p ≠ 0)
    (h : shift L p = C p * mapAlgHom (Algebra.ofId L L[X]) p) : p = 1 := by
  have hmap : mapAlgHom (Algebra.ofId L L[X]) p = p.map C := rfl
  have hshift : shift L p = (p.map C).comp (X + C X) := rfl
  rw [hmap, hshift] at h
  have hl := congrArg leadingCoeff h
  rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero), leadingCoeff_X_add_C,
    one_pow, mul_one, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_map_of_injective
    C_injective] at hl
  rw [← one_mul (C p.leadingCoeff)] at hl
  nth_rw 2 [one_mul] at hl
  exact (mul_right_cancel₀ (C_ne_zero.2 (leadingCoeff_ne_zero.2 hp)) hl).symm

/-- Every grouplike element of `L ⊗_κ Sym*(κ)` is `1`. -/
theorem eq_one_of_isGroupLikeElem_symmetricAlgebra {g : L ⊗[κ] SymmetricAlgebra κ κ}
    (hg : IsGroupLikeElem L g) : g = 1 := by
  have hinv : ∀ t, polyToSym κ L (symToPoly κ L t) = t := fun t =>
    congrArg (fun f : _ →ₐ[L] _ => f t) (polyToSym_comp_symToPoly κ L)
  have hp : symToPoly κ L g ≠ 0 := fun h0 => by
    have := hg.counit_eq_one
    rw [← hinv g, h0, map_zero, map_zero] at this
    exact zero_ne_one this
  have hsh := congrArg (fun f : _ →ₐ[L] _ => f g) (symToPoly₂_comp_comul κ L)
  simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, hg.comul_eq_tmul_self,
    Algebra.TensorProduct.lift_tmul] at hsh
  rw [← hinv g, eq_one_of_shift L hp hsh.symm, map_one]

/-- `Sym*(κ) = κ[x]` with `x` primitive (the additive
group) is connected: the only grouplike element of `κ̄ ⊗_κ κ[x] ≅ κ̄[x]` is `1`. -/
theorem isConnected_symmetricAlgebra : Bialgebra.IsConnected κ (SymmetricAlgebra κ κ) :=
  fun _ hx => eq_one_of_isGroupLikeElem_symmetricAlgebra κ _ hx

end SymmetricAlgebra

end Field

/-- The function algebra `Fun(G, κ) = κ^G` of a finite additive group `G` (pointwise product). -/
def FunAlg (G κ : Type*) : Type _ := G → κ

namespace FunAlg

variable (G κ : Type*) [Field κ]

/-- The pointwise ring structure of `κ^G`. -/
noncomputable instance : CommRing (FunAlg G κ) := inferInstanceAs (CommRing (G → κ))
/-- The pointwise `κ`-algebra structure of `κ^G`. -/
noncomputable instance : Algebra κ (FunAlg G κ) := inferInstanceAs (Algebra κ (G → κ))

variable {G κ}

/-- Evaluation `f ↦ f(a)` at `a ∈ G`. -/
noncomputable def ev (a : G) : FunAlg G κ →ₐ[κ] κ := Pi.evalAlgHom κ (fun _ => κ) a

/-- The indicator function `e_g` of `g ∈ G`. -/
noncomputable def e [DecidableEq G] (g : G) : FunAlg G κ := Pi.single (M := fun _ => κ) g 1

/-- Elements of `Fun(G, κ)` are determined by their values. -/
lemma ext {x y : FunAlg G κ} (h : ∀ a, ev a x = ev a y) : x = y := funext h

variable [DecidableEq G]

/-- `e_g(a) = δ_{a,g}`. -/
lemma ev_e (a g : G) : ev a (e g : FunAlg G κ) = if a = g then 1 else 0 := by
  show Pi.single (M := fun _ => κ) g 1 a = _
  rw [Pi.single_apply]

/-- Linear maps out of `Fun(G, κ)` are determined on the basis `e_g`. -/
lemma ext_linearMap {M : Type*} [AddCommGroup M] [Module κ M]
    [Finite G] {f f' : FunAlg G κ →ₗ[κ] M} (h : ∀ g, f (e g) = f' (e g)) : f = f' :=
  (Pi.basisFun κ G).ext (f₁ := f) (f₂ := f') fun g => by rw [Pi.basisFun_apply]; exact h g

/-- `e_a e_b = δ_{a,b} e_a`. -/
lemma e_mul_e (a b : G) : (e a * e b : FunAlg G κ) = if a = b then e a else 0 := by
  refine ext fun x => ?_
  rw [map_mul, apply_ite (ev x), map_zero, ev_e, ev_e]
  split_ifs <;> simp_all only [mul_one, not_true_eq_false, not_false_eq_true, mul_zero]

/-- `∑_g e_g = 1`. -/
lemma sum_e [Fintype G] : ∑ g, (e g : FunAlg G κ) = 1 := by
  refine ext fun x => ?_
  rw [map_sum, map_one, Finset.sum_eq_single x (fun b _ hb => by rw [ev_e, if_neg (Ne.symm hb)])
    (fun h => absurd (Finset.mem_univ x) h), ev_e, if_pos rfl]

variable [Fintype G] [AddCommGroup G]
variable (G κ)

/-- The comultiplication of `Fun(G, κ)`: `Δ e_g = ∑_a e_a ⊗ e_{g - a}`, i.e.
`(Δ f)(a, b) = f(a + b)`. -/
noncomputable def comul : FunAlg G κ →ₗ[κ] FunAlg G κ ⊗[κ] FunAlg G κ :=
  ∑ g, (ev g).toLinearMap.smulRight (∑ a, e a ⊗ₜ[κ] e (g - a))

variable {G κ}

/-- `Δ e_g = ∑_a e_a ⊗ e_{g - a}`. -/
lemma comul_e (g : G) : comul G κ (e g) = ∑ a, e a ⊗ₜ[κ] e (g - a) := by
  simp only [comul, LinearMap.sum_apply, LinearMap.smulRight_apply,
    AlgHom.toLinearMap_apply, ev_e, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- `Fun(G, κ)` is a coalgebra: `Δ` is dual to the addition of `G` and `ε` to its zero. -/
noncomputable instance : Coalgebra κ (FunAlg G κ) where
  comul := comul G κ
  counit := (ev 0).toLinearMap
  coassoc := ext_linearMap fun g => by
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, comul_e, map_sum,
      LinearMap.rTensor_tmul, sum_tmul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, tmul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact Fintype.sum_equiv (Equiv.subRight b) _ _ fun a => by
      rw [Equiv.subRight_apply, sub_sub_sub_cancel_right]
  rTensor_counit_comp_comul := ext_linearMap fun g => by
    simp only [LinearMap.coe_comp, Function.comp_apply, comul_e, map_sum, LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, ev_e, ite_tmul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      sub_zero, mk_apply]
  lTensor_counit_comp_comul := ext_linearMap fun g => by
    have h : ∀ x : G, (0 = g - x) ↔ (g = x) := fun x => by rw [eq_comm, sub_eq_zero]
    simp only [LinearMap.coe_comp, Function.comp_apply, comul_e, map_sum, LinearMap.lTensor_tmul,
      AlgHom.toLinearMap_apply, ev_e, h, tmul_ite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      LinearMap.flip_apply, mk_apply]

/-- The comultiplication of the coalgebra `Fun(G, κ)` is `FunAlg.comul`. -/
lemma comul_def (x : FunAlg G κ) : Coalgebra.comul (R := κ) x = comul G κ x := rfl

/-- The counit of `Fun(G, κ)` is evaluation at `0`. -/
lemma counit_def (x : FunAlg G κ) : Coalgebra.counit (R := κ) x = ev 0 x := rfl

/-- `Fun(G, κ)` is a bialgebra: `Δ` and `ε` are the pullbacks along `+ : G × G → G` and
`0 : 1 → G`, which are multiplicative. -/
noncomputable instance : Bialgebra κ (FunAlg G κ) where
  counit_one := map_one (ev 0)
  mul_compr₂_counit := LinearMap.ext₂ fun x y => map_mul (ev 0) x y
  comul_one := by
    rw [comul_def, ← sum_e, map_sum, Algebra.TensorProduct.one_def, ← sum_e, sum_tmul]
    simp only [comul_e, tmul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Fintype.sum_equiv (Equiv.subRight a) _ _ fun g => rfl
  mul_compr₂_comul := ext_linearMap fun a => ext_linearMap fun b => by
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply_apply, e_mul_e, comul_def,
      LinearMap.compl₁₂_apply, comul_e, map_sum, LinearMap.coe_sum, Finset.sum_apply,
      Algebra.TensorProduct.tmul_mul_tmul, tmul_ite, ite_tmul]
    split_ifs with hab
    · subst hab
      simp (config := { contextual := true }) only [comul_e, sub_right_inj, ↓reduceIte,
        Finset.sum_ite_eq']
    · rw [map_zero]
      refine (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_).symm
      split_ifs with h1 h2
      · subst h2; exact absurd (sub_left_inj.1 h1) hab
      · rfl
      · rfl

end FunAlg

open FunAlg

variable {G κ : Type*} [Field κ] [Fintype G] [DecidableEq G] [AddCommGroup G]

/-- A character `χ : G → L` (`χ 0 = 1`, `χ (a + b) = χ a χ b`) gives the grouplike element
`∑_g χ(g) ⊗ e_g` of `L ⊗_κ Fun(G, κ)`. -/
lemma isGroupLikeElem_sum_tmul (L : Type*) [Field L] [Algebra κ L] (χ : G → L) (h0 : χ 0 = 1)
    (hadd : ∀ a b, χ (a + b) = χ a * χ b) :
    IsGroupLikeElem L (∑ g, χ g ⊗ₜ[κ] (e g : FunAlg G κ)) := by
  have key : ∀ (c d : L) (u v : FunAlg G κ),
      ((1 : L) ⊗ₜ[κ] u) ⊗ₜ[L] ((c * d) ⊗ₜ[κ] v) = (c ⊗ₜ[κ] u) ⊗ₜ[L] (d ⊗ₜ[κ] v) := by
    intro c d u v
    rw [← smul_eq_mul c d, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  constructor
  · simp only [map_sum, counit_tmul, FunAlg.counit_def, ev_e, CommSemiring.counit_apply, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, h0]
  · simp only [map_sum, comul_tmul, CommSemiring.comul_apply, FunAlg.comul_def, comul_e, tmul_sum,
    AlgebraTensorModule.tensorTensorTensorComm_tmul, sum_tmul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun g => ?_
    rw [Equiv.subRight_apply, ← key (χ a) (χ (g - a)), ← hadd, add_sub_cancel]

/-- `Fun(G, κ)` is not connected as soon as `G` has a nontrivial `κ̄`-valued character. -/
lemma not_isConnected_funAlg_of_char (χ : G → AlgebraicClosure κ) (h0 : χ 0 = 1)
    (hadd : ∀ a b, χ (a + b) = χ a * χ b) {g₀ : G} (hg₀ : χ g₀ ≠ 1) :
    ¬ Bialgebra.IsConnected κ (FunAlg G κ) := by
  intro h
  have h1 := congrArg ((TensorProduct.rid κ (AlgebraicClosure κ)).toLinearMap ∘ₗ
    (ev g₀).toLinearMap.lTensor _) (h _ (isGroupLikeElem_sum_tmul _ χ h0 hadd))
  simp only [map_sum, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, ev_e, TensorProduct.rid_tmul, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Algebra.TensorProduct.one_def, map_one] at h1
  exact hg₀ h1

/-- The values of a grouplike element `x` of `Fun(G, κ)` are a character: `x(a + b) = x(a) x(b)`. -/
lemma ev_add_of_isGroupLikeElem {x : FunAlg G κ} (hx : IsGroupLikeElem κ x) (a b : G) :
    ev (a + b) x = ev a x * ev b x := by
  have hc : ∀ y : FunAlg G κ, LinearMap.mul' κ κ (TensorProduct.map (ev a).toLinearMap
      (ev b).toLinearMap (Coalgebra.comul (R := κ) y)) = ev (a + b) y := fun y => by
    refine congrArg (fun f : FunAlg G κ →ₗ[κ] κ => f y) (ext_linearMap fun g => ?_ :
      (LinearMap.mul' κ κ ∘ₗ TensorProduct.map (ev a).toLinearMap (ev b).toLinearMap ∘ₗ
        Coalgebra.comul) = (ev (a + b)).toLinearMap)
    have hab : ∀ c, (b = g - c) ↔ (c + b = g) := fun c => by rw [eq_sub_iff_add_eq']
    simp only [LinearMap.coe_comp, Function.comp_apply, FunAlg.comul_def, comul_e, map_sum,
      TensorProduct.map_tmul, AlgHom.toLinearMap_apply, ev_e, hab, LinearMap.mul'_apply, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single a (fun c _ hc => by simp only [Ne.symm hc, ↓reduceIte,
      ite_self]) (by simp only [Finset.mem_univ, not_true_eq_false, ↓reduceIte, ite_eq_right_iff,
      one_ne_zero, imp_false, IsEmpty.forall_iff])]
    simp only [↓reduceIte]
  rw [← hc, hx.comul_eq_tmul_self, TensorProduct.map_tmul, LinearMap.mul'_apply,
    AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply]

/-- `ζ ↦ ζ^{g.val}`: a nontrivial `κ̄`-valued character of `ℤ/3` when `3 ≠ 0` in `κ`. -/
lemma exists_char_zmod_three (h3 : (3 : κ) ≠ 0) :
    ∃ χ : ZMod 3 → AlgebraicClosure κ, χ 0 = 1 ∧ (∀ a b, χ (a + b) = χ a * χ b) ∧ χ 1 ≠ 1 := by
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (AlgebraicClosure κ))
    (by
      have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 :
          Polynomial (AlgebraicClosure κ)).degree = 2 := by compute_degree!
      rw [hdeg]
      exact two_ne_zero)
  simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hω
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hmod : ∀ n, ω ^ (n % 3) = ω ^ n := fun n => by
    conv_rhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, hω3, one_pow, mul_one]
  refine ⟨fun g => ω ^ g.val, by simp only [ZMod.val_zero, pow_zero], fun a b => ?_, ?_⟩
  · show ω ^ (a + b).val = ω ^ a.val * ω ^ b.val
    rw [ZMod.val_add, hmod, pow_add]
  · intro h1
    have : algebraMap κ (AlgebraicClosure κ) 3 = 0 := by
      change ω ^ (1 : ZMod 3).val = 1 at h1
      rw [show (1 : ZMod 3).val = 1 from rfl, pow_one] at h1
      rw [h1] at hω
      simp only [map_ofNat]
      linear_combination hω
    exact h3 ((algebraMap κ (AlgebraicClosure κ)).injective (by rw [this, map_zero]))

/-- Sanity for `ht-def-connected-hopf-algebra` (tests the base change to `κ̄`): the function
algebra `Fun(ℤ/3, κ)` is not connected when `3 ≠ 0` in `κ`, since a primitive cube root of
unity `ω ∈ κ̄` gives the grouplike element `∑_g ω^g ⊗ e_g ≠ 1` of `κ̄ ⊗_κ Fun(ℤ/3, κ)`. -/
theorem not_isConnected_funAlg_zmod_three (κ : Type*) [Field κ] (h3 : (3 : κ) ≠ 0) :
    ¬ Bialgebra.IsConnected κ (FunAlg (ZMod 3) κ) := by
  obtain ⟨χ, h0, hadd, h1⟩ := exists_char_zmod_three h3
  exact not_isConnected_funAlg_of_char χ h0 hadd h1

/-- Over `ℚ` the only grouplike element of `Fun(ℤ/3, ℚ)` is `1`: its values form a character
`ℤ/3 → ℚ^×`, and `1` is the only cube root of unity in `ℚ`. -/
lemma eq_one_of_isGroupLikeElem_funAlg_rat {x : FunAlg (ZMod 3) ℚ} (hx : IsGroupLikeElem ℚ x) :
    x = 1 := by
  have h0 : ev 0 x = 1 := hx.counit_eq_one
  have h2 : ev 2 x = ev 1 x * ev 1 x := ev_add_of_isGroupLikeElem hx 1 1
  have h3 : ev 1 x * (ev 1 x * ev 1 x) = 1 := by
    rw [← h2, ← ev_add_of_isGroupLikeElem hx 1 2]
    exact h0
  have h1 : ev 1 x = 1 := by
    have hf : (ev 1 x - 1) * ((ev 1 x + 1 / 2) ^ 2 + 3 / 4) = 0 := by linear_combination h3
    rcases mul_eq_zero.1 hf with h | h
    · linear_combination h
    · nlinarith [sq_nonneg (ev 1 x + 1 / 2)]
  refine ext fun a => ?_
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
  rcases ha with rfl | rfl | rfl
  · rw [h0, map_one]
  · rw [h1, map_one]
  · rw [h2, h1, map_one, mul_one]

/-- Sanity for `ht-def-connected-hopf-algebra`, false without the base change to `κ̄`: over `ℚ`
the function algebra `Fun(ℤ/3, ℚ)` has no grouplike element but `1`, yet it is not connected
(its base change to `ℚ̄` has three grouplike elements). -/
theorem not_isConnected_funAlg_rat :
    (∀ x : FunAlg (ZMod 3) ℚ, IsGroupLikeElem ℚ x → x = 1) ∧
      ¬ Bialgebra.IsConnected ℚ (FunAlg (ZMod 3) ℚ) :=
  ⟨fun _ hx => eq_one_of_isGroupLikeElem_funAlg_rat hx,
    not_isConnected_funAlg_zmod_three ℚ (by norm_num)⟩

end ConnectedSanity
