import Canon.RepresentationTheory.FiniteGroup.Vertex
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

open MonoidAlgebra TensorProduct

universe u v w x

local notation "C₂" => Multiplicative (ZMod 2)

namespace Representation

/-- A field with the trivial action is an indecomposable representation. -/
private theorem isIndecomposable_trivial_field (k : Type u) [Field k] (G : Type v) [Group G] :
    (trivial k G k).IsIndecomposable := by
  refine ⟨inferInstance, fun W₁ W₂ h => ?_⟩
  by_cases h₁ : W₁.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective h₁)
  · right
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₁
    have htop : W₁ = ⊤ := Subrepresentation.toSubmodule_injective <| eq_top_iff.2 fun z _ => by
      have := W₁.toSubmodule.smul_mem (z * y⁻¹) hy
      rwa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hy0, mul_one] at this
    subst htop
    exact eq_bot_of_isCompl_top h.symm

/-- `ℤ/2` (trivial action) is not a direct summand of a torsion-free `ℤ`-representation: its
image would be killed by `2`. -/
private theorem not_isDirectSummand_zmodTwo_of_torsionFree {G : Type v} [Group G] {N : Type w}
    [AddCommGroup N] [Module ℤ N] [IsAddTorsionFree N] (σ : Representation ℤ G N) :
    ¬ (trivial ℤ G (ZMod 2)).IsDirectSummand σ := by
  rintro ⟨i, r, hri⟩
  have h2 : (2 : ℕ) • i.toLinearMap 1 = (2 : ℕ) • 0 := by
    rw [two_nsmul, ← map_add, show (1 + 1 : ZMod 2) = 0 by decide, map_zero, smul_zero]
  have h0 := IsAddTorsionFree.nsmul_right_injective two_ne_zero h2
  have h1 : r.toLinearMap (i.toLinearMap 1) = 1 :=
    congrArg (fun f : IntertwiningMap _ _ => f.toLinearMap (1 : ZMod 2)) hri
  rw [h0, map_zero] at h1
  exact absurd h1 (by decide)

/-- `|C₂| = 2`. -/
private theorem card_C₂: Nat.card C₂ = 2 := by rw [Nat.card_eq_fintype_card]; rfl

private theorem isVertex_top_trivial_zmodTwo : (trivial (ZMod 2) C₂ (ZMod 2)).IsVertex ⊤ := by
  classical
  have htop : (trivial (ZMod 2) C₂ (ZMod 2)).IsRelativelyProjective ⊤ := by
    have := QuotientGroup.subsingleton_quotient_top (G := C₂)
    refine ⟨LinearMap.id, fun h _ => by rw [LinearMap.comp_id, LinearMap.id_comp], ?_⟩
    rw [finsum_eq_single _ ((1 : C₂) : C₂ ⧸ (⊤ : Subgroup C₂))
      (fun q hq => absurd (Subsingleton.elim q _) hq)]
    exact LinearMap.ext fun v => rfl
  have hbot : ¬ (trivial (ZMod 2) C₂ (ZMod 2)).IsRelativelyProjective ⊥ := by
    rintro ⟨φ, -, hφ⟩
    rw [finsum_eq_sum_of_fintype] at hφ
    have hsum : ∑ q : C₂ ⧸ (⊥ : Subgroup C₂), (trivial (ZMod 2) C₂ (ZMod 2)) (Quotient.out q) ∘ₗ
        φ ∘ₗ (trivial (ZMod 2) C₂ (ZMod 2)) (Quotient.out q)⁻¹ = ∑ _q : C₂ ⧸ (⊥ : Subgroup C₂), φ :=
      Finset.sum_congr rfl fun q _ => LinearMap.ext fun v => rfl
    have h2 := hsum.symm.trans hφ
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card,
      Subgroup.index_bot, card_C₂, two_nsmul] at h2
    have h1 := LinearMap.congr_fun h2 1
    simp only [LinearMap.add_apply, LinearMap.id_apply] at h1
    generalize φ 1 = a at h1
    revert a; decide
  refine ⟨htop, fun H _ hH => ?_⟩
  have : Fact (Nat.card C₂).Prime := ⟨by rw [card_C₂]; exact Nat.prime_two⟩
  rcases H.eq_bot_or_eq_top_of_prime_card with rfl | rfl
  · exact absurd hH hbot
  · rfl

/-- Characterisation: `ρ` is a direct summand of `ρ ⊕ σ`.
Catalogue: rt-def-source-indecomposable-module, rt-def-trivial-source-module. -/
theorem isDirectSummand_prod_left {R : Type u} [CommRing R] {G : Type v} [Group G] {M N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (ρ : Representation R G M)
    (σ : Representation R G N) : ρ.IsDirectSummand (ρ.prod σ) :=
  ⟨_, _, IntertwiningMap.fst_comp_inl ..⟩

/-- Non-instance: `ℤ/2` is a quotient, but not a direct summand, of `ℤ` (trivial actions).
Catalogue: rt-def-source-indecomposable-module, rt-def-trivial-source-module. -/
theorem not_isDirectSummand_zmodTwo_int (G : Type v) [Group G] :
    ¬ (trivial ℤ G (ZMod 2)).IsDirectSummand (trivial ℤ G ℤ) :=
  not_isDirectSummand_zmodTwo_of_torsionFree _

/-- Non-instance: a zero module of `Q` is never a source, of any `ρ` for any `Q`.
Catalogue: rt-def-source-indecomposable-module. -/
theorem not_isSource_punit {R : Type u} [CommRing R] {G : Type v} [Group G] {M : Type w}
    [AddCommGroup M] [Module R M] (ρ : Representation R G M) (Q : Subgroup G) :
    ¬ ρ.IsSource Q (trivial R Q PUnit.{x + 1}) := by
  rintro ⟨-, ⟨h, -⟩, -⟩
  exact not_nontrivial PUnit h

/-- The trivial `𝔽₂C₂`-module has vertex `C₂` and source the trivial module of `C₂`.
Catalogue: rt-def-source-indecomposable-module. -/
theorem isSource_top_trivial_zmodTwo :
    (trivial (ZMod 2) C₂ (ZMod 2)).IsSource ⊤ (trivial (ZMod 2) (⊤ : Subgroup C₂) (ZMod 2)) := by
  let φ := (⊤ : Subgroup C₂).subtype
  let σ := trivial (ZMod 2) (⊤ : Subgroup C₂) (ZMod 2)
  let ε : MonoidAlgebra (ZMod 2) C₂ →ₗ[ZMod 2] ZMod 2 :=
    (MonoidAlgebra.lift (ZMod 2) (ZMod 2) C₂ 1).toLinearMap
  let f := ε ∘ₗ (_root_.TensorProduct.rid (ZMod 2) (MonoidAlgebra (ZMod 2) C₂)).toLinearMap
  have hf : ∀ q, f ∘ₗ tprod ((leftRegular (ZMod 2) C₂).comp φ) σ q = f := fun q =>
    _root_.TensorProduct.ext <| MonoidAlgebra.lhom_ext' fun h => LinearMap.ext_ring <|
      LinearMap.ext fun a => by
        simp only [tprod_apply, MonoidHom.coe_comp, Function.comp_apply, isTrivial_def,
          LinearMap.coe_comp, lsingle_apply, LinearMap.compr₂ₛₗ_apply, mk_apply,
          AlgHom.coe_toLinearMap, LinearEquiv.coe_coe, map_tmul, ofMulAction_single, smul_eq_mul,
          LinearMap.id_coe, id_eq, rid_tmul, smul_single, mul_one, lift_single, MonoidHom.one_apply,
          f, ε, σ]
  let r : IntertwiningMap (ind φ σ) (trivial (ZMod 2) C₂ (ZMod 2)) :=
    ⟨Coinvariants.lift _ f hf, fun g => IndV.hom_ext φ σ fun h => LinearMap.ext fun a => by
      simp only [ind_apply, LinearMap.coe_comp, Function.comp_apply, mk_apply, Coinvariants.map_mk,
        IntertwiningMap.coe_mk, LinearMap.rTensor_tmul, mapDomainLinearMap_single,
        Coinvariants.lift_mk, AlgHom.coe_toLinearMap, LinearEquiv.coe_coe, rid_tmul, smul_single,
        smul_eq_mul, mul_one, lift_single, MonoidHom.one_apply, isTrivial_def, LinearMap.id_comp, f,
        ε]⟩
  let i : IntertwiningMap (trivial (ZMod 2) C₂ (ZMod 2)) (ind φ σ) :=
    ⟨IndV.mk φ σ 1, fun g => LinearMap.ext fun a => by
      have := Coinvariants.mk_self_apply (tprod ((leftRegular (ZMod 2) C₂).comp φ) σ)
        (⟨g⁻¹, Subgroup.mem_top _⟩ : (⊤ : Subgroup C₂)) (MonoidAlgebra.single 1 1 ⊗ₜ a)
      simp only [tprod_apply, _root_.TensorProduct.map_tmul, MonoidHom.comp_apply,
        ofMulAction_single,
        smul_eq_mul, mul_one, σ, trivial_apply] at this
      show IndV.mk φ σ 1 a = ind φ σ g (IndV.mk φ σ 1 a)
      rw [ind_mk, one_mul]
      exact this.symm⟩
  refine ⟨isVertex_top_trivial_zmodTwo, isIndecomposable_trivial_field _ _, i, r,
    IntertwiningMap.ext (LinearMap.ext fun a => ?_)⟩
  show Coinvariants.lift _ f hf (IndV.mk φ σ 1 a) = a
  simp only [LinearMap.coe_comp, Function.comp_apply, mk_apply, Coinvariants.lift_mk,
    AlgHom.coe_toLinearMap, LinearEquiv.coe_coe, rid_tmul, smul_single, smul_eq_mul, mul_one,
    lift_single, MonoidHom.one_apply, f, ε]

/-- Non-instance: over `ℚ` the trivial module of `C₂` has vertex `1`, not `C₂` (it is relatively
`1`-projective: `φ = ½ id` has relative trace `2φ = id`), so the trivial module of `C₂` is not a
source of it for `C₂`. Catalogue: rt-def-source-indecomposable-module. -/
theorem not_isSource_top_trivial_rat :
    ¬ (trivial ℚ C₂ ℚ).IsSource ⊤ (trivial ℚ (⊤ : Subgroup C₂) ℚ) := by
  classical
  rintro ⟨⟨-, hmin⟩, -⟩
  have hbot : (trivial ℚ C₂ ℚ).IsRelativelyProjective ⊥ := by
    refine ⟨(1 / 2 : ℚ) • LinearMap.id, fun h _ => LinearMap.ext fun v => rfl, ?_⟩
    rw [finsum_eq_sum_of_fintype]
    have hsum : ∑ q : C₂ ⧸ (⊥ : Subgroup C₂), (trivial ℚ C₂ ℚ) (Quotient.out q) ∘ₗ
        ((1 / 2 : ℚ) • LinearMap.id) ∘ₗ (trivial ℚ C₂ ℚ) (Quotient.out q)⁻¹ =
        ∑ _q : C₂ ⧸ (⊥ : Subgroup C₂), (1 / 2 : ℚ) • LinearMap.id :=
      Finset.sum_congr rfl fun q _ => LinearMap.ext fun v => rfl
    rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Subgroup.index_eq_card, Subgroup.index_bot, card_C₂, two_nsmul, ← add_smul]
    norm_num
  exact bot_ne_top (hmin ⊥ bot_le hbot)

/-- Over a field, the trivial module is a trivial source module (a summand of the
permutation module of a point).
Catalogue: rt-def-trivial-source-module. -/
theorem isTrivialSource_trivial (k : Type u) [Field k] (G : Type v) [Group G] :
    (trivial k G k).IsTrivialSource := by
  refine ⟨isIndecomposable_trivial_field k G, PUnit.{v + 1}, inferInstance, inferInstance, ?_⟩
  let e : MonoidAlgebra k PUnit.{v + 1} ≃ₗ[k] k :=
    (MonoidAlgebra.coeffLinearEquiv k).trans (Finsupp.uniqueLinearEquiv k k PUnit.unit)
  have hid : ∀ g : G, ofMulAction k G PUnit.{v + 1} g = LinearMap.id := fun g => by
    rw [ofMulAction_def]
    have : ((g • ·) : PUnit.{v + 1} → PUnit.{v + 1}) = _root_.id :=
      funext fun _ => Subsingleton.elim _ _
    rw [this, Finsupp.lmapDomain_id]
    exact LinearMap.ext fun y => by
      simp only [LinearMap.id_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, LinearMap.id_coe, id_eq]
  exact ⟨⟨e.symm.toLinearMap, fun g => by rw [hid]; exact LinearMap.ext fun _ => rfl⟩,
    ⟨e.toLinearMap, fun g => by rw [hid]; exact LinearMap.ext fun _ => rfl⟩,
    IntertwiningMap.ext (LinearMap.ext fun a => e.apply_symm_apply a)⟩

/-- Non-instance: `k ⊕ k` with the trivial action is a permutation module but decomposable, so
it is not a trivial source module.
Catalogue: rt-def-trivial-source-module. -/
theorem not_isTrivialSource_trivial_prod (k : Type u) [Field k] (G : Type v) [Group G] :
    ¬ (trivial k G (k × k)).IsTrivialSource := by
  rintro ⟨⟨-, h⟩, -⟩
  have hc := LinearMap.isCompl_range_inl_inr (R := k) (M := k) (M₂ := k)
  let W₁ : Subrepresentation (trivial k G (k × k)) :=
    ⟨LinearMap.range (LinearMap.inl k k k), fun _ _ hv => hv⟩
  let W₂ : Subrepresentation (trivial k G (k × k)) :=
    ⟨LinearMap.range (LinearMap.inr k k k), fun _ _ hv => hv⟩
  rcases h W₁ W₂ ⟨disjoint_iff.2 (Subrepresentation.toSubmodule_injective hc.inf_eq_bot),
    codisjoint_iff.2 (Subrepresentation.toSubmodule_injective hc.sup_eq_top)⟩ with hW | hW
  · have hm : ((1 : k), (0 : k)) ∈ W₁.toSubmodule := LinearMap.mem_range.2 ⟨1, rfl⟩
    rw [hW] at hm
    change _ ∈ (⊥ : Submodule k (k × k)) at hm
    simp only [Submodule.mem_bot, Prod.mk_eq_zero, one_ne_zero, and_true] at hm
  · have hm : ((0 : k), (1 : k)) ∈ W₂.toSubmodule := LinearMap.mem_range.2 ⟨1, rfl⟩
    rw [hW] at hm
    change _ ∈ (⊥ : Submodule k (k × k)) at hm
    simp only [Submodule.mem_bot, Prod.mk_eq_zero, one_ne_zero, and_false] at hm

/-- Non-instance: `ℤ/2` (trivial action) is indecomposable and a quotient of the permutation
module `ℤ`, but not a summand of any permutation module (those are torsion-free).
Catalogue: rt-def-trivial-source-module. -/
theorem not_isTrivialSource_zmodTwo_int (G : Type v) [Group G] :
    ¬ (trivial ℤ G (ZMod 2)).IsTrivialSource := by
  rintro ⟨-, Ω, _, _, h⟩
  have : IsAddTorsionFree (MonoidAlgebra ℤ Ω) := .of_isTorsionFree ℤ _
  exact not_isDirectSummand_zmodTwo_of_torsionFree _ h

/-- Characterisation: every representation on `R` itself is an endopermutation module
(conjugation fixes `End_R(R) = R`), e.g. the sign representation of `C₂` over `ℤ`, which is not
a permutation module.
Catalogue: rt-def-endopermutation-module. -/
theorem isEndopermutation_self {R : Type u} [CommRing R] {G : Type v} [Group G]
    (ρ : Representation R G R) : ρ.IsEndopermutation := by
  have key : ∀ (f : Module.End R R) (y : R), f y = y * f 1 := fun f y => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hc : ∀ f f' : Module.End R R, f * f' = f' * f := fun f f' => LinearMap.ext fun y => by
    rw [Module.End.mul_apply, Module.End.mul_apply, key f (f' y), key f' y, key f' (f y), key f y]
    ring
  refine ⟨PUnit, (Module.Basis.singleton PUnit R).map (LinearMap.ringLmapEquivSelf R R R).symm,
    fun g i => ⟨i, ?_⟩⟩
  rw [hc (ρ g), mul_assoc, ← map_mul, mul_inv_cancel, map_one ρ, mul_one]

/-- Degenerate: the zero module is an endopermutation module (empty basis of `End(0) = 0`).
Catalogue: rt-def-endopermutation-module. -/
theorem isEndopermutation_punit {R : Type u} [CommRing R] {G : Type v} [Group G] :
    (trivial R G PUnit.{w + 1}).IsEndopermutation := by
  have : Subsingleton (Module.End R PUnit.{w + 1}) :=
    ⟨fun f g => LinearMap.ext fun _ => Subsingleton.elim _ _⟩
  exact ⟨PEmpty, Module.Basis.empty _, fun _ i => i.elim⟩

/-- Non-instance: `ℤ/2` over `ℤ` is not an endopermutation module: `End_ℤ(ℤ/2) = ℤ/2` is killed
by `2`, so has no `ℤ`-basis (although `{id}` spans it and is `G`-stable).
Catalogue: rt-def-endopermutation-module. -/
theorem not_isEndopermutation_zmodTwo_int (G : Type v) [Group G] :
    ¬ (trivial ℤ G (ZMod 2)).IsEndopermutation := by
  rintro ⟨ι, b, -⟩
  have h2 : ∀ f : Module.End ℤ (ZMod 2), f + f = 0 := fun f => LinearMap.ext fun y => by
    rw [LinearMap.add_apply, LinearMap.zero_apply]
    generalize f y = z
    revert z; decide
  have : Nontrivial (Module.End ℤ (ZMod 2)) :=
    ⟨⟨1, 0, fun h => absurd (LinearMap.congr_fun h 1) (by decide)⟩⟩
  obtain ⟨i⟩ := b.index_nonempty
  have h := congrArg (fun f => b.repr f i) (h2 (b i))
  simp only [map_add, Module.Basis.repr_self, Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Int.reduceAdd, map_zero, Finsupp.coe_zero, Pi.zero_apply, OfNat.ofNat_ne_zero] at h

/-- The unipotent representation of `ℤ` on `ℚ²`, `n ↦ [[1, n], [0, 1]]`. -/
def unipotentRep : Representation ℚ (Multiplicative ℤ) (Fin 2 → ℚ) where
  toFun n := Matrix.toLin' !![1, (n.toAdd : ℚ); 0, 1]
  map_one' := by
    rw [toAdd_one, Int.cast_zero, Module.End.one_eq_id, ← Matrix.toLin'_one]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_mul' m n := by
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [toAdd_mul, Int.cast_add, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.mul_apply, Fin.sum_univ_two, one_mul, mul_one, zero_mul, mul_zero, add_zero,
        zero_add]
    ring

/-- Non-instance: the unipotent representation `n ↦ [[1, n], [0, 1]]` of `ℤ` on `ℚ²` is not an
endopermutation module, although `End_ℚ(ℚ²)` is free (of rank `4`). A stable basis is finite, so
some two powers `u^k ≠ u^l` of the generator would conjugate it, hence all of `End(ℚ²)`, alike;
but `u^k E₂₁ u^{-k}` sends `e₁` to `(k, 1)`.
Catalogue: rt-def-endopermutation-module. -/
theorem not_isEndopermutation_unipotentRep : ¬ unipotentRep.IsEndopermutation := by
  rintro ⟨ι, b, hb⟩
  have := Module.Finite.finite_basis b
  choose τ hτ using hb (Multiplicative.ofAdd 1)
  have hpow : ∀ (k : ℕ) (i : ι), b (τ^[k] i) =
      unipotentRep (Multiplicative.ofAdd 1 ^ k) * b i *
        unipotentRep (Multiplicative.ofAdd 1 ^ k)⁻¹ := by
    intro k
    induction k with
    | zero =>
      intro i
      simp only [Function.iterate_zero, id, pow_zero, inv_one, map_one, one_mul, mul_one]
    | succ k ih =>
      intro i
      rw [Function.iterate_succ_apply', hτ, ih, pow_succ', mul_inv_rev, map_mul, map_mul]
      simp only [mul_assoc]
  obtain ⟨k, l, hkl, h⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ => τ^[k]
  have hc := b.ext
    (f₁ := LinearMap.mulLeft ℚ (unipotentRep (Multiplicative.ofAdd 1 ^ k)) ∘ₗ
      LinearMap.mulRight ℚ (unipotentRep (Multiplicative.ofAdd 1 ^ k)⁻¹))
    (f₂ := LinearMap.mulLeft ℚ (unipotentRep (Multiplicative.ofAdd 1 ^ l)) ∘ₗ
      LinearMap.mulRight ℚ (unipotentRep (Multiplicative.ofAdd 1 ^ l)⁻¹)) fun i => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      ← mul_assoc, ← hpow, h]
  have := congrArg (fun f => (f (Matrix.toLin' !![0, 0; 1, 0]) ![1, 0]) 0) hc
  simp only [unipotentRep, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_pow, toAdd_ofAdd,
    Int.nsmul_eq_mul, mul_one, Int.cast_natCast, toAdd_inv, Int.cast_neg, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, Fin.isValue,
    Module.End.mul_apply, Matrix.toLin'_apply, Matrix.mulVec_cons, Nat.succ_eq_add_one,
    Nat.reduceAdd, one_smul, zero_smul, Matrix.mulVec_empty, add_zero, Matrix.cons_mulVec,
    dotProduct,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.head_cons, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, Matrix.empty_mulVec, Matrix.mulVec, Matrix.of_apply,
    Matrix.cons_val', zero_add, Nat.cast_inj] at this
  exact hkl this

end Representation
