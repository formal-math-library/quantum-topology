import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RepresentationTheory.Induced

open Finsupp TensorProduct

universe u v w

noncomputable section

/-- A Yetter–Drinfeld module over the group `Γ`: a representation `ρ` of `Γ` on `V` with a
`kΓ`-coaction `δ : V → Γ →₀ V`, `δ v = Σ_g g ⊗ v_g`, that is counital and coassociative (so `V` is
`Γ`-graded by `V_g = {v | δ v = g ⊗ v}`) and satisfies `δ(g·v) = g v_(-1) g⁻¹ ⊗ g·v_(0)`.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §1.2, unnumbered (p. 7, prose).
Catalogue: rt-def-yetter-drinfeld-module-group. -/
structure YetterDrinfeldRepresentation (k : Type u) (Γ : Type v) (V : Type w) [CommSemiring k]
    [Group Γ] [AddCommMonoid V] [Module k V] where
  /-- The action of `Γ`. -/
  ρ : Representation k Γ V
  /-- The coaction `δ v = Σ_g g ⊗ v_g`. -/
  coaction : V →ₗ[k] Γ →₀ V
  /-- Counit: `Σ_g v_g = v`. -/
  sum_coaction : ∀ v, (coaction v).sum (fun _ w => w) = v
  /-- Coassociativity: `δ(v_g) = g ⊗ v_g`. -/
  coaction_coaction : ∀ v g, coaction (coaction v g) = single g (coaction v g)
  /-- The Yetter–Drinfeld condition: `(g·v)_{ghg⁻¹} = g·v_h`. -/
  coaction_ρ : ∀ g h v, coaction (ρ g v) (g * h * g⁻¹) = ρ g (coaction v h)

namespace YetterDrinfeldRepresentation

variable {k : Type u} {Γ : Type v} {V : Type w} [CommSemiring k] [Group Γ] [AddCommMonoid V]
  [Module k V] (Y : YetterDrinfeldRepresentation k Γ V)

/-- The homogeneous component `V_g = {v ∈ V | δ(v) = g ⊗ v}`.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §1.2, unnumbered (p. 7, prose).
Catalogue: rt-def-yetter-drinfeld-module-group. -/
def component (g : Γ) : Submodule k V := LinearMap.eqLocus Y.coaction (lsingle g)

/-- A morphism of Yetter–Drinfeld modules over `Γ` (a morphism of `Γ_Γ YD`): a linear map
commuting with the actions and the coactions.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §1.2, unnumbered (p. 7, prose).
Catalogue: rt-def-yetter-drinfeld-module-group. -/
@[ext]
structure Hom {W : Type*} [AddCommMonoid W] [Module k W] (Y' : YetterDrinfeldRepresentation k Γ W)
    where
  /-- The underlying linear map. -/
  toLinearMap : V →ₗ[k] W
  map_ρ : ∀ g v, toLinearMap (Y.ρ g v) = Y'.ρ g (toLinearMap v)
  map_coaction : ∀ v, (Y.coaction v).mapRange toLinearMap (map_zero _) = Y'.coaction (toLinearMap v)

/-- The identity morphism of a Yetter–Drinfeld module.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §1.2, unnumbered (p. 7, prose).
Catalogue: rt-def-yetter-drinfeld-module-group. -/
protected def Hom.id : Y.Hom Y where
  toLinearMap := LinearMap.id
  map_ρ _ _ := rfl
  map_coaction _ := mapRange_id _

variable {Y} in
/-- The composite `g ∘ f` of morphisms of Yetter–Drinfeld modules.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §1.2, unnumbered (p. 7, prose).
Catalogue: rt-def-yetter-drinfeld-module-group. -/
def Hom.comp {W W' : Type*} [AddCommMonoid W] [Module k W] [AddCommMonoid W'] [Module k W']
    {Y' : YetterDrinfeldRepresentation k Γ W} {Y'' : YetterDrinfeldRepresentation k Γ W'}
    (g : Y'.Hom Y'') (f : Y.Hom Y') : Y.Hom Y'' where
  toLinearMap := g.toLinearMap ∘ₗ f.toLinearMap
  map_ρ a v := by simp only [LinearMap.comp_apply, f.map_ρ, g.map_ρ]
  map_coaction v := by
    rw [LinearMap.comp_apply, ← g.map_coaction, ← f.map_coaction, mapRange_mapRange]
    rfl

end YetterDrinfeldRepresentation

/-- The category `Γ_Γ YD` of Yetter–Drinfeld modules over `Γ`: a bundled `k`-module with a
`YetterDrinfeldRepresentation` structure; morphisms are `YetterDrinfeldRepresentation.Hom`.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §1.2, unnumbered (p. 7, prose).
Catalogue: rt-def-yetter-drinfeld-module-group. -/
structure YetterDrinfeldRepresentationCat (k : Type u) (Γ : Type v) [CommSemiring k] [Group Γ]
    where
  /-- The underlying module. -/
  carrier : Type w
  [isAddCommMonoid : AddCommMonoid carrier]
  [isModule : Module k carrier]
  /-- The Yetter–Drinfeld structure. -/
  str : YetterDrinfeldRepresentation k Γ carrier

attribute [instance] YetterDrinfeldRepresentationCat.isAddCommMonoid
  YetterDrinfeldRepresentationCat.isModule

/-- `Γ_Γ YD` is a category, with identities `Hom.id` and composition `Hom.comp`.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §1.2, unnumbered (p. 7, prose).
Catalogue: rt-def-yetter-drinfeld-module-group. -/
instance YetterDrinfeldRepresentationCat.instCategory (k : Type u) (Γ : Type v) [CommSemiring k]
    [Group Γ] : CategoryTheory.Category.{w} (YetterDrinfeldRepresentationCat.{u, v, w} k Γ) where
  Hom X Y := X.str.Hom Y.str
  id X := YetterDrinfeldRepresentation.Hom.id X.str
  comp f g := g.comp f
  id_comp _ := YetterDrinfeldRepresentation.Hom.ext rfl
  comp_id _ := YetterDrinfeldRepresentation.Hom.ext rfl
  assoc _ _ _ := YetterDrinfeldRepresentation.Hom.ext rfl

namespace YetterDrinfeldRepresentation

variable {k : Type u} {Γ : Type v} {V : Type w} [Field k] [Group Γ] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] (Y : YetterDrinfeldRepresentation k Γ V)

/-- The dual `V* = Hom(V, k)` of a finite-dimensional Yetter–Drinfeld module: `(g·f)(v) = f(g⁻¹v)`
and `f_(-1) f_(0)(v) = S⁻¹(v_(-1)) f(v_(0))`, i.e. `δ(f) = Σ_x x ⊗ (f ∘ (v ↦ v_{x⁻¹}))`.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §1.2, unnumbered, prose following
equation (1.5) (p. 6).
Catalogue: rt-con-dual-finite-dimensional-yetter-drinfeld-module-rigidity-h-h-. -/
def dual : YetterDrinfeldRepresentation k Γ (Module.Dual k V) :=
  have hfin : {h : Γ | lapply h ∘ₗ Y.coaction ≠ 0}.Finite := by
    refine (Set.finite_iUnion fun i =>
      (Y.coaction (Module.finBasis k V i)).support.finite_toSet).subset fun h hh => ?_
    by_contra hn
    simp only [Set.mem_iUnion, Finset.mem_coe, mem_support_iff, not_exists, not_not] at hn
    exact hh ((Module.finBasis k V).ext fun i => by
      simpa only [LinearMap.coe_comp, Function.comp_apply, lapply_apply, LinearMap.zero_apply]
        using hn i)
  { ρ := Y.ρ.dual
    coaction :=
      { toFun := fun f => onFinset (hfin.toFinset.map (Equiv.inv Γ).toEmbedding)
          (fun x => f ∘ₗ lapply x⁻¹ ∘ₗ Y.coaction) fun x hx => Finset.mem_map.2
            ⟨x⁻¹, hfin.mem_toFinset.2 fun h0 => hx (by rw [h0, LinearMap.comp_zero]), inv_inv x⟩
        map_add' := fun f f' => by
          ext
          simp only [ne_eq, onFinset_apply, LinearMap.coe_comp, Function.comp_apply, lapply_apply,
            LinearMap.add_apply, coe_add, coe_onFinset, Pi.add_apply]
        map_smul' := fun c f => by
          ext
          simp only [ne_eq, onFinset_apply, LinearMap.coe_comp, LinearMap.coe_smul,
            Function.comp_apply, lapply_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            coe_smul, coe_onFinset, LinearMap.smul_apply] }
    sum_coaction := fun f => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [onFinset_sum _ fun _ => rfl, Finset.sum_map]
      ext v
      have hs := sum_of_support_subset (Y.coaction v) (s := hfin.toFinset)
        (fun h hh => hfin.mem_toFinset.2 fun h0 => mem_support_iff.1 hh
          (by simpa only [LinearMap.coe_comp, Function.comp_apply, lapply_apply,
            LinearMap.zero_apply] using LinearMap.congr_fun h0 v)) (fun _ w => w) fun _ _ => rfl
      simp only [Y.sum_coaction] at hs
      simp only [ne_eq, Function.Embedding.coeFn_mk, Equiv.inv_apply, inv_inv,
        LinearMap.coe_sum, LinearMap.coe_comp, Finset.sum_apply, Function.comp_apply, lapply_apply]
      rw [← map_sum, ← hs]
    coaction_coaction := fun f x => by
      ext y v
      by_cases hxy : x = y
      · subst hxy
        simp only [ne_eq, LinearMap.coe_mk, AddHom.coe_mk, onFinset_apply, LinearMap.coe_comp,
          Function.comp_apply, lapply_apply, Y.coaction_coaction, single_eq_same]
      · simp only [ne_eq, LinearMap.coe_mk, AddHom.coe_mk, onFinset_apply, LinearMap.coe_comp,
          Function.comp_apply, lapply_apply, Y.coaction_coaction, inv_inj, hxy, not_false_eq_true,
          single_eq_of_ne, map_zero, Ne.symm hxy, LinearMap.zero_apply]
    coaction_ρ := fun g h f => by
      ext v
      simp only [LinearMap.coe_mk, AddHom.coe_mk, onFinset_apply, LinearMap.coe_comp,
        Function.comp_apply, lapply_apply, Representation.dual_apply,
        Module.Dual.transpose_apply]
      rw [show (g * h * g⁻¹)⁻¹ = g * h⁻¹ * g⁻¹ by simp only [mul_assoc, mul_inv_rev, inv_inv],
        ← Y.coaction_ρ g⁻¹, show g⁻¹ * (g * h⁻¹ * g⁻¹) * g⁻¹⁻¹ = h⁻¹ by
          simp only [mul_assoc, inv_mul_cancel_left, inv_inv, inv_mul_cancel, mul_one]] }

end YetterDrinfeldRepresentation

namespace YetterDrinfeldRepresentation

open Representation

variable {k : Type u} {Γ : Type v} [CommRing k] [Group Γ] (t : Γ) {U : Type w} [AddCommGroup U]
  [Module k U] (σ : Representation k (Subgroup.centralizer {t}) U)

/-- The induced Yetter–Drinfeld module `M(t,U) = kΓ ⊗_{kΓ_t} U` of a representation `U` of the
centralizer `Γ_t`, with the induced action and `δ(g ⊗ u) = gtg⁻¹ ⊗ (g ⊗ u)`; on Mathlib's
`IndV`, whose `⟦x ⊗ u⟧` is the source's `x⁻¹ ⊗ u`, `δ⟦x ⊗ u⟧ = x⁻¹tx ⊗ ⟦x ⊗ u⟧`.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §3.4, unnumbered, pp. 29-30, prose.
Catalogue: rt-con-induced-yetter-drinfeld-module-m-centralizer-representation. -/
def induced :
    YetterDrinfeldRepresentation k Γ (IndV (Subgroup.centralizer {t}).subtype σ) :=
  let δ : IndV (Subgroup.centralizer {t}).subtype σ →ₗ[k]
      Γ →₀ IndV (Subgroup.centralizer {t}).subtype σ :=
    Coinvariants.lift _ (TensorProduct.lift ((Finsupp.lsum k fun x : Γ =>
      LinearMap.toSpanSingleton k _ (lsingle (x⁻¹ * t * x) ∘ₗ IndV.mk _ σ x)) ∘ₗ
        (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)) fun c => by
      refine TensorProduct.ext (MonoidAlgebra.lhom_ext' fun x =>
        LinearMap.ext_ring (LinearMap.ext fun u => ?_))
      have hc : ((c : Γ)⁻¹ * t * c) = t := by
        rw [mul_assoc, ← Subgroup.mem_centralizer_singleton_iff.1 c.2, inv_mul_cancel_left]
      have hc' : (c : Γ)⁻¹ * (t * (c * x)) = t * x := by rw [← mul_assoc, ← mul_assoc, hc]
      have e := Coinvariants.mk_self_apply
        (tprod ((leftRegular k Γ).comp (Subgroup.centralizer {t}).subtype) σ) c
        (MonoidAlgebra.single x (1 : k) ⊗ₜ[k] u)
      simp only [tprod_apply, MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply,
        map_tmul, ofMulAction_single, smul_eq_mul] at e
      simp only [mul_assoc, tprod_apply, MonoidHom.coe_comp, Subgroup.coe_subtype,
        Function.comp_apply, LinearMap.coe_comp, MonoidAlgebra.lsingle_apply,
        LinearMap.compr₂ₛₗ_apply, mk_apply, map_tmul, ofMulAction_single, smul_eq_mul, lift.tmul,
        coe_lsum, LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply,
        MonoidAlgebra.coeff_single, mul_inv_rev, hc', LinearMap.toSpanSingleton_apply, zero_smul,
        sum_single_index, one_smul, e, lsingle_apply]
  { ρ := ind (Subgroup.centralizer {t}).subtype σ
    coaction := δ
    sum_coaction := fun v => by
      have H : Finsupp.lsum k (fun _ : Γ => LinearMap.id) ∘ₗ δ = LinearMap.id :=
        IndV.hom_ext _ _ fun x => LinearMap.ext fun u => by
          simp only [LinearMap.coe_comp, coe_lsum, LinearMap.id_coe, Function.comp_apply, mk_apply,
            Coinvariants.lift_mk, lift.tmul, LinearEquiv.coe_coe,
            MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
            LinearMap.toSpanSingleton_apply, zero_smul, sum_single_index, one_smul, lsingle_apply,
            id_eq, LinearMap.id_comp, δ]
      exact LinearMap.congr_fun H v
    coaction_coaction := fun v g => by
      have H : δ ∘ₗ lapply g ∘ₗ δ = lsingle g ∘ₗ lapply g ∘ₗ δ :=
        IndV.hom_ext _ _ fun x => LinearMap.ext fun u => by
          by_cases hx : x⁻¹ * t * x = g
          · subst hx
            simp only [LinearMap.coe_comp, Function.comp_apply, mk_apply, Coinvariants.lift_mk,
              lift.tmul, coe_lsum, LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply,
              MonoidAlgebra.coeff_single, LinearMap.toSpanSingleton_apply, zero_smul,
              sum_single_index, one_smul, lsingle_apply, lapply_apply, single_eq_same, δ]
          · simp only [LinearMap.coe_comp, Function.comp_apply, mk_apply, Coinvariants.lift_mk,
              lift.tmul, coe_lsum, LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply,
              MonoidAlgebra.coeff_single, LinearMap.toSpanSingleton_apply, sum_single_index,
              one_smul, lsingle_apply, lapply_apply, ne_eq, hx, not_false_eq_true,
              single_eq_of_ne', map_zero, δ]
      simpa only [LinearMap.coe_comp, Function.comp_apply, lapply_apply, lsingle_apply] using
        LinearMap.congr_fun H v
    coaction_ρ := fun g h v => by
      have H : δ ∘ₗ ind _ σ g = mapRange.linearMap (ind _ σ g) ∘ₗ
          lmapDomain _ k (fun y => g * y * g⁻¹) ∘ₗ δ :=
        IndV.hom_ext _ _ fun x => LinearMap.ext fun u => by
          simp only [mul_assoc, ind_apply, LinearMap.coe_comp, Function.comp_apply, mk_apply,
            Coinvariants.map_mk, IntertwiningMap.coe_mk, LinearMap.rTensor_tmul,
            MonoidAlgebra.mapDomainLinearMap_single, Coinvariants.lift_mk, lift.tmul, coe_lsum,
            LinearEquiv.coe_coe, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
            mul_inv_rev, inv_inv, LinearMap.toSpanSingleton_apply, zero_smul, sum_single_index,
            one_smul, lsingle_apply, lmapDomain_apply, mapDomain_single, mapRange.linearMap_apply,
            mapRange_single, δ]
      have hinj : Function.Injective fun y => g * y * g⁻¹ := fun a b e => by
        simpa only [mul_left_inj, mul_right_inj] using e
      simpa only [ind_apply, LinearMap.coe_comp, Function.comp_apply, lmapDomain_apply,
        mapRange.linearMap_apply, mapRange_apply, mapDomain_apply hinj] using
        congrArg (· (g * h * g⁻¹)) (LinearMap.congr_fun H v) }

end YetterDrinfeldRepresentation

/-- A cocycle on a conjugation-stable subset `T ⊆ Γ` (a union of conjugacy classes):
`φ : Γ × T → kˣ` with `φ(1,t) = 1` (3.12) and `φ(gh,t) = φ(g, hth⁻¹) φ(h,t)` (3.13).
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §3.4, unnumbered, eq. (3.12)-(3.13).
Catalogue: rt-def-cocycle-function-conjugation-stable-subset-group. -/
structure ConjugationCocycle (k : Type u) [Monoid k] {Γ : Type v} [Group Γ]
    (T : SubMulAction (ConjAct Γ) Γ) where
  /-- The function `φ : Γ × T → kˣ`. -/
  toFun : Γ → T → kˣ
  map_one : ∀ t, toFun 1 t = 1
  map_mul : ∀ g h t, toFun (g * h) t = toFun g (ConjAct.toConjAct h • t) * toFun h t

namespace Equiv.Perm

/-- The transpositions of `S_n`, a conjugation-stable subset.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, Definition 3.12.
Catalogue: rt-def-order-cocycle-conjugacy-class-transpositions-s-n. -/
def transpositions (n : ℕ) : SubMulAction (ConjAct (Perm (Fin n))) (Perm (Fin n)) where
  carrier := {σ | σ.IsSwap}
  smul_mem' := by
    rintro g _ ⟨x, y, hxy, rfl⟩
    exact ⟨ConjAct.ofConjAct g x, ConjAct.ofConjAct g y, (ConjAct.ofConjAct g).injective.ne hxy,
      by rw [ConjAct.smul_def, swap_apply_apply]⟩

/-- The order cocycle (3.17) on the transpositions of `S_n`: for `i < j`, `φ(g,(ij)) = 1` if
`g(i) < g(j)` and `φ(g,(ij)) = -1` if `g(i) > g(j)`.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, Definition 3.12.
Catalogue: rt-def-order-cocycle-conjugacy-class-transpositions-s-n. -/
def orderCocycle (k : Type u) [Ring k] (n : ℕ) : ConjugationCocycle k (transpositions n) where
  toFun g t := if ∃ i j, i < j ∧ (t : Perm (Fin n)) i = j ∧ g j < g i then -1 else 1
  map_one t := if_neg fun ⟨_, _, hij, _, h⟩ => lt_asymm hij h
  map_mul g h t := by
    obtain ⟨a, b, hab, ht⟩ := t.2
    have K : ∀ (a b : Fin n) (g : Perm (Fin n)), a ≠ b →
        ((∃ i j, i < j ∧ swap a b i = j ∧ g j < g i) ↔ (a < b ↔ g b < g a)) := by
      intro a b g hab
      constructor
      · rintro ⟨i, j, hij, rfl, hg⟩
        rcases (swap_apply_ne_self_iff.1 hij.ne').2 with rfl | rfl
        · rw [swap_apply_left] at hij hg; exact iff_of_true hij hg
        · rw [swap_apply_right] at hij hg; exact iff_of_false (lt_asymm hij) (lt_asymm hg)
      · intro hiff
        rcases lt_or_gt_of_ne hab with h1 | h1
        · exact ⟨a, b, h1, swap_apply_left a b, hiff.1 h1⟩
        · exact ⟨b, a, h1, swap_apply_right a b, lt_of_le_of_ne
            (not_lt.1 fun h2 => lt_asymm h1 (hiff.2 h2)) (g.injective.ne hab)⟩
    have ht' : ((ConjAct.toConjAct h • t : transpositions n) : Perm (Fin n)) = swap (h a) (h b) :=
      by rw [SubMulAction.val_smul, ConjAct.toConjAct_smul, ht, swap_apply_apply]
    simp only [ht, ht', K a b (g * h) hab, K a b h hab, K (h a) (h b) g (h.injective.ne hab)]
    rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne (h.injective.ne hab) with h2 | h2 <;>
    rcases lt_or_gt_of_ne (g.injective.ne (h.injective.ne hab)) with h3 | h3 <;>
    simp only [h1, h2, h3, lt_asymm h1, lt_asymm h2, lt_asymm h3, coe_mul, Function.comp_apply,
      iff_true, iff_false, not_true_eq_false, ↓reduceIte, mul_one, mul_neg, neg_neg]

end Equiv.Perm

namespace ConjugationCocycle

variable {k : Type u} [CommSemiring k] {Γ : Type v} [Group Γ] {T : SubMulAction (ConjAct Γ) Γ}
  (φ : ConjugationCocycle k T)

/-- The action `g·x_t = φ(g,t) x_{gtg⁻¹}` (3.14) of `Γ` on `V(Γ,T,φ)`, basis `x_t = single t 1`.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §3.4, unnumbered, eq. (3.14)-(3.15),
p. 29.
Catalogue: rt-con-yetter-drinfeld-module-v-attached-conjugation-cocycle. -/
def representation : Representation k Γ (T →₀ k) where
  toFun g := Finsupp.lsum k fun t => ((φ.toFun g t : kˣ) : k) • lsingle (ConjAct.toConjAct g • t)
  map_one' := by
    ext t
    simp only [φ.map_one, Units.val_one, ConjAct.toConjAct_one, one_smul, lsum_comp_lsingle,
      lsingle_apply, LinearMap.coe_comp, Function.comp_apply, Module.End.one_apply]
  map_mul' g h := by
    ext t
    simp only [φ.map_mul, Units.val_mul, ConjAct.toConjAct_mul, lsum_comp_lsingle,
      LinearMap.smul_apply, lsingle_apply, smul_single, smul_eq_mul, mul_one, LinearMap.coe_comp,
      Function.comp_apply, Module.End.mul_apply, coe_lsum, LinearMap.coe_smul, Pi.smul_apply,
      single_zero, smul_zero, sum_single_index, smul_smul]

/-- The coaction `δ(x_t) = t ⊗ x_t` (3.15) of `V(Γ,T,φ)`.
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §3.4, unnumbered, eq. (3.14)-(3.15),
p. 29.
Catalogue: rt-con-yetter-drinfeld-module-v-attached-conjugation-cocycle. -/
def coaction : (T →₀ k) →ₗ[k] Γ →₀ (T →₀ k) := Finsupp.lsum k fun t => lsingle (t : Γ) ∘ₗ lsingle t

/-- The Yetter–Drinfeld module `V(Γ,T,φ)` with basis `x_t = single t 1`, `t ∈ T`, action
`g·x_t = φ(g,t) x_{gtg⁻¹}` (3.14) and coaction `δ(x_t) = t ⊗ x_t` (3.15).
See more: Andruskiewitsch–Schneider, Pointed Hopf algebras, §3.4, unnumbered, eq. (3.14)-(3.15),
p. 29.
Catalogue: rt-con-yetter-drinfeld-module-v-attached-conjugation-cocycle. -/
def yetterDrinfeld : YetterDrinfeldRepresentation k Γ (T →₀ k) where
  ρ := φ.representation
  coaction := coaction
  sum_coaction v := by
    induction v using Finsupp.induction_linear with
    | zero => simp only [map_zero, sum_zero_index]
    | add f g hf hg => simp_all only [map_add, implies_true, sum_add_index']
    | single t a =>
      simp only [coaction, coe_lsum, LinearMap.coe_comp, Function.comp_apply, lsingle_apply,
        single_zero, sum_single_index]
  coaction_coaction v g := by
    induction v using Finsupp.induction_linear with
    | zero => simp only [map_zero, coe_zero, Pi.zero_apply, single_zero]
    | add f f' hf hf' => simp_all only [map_add, coe_add, Pi.add_apply, single_add]
    | single t a =>
      by_cases h : (t : Γ) = g
      · simp only [coaction, coe_lsum, LinearMap.coe_comp, h, Function.comp_apply, lsingle_apply,
          single_zero, sum_single_index, single_eq_same]
      · simp only [coaction, coe_lsum, LinearMap.coe_comp, Function.comp_apply, lsingle_apply,
          single_zero, sum_single_index, ne_eq, h, not_false_eq_true, single_eq_of_ne',
          sum_zero_index]
  coaction_ρ g h v := by
    induction v using Finsupp.induction_linear with
    | zero => simp only [map_zero, coe_zero, Pi.zero_apply]
    | add f f' hf hf' => simp only [map_add, coe_add, Pi.add_apply, hf, hf']
    | single t a =>
      by_cases hth : (t : Γ) = h
      · subst hth
        simp only [coaction, representation, MonoidHom.coe_mk, OneHom.coe_mk, coe_lsum,
          LinearMap.coe_smul, Pi.smul_apply, lsingle_apply, single_zero, smul_zero,
          sum_single_index, smul_single, smul_eq_mul, LinearMap.coe_comp, SetLike.val_smul,
          ConjAct.toConjAct_smul, Function.comp_apply, single_eq_same]
      · simp only [coaction, representation, MonoidHom.coe_mk, OneHom.coe_mk, coe_lsum,
          LinearMap.coe_smul, Pi.smul_apply, lsingle_apply, single_zero, smul_zero,
          sum_single_index, smul_single, smul_eq_mul, LinearMap.coe_comp, SetLike.val_smul,
          ConjAct.toConjAct_smul, Function.comp_apply, ne_eq, mul_left_inj, mul_right_inj, hth,
          not_false_eq_true, single_eq_of_ne', sum_zero_index]

end ConjugationCocycle

end
