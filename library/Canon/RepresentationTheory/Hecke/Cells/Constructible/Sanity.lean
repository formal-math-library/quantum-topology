import Canon.RepresentationTheory.Hecke.Asymptotic.Sanity
import Canon.RepresentationTheory.Hecke.Cells.Constructible
import Canon.RepresentationTheory.Hecke.Cells.Sanity
import Mathlib.LinearAlgebra.Transvection.Basic

noncomputable section

open CategoryTheory LaurentPolynomial TensorProduct

namespace Subgroup

variable {G : Type*} [Group G] (L : Subgroup G)

/-- For `L = 1`, `Z_L = 1`.
Catalogue: rt-con-group-m-n-l-z-l-decomposition-w-sanity-1. -/
theorem centerInNormalizer_bot : (⊥ : Subgroup G).centerInNormalizer = ⊥ := by
  ext n
  refine ⟨fun h ↦ mem_bot.2 (Subtype.ext (mem_bot.1 (mem_subgroupOf.1 (mem_inf.1 h).1))),
    fun h ↦ ?_⟩
  rw [mem_bot.1 h]
  exact one_mem _

/-- For `L = G`, `Z_L` is the centre of `G` (so `M = G/Z(G)`).
Catalogue: rt-con-group-m-n-l-z-l-decomposition-w-sanity-2. -/
theorem centerInNormalizer_top_map :
    (⊤ : Subgroup G).centerInNormalizer.map (normalizer ((⊤ : Subgroup G) : Set G)).subtype =
      center G := by
  ext g
  rw [mem_map, mem_center_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩ h
    have hk := (mem_inf.1 hn).2
    rw [normalizerMonoidHom_ker, mem_subgroupOf, mem_centralizer_iff] at hk
    exact hk h (mem_top h)
  · intro hg
    refine ⟨⟨g, fun h ↦ iff_of_true (mem_top h) (mem_top _)⟩,
      mem_inf.2 ⟨mem_subgroupOf.2 (mem_top _), ?_⟩, rfl⟩
    rw [normalizerMonoidHom_ker, mem_subgroupOf, mem_centralizer_iff]
    exact fun h _ ↦ hg h

/-- The piece `M_1` is the image of `L` in `M` (`L_ad`).
Catalogue: rt-con-group-m-n-l-z-l-decomposition-w-sanity-3. -/
theorem normalizerModCenterPiece_one :
    L.normalizerModCenterPiece 1 = Set.range fun l : L ↦
      (QuotientGroup.mk (⟨l, le_normalizer l.2⟩ : normalizer (L : Set G)) :
        L.NormalizerModCenter) := by
  have key : ∀ n : normalizer (L : Set G),
      L.normalizerModCenterToQuotient (QuotientGroup.mk n) = 1 ↔ (n : G) ∈ L := fun n ↦ by
    rw [normalizerModCenterToQuotient, QuotientGroup.lift_mk', QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, mem_subgroupOf]
  ext m
  induction m using QuotientGroup.induction_on with | H n => ?_
  simp only [normalizerModCenterPiece, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range]
  rw [key]
  constructor
  · intro h
    exact ⟨⟨n, h⟩, rfl⟩
  · rintro ⟨l, hl⟩
    rw [← key, ← hl, key]
    exact l.2

/-- `n Z_L ∈ M` acts on `L` by `l ↦ n l n⁻¹`.
Catalogue: rt-con-group-m-n-l-z-l-decomposition-w-sanity-4. -/
theorem normalizerModCenterConj_mk (n : normalizer (L : Set G)) (l : L) :
    ((L.normalizerModCenterConj (n : L.NormalizerModCenter) l : L) : G) = n * l * n⁻¹ :=
  rfl

end Subgroup

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- `w₀^J` lies in `W_J` and has maximal length there.
Catalogue: rt-con-involutions-k-attached-k-k-sanity-helper. -/
theorem parabolicLongestElement_spec (J : Set B) (h : Finite (cs.parabolicSubgroup J)) :
    cs.parabolicLongestElement J h ∈ cs.parabolicSubgroup J ∧
      ∀ y ∈ cs.parabolicSubgroup J, cs.length y ≤ cs.length (cs.parabolicLongestElement J h) := by
  unfold parabolicLongestElement
  exact (Set.exists_max_image (cs.parabolicSubgroup J : Set W) cs.length (Set.toFinite _)
    ⟨1, (cs.parabolicSubgroup J).one_mem⟩).choose_spec

/-- `w₀^∅ = 1`.
Catalogue: rt-con-involutions-k-attached-k-k-sanity-helper. -/
theorem parabolicLongestElement_of_eq_empty (J : Set B) (hJ : J = ∅)
    (h : Finite (cs.parabolicSubgroup J)) : cs.parabolicLongestElement J h = 1 := by
  subst hJ
  have hmem := (cs.parabolicLongestElement_spec ∅ h).1
  rwa [parabolicSubgroup, Set.image_empty, Subgroup.closure_empty, Subgroup.mem_bot] at hmem

/-- `w₀^{{s}} = s`.
Catalogue: rt-con-involutions-k-attached-k-k-sanity-helper. -/
theorem parabolicLongestElement_of_eq_singleton (i : B) (J : Set B) (hJ : J = {i})
    (h : Finite (cs.parabolicSubgroup J)) : cs.parabolicLongestElement J h = cs.simple i := by
  subst hJ
  obtain ⟨hmem, hmax⟩ := cs.parabolicLongestElement_spec {i} h
  have hsi : cs.simple i ∈ cs.parabolicSubgroup {i} := Subgroup.subset_closure ⟨i, rfl, rfl⟩
  rw [parabolicSubgroup, Set.image_singleton, Subgroup.mem_closure_singleton] at hmem
  obtain ⟨n, hn⟩ := hmem
  have h2 : cs.simple i ^ (2 : ℤ) = 1 := by rw [zpow_two, cs.simple_mul_simple_self]
  rw [zpow_eq_zpow_emod n h2] at hn
  rcases Int.emod_two_eq_zero_or_one n with h0 | h1
  · have := hmax _ hsi
    rw [← hn, h0, zpow_zero, cs.length_one, cs.length_simple] at this
    omega
  · rw [← hn, h1, zpow_one]

/-- Over `J = ∅`, `τ_{{s}} = s`.
Catalogue: rt-con-involutions-k-attached-k-k-sanity-1. -/
theorem relativeLongestElement_empty_singleton (i : B)
    (h₁ : Finite (cs.parabolicSubgroup (∅ ∪ {i}))) (h₂ : Finite (cs.parabolicSubgroup ∅)) :
    cs.relativeLongestElement ∅ {i} h₁ h₂ = cs.simple i := by
  rw [relativeLongestElement, cs.parabolicLongestElement_of_eq_singleton i _ (Set.empty_union _),
    cs.parabolicLongestElement_of_eq_empty ∅ rfl, mul_one]

/-- For `k = J = {s}`, `τ_k = 1`.
Catalogue: rt-con-involutions-k-attached-k-k-sanity-2. -/
theorem relativeLongestElement_self (i : B) (h₁ : Finite (cs.parabolicSubgroup ({i} ∪ {i})))
    (h₂ : Finite (cs.parabolicSubgroup {i})) : cs.relativeLongestElement {i} {i} h₁ h₂ = 1 := by
  rw [relativeLongestElement, cs.parabolicLongestElement_of_eq_singleton i _ (Set.union_self _),
    cs.parabolicLongestElement_of_eq_singleton i _ rfl, cs.simple_mul_simple_self]

end CoxeterSystem

namespace LusztigSymbol

/-- `a = 2`, `k = 1`: `(0, 4 / 2)` induces the single symbol `(0, 6 / 2)`.
Catalogue: rt-con-parabolic-induction-symbols-s-k-x-w-l-w-n-sanity-1. -/
theorem inducedFromParabolic_unique :
    inducedFromParabolic 2 1 ⟨{0, 4}, {2}⟩ = {⟨{0, 6}, {2}⟩} := by
  decide

/-- `a = 2`, `k = 1`: `(0, 2 / 2)` (a tie across the rows) induces `(0, 4 / 2)` and `(0, 2 / 4)`.
Catalogue: rt-con-parabolic-induction-symbols-s-k-x-w-l-w-n-sanity-2. -/
theorem inducedFromParabolic_tie :
    inducedFromParabolic 2 1 ⟨{0, 2}, {2}⟩ = {⟨{0, 4}, {2}⟩, ⟨{0, 2}, {4}⟩} := by
  decide

/-- A symbol with `3` entries induces nothing for `k = 4`.
Catalogue: rt-con-parabolic-induction-symbols-s-k-x-w-l-w-n-sanity-3. -/
theorem inducedFromParabolic_too_short : inducedFromParabolic 2 4 ⟨{0, 2}, {2}⟩ = ∅ := by
  decide

end LusztigSymbol

namespace CoxeterSystem

variable {B W H G : Type} [Group W] [Group G] [Ring H] [Algebra ℤ[T;T⁻¹] H] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (t c : Module.Basis W ℤ[T;T⁻¹] H) (e : W ≃* G)

/-- `T_w†` is `sgn(w) w` at `v = 1`. -/
theorem daggerAtOne_basis (w : W) :
    cs.daggerAtOne t e (t w) = MonoidAlgebra.single (e w) ((-1) ^ cs.length w) := by
  rw [daggerAtOne, Module.Basis.repr_self, Finsupp.sum_single_index (by simp), map_one, mul_one]

/-- `h ↦ h†` at `v = 1` is linear over `v ↦ 1`. -/
def daggerAtOneHom : H →ₛₗ[eval₂ (Int.castRingHom ℂ) 1] MonoidAlgebra ℂ G where
  toFun := cs.daggerAtOne t e
  map_add' h h' := by
    rw [daggerAtOne, map_add]
    exact Finsupp.sum_add_index' (fun w ↦ by simp) fun w p q ↦ by
      rw [map_add, mul_add, MonoidAlgebra.single_add]
  map_smul' p h := by
    rw [daggerAtOne, map_smul, Finsupp.sum_smul_index (fun w ↦ by simp), daggerAtOne,
      Finsupp.smul_sum]
    refine Finsupp.sum_congr fun w _ ↦ ?_
    rw [MonoidAlgebra.smul_single, map_mul, smul_eq_mul, mul_left_comm]

variable {cs t c e}

/-- There is at most one isomorphism `φ_C`. -/
theorem AsymptoticIso.eq (φ ψ : cs.AsymptoticIso t c e) : φ = ψ := by
  have h : φ.toLinearMap.comp (cs.daggerAtOneHom t e) =
      ψ.toLinearMap.comp (cs.daggerAtOneHom t e) :=
    c.ext fun x ↦ (φ.map_daggerAtOne x).trans (ψ.map_daggerAtOne x).symm
  have h' : φ.toLinearEquiv = ψ.toLinearEquiv := by
    refine LinearEquiv.toLinearMap_injective (MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext_ring ?_)
    have hg : cs.daggerAtOneHom t e ((-1 : ℤ[T;T⁻¹]) ^ cs.length (e.symm g) • t (e.symm g)) =
        MonoidAlgebra.single g 1 := by
      rw [LinearMap.map_smulₛₗ, map_pow, map_neg, map_one]
      change _ • cs.daggerAtOne t e (t (e.symm g)) = _
      rw [daggerAtOne_basis, MonoidAlgebra.smul_single, smul_eq_mul, ← mul_pow, neg_mul_neg,
        one_mul, one_pow, e.apply_symm_apply]
    have hw := LinearMap.congr_fun h ((-1 : ℤ[T;T⁻¹]) ^ cs.length (e.symm g) • t (e.symm g))
    rwa [LinearMap.comp_apply, LinearMap.comp_apply, hg] at hw
  cases φ
  cases ψ
  congr

end CoxeterSystem

namespace FDRep

variable {B W H G : Type} [Group W] [Ring H] [Algebra ℤ[T;T⁻¹] H] [Group G]
  {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {t c : Module.Basis W ℤ[T;T⁻¹] H} {e : W ≃* G}
  (φ : cs.AsymptoticIso t c e)

/-- `φ_C(g) ∈ J_C` acts on `E♠` as `g` acts on `E`.
Catalogue: rt-con-modules-e-ev-attached-w-module-e-relation-e-lr-x-sanity-1. -/
theorem asymptoticAction_apply_single (E : FDRep ℂ G) (g : G) :
    E.asymptoticAction φ (φ.toLinearEquiv (MonoidAlgebra.single g 1)) = E.ρ g := by
  simp [asymptoticAction]

/-- `E♠` is a `J_C`-module: `j j'` acts as `j'` and then `j`.
Catalogue: rt-con-modules-e-ev-attached-w-module-e-relation-e-lr-x-sanity-9. -/
theorem asymptoticAction_mul (E : FDRep ℂ G) (j j' : c.AsymptoticRing ℂ) :
    E.asymptoticAction φ (j * j') = E.asymptoticAction φ j * E.asymptoticAction φ j' := by
  obtain ⟨a, rfl⟩ := φ.toLinearEquiv.surjective j
  obtain ⟨b, rfl⟩ := φ.toLinearEquiv.surjective j'
  have h : φ.toLinearEquiv a * φ.toLinearEquiv b = φ.toLinearEquiv (a * b) := (φ.map_mul' a b).symm
  simp [h, asymptoticAction]

/-- A zero module is `∼LR` to no `x`.
Catalogue: rt-con-modules-e-ev-attached-w-module-e-relation-e-lr-x-sanity-2. -/
theorem not_isCellRelated_of_subsingleton (E : FDRep ℂ G) [Subsingleton E] (x : W) :
    ¬E.IsCellRelated φ x := by
  rintro ⟨y, -, hy⟩
  exact hy (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)

/-- If `t_y` acts nonzero on `E♠` and `y ∼LR x`, then `E ∼LR x` (the constructor).
Catalogue: rt-con-modules-e-ev-attached-w-module-e-relation-e-lr-x-sanity-helper. -/
theorem isCellRelated_of_antisymmRel (E : FDRep ℂ G) {x y : W}
    (h : AntisymmRel (cs.KLTwoSidedLE c) y x)
    (hy : E.asymptoticAction φ (c.asymptoticBasis ℂ y) ≠ 0) : E.IsCellRelated φ x :=
  ⟨y, h, hy⟩

/-- A nonzero `E` is `∼LR` to some `x`: `φ(1)` acts as the identity, so some `t_y` acts nonzero.
Catalogue: rt-con-modules-e-ev-attached-w-module-e-relation-e-lr-x-sanity-3. -/
theorem exists_isCellRelated (E : FDRep ℂ G) [Nontrivial E] :
    ∃ x : W, E.IsCellRelated φ x := by
  by_contra! h
  have h0 : E.asymptoticAction φ = 0 := (c.asymptoticBasis ℂ).ext fun y ↦ by
    by_contra hy
    exact h y ⟨y, ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩, hy⟩
  have h1 := E.asymptoticAction_apply_single φ 1
  rw [h0, LinearMap.zero_apply, map_one] at h1
  exact zero_ne_one h1

/-- `E ∼LR x` depends only on the two-sided cell of `x`.
Catalogue: rt-con-modules-e-ev-attached-w-module-e-relation-e-lr-x-sanity-8. -/
theorem isCellRelated_congr_right (E : FDRep ℂ G) {x x' : W}
    (h : AntisymmRel (cs.KLTwoSidedLE c) x' x) :
    E.IsCellRelated φ x' ↔ E.IsCellRelated φ x := by
  constructor
  · rintro ⟨y, hy, hne⟩
    exact ⟨y, ⟨hy.1.trans h.1, h.2.trans hy.2⟩, hne⟩
  · rintro ⟨y, hy, hne⟩
    exact ⟨y, ⟨hy.1.trans h.2, h.1.trans hy.2⟩, hne⟩

/-- `t_w` acts on `E_v = C(v) ⊗ E♠` as `1 ⊗ t_w`.
Catalogue: rt-con-modules-e-ev-attached-w-module-e-relation-e-lr-x-sanity-4. -/
theorem asymptoticActionRatFunc_basis_tmul (E : FDRep ℂ G) (w : W) (v : E) :
    E.asymptoticActionRatFunc φ (c.asymptoticBasis (RatFunc ℂ) w) (1 ⊗ₜ v) =
      1 ⊗ₜ E.asymptoticAction φ (c.asymptoticBasis ℂ w) v := by
  simp [asymptoticActionRatFunc, Module.Basis.constr_basis, LinearMap.baseChange_tmul]

/-- Modules with disjoint sets of related `x` are not `∼LR`.
Catalogue: rt-con-modules-e-ev-attached-w-module-e-relation-e-lr-x-sanity-5. -/
theorem not_isCellRelatedPair_of_disjoint (E E' : FDRep ℂ G)
    (hd : Disjoint (E.twoSidedCellOf φ) (E'.twoSidedCellOf φ)) :
    ¬E.IsCellRelatedPair φ E' := by
  rintro ⟨x, h₁, h₂⟩
  exact Set.disjoint_left.1 hd h₁ h₂

/-- `E ∼LR E'` is symmetric.
Catalogue: rt-con-modules-e-ev-attached-w-module-e-relation-e-lr-x-sanity-6. -/
theorem isCellRelatedPair_comm (E E' : FDRep ℂ G) :
    E.IsCellRelatedPair φ E' ↔ E'.IsCellRelatedPair φ E :=
  ⟨fun ⟨x, h₁, h₂⟩ ↦ ⟨x, h₂, h₁⟩, fun ⟨x, h₁, h₂⟩ ↦ ⟨x, h₂, h₁⟩⟩

/-- `E ∼LR E` iff `E ∼LR x` for some `x`.
Catalogue: rt-con-modules-e-ev-attached-w-module-e-relation-e-lr-x-sanity-7. -/
theorem isCellRelatedPair_self_iff (E : FDRep ℂ G) :
    E.IsCellRelatedPair φ E ↔ ∃ x, E.IsCellRelated φ x :=
  ⟨fun ⟨x, h, _⟩ ↦ ⟨x, h⟩, fun ⟨x, h⟩ ↦ ⟨x, h, h⟩⟩

/-- A zero module has no cell: `twoSidedCellOf E = ∅`.
Catalogue: rt-con-surjection-omega-w-connected-components-g-w-two-sided-cells-sanity-1. -/
theorem twoSidedCellOf_eq_empty_of_subsingleton (E : FDRep ℂ G) [Subsingleton E] :
    E.twoSidedCellOf φ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x ⟨_, _, hy⟩ ↦ hy ?_
  exact LinearMap.ext fun _ ↦ Subsingleton.elim _ _

/-- `twoSidedCellOf E` is a union of two-sided cells: it is closed under `∼LR`.
Catalogue: rt-con-surjection-omega-w-connected-components-g-w-two-sided-cells-sanity-3. -/
theorem mem_twoSidedCellOf_of_antisymmRel (E : FDRep ℂ G) {x x' : W}
    (hx : x ∈ E.twoSidedCellOf φ) (hx' : x' ∈ cs.klTwoSidedCell c x) :
    x' ∈ E.twoSidedCellOf φ :=
  (E.isCellRelated_congr_right φ hx').2 hx

/-- A simple `G`-module is nonzero.
Catalogue: rt-con-surjection-omega-w-connected-components-g-w-two-sided-cells-sanity-helper. -/
theorem nontrivial_of_simple (E : FDRep ℂ G) [Simple E] : Nontrivial E := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact id_nonzero E (by ext v; exact Subsingleton.elim _ _)

/-- The co-occurrence graph of the empty set has no edges.
Catalogue: rt-con-graph-g-w-simple-w-modules-joined-co-occurrence-constructibl-sanity-1. -/
theorem cooccurrenceGraph_empty : cooccurrenceGraph (∅ : Set (GrothendieckSpace G)) = ⊥ := by
  ext E E'
  simp [cooccurrenceGraph]

/-- `E ≠ E'` are joined in the co-occurrence graph of `{E + E'}`.
Catalogue: rt-con-graph-g-w-simple-w-modules-joined-co-occurrence-constructibl-sanity-2. -/
theorem cooccurrenceGraph_adj_sum {E E' : Irr G} (h : E ≠ E') :
    (cooccurrenceGraph {Finsupp.single E (1 : ℂ) + Finsupp.single E' 1}).Adj E E' :=
  ⟨h, _, rfl,
    by rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h]; norm_num,
    by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_same]
      norm_num⟩

/-- `E ≠ E'` are not joined in the co-occurrence graph of `{E, E'}`.
Catalogue: rt-con-graph-g-w-simple-w-modules-joined-co-occurrence-constructibl-sanity-3. -/
theorem not_cooccurrenceGraph_adj_pair {E E' : Irr G} (h : E ≠ E') :
    ¬(cooccurrenceGraph {Finsupp.single E (1 : ℂ), Finsupp.single E' 1}).Adj E E' := by
  rintro ⟨-, x, hx, h₁, h₂⟩
  rcases hx with rfl | rfl
  · simp [h] at h₂
  · simp [Ne.symm h] at h₁

end FDRep

namespace CoxeterSystem

variable {B W H : Type} [Group W] [Ring H] [Algebra ℤ[T;T⁻¹] H] {M : CoxeterMatrix B}
  (cs : CoxeterSystem M W) (a : (I : Set B) → FDRep.Irr (cs.parabolicSubgroup I) → ℕ)
  {t c : Module.Basis W ℤ[T;T⁻¹] H} (φ : cs.AsymptoticIso t c cs.equivParabolicUniv)

/-- Two distinct simple modules occurring in one constructible representation are joined in `G_W`.
Catalogue: rt-con-graph-g-w-simple-w-modules-joined-co-occurrence-constructibl-sanity-4. -/
theorem constructibleGraph_adj_of_isConstructible {x} (hx : cs.IsConstructible a Set.univ x)
    {E E' : FDRep.Irr (cs.parabolicSubgroup Set.univ)} (hne : E ≠ E') (h₁ : x E ≠ 0)
    (h₂ : x E' ≠ 0) : (cs.constructibleGraph a).Adj E E' :=
  ⟨hne, x, hx, h₁, h₂⟩

/-- `ω_W(Γ)` is nonempty: a member of `Γ` is simple, hence nonzero, hence `∼LR` some `x`.
Catalogue: rt-con-surjection-omega-w-connected-components-g-w-two-sided-cells-sanity-2. -/
theorem cellOfComponent_nonempty (Γ : (cs.constructibleGraph a).ConnectedComponent) :
    (cs.cellOfComponent a φ Γ).Nonempty := by
  obtain ⟨E, rfl⟩ := Γ.exists_rep
  have : Simple E.rep := E.2
  have := E.rep.nontrivial_of_simple
  obtain ⟨x, hx⟩ := E.rep.exists_isCellRelated φ
  exact ⟨x, E, rfl, hx⟩

/-- If `E ∼LR x` then `x ∈ ω_W` of the component of `E` (the constructor).
Catalogue: rt-con-surjection-omega-w-connected-components-g-w-two-sided-cells-sanity-helper. -/
theorem mem_cellOfComponent_mk (E : FDRep.Irr (cs.parabolicSubgroup Set.univ)) (x : W)
    (h : E.rep.IsCellRelated φ x) :
    x ∈ cs.cellOfComponent a φ ((cs.constructibleGraph a).connectedComponentMk E) :=
  ⟨E, rfl, h⟩

/-- `ω_W(Γ)` lies in the union of the cell sets of the members of `Γ`.
Catalogue: rt-con-surjection-omega-w-connected-components-g-w-two-sided-cells-sanity-helper. -/
theorem cellOfComponent_subset (Γ : (cs.constructibleGraph a).ConnectedComponent) :
    cs.cellOfComponent a φ Γ ⊆ ⋃ E ∈ Γ.supp, E.rep.twoSidedCellOf φ := by
  rintro x ⟨E, hE, hx⟩
  exact Set.mem_biUnion (x := E) hE hx

end CoxeterSystem

namespace HeckeConstructibleSanity

open HeckeCellsSanity HeckeAsymptoticSanity

/-- In rank one, the standard basis `T_1 = c_1`, `T_s = c_s - v⁻¹ c_1`. -/
def t₁ : Module.Basis W₁ ℤ[T;T⁻¹] (AdjoinRoot g₁) :=
  c₁.map (LinearEquiv.transvection (f := c₁.coord (cs₁.simple 0))
    (v := -(T (-1) : ℤ[T;T⁻¹]) • c₁ 1) (by simp))

lemma t₁_one : t₁ 1 = c₁ 1 := by
  simp [t₁, LinearMap.transvection.apply]

lemma t₁_s : t₁ (cs₁.simple 0) = c₁ (cs₁.simple 0) - (T (-1) : ℤ[T;T⁻¹]) • c₁ 1 := by
  simp [t₁, LinearMap.transvection.apply, sub_eq_add_neg]

lemma t₁_coord_one : t₁.coord 1 = τ₁ := by
  refine t₁.ext fun w ↦ ?_
  rw [Module.Basis.coord_apply, Module.Basis.repr_self]
  rcases eq_one_or_eq_s w with rfl | rfl
  · rw [t₁_one, τ₁_one, Finsupp.single_eq_same]
  · rw [t₁_s, map_sub, map_smul, τ₁_s, τ₁_one, Finsupp.single_eq_of_ne (by simp)]
    simp

/-- In rank one, `D = W`. -/
lemma distinguishedInvolutions_eq : c₁.distinguishedInvolutions τ₁ = Set.univ := by
  refine Set.eq_univ_of_forall fun w ↦ (c₁.mem_distinguishedInvolutions τ₁ w).2 ?_
  rcases eq_one_or_eq_s w with rfl | rfl
  · rw [lusztigA_one, lusztigDelta_one]
  · rw [lusztigA_s, lusztigDelta_s]

lemma lusztigDeltaCoeff_eq_one (w : W₁) : c₁.lusztigDeltaCoeff τ₁ w = 1 := by
  rcases eq_one_or_eq_s w with rfl | rfl
  · rw [Module.Basis.lusztigDeltaCoeff, lusztigDelta_one, τ₁_one]
    simp
  · exact lusztigDeltaCoeff_s

lemma lusztigA_injective : Function.Injective c₁.lusztigA := by
  intro x y h
  rcases eq_one_or_eq_s x with rfl | rfl <;> rcases eq_one_or_eq_s y with rfl | rfl
  · rfl
  · rw [lusztigA_one, lusztigA_s] at h
    exact absurd h zero_ne_one
  · rw [lusztigA_one, lusztigA_s] at h
    exact absurd h one_ne_zero
  · rfl

/-- In rank one `t_1`, `t_s` are orthogonal idempotents. -/
lemma asymptoticBasis_mul (x y : W₁) : c₁.asymptoticBasis ℂ x * c₁.asymptoticBasis ℂ y =
    Finsupp.single x (1 : ℂ) y • c₁.asymptoticBasis ℂ x := by
  refine (c₁.asymptoticBasis ℂ).repr.injective (Finsupp.ext fun z ↦ ?_)
  have h1 : (1 : ℤ[T;T⁻¹]).coeff 1 = 0 := by rw [← T_zero, T_apply, if_neg (by norm_num)]
  rw [asymptoticBasis_mul_repr, map_smul, Module.Basis.repr_self, Module.Basis.lusztigGamma,
    inv_inv]
  rcases eq_one_or_eq_s x with rfl | rfl <;> rcases eq_one_or_eq_s y with rfl | rfl <;>
    rcases eq_one_or_eq_s z with rfl | rfl <;>
    simp only [sc_one_left, sc_one_right, sc_s_s, lusztigA_one, lusztigA_s] <;>
    simp [vv, T_apply, h1]

/-- `ℂ[W] ≅ J_ℂ`, `1 ↦ t_1 + t_s`, `s ↦ t_1 - t_s`. -/
def linearEquiv₁ : MonoidAlgebra ℂ W₁ ≃ₗ[ℂ] c₁.AsymptoticRing ℂ :=
  LinearEquiv.ofLinearMap
    ((MonoidAlgebra.basis W₁ ℂ).constr ℂ fun w ↦
      c₁.asymptoticBasis ℂ 1 + (-1 : ℂ) ^ cs₁.length w • c₁.asymptoticBasis ℂ (cs₁.simple 0))
    ((c₁.asymptoticBasis ℂ).constr ℂ fun w ↦ (1 / 2 : ℂ) • (MonoidAlgebra.basis W₁ ℂ 1 +
      (-1 : ℂ) ^ cs₁.length w • MonoidAlgebra.basis W₁ ℂ (cs₁.simple 0)))
    (by
      refine (c₁.asymptoticBasis ℂ).ext fun w ↦ ?_
      rw [LinearMap.comp_apply, Module.Basis.constr_basis, map_smul, map_add, map_smul,
        Module.Basis.constr_basis, Module.Basis.constr_basis, cs₁.length_one, cs₁.length_simple,
        LinearMap.id_apply]
      rcases eq_one_or_eq_s w with rfl | rfl
      · rw [cs₁.length_one]
        module
      · rw [cs₁.length_simple]
        module)
    (by
      refine (MonoidAlgebra.basis W₁ ℂ).ext fun w ↦ ?_
      rw [LinearMap.comp_apply, Module.Basis.constr_basis, map_add, map_smul,
        Module.Basis.constr_basis, Module.Basis.constr_basis, cs₁.length_one, cs₁.length_simple,
        LinearMap.id_apply]
      rcases eq_one_or_eq_s w with rfl | rfl
      · rw [cs₁.length_one]
        module
      · rw [cs₁.length_simple]
        module)

lemma linearEquiv₁_single (w : W₁) :
    linearEquiv₁ (MonoidAlgebra.single w 1) =
      c₁.asymptoticBasis ℂ 1 + (-1 : ℂ) ^ cs₁.length w • c₁.asymptoticBasis ℂ (cs₁.simple 0) := by
  rw [← MonoidAlgebra.basis_apply]
  exact (MonoidAlgebra.basis W₁ ℂ).constr_basis ℂ _ w

/-- A linear map from `ℂ[G]` to `J_ℂ` respects products if it does so on `G`. -/
lemma map_mul_of_single {W H G : Type} [Group W] [Group G] [Ring H] [Algebra ℤ[T;T⁻¹] H]
    {c : Module.Basis W ℤ[T;T⁻¹] H} (f : MonoidAlgebra ℂ G →ₗ[ℂ] c.AsymptoticRing ℂ)
    (hf : ∀ g g', f (MonoidAlgebra.single (g * g') 1) =
      f (MonoidAlgebra.single g 1) * f (MonoidAlgebra.single g' 1)) (a b : MonoidAlgebra ℂ G) :
    f (a * b) = f a * f b := by
  have h : (LinearMap.mul ℂ (MonoidAlgebra ℂ G)).compr₂ f =
      (LinearMap.mul ℂ (c.AsymptoticRing ℂ)).compl₁₂ f f :=
    (MonoidAlgebra.basis G ℂ).ext fun x ↦ (MonoidAlgebra.basis G ℂ).ext fun y ↦ by
      simp [hf, MonoidAlgebra.single_mul_single]
  exact LinearMap.congr_fun₂ h a b

/-- Lusztig's isomorphism in rank one: `φ(1) = t_1 + t_s`, `φ(s) = t_1 - t_s`. -/
def φ₁ : cs₁.AsymptoticIso t₁ c₁ (MulEquiv.refl W₁) where
  toLinearEquiv := linearEquiv₁
  map_mul' := map_mul_of_single linearEquiv₁.toLinearMap fun x y ↦ by
    simp only [LinearEquiv.coe_coe, linearEquiv₁_single, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, asymptoticBasis_mul, Finsupp.single_eq_same, Finsupp.single_eq_of_ne s₁_ne_one,
      Finsupp.single_eq_of_ne s₁_ne_one.symm]
    rw [neg_one_pow_eq_pow_mod_two, cs₁.length_mul_mod_two, ← neg_one_pow_eq_pow_mod_two]
    module
  map_daggerAtOne x := by
    rw [t₁_coord_one, distinguishedInvolutions_eq, finsum_mem_univ]
    simp only [lusztigDeltaCoeff_eq_one, lusztigA_injective.eq_iff, Set.ofPred_eq_eq_singleton,
      finsum_mem_singleton]
    rw [← finsum_comp_equiv e₂, finsum_eq_sum_of_fintype, Fin.sum_univ_two]
    change linearEquiv₁ (cs₁.daggerAtOneHom t₁ (MulEquiv.refl W₁) (c₁ x)) =
      (eval₂ (Int.castRingHom ℂ) 1 (c₁.structureConst x 1 1) * ((1 : ℤ) : ℂ)) •
          c₁.asymptoticBasis ℂ 1 +
        (eval₂ (Int.castRingHom ℂ) 1 (c₁.structureConst x (cs₁.simple 0) (cs₁.simple 0)) *
          ((1 : ℤ) : ℂ)) • c₁.asymptoticBasis ℂ (cs₁.simple 0)
    have h1 : cs₁.daggerAtOneHom t₁ (MulEquiv.refl W₁) (t₁ 1) = MonoidAlgebra.single 1 1 :=
      (cs₁.daggerAtOne_basis t₁ _ 1).trans (by rw [cs₁.length_one, pow_zero]; rfl)
    have hs : cs₁.daggerAtOneHom t₁ (MulEquiv.refl W₁) (t₁ (cs₁.simple 0)) =
        -MonoidAlgebra.single (cs₁.simple 0) 1 :=
      (cs₁.daggerAtOne_basis t₁ _ (cs₁.simple 0)).trans
        (by rw [cs₁.length_simple, pow_one, MonoidAlgebra.single_neg]; rfl)
    rcases eq_one_or_eq_s x with rfl | rfl
    · rw [← t₁_one, h1, linearEquiv₁_single, cs₁.length_one, sc_one_left, sc_one_left,
        Finsupp.single_eq_same, Finsupp.single_eq_same, map_one (eval₂ (Int.castRingHom ℂ) 1)]
      module
    · rw [← sub_add_cancel (c₁ (cs₁.simple 0)) ((T (-1) : ℤ[T;T⁻¹]) • c₁ 1), ← t₁_s, ← t₁_one,
        map_add, LinearMap.map_smulₛₗ, h1, hs, sc_one_right, sc_s_s, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne s₁_ne_one.symm, map_add, map_neg, map_smul, linearEquiv₁_single,
        linearEquiv₁_single, cs₁.length_one, cs₁.length_simple, eval₂_T, vv, mul_one, map_add,
        eval₂_T, eval₂_T, map_zero]
      simp only [one_zpow, Units.val_one]
      module

lemma klTwoSidedCell_s : cs₁.klTwoSidedCell c₁ (cs₁.simple 0) = {cs₁.simple 0} := by
  ext w
  simp only [CoxeterSystem.klTwoSidedCell, AntisymmRel, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, -⟩
    rcases eq_one_or_eq_s w with rfl | rfl
    · exact (eq_of_rtg_one (fun w h ↦ h.elim (not_leftStep_one w) (not_rightStep_one w)) h).symm
    · rfl
  · rintro rfl
    exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

/-- In rank one, `t_1` and `t_s` act on `E♠` as `(1 + s)/2` and `(1 - s)/2` act on `E`. -/
lemma asymptoticAction_φ₁ (E : FDRep ℂ W₁) (w : W₁) :
    E.asymptoticAction φ₁ (c₁.asymptoticBasis ℂ w) =
      (1 / 2 : ℂ) • (1 + (-1 : ℂ) ^ cs₁.length w • E.ρ (cs₁.simple 0)) := by
  have h : φ₁.toLinearEquiv.symm (c₁.asymptoticBasis ℂ w) = (1 / 2 : ℂ) •
      (MonoidAlgebra.basis W₁ ℂ 1 +
        (-1 : ℂ) ^ cs₁.length w • MonoidAlgebra.basis W₁ ℂ (cs₁.simple 0)) :=
    (c₁.asymptoticBasis ℂ).constr_basis ℂ _ w
  change Representation.asAlgebraHom E.ρ (φ₁.toLinearEquiv.symm _) = _
  rw [h, map_smul, map_add, map_smul, MonoidAlgebra.basis_apply, MonoidAlgebra.basis_apply,
    Representation.asAlgebraHom_single_one, Representation.asAlgebraHom_single_one, map_one]

/-- In rank one, `E ∼LR 1` unless `s` acts by `-1`. -/
theorem isCellRelated_one_iff (E : FDRep ℂ W₁) :
    E.IsCellRelated φ₁ 1 ↔ E.ρ (cs₁.simple 0) ≠ -1 := by
  rw [FDRep.IsCellRelated, klTwoSidedCell_one]
  simp only [Set.mem_singleton_iff, exists_eq_left, asymptoticAction_φ₁, cs₁.length_one, pow_zero,
    one_smul, ne_eq, smul_eq_zero, one_div, inv_eq_zero, two_ne_zero, false_or]
  rw [add_comm, add_eq_zero_iff_eq_neg]

/-- In rank one, `E ∼LR s` unless `s` acts by `1`. -/
theorem isCellRelated_s_iff (E : FDRep ℂ W₁) :
    E.IsCellRelated φ₁ (cs₁.simple 0) ↔ E.ρ (cs₁.simple 0) ≠ 1 := by
  rw [FDRep.IsCellRelated, klTwoSidedCell_s]
  simp only [Set.mem_singleton_iff, exists_eq_left, asymptoticAction_φ₁, cs₁.length_simple,
    pow_one, neg_smul, one_smul, ne_eq, smul_eq_zero, one_div, inv_eq_zero, two_ne_zero, false_or]
  rw [← sub_eq_add_neg, sub_eq_zero, eq_comm]

/-- In rank one, `s` acts on a simple `E` by `1` or by `-1`. -/
lemma ρ_s_eq (E : FDRep ℂ W₁) [Simple E] : E.ρ (cs₁.simple 0) = 1 ∨ E.ρ (cs₁.simple 0) = -1 := by
  let f : E ⟶ E := ⟨Action.ρ E (cs₁.simple 0), fun g ↦ by
    rcases eq_one_or_eq_s g with rfl | rfl
    · rw [map_one, End.one_def, Category.id_comp, Category.comp_id]
    · rfl⟩
  have hf : f ≫ f = 𝟙 E := by
    ext v
    change (E.ρ (cs₁.simple 0) * E.ρ (cs₁.simple 0)) v = v
    rw [← map_mul, cs₁.simple_mul_simple_self, map_one, Module.End.one_apply]
  by_cases h : f - 𝟙 E = 0
  · exact Or.inl (LinearMap.ext fun v ↦
      congrArg (fun f : E ⟶ E ↦ f.hom.hom.hom v) (sub_eq_zero.1 h))
  · have := isIso_of_hom_simple h
    have h' : f + 𝟙 E = 0 := by
      rw [← cancel_epi (f - 𝟙 E)]
      simp [hf]
    exact Or.inr (LinearMap.ext fun v ↦
      congrArg (fun f : E ⟶ E ↦ f.hom.hom.hom v) (eq_neg_of_add_eq_zero_left h'))

/-- In rank one, a simple `E` belongs to one two-sided cell. -/
theorem existsUnique_isCellRelated (E : FDRep ℂ W₁) [Simple E] :
    ∃! x, E.IsCellRelated φ₁ x := by
  have := E.nontrivial_of_simple
  have h1 : (1 : Module.End ℂ E) ≠ -1 := fun h ↦ by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have h2 : (2 : ℂ) • v = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.2 (LinearMap.congr_fun h v)
    exact hv ((smul_eq_zero.1 h2).resolve_left two_ne_zero)
  rcases ρ_s_eq E with h | h
  · refine ⟨1, (isCellRelated_one_iff E).2 (h ▸ h1), fun x hx ↦ ?_⟩
    rcases eq_one_or_eq_s x with rfl | rfl
    · rfl
    · exact absurd h ((isCellRelated_s_iff E).1 hx)
  · refine ⟨(cs₁.simple 0), (isCellRelated_s_iff E).2 (h ▸ h1.symm), fun x hx ↦ ?_⟩
    rcases eq_one_or_eq_s x with rfl | rfl
    · exact absurd h ((isCellRelated_one_iff E).1 hx)
    · rfl

end HeckeConstructibleSanity
