import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Ring

/-!
# The Koszul complexes of commuting endomorphisms indexed by an ordered set

Let `M` be an abelian group and `(f_i)_{i ∈ I}` a family of pairwise commuting endomorphisms of
`M`, indexed by a totally ordered set `I`, which may be infinite. For every finite subset `S` of
`I` there is a copy `M_S` of `M`. The cohomological Koszul complex has the product of the `M_S`
over the `k`-element subsets `S` in degree `k`, the homological one their direct sum, and the
differentials have the components `(-1)^(m-1) f_j` between `M_S` and `M_T` for
`T = S ∪ {j}`, where `j` is the `m`-th element of `T`.

* `AddMonoid.End.koszulComplexes`: the pair of the cohomological and the homological complex.
-/

noncomputable section

open CategoryTheory

universe u v

/-- A sum over the ordered pairs of distinct elements of a finite set vanishes when the terms of
the two orders of every pair cancel. -/
theorem Finset.sum_sum_erase_eq_zero {ι A : Type*} [DecidableEq ι] [AddCommGroup A]
    (U : Finset ι) (G : ι → ι → A)
    (h : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → G j i + G i j = 0) :
    ∑ j ∈ U, ∑ i ∈ U.erase j, G j i = 0 := by
  have e : ∑ j ∈ U, ∑ i ∈ U.erase j, G j i =
      ∑ p ∈ U ×ˢ U, if p.2 ≠ p.1 then G p.1 p.2 else 0 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.filter_ne', Finset.sum_filter]
  rw [e]
  refine Finset.sum_involution (fun p _ => p.swap) (fun p hp => ?_) (fun p _ hne hsw => hne ?_)
    (fun p hp => ?_) (fun p _ => Prod.swap_swap p)
  · obtain ⟨j, i⟩ := p
    obtain ⟨hj, hi⟩ := Finset.mem_product.1 hp
    by_cases hij : i = j
    · simp [hij]
    · simp only [Prod.swap_prod_mk, ne_eq, hij, not_false_eq_true, if_true, Ne.symm hij]
      exact h i hi j hj hij
  · obtain ⟨j, i⟩ := p
    have hij : i = j := (congrArg Prod.fst hsw)
    simp [hij]
  · obtain ⟨j, i⟩ := p
    obtain ⟨hj, hi⟩ := Finset.mem_product.1 hp
    exact Finset.mem_product.2 ⟨hi, hj⟩

namespace AddMonoid.End

variable {M : Type u} [AddCommGroup M] {I : Type v} [LinearOrder I]

/-- The sign `ε(S, T) = (-1)^(m-1)` of a finite subset `T = {j_1 < ⋯ < j_{k+1}}` of `I` and its
`m`-th element `j = j_m`, where `S` is `T` without `j`: the number `m - 1` is the number of
elements of `T` below `j`. -/
def koszulSign (T : Finset I) (j : I) : ℤ :=
  (-1) ^ (T.filter (· < j)).card

/-- Removing two elements of a finite subset of `I` in the two possible orders gives opposite
products of signs. -/
theorem koszulSign_mul_koszulSign_erase (U : Finset I) {i j : I} (hi : i ∈ U) (hj : j ∈ U)
    (hij : i ≠ j) :
    koszulSign U j * koszulSign (U.erase j) i + koszulSign U i * koszulSign (U.erase i) j = 0 := by
  have key : ∀ {a b : I}, a ∈ U → a < b → koszulSign U b * koszulSign (U.erase b) a +
      koszulSign U a * koszulSign (U.erase a) b = 0 := by
    intro a b ha hab
    have h1 : (U.erase b).filter (· < a) = U.filter (· < a) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨(h.2.trans hab).ne, h.1⟩, h.2⟩⟩
    have h2 : ((U.erase a).filter (· < b)).card + 1 = (U.filter (· < b)).card := by
      rw [Finset.filter_erase]
      exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨ha, hab⟩)
    simp only [koszulSign, h1, ← h2, pow_succ]
    ring
  rcases lt_or_gt_of_ne hij with h | h
  · exact key hi h
  · rw [add_comm]
    exact key hj h

/-- The differential of the cohomological Koszul complex from degree `k` to degree `k + 1`. It
takes a family `x = (x_S)` over the `k`-element subsets `S` of `I` to the family over the
`(k + 1)`-element subsets `T` whose `T`-th coordinate is the sum, over the elements `j` of `T`,
of `ε(T ∖ {j}, T) f_j (x_{T ∖ {j}})`. -/
def koszulCochainMap (f : I → AddMonoid.End M) (k : ℕ) :
    ({S : Finset I // S.card = k} → M) →+ ({T : Finset I // T.card = k + 1} → M) where
  toFun x T := ∑ j ∈ T.1.attach, koszulSign T.1 j •
    f j (x ⟨T.1.erase j, by rw [Finset.card_erase_of_mem j.2, T.2, Nat.add_sub_cancel]⟩)
  map_zero' := by
    funext T
    simp only [Pi.zero_apply, map_zero, smul_zero, Finset.sum_const_zero]
  map_add' x y := by
    funext T
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]

/-- The differential of the homological Koszul complex from degree `k + 1` to degree `k`. It
takes an element `y` of the copy of `M` labelled by a `(k + 1)`-element subset `T` of `I` to the
sum, over the elements `j` of `T`, of `ε(T ∖ {j}, T) f_j (y)` in the copy labelled by
`T ∖ {j}`. -/
def koszulChainMap (f : I → AddMonoid.End M) (k : ℕ) :
    ({T : Finset I // T.card = k + 1} →₀ M) →+ ({S : Finset I // S.card = k} →₀ M) :=
  Finsupp.liftAddHom fun T =>
    { toFun := fun y => ∑ j ∈ T.1.attach, Finsupp.single
        (⟨T.1.erase j, by rw [Finset.card_erase_of_mem j.2, T.2, Nat.add_sub_cancel]⟩ :
          {S : Finset I // S.card = k}) (koszulSign T.1 j • f j y)
      map_zero' := by
        simp only [map_zero, smul_zero, Finsupp.single_zero, Finset.sum_const_zero]
      map_add' := fun y z => by
        simp only [map_add, smul_add, Finsupp.single_add, Finset.sum_add_distrib] }

/-- Two consecutive differentials of the cohomological Koszul complex of a pairwise commuting
family compose to zero. -/
theorem koszulCochainMap_koszulCochainMap (f : I → AddMonoid.End M)
    (hf : Pairwise fun i j => Commute (f i) (f j)) (k : ℕ)
    (x : {S : Finset I // S.card = k} → M) :
    koszulCochainMap f (k + 1) (koszulCochainMap f k x) = 0 := by
  funext U
  let y : Finset I → M := fun S => if h : S.card = k then x ⟨S, h⟩ else 0
  have hy : ∀ S (h : S.card = k), x ⟨S, h⟩ = y S := fun S h => by
    show x ⟨S, h⟩ = if h : S.card = k then x ⟨S, h⟩ else 0
    rw [dif_pos h]
  have hc : ∀ i j, i ≠ j → ∀ z, f i (f j z) = f j (f i z) := fun i j hij z =>
    DFunLike.congr_fun (hf hij).eq z
  show ∑ j ∈ U.1.attach, koszulSign U.1 j • f j (∑ i ∈ (U.1.erase j).attach,
    koszulSign (U.1.erase j) i • f i (x ⟨(U.1.erase j).erase i, _⟩)) = 0
  simp only [hy]
  rw [Finset.sum_attach U.1 fun j => koszulSign U.1 j • f j (∑ i ∈ (U.1.erase j).attach,
    koszulSign (U.1.erase j) i • f i (y ((U.1.erase j).erase i)))]
  have e : ∀ j, (∑ i ∈ (U.1.erase j).attach,
      koszulSign (U.1.erase j) i • f i (y ((U.1.erase j).erase i))) =
      ∑ i ∈ U.1.erase j, koszulSign (U.1.erase j) i • f i (y ((U.1.erase j).erase i)) := fun j =>
    Finset.sum_attach (U.1.erase j) fun i =>
      koszulSign (U.1.erase j) i • f i (y ((U.1.erase j).erase i))
  simp only [e, map_sum, Finset.smul_sum, map_zsmul, smul_smul]
  refine Finset.sum_sum_erase_eq_zero U.1 (fun j i =>
    (koszulSign U.1 j * koszulSign (U.1.erase j) i) • f j (f i (y ((U.1.erase j).erase i))))
    fun i hi j hj hij => ?_
  rw [hc i j hij, Finset.erase_right_comm (a := i) (b := j), ← add_smul,
    koszulSign_mul_koszulSign_erase U.1 hi hj hij, zero_smul]

/-- Two consecutive differentials of the homological Koszul complex of a pairwise commuting
family compose to zero. -/
theorem koszulChainMap_koszulChainMap (f : I → AddMonoid.End M)
    (hf : Pairwise fun i j => Commute (f i) (f j)) (k : ℕ)
    (z : {T : Finset I // T.card = k + 1 + 1} →₀ M) :
    koszulChainMap f k (koszulChainMap f (k + 1) z) = 0 := by
  have hc : ∀ i j, i ≠ j → ∀ m, f i (f j m) = f j (f i m) := fun i j hij m =>
    DFunLike.congr_fun (hf hij).eq m
  suffices h : (koszulChainMap f k).comp (koszulChainMap f (k + 1)) = 0 from
    DFunLike.congr_fun h z
  refine Finsupp.addHom_ext fun U m => ?_
  apply Finsupp.mapDomain_injective Subtype.val_injective
  simp only [AddMonoidHom.comp_apply, koszulChainMap, Finsupp.liftAddHom_apply_single,
    AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, Finsupp.mapDomain_finsetSum,
    Finsupp.mapDomain_single, AddMonoidHom.zero_apply, Finsupp.mapDomain_zero]
  rw [Finset.sum_attach U.1 fun j => ∑ i ∈ (U.1.erase j).attach,
    Finsupp.single ((U.1.erase j).erase i)
      (koszulSign (U.1.erase j) i • f i (koszulSign U.1 j • f j m))]
  have e : ∀ j, (∑ i ∈ (U.1.erase j).attach, Finsupp.single ((U.1.erase j).erase i)
      (koszulSign (U.1.erase j) i • f i (koszulSign U.1 j • f j m))) =
      ∑ i ∈ U.1.erase j, Finsupp.single ((U.1.erase j).erase i)
        (koszulSign (U.1.erase j) i • f i (koszulSign U.1 j • f j m)) := fun j =>
    Finset.sum_attach (U.1.erase j) fun i => Finsupp.single ((U.1.erase j).erase i)
      (koszulSign (U.1.erase j) i • f i (koszulSign U.1 j • f j m))
  simp only [e]
  refine Finset.sum_sum_erase_eq_zero U.1 (fun j i => Finsupp.single ((U.1.erase j).erase i)
    (koszulSign (U.1.erase j) i • f i (koszulSign U.1 j • f j m))) fun i hi j hj hij => ?_
  rw [Finset.erase_right_comm (a := i) (b := j), ← Finsupp.single_add, map_zsmul, map_zsmul,
    smul_smul, smul_smul, hc i j hij, ← add_smul, mul_comm, mul_comm (koszulSign (U.1.erase i) j),
    koszulSign_mul_koszulSign_erase U.1 hi hj hij, zero_smul, Finsupp.single_zero]

/-- The Koszul complexes of a family `(f_i)_{i ∈ I}` of pairwise commuting endomorphisms of an
abelian group `M`, indexed by a totally ordered set `I`, which may be infinite: the pair of the
cohomological Koszul complex `Kos_c(M; (f_i))` and the homological Koszul complex
`Kos(M; (f_i))`.

For a finite subset `T = {j_1 < ⋯ < j_{k+1}}` of `I` and the subset `S` of `T` without `j_m`,
put `ε(S, T) = (-1)^(m-1)`. The cohomological complex is a cochain complex of abelian groups in
degrees `k ≥ 0`. Its term of degree `k` is the product of copies `M_S` of `M` over the
`k`-element subsets `S` of `I`, and the component `M_S → M_T` of its differential is
`ε(S, T) f_j` when `T` is `S` with one further element `j`, and zero for all other pairs. So
its term of degree `0` is `M` and its first map is `x ↦ (f_i x)_i`. The homological complex is a
chain complex of abelian groups in degrees `k ≥ 0`. Its term of degree `k` is the direct sum of
the `M_S` over the `k`-element subsets `S` of `I`, and the component `M_T → M_S` of its
differential is `ε(S, T) f_j` when `T` is `S` with one further element `j`, and zero for all
other pairs. So its map from degree `1` to degree `0` is `(x_i)_i ↦ ∑_i f_i x_i`. For
`I = {1 < ⋯ < d}` the cohomological complex is the Koszul complex `K_M(f_1, …, f_d)`,
`M → ⊕_i M → ⊕_{i<j} M → ⋯`, in degrees `0` to `d`.

Convention: both complexes of the entry are given, as the pair (cohomological, homological); in degree `k` the terms are all functions, respectively the finitely supported ones, from the `k`-element subsets of `I` to `M`, and `m - 1` is the number of elements of `T` below `j_m`.

See more: bms-integral-padic-hodge p.56
See more: bhatt-scholze-prisms p.10
See more: bms-integral-padic-hodge p.56
See more: bhatt-scholze-prisms p.10 -/
def koszulComplexes (f : I → AddMonoid.End M) (hf : Pairwise fun i j => Commute (f i) (f j)) :
    CochainComplex AddCommGrpCat.{max u v} ℕ × ChainComplex AddCommGrpCat.{max u v} ℕ :=
  (CochainComplex.of (fun k => AddCommGrpCat.of ({S : Finset I // S.card = k} → M))
      (fun k => AddCommGrpCat.ofHom (koszulCochainMap f k)) fun k =>
        AddCommGrpCat.hom_ext (AddMonoidHom.ext (koszulCochainMap_koszulCochainMap f hf k)),
    ChainComplex.of (fun k => AddCommGrpCat.of ({S : Finset I // S.card = k} →₀ M))
      (fun k => AddCommGrpCat.ofHom (koszulChainMap f k)) fun k =>
        AddCommGrpCat.hom_ext (AddMonoidHom.ext (koszulChainMap_koszulChainMap f hf k)))

end AddMonoid.End
