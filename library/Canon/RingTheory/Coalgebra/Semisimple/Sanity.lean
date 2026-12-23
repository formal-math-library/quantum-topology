import Canon.RingTheory.Coalgebra.Semisimple
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Canon.RingTheory.Bialgebra.Basic
import Canon.RingTheory.Coalgebra.Smooth
import Canon.RingTheory.HopfAlgebra.Integral
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

noncomputable section

open Coalgebra TensorProduct WithConv

universe u

namespace CoalgebraSemisimpleSanity

section FunctionAlgebra

variable (k : Type*) [Field k]

/-- For the trivial group, `Fun(G)` is the ground field `k`.
Catalogue: qt-con-algebra-of-functions-on-a-group. -/
theorem funAlgebra_unit : Nonempty ((Unit → k) ≃ₐ[k] k) :=
  ⟨AlgEquiv.funUnique (ι := Unit) (R := k) (S := k)⟩

/-- For the trivial group, `Δ : k → k ⊗ k` is the canonical identification
`f ↦ f(1) (1 ⊗ 1)`.
Catalogue: qt-def-comultiplication. -/
theorem comulOfGroup_unit (f : Unit → k) :
    Pi.comulOfGroup k Unit f = f () • ((1 : Unit → k) ⊗ₜ[k] (1 : Unit → k)) := by
  apply (Algebra.TensorProduct.piScalarRight k k (Unit → k) Unit).injective
  ext h g
  simp [Pi.comulOfGroup]

/-- Characterisation on the `δ`-basis: `Δ(δ_x) = ∑_g δ_g ⊗ δ_{g⁻¹ x}` (the first tensor factor is
the left factor of the product `g h = x`).
Catalogue: qt-def-comultiplication. -/
theorem comulOfGroup_single {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) :
    Pi.comulOfGroup k G (Pi.single x 1) =
      ∑ g : G, (Pi.single g 1 : G → k) ⊗ₜ[k] (Pi.single (g⁻¹ * x) 1 : G → k) := by
  apply (Algebra.TensorProduct.piScalarRight k k (G → k) G).injective
  ext h g
  simp [Pi.comulOfGroup, Finset.sum_apply, Pi.single_apply]
  rw [Finset.sum_eq_single g (fun c _ hc => by split_ifs <;> simp [Ne.symm hc])
    (by simp)]
  by_cases hx : g * h = x
  · subst hx
    simp
  · have hx' : ¬ h = g⁻¹ * x := fun e => hx (by rw [e, mul_inv_cancel_left])
    simp [hx, hx']

end FunctionAlgebra

section General

variable {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]

/-- The line `k g` through a group-like `g` is a simple subcoalgebra. -/
theorem isSimpleSubcoalgebra_span_groupLike {g : C} (hg : IsGroupLikeElem k g) :
    (Submodule.span k {g}).IsSimpleSubcoalgebra := by
  have hsub : (Submodule.span k {g}).IsSubcoalgebra := by
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, hg.comul_eq_tmul_self]
    exact Submodule.smul_mem _ _ (Submodule.apply_mem_map₂ _
      (Submodule.mem_span_singleton_self g) (Submodule.mem_span_singleton_self g))
  refine ⟨hsub, by simpa [Submodule.span_singleton_eq_bot] using hg.ne_zero, fun E hE _ => ?_⟩
  by_cases hbot : E = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨x, hxE, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hE hxE)
    have hc : c ≠ 0 := by rintro rfl; simp at hx0
    exact le_antisymm hE ((Submodule.span_singleton_le_iff_mem _ _).mpr
      ((Submodule.smul_mem_iff E hc).mp hxE))

/-- Two complementary simple subcoalgebras make a cosemisimple coalgebra. -/
theorem isCosemisimple_of_pair {A B : Submodule k C} (hA : A.IsSimpleSubcoalgebra)
    (hB : B.IsSimpleSubcoalgebra) (hAB : Disjoint A B) (htop : A ⊔ B = ⊤) :
    IsCosemisimple k C := by
  have hne : A ≠ B := fun h => by
    rw [← h] at hAB
    exact hA.ne_bot (disjoint_self.mp hAB)
  exact ⟨{A, B}, by rintro D (rfl | rfl) <;> assumption, (sSupIndep_pair hne).mpr hAB,
    by rw [sSup_pair, htop]⟩

end General

section Field

variable (k : Type*) [Field k]

/-- Every subspace of the line `k` is `0` or `k`. -/
theorem submodule_self_eq_bot_or_top (N : Submodule k k) : N = ⊥ ∨ N = ⊤ := by
  by_cases h : N = ⊥
  · exact Or.inl h
  · right
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    refine eq_top_iff.mpr fun x _ => ?_
    have hx := N.smul_mem (x * c⁻¹) hc
    rwa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hc0, mul_one] at hx

/-- Instance: the ground field `k` is a simple coalgebra.
Catalogue: qt-def-simple-coalgebra. -/
theorem isSimple_self : IsSimple k k :=
  ⟨fun x _ => by rw [TensorProduct.map₂_mk_top_top_eq_top]; exact Submodule.mem_top, top_ne_bot,
    fun E _ _ => submodule_self_eq_bot_or_top k E⟩

/-- Degenerate case: the zero coalgebra is not simple (a simple coalgebra is nonzero).
Catalogue: qt-def-simple-coalgebra. -/
theorem not_isSimple_zero : ¬ IsSimple k (Fin 0 → k) := fun h =>
  h.ne_bot (eq_bot_iff.mpr fun x _ => (Submodule.mem_bot k).mpr (Subsingleton.elim x 0))

/-- Degenerate case: the zero coalgebra is cosemisimple (the empty direct sum).
Catalogue: qt-def-cosemisimple-coalgebra. -/
theorem isCosemisimple_zero : IsCosemisimple k (Fin 0 → k) :=
  ⟨∅, fun _ h => absurd h (Set.notMem_empty _), sSupIndep_empty, by
    rw [sSup_empty]
    exact (eq_bot_iff.mpr fun x _ => (Submodule.mem_bot k).mpr (Subsingleton.elim x 0)).symm⟩

theorem isGroupLike_prod_fst : IsGroupLikeElem k ((1, 0) : k × k) where
  counit_eq_one := by simp [Prod.counit_apply, CommSemiring.counit_apply]
  comul_eq_tmul_self := by simp [Prod.comul_apply, CommSemiring.comul_apply]

theorem isGroupLike_prod_snd : IsGroupLikeElem k ((0, 1) : k × k) where
  counit_eq_one := by simp [Prod.counit_apply, CommSemiring.counit_apply]
  comul_eq_tmul_self := by simp [Prod.comul_apply, CommSemiring.comul_apply]

/-- Non-instance: `k × k` is not simple; the line `k (1, 0)` is a proper nonzero subcoalgebra.
Catalogue: qt-def-simple-coalgebra. -/
theorem not_isSimple_prod : ¬ IsSimple k (k × k) := by
  intro h
  have hs := isSimpleSubcoalgebra_span_groupLike (isGroupLike_prod_fst k)
  rcases h.eq_bot_or_eq _ le_top hs.isSubcoalgebra with h0 | h1
  · exact hs.ne_bot h0
  · have hm : ((0, 1) : k × k) ∈ Submodule.span k {((1, 0) : k × k)} := by
      rw [h1]; exact Submodule.mem_top
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
    simpa using congrArg Prod.snd ha

/-- Instance: `k × k = k (1, 0) ⊕ k (0, 1)` is cosemisimple (but not simple).
Catalogue: qt-def-cosemisimple-coalgebra. -/
theorem isCosemisimple_prod : IsCosemisimple k (k × k) := by
  refine isCosemisimple_of_pair (isSimpleSubcoalgebra_span_groupLike (isGroupLike_prod_fst k))
    (isSimpleSubcoalgebra_span_groupLike (isGroupLike_prod_snd k)) ?_ ?_
  · rw [Submodule.disjoint_def]
    intro x hA hB
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hA
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hB
    have h1 := congrArg Prod.fst hb
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one] at h1
    rw [← h1, zero_smul]
  · refine eq_top_iff.mpr fun x _ => ?_
    have hx : x = x.1 • ((1, 0) : k × k) + x.2 • ((0, 1) : k × k) := by ext <;> simp
    rw [hx]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- Test instance, positive side, on `C = k × k`: the subcomodule `k (1, 0)` of the regular
right comodule has the complementary subcomodule `k (0, 1)` (a subcomodule `N` being one with
`π(N) ⊆ N ⊗ C`).
Catalogue: qt-def-cosemisimple-coalgebra. -/
theorem prod_exists_compl_subcomodule :
    ∃ N' : Submodule k (k × k),
      (∀ m ∈ N', (RightComodule.self k (k × k)).coact m ∈
        Submodule.map₂ (TensorProduct.mk k (k × k) (k × k)) N' ⊤) ∧
      IsCompl (Submodule.span k {((1, 0) : k × k)}) N' := by
  refine ⟨Submodule.span k {((0, 1) : k × k)}, fun m hm => ?_, ?_, ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hm
    change comul (R := k) (c • ((0, 1) : k × k)) ∈ _
    rw [map_smul, (isGroupLike_prod_snd k).comul_eq_tmul_self]
    exact Submodule.smul_mem _ _ (Submodule.apply_mem_map₂ _
      (Submodule.mem_span_singleton_self _) Submodule.mem_top)
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_inf.mp hx).1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (Submodule.mem_inf.mp hx).2
    have h1 := congrArg Prod.fst hb
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one] at h1
    rw [← h1, zero_smul]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hx : x = x.1 • ((1, 0) : k × k) + x.2 • ((0, 1) : k × k) := by ext <;> simp
    rw [hx]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

end Field

section Prim

open TrivSqZeroExt

variable (k : Type*) [Field k]

/-- Comultiplication of `k·1 ⊕ k·x`: `Δ1 = 1 ⊗ 1`, `Δx = 1 ⊗ x + x ⊗ 1`. -/
def primComul : TrivSqZeroExt k k →ₗ[k] TrivSqZeroExt k k ⊗[k] TrivSqZeroExt k k where
  toFun x := x.fst • ((inl 1 : TrivSqZeroExt k k) ⊗ₜ inl 1) +
    x.snd • ((inl 1 : TrivSqZeroExt k k) ⊗ₜ inr 1 + inr 1 ⊗ₜ inl 1)
  map_add' x y := by simp only [fst_add, snd_add, add_smul]; abel
  map_smul' c x := by simp [smul_add, mul_smul]

/-- Counit of `k·1 ⊕ k·x`: `ε(1) = 1`, `ε(x) = 0`. -/
def primCounit : TrivSqZeroExt k k →ₗ[k] k where
  toFun x := x.fst
  map_add' x y := fst_add x y
  map_smul' c x := fst_smul c x

theorem primComul_apply (x : TrivSqZeroExt k k) : primComul k x =
    x.fst • ((inl 1 : TrivSqZeroExt k k) ⊗ₜ inl 1) +
      x.snd • ((inl 1 : TrivSqZeroExt k k) ⊗ₜ inr 1 + inr 1 ⊗ₜ inl 1) := rfl

theorem primCounit_apply (x : TrivSqZeroExt k k) : primCounit k x = x.fst := rfl

theorem prim_eq (x : TrivSqZeroExt k k) :
    x = x.fst • (inl 1 : TrivSqZeroExt k k) + x.snd • inr 1 :=
  TrivSqZeroExt.ext (by simp) (by simp)

theorem prim_coassoc : (TensorProduct.assoc k _ _ _).toLinearMap ∘ₗ
    (primComul k).rTensor (TrivSqZeroExt k k) ∘ₗ primComul k =
      (primComul k).lTensor (TrivSqZeroExt k k) ∘ₗ primComul k := by
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, primComul_apply, map_add, map_smul,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.assoc_tmul, add_tmul, tmul_add,
    fst_inl, snd_inl, fst_inr, snd_inr, one_smul, zero_smul, add_zero, zero_add, smul_add,
    add_assoc]

theorem prim_rTensor : (primCounit k).rTensor (TrivSqZeroExt k k) ∘ₗ primComul k =
    TensorProduct.mk k k _ 1 := by
  refine LinearMap.ext fun x => ?_
  conv_rhs => rw [prim_eq k x]
  simp only [LinearMap.comp_apply, primComul_apply, primCounit_apply, map_add, map_smul,
    LinearMap.rTensor_tmul, TensorProduct.mk_apply, fst_inl, fst_inr, zero_tmul, add_zero]

theorem prim_lTensor : (primCounit k).lTensor (TrivSqZeroExt k k) ∘ₗ primComul k =
    (TensorProduct.mk k _ k).flip 1 := by
  refine LinearMap.ext fun x => ?_
  conv_rhs => rw [prim_eq k x]
  simp only [LinearMap.comp_apply, primComul_apply, primCounit_apply, map_add, map_smul,
    LinearMap.lTensor_tmul, LinearMap.flip_apply, TensorProduct.mk_apply, fst_inl, fst_inr,
    tmul_zero, zero_add]

/-- The coalgebra `k·1 ⊕ k·x` with `1` group-like and `x` primitive (the dual of `k[ε]/ε²`). -/
@[instance_reducible]
def primCoalgebra : Coalgebra k (TrivSqZeroExt k k) where
  comul := primComul k
  counit := primCounit k
  coassoc := prim_coassoc k
  rTensor_counit_comp_comul := prim_rTensor k
  lTensor_counit_comp_comul := prim_lTensor k

attribute [local instance] primCoalgebra

/-- The map `y ⊗ z ↦ z.snd • y`, used to extract `1` from a subcoalgebra. -/
def primExtract : TrivSqZeroExt k k ⊗[k] TrivSqZeroExt k k →ₗ[k] TrivSqZeroExt k k :=
  (TensorProduct.rid k _).toLinearMap ∘ₗ (sndHom k k).lTensor _

theorem primExtract_tmul (y z : TrivSqZeroExt k k) : primExtract k (y ⊗ₜ z) = z.snd • y := by
  simp [primExtract]

theorem primExtract_comul (x : TrivSqZeroExt k k) :
    primExtract k (comul (R := k) x) = x.snd • (inl 1 : TrivSqZeroExt k k) := by
  change primExtract k (primComul k x) = _
  simp [primComul_apply, primExtract_tmul]

theorem prim_isGroupLike_one : IsGroupLikeElem k (inl 1 : TrivSqZeroExt k k) where
  counit_eq_one := by change primCounit k _ = 1; simp [primCounit_apply]
  comul_eq_tmul_self := by change primComul k _ = _; simp [primComul_apply]

/-- Every nonzero subcoalgebra of `k·1 ⊕ k·x` contains `1`. -/
theorem prim_one_mem {E : Submodule k (TrivSqZeroExt k k)} (hE : E.IsSubcoalgebra)
    (hbot : E ≠ ⊥) : (inl 1 : TrivSqZeroExt k k) ∈ E := by
  obtain ⟨x, hxE, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hle : Submodule.map₂ (TensorProduct.mk k _ _) E E ≤ E.comap (primExtract k) :=
    Submodule.map₂_le.mpr fun y hy z _ => by
      simpa [primExtract_tmul] using E.smul_mem z.snd hy
  have hsnd : x.snd • (inl 1 : TrivSqZeroExt k k) ∈ E := by
    simpa [primExtract_comul] using hle (hE x hxE)
  by_cases hs : x.snd = 0
  · have hf : x.fst ≠ 0 := fun hf => hx0 (TrivSqZeroExt.ext (by simp [hf]) (by simp [hs]))
    rw [prim_eq k x, hs, zero_smul, add_zero] at hxE
    exact (Submodule.smul_mem_iff E hf).mp hxE
  · exact (Submodule.smul_mem_iff E hs).mp hsnd

/-- Non-instance: `k·1 ⊕ k·x` (`x` primitive) is not cosemisimple: its only simple subcoalgebra
is `k·1`, which does not contain `x`.
Catalogue: qt-def-cosemisimple-coalgebra. -/
theorem prim_not_isCosemisimple : ¬ IsCosemisimple k (TrivSqZeroExt k k) := by
  rintro ⟨S, hS, -, htop⟩
  have hg := isSimpleSubcoalgebra_span_groupLike (prim_isGroupLike_one k)
  have hle : ∀ D ∈ S, D ≤ Submodule.span k {(inl 1 : TrivSqZeroExt k k)} := fun D hD => by
    have h1 : Submodule.span k {(inl 1 : TrivSqZeroExt k k)} ≤ D :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr
        (prim_one_mem k (hS D hD).isSubcoalgebra (hS D hD).ne_bot)
    rcases (hS D hD).eq_bot_or_eq _ h1 hg.isSubcoalgebra with h0 | h2
    · exact absurd h0 hg.ne_bot
    · exact h2.ge
  have hm : (inr 1 : TrivSqZeroExt k k) ∈ Submodule.span k {(inl 1 : TrivSqZeroExt k k)} :=
    sSup_le hle (by rw [htop]; exact Submodule.mem_top)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
  simpa using congrArg TrivSqZeroExt.snd ha

/-- Test instance (`C` cosemisimple iff `C`-comod semisimple), on `C = k·1 ⊕ k·x`: the
subcomodule `k·1` of the regular right comodule has no complementary subcomodule (a subcomodule
`N` being one with `π(N) ⊆ N ⊗ C`). A candidate `a·1 + x` is not closed under the coaction.
Catalogue: qt-def-cosemisimple-coalgebra. -/
theorem prim_not_exists_compl_subcomodule :
    ¬ ∃ N' : Submodule k (TrivSqZeroExt k k),
      (∀ m ∈ N', (RightComodule.self k (TrivSqZeroExt k k)).coact m ∈
        Submodule.map₂ (TensorProduct.mk k (TrivSqZeroExt k k) (TrivSqZeroExt k k)) N' ⊤) ∧
      IsCompl (Submodule.span k {(inl 1 : TrivSqZeroExt k k)}) N' := by
  rintro ⟨N', hN', hc⟩
  have hle : Submodule.map₂ (TensorProduct.mk k _ _) N' ⊤ ≤ N'.comap (primExtract k) :=
    Submodule.map₂_le.mpr fun y hy z _ => by
      simpa [primExtract_tmul] using N'.smul_mem z.snd hy
  have hsnd : ∀ m ∈ N', m.snd • (inl 1 : TrivSqZeroExt k k) ∈ N' := fun m hm => by
    have h := hle (hN' m hm)
    change primExtract k (comul (R := k) m) ∈ N' at h
    rwa [primExtract_comul] at h
  have hx : (inr 1 : TrivSqZeroExt k k) ∈ Submodule.span k {inl 1} ⊔ N' := by
    rw [hc.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  have hz1 : z.snd = 1 := by simpa using congrArg TrivSqZeroExt.snd hyz
  have h1 : (inl 1 : TrivSqZeroExt k k) ∈ N' := by simpa [hz1] using hsnd z hz
  have h0 := (Submodule.disjoint_def.mp hc.disjoint) _ (Submodule.mem_span_singleton_self _) h1
  simpa using congrArg TrivSqZeroExt.fst h0

end Prim

section Coconnected

/-- The one-dimensional comodule `k_g`, `π(c) = c ⊗ g`, of a group-like `g`. -/
def charComodule {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {g : H}
    (hg : IsGroupLikeElem k g) : RightComodule k H k where
  coact := (TensorProduct.mk k k H).flip g
  coassoc := by
    apply LinearMap.ext_ring
    simp [hg.comul_eq_tmul_self]
  coact_counit := by
    apply LinearMap.ext_ring
    simp [hg.counit_eq_one]

/-- Instance: the trivial Hopf algebra `k` is coconnected (every comodule over `k` is trivial).
Catalogue: qt-def-coconnected-hopf-algebra. -/
theorem isCoconnected_self (k : Type u) [Field k] : HopfAlgebra.IsCoconnected k k := by
  intro M _ _ P _ _ m
  apply (TensorProduct.rid k M).injective
  have hid : ∀ t : M ⊗[k] k, (counit (R := k) (A := k)).lTensor M t = t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a r => rw [LinearMap.lTensor_tmul]; rfl
    | add s t hs ht => rw [map_add, hs, ht]
  have h := LinearMap.congr_fun P.coact_counit m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hid, LinearMap.id_apply] at h
  rw [h, TensorProduct.rid_tmul, one_smul]

/-- Non-instance: a Hopf algebra with a group-like `g ≠ 1` is not coconnected (`k_g` is a simple,
nontrivial comodule).
Catalogue: qt-def-coconnected-hopf-algebra. -/
theorem not_isCoconnected_of_groupLike {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    {g : H} (hg : IsGroupLikeElem k g) (hg1 : g ≠ 1) : ¬ HopfAlgebra.IsCoconnected k H := by
  intro h
  have h1 := h k (charComodule hg) inferInstance
    (fun N _ => submodule_self_eq_bot_or_top k N) 1
  apply hg1
  simpa [charComodule] using congrArg (TensorProduct.lid k H) h1

/-- Non-instance: the group algebra `ℚ[C₂]` is not coconnected.
Catalogue: qt-def-coconnected-hopf-algebra. -/
theorem not_isCoconnected_groupAlgebra :
    ¬ HopfAlgebra.IsCoconnected ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) := by
  refine not_isCoconnected_of_groupLike
    (MonoidAlgebra.isGroupLikeElem_single_one (Multiplicative.ofAdd 1)) fun h => ?_
  rw [MonoidAlgebra.one_def, MonoidAlgebra.single_inj] at h
  rcases h with ⟨hg, -⟩ | ⟨h10, -⟩
  · exact absurd (congrArg Multiplicative.toAdd hg) (by decide)
  · exact one_ne_zero h10

end Coconnected

section Frobenius

/-- Left counit law of the Frobenius comultiplication: `∑ ε(a wᵢ) vᵢ = a`. -/
theorem lid_rTensor_frobeniusComul {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (ε : A →ₗ[k] k) (h : ((LinearMap.mul k A).compr₂ ε).IsNondegenerate) (a : A) :
    TensorProduct.lid k A (ε.rTensor A (LinearMap.frobeniusComul ε a)) = a := by
  have key : ε.rTensor A ∘ₗ TensorProduct.map (LinearMap.mul' k A) LinearMap.id =
      TensorProduct.map (TensorProduct.lift ((LinearMap.mul k A).compr₂ ε)) LinearMap.id := by
    rw [LinearMap.rTensor, ← TensorProduct.map_comp, LinearMap.id_comp]
    congr 1
    apply TensorProduct.ext'
    intro x y
    simp
  have hγ : LinearMap.frobeniusCopairing ε = h.1.choose := dif_pos h
  have hs : LinearMap.leftSnake ((LinearMap.mul k A).compr₂ ε) h.1.choose a = a := by
    rw [h.1.choose_spec, LinearMap.id_apply]
  conv_rhs => rw [← hs]
  simp only [LinearMap.frobeniusComul, LinearMap.leftSnake, hγ, LinearMap.comp_apply,
    LinearEquiv.coe_coe]
  rw [← LinearMap.comp_apply (ε.rTensor A), key]

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- `Q_L` is counital: `(ε̃_L ⊗ id) ∘ Δ̃_L = id` whenever `φ_L` pairs nondegenerately (which
Larson–Sweedler guarantees for a nonzero integral).
Catalogue: qt-con-the-frobenius-algebras-q-l-q-r-attached-to-a-hopf-algebra-vi. -/
theorem frobeniusLeft_counit (φ : {φ : Module.Dual k H // φ ≠ 0 ∧
      ∀ ψ : WithConv (H →ₗ[k] k), ψ * toConv φ = ψ.ofConv 1 • toConv φ})
    (hφ : ((LinearMap.mul k H).compr₂ φ.1).IsNondegenerate) (a : H) :
    TensorProduct.lid k H ((CoalgebraStruct.counit (self := HopfAlgebra.frobeniusLeft φ)).rTensor H
      (CoalgebraStruct.comul (self := HopfAlgebra.frobeniusLeft φ) a)) = a :=
  lid_rTensor_frobeniusComul φ.1 hφ a

/-- `Q_R` is counital: `(ε̃_R ⊗ id) ∘ Δ̃_R = id` whenever `φ_R` pairs nondegenerately.
Catalogue: qt-con-the-frobenius-algebras-q-l-q-r-attached-to-a-hopf-algebra-vi. -/
theorem frobeniusRight_counit (φ : {φ : Module.Dual k H // φ ≠ 0 ∧
      ∀ ψ : WithConv (H →ₗ[k] k), toConv φ * ψ = ψ.ofConv 1 • toConv φ})
    (hφ : ((LinearMap.mul k H).compr₂ φ.1).IsNondegenerate) (a : H) :
    TensorProduct.lid k H ((CoalgebraStruct.counit (self := HopfAlgebra.frobeniusRight φ)).rTensor
      H (CoalgebraStruct.comul (self := HopfAlgebra.frobeniusRight φ) a)) = a :=
  lid_rTensor_frobeniusComul φ.1 hφ a

variable (k' : Type*) [Field k']

/-- `id : k → k` is a nonzero left integral of the dual of the trivial Hopf algebra `k`. -/
def idLeftIntegral : {φ : Module.Dual k' k' // φ ≠ 0 ∧
    ∀ ψ : WithConv (k' →ₗ[k'] k'), ψ * toConv φ = ψ.ofConv 1 • toConv φ} :=
  ⟨LinearMap.id, fun h => by simpa using LinearMap.congr_fun h (1 : k'),
    fun ψ => by
      ext
      simp [LinearMap.convMul_apply, CommSemiring.comul_apply]⟩

/-- `id : k → k` is a nonzero right integral of the dual of the trivial Hopf algebra `k`. -/
def idRightIntegral : {φ : Module.Dual k' k' // φ ≠ 0 ∧
    ∀ ψ : WithConv (k' →ₗ[k'] k'), toConv φ * ψ = ψ.ofConv 1 • toConv φ} :=
  ⟨LinearMap.id, fun h => by simpa using LinearMap.congr_fun h (1 : k'),
    fun ψ => by
      ext
      simp [LinearMap.convMul_apply, CommSemiring.comul_apply, mul_comm]⟩

theorem id_isNondegenerate :
    ((LinearMap.mul k' k').compr₂ (LinearMap.id : k' →ₗ[k'] k')).IsNondegenerate := by
  refine ⟨⟨LinearMap.toSpanSingleton k' _ ((1 : k') ⊗ₜ[k'] (1 : k')), ?_⟩,
    ⟨LinearMap.toSpanSingleton k' _ ((1 : k') ⊗ₜ[k'] (1 : k')), ?_⟩⟩ <;>
  · apply LinearMap.ext_ring
    simp [LinearMap.leftSnake, LinearMap.rightSnake]

/-- For the trivial Hopf algebra `k` with `φ_L = id`, `Q_L = k` with `Δ̃_L(1) = 1 ⊗ 1`.
Catalogue: qt-con-the-frobenius-algebras-q-l-q-r-attached-to-a-hopf-algebra-vi. -/
theorem frobeniusLeft_self_comul_one :
    CoalgebraStruct.comul (self := HopfAlgebra.frobeniusLeft (idLeftIntegral k')) (1 : k') =
      (1 : k') ⊗ₜ[k'] (1 : k') := by
  have h := lid_rTensor_frobeniusComul (LinearMap.id : k' →ₗ[k'] k') (id_isNondegenerate k') 1
  rw [LinearMap.rTensor_id, LinearMap.id_apply] at h
  apply (TensorProduct.lid k' k').injective
  rw [TensorProduct.lid_tmul, one_smul]
  exact h

/-- For the trivial Hopf algebra `k` with `φ_R = id`, `Q_R = k` with `Δ̃_R(1) = 1 ⊗ 1`.
Catalogue: qt-con-the-frobenius-algebras-q-l-q-r-attached-to-a-hopf-algebra-vi. -/
theorem frobeniusRight_self_comul_one :
    CoalgebraStruct.comul (self := HopfAlgebra.frobeniusRight (idRightIntegral k')) (1 : k') =
      (1 : k') ⊗ₜ[k'] (1 : k') := by
  have h := lid_rTensor_frobeniusComul (LinearMap.id : k' →ₗ[k'] k') (id_isNondegenerate k') 1
  rw [LinearMap.rTensor_id, LinearMap.id_apply] at h
  apply (TensorProduct.lid k' k').injective
  rw [TensorProduct.lid_tmul, one_smul]
  exact h

end Frobenius

end CoalgebraSemisimpleSanity

namespace CoalgebraSemisimpleSanity

section MathlibAgreement

/-- Agreement for `Fun(G)` with Mathlib's `Pi.algebra`: `G → k` is a commutative unital
`k`-algebra under pointwise operations, with `k` acting as the constant functions, and for finite
`G` there is the identification `Fun(G) ⊗ Fun(G) ≃ₐ Fun(G × G)` (curried as `G → G → k`).
Catalogue: qt-con-algebra-of-functions-on-a-group. -/
theorem funAlgebra_agreement (k G : Type*) [Field k] [Fintype G] [DecidableEq G] :
    (∀ c : k, @algebraMap k (G → k) _ _ (Pi.algebra G fun _ => k) c = fun _ => c) ∧
      (∀ f g : G → k, f * g = g * f ∧ ∀ x, (f * g) x = f x * g x) ∧
      (1 : G → k) = (fun _ => 1) ∧
      Nonempty ((G → k) ⊗[k] (G → k) ≃ₐ[k] (G → G → k)) :=
  ⟨fun _ => rfl, fun f g => ⟨mul_comm f g, fun _ => rfl⟩, rfl,
    ⟨Algebra.TensorProduct.piScalarRight k k (G → k) G⟩⟩

/-- Agreement for cocommutative coalgebras with `FlatCocommCoalgCat`: over a field (where every
module is flat) a coalgebra `(C, δ)` underlies an object of `FlatCocommCoalgCat` exactly when
`τ ∘ δ = δ`, `τ` the flip of tensor factors.
Catalogue: qt-def-cocommutative-coalgebra. -/
theorem flatCocommCoalgCat_agreement {k : Type u} [Field k] (C : CoalgCat.{u} k) :
    (∃ X : FlatCocommCoalgCat.{u, u} k, X.obj = C) ↔
      (TensorProduct.comm k C C).toLinearMap ∘ₗ comul (R := k) (A := C) = comul := by
  constructor
  · rintro ⟨X, rfl⟩
    exact X.property.2.comm_comp_comul
  · intro h
    exact ⟨⟨C, inferInstance, ⟨h⟩⟩, rfl⟩

/-- Agreement for group-like elements with `IsGroupLikeElem`: over a field, a nonzero element `a`
of a coalgebra is group-like exactly when `Δ a = a ⊗ a` (the normalisation `ε a = 1` is then
forced by the counit law); and the unit `1` of a bialgebra is group-like.
Catalogue: qt-def-group-like-element-of-a-hopf-coalgebra. -/
theorem isGroupLikeElem_agreement {k C B : Type*} [Field k] [AddCommGroup C] [Module k C]
    [Coalgebra k C] [Ring B] [Bialgebra k B] (a : C) (ha : a ≠ 0) :
    (IsGroupLikeElem k a ↔ comul (R := k) a = a ⊗ₜ[k] a) ∧ IsGroupLikeElem k (1 : B) := by
  refine ⟨⟨fun h => h.comul_eq_tmul_self, fun h => ⟨?_, h⟩⟩, .one⟩
  have hc := rTensor_counit_comul (R := k) a
  rw [h, LinearMap.rTensor_tmul] at hc
  have hc' := congrArg (TensorProduct.lid k C) hc
  rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, one_smul] at hc'
  have : (counit (R := k) a - 1) • a = 0 := by rw [sub_smul, hc', one_smul, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right ha)

/-- Agreement for the integrals of a Hopf algebra `H` with `AlgHom.leftIntegrals` /
`AlgHom.rightIntegrals` taken at the counit: `I_L(H) = {y : x y = ε(x) y ∀ x}` and
`I_R(H) = {y : y x = ε(x) y ∀ x}`.
Catalogue: qt-def-integral-in-a-hopf-algebra-2. -/
theorem leftIntegrals_agreement {F H : Type*} [Field F] [Ring H] [HopfAlgebra F H]
    [FiniteDimensional F H] (y : H) :
    (y ∈ (Bialgebra.counitAlgHom F H).leftIntegrals ↔ ∀ x : H, x * y = counit (R := F) x • y) ∧
      (y ∈ (Bialgebra.counitAlgHom F H).rightIntegrals ↔
        ∀ x : H, y * x = counit (R := F) x • y) :=
  ⟨AlgHom.mem_leftIntegrals _, AlgHom.mem_rightIntegrals _⟩

/-- A group-like element spans a simple subcoalgebra, so lies in the coradical. -/
theorem mem_coradical_of_isGroupLikeElem {k C : Type*} [Field k] [AddCommGroup C] [Module k C]
    [Coalgebra k C] {g : C} (hg : IsGroupLikeElem k g) : g ∈ coradical k C :=
  (le_iSup₂ (f := fun (D : Submodule k C) (_ : D.IsSimpleSubcoalgebra) => D) _
    (isSimpleSubcoalgebra_span_groupLike hg)) (Submodule.mem_span_singleton_self g)

/-- Agreement for pointed Hopf algebras with `HopfAlgebra.IsPointed`: the group
algebra `k[G]` of any group is pointed — its coradical (the sum of its simple subcoalgebras) is the
span of its group-likes, both being all of `k[G]` (each `g ∈ G` spans a one-dimensional simple
subcoalgebra).
Catalogue: qt-def-pointed-hopf-algebra. -/
theorem isPointed_agreement (k G : Type*) [Field k] [Group G] :
    HopfAlgebra.IsPointed k (MonoidAlgebra k G) ∧
      coradical k (MonoidAlgebra k G) = ⊤ := by
  have hspan : Submodule.span k (Set.range fun g : G => MonoidAlgebra.single g (1 : k)) = ⊤ := by
    have hb : (fun g : G => MonoidAlgebra.single g (1 : k)) = ⇑(MonoidAlgebra.basis G k) :=
      funext fun g => (MonoidAlgebra.basis_apply k g).symm
    rw [hb]
    exact (MonoidAlgebra.basis G k).span_eq
  have hcor : coradical k (MonoidAlgebra k G) = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact mem_coradical_of_isGroupLikeElem (MonoidAlgebra.isGroupLikeElem_single_one g)
  refine ⟨?_, hcor⟩
  change coradical k _ = _
  rw [hcor, eq_comm, eq_top_iff, ← hspan]
  exact Submodule.span_mono (by
    rintro _ ⟨g, rfl⟩
    exact MonoidAlgebra.isGroupLikeElem_single_one g)

/-- Agreement for primitive elements with `IsPrimitiveElem` and `Bialgebra.primitives`: `x` is
primitive exactly when `Δ x = x ⊗ 1 + 1 ⊗ x`, the primitives are the elements of
`Bialgebra.primitives`, and `0` is primitive.
Catalogue: qt-def-primitive-element-of-a-hopf-coalgebra. -/
theorem isPrimitiveElem_agreement {R A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A] :
    (∀ x : A, IsPrimitiveElem R x ↔ comul (R := R) x = x ⊗ₜ[R] (1 : A) + (1 : A) ⊗ₜ[R] x) ∧
      (∀ x : A, x ∈ Bialgebra.primitives R A ↔ IsPrimitiveElem R x) ∧
      IsPrimitiveElem R (0 : A) := by
  refine ⟨fun _ => Iff.rfl, fun x => ?_, ?_⟩
  · change comul (R := R) x = _ ↔ _
    simp only [LinearMap.add_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
    exact Iff.rfl
  · simp [IsPrimitiveElem]

/-- Agreement for semisimple algebras with `IsSemisimpleRing` (Wedderburn–Artin): a
finite-dimensional algebra over an algebraically closed field `F` (e.g. `ℂ`) is semisimple
exactly when it is isomorphic to a finite product `∏ᵢ M_{dᵢ}(F)` of matrix algebras.
Catalogue: qt-def-semisimple-algebra. -/
theorem isSemisimpleRing_agreement (F A : Type*) [Field F] [IsAlgClosed F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] :
    IsSemisimpleRing A ↔ ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (A ≃ₐ[F] Π i, Matrix (Fin (d i)) (Fin (d i)) F) := by
  constructor
  · intro _
    exact IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed F A
  · rintro ⟨n, d, -, ⟨e⟩⟩
    exact e.toRingEquiv.symm.isSemisimpleRing

end MathlibAgreement

end CoalgebraSemisimpleSanity
