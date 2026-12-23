import Canon.Topology.Algebra.Group.Completion
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Maps.Strict.Group

namespace CompletionSanity

open Filter Topology

/-- Degenerate case (`nt-def-compact-space`): the empty space is σ-compact (`K n = ∅`).
See more: Milne, *Arithmetic Duality Theorems*, §0, p. 13, prose, parenthetical.
Catalogue: nt-def-compact-space. -/
theorem sigmaCompact_of_isEmpty (X : Type*) [TopologicalSpace X] [IsEmpty X] :
    SigmaCompactSpace X :=
  ⟨⟨fun _ => ∅, fun _ => isCompact_empty, Set.eq_univ_of_forall fun x => isEmptyElim x⟩⟩

/-- Non-instance (`nt-def-compact-space`): an uncountable discrete space is not σ-compact (its
compact subsets are finite, so a countable union of them is countable).
See more: Milne, *Arithmetic Duality Theorems*, §0, p. 13, prose, parenthetical.
Catalogue: nt-def-compact-space. -/
theorem not_sigmaCompact_of_discrete_uncountable (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] [Uncountable X] : ¬ SigmaCompactSpace X := by
  intro h
  obtain ⟨K, hK, hU⟩ := h.exists_compact_covering
  have hc : (Set.univ : Set X).Countable :=
    hU ▸ Set.countable_iUnion fun n => (hK n).finite_of_discrete.countable
  exact not_countable (α := X) (Set.countable_univ_iff.1 hc)

/-- The inclusion of the discrete group `ℤ` in the additive
group of `p`-adic integers `ℤ_p` is a continuous homomorphism which is not strict (its image is not
discrete: `p^n → 0`).
See more: Milne, *Arithmetic Duality Theorems*, §0, p. 13, footnote to the Baire-category lemma.
Catalogue: nt-def-strict-morphism. -/
theorem not_isStrict_intCast_padicInt (p : ℕ) [hp : Fact p.Prime] :
    Continuous (Int.castAddHom ℤ_[p]) ∧ ¬ IsStrictMap (Int.castAddHom ℤ_[p]) := by
  refine ⟨continuous_of_discreteTopology, fun hs => ?_⟩
  set f := Int.castAddHom ℤ_[p]
  have h := AddMonoidHom.isStrictMap_iff_isHomeomorph_quotientKerEquivRange.mp hs
  have h1 : IsOpen ((QuotientAddGroup.mk : ℤ → ℤ ⧸ f.ker) '' {0}) :=
    QuotientAddGroup.isOpenMap_coe _ (isOpen_discrete _)
  have h2 := h.isOpenMap _ h1
  rw [Set.image_image, Set.image_singleton, QuotientAddGroup.mk_zero, map_zero] at h2
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp h2
  have h0 : (0 : ℤ_[p]) ∈ U := by
    have : (0 : f.range) ∈ Subtype.val ⁻¹' U := by rw [hUeq]; rfl
    simpa using this
  have hlt : ‖(p : ℤ_[p])‖ < 1 := by
    rw [PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨n, hn⟩ :=
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).eventually (hU.mem_nhds h0)).exists
  have hmem : (⟨(p : ℤ_[p]) ^ n, (p : ℤ) ^ n, by simp [f]⟩ : f.range) ∈ Subtype.val ⁻¹' U := hn
  rw [hUeq] at hmem
  have hzero : (p : ℤ_[p]) ^ n = 0 := congrArg Subtype.val hmem
  exact pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero) hzero

/-- Agreement with the source's ⸢onto its image⸣ clause (`nt-def-strict-morphism`): the zero
homomorphism `ℤ → ℝ` is strict, although it is not an open map into `ℝ` (its image `{0}` is open
in the image `f(G)`, not in `H`).
See more: Milne, *Arithmetic Duality Theorems*, §0, p. 13, prose.
Catalogue: nt-def-strict-morphism. -/
theorem isStrict_zero_int_real : IsStrictMap (0 : ℤ →+ ℝ) := by
  rw [AddMonoidHom.isStrictMap_iff_isHomeomorph_quotientKerEquivRange]
  have hsub : Subsingleton (0 : ℤ →+ ℝ).range := ⟨fun a b => by
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    obtain ⟨x, rfl⟩ := AddMonoidHom.mem_range.mp ha
    obtain ⟨y, rfl⟩ := AddMonoidHom.mem_range.mp hb
    rfl⟩
  refine ⟨continuous_of_const fun _ _ => Subsingleton.elim _ _, fun s _ => ?_,
    (QuotientAddGroup.quotientKerEquivRange _).bijective⟩
  rcases (QuotientAddGroup.quotientKerEquivRange (0 : ℤ →+ ℝ) '' s).eq_empty_or_nonempty with
    hs | hs
  · rw [hs]; exact isOpen_empty
  · rw [Subsingleton.eq_univ_of_nonempty hs]; exact isOpen_univ

/-- Characterisation (`nt-def-strict-morphism`): a strict homomorphism of topological groups is
continuous, as the source's ⸢continuous homomorphism⸣ requires (`Topology.IsStrictMap.continuous`).
See more: Milne, *Arithmetic Duality Theorems*, §0, p. 13, prose.
Catalogue: nt-def-strict-morphism. -/
theorem IsStrict.continuous {G H : Type*} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] {f : G →* H} (hf : IsStrictMap f) : Continuous f :=
  hf.continuous

/-- The subgroup `⊥` of a discrete group, as an open normal subgroup. -/
def botOpenNormal (G : Type*) [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    OpenNormalSubgroup G where
  toSubgroup := ⊥
  isOpen' := isOpen_discrete _

/-- Degenerate case (`nt-con-completion-of-a-topological-group`): a discrete group is its own
completion, i.e. `G → Ĝ` is bijective (the trivial subgroup is an open normal subgroup).
See more: Milne, *Arithmetic Duality Theorems*, §0, p. 13, prose.
Catalogue: nt-con-completion-of-a-topological-group. -/
theorem toCompletion_bijective_of_discrete (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : Function.Bijective (OpenNormalSubgroup.toCompletion G) := by
  set N₀ := botOpenNormal G
  have hle : ∀ N : OpenNormalSubgroup G, N₀ ≤ N := fun N a ha => by
    have : a = 1 := Subgroup.mem_bot.mp ha
    rw [this]; exact N.one_mem
  constructor
  · intro g h hgh
    have := congrFun (congrArg Subtype.val hgh) N₀
    change (g : G ⧸ N₀.toSubgroup) = h at this
    exact inv_mul_eq_one.mp (Subgroup.mem_bot.mp (QuotientGroup.eq.mp this))
  · rintro ⟨x, hx⟩
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (x N₀)
    refine ⟨g, Subtype.ext (funext fun N => ?_)⟩
    change (g : G ⧸ N.toSubgroup) = x N
    rw [← hx (hle N), ← hg]
    rfl

/-- Non-instance of the discrete case (`nt-con-completion-of-a-topological-group`): `ℝ`, which has
no open subgroup other than itself (it is connected), has trivial `Ĝ`; Milne's hypothesis (a basis
of neighbourhoods of `0` made of subgroups) fails for `ℝ`, and the definition uses the topology.
See more: Milne, *Arithmetic Duality Theorems*, §0, p. 13, prose.
Catalogue: nt-con-completion-of-a-topological-group. -/
theorem completion_real_subsingleton : Subsingleton (OpenNormalAddSubgroup.completion ℝ) := by
  have htop : ∀ N : OpenNormalAddSubgroup ℝ, ∀ a : ℝ, a ∈ N.toAddSubgroup := fun N a => by
    rcases isClopen_iff.mp N.toOpenAddSubgroup.isClopen with h | h
    · exact absurd (h ▸ N.zero_mem : (0 : ℝ) ∈ (∅ : Set ℝ)) (Set.notMem_empty 0)
    · exact (h ▸ Set.mem_univ a : a ∈ (N.toOpenAddSubgroup : Set ℝ))
  refine ⟨fun x y => Subtype.ext (funext fun N => ?_)⟩
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (x.1 N)
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (y.1 N)
  rw [← ha, ← hb]
  exact QuotientAddGroup.eq.mpr (htop N _)

/-- `ℤ` is residually finite: `g ≠ 0` survives in `ℤ/(|g|+1)ℤ`. -/
theorem int_residuallyFinite : AddGroup.ResiduallyFinite ℤ := by
  refine AddGroup.residuallyFinite_of_forall_exists_finite_addMonoidHom fun g hg => ?_
  refine ⟨ZMod (g.natAbs + 1), inferInstance, inferInstance, Int.castAddHom _, fun h => hg ?_⟩
  rw [Int.coe_castAddHom, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h
    (by rw [show ((g.natAbs + 1 : ℕ) : ℤ).natAbs = g.natAbs + 1 from rfl]; exact Nat.lt_succ_self _)

/-- The profinite completion of `ℤ` is `Ẑ`, an infinite
compact group into which `ℤ` embeds as a proper subgroup (the canonical map is injective but not
surjective), so the limit is over finite-index subgroups only.
Original citation: Milne, Class Field Theory, p. 55.
See more: Sutherland, 18.785 Number theory I, Lecture 26 (Fall 2021), Definition 26.13, Example 26.17;
Lenstra, Galois theory for schemes; Sharifi, Group and Galois Cohomology, Definition 2.1.32.
See more: Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, Example 5.4.4(vi).
Catalogue: nt-def-profinite-completion. -/
theorem profiniteCompletion_int_ne_int :
    Function.Injective (ProfiniteAddGrp.ProfiniteCompletion.etaFn (AddGrpCat.of ℤ)) ∧
      ¬ Function.Surjective (ProfiniteAddGrp.ProfiniteCompletion.etaFn (AddGrpCat.of ℤ)) := by
  have hinj : Function.Injective (ProfiniteAddGrp.ProfiniteCompletion.etaFn (AddGrpCat.of ℤ)) :=
    (ProfiniteAddGrp.ProfiniteCompletion.etaFn_injective_iff_residuallyFinite _).mpr
      int_residuallyFinite
  refine ⟨hinj, fun hsurj => ?_⟩
  set C := ProfiniteAddGrp.ProfiniteCompletion.completion (AddGrpCat.of ℤ)
  set η := ProfiniteAddGrp.ProfiniteCompletion.etaFn (AddGrpCat.of ℤ)
  have hcover : ⋃ n : ℤ, ({η n} : Set C) = Set.univ :=
    Set.eq_univ_of_forall fun y => by
      obtain ⟨n, rfl⟩ := hsurj y
      exact Set.mem_iUnion.mpr ⟨n, rfl⟩
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed (fun _ => isClosed_singleton) hcover
  have hopen : IsOpen ({η n} : Set C) := by
    obtain ⟨z, hz⟩ := hn
    have hz' : z ∈ ({η n} : Set C) := interior_subset hz
    rw [Set.mem_singleton_iff] at hz'
    rw [hz'] at hz
    have : interior ({η n} : Set C) = {η n} :=
      Set.Subset.antisymm interior_subset (Set.singleton_subset_iff.mpr hz)
    rw [← this]
    exact isOpen_interior
  have h0 : IsOpen ({0} : Set C) := by
    have : (fun z : C => z + η n) ⁻¹' {η n} = {0} := by ext z; simp
    rw [← this]
    exact hopen.preimage (continuous_add_const _)
  have := discreteTopology_of_isOpen_singleton_zero h0
  have : Finite C := finite_of_compact_of_discrete
  have : Finite ℤ := Finite.of_injective η hinj
  exact not_finite ℤ

section FiniteProfinite

open ProfiniteGrp.ProfiniteCompletion

/-- Degenerate case (`nt-def-profinite-completion`): a finite group (e.g. the trivial group) is its
own profinite completion, i.e. `G → Ĝ` is bijective (injective since `G` is residually finite,
surjective since its image is dense and finite, hence closed).
Original citation: Milne, Class Field Theory, p. 55.
See more: Sutherland, 18.785 Number theory I, Lecture 26 (Fall 2021), Definition 26.13, Example 26.17;
Lenstra, Galois theory for schemes; Sharifi, Group and Galois Cohomology, Definition 2.1.32.
See more: Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, Example 5.4.4(vi).
Catalogue: nt-def-profinite-completion. -/
theorem etaFn_bijective_of_finite (G : Type) [Group G] [Finite G] :
    Function.Bijective (etaFn (GrpCat.of G)) := by
  refine ⟨(etaFn_injective_iff_residuallyFinite _).2 (inferInstance : Group.ResiduallyFinite G),
    ?_⟩
  have hc : IsClosed (Set.range (etaFn (GrpCat.of G))) :=
    (Set.finite_range (etaFn (GrpCat.of G))).isClosed
  exact Set.range_eq_univ.1 (by rw [← hc.closure_eq]; exact (denseRange _).closure_range)

end FiniteProfinite

section AbelianProfinite

open ProfiniteAddGrp.ProfiniteCompletion

/-- Degenerate case (`nt-con-profinite-completion-of-an-abelian-group`): for a finite abelian
group `M`, the map `M → M^` is bijective.
See more: Milne, *Arithmetic Duality Theorems*, Notations and Conventions, p. vii, prose.
Catalogue: nt-con-profinite-completion-of-an-abelian-group. -/
theorem etaFn_bijective_of_finite_add (M : Type) [AddCommGroup M] [Finite M] :
    Function.Bijective (etaFn (AddGrpCat.of M)) := by
  refine ⟨(etaFn_injective_iff_residuallyFinite _).2
    (inferInstance : AddGroup.ResiduallyFinite M), ?_⟩
  have hc : IsClosed (Set.range (etaFn (AddGrpCat.of M))) :=
    (Set.finite_range (etaFn (AddGrpCat.of M))).isClosed
  exact Set.range_eq_univ.1 (by rw [← hc.closure_eq]; exact (denseRange _).closure_range)

/-- Non-instance (`nt-con-profinite-completion-of-an-abelian-group`): `ℚ` has no proper subgroup
of finite index (it is divisible), so `ℚ^` is trivial and `ℚ → ℚ^` is not injective.
See more: Milne, *Arithmetic Duality Theorems*, Notations and Conventions, p. vii, prose.
Catalogue: nt-con-profinite-completion-of-an-abelian-group. -/
theorem rat_completion_trivial :
    Subsingleton (completion (AddGrpCat.of ℚ)) ∧ ¬ Function.Injective (etaFn (AddGrpCat.of ℚ)) := by
  have key : ∀ (H : FiniteIndexNormalAddSubgroup (AddGrpCat.of ℚ)) (q : ℚ),
      q ∈ H.toAddSubgroup := by
    intro H q
    have hn : (H.toAddSubgroup.index : ℚ) ≠ 0 := by
      exact_mod_cast AddSubgroup.FiniteIndex.index_ne_zero
    have := H.toAddSubgroup.nsmul_index_mem (q / H.toAddSubgroup.index)
    rwa [nsmul_eq_mul, mul_div_cancel₀ _ hn] at this
  have hsub : Subsingleton (completion (AddGrpCat.of ℚ)) := by
    constructor
    intro a b
    apply Subtype.ext
    funext H
    have hq : ∀ u v : (AddGrpCat.of ℚ) ⧸ H.toAddSubgroup, u = v := by
      intro u v
      induction u using QuotientAddGroup.induction_on
      induction v using QuotientAddGroup.induction_on
      exact QuotientAddGroup.eq.2 (key H _)
    exact hq _ _
  refine ⟨hsub, fun hinj => ?_⟩
  have := hinj (Subsingleton.elim (etaFn (AddGrpCat.of ℚ) 1) (etaFn (AddGrpCat.of ℚ) 0))
  exact one_ne_zero this

end AbelianProfinite

end CompletionSanity
