import Canon.Hyperbolic.Manifold.Sanity
import Canon.Lemmas.Hyperbolic.CentralCovolume
import Canon.Lemmas.Hyperbolic.VirtualProperties.Covers.GroupFacts
import Canon.Lemmas.Hyperbolic.Whitehead.Volume
import Canon.Lemmas.Links3.Hyperbolic.LatticeGeneration
import Canon.Published3.Hyperbolic.LatticeGroup

/-!
# Tests for torsion-free lattices of hyperbolic 3-space

The group is the fundamental group of a complete hyperbolic 3-manifold of finite volume
(`isLatticeGroup_iff`); in other words, it is isomorphic to a torsion-free group of isometries of
hyperbolic 3-space that acts properly discontinuously and has finite covolume
(`isLatticeGroup_iff_exists_subgroup`).  Examples are the groups of closed hyperbolic 3-manifolds,
the group of the Whitehead link and the subgroups of finite index of another example.  Such a group
is finitely generated, by the thick–thin decomposition; it has no torsion and no centre, so it is not
abelian.
-/

namespace Published3.Hyperbolic.LatticeGroupSanity

open Metric Set MeasureTheory _root_.Hyperbolic

variable {G : Type*} [Group G]

/-- The condition in terms of fundamental groups. -/
theorem isLatticeGroup_iff : IsLatticeGroup G ↔
    ∃ M : FiniteVolumeManifold, ∀ x, Nonempty (G ≃* FundamentalGroup M.Carrier x) := by
  refine exists_congr fun M => ⟨fun ⟨e⟩ x => ?_, fun h => ?_⟩
  · obtain ⟨f⟩ := M.hyperbolicStructure.nonempty_mulEquiv_fundamentalGroup x
    exact ⟨e.trans f.symm⟩
  · obtain ⟨f⟩ := M.hyperbolicStructure.nonempty_mulEquiv_fundamentalGroup
      (M.hyperbolicStructure.proj (.mk 0 1 one_pos))
    exact (h _).map fun e => e.trans f

/-- The condition in terms of lattices: the group is isomorphic to a group of isometries of
hyperbolic 3-space that acts properly discontinuously, has no torsion and has finite covolume. -/
theorem isLatticeGroup_iff_exists_subgroup : IsLatticeGroup G ↔
    ∃ Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace),
      (∀ c r, {g | g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite) ∧
      (∀ g ∈ Γ, IsOfFinOrder g → g = 1) ∧ covolume Γ UpperHalfSpace < ⊤ ∧ Nonempty (G ≃* Γ) := by
  constructor
  · rintro ⟨M, he⟩
    refine ⟨M.hyperbolicStructure.Γ, M.hyperbolicStructure.properlyDiscontinuous, fun g hg h => ?_,
      M.hyperbolicStructure.volume_eq_covolume ▸ M.volume_lt_top, he⟩
    obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    by_contra hg1
    exact M.hyperbolicStructure.pow_ne_one (g := ⟨g, hg⟩) (fun h => hg1 (congrArg Subtype.val h))
      hn.ne' (Subtype.ext h)
  · rintro ⟨Γ, hΓ, htf, hvol, he⟩
    have hfree : ∀ g ∈ Γ, ∀ p, g p = p → g = 1 := by
      intro g hg p hp
      refine htf g hg ?_
      by_contra h
      have hinj : Function.Injective fun n : ℕ => g ^ n := injective_pow_iff_not_isOfFinOrder.2 h
      refine infinite_range_of_injective hinj ((hΓ p 0).subset ?_)
      rintro _ ⟨n, rfl⟩
      refine ⟨Γ.pow_mem hg n, p, ⟨p, mem_closedBall_self le_rfl, ?_⟩, mem_closedBall_self le_rfl⟩
      induction n with
      | zero => rfl
      | succ n ih => exact (congrArg (g ^ n) hp).trans ih
    exact ⟨⟨_, ⟨Γ, hfree, hΓ, .refl _⟩,
      (CompleteStructure.volume_eq_covolume ⟨Γ, hfree, hΓ, .refl _⟩).trans_lt hvol⟩, he⟩

/-- Example: the fundamental group of a closed hyperbolic 3-manifold. -/
theorem isLatticeGroup_fundamentalGroup {X : Type} [TopologicalSpace X] [CompactSpace X]
    (S : CompleteStructure X) (x : X) : IsLatticeGroup (FundamentalGroup X x) :=
  ⟨⟨X, S, S.volume_lt_top_of_compactSpace⟩, S.nonempty_mulEquiv_fundamentalGroup x⟩

/-- Example: the group of the Whitehead link, which has two parabolic generators. -/
theorem isLatticeGroup_whitehead : IsLatticeGroup Whitehead.group := by
  refine ⟨⟨_, Whitehead.model, ?_⟩, ⟨MulEquiv.refl _⟩⟩
  rw [Whitehead.volume_eq_eight_mul_lobachevsky_of_Γ_eq_group _ rfl]
  exact ENNReal.ofReal_lt_top

/-- A subgroup of finite index is the group of a finite covering, so it is one too. -/
theorem of_finiteIndex (h : IsLatticeGroup G) (H : Subgroup G) [H.FiniteIndex] :
    IsLatticeGroup H := by
  obtain ⟨M, ⟨e⟩⟩ := h
  set S := M.hyperbolicStructure
  set Γ := (H.map e.toMonoidHom).map S.Γ.subtype
  have hle : Γ ≤ S.Γ := Subgroup.map_subtype_le _
  let T : CompleteStructure (MulAction.orbitRel.Quotient Γ UpperHalfSpace) :=
    ⟨Γ, fun g hg => S.free g (hle hg),
      fun c r => (S.properlyDiscontinuous c r).subset fun g hg => ⟨hle hg.1, hg.2⟩, .refl _⟩
  have hidx : T.Γ.relIndex S.Γ = H.index := by
    rw [Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective
      S.Γ.subtype_injective]
    exact H.index_map_equiv e
  refine ⟨⟨_, T, ?_⟩, ⟨(H.equivMapOfInjective _ e.injective).trans
    (Subgroup.equivMapOfInjective _ _ S.Γ.subtype_injective)⟩⟩
  rw [S.volume_eq_relIndex_mul T hle (hidx.trans_ne Subgroup.FiniteIndex.index_ne_zero)]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) M.volume_lt_top

/-- The group is finitely generated: this is a theorem and no part of the definition. -/
theorem fg (h : IsLatticeGroup G) : Group.FG G := by
  obtain ⟨M, ⟨e⟩⟩ := h
  have := Links.LatticeGroup.fg_of_volume_lt_top M.volume_lt_top
  exact Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective

/-- The group has no torsion. -/
theorem pow_ne_one (h : IsLatticeGroup G) {g : G} (hg : g ≠ 1) {k : ℕ} (hk : k ≠ 0) :
    g ^ k ≠ 1 := by
  obtain ⟨M, ⟨e⟩⟩ := h
  rw [← e.map_ne_one_iff] at hg ⊢
  exact map_pow e g k ▸ M.hyperbolicStructure.pow_ne_one hg hk

/-- The group has trivial centre and more than one element. -/
theorem center_eq_bot (h : IsLatticeGroup G) : Subgroup.center G = ⊥ ∧ Nontrivial G := by
  obtain ⟨M, ⟨e⟩⟩ := h
  constructor
  · rw [Subgroup.eq_bot_iff_forall]
    intro z hz
    by_contra hz1
    refine M.volume_lt_top.ne (M.hyperbolicStructure.volume_eq_top_of_central (e z) (e z).2
      (fun h => hz1 (e.map_eq_one_iff.1 (Subtype.ext h))) fun g hg => ?_)
    have := congrArg e (Subgroup.mem_center_iff.1 hz (e.symm ⟨g, hg⟩))
    simpa using congrArg Subtype.val this
  · by_contra hG
    rw [not_nontrivial_iff_subsingleton] at hG
    refine M.volume_lt_top.ne (M.hyperbolicStructure.volume_eq_top_of_Γ_eq_bot ?_)
    exact (Subgroup.eq_bot_iff_forall _).2 fun g hg =>
      congrArg Subtype.val (e.symm.injective (Subsingleton.elim (e.symm ⟨g, hg⟩) (e.symm 1)))

/-- Non-example: no abelian group is one. -/
theorem not_isLatticeGroup_of_comm {G : Type*} [CommGroup G] : ¬ IsLatticeGroup G := by
  intro h
  obtain ⟨hc, hG⟩ := center_eq_bot h
  exact bot_ne_top (hc.symm.trans CommGroup.center_eq_top)

end Published3.Hyperbolic.LatticeGroupSanity
