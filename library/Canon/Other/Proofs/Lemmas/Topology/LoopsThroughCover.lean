import Canon.Other.Proofs.Lemmas.Topology.PieceGenerators

/-!
# Loops in a space covered by sets without essential loops

When finitely many path connected open sets with path connected pairwise intersections cover a
space and contain no loop that is essential in it, the loops of the space are carried by a compact
connected set: a map constant on that set kills all loops. When two such sets are given, one of
them simply connected, the space is simply connected as soon as the loops in the other die in it.

## Main results

* `Canon.exists_isCompact_forall_map_homotopic_refl`: the compact set;
* `Canon.simplyConnectedSpace_of_union`: the space covered by two open sets.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Canon

open Path.Homotopic.Quotient (mk mk_trans mk_symm trans_assoc trans_symm symm_trans refl_trans
  trans_refl)

variable {X : Type*} [TopologicalSpace X]

/-- In a space with a finite cover by path connected open sets with path connected pairwise
intersections, in each of which paths with the same ends are homotopic in the space, a compact
connected set through a given point carries all loops: a map constant on it kills them. -/
theorem exists_isCompact_forall_map_homotopic_refl [PathConnectedSpace X] (x₀ : X) {ι : Type*}
    [Finite ι] {U : ι → Set X} (hU : ∀ i, IsOpen (U i))
    (hUc : ∀ i, ∀ a ∈ U i, ∀ b ∈ U i, JoinedIn (U i) a b)
    (hUU : ∀ i j, ∀ a ∈ U i ∩ U j, ∀ b ∈ U i ∩ U j, JoinedIn (U i ∩ U j) a b)
    (hUh : ∀ i, ∀ a b : X, ∀ α β : Path a b,
      range α ⊆ U i → range β ⊆ U i → α.Homotopic β)
    (hcov : ⋃ i, U i = univ) :
    ∃ C : Set X, IsCompact C ∧ IsConnected C ∧ x₀ ∈ C ∧
      ∀ {Y : Type*} [TopologicalSpace Y] (f : C(X, Y)), (∀ x ∈ C, f x = f x₀) →
        ∀ γ : Path x₀ x₀, (γ.map f.continuous).Homotopic (Path.refl (f x₀)) := by
  classical
  let κ := {i // (U i).Nonempty}
  obtain ⟨p, g, hg⟩ := exists_basedClass_mem_closure_of_cover (x₀ := x₀) (R := univ)
    (C := fun i : κ => U i.1) (c := fun i => i.2.choose) isOpen_univ (fun i => hU i.1)
    (fun i => i.2.choose_spec) (fun i => hUc i.1) (fun i j => hUU i.1 j.1) (fun i => hUh i.1)
    (fun x _ => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.ge (mem_univ x))
      exact mem_iUnion.2 ⟨⟨i, x, hi⟩, hi⟩)
  choose ℓ hℓ using fun s : κ × κ => Quotient.exists_rep (FundamentalGroup.toPath (g s))
  set C : Set X := {x₀} ∪ ⋃ s, range (ℓ s)
  have hCc : IsCompact C :=
    isCompact_singleton.union (isCompact_iUnion fun s => isCompact_range (ℓ s).continuous)
  have hC : IsPreconnected C := by
    refine isPreconnected_of_forall x₀ fun y hy => ?_
    rcases hy with hy | hy
    · exact ⟨{x₀}, subset_union_left, rfl, hy, isPreconnected_singleton⟩
    · obtain ⟨s, hs⟩ := mem_iUnion.1 hy
      exact ⟨range (ℓ s), fun z hz => Or.inr (mem_iUnion_of_mem s hz), ⟨0, (ℓ s).source⟩, hs,
        isPreconnected_range (ℓ s).continuous⟩
  refine ⟨C, hCc, ⟨⟨x₀, Or.inl rfl⟩, hC⟩, Or.inl rfl, fun {Y} _ f hf γ => ?_⟩
  -- the homomorphism induced by the map kills the generators
  have hgen : Subgroup.closure (range g) ≤ (FundamentalGroup.map f x₀).ker := by
    rw [Subgroup.closure_le]
    rintro _ ⟨s, rfl⟩
    have e : FundamentalGroup.toPath (g s) = mk (ℓ s) := (hℓ s).symm
    show (FundamentalGroup.toPath (g s)).map f = Path.Homotopic.Quotient.refl _
    rw [e, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_refl]
    exact congrArg mk (Path.ext (funext fun t =>
      hf _ (Or.inr (mem_iUnion_of_mem s (mem_range_self t)))))
  have hγ : basedClass p γ ∈ (Subgroup.closure (range g)).op := hg _ _ γ (subset_univ _)
  rw [basedClass_loop] at hγ
  set c : FundamentalGroup X x₀ := FundamentalGroup.fromPath (mk (p x₀))
  set z : FundamentalGroup X x₀ := FundamentalGroup.fromPath (mk γ)
  have h1 : FundamentalGroup.map f x₀ (c⁻¹ * z * c) = 1 := hgen (by
    rw [← MulOpposite.op_inv, ← MulOpposite.op_mul, ← MulOpposite.op_mul] at hγ
    simpa [mul_assoc] using Subgroup.mem_op.1 hγ)
  have h2 : FundamentalGroup.map f x₀ z = 1 := by
    rw [map_mul, map_mul, map_inv] at h1
    exact (mul_right_inj (FundamentalGroup.map f x₀ c)⁻¹).1
      (by rw [mul_one]; exact mul_eq_one_iff_eq_inv.1 h1)
  exact Path.Homotopic.Quotient.eq.1 ((Path.Homotopic.Quotient.mk_map γ f).trans h2)

/-- A space covered by a simply connected open set and a path connected open set, meeting in a
path connected set, is simply connected if the loops at some point of the second are
null-homotopic in the space. -/
theorem simplyConnectedSpace_of_union {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) (hUs : IsSimplyConnected U) (hVc : IsPathConnected V)
    (hi : IsPathConnected (U ∩ V)) {x₀ : X} (hx₀ : x₀ ∈ V)
    (hloop : ∀ γ : Path x₀ x₀, range γ ⊆ V → γ.Homotopic (Path.refl x₀)) :
    SimplyConnectedSpace X := by
  classical
  have := hUs.simplyConnectedSpace
  have hUh : ∀ {a b : X} (α β : Path a b), range α ⊆ U → range β ⊆ U → α.Homotopic β := by
    intro a b α β hα hβ
    have ha : a ∈ U := hα ⟨0, α.source⟩
    have hb : b ∈ U := hα ⟨1, α.target⟩
    let lift : ∀ w : Path a b, range w ⊆ U → Path (⟨a, ha⟩ : U) ⟨b, hb⟩ := fun w hw =>
      { toFun := fun t => ⟨w t, hw (mem_range_self t)⟩
        source' := Subtype.ext w.source
        target' := Subtype.ext w.target }
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (lift α hα) (lift β hβ)
    exact ⟨(H.map ⟨Subtype.val, continuous_subtype_val⟩).cast
      (Path.ext (funext fun _ => rfl)) (Path.ext (funext fun _ => rfl))⟩
  obtain ⟨d, hd⟩ := hi.nonempty
  have hUc := hUs.isPathConnected
  let pV : ∀ a, a ∈ V → Path x₀ a := fun a ha => (hVc.joinedIn _ hx₀ a ha).somePath
  have hpV : ∀ a ha, range (pV a ha) ⊆ V := fun a ha =>
    range_subset_iff.2 (JoinedIn.somePath_mem _)
  have hmem : ∀ a, a ∉ V → a ∈ U := fun a ha => (hUV.ge (mem_univ a)).resolve_right ha
  let p : ∀ a, Path x₀ a := fun a =>
    if ha : a ∈ V then pV a ha
    else (pV d hd.2).trans (hUc.joinedIn d hd.1 a (hmem a ha)).somePath
  -- in the first set the chosen paths go through the chosen point
  have hpU : ∀ a ∈ U, ∀ w : Path d a, range w ⊆ U → mk (p a) = (mk (pV d hd.2)).trans (mk w) := by
    intro a haU w hw
    by_cases ha : a ∈ V
    · have j := hi.joinedIn d hd a ⟨haU, ha⟩
      have hj : range j.somePath ⊆ U ∩ V := range_subset_iff.2 j.somePath_mem
      rw [show mk w = mk j.somePath from Path.Homotopic.Quotient.eq.2
        (hUh _ _ hw (hj.trans inter_subset_left)), ← mk_trans, show p a = pV a ha from dif_pos ha]
      have hl : mk ((pV a ha).trans ((pV d hd.2).trans j.somePath).symm) =
          Path.Homotopic.Quotient.refl x₀ := by
        rw [← Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.eq]
        refine hloop _ ?_
        simp only [Path.trans_range, Path.symm_range, union_subset_iff]
        exact ⟨hpV a ha, hpV d hd.2, hj.trans inter_subset_right⟩
      rw [mk_trans, mk_symm] at hl
      calc mk (pV a ha) = ((mk (pV a ha)).trans (mk ((pV d hd.2).trans j.somePath)).symm).trans
            (mk ((pV d hd.2).trans j.somePath)) := by rw [trans_assoc, symm_trans, trans_refl]
        _ = _ := by rw [hl, refl_trans]
    · rw [show p a = _ from dif_neg ha, mk_trans]
      exact congrArg _ (Path.Homotopic.Quotient.eq.2
        (hUh _ _ (range_subset_iff.2 (JoinedIn.somePath_mem _)) hw))
  have hall : ∀ (a b : X) (α : Path a b), basedClass p α = 1 := fun a b α => by
    refine Subgroup.mem_bot.1 (basedClass_mem_of_cover (U := fun i : Bool => cond i U V)
      (fun i => by cases i <;> assumption) ?_ α fun y _ => ?_)
    · rintro (_ | _) a b α hα
      · have ha : a ∈ V := hα ⟨0, α.source⟩
        have hb : b ∈ V := hα ⟨1, α.target⟩
        refine Subgroup.mem_bot.2 (congrArg MulOpposite.op ?_)
        refine (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2
          (hloop _ ?_))).trans rfl
        simp only [p, dif_pos ha, dif_pos hb, Path.trans_range, Path.symm_range, union_subset_iff]
        exact ⟨⟨hpV a ha, hα⟩, hpV b hb⟩
      · have ha : a ∈ U := hα ⟨0, α.source⟩
        have hb : b ∈ U := hα ⟨1, α.target⟩
        have w := hUc.joinedIn d hd.1 a ha
        have hw : range w.somePath ⊆ U := range_subset_iff.2 w.somePath_mem
        refine Subgroup.mem_bot.2 (congrArg MulOpposite.op ?_)
        show FundamentalGroup.fromPath _ = _
        rw [mk_trans, mk_trans, mk_symm, hpU a ha _ hw, hpU b hb (w.somePath.trans α)
          (by rw [Path.trans_range]; exact union_subset hw hα), mk_trans,
          trans_assoc (mk (pV d hd.2)), trans_symm]
        rfl
    · rcases hUV.ge (mem_univ y) with h | h
      exacts [mem_iUnion.2 ⟨true, h⟩, mem_iUnion.2 ⟨false, h⟩]
  refine simply_connected_iff_loops_nullhomotopic.2
    ⟨⟨⟨x₀⟩, fun a b => ⟨(p a).symm.trans (p b)⟩⟩, fun x γ => ?_⟩
  have h := MulOpposite.op_injective (hall x x γ)
  have h' : ((mk (p x)).trans (mk γ)).trans (mk (p x)).symm = Path.Homotopic.Quotient.refl x₀ := by
    rw [← mk_trans, ← mk_symm, ← mk_trans]
    exact h
  rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_refl]
  calc mk γ = ((mk (p x)).symm.trans
        (((mk (p x)).trans (mk γ)).trans (mk (p x)).symm)).trans (mk (p x)) := by
        simp only [trans_assoc, symm_trans, trans_refl]
        rw [← trans_assoc, symm_trans, refl_trans]
    _ = _ := by rw [h', trans_refl, symm_trans]

end Canon
