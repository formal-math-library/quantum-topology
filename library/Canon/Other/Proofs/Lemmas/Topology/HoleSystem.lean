import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Canon.Other.Proofs.Lemmas.Topology.PathClassCast
import Canon.Other.Proofs.Lemmas.Topology.TwoOpenSets
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic.Group
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Groups of planar type and their gluing

A listed family of a group is a hole system when it generates, its product in the order of the
list is one, and this is the only relation: every assignment with product one extends to a
homomorphism. The classes of the boundary circles of a sphere with holes are the example. If two
open sets meet in a connected set with cyclic fundamental group whose generator is, up to inverse,
the last class of a system on one and the first class of a system on the other, then the other
classes form a system on the union.

## Main definitions and results

* `Canon.IsHoleSystem`, `Canon.IsLoopClass`
* `Canon.IsHoleSystem.exists_mulEquiv`: the group is free on all but the last member.
* `Canon.exists_hom_of_two_open`: the theorem of van Kampen for a cyclic intersection.
* `Canon.IsHoleSystem.union`: the gluing.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk trans_assoc trans_symm symm_trans refl_trans trans_refl)

namespace Canon

/-- A listed family that generates, has product one along the list and no other relation. -/
structure IsHoleSystem {G : Type*} [Group G] {ι : Type*} (c : ι → G) (l : List ι) : Prop where
  nodup : l.Nodup
  prod_eq : (l.map c).prod = 1
  closure_eq : Subgroup.closure (c '' {i | i ∈ l}) = ⊤
  exists_hom : ∀ {H : Type} [Group H] (a : ι → H), (l.map a).prod = 1 →
    ∃ ψ : G →* H, ∀ i ∈ l, ψ (c i) = a i

namespace IsHoleSystem

variable {G G' : Type*} [Group G] [Group G'] {ι : Type*} {c : ι → G} {l : List ι}

/-- Only the values on the list count. -/
theorem congr (h : IsHoleSystem c l) {c' : ι → G} (hc : ∀ i ∈ l, c' i = c i) :
    IsHoleSystem c' l where
  nodup := h.nodup
  prod_eq := by rw [List.map_congr_left hc, h.prod_eq]
  closure_eq := by
    rw [show c' '' {i | i ∈ l} = c '' {i | i ∈ l} from Set.image_congr hc, h.closure_eq]
  exists_hom a ha := by
    obtain ⟨ψ, hψ⟩ := h.exists_hom a ha
    exact ⟨ψ, fun i hi => by rw [hc i hi, hψ i hi]⟩

/-- An isomorphism carries systems to systems. -/
theorem map (h : IsHoleSystem c l) (e : G ≃* G') : IsHoleSystem (fun i => e (c i)) l where
  nodup := h.nodup
  prod_eq := by
    rw [show (fun i => e (c i)) = e ∘ c from rfl, ← List.map_map, ← map_list_prod, h.prod_eq,
      map_one]
  closure_eq := by
    rw [show (fun i => e (c i)) '' {i | i ∈ l} = e.toMonoidHom '' (c '' {i | i ∈ l}) by
        rw [← Set.image_comp]; rfl,
      ← MonoidHom.map_closure, h.closure_eq]
    exact Subgroup.map_top_of_surjective e.toMonoidHom e.surjective
  exists_hom a ha := by
    obtain ⟨ψ, hψ⟩ := h.exists_hom a ha
    exact ⟨ψ.comp e.symm.toMonoidHom, fun i hi => by simp [hψ i hi]⟩

/-- The list may be turned round. -/
theorem rotate {u v : List ι} (h : IsHoleSystem c (u ++ v)) : IsHoleSystem c (v ++ u) := by
  have hmem : {i | i ∈ v ++ u} = {i | i ∈ u ++ v} := by ext i; simp [or_comm]
  refine ⟨List.nodup_append_comm.1 h.nodup, ?_, by rw [hmem, h.closure_eq], fun a ha => ?_⟩
  · have := h.prod_eq
    rw [List.map_append, List.prod_append] at this ⊢
    exact mul_eq_one_comm.1 this
  · rw [List.map_append, List.prod_append] at ha
    obtain ⟨ψ, hψ⟩ := h.exists_hom a
      (by rw [List.map_append, List.prod_append]; exact mul_eq_one_comm.1 ha)
    exact ⟨ψ, fun i hi => hψ i (by simpa [or_comm] using hi)⟩

/-- The inverses form a system along the list read backwards. -/
theorem reverse (h : IsHoleSystem c l) : IsHoleSystem (fun i => (c i)⁻¹) l.reverse := by
  have key : ∀ {H : Type _} [Group H] (a : ι → H),
      (l.reverse.map fun i => (a i)⁻¹).prod = ((l.map a).prod)⁻¹ := fun a => by
    rw [List.prod_inv_reverse, List.map_map, List.map_reverse]
    rfl
  refine ⟨List.nodup_reverse.2 h.nodup, by rw [key, h.prod_eq, inv_one], ?_, fun a ha => ?_⟩
  · rw [eq_top_iff, ← h.closure_eq, Subgroup.closure_le]
    rintro _ ⟨i, hi, rfl⟩
    exact inv_inv (c i) ▸ Subgroup.inv_mem _
      (Subgroup.subset_closure ⟨i, show i ∈ l.reverse from List.mem_reverse.2 hi, rfl⟩)
  · obtain ⟨ψ, hψ⟩ := h.exists_hom (fun i => (a i)⁻¹) (by
      rw [← inv_eq_one, List.prod_inv_reverse, List.map_map, ← List.map_reverse]
      simpa [Function.comp_def] using ha)
    exact ⟨ψ, fun i hi => by rw [map_inv, hψ i (List.mem_reverse.1 hi), inv_inv]⟩

/-- The group is free on all but the last member, which is the inverse of their product. -/
theorem exists_mulEquiv {n : ℕ} (e : Fin (n + 1) → ι) (h : IsHoleSystem c (List.ofFn e)) :
    ∃ Φ : FreeGroup (Fin n) ≃* G, (∀ j, Φ (.of j) = c (e j.castSucc)) ∧
      (List.ofFn fun j : Fin n => c (e j.castSucc)).prod * c (e (Fin.last n)) = 1 := by
  classical
  have he : Function.Injective e := List.nodup_ofFn.1 h.nodup
  have hprod : (List.ofFn fun j : Fin n => c (e j.castSucc)).prod * c (e (Fin.last n)) = 1 := by
    have := h.prod_eq
    rwa [List.map_ofFn, List.ofFn_succ', List.prod_concat] at this
  let a' : Fin (n + 1) → FreeGroup (Fin n) :=
    Fin.snoc (α := fun _ => FreeGroup (Fin n)) (fun j => .of j)
      (List.ofFn fun j : Fin n => FreeGroup.of j).prod⁻¹
  let a : ι → FreeGroup (Fin n) := Function.extend e a' 1
  have ha : ∀ j, a (e j) = a' j := fun j => he.extend_apply _ _ j
  obtain ⟨ψ, hψ⟩ := h.exists_hom a (by
    rw [List.map_ofFn, List.ofFn_succ', List.prod_concat]
    simp [ha, a'])
  let Φ : FreeGroup (Fin n) →* G := FreeGroup.lift fun j => c (e j.castSucc)
  have h1 : ψ.comp Φ = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun j => by
    simp [Φ, hψ _ (List.mem_ofFn.2 ⟨j.castSucc, rfl⟩), ha, a']
  have h2 : Φ.comp ψ = MonoidHom.id G := by
    refine MonoidHom.eq_of_eqOn_dense h.closure_eq ?_
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hi
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply,
      hψ _ (List.mem_ofFn.2 ⟨j, rfl⟩), ha, a']
    induction j using Fin.lastCases with
    | cast j => simp [Φ]
    | last =>
      rw [Fin.snoc_last, map_inv, map_list_prod, List.map_ofFn, inv_eq_iff_mul_eq_one]
      simpa [Φ, Function.comp_def] using hprod
  exact ⟨MulEquiv.ofBijective Φ
    ⟨Function.LeftInverse.injective (g := ψ) (DFunLike.congr_fun h1),
      Function.RightInverse.surjective (g := ψ) (DFunLike.congr_fun h2)⟩,
    fun j => FreeGroup.lift_apply_of, hprod⟩

end IsHoleSystem

variable {X : Type*} [TopologicalSpace X]

/-- A class at a point that, up to inverse, is a given loop brought there along some path. -/
def IsLoopClass {x p : X} (z : FundamentalGroup X x) (m : Quotient p p) : Prop :=
  ∃ r : Quotient x p, z = FundamentalGroup.fromPath ((r.trans m).trans r.symm) ∨
    z⁻¹ = FundamentalGroup.fromPath ((r.trans m).trans r.symm)

namespace IsLoopClass

variable {x p : X} {z : FundamentalGroup X x} {m : Quotient p p}

/-- The inverse is a class of the same loop. -/
theorem inv (h : IsLoopClass z m) : IsLoopClass z⁻¹ m := by
  obtain ⟨r, h⟩ := h
  exact ⟨r, by rw [inv_inv]; exact h.symm⟩

/-- A change of the base point keeps the loop. -/
theorem base (h : IsLoopClass z m) {y : X} (q : Path x y) :
    IsLoopClass (FundamentalGroup.fundamentalGroupMulEquivOfPath q z) m := by
  obtain ⟨r, h⟩ := h
  have e : ∀ w : Quotient x x, FundamentalGroup.fundamentalGroupMulEquivOfPath q
      (FundamentalGroup.fromPath w) =
      FundamentalGroup.fromPath (((mk q).symm.trans w).trans (mk q)) := fun w => by
    rw [trans_assoc]
    rfl
  refine ⟨(mk q).symm.trans r, ?_⟩
  rw [← map_inv, quotient_trans_symm, quotient_symm_symm]
  rcases h with h | h <;> [left; right] <;> rw [h, e ((r.trans m).trans r.symm)] <;>
    simp only [trans_assoc]

/-- A loop may be replaced by one of which it is the transport. -/
theorem trans_loop (h : IsLoopClass z m) {p' : X} (s : Quotient p p') {m' : Quotient p' p'}
    (hm : m = (s.trans m').trans s.symm) : IsLoopClass z m' := by
  obtain ⟨r, h⟩ := h
  refine ⟨r.trans s, ?_⟩
  have e : ((r.trans s).trans m').trans (r.trans s).symm = (r.trans m).trans r.symm := by
    rw [hm, quotient_trans_symm]
    simp only [trans_assoc]
  rwa [e]

/-- The loop may be reversed. -/
theorem of_symm (h : IsLoopClass z m.symm) : IsLoopClass z m := by
  obtain ⟨r, h⟩ := h
  have e : (FundamentalGroup.fromPath ((r.trans m.symm).trans r.symm))⁻¹ =
      FundamentalGroup.fromPath ((r.trans m).trans r.symm) := by
    rw [FundamentalGroup.inv_def]
    refine congrArg FundamentalGroup.fromPath ?_
    show ((r.trans m.symm).trans r.symm).symm = _
    simp only [quotient_trans_symm, quotient_symm_symm, trans_assoc]
  exact ⟨r, h.symm.imp (fun h => by rw [← e, ← h, inv_inv]) fun h => by rw [← e, ← h]⟩

/-- Classes of a loop are classes of every loop that one of them is a class of. -/
theorem trans_class (h : IsLoopClass z m) {p' : X} {m' : Quotient p' p'} (h' : IsLoopClass z m')
    {x' : X} {z' : FundamentalGroup X x'} (hz : IsLoopClass z' m) : IsLoopClass z' m' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := h'
  have key : ∀ m'' : Quotient p' p',
      FundamentalGroup.fromPath ((r.trans m).trans r.symm) =
        FundamentalGroup.fromPath ((s.trans m'').trans s.symm) →
      m = ((r.symm.trans s).trans m'').trans (r.symm.trans s).symm := fun m'' e => by
    have e' : (r.trans m).trans r.symm = (s.trans m'').trans s.symm := e
    calc m = r.symm.trans (((r.trans m).trans r.symm).trans r) := by
          simp only [trans_assoc, symm_trans, trans_refl]
          rw [← trans_assoc r.symm, symm_trans, refl_trans]
      _ = _ := by
          rw [e', quotient_trans_symm, quotient_symm_symm]
          simp only [trans_assoc]
  have einv : (FundamentalGroup.fromPath ((s.trans m').trans s.symm))⁻¹ =
      FundamentalGroup.fromPath ((s.trans m'.symm).trans s.symm) := by
    rw [FundamentalGroup.inv_def]
    refine congrArg FundamentalGroup.fromPath ?_
    show ((s.trans m').trans s.symm).symm = _
    simp only [quotient_trans_symm, quotient_symm_symm, trans_assoc]
  rcases hr with hr | hr <;> rcases hs with hs | hs
  · exact hz.trans_loop _ (key _ (hr.symm.trans hs))
  · exact (hz.trans_loop _ (key _ (by rw [← einv, ← hs, inv_inv, hr]))).of_symm
  · exact (hz.trans_loop _ (key _ (by rw [← einv, ← hs, ← hr]))).of_symm
  · exact hz.trans_loop _ (key _ (hr.symm.trans hs))

/-- Maps keep the relation. -/
theorem map (h : IsLoopClass z m) {Y : Type*} [TopologicalSpace Y] (f : C(X, Y)) :
    IsLoopClass (FundamentalGroup.map f x z) (m.map f) := by
  obtain ⟨r, h⟩ := h
  have e : ((r.trans m).trans r.symm).map f = ((r.map f).trans (m.map f)).trans (r.map f).symm := by
    induction r using Path.Homotopic.Quotient.ind
    induction m using Path.Homotopic.Quotient.ind
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_map, Path.map_trans, Path.map_symm]
  refine ⟨r.map f, ?_⟩
  rw [← map_inv, ← e]
  exact h.imp (congrArg (FundamentalGroup.map f x)) (congrArg (FundamentalGroup.map f x))

end IsLoopClass

/-- The map of a subset into a larger one. -/
abbrev setInclusion {A B : Set X} (h : A ⊆ B) : C(A, B) :=
  ⟨Set.inclusion h, continuous_inclusion h⟩

/-- In a union of two open sets that meet in a path connected set with cyclic fundamental group,
homomorphisms on the two that agree on the generator extend, uniquely as the two groups generate
that of the union. -/
theorem exists_hom_of_two_open {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hcov : ∀ x, x ∈ A ∨ x ∈ B) (hAc : IsPathConnected A) (hBc : IsPathConnected B)
    (hAB : IsPathConnected (A ∩ B)) (hnice : ∀ x : X, ∀ O ∈ 𝓝 x,
      ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    (x : (A ∩ B : Set X)) (γ : FundamentalGroup (A ∩ B : Set X) x)
    (hγ : ∀ z, ∃ k : ℤ, z = γ ^ k) {H : Type*} [Group H]
    (ψA : FundamentalGroup A ⟨(x : X), x.2.1⟩ →* H) (ψB : FundamentalGroup B ⟨(x : X), x.2.2⟩ →* H)
    (hψ : ψA (FundamentalGroup.map (setInclusion inter_subset_left) x γ) =
      ψB (FundamentalGroup.map (setInclusion inter_subset_right) x γ)) :
    (∀ S : Subgroup (FundamentalGroup X (x : X)),
      (∀ z, FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨(x : X), x.2.1⟩ : A) z ∈ S)
        →
      (∀ z, FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨(x : X), x.2.2⟩ : B) z ∈ S)
        →
        ∀ z, z ∈ S) ∧
    ∃ ψ : FundamentalGroup X (x : X) →* H,
      (∀ z, ψ (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨(x : X), x.2.1⟩ : A) z)
        =
        ψA z) ∧
      ∀ z, ψ (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (⟨(x : X), x.2.2⟩ : B) z) =
        ψB z := by
  classical
  refine ⟨fun S hSA hSB z => mem_subgroup_of_two_open hA hB hcov hAc hBc hAB x.2 S ?_ z, ?_⟩
  · rintro p (hp | hp)
    · exact hSA (FundamentalGroup.fromPath
        (mk (pathInSet (a := ⟨(x : X), x.2.1⟩) (b := ⟨(x : X), x.2.1⟩) p
          fun t => hp (mem_range_self t))))
    · exact hSB (FundamentalGroup.fromPath
        (mk (pathInSet (a := ⟨(x : X), x.2.2⟩) (b := ⟨(x : X), x.2.2⟩) p
          fun t => hp (mem_range_self t))))
  have hI := isPathConnected_iff_pathConnectedSpace.1 hAB
  let s : ∀ a : (A ∩ B : Set X), Path x a := fun a =>
    if h : x = a then (Path.refl x).cast rfl h.symm else PathConnectedSpace.somePath x a
  have hs : s x = Path.refl x := by simp [s]
  have hAs := isPathConnected_iff_pathConnectedSpace.1 hAc
  have hBs := isPathConnected_iff_pathConnectedSpace.1 hBc
  let pA : ∀ a : A, Path (⟨(x : X), x.2.1⟩ : A) a := fun a =>
    if h : (a : X) ∈ B then ((s ⟨a, a.2, h⟩).map (continuous_inclusion inter_subset_left)).cast rfl
      rfl
    else PathConnectedSpace.somePath _ _
  let pB : ∀ a : B, Path (⟨(x : X), x.2.2⟩ : B) a := fun a =>
    if h : (a : X) ∈ A then
      ((s ⟨a, h, a.2⟩).map (continuous_inclusion inter_subset_right)).cast rfl rfl
    else PathConnectedSpace.somePath _ _
  -- the value of a path in a member: that of the loop closed by the chosen paths, inverted
  let θA : ∀ ⦃a b : A⦄, Quotient a b → H := fun a b q =>
    (ψA (FundamentalGroup.fromPath (((mk (pA a)).trans q).trans (mk (pA b)).symm)))⁻¹
  let θB : ∀ ⦃a b : B⦄, Quotient a b → H := fun a b q =>
    (ψB (FundamentalGroup.fromPath (((mk (pB a)).trans q).trans (mk (pB b)).symm)))⁻¹
  have hjoin : ∀ {Y : Type _} [TopologicalSpace Y] {o a b c : Y} (p : Quotient o a) (q : Quotient a
      b)
      (p' : Quotient o b) (r : Quotient b c) (p'' : Quotient o c),
      (p.trans (q.trans r)).trans p''.symm =
        ((p.trans q).trans p'.symm).trans ((p'.trans r).trans p''.symm) := by
    intro Y _ o a b c p q p' r p''
    simp only [trans_assoc]
    rw [← trans_assoc p'.symm, symm_trans, refl_trans]
  have key : ∀ (a b : (A ∩ B : Set X)) (q : Path a b),
      θA (mk (q.map (continuous_inclusion inter_subset_left))) =
        θB (mk (q.map (continuous_inclusion inter_subset_right))) := by
    intro a b q
    obtain ⟨k, hk⟩ := hγ (FundamentalGroup.fromPath (mk (((s a).trans q).trans (s b).symm)))
    have e : ∀ {C : Set X} (hC : A ∩ B ⊆ C) (ψ : FundamentalGroup C ⟨x, hC x.2⟩ →* H),
        ψ (FundamentalGroup.fromPath (mk ((((s a).trans q).trans (s b).symm).map
          (continuous_inclusion hC)))) = ψ (FundamentalGroup.map (setInclusion hC) x γ) ^ k :=
      fun hC ψ => by
        rw [← map_zpow, ← map_zpow, ← hk]
        rfl
    have eA := e inter_subset_left ψA
    have eB := e inter_subset_right ψB
    rw [hψ] at eA
    simp only [θA, θB, pA, pB, dif_pos a.2.2, dif_pos b.2.2, dif_pos a.2.1, dif_pos b.2.1]
    simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans] at eA eB
    exact congrArg Inv.inv (eA.trans eB.symm)
  let θ : ∀ k : Bool, ∀ ⦃a b : ↥(cond k A B)⦄, Quotient a b → H := fun k =>
    match k with
    | true => θA
    | false => θB
  obtain ⟨Φ, hΦ, hext⟩ := exists_extension_of_transports (A := fun k => cond k A B)
    (fun k => by cases k <;> assumption)
    (fun z => (hcov z).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩) hnice θ
    (fun k a b c q r => by
      cases k
      · refine (congrArg (fun t => (ψB (FundamentalGroup.fromPath t))⁻¹)
          (hjoin (mk (pB a)) q (mk (pB b)) r (mk (pB c)))).trans ?_
        show _ = θB q * θB r
        simp only [θB]
        rw [← mul_inv_rev, ← map_mul]
        rfl
      · refine (congrArg (fun t => (ψA (FundamentalGroup.fromPath t))⁻¹)
          (hjoin (mk (pA a)) q (mk (pA b)) r (mk (pA c)))).trans ?_
        show _ = θA q * θA r
        simp only [θA]
        rw [← mul_inv_rev, ← map_mul]
        rfl)
    (fun k k' a b a' b' q q' hq => by
      cases k <;> cases k'
      · obtain rfl : a = a' := Subtype.ext (by simpa using hq 0)
        obtain rfl : b = b' := Subtype.ext (by simpa using hq 1)
        exact congrArg (fun t => θB (mk t)) (Path.ext (funext fun t => Subtype.ext (hq t)))
      · have h : ∀ t, (q t : X) ∈ A ∩ B := fun t => ⟨hq t ▸ (q' t).2, (q t).2⟩
        have hab : (a : X) ∈ A ∩ B ∧ (b : X) ∈ A ∩ B :=
          ⟨by simpa using h 0, by simpa using h 1⟩
        let w : Path (⟨a, hab.1⟩ : (A ∩ B : Set X)) ⟨b, hab.2⟩ :=
          pathInSet (q.map continuous_subtype_val) h
        obtain rfl : a' = ⟨a, hab.1.1⟩ := Subtype.ext (by simpa using (hq 0).symm)
        obtain rfl : b' = ⟨b, hab.2.1⟩ := Subtype.ext (by simpa using (hq 1).symm)
        refine ((congrArg (fun t => θB (mk t)) ?_).trans (key _ _ w).symm).trans
          (congrArg (fun t => θA (mk t)) ?_)
        · exact Path.ext (funext fun t => rfl)
        · exact Path.ext (funext fun t => Subtype.ext (hq t))
      · have h : ∀ t, (q t : X) ∈ A ∩ B := fun t => ⟨(q t).2, hq t ▸ (q' t).2⟩
        have hab : (a : X) ∈ A ∩ B ∧ (b : X) ∈ A ∩ B :=
          ⟨by simpa using h 0, by simpa using h 1⟩
        let w : Path (⟨a, hab.1⟩ : (A ∩ B : Set X)) ⟨b, hab.2⟩ :=
          pathInSet (q.map continuous_subtype_val) h
        obtain rfl : a' = ⟨a, hab.1.2⟩ := Subtype.ext (by simpa using (hq 0).symm)
        obtain rfl : b' = ⟨b, hab.2.2⟩ := Subtype.ext (by simpa using (hq 1).symm)
        refine ((congrArg (fun t => θA (mk t)) ?_).trans (key _ _ w)).trans
          (congrArg (fun t => θB (mk t)) ?_)
        · exact Path.ext (funext fun t => rfl)
        · exact Path.ext (funext fun t => Subtype.ext (hq t))
      · obtain rfl : a = a' := Subtype.ext (by simpa using hq 0)
        obtain rfl : b = b' := Subtype.ext (by simpa using hq 1)
        exact congrArg (fun t => θA (mk t)) (Path.ext (funext fun t => Subtype.ext (hq t))))
  refine ⟨MonoidHom.mk' (fun z : FundamentalGroup X (x : X) => (Φ z.toPath)⁻¹)
    fun z w => ?_, fun z => ?_, fun z => ?_⟩
  · rw [← mul_inv_rev]
    exact congrArg Inv.inv (hΦ _ _)
  · induction z using Path.Homotopic.Quotient.ind with | mk p =>
    show (Φ (mk (p.map continuous_subtype_val)))⁻¹ = _
    rw [hext true _ _ p]
    simp only [θ, θA, pA, dif_pos x.2.2, hs, inv_inv]
    refine congrArg ψA (?_ : ((Quotient.refl _).trans (mk p)).trans (Quotient.refl _).symm = mk p)
    rw [refl_trans, ← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm,
      Path.refl_symm, Path.Homotopic.Quotient.mk_refl, trans_refl]
  · induction z using Path.Homotopic.Quotient.ind with | mk p =>
    show (Φ (mk (p.map continuous_subtype_val)))⁻¹ = _
    rw [hext false _ _ p]
    simp only [θ, θB, pB, dif_pos x.2.1, hs, inv_inv]
    refine congrArg ψB (?_ : ((Quotient.refl _).trans (mk p)).trans (Quotient.refl _).symm = mk p)
    rw [refl_trans, ← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm,
      Path.refl_symm, Path.Homotopic.Quotient.mk_refl, trans_refl]

/-- Systems on two open sets that meet in a connected set with cyclic fundamental group glue when
the generator is, up to inverse, the last member of one and the first of the other. -/
theorem IsHoleSystem.union {ι : Type*} [DecidableEq ι] {A B : Set X} (hA : IsOpen A)
    (hB : IsOpen B) (hAc : IsPathConnected A) (hBc : IsPathConnected B)
    (hAB : IsPathConnected (A ∩ B)) (hnice : ∀ x : X, ∀ O ∈ 𝓝 x,
      ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ N ⊆ O ∧ SimplyConnectedSpace N)
    {x : (A ∩ B : Set X)} {γ : FundamentalGroup (A ∩ B : Set X) x}
    (hγ : ∀ z, ∃ k : ℤ, z = γ ^ k) {u w : List ι} {k k' : ι}
    {cA : ι → FundamentalGroup A ⟨(x : X), x.2.1⟩} {cB : ι → FundamentalGroup B ⟨(x : X), x.2.2⟩}
    (hcA : IsHoleSystem cA (u ++ [k])) (hcB : IsHoleSystem cB (k' :: w))
    (hk : cA k = FundamentalGroup.map (setInclusion inter_subset_left) x γ)
    (hk' : cB k' = (FundamentalGroup.map (setInclusion inter_subset_right) x γ)⁻¹)
    (hd : ∀ i ∈ u, i ∉ w) :
    IsHoleSystem (fun i => if i ∈ u then
        FundamentalGroup.map (setInclusion (subset_union_left (t := B))) ⟨(x : X), x.2.1⟩ (cA i)
      else FundamentalGroup.map (setInclusion (subset_union_right (s := A))) ⟨(x : X), x.2.2⟩ (cB
        i))
      (u ++ w) := by
  classical
  set U := A ∪ B
  let A' : Set U := Subtype.val ⁻¹' A
  let B' : Set U := Subtype.val ⁻¹' B
  let y : U := ⟨x, Or.inl x.2.1⟩
  have hc : ∀ {C : Set X}, C ⊆ U → IsPathConnected C → IsPathConnected (Subtype.val ⁻¹' C : Set U)
      :=
    fun {C} hC h => by
      rw [IsInducing.subtypeVal.isPathConnected_iff,
        Subtype.image_preimage_coe, inter_eq_right.2 hC]
      exact h
  let fA : C(A', A) := ⟨fun a => ⟨a.1.1, a.2⟩, by fun_prop⟩
  let fB : C(B', B) := ⟨fun a => ⟨a.1.1, a.2⟩, by fun_prop⟩
  let gA : C(A, A') := ⟨fun a => ⟨⟨a.1, Or.inl a.2⟩, a.2⟩, by fun_prop⟩
  let gB : C(B, B') := ⟨fun a => ⟨⟨a.1, Or.inr a.2⟩, a.2⟩, by fun_prop⟩
  let gI : C((A ∩ B : Set X), (A' ∩ B' : Set U)) :=
    ⟨fun a => ⟨⟨a.1, Or.inl a.2.1⟩, a.2⟩, by fun_prop⟩
  let fI : C((A' ∩ B' : Set U), (A ∩ B : Set X)) := ⟨fun a => ⟨a.1.1, a.2⟩, by fun_prop⟩
  have hcyc : ∀ z, ∃ n : ℤ, z = FundamentalGroup.map gI x γ ^ n := fun z => by
    obtain ⟨n, hn⟩ := hγ (FundamentalGroup.map fI (gI x) z)
    refine ⟨n, ?_⟩
    rw [← map_zpow, ← hn]
    induction z using Path.Homotopic.Quotient.ind with | mk p => rfl
  have key := fun {H : Type} [Group H] (ψA : FundamentalGroup A ⟨(x : X), x.2.1⟩ →* H)
      (ψB : FundamentalGroup B ⟨(x : X), x.2.2⟩ →* H) (h : ψA (cA k) = (ψB (cB k'))⁻¹) =>
    exists_hom_of_two_open (X := U) (A := A') (B := B') (hA.preimage continuous_subtype_val)
      (hB.preimage continuous_subtype_val) (fun z => z.2) (hc subset_union_left hAc)
      (hc subset_union_right hBc) (hc (inter_subset_left.trans subset_union_left) hAB)
      (exists_simplyConnected_subtype (hA.union hB) fun z _ => hnice z) (gI x) _ hcyc
      (ψA.comp (FundamentalGroup.map fA (gA ⟨(x : X), x.2.1⟩)))
      (ψB.comp (FundamentalGroup.map fB (gB ⟨(x : X), x.2.2⟩)))
      (by
        rw [hk, hk', map_inv, inv_inv] at h
        induction γ using Path.Homotopic.Quotient.ind with | mk p => exact h)
  set c := fun i => if i ∈ u then
        FundamentalGroup.map (setInclusion (subset_union_left (t := B))) ⟨(x : X), x.2.1⟩ (cA i)
      else FundamentalGroup.map (setInclusion (subset_union_right (s := A))) ⟨(x : X), x.2.2⟩ (cB i)
    with hc'
  have hw : ∀ i ∈ w, c i = FundamentalGroup.map (setInclusion (subset_union_right (s := A)))
      ⟨(x : X), x.2.2⟩ (cB i) := fun i hi => if_neg fun h => hd i h hi
  have hu : ∀ i ∈ u, c i = FundamentalGroup.map (setInclusion (subset_union_left (t := B)))
      ⟨(x : X), x.2.1⟩ (cA i) := fun i hi => if_pos hi
  have hmid : FundamentalGroup.map (setInclusion (subset_union_left (t := B))) ⟨(x : X), x.2.1⟩ (cA
      k) =
      (FundamentalGroup.map (setInclusion (subset_union_right (s := A))) ⟨(x : X), x.2.2⟩ (cB k'))⁻¹
        := by
    rw [hk, hk', map_inv, inv_inv]
    induction γ using Path.Homotopic.Quotient.ind with | mk p => rfl
  obtain ⟨hnA, -, hkA⟩ := List.nodup_append.1 hcA.nodup
  have hnB := List.nodup_cons.1 hcB.nodup
  refine ⟨List.nodup_append.2 ⟨hnA, hnB.2, fun i hi j hj e => hd i hi (e ▸ hj)⟩, ?_, ?_,
    fun a ha => ?_⟩
  · have h1 := congrArg (FundamentalGroup.map (setInclusion (subset_union_left (t := B))) ⟨(x : X),
        x.2.1⟩)
      hcA.prod_eq
    have h2 := congrArg (FundamentalGroup.map (setInclusion (subset_union_right (s := A)))
      ⟨(x : X), x.2.2⟩) hcB.prod_eq
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, map_mul, map_list_prod, List.map_map, map_one] at h1 h2
    rw [List.map_append, List.prod_append, List.map_congr_left hu, List.map_congr_left hw]
    simp only [Function.comp_def] at h1 h2
    rw [eq_inv_of_mul_eq_one_left h1, eq_inv_of_mul_eq_one_right h2, hmid, inv_inv,
      mul_inv_cancel]
  · refine eq_top_iff.2 fun z _ => (key (1 : _ →* Multiplicative ℤ) 1 (by simp)).1 _ (fun z => ?_)
        (fun z => ?_) z
    · have hz := Subgroup.mem_top (FundamentalGroup.map fA (gA ⟨(x : X), x.2.1⟩) z)
      rw [← hcA.closure_eq] at hz
      have hle : Subgroup.closure (cA '' {i | i ∈ u ++ [k]}) ≤
          (Subgroup.closure (c '' {i | i ∈ u ++ w})).comap
            (FundamentalGroup.map (setInclusion (subset_union_left (t := B))) ⟨(x : X), x.2.1⟩) :=
              by
        rw [Subgroup.closure_le]
        rintro _ ⟨i, hi, rfl⟩
        rw [SetLike.mem_coe, Subgroup.mem_comap]
        rcases List.mem_append.1 hi with h | h
        · exact hu i h ▸ Subgroup.subset_closure ⟨i, List.mem_append_left _ h, rfl⟩
        obtain rfl := List.mem_singleton.1 h
        have h1 := congrArg (FundamentalGroup.map (setInclusion (subset_union_left (t := B))) ⟨(x :
            X), x.2.1⟩)
          hcA.prod_eq
        simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
          List.prod_cons, List.prod_nil, mul_one, map_mul, map_list_prod, List.map_map,
          map_one] at h1
        rw [eq_inv_of_mul_eq_one_right h1]
        refine Subgroup.inv_mem _ (list_prod_mem fun g hg => ?_)
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
        exact Subgroup.subset_closure ⟨j, List.mem_append_left _ hj, hu j hj⟩
      have := hle hz
      induction z using Path.Homotopic.Quotient.ind with | mk p => exact this
    · have hz := Subgroup.mem_top (FundamentalGroup.map fB (gB ⟨(x : X), x.2.2⟩) z)
      rw [← hcB.closure_eq] at hz
      have hle : Subgroup.closure (cB '' {i | i ∈ k' :: w}) ≤
          (Subgroup.closure (c '' {i | i ∈ u ++ w})).comap
            (FundamentalGroup.map (setInclusion (subset_union_right (s := A))) ⟨(x : X), x.2.2⟩) :=
              by
        rw [Subgroup.closure_le]
        rintro _ ⟨i, hi, rfl⟩
        rw [SetLike.mem_coe, Subgroup.mem_comap]
        rcases List.mem_cons.1 hi with rfl | h
        · have h2 := congrArg (FundamentalGroup.map (setInclusion (subset_union_right (s := A)))
            ⟨(x : X), x.2.2⟩) hcB.prod_eq
          simp only [List.map_cons, List.prod_cons, map_mul, map_list_prod, List.map_map,
            map_one] at h2
          rw [eq_inv_of_mul_eq_one_left h2]
          refine Subgroup.inv_mem _ (list_prod_mem fun g hg => ?_)
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
          exact Subgroup.subset_closure ⟨j, List.mem_append_right _ hj, hw j hj⟩
        · exact hw i h ▸ Subgroup.subset_closure ⟨i, List.mem_append_right _ h, rfl⟩
      have := hle hz
      induction z using Path.Homotopic.Quotient.ind with | mk p => exact this
  · rw [List.map_append, List.prod_append] at ha
    obtain ⟨ψA, hψA⟩ := hcA.exists_hom (Function.update a k (u.map a).prod⁻¹) (by
      have : ∀ i ∈ u, Function.update a k (u.map a).prod⁻¹ i = a i := fun i hi =>
        Function.update_of_ne (hkA i hi k (List.mem_singleton_self k)) _ _
      simp [List.map_congr_left this])
    obtain ⟨ψB, hψB⟩ := hcB.exists_hom (Function.update a k' (u.map a).prod) (by
      have : ∀ i ∈ w, Function.update a k' (u.map a).prod i = a i := fun i hi =>
        Function.update_of_ne (fun (e : i = k') => hnB.1 (e ▸ hi)) _ _
      simp [List.map_congr_left this, ha])
    obtain ⟨-, ψ, h1, h2⟩ := key ψA ψB (by
      rw [hψA k (by simp), hψB k' (by simp), Function.update_self, Function.update_self])
    refine ⟨ψ, fun i hi => ?_⟩
    rcases List.mem_append.1 hi with h | h
    · rw [hu i h]
      have h3 := h1 (FundamentalGroup.map gA ⟨(x : X), x.2.1⟩ (cA i))
      have h4 := hψA i (List.mem_append_left _ h)
      rw [Function.update_of_ne (hkA i h k (List.mem_singleton_self k))] at h4
      rw [← h4]
      generalize cA i = z at h3 ⊢
      induction z using Path.Homotopic.Quotient.ind with | mk p => exact h3
    · rw [hw i h]
      have h3 := h2 (FundamentalGroup.map gB ⟨(x : X), x.2.2⟩ (cB i))
      have h4 := hψB i (List.mem_cons_of_mem _ h)
      rw [Function.update_of_ne (fun e => hnB.1 (by rwa [← e]))] at h4
      rw [← h4]
      generalize cB i = z at h3 ⊢
      induction z using Path.Homotopic.Quotient.ind with | mk p => exact h3

end Canon
