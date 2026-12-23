import Canon.Other.Proofs.Lemmas.Topology.PathClassCast
import Canon.Other.Proofs.Lemmas.Topology.PathClassModulo
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.GroupTheory.Finiteness
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas
import Mathlib.Topology.Homotopy.Product
import Mathlib.Topology.Subpath

/-!
# Generators of a fundamental group from a covered core and product pieces

Connect every point to the base point, so that paths have classes in the fundamental group. If an
open set is covered by sets that are path connected, with path connected pairwise intersections and
without loops that are essential in the space, one element for each pair of sets generates the
classes of its paths. The set may then be enlarged by disjoint pieces `Z × ℝ` that meet it above a
level, or above a level and below its negative: a path in a piece is pushed up, and all crossings
of a connected piece are alike, so one new element for each piece suffices, whatever the
fundamental groups of the pieces are.

## Main results

* `Canon.exists_basedClass_mem_closure_of_cover`: the generators of a covered set;
* `Canon.exists_basedClass_mem_extend_of_pieces`: the enlargement by pieces;
* `Canon.card_monoidHom_le_of_forall_basedClass_mem`: the bound on homomorphisms.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Canon

open Path.Homotopic.Quotient (mk trans_assoc symm_trans trans_symm refl_trans trans_refl)

variable {X : Type*} [TopologicalSpace X] {x₀ : X}

/-- The reverse of a constant path. -/
theorem quotient_refl_symm (a : X) :
    (Path.Homotopic.Quotient.refl a).symm = Path.Homotopic.Quotient.refl a := by
  rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm]

/-- If all short subpaths have their classes in a subgroup, so has the path. -/
theorem basedClass_mem_of_cover {p : ∀ a, Path x₀ a}
    {N : Subgroup (FundamentalGroup X x₀)ᵐᵒᵖ} {ι : Type*} {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i))
    (h : ∀ i, ∀ a b : X, ∀ α : Path a b, range α ⊆ U i → basedClass p α ∈ N)
    {a b : X} (γ : Path a b) (hγ : range γ ⊆ ⋃ i, U i) : basedClass p γ ∈ N := by
  obtain ⟨t, ht₀, htm, ⟨n, hn⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i => γ ⁻¹' U i) (fun i => (hU i).preimage γ.continuous)
    fun s _ => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hγ (mem_range_self s))
      exact mem_iUnion.2 ⟨i, hi⟩
  have key : ∀ k, basedClass p (γ.subpath 0 (t k)) ∈ N := fun k => by
    induction k with
    | zero =>
      obtain ⟨i, hi⟩ := hsub 0
      refine h i _ _ _ ?_
      rw [Path.range_subpath, ht₀, uIcc_self, image_singleton, singleton_subset_iff]
      exact hi ⟨ht₀.le, ht₀ ▸ htm (Nat.zero_le 1)⟩
    | succ k ih =>
      obtain ⟨i, hi⟩ := hsub k
      rw [← basedClass_congr p ⟨Path.Homotopy.subpathTransSubpath γ 0 (t k) (t (k + 1))⟩,
        basedClass_trans]
      refine mul_mem ih (h i _ _ _ ?_)
      rw [Path.range_subpath, uIcc_of_le (htm (Nat.le_succ k))]
      rintro _ ⟨u, hu, rfl⟩
      exact hi hu
  have hlast := key n
  rw [hn n le_rfl, Path.subpath_zero_one, basedClass_cast] at hlast
  exact hlast

/-- Two paths in `Z × ℝ` with the same projection to `Z` up to homotopy are homotopic. -/
theorem homotopic_of_map_fst {Z : Type*} [TopologicalSpace Z] {a b : Z × ℝ} (α β : Path a b)
    (h : (α.map continuous_fst).Homotopic (β.map continuous_fst)) : α.Homotopic β := by
  have : SimplyConnectedSpace ℝ := inferInstance
  have hl : Path.Homotopic.projLeft (mk α) = Path.Homotopic.projLeft (mk β) :=
    Path.Homotopic.Quotient.eq.2 h
  have hr : Path.Homotopic.projRight (mk α) = Path.Homotopic.projRight (mk β) :=
    Subsingleton.elim _ _
  rw [← Path.Homotopic.Quotient.eq, ← Path.Homotopic.prod_projLeft_projRight (mk α), hl, hr,
    Path.Homotopic.prod_projLeft_projRight]

/-- The projection of a product of paths. -/
theorem map_fst_prod {Z : Type*} [TopologicalSpace Z] {a b : Z} {s t : ℝ} (α : Path a b)
    (β : Path s t) : (α.prod β).map continuous_fst = α := by
  ext; rfl

/-- The projection of a reversed product of paths. -/
theorem map_fst_prod_symm {Z : Type*} [TopologicalSpace Z] {a b : Z} {s t : ℝ} (α : Path a b)
    (β : Path s t) : (α.prod β).symm.map continuous_fst = α.symm := by
  ext; rfl

variable {ι κ : Type*} {R : Set X}

open Classical in
/-- The classes of the paths in a covered open set lie in a subgroup with one generator for each
pair of sets. -/
theorem exists_basedClass_mem_closure_of_cover [PathConnectedSpace X] {C : ι → Set X} {c : ι → X}
    (hR : IsOpen R) (hCo : ∀ i, IsOpen (C i)) (hc : ∀ i, c i ∈ C i)
    (hC : ∀ i, ∀ a ∈ C i, ∀ b ∈ C i, JoinedIn (C i) a b)
    (hCC : ∀ i j, ∀ a ∈ C i ∩ C j, ∀ b ∈ C i ∩ C j, JoinedIn (C i ∩ C j) a b)
    (hCh : ∀ i, ∀ a b : X, ∀ α β : Path a b,
      range α ⊆ C i → range β ⊆ C i → α.Homotopic β)
    (hRC : R ⊆ ⋃ i, C i) :
    ∃ (p : ∀ a, Path x₀ a) (g : ι × ι → FundamentalGroup X x₀),
      ∀ (a b : X) (α : Path a b), range α ⊆ R →
        basedClass p α ∈ (Subgroup.closure (range g)).op := by
  choose w hw using fun a (ha : a ∈ R) => mem_iUnion.1 (hRC ha)
  let q : ∀ i, Path x₀ (c i) := fun i => PathConnectedSpace.somePath x₀ (c i)
  let seg : ∀ (i : ι) (a : X) (_ : a ∈ C i), Path (c i) a := fun i a ha =>
    (hC i _ (hc i) a ha).somePath
  have hseg : ∀ i a ha, range (seg i a ha) ⊆ C i := fun i a ha =>
    range_subset_iff.2 fun t => (hC i _ (hc i) a ha).somePath_mem t
  let pR : ∀ a, a ∈ R → Path x₀ a := fun a ha => (q (w a ha)).trans (seg _ a (hw a ha))
  let p : ∀ a, Path x₀ a := fun a =>
    if ha : a ∈ R then pR a ha else PathConnectedSpace.somePath x₀ a
  have hpR : ∀ a (ha : a ∈ R), p a = pR a ha := fun a ha => dif_pos ha
  let g : ι × ι → FundamentalGroup X x₀ := fun ij =>
    if hne : (C ij.1 ∩ C ij.2).Nonempty then
      FundamentalGroup.fromPath (mk (((q ij.1).trans
        ((seg _ _ hne.choose_spec.1).trans (seg _ _ hne.choose_spec.2).symm)).trans
          (q ij.2).symm))
    else 1
  refine ⟨p, g, ?_⟩
  set N : Subgroup (FundamentalGroup X x₀)ᵐᵒᵖ := (Subgroup.closure (range g)).op
  have hg : ∀ s, MulOpposite.op (g s) ∈ N := fun s =>
    Subgroup.subset_closure (mem_range_self s)
  -- going out to a point of `R` through any of its sets differs by a generator
  let out : ∀ i a (_ : a ∈ C i), (FundamentalGroup X x₀)ᵐᵒᵖ := fun i a ha =>
    MulOpposite.op (FundamentalGroup.fromPath (mk (((q i).trans (seg i a ha)).trans (p a).symm)))
  have hout : ∀ i a ha, a ∈ R → out i a ha ∈ N := by
    intro i a ha haR
    have hne : (C i ∩ C (w a haR)).Nonempty := ⟨a, ha, hw a haR⟩
    convert hg (i, w a haR) using 1
    simp only [out, g, dif_pos hne, hpR a haR, pR]
    congr 2
    have hj := hCC i (w a haR) _ hne.choose_spec a ⟨ha, hw a haR⟩
    have hr : range hj.somePath ⊆ C i ∩ C (w a haR) := range_subset_iff.2 hj.somePath_mem
    have e1 : mk (seg i a ha) = (mk (seg i hne.choose hne.choose_spec.1)).trans
        (mk hj.somePath) := by
      rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
      refine hCh i _ _ _ _ (hseg i a ha) ?_
      rw [Path.trans_range]
      exact union_subset (hseg i _ hne.choose_spec.1) (hr.trans inter_subset_left)
    have e2 : mk (seg (w a haR) a (hw a haR)) =
        (mk (seg (w a haR) hne.choose hne.choose_spec.2)).trans (mk hj.somePath) := by
      rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
      refine hCh _ _ _ _ _ (hseg _ a (hw a haR)) ?_
      rw [Path.trans_range]
      exact union_subset (hseg _ _ hne.choose_spec.2) (hr.trans inter_subset_right)
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, e1, e2]
    simp only [quotient_trans_symm, trans_assoc]
    rw [← trans_assoc (mk hj.somePath)]
    simp
  -- paths in `R`
  have hmemR : ∀ a b : X, ∀ α : Path a b, range α ⊆ R → basedClass p α ∈ N := by
    intro a b α hα
    refine basedClass_mem_of_cover (U := fun i => C i ∩ R) (fun i => (hCo i).inter hR) ?_ α
      fun y hy => ?_
    · intro i a b α hα
      have haC := hα ⟨0, α.source⟩
      have hbC := hα ⟨1, α.target⟩
      have e : basedClass p α = (out i a haC.1)⁻¹ * out i b hbC.1 := by
        rw [eq_inv_mul_iff_mul_eq, basedClass, ← MulOpposite.op_mul, FundamentalGroup.mul_def]
        refine congrArg MulOpposite.op ?_
        have e1 : (mk (seg i a haC.1)).trans (mk α) = mk (seg i b hbC.1) := by
          rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
          refine hCh i _ _ _ _ ?_ (hseg i b hbC.1)
          rw [Path.trans_range]
          exact union_subset (hseg i a haC.1) (hα.trans inter_subset_left)
        simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, ← e1,
          trans_assoc]
        rw [← trans_assoc (Path.Homotopic.Quotient.symm (mk (p a))), symm_trans, refl_trans]
      rw [e]
      exact mul_mem (inv_mem (hout i a haC.1 haC.2)) (hout i b hbC.1 hbC.2)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hRC (hα hy))
      exact mem_iUnion.2 ⟨i, hi, hα hy⟩
  exact hmemR

variable {Z : κ → Type*} [∀ k, TopologicalSpace (Z k)]

open Classical in
/-- The classes of the paths in an open set enlarged by disjoint pieces lie in the subgroup of
those of the set with one more generator for each piece. A piece has only one side in the set or
is path connected. -/
theorem exists_basedClass_mem_extend_of_pieces {p : ∀ a, Path x₀ a}
    {N : Subgroup (FundamentalGroup X x₀)ᵐᵒᵖ} (hR : IsOpen R)
    (hN : ∀ (a b : X) (α : Path a b), range α ⊆ R → basedClass p α ∈ N)
    {h : ∀ k, Z k × ℝ → X} (hh : ∀ k, IsOpenEmbedding (h k))
    (hdisj : Pairwise fun k k' => Disjoint (range (h k)) (range (h k')))
    {l : κ → ℝ} (hl : ∀ k, 0 ≤ l k ∧ l k < 2)
    (hside : ∀ k, (∀ q, h k q ∈ R ↔ l k < q.2) ∨
      PathConnectedSpace (Z k) ∧ ∀ q, h k q ∈ R ↔ l k < |q.2|) :
    ∃ (p' : ∀ a, Path x₀ a) (g : κ → FundamentalGroup X x₀),
      ∀ (a b : X) (α : Path a b), range α ⊆ R ∪ ⋃ k, range (h k) →
        basedClass p' α ∈ N ⊔ (Subgroup.closure (range g)).op := by
  have htop : ∀ k z, h k (z, 2) ∈ R := fun k z => by
    rcases hside k with e | ⟨-, e⟩ <;> rw [e] <;> simp [(hl k).2]
  let vert : ∀ k (z : Z k) (s t : ℝ), Path (h k (z, s)) (h k (z, t)) := fun k z s t =>
    ((Path.refl z).prod (Path.segment s t)).map (hh k).continuous
  let p' : ∀ a, Path x₀ a := fun a =>
    if ha : a ∈ R then p a else if hk : ∃ k, a ∈ range (h k) then
      ((p (h hk.choose (hk.choose_spec.choose.1, 2))).trans
        (vert _ hk.choose_spec.choose.1 2 hk.choose_spec.choose.2)).cast rfl
          hk.choose_spec.choose_spec.symm
    else p a
  have hp' : ∀ a, a ∈ R → p' a = p a := fun a ha => dif_pos ha
  let g : κ → FundamentalGroup X x₀ := fun k => if hz : Nonempty (Z k) then
    (basedClass p' (vert k hz.some 2 (-2))).unop else 1
  refine ⟨p', g, ?_⟩
  set N' := N ⊔ (Subgroup.closure (range g)).op
  have hg : ∀ k, MulOpposite.op (g k) ∈ N' := fun k =>
    Subgroup.mem_sup_right (Subgroup.subset_closure (mem_range_self k))
  have hmemR : ∀ a b : X, ∀ α : Path a b, range α ⊆ R → basedClass p' α ∈ N' := by
    intro a b α hα
    rw [show basedClass p' α = basedClass p α by
      rw [basedClass, basedClass, hp' a (hα ⟨0, α.source⟩), hp' b (hα ⟨1, α.target⟩)]]
    exact Subgroup.mem_sup_left (hN a b α hα)
  -- vertical paths in the pieces
  have hrange : ∀ k z s t, range (vert k z s t) ⊆ (fun u => h k (z, u)) '' uIcc s t := by
    rintro k z s t _ ⟨u, rfl⟩
    refine ⟨Path.segment s t u, ?_, rfl⟩
    rw [← segment_eq_uIcc, ← Path.range_segment]
    exact mem_range_self u
  have hcompose : ∀ k z r s t, (mk (vert k z r s)).trans (mk (vert k z s t)) =
      mk (vert k z r t) := fun k z r s t => by
    rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
    simp only [vert, ← Path.map_trans]
    refine (homotopic_of_map_fst _ _ ?_).map ⟨h k, (hh k).continuous⟩
    refine ⟨(Path.Homotopy.transRefl (Path.refl z)).symm.cast ?_ ?_⟩ <;>
      ext u <;> simp [Path.trans_apply]
  have habove : ∀ k (z : Z k) (u : ℝ), l k < u → h k (z, u) ∈ R := fun k z u hu => by
    rcases hside k with e | ⟨-, e⟩ <;> rw [e]
    exacts [hu, hu.trans_le (le_abs_self u)]
  have hvert : ∀ k z t, basedClass p' (vert k z 2 t) ∈ N' := by
    intro k z t
    by_cases ht : h k (z, t) ∈ R
    · by_cases h1 : l k < t
      · refine hmemR _ _ _ ((hrange k z 2 t).trans (image_subset_iff.2 fun u hu => ?_))
        exact habove k z u (lt_of_lt_of_le (lt_min (hl k).2 h1) hu.1)
      · obtain ⟨hz, e⟩ := (hside k).resolve_left fun e => h1 ((e (z, t)).1 ht)
        have h2 : t < -l k := by
          rcases lt_abs.1 ((e (z, t)).1 ht) with h' | h'
          · exact absurd h' h1
          · exact lt_neg.1 h'
        have hbelow : ∀ (y : Z k) (u : ℝ), u < -l k → h k (y, u) ∈ R := fun y u hu =>
          (e (y, u)).2 ((lt_neg.2 hu).trans_le (neg_le_abs u))
        have hlow : -2 < -l k := neg_lt_neg (hl k).2
        rw [← basedClass_congr p' (Path.Homotopic.Quotient.eq.1
          ((Path.Homotopic.Quotient.mk_trans _ _).trans (hcompose k z 2 (-2) t))),
          basedClass_trans]
        refine mul_mem ?_ (hmemR _ _ _ ((hrange k z _ t).trans (image_subset_iff.2 fun u hu =>
          hbelow z u (lt_of_le_of_lt hu.2 (max_lt hlow h2)))))
        have hne : Nonempty (Z k) := hz.nonempty
        obtain ⟨γ⟩ := hz.joined z hne.some
        let lev : ∀ s : ℝ, Path (h k (z, s)) (h k (hne.some, s)) := fun s =>
          (γ.prod (Path.refl s)).map (hh k).continuous
        have hsq : basedClass p' (vert k z 2 (-2)) = basedClass p' (lev 2) *
            basedClass p' (vert k hne.some 2 (-2)) * (basedClass p' (lev (-2)))⁻¹ := by
          rw [← basedClass_symm, ← basedClass_trans, ← basedClass_trans]
          refine basedClass_congr p' ?_
          simp only [vert, lev, ← Path.map_trans, Path.map_symm]
          refine (homotopic_of_map_fst _ _ ?_).map ⟨h k, (hh k).continuous⟩
          rw [← Path.Homotopic.Quotient.eq]
          simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans]
          simp only [map_fst_prod, map_fst_prod_symm, Path.Homotopic.Quotient.mk_symm,
            Path.Homotopic.Quotient.mk_refl]
          simp
        rw [hsq]
        refine mul_mem (mul_mem (hmemR _ _ _ ?_) (by simpa [g, dif_pos hne] using hg k))
          (inv_mem (hmemR _ _ _ ?_)) <;> rintro _ ⟨u, rfl⟩
        exacts [habove k (γ u) 2 (hl k).2, hbelow (γ u) (-2) hlow]
    · -- outside `R` the vertical path is the chosen one
      have hk : ∃ k', h k (z, t) ∈ range (h k') := ⟨k, (z, t), rfl⟩
      have hkk : hk.choose = k := by
        by_contra hne
        exact Set.disjoint_left.1 (hdisj hne) hk.choose_spec ⟨(z, t), rfl⟩
      have key : ∀ k' (_ : k' = k) (u : Z k' × ℝ) (e : h k' u = h k (z, t)),
          mk (((p (h k' (u.1, 2))).trans (vert k' u.1 2 u.2)).cast rfl e.symm) =
            (mk (p (h k (z, 2)))).trans (mk (vert k z 2 t)) := by
        rintro k' rfl u e
        obtain rfl := (hh k').injective e
        rw [← Path.Homotopic.Quotient.mk_trans]
        rfl
      suffices basedClass p' (vert k z 2 t) = 1 by rw [this]; exact one_mem _
      have ep : mk (p' (h k (z, t))) = (mk (p (h k (z, 2)))).trans (mk (vert k z 2 t)) := by
        have : p' (h k (z, t)) = _ := (dif_neg ht).trans (dif_pos hk)
        rw [this]
        exact key _ hkk _ hk.choose_spec.choose_spec
      simp only [basedClass, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        ep, hp' _ (htop k z), trans_symm]
      rfl
  -- every path
  intro a b α hαU
  refine basedClass_mem_of_cover (U := fun o : Option κ => o.elim R fun k => range (h k))
    (by rintro (_ | k); exacts [hR, (hh k).isOpen_range]) ?_ α fun y hy => ?_
  · rintro (_ | k) a b α hα
    · exact hmemR a b α hα
    obtain ⟨⟨z, s⟩, rfl⟩ := hα ⟨0, α.source⟩
    obtain ⟨⟨z', t⟩, rfl⟩ := hα ⟨1, α.target⟩
    let f := (hh k).isEmbedding.toHomeomorph
    let β : Path (z, s) (z', t) :=
      { toFun := fun u => f.symm ⟨α u, hα (mem_range_self u)⟩
        continuous_toFun := f.symm.continuous.comp (α.continuous.subtype_mk _)
        source' := f.injective (Subtype.ext (by simp [f]))
        target' := f.injective (Subtype.ext (by simp [f])) }
    have hβ : β.map (hh k).continuous = α := Path.ext (funext fun u =>
      congrArg Subtype.val (f.apply_symm_apply ⟨α u, hα (mem_range_self u)⟩))
    let lev : Path (h k (z, 2)) (h k (z', 2)) :=
      ((β.map continuous_fst).prod (Path.refl 2)).map (hh k).continuous
    have hsq : basedClass p' α = (basedClass p' (vert k z 2 s))⁻¹ * basedClass p' lev *
        basedClass p' (vert k z' 2 t) := by
      rw [← basedClass_symm, ← basedClass_trans, ← basedClass_trans, ← hβ]
      refine basedClass_congr p' ?_
      simp only [vert, lev, ← Path.map_trans, Path.map_symm]
      refine (homotopic_of_map_fst _ _ ?_).map ⟨h k, (hh k).continuous⟩
      rw [← Path.Homotopic.Quotient.eq]
      simp only [Path.map_trans, Path.Homotopic.Quotient.mk_trans]
      simp only [map_fst_prod, map_fst_prod_symm, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.mk_refl, quotient_refl_symm]
      simp
    rw [hsq]
    refine mul_mem (mul_mem (inv_mem (hvert k z s)) (hmemR _ _ _ ?_)) (hvert k z' t)
    rintro _ ⟨u, rfl⟩
    exact habove k (β u).1 2 (hl k).2
  · rcases hαU hy with hy | hy
    · exact mem_iUnion.2 ⟨none, hy⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨some k, hk⟩

/-- A finite group receives at most a power of its order many homomorphisms from the fundamental
group, when the classes of all paths lie in a subgroup with finitely many generators. -/
theorem card_monoidHom_le_of_forall_basedClass_mem {p : ∀ a, Path x₀ a} [Finite ι]
    {g : ι → FundamentalGroup X x₀}
    (hg : ∀ (a b : X) (α : Path a b), basedClass p α ∈ (Subgroup.closure (range g)).op)
    (Γ : Type*) [Group Γ] [Finite Γ] :
    Finite (FundamentalGroup X x₀ →* Γ) ∧
      Nat.card (FundamentalGroup X x₀ →* Γ) ≤ Nat.card Γ ^ Nat.card ι := by
  have htop : Subgroup.closure (range g) = ⊤ := by
    rw [← Subgroup.op_eq_top, eq_top_iff]
    intro x _
    let P := MulOpposite.op (FundamentalGroup.fromPath (mk (p x₀)))
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective
      (FundamentalGroup.toPath (P⁻¹ * x * P).unop)
    have hloop : MulOpposite.op (FundamentalGroup.fromPath (mk γ)) = P⁻¹ * x * P := by
      rw [hγ]; rfl
    have hmem := hg x₀ x₀ γ
    rw [basedClass_loop, hloop] at hmem
    simpa [P, mul_assoc] using hmem
  have hinj : Function.Injective fun (f : FundamentalGroup X x₀ →* Γ) s => f (g s) :=
    fun f f' e => MonoidHom.eq_of_eqOn_dense htop (by rintro _ ⟨s, rfl⟩; exact congrFun e s)
  have := Fintype.ofFinite ι
  exact ⟨Finite.of_injective _ hinj,
    (Nat.card_le_card_of_injective _ hinj).trans_eq Nat.card_fun⟩

end Canon
