/-
The developed 2–3 move of a substitution.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Adjacent
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Match
import Canon.ThreeDIndex.Invariance.Proofs.Filling.Quotient

/-!
# Developed moves of substitutions

A development modelled on a system, with positive numberings at its solid nodes, gives after the
2–3 move of a valid substitution one modelled on the new system, again positive: with
`∑ μ p = ∑ γ c` for the apexes and the triangle, the new tetrahedron without a point `x` of the
triangle is positive when `γ x > 0`.  If both triangulations are 1-efficient they are linked.

## Main results

* `SpineCalculus.CellFlips.Substitution.IsValid.exists_developed_bipyramid`
* `SpineCalculus.CellFlips.Substitution.IsValid.exists_development`
-/

noncomputable section

open Equiv Function TuraevViro TuraevViro.GluedTetrahedra Hyperbolic Hyperbolic.SiteCells
open SpineCalculus.Filling
open scoped Manifold Classical

namespace SpineCalculus.CellFlips

variable {ι G : Type*} [DecidableEq ι] [Group G] [MulAction G ι] {S : Sites ι}

omit [DecidableEq ι] in
/-- The group keeps positive quadruples positive. -/
theorem coneDet_smul_pos (ρ : S.Action G) (hdet : ∀ g : G, 0 < LinearMap.det (ρ.rep g))
    {v : Fin 4 → ι} (g : G) (hv : 0 < coneDet (S.site ∘ v)) :
    0 < coneDet (S.site ∘ fun a => g • v a) := by
  rw [show (S.site ∘ fun a => g • v a) = ρ.rep g ∘ (S.site ∘ v) from
    funext fun a => (ρ.rep_site g (v a)).symm, coneDet_map]
  exact mul_pos (hdet g) hv

omit [DecidableEq ι] in
/-- Two positive orders of four sites differ evenly. -/
theorem sign_eq_one_of_coneDet_pos {v : Fin 4 → ι} (σ : Perm (Fin 4))
    (h : 0 < coneDet (S.site ∘ v)) (h' : 0 < coneDet (S.site ∘ (v ∘ σ))) : Perm.sign σ = 1 := by
  obtain hs | hs := Int.units_eq_one_or (Perm.sign σ)
  · exact hs
  · rw [← comp_assoc, coneDet_comp, hs] at h'
    simp at h'
    exact absurd h (not_lt.2 h'.le)

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

omit [DecidableEq ι] in
/-- **The orientation of a new tetrahedron.** -/
theorem coneDet_newVertex_pos {B : Bipyramid T} {D : Development T G ι} (hB : B.IsGauged D)
    {μ : Fin 2 → ℝ} {γ : ι → ℝ} (hμ : ∀ j, 0 < μ j)
    (hrel : μ 0 • S.site (B.point D 0) + μ 1 • S.site (B.point D 4) =
      ∑ l : Fin 3, γ (B.point D (missedNew l)) • S.site (B.point D (missedNew l)))
    {k : Fin 3} (hγ : 0 < γ (B.point D (missedNew k)))
    (hold : 0 < coneDet (S.site ∘ D.vertex (B.tet 0))) :
    0 < coneDet (S.site ∘ B.newVertex D (.inr k)) := by
  set v := D.vertex (B.tet 0) with hv
  set a := B.vertex 0 (missedNew k) with ha
  have hk : B.label 0 a = missedNew k := B.label_vertex (missedOld_ne_missedNew 0 k).symm
  obtain ⟨e1, e2⟩ := B.sideTet_tet hk
  have hup : B.newVertex D (.inr k) ∘ B.outerPerm 0 k = update v a (B.point D 4) := by
    funext u
    rcases eq_or_ne u a with rfl | hu
    · rw [update_self]
      show B.point D (Bipyramid.newName k (B.outerPerm 0 k a)) = _
      refine congrArg _ ?_
      simp only [Bipyramid.newName, Bipyramid.outerPerm, Perm.mul_apply, Perm.inv_def,
        Equiv.apply_symm_apply, succAbove_apexExchange]
      rw [show (missedOld 0).succAbove (B.order 0 a) = missedNew k from hk, Equiv.swap_apply_right]
      rfl
    · rw [update_of_ne hu]
      have := Bipyramid.newVertex_sideTet (x := (B.tet 0, a)) hB (fun j hj => by
        obtain rfl : (0 : Fin 2) = j := B.tet_injective hj
        rw [hk]
        exact missedNew_not_isPole k) hu
      rwa [e1, e2] at this
  have hsign : Perm.sign (B.outerPerm 0 k) = 1 := e2 ▸ B.sign_sideMap _
  have hdet : coneDet (S.site ∘ B.newVertex D (.inr k)) =
      sideForm S v a (S.site (B.point D 4)) := by
    rw [sideForm_apply, ← comp_update, ← hup, ← comp_assoc, coneDet_comp, hsign]
    simp
  have hvert : ∀ i : Fin 5, i ≠ 4 → B.point D i = v (B.vertex 0 i) := fun i hi => if_neg hi
  have hform : ∀ i : Fin 5, i ≠ 4 → sideForm S v a (S.site (B.point D i)) =
      if i = missedNew k then coneDet (S.site ∘ v) else 0 := fun i hi => by
    rw [hvert i hi, sideForm_site]
    refine if_congr ⟨fun e => ?_, fun e => by rw [e]⟩ rfl rfl
    have := congrArg (B.label 0) e
    rwa [B.label_vertex hi, hk] at this
  have h4 : ∀ l : Fin 3, missedNew l ≠ 4 := fun l => (missedOld_ne_missedNew 0 l).symm
  have key := congrArg (sideForm S v a) hrel
  rw [map_add, map_smul, map_smul, map_sum, hform 0 (by decide),
    if_neg (show (0 : Fin 5) ≠ missedNew k from missedOld_ne_missedNew 1 k),
    Finset.sum_eq_single k (fun l _ hl => by
      rw [map_smul, hform _ (h4 l), if_neg (missedNew_injective.ne hl), smul_zero])
      (fun h => absurd (Finset.mem_univ k) h),
    map_smul, hform _ (h4 k), if_pos rfl, smul_zero, zero_add, smul_eq_mul, smul_eq_mul] at key
  rw [hdet]
  exact (mul_pos_iff_of_pos_left (hμ 1)).1 (key ▸ mul_pos hγ hold)

variable {D : Development T G ι} {node : T.Tet → Node ι} {ok ok' : Node ι → Prop}
  {vs vs' : Node ι → Finset ι} {R R' : Node ι → Node ι → Finset ι → Prop} {σ : Substitution ι}

/-- **The bipyramid of a substitution**: after a change of base lifts the two nodes are those of a
bipyramid, and the development after its 2–3 move is modelled on the new system, again positive. -/
theorem Substitution.IsValid.exists_developed_bipyramid (ρ : S.Action G)
    (hdet : ∀ g : G, 0 < LinearMap.det (ρ.rep g)) (hσ : σ.IsValid G ok vs R ok' vs' R')
    (hR : IsNodeSystem G ok vs R) (hD : IsNodeModel D node ok vs R) (hor : T.IsOrientedIdeal)
    (hold : ∀ j, ok (σ.old j)) (hvs : ∀ j, vs (σ.old j) = insert (σ.pole j) σ.base)
    (hc : σ.base.card = 3) (hp : σ.pole 0 ≠ σ.pole 1) (hpc : ∀ j, σ.pole j ∉ σ.base)
    (hmate : R (σ.old 0) (σ.old 1) σ.base) (hne : ∀ g : G, moveNode g (σ.old 0) ≠ σ.old 1)
    (Pos Pos' : Node ι → Prop) (hPos : ∀ (g : G) u, Pos (moveNode g u) → Pos u)
    (hpos : ∀ t, Pos (node t) → 0 < coneDet (S.site ∘ D.vertex t))
    (hkeep : ∀ u, ok u → σ.Kept G u → Pos' (σ.keep u) → Pos u) (hold' : Pos (σ.old 0))
    {μ : Fin 2 → ℝ} {γ : ι → ℝ} (hμ : ∀ j, 0 < μ j)
    (hrel : ∑ j, μ j • S.site (σ.pole j) = ∑ x ∈ σ.base, γ x • S.site x)
    (hγ : ∀ x ∈ σ.base,
      Pos' (σ.new ((insert (σ.pole 0) (insert (σ.pole 1) σ.base)).erase x)) → 0 < γ x) :
    ∃ (k : T.Tet → G) (B : Bipyramid T) (hB : B.IsGauged (D.gauge k)),
      IsNodeModel (D.gauge k) (fun t => moveNode (k t) (node t)) ok vs R ∧
      (∀ j, moveNode (k (B.tet j)) (node (B.tet j)) = σ.old j) ∧
      Injective (B.point (D.gauge k)) ∧
      σ.pole = ![B.point (D.gauge k) 0, B.point (D.gauge k) 4] ∧
      σ.base = {B.point (D.gauge k) 1, B.point (D.gauge k) 2, B.point (D.gauge k) 3} ∧
      IsNodeModel (B.development hB hor.1)
        (σ.subNode B (D.gauge k) fun t => moveNode (k t) (node t)) ok' vs' R' ∧
      ∀ t, Pos' (σ.subNode B (D.gauge k) (fun t => moveNode (k t) (node t)) t) →
        0 < coneDet (S.site ∘ (B.development hB hor.1).vertex t) := by
  obtain ⟨k, B, hM', hB, hnode, hinj, hpole, hbase⟩ :=
    hD.exists_gauged_bipyramid hR hor hold hvs hc hp hpc hmate hne
  refine ⟨k, B, hB, hM', hnode, hinj, hpole, hbase,
    hσ.isNodeModel_development hinj hpole hbase hM' hnode hR hB hor.1, ?_⟩
  rintro (⟨t, ht⟩ | i) hpt
  · exact coneDet_smul_pos ρ hdet (k t) (hpos t (hPos (k t) _
      (hkeep _ (hM'.ok_node t) (kept_node hM' hnode ht) hpt)))
  · have h0 : 0 < coneDet (S.site ∘ (D.gauge k).vertex (B.tet 0)) :=
      coneDet_smul_pos ρ hdet _ (hpos _ (hPos _ _ (hnode 0 ▸ hold')))
    have himg : σ.base = (Finset.univ : Finset (Fin 3)).image
        fun l => B.point (D.gauge k) (missedNew l) := by
      rw [hbase, show (fun l => B.point (D.gauge k) (missedNew l)) =
        B.point (D.gauge k) ∘ missedNew from rfl, ← Finset.image_image,
        show (Finset.univ : Finset (Fin 3)).image missedNew = {1, 2, 3} by decide]
      simp [Finset.image_insert]
    have hall : insert (σ.pole 0) (insert (σ.pole 1) σ.base) =
        Finset.univ.image (B.point (D.gauge k)) := by
      rw [hpole, hbase]
      ext x
      simp [Fin.exists_fin_succ, eq_comm]
      tauto
    refine coneDet_newVertex_pos hB hμ ?_ (hγ _
      (himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)) ?_) h0
    · rw [Fin.sum_univ_two, hpole, himg,
        Finset.sum_image fun l _ l' _ e => missedNew_injective (hinj e)] at hrel
      simpa using hrel
    · rw [hall, ← image_newName hinj]
      exact hpt

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {r : ℕ} {A : Type*}
  [AddCommGroup A] [IsAddTorsionFree A]

/-- **The 2–3 move of a substitution.** -/
theorem Substitution.IsValid.exists_development (ρ : S.Action G)
    (hdet : ∀ g : G, 0 < LinearMap.det (ρ.rep g)) (hσ : σ.IsValid G ok vs R ok' vs' R')
    (hR : IsNodeSystem G ok vs R) (hD : IsNodeModel D node ok vs R) (hor : T.IsOrientedIdeal)
    (hold : ∀ j, ok (σ.old j)) (hvs : ∀ j, vs (σ.old j) = insert (σ.pole j) σ.base)
    (hc : σ.base.card = 3) (hp : σ.pole 0 ≠ σ.pole 1) (hpc : ∀ j, σ.pole j ∉ σ.base)
    (hmate : R (σ.old 0) (σ.old 1) σ.base) (hne : ∀ g : G, moveNode g (σ.old 0) ≠ σ.old 1)
    (Pos Pos' : Node ι → Prop) (hPos : ∀ (g : G) u, Pos (moveNode g u) → Pos u)
    (hpos : ∀ t, Pos (node t) → 0 < coneDet (S.site ∘ D.vertex t))
    (hkeep : ∀ u, ok u → σ.Kept G u → Pos' (σ.keep u) → Pos u) (hold' : Pos (σ.old 0))
    {μ : Fin 2 → ℝ} {γ : ι → ℝ} (hμ : ∀ j, 0 < μ j)
    (hrel : ∑ j, μ j • S.site (σ.pole j) = ∑ x ∈ σ.base, γ x • S.site x)
    (hγ : ∀ x ∈ σ.base,
      Pos' (σ.new ((insert (σ.pole 0) (insert (σ.pole 1) σ.base)).erase x)) → 0 < γ x) :
    ∃ (T₁ : GluedTetrahedra M) (D₁ : Development T₁ G ι) (node₁ : T₁.Tet → Node ι),
      T₁.IsOrientedIdeal ∧ IsNodeModel D₁ node₁ ok' vs' R' ∧
      (∀ t, Pos' (node₁ t) → 0 < coneDet (S.site ∘ D₁.vertex t)) ∧
      ∀ ξ : Shift G ι A, Nonempty (Manifold3.BoundaryTori M r) →
        (∀ (g : G) (p q : ι), p ≠ q → g • p = p → g • q = q → g = 1) →
        T.IsOneEfficient → T₁.IsOneEfficient → D.IsFaithful ξ →
          IsIndexLinked ξ D D₁ ∧ D₁.IsFaithful ξ := by
  obtain ⟨k, B, hB, hM', -, -, -, -, hmodel, hpos'⟩ :=
    hσ.exists_developed_bipyramid ρ hdet hR hD hor hold hvs hc hp hpc hmate hne Pos Pos' hPos hpos
      hkeep hold' hμ hrel hγ
  refine ⟨B.subdivide hor.1, B.development hB hor.1,
    σ.subNode B (D.gauge k) (fun t => moveNode (k t) (node t)),
    B.isOrientedIdeal_subdivide hor, hmodel, hpos', fun ξ hM hfree hE hE₁ hf => ?_⟩
  have hT := hor.isTorusCusped hM
  have hT₁ := (B.isOrientedIdeal_subdivide hor).isTorusCusped hM
  have hlink := MoveTransport.isIndexLinked_twoThree hM hfree hT hT₁ hE hE₁ hM'.injective
    hmodel.injective (Bipyramid.agreesTwoThree_development hB hor.1) (hf.gauge k)
  exact ⟨hlink.of_gauge, MoveTransport.isFaithful_of_range hM hfree hT hT₁ hmodel.injective
    (hf.gauge k) hlink.2.1.symm⟩

end SpineCalculus.CellFlips

end
