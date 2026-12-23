import Canon.Lemmas.Published5.StringNet.JoinLegs
import Canon.Lemmas.Published5.StringNet.Near
import Canon.Lemmas.Published5.StringNet.OneStrand
import Canon.Lemmas.Published5.StringNet.Squeeze
import Canon.Published5.StringNet.Join

/-!
# Tests for composites of coloured graphs

* A vertical strand on the cylinder can be composed with one that starts where it ends if and only
  if both have the same colour (`meetAtLegs_iff`), but not in the other order
  (`not_meetAtLegs_swap`), and no graph can be composed with itself (`not_meetAtLegs_self`).
* The composite of the two strands is one strand from the start of the first to the end of the
  second (`join_agreeOutside_strand`).
* The composite is the first graph off the second one and the second graph off the first one, and
  has no vertices where they meet. No other graph has these properties (`join_agreeOutside_iff`).
-/

namespace Published5.StringNet.JoinSanity

universe s v u

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets
open scoped Manifold

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' : Set S} {G₁ G₂ : ColouredGraph C σ U}

/-- **The composite is determined by its parts**: it is the only graph, up to the description of a
graph, that coincides with each of the two graphs off the other one and has no vertices at their
common points. -/
theorem join_agreeOutside_iff (h : MeetAtLegs G₁ G₂) (H : ColouredGraph C σ U') :
    h.join.AgreeOutside H.toGraphData ∅ ↔ H.AgreeOutside G₁.toGraphData G₂.support ∧
      H.AgreeOutside G₂.toGraphData G₁.support ∧
        ∀ v, H.vertex v ∈ G₁.support → H.vertex v ∉ G₂.support := by
  have := σ.t2Space
  constructor
  · intro ha
    refine ⟨AgreeOutside.trans (agreeOutside_mono (empty_subset _) ⟨ha.2, ha.1⟩)
      h.join_agreeOutside_left, AgreeOutside.trans (agreeOutside_mono (empty_subset _) ⟨ha.2, ha.1⟩)
        h.join_agreeOutside_right, fun v => ?_⟩
    obtain ⟨w, hw, -⟩ := ha.2.2 v (notMem_empty _)
    exact hw ▸ h.vertex_join_notMem w
  · rintro ⟨h₁, h₂, hv⟩
    refine agreeOutside_of_near h.join H h.finite ?_ ?_ fun x hx => ?_
    · rintro _ hx ⟨v, rfl⟩
      exact h.vertex_join_notMem v hx.1 hx.2
    · rintro _ hx ⟨v, rfl⟩
      exact hv v hx.1 hx.2
    · by_cases hx₂ : x ∈ G₂.support
      · have hx₁ : x ∉ G₁.support := fun hx₁ => hx ⟨hx₁, hx₂⟩
        exact (AgreeNear.of_agreeOutside (isClosed_support G₁) h.join_agreeOutside_right hx₁).trans
          (AgreeNear.of_agreeOutside (isClosed_support G₁) h₂ hx₁).symm
      · exact (AgreeNear.of_agreeOutside (isClosed_support G₂) h.join_agreeOutside_left hx₂).trans
          (AgreeNear.of_agreeOutside (isClosed_support G₂) h₁ hx₂).symm

/-- A graph with an edge cannot be composed with itself. -/
theorem not_meetAtLegs_self (e : Fin G₁.numEdges) : ¬ MeetAtLegs G₁ G₁ := fun h => by
  have hI : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hx := edge_mem_support G₁.toGraphData e (Ioo_subset_Icc_self hI)
  obtain ⟨e₁, -, he, -⟩ := h _ hx hx
  exact (G₁.edge_mem e _ hI).2 ⟨_, (G₁.edge_one e₁).symm.trans he⟩

end General

section Strands

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {a b c : ℝ} {X Y : C} {S T R : ColouredGraph C orientation (univ : Set Cylinder)}

variable (hba : b < a) (hcb : c < b) (hS : S.toGraphData = strands [vertical a b (0, X)])
  (hT : T.toGraphData = strands [vertical b c (0, Y)])
include hba hcb hS hT

/-- **A strand can be composed with one that starts where it ends** if and only if they have the
same colour. -/
theorem meetAtLegs_iff : MeetAtLegs S T ↔ X = Y := by
  constructor
  · intro h
    obtain ⟨e₁, e₂, -, -, -, -, hc⟩ := h ((0 : AddCircle (1 : ℝ)), b)
      ((mem_support_strand hba hS).2 ⟨rfl, le_rfl, hba.le⟩)
      ((mem_support_strand hcb hT).2 ⟨rfl, hcb.le, le_rfl⟩)
    rwa [(edge_strand hS e₁).1, (edge_strand hT e₂).1] at hc
  · rintro rfl x h₁ h₂
    obtain ⟨h0, h1, -⟩ := (mem_support_strand hba hS).1 h₁
    obtain rfl : x = proj ⟨0, b⟩ :=
      Prod.ext h0 (le_antisymm ((mem_support_strand hcb hT).1 h₂).2.2 h1)
    have hS' : (strands [vertical a b (0, X)]).OccursOutside S.toGraphData ∅ :=
      hS ▸ (agreeOutside_self S ∅).1
    have hT' : (strands [vertical b c (0, X)]).OccursOutside T.toGraphData ∅ :=
      hT ▸ (agreeOutside_self T ∅).1
    obtain ⟨e₁, c₁, a₁, -⟩ :=
      exists_end_of_strands S hS' (List.mem_singleton_self _) false (notMem_empty _)
    obtain ⟨e₂, c₂, a₂, -⟩ :=
      exists_end_of_strands T hT' (List.mem_singleton_self _) true (notMem_empty _)
    refine ⟨e₁, e₂, ((edge_strand hS e₁).2 1).trans ?_, ((edge_strand hT e₂).2 0).trans ?_, a₁, a₂,
      c₁.trans c₂.symm⟩ <;> simp

/-- The strands cannot be composed in the other order. -/
theorem not_meetAtLegs_swap : ¬ MeetAtLegs T S := fun h => by
  obtain ⟨e, -, he, -⟩ := h ((0 : AddCircle (1 : ℝ)), b)
    ((mem_support_strand hcb hT).2 ⟨rfl, hcb.le, le_rfl⟩)
    ((mem_support_strand hba hS).2 ⟨rfl, le_rfl, hba.le⟩)
  have := congrArg Prod.snd (((edge_strand hT e).2 1).symm.trans he)
  change b + 1 * (c - b) = b at this
  linarith

/-- **The composite of the two strands is one strand**, without a vertex where they meet. -/
theorem join_agreeOutside_strand (h : MeetAtLegs S T)
    (hR : R.toGraphData = strands [vertical a c (0, X)]) :
    h.join.AgreeOutside R.toGraphData ∅ := by
  obtain rfl := (meetAtLegs_iff hba hcb hS hT).1 h
  have hca := hcb.trans hba
  have key : ∀ {G : ColouredGraph C orientation (univ : Set Cylinder)} {K K' : Set Cylinder},
      IsClosed K → R.AgreeOutside G.toGraphData K → (∀ x ∈ K, x ∈ G.support → x ∈ K') →
        (∀ x ∈ K, x ∈ R.support → x ∈ K') → R.AgreeOutside G.toGraphData K' :=
    fun {G K K'} hK ha h h' => agreeOutside_mono (fun x hx => hx.2.elim (h' x hx.1) (h x hx.1))
      (agreeOutside_inter R G hK ((isClosed_support R).union (isClosed_support G)) ha
        (agreeOutside_of_support_subset subset_union_left subset_union_right))
  have hf : ∀ {a b : ℝ} (h : b < a),
      vertical a b ((0 : ℝ), X) = fallingStrand (straightFall h) (0, X) :=
    fun h => (fallingStrand_straightFall h _).symm
  refine (join_agreeOutside_iff h R).2 ⟨key (K := {x | x.2 ≤ b})
    (isClosed_le continuous_snd continuous_const) ?_ (fun x hx hxS => ?_) fun x hx hxR => ?_,
      key (K := {x | b ≤ x.2}) (isClosed_le continuous_const continuous_snd) ?_
        (fun x hx hxT => ?_) fun x hx hxR => ?_, fun v h₁ h₂ => ?_⟩
  · rw [hR, hS, hf hca, hf hba]
    constructor <;> refine fallingStrand_occursOutside_top (P := [(0, X)]) (Q := []) (Q' := [])
      (ζ := straightFall hcb) (ζ' := straightFall hcb) ?_ ?_ ?_ ?_
    all_goals simp [straightFall_zero, straightFall_one, hcb.le]
  · obtain ⟨h0, h1, -⟩ := (mem_support_strand hba hS).1 hxS
    exact (mem_support_strand hcb hT).2 ⟨h0, hcb.le.trans h1, hx⟩
  · obtain ⟨h0, h1, -⟩ := (mem_support_strand hca hR).1 hxR
    exact (mem_support_strand hcb hT).2 ⟨h0, h1, hx⟩
  · rw [hR, hT, hf hca, hf hcb]
    constructor <;> refine fallingStrand_occursOutside_bottom (P := []) (P' := []) (Q := [(0, X)])
      (η := straightFall hba) (η' := straightFall hba) ?_ ?_ ?_ ?_
    all_goals simp [straightFall_zero, straightFall_one, hba.le]
  · obtain ⟨h0, -, h1⟩ := (mem_support_strand hcb hT).1 hxT
    exact (mem_support_strand hba hS).2 ⟨h0, hx, h1.trans hba.le⟩
  · obtain ⟨h0, -, h1⟩ := (mem_support_strand hca hR).1 hxR
    exact (mem_support_strand hba hS).2 ⟨h0, hx, h1⟩
  · have hv : ∀ v, (R.vertex v).2 = a ∨ (R.vertex v).2 = c := by
      rw [hR]
      intro v
      obtain ⟨i, b, rfl⟩ := exists_strandEnd _ v
      obtain rfl : i = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rw [vertex_strandEnd]
      change ((vertical a c (0, X)).1 _).2 = a ∨ ((vertical a c (0, X)).1 _).2 = c
      rw [vertical_apply]
      cases b
      · exact .inr (show a + 1 * (c - a) = c by ring)
      · exact .inl (show a + 0 * (c - a) = a by ring)
    rcases hv v with hv | hv
    · linarith [((mem_support_strand hcb hT).1 h₂).2.2]
    · linarith [((mem_support_strand hba hS).1 h₁).2.1]

end Strands

end Published5.StringNet.JoinSanity
