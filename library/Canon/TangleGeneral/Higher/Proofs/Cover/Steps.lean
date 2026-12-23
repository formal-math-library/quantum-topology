import Canon.TangleGeneral.Higher.Proofs.Cover.Exhaustion
import Canon.TangleGeneral.Higher.Proofs.Cover.Union
import Canon.TangleGeneral.Local.Proofs.Cover

/-!
# Reduction of a step to the finite meets of the open classes covering it

Let a step of marked tangles, from one open class to a larger one, be covered by countably many
open classes between them, whose values follow changes of scales in one way.  The joins of finite
meets of these classes are open classes too, the families in one of two of them are local in
their join, and the finite joins exhaust the step.  So maps extend along the step as soon as they
extend from the smaller class to every finite meet.

## Main definitions

* `TangleGeneral.Continuous.MarkCondition.joinMeet G₀ Gs hs D`: the smaller class or, for some
  `u ∈ D`, all the classes indexed by `u`.

## Main results

* `TangleGeneral.Continuous.exists_isLocal_union_joinMeet`, `exists_isLocal_iUnion_joinMeet`:
  the inputs of gluing along covers by classes.
* `TangleGeneral.Continuous.extendsOver_of_classes`: extensions along the step.
-/

open CategoryTheory Set Canon.Bordism
open TangleGeneral.Local (Sub IsLocal IsTarget ExtendsOver)
open Canon (mapSpace)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

variable {k n : ℕ} {V : Type} [TopologicalSpace V] {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k n)} {G₀ : MarkCondition k n V} {Gs : ℕ → MarkCondition k n V}
  (hs : ∀ i, (Gs i).scale = G₀.scale)

namespace MarkCondition

variable (G₀ Gs) in
/-- The condition `G₀` or, for some `u ∈ D`, all the conditions indexed by `u`. -/
def joinMeet (D : Finset (Finset ℕ)) : MarkCondition k n V where
  Good U e v := G₀.Good U e v ∨ ∃ u ∈ D, ∀ i ∈ u, (Gs i).Good U e v
  scale := G₀.scale
  good_congr h hd := hd.imp (G₀.good_congr h)
    fun ⟨u, hu, hg⟩ ↦ ⟨u, hu, fun i hi ↦ (Gs i).good_congr h (hg i hi)⟩
  scale_one := G₀.scale_one
  continuous_scale := G₀.continuous_scale
  good_affine a b ha hd := hd.imp (G₀.good_affine a b ha)
    fun ⟨u, hu, hg⟩ ↦ ⟨u, hu, fun i hi ↦ hs i ▸ (Gs i).good_affine a b ha (hg i hi)⟩

/-- Joins of meets of open conditions are open. -/
theorem isOpenCondition_joinMeet (h₀ : G₀.IsOpenCondition) (hG : ∀ i, (Gs i).IsOpenCondition)
    (D : Finset (Finset ℕ)) : (joinMeet G₀ Gs hs D).IsOpenCondition := by
  intro P _ S hS u hu
  let good (G : MarkCondition k n V) : Set S := {p | G.Good
    (inclLinear (k + n) 0 '' {e | (e, p.1.2) ∈ S}) (inclLinear (k + n) 0 p.1.1) (u p)}
  have e : good (joinMeet G₀ Gs hs D) = good G₀ ∪ ⋃ w ∈ D, ⋂ i ∈ w, good (Gs i) := Set.ext
    fun p ↦ by simp [good, joinMeet]
  show IsOpen (good (joinMeet G₀ Gs hs D))
  rw [e]
  exact (h₀ P S hS u hu).union (isOpen_biUnion fun w _ ↦
    isOpen_biInter_finset fun i _ ↦ hG i P S hS u hu)

/-- A larger set of indices gives a larger class. -/
theorem joinMeet_mono {D E : Finset (Finset ℕ)} (h : D ⊆ E)
    {U : Set (Canon.Bordism.Ambient (k + n))} {e : Canon.Bordism.Ambient (k + n)} {v : V}
    (hd : (joinMeet G₀ Gs hs D).Good U e v) : (joinMeet G₀ Gs hs E).Good U e v :=
  hd.imp_right fun ⟨u, hu, hg⟩ ↦ ⟨u, h hu, hg⟩

/-- The meet with one more family of classes. -/
theorem joinMeet_image_union_iff (u : Finset ℕ) (D : Finset (Finset ℕ))
    {U : Set (Canon.Bordism.Ambient (k + n))} {e : Canon.Bordism.Ambient (k + n)} {v : V} :
    (joinMeet G₀ Gs hs (D.image (u ∪ ·))).Good U e v ↔
      (joinMeet G₀ Gs hs {u}).Good U e v ∧ (joinMeet G₀ Gs hs D).Good U e v := by
  simp only [joinMeet, Finset.mem_image, exists_exists_and_eq_and, Finset.mem_singleton,
    exists_eq_left, Finset.forall_mem_union]
  constructor
  · rintro (h | ⟨w, hw, hu, hg⟩)
    · exact ⟨.inl h, .inl h⟩
    · exact ⟨.inr hu, .inr ⟨w, hw, hg⟩⟩
  · rintro ⟨h | hu, h' | ⟨w, hw, hg⟩⟩
    all_goals first
      | exact .inl ‹_›
      | exact .inr ⟨w, hw, hu, hg⟩

end MarkCondition

open MarkCondition (joinMeet)

variable {G' : MarkCondition k n V} (h₀ : G₀.IsOpenCondition) (hG : ∀ i, (Gs i).IsOpenCondition)
  (hG' : G'.IsOpenCondition) (h₀' : ∀ U e v, G₀.Good U e v → G'.Good U e v)
  (hle : ∀ i U e v, (Gs i).Good U e v → G'.Good U e v)
  (hcov : G'.IsCoveredBy Gs)
  {Z : Local.Diagram (k + n)} (hZ : IsTarget Z) {p : Sub (markedTangles π V)}
  (hp : p ≤ markedSub G₀ π)

variable (π) in
/-- The tangles of the smaller class lie in those of every join of meets. -/
theorem markedSub_le_joinMeet (D : Finset (Finset ℕ)) :
    markedSub G₀ π ≤ markedSub (joinMeet G₀ Gs hs D) π :=
  markedSub_mono fun h ↦ .inl h

/-- The tangles of a meet with more classes are the common ones. -/
theorem markedSub_joinMeet_image_union_iff (u : Finset ℕ) (D : Finset (Finset ℕ))
    {d : (Fin (k + n) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (σ : ((markedTangles π V).obj d).obj L) :
    (markedSub (joinMeet G₀ Gs hs (D.image (u ∪ ·))) π).Mem σ ↔
      (markedSub (joinMeet G₀ Gs hs {u}) π).Mem σ ∧ (markedSub (joinMeet G₀ Gs hs D) π).Mem σ := by
  have key := fun {U e v} ↦ MarkCondition.joinMeet_image_union_iff (G₀ := G₀) (Gs := Gs) hs u D
    (U := U) (e := e) (v := v)
  exact ⟨fun hσ ↦ ⟨fun s e x hx ↦ (key.1 (hσ s e x hx)).1, fun s e x hx ↦
    (key.1 (hσ s e x hx)).2⟩, fun hσ s e x hx ↦ key.2 ⟨hσ.1 s e x hx, hσ.2 s e x hx⟩⟩

/-- The finite joins increase. -/
theorem monotone_markedSub_joinMeet : Monotone fun m ↦
    markedSub (joinMeet G₀ Gs hs ((Finset.range (m + 1)).image fun i ↦ {i})) π :=
  fun _ _ hab ↦ markedSub_mono (MarkCondition.joinMeet_mono hs
    (Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ hab))))

include h₀ hG

/-- The tangles in one of two of the joins are local in their join. -/
theorem exists_isLocal_union_joinMeet (u : Finset ℕ) (D : Finset (Finset ℕ)) :
    ∃ h : Sub.union (markedSub (joinMeet G₀ Gs hs {u}) π) (markedSub (joinMeet G₀ Gs hs D) π) ≤
      markedSub (joinMeet G₀ Gs hs (insert u D)) π, IsLocal (Sub.homOfLE h) := by
  have ho := MarkCondition.isOpenCondition_joinMeet hs h₀ hG
  have hu : ({u} : Finset (Finset ℕ)) ⊆ insert u D :=
    Finset.singleton_subset_iff.2 (Finset.mem_insert_self u D)
  have hD : D ⊆ insert u D := Finset.subset_insert u D
  let C : Bool → MarkCondition k n V := fun b ↦
    bif b then joinMeet G₀ Gs hs {u} else joinMeet G₀ Gs hs D
  let G := joinMeet G₀ Gs hs (insert u D)
  have hC : G.IsCoveredBy C := by
    rintro P _ S hS q v (hv | ⟨w, hw, hv⟩)
    · exact ⟨true, .inl hv⟩
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · exact ⟨true, .inr ⟨w, Finset.mem_singleton_self w, hv⟩⟩
      · exact ⟨false, .inr ⟨w, hw, hv⟩⟩
  have e : Sub.iUnion (fun b ↦ markedCutSub (C b) G π) = Sub.union
      (markedCutSub (joinMeet G₀ Gs hs {u}) G π) (markedCutSub (joinMeet G₀ Gs hs D) G π) :=
    Sub.ext fun _ ↦ ⟨fun ⟨b, hb⟩ ↦ by cases b <;> [exact .inr hb; exact .inl hb],
      fun hz ↦ hz.elim (fun hz ↦ ⟨true, hz⟩) fun hz ↦ ⟨false, hz⟩⟩
  exact ⟨_, isLocal_union_markedSub (ho {u}) (ho D) (ho (D.image (u ∪ ·))) (ho (insert u D))
    (MarkCondition.joinMeet_mono hs hu) (MarkCondition.joinMeet_mono hs hD)
    (MarkCondition.joinMeet_image_union_iff hs u D)
    (e ▸ isLocal_iUnion_markedCutSub (π := π) (Gs := C) (ho (insert u D))
      (fun b ↦ by cases b <;> exact ho _) hC)⟩

include hG' h₀' hle hcov

/-- The tangles in one of the finite joins are local in the step. -/
theorem exists_isLocal_iUnion_joinMeet :
    ∃ h : Sub.iUnion (fun m ↦ markedSub
        (joinMeet G₀ Gs hs ((Finset.range (m + 1)).image fun i ↦ {i})) π) ≤ markedSub G' π,
      IsLocal (Sub.homOfLE h) := by
  have hupTo : ∀ {a b : ℕ}, a ≤ b → (Finset.range (a + 1)).image (fun i ↦ ({i} : Finset ℕ)) ⊆
      (Finset.range (b + 1)).image fun i ↦ {i} := fun hab ↦
    Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ hab))
  refine ⟨iUnion_markedSub_le ?_, isLocal_homOfLE_iUnion_markedSub
    (fun m ↦ MarkCondition.isOpenCondition_joinMeet hs h₀ hG _)
    (fun a b ↦ ⟨max a b, fun _ _ _ ↦ MarkCondition.joinMeet_mono hs (hupTo (le_max_left a b)),
      fun _ _ _ ↦ MarkCondition.joinMeet_mono hs (hupTo (le_max_right a b))⟩)
    (fun P _ S hS q v hv ↦ (hcov P S hS q v hv).imp fun i hi ↦ .inr ⟨{i},
      Finset.mem_image.2 ⟨i, Finset.mem_range.2 i.lt_succ_self, rfl⟩,
      fun j hj ↦ Finset.mem_singleton.1 hj ▸ hi⟩) ?_ hG'⟩
  all_goals
    rintro m U e v (hv | ⟨w, hw, hv⟩)
    · exact h₀' U e v hv
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
      exact hle i U e v (hv i (Finset.mem_singleton_self i))

include hZ

/-- **Extensions along a step covered by classes.** Maps out of a part of the smaller class which
extend to each finite meet of the classes extend to the whole step. -/
theorem extendsOver_of_classes {T : Set (SSet.π₀ (mapSpace p.toDiagram Z))}
    (h : ∀ u : Finset ℕ, u.Nonempty → ExtendsOver Z T
      (Sub.homOfLE (hp.trans (markedSub_le_joinMeet π hs {u})))) :
    ExtendsOver Z T (Sub.homOfLE (hp.trans (markedSub_mono fun hv ↦ h₀' _ _ _ hv) :
      p ≤ markedSub G' π)) := by
  obtain ⟨hu, hw⟩ :=
    exists_isLocal_iUnion_joinMeet (π := π) hs h₀ hG hG' h₀' hle hcov
  exact Sub.extendsOver_of_cover (S := fun D ↦ markedSub (joinMeet G₀ Gs hs D) π)
    (fun D ↦ hp.trans (markedSub_le_joinMeet π hs D))
    (fun u D _ _ _ z ↦ markedSub_joinMeet_image_union_iff hs u D z)
    (fun u D _ ↦ (exists_isLocal_union_joinMeet hs h₀ hG u D).imp fun _ hl ↦ hl Z hZ)
    hZ.fibrant h (monotone_markedSub_joinMeet hs) _ hu (hw Z hZ)

end TangleGeneral.Continuous
