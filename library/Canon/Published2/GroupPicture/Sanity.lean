import Canon.CombinatorialMap.Witnesses.SquareTorus
import Canon.Lemmas.Links2.GroupPicture
import Canon.Published2.CombinatorialMap.Dihedron
import Canon.Published2.GroupPicture
import Mathlib.GroupTheory.PresentedGroup

/-!
# Tests of the pictures over a group presentation
-/

namespace Published2.GroupPicture.Sanity

open CombinatorialMapB CombinatorialMap Function

variable {ι D V E F : Type*} [Finite D]

private theorem hosohedron_hasGenus (n : ℕ) [NeZero n] : (hosohedron n).HasGenus 0 := by
  refine HasGenus.dual ⟨⟨(0, false)⟩, fun d d' => ?_, by simp [Nat.card_eq_fintype_card]⟩
  have hr : (dihedron n).rot ∈ Subgroup.closure {(dihedron n).rot, (dihedron n).flip} :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hf : (dihedron n).flip ∈ Subgroup.closure {(dihedron n).rot, (dihedron n).flip} :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  obtain ⟨k, hk⟩ := ((dihedron n).face_eq_iff d (d'.1, d.2)).1 rfl
  obtain ⟨l, hl⟩ := ((dihedron n).vert_eq_iff (d'.1, d.2) d').1 rfl
  refine ⟨(dihedron n).rot ^ l * ((dihedron n).rot⁻¹ * (dihedron n).flip) ^ k,
    mul_mem (zpow_mem hr _) (zpow_mem (mul_mem (inv_mem hr) hf) _), ?_⟩
  rw [Equiv.Perm.mul_apply, hk, hl]

private theorem hosohedron_iterate (n : ℕ) [NeZero n] (d : ZMod n × Bool) (k : ℕ) :
    (hosohedron n).rot.symm^[k] d = (bif d.2 then d.1 + k else d.1 - k, d.2) := by
  have h (d : ZMod n × Bool) :
      (hosohedron n).rot.symm d = (bif d.2 then d.1 + 1 else d.1 - 1, d.2) := by
    rw [Equiv.symm_apply_eq]
    obtain ⟨i, _ | _⟩ := d <;>
      simp [hosohedron, CombinatorialMapB.dual, dihedron, Equiv.Perm.inv_def]
  induction k with
  | zero => obtain ⟨i, _ | _⟩ := d <;> simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, h]
    obtain ⟨i, _ | _⟩ := d <;> simp [add_assoc, sub_sub]

/-- Two discs joined by `n` arcs, all labelled by `a` and crossed in the same direction around one
of the discs, are a picture over the presentation of the cyclic group with the relator `aⁿ`. -/
theorem isPicture_hosohedron (n : ℕ) [NeZero n] :
    IsPicture (hosohedron n) (fun d => ((), d.2)) {List.replicate n ((), true)} where
  eulerChar_eq := componentEulerChar_eq_of_hasGenus (hosohedron_hasGenus n)
  label_flip d := rfl
  exists_discWord_eq d := by
    refine ⟨_, rfl, ?_⟩
    have h : minimalPeriod (hosohedron n).rot.symm d = n := by
      refine Nat.dvd_antisymm (IsPeriodicPt.minimalPeriod_dvd ?_) ?_
      · rw [IsPeriodicPt, IsFixedPt, hosohedron_iterate]
        obtain ⟨i, _ | _⟩ := d <;> simp
      · have h := iterate_minimalPeriod (f := (hosohedron n).rot.symm) (x := d)
        rw [hosohedron_iterate] at h
        obtain ⟨i, _ | _⟩ := d <;> simpa [Prod.ext_iff, ZMod.natCast_eq_zero_iff] using h
    rw [discWord_eq, h]
    simp only [hosohedron_iterate, List.map_const', List.length_range]
    obtain ⟨i, _ | _⟩ := d <;> simp [FreeGroup.invRev]

/-- The `n` regions of this picture are labelled by the elements of the cyclic group, in their order
around the sphere. -/
theorem isRegionLabelling_hosohedron (n : ℕ) [NeZero n] :
    IsRegionLabelling (hosohedron n) (fun d => ((), d.2))
      (fun _ => Multiplicative.ofAdd (1 : ZMod n)) Multiplicative.ofAdd := by
  rintro ⟨i, _ | _⟩ <;>
    simp [hosohedron, CombinatorialMapB.dual, dihedron, ← ofAdd_add, ← ofAdd_neg]

/-- A torus with a single disc, at which one reads the commutator of `a` and `b`, is no spherical
picture. -/
theorem not_isPicture_squareTorus : ¬ IsPicture (squareTorus 1)
    (fun d => ![((0 : Fin 2), true), (1, true), (0, false), (1, false)] d.2.2)
    {[(0, true), (1, false), (0, false), (1, true)]} := fun h => by
  have h1 := h.eulerChar_eq ((squareTorus 1).component (0, 0, 0))
  rw [componentEulerChar_eq_of_hasGenus (squareTorus_hasGenus 1)] at h1
  simp at h1

/-- In a connected picture over a presentation the regions are labelled by elements of the presented
group. -/
theorem exists_isRegionLabelling_presentedGroup {M : CombinatorialMapB D V E F}
    {label : D → ι × Bool} {R : Set (List (ι × Bool))} (h : IsPicture M label R)
    (hM : M.HasGenus 0) :
    ∃ g, IsRegionLabelling M label (PresentedGroup.of (rels := FreeGroup.mk '' R)) g :=
  h.exists_isRegionLabelling hM fun r hr => by
    have h1 : FreeGroup.lift (PresentedGroup.of (rels := FreeGroup.mk '' R)) =
        PresentedGroup.mk _ := FreeGroup.ext_hom _ _ fun a => FreeGroup.lift_apply_of
    rw [h1]
    exact PresentedGroup.one_of_mem ⟨r, hr, rfl⟩

/-- If the regions have labels in a group, then the word around a disc is trivial in this group. -/
theorem lift_discWord_eq_one {G : Type*} [Group G] {M : CombinatorialMapB D V E F}
    {label : D → ι × Bool} {ν : ι → G} {g : F → G} (h : IsRegionLabelling M label ν g) {d : D}
    {w : List (ι × Bool)} (hw : discWord M label d = w) : FreeGroup.lift ν (.mk w) = 1 :=
  h.lift_eq_one hw

/-- In every picture as many arc ends carry the letter `a` as carry its inverse. -/
theorem card_label_eq {M : CombinatorialMapB D V E F} {label : D → ι × Bool}
    {R : Set (List (ι × Bool))} (h : IsPicture M label R) (a : ι) :
    Nat.card {d // label d = (a, true)} = Nat.card {d // label d = (a, false)} :=
  Nat.card_congr (M.flip.subtypeEquiv fun d => by
    rw [h.label_flip]
    obtain ⟨b, c⟩ := label d
    cases c <;> simp)

end Published2.GroupPicture.Sanity
