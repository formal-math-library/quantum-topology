import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.FiniteGeneration
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.CyclicCover

/-!
# Twisted chains near a set with flat boxes

For a twist on the complement of a set with flat boxes: where the loops around the set have units
differing from `1` by units the germs of cochains are acyclic, and over a Noetherian ring a
compact space leaves finitely generated twisted homology.

## Main results

* `Canon.isGermAcyclic_singleton_of_isFlatBox`
* `Canon.finite_homology_compl`
-/

noncomputable section

open Finsupp Set Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {D : Set X}

/-- The twist has loops around `D` near `x` whose units differ from `1` by units. -/
def HasUnitMonodromy (θ : EdgeTwist ↥Dᶜ R) (x : X) : Prop :=
  ∀ (V : Set X) (U : Fin 4 → Set ↥Dᶜ) (γ : Fin 4 → SingularSimplex ↥Dᶜ 1), IsFlatBox D V → x ∈ V →
    IsCyclicCover U → ⋃ i, U i = Subtype.val ⁻¹' V → IsCyclicLoop U γ →
      IsUnit (((∏ i, θ.val (γ i) : Rˣ) : R) - 1)

/-- The germs at a point with unit monodromy are acyclic. -/
theorem isGermAcyclic_singleton_of_isFlatBox {θ : EdgeTwist ↥Dᶜ R} (hD : HasFlatBoxes D) {x : X}
    (hx : x ∈ D) (hm : HasUnitMonodromy θ x) (k : ℕ) :
    IsGermAcyclic (subtypeInclusion Dᶜ) θ (zeroWithin R ∅) {x} k := by
  refine isGermAcyclic_singleton_of_isRelAcyclic fun O hO ↦ ?_
  obtain ⟨V, hVO, hxV, hbox⟩ := hD x hx O hO
  obtain ⟨U, hU, hUV, hloop⟩ := hbox.exists_cyclicCover ⟨x, hxV, hx⟩
  obtain ⟨γ, hγ, -⟩ := hloop x ⟨hxV, hx⟩ univ Filter.univ_mem
  refine ⟨V, hbox.1.mem_nhds hxV, hVO, ?_⟩
  show θ.IsRelAcyclic (Subtype.val ⁻¹' V) ∅
  rw [← hUV]
  exact EdgeTwist.isRelAcyclic_of_isUnit_sub_one hU hγ (hm V U γ hbox hxV hU hUV hγ)

namespace EdgeTwist

/-- Finitely generated homology is a finite image. -/
lemma isFiniteImage_of_finite {θ : EdgeTwist X R} {A : Set X} {k : ℕ}
    [h : Module.Finite R (θ.Homology A k)] : θ.IsFiniteImage A A k := by
  classical
  obtain ⟨s, hs⟩ := h.fg_top
  choose z hz using fun a : θ.Homology A k ↦ relClass_surjective a
  refine ⟨Submodule.span R ((fun a ↦ (z a : TwistedChains X R k)) '' (s : Set (θ.Homology A k))),
    Submodule.fg_span (s.finite_toSet.image _), fun c hc ↦ ?_⟩
  have hc' : c ∈ relCycles θ.boundary (twistedWithin R A) (fun _ ↦ ⊥) k := by
    cases k with
    | zero => exact hc
    | succ k => exact hc
  have hmem : relClass θ.boundary (twistedWithin R A) (fun _ ↦ ⊥) k ⟨c, hc'⟩ ∈
      Submodule.span R (relClass θ.boundary (twistedWithin R A) (fun _ ↦ ⊥) k '' (z '' ↑s)) := by
    rw [← Set.image_comp, show (relClass θ.boundary (twistedWithin R A) (fun _ ↦ ⊥) k) ∘ z = id from
      funext hz, Set.image_id, hs]
    trivial
  rw [← Submodule.map_span] at hmem
  obtain ⟨y, hy, he⟩ := hmem
  obtain ⟨w, hw, h0⟩ := relClass_eq_zero.1 (show relClass θ.boundary (twistedWithin R A)
    (fun _ ↦ ⊥) k (⟨c, hc'⟩ - y) = 0 from (map_sub _ _ _).trans (sub_eq_zero.2 he.symm))
  rw [Submodule.mem_bot, sub_eq_zero] at h0
  refine Submodule.mem_sup.2 ⟨y, ?_, θ.boundary k w, ⟨w, hw, rfl⟩, ?_⟩
  · have := Submodule.mem_map_of_mem (f := (relCycles θ.boundary (twistedWithin R A)
      (fun _ ↦ ⊥) k).subtype) hy
    rw [Submodule.map_span, ← Set.image_comp] at this
    exact this
  · rw [← h0, Submodule.coe_sub]
    abel

end EdgeTwist

/-- A convex piece outside a set is a convex piece of its complement. -/
lemma IsConvexPiece.preimage_compl {A : Set X} (hA : IsConvexPiece A) (h : A ⊆ Dᶜ) :
    IsConvexPiece (Subtype.val ⁻¹' A : Set ↥Dᶜ) := by
  obtain ⟨n, C, hC, ⟨e⟩⟩ := hA
  exact ⟨n, C, hC, ⟨Homeomorph.trans {
    toFun := fun y ↦ ⟨y.1.1, y.2⟩
    invFun := fun a ↦ ⟨⟨a.1, h a.2⟩, a.2⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl } e⟩⟩

/-- Over a Noetherian ring the complement of a closed set with flat boxes in a compact space with
small convex neighbourhoods has finitely generated twisted homology. -/
theorem finite_homology_compl [T2Space X] [CompactSpace X] [IsNoetherianRing R]
    (hX : HasConvexNhds X) (hDc : IsClosed D) (hD : HasFlatBoxes D) (θ : EdgeTwist ↥Dᶜ R) (k : ℕ) :
    Module.Finite R (θ.Homology univ k) := by
  have hloc : ∀ (k : ℕ) (y : X) (V : Set X), IsOpen V → y ∈ V →
      ∃ V', IsOpen V' ∧ y ∈ V' ∧ V' ⊆ V ∧
        θ.IsFiniteImage (Subtype.val ⁻¹' V') (Subtype.val ⁻¹' V) k := by
    intro k y V hV hy
    by_cases hyD : y ∈ D
    · obtain ⟨V', hV'V, hyV', hbox⟩ := hD y hyD V (hV.mem_nhds hy)
      obtain ⟨U, hU, hUV, -⟩ := hbox.exists_cyclicCover ⟨y, hyV', hyD⟩
      have : Module.Finite R (θ.Homology (Subtype.val ⁻¹' V') k) :=
        hUV ▸ EdgeTwist.finite_homology_of_isCyclicCover hU k
      exact ⟨V', hbox.1, hyV', hV'V,
        EdgeTwist.isFiniteImage_of_finite.mono subset_rfl (preimage_mono hV'V)⟩
    · obtain ⟨V', hV'V, hV', hyV', hconv⟩ :=
        hX y (V ∩ Dᶜ) ((hV.inter hDc.isOpen_compl).mem_nhds ⟨hy, hyD⟩)
      have := θ.finite_homology_of_isConvexPiece
        (hconv.preimage_compl (hV'V.trans inter_subset_right)) k
      exact ⟨V', hV', hyV', hV'V.trans inter_subset_left,
        EdgeTwist.isFiniteImage_of_finite.mono subset_rfl
          (preimage_mono (hV'V.trans inter_subset_left))⟩
  obtain ⟨F, hF, hle⟩ := θ.exists_fg_cyclesIn_le continuous_subtype_val hloc k
  have := isNoetherian_of_fg_of_noetherian F hF
  set Z := relCycles θ.boundary (twistedWithin R (univ : Set ↥Dᶜ)) (fun _ ↦ ⊥) k
  have hcyc : Z = θ.cyclesIn univ k := by cases k <;> rfl
  have hG : (F ⊓ Z).FG := Submodule.FG.of_le_of_isNoetherian (T := F) inf_le_left
  refine Module.Finite.of_surjective (M := ↥(F ⊓ Z))
    ((relClass θ.boundary (twistedWithin R univ) (fun _ ↦ ⊥) k) ∘ₗ
      Submodule.inclusion inf_le_right) (hM := ⟨(Submodule.fg_top _).2 hG⟩) fun a ↦ ?_
  obtain ⟨⟨z, hz⟩, rfl⟩ := relClass_surjective a
  obtain ⟨f, hf, _, ⟨w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (hle (hcyc.le hz))
  have hwZ : θ.boundary k w ∈ Z := by
    cases k with
    | zero => exact θ.boundary_mem_within hw
    | succ k => exact ⟨θ.boundary_mem_within hw, (Submodule.mem_bot R).2 (θ.boundary_boundary w)⟩
  have hfZ : f ∈ Z := by simpa using sub_mem hz hwZ
  refine ⟨⟨f, hf, hfZ⟩, relClass_eq ⟨-w, neg_mem hw, ?_⟩⟩
  simp

end Canon
