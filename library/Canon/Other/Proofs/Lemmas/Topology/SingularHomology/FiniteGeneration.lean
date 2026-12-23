import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.Homology
import Mathlib.Topology.Separation.Basic

/-!
# Finite generation of twisted homology

The image of the twisted homology of one open set in that of a larger one is finitely generated
over a Noetherian ring, if this holds near each point: images are compared in chains, and the
Mayer–Vietoris argument only ever passes from a pair of nested open sets to a pair inside them.
-/

noncomputable section

open Finsupp

namespace Canon

/-- A generator of a finitely generated submodule of `map f Q ⊔ E` comes from a finitely generated
part of `Q`. -/
lemma exists_fg_le_map_sup {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) {Q : Submodule R M} {E P : Submodule R N}
    (hP : P.FG) (h : P ≤ Q.map f ⊔ E) :
    ∃ G : Submodule R M, G.FG ∧ G ≤ Q ∧ P ≤ G.map f ⊔ E := by
  classical
  obtain ⟨s, rfl⟩ := hP
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, Submodule.fg_bot, bot_le, by simp⟩
  | insert y s hy ih =>
    rw [Finset.coe_insert, Submodule.span_insert, sup_le_iff] at h
    obtain ⟨G, hG, hGQ, hs⟩ := ih h.2
    obtain ⟨z, hz, e, he, hze⟩ := Submodule.mem_sup.1 (h.1 (Submodule.mem_span_singleton_self y))
    obtain ⟨x, hx, rfl⟩ := hz
    refine ⟨G ⊔ R ∙ x, hG.sup (Submodule.fg_span_singleton x),
      sup_le hGQ (Submodule.span_le.2 (Set.singleton_subset_iff.2 hx)), ?_⟩
    rw [Finset.coe_insert, Submodule.span_insert, sup_le_iff]
    refine ⟨Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_),
      hs.trans (sup_le_sup_right (Submodule.map_mono le_sup_left) _)⟩
    exact Submodule.mem_sup.2 ⟨f x, ⟨x, Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self x), rfl⟩, e, he, hze⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {R : Type} [CommRing R] {k : ℕ}

namespace EdgeTwist

variable (θ : EdgeTwist X R) {A B : Set X}

/-- The cycles within a set. -/
abbrev cyclesIn (A : Set X) (k : ℕ) : Submodule R (TwistedChains X R k) :=
  relCycles θ.boundary (twistedWithin R A) (fun _ ↦ ⊥) k

/-- The boundaries of chains within a set. -/
def boundariesIn (A : Set X) (k : ℕ) : Submodule R (TwistedChains X R k) :=
  (twistedWithin R A (k + 1)).map (θ.boundary k)

/-- The homology of `A` has finitely generated image in that of `B`: up to boundaries in `B`, the
cycles in `A` lie in a finitely generated module. -/
def IsFiniteImage (A B : Set X) (k : ℕ) : Prop :=
  ∃ F : Submodule R (TwistedChains X R k), F.FG ∧ θ.cyclesIn A k ≤ F ⊔ θ.boundariesIn B k

/-- Cycles within a larger set. -/
lemma cyclesIn_mono (h : A ⊆ B) : θ.cyclesIn A k ≤ θ.cyclesIn B k := by
  cases k with
  | zero => exact twistedWithin_mono h
  | succ k => exact inf_le_inf_right _ (twistedWithin_mono h)

/-- Boundaries within a larger set. -/
lemma boundariesIn_mono (h : A ⊆ B) : θ.boundariesIn A k ≤ θ.boundariesIn B k :=
  Submodule.map_mono (twistedWithin_mono h)

variable {θ}

/-- A finite image stays finite for a smaller source and a larger target. -/
lemma IsFiniteImage.mono {A' B' : Set X} (h : θ.IsFiniteImage A B k) (hA : A' ⊆ A) (hB : B ⊆ B') :
    θ.IsFiniteImage A' B' k := by
  obtain ⟨F, hF, hle⟩ := h
  exact ⟨F, hF, (θ.cyclesIn_mono hA).trans
    (hle.trans (sup_le_sup_left (θ.boundariesIn_mono hB) F))⟩

/-- The empty set has no homology. -/
lemma isFiniteImage_empty (B : Set X) : θ.IsFiniteImage ∅ B k := by
  refine ⟨⊥, Submodule.fg_bot, ?_⟩
  have h0 : twistedWithin R (∅ : Set X) k = ⊥ := by
    rw [twistedWithin, eq_bot_iff]
    intro c hc
    refine Submodule.mem_bot R |>.2 (support_eq_empty.1 (Finset.eq_empty_of_forall_notMem
      fun σ hσ ↦ ?_))
    exact (Set.range_nonempty σ).ne_empty (Set.subset_empty_iff.1 (hc hσ))
  cases k with
  | zero => exact h0.trans_le bot_le
  | succ k => exact inf_le_left.trans (h0.trans_le bot_le)

/-- Mayer–Vietoris for finite images: if the middle sets have finite images in the target and the
intersection of the sources has finite image in that of the middle sets, then so has the union. -/
theorem IsFiniteImage.union [IsNoetherianRing R] {A₁ A₂ B₁ B₂ C₁ C₂ : Set X}
    (hA₁ : IsOpen A₁) (hA₂ : IsOpen A₂) (hAB₁ : A₁ ⊆ B₁) (hAB₂ : A₂ ⊆ B₂) (hBC₁ : B₁ ⊆ C₁)
    (hBC₂ : B₂ ⊆ C₂) (h₁ : θ.IsFiniteImage B₁ C₁ (k + 1)) (h₂ : θ.IsFiniteImage B₂ C₂ (k + 1))
    (h : θ.IsFiniteImage (A₁ ∩ A₂) (B₁ ∩ B₂) k) :
    θ.IsFiniteImage (A₁ ∪ A₂) (C₁ ∪ C₂) (k + 1) := by
  obtain ⟨F₁, hF₁, hle₁⟩ := h₁
  obtain ⟨F₂, hF₂, hle₂⟩ := h₂
  obtain ⟨F, hF, hle⟩ := h
  let f : TwistedChains X R (k + 1) × TwistedChains X R (k + 1) →ₗ[R] TwistedChains X R k :=
    θ.boundary k ∘ₗ LinearMap.fst R _ _
  let Q : Submodule R (TwistedChains X R (k + 1) × TwistedChains X R (k + 1)) :=
    ((twistedWithin R A₁ (k + 1)).prod (twistedWithin R A₂ (k + 1))) ⊓
      LinearMap.ker (f - θ.boundary k ∘ₗ LinearMap.snd R _ _)
  have := isNoetherian_of_fg_of_noetherian F hF
  obtain ⟨G, hG, hGQ, hle'⟩ := exists_fg_le_map_sup f (Q := Q)
    (E := θ.boundariesIn (B₁ ∩ B₂) k)
    (Submodule.FG.of_le_of_isNoetherian (T := F)
      (inf_le_left : F ⊓ (Q.map f ⊔ θ.boundariesIn (B₁ ∩ B₂) k) ≤ F)) inf_le_right
  let s := LinearMap.fst R (TwistedChains X R (k + 1)) (TwistedChains X R (k + 1)) -
    LinearMap.snd R _ _
  refine ⟨F₁ ⊔ F₂ ⊔ G.map s, (hF₁.sup hF₂).sup (hG.map s), fun c hc ↦ ?_⟩
  obtain ⟨hcw, hcd⟩ := hc
  replace hcd : θ.boundary k c = 0 := (Submodule.mem_bot R).1 hcd
  obtain ⟨a, ha, b, hb, w, hw, rfl⟩ :=
    θ.exists_add_boundary_eq hA₁ hA₂ hcw (by rw [hcd]; exact zero_mem _)
  rw [map_add, map_add, θ.boundary_boundary, add_zero] at hcd
  have hda : θ.boundary k a ∈ θ.cyclesIn (A₁ ∩ A₂) k := by
    have h2 : θ.boundary k a ∈ twistedWithin R (A₁ ∩ A₂) k := fun σ hσ ↦ Set.subset_inter
      (θ.boundary_mem_within ha hσ)
      (θ.boundary_mem_within (neg_mem hb) (by rwa [map_neg, ← eq_neg_of_add_eq_zero_left hcd]))
    cases k with
    | zero => exact h2
    | succ k => exact ⟨h2, (Submodule.mem_bot R).2 (θ.boundary_boundary a)⟩
  obtain ⟨y, hy, e, he, hye⟩ := Submodule.mem_sup.1 (hle hda)
  have hyN : y ∈ F ⊓ (Q.map f ⊔ θ.boundariesIn (B₁ ∩ B₂) k) := ⟨hy, Submodule.mem_sup.2
    ⟨θ.boundary k a, ⟨(a, -b), ⟨⟨ha, neg_mem hb⟩, by simpa [f] using hcd⟩, rfl⟩, -e, neg_mem he,
      by rw [← hye, add_neg_cancel_right]⟩⟩
  obtain ⟨_, ⟨⟨a₀, b₀⟩, hg, rfl⟩, e₀, he₀, hye₀⟩ := Submodule.mem_sup.1 (hle' hyN)
  obtain ⟨d, hd, hde⟩ := add_mem he₀ he
  obtain ⟨⟨ha₀, hb₀⟩, h0⟩ := hGQ hg
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, f, LinearMap.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, sub_eq_zero] at h0 hye₀
  have e1 : θ.boundary k d = θ.boundary k a - θ.boundary k a₀ := by
    rw [hde, ← hye, ← hye₀]; abel
  have m₁ : a - a₀ - d ∈ θ.cyclesIn B₁ (k + 1) :=
    ⟨sub_mem (twistedWithin_mono hAB₁ (sub_mem ha ha₀))
      (twistedWithin_mono Set.inter_subset_left hd),
      (Submodule.mem_bot R).2 (by rw [map_sub, map_sub, e1, sub_self])⟩
  have m₂ : b + b₀ + d ∈ θ.cyclesIn B₂ (k + 1) :=
    ⟨add_mem (twistedWithin_mono hAB₂ (add_mem hb hb₀))
      (twistedWithin_mono Set.inter_subset_right hd), (Submodule.mem_bot R).2 (by
      rw [map_add, map_add, e1, ← h0]
      rw [← hcd]; abel)⟩
  have m₀ : a₀ - b₀ ∈ G.map s := ⟨(a₀, b₀), hg, rfl⟩
  rw [show a + b + θ.boundary (k + 1) w =
    (a - a₀ - d) + (b + b₀ + d) + (a₀ - b₀) + θ.boundary (k + 1) w by abel]
  refine add_mem (add_mem (add_mem ?_ ?_) (Submodule.mem_sup_left (Submodule.mem_sup_right m₀)))
    (Submodule.mem_sup_right (θ.boundariesIn_mono
      (Set.union_subset_union (hAB₁.trans hBC₁) (hAB₂.trans hBC₂)) ⟨w, hw, rfl⟩))
  · exact sup_le_sup (le_sup_left.trans le_sup_left)
      (θ.boundariesIn_mono Set.subset_union_left) (hle₁ m₁)
  · exact sup_le_sup (le_sup_right.trans le_sup_left)
      (θ.boundariesIn_mono Set.subset_union_right) (hle₂ m₂)

/-- In degree zero a union needs nothing on the intersection. -/
theorem IsFiniteImage.union_zero {A₁ A₂ C₁ C₂ : Set X} (h₁ : θ.IsFiniteImage A₁ C₁ 0)
    (h₂ : θ.IsFiniteImage A₂ C₂ 0) : θ.IsFiniteImage (A₁ ∪ A₂) (C₁ ∪ C₂) 0 := by
  obtain ⟨F₁, hF₁, hle₁⟩ := h₁
  obtain ⟨F₂, hF₂, hle₂⟩ := h₂
  refine ⟨F₁ ⊔ F₂, hF₁.sup hF₂, ?_⟩
  have hsplit : θ.cyclesIn (A₁ ∪ A₂) 0 ≤ θ.cyclesIn A₁ 0 ⊔ θ.cyclesIn A₂ 0 := by
    show twistedWithin R _ 0 ≤ twistedWithin R _ 0 ⊔ twistedWithin R _ 0
    simp only [twistedWithin, ← supported_union]
    refine supported_mono fun σ hσ ↦ ?_
    have hsub : (Set.range σ).Subsingleton := by
      rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
      have h1 : ∀ p : stdSimplex ℝ (Fin (0 + 1)), p = simplexVertex 0 := fun p ↦ by
        refine Subtype.ext (funext fun j ↦ ?_)
        fin_cases j
        simpa [simplexVertex] using p.2.2
      rw [h1 p, h1 q]
    rcases hσ (Set.mem_range_self (simplexVertex 0)) with h | h
    · exact Or.inl fun x hx ↦ hsub (Set.mem_range_self _) hx ▸ h
    · exact Or.inr fun x hx ↦ hsub (Set.mem_range_self _) hx ▸ h
  refine hsplit.trans (sup_le (hle₁.trans ?_) (hle₂.trans ?_))
  · exact sup_le_sup le_sup_left (θ.boundariesIn_mono Set.subset_union_left)
  · exact sup_le_sup le_sup_right (θ.boundariesIn_mono Set.subset_union_right)

/-- Finite generation near points gives it near every compact set: if every neighbourhood of a
point contains a smaller one whose preimage has finitely generated image in homology, so does
every neighbourhood of a compact set. -/
theorem exists_isFiniteImage_of_local [IsNoetherianRing R] [T2Space Y] {i : X → Y}
    (hi : Continuous i)
    (hloc : ∀ (k : ℕ) (y : Y) (V : Set Y), IsOpen V → y ∈ V →
      ∃ V', IsOpen V' ∧ y ∈ V' ∧ V' ⊆ V ∧ θ.IsFiniteImage (i ⁻¹' V') (i ⁻¹' V) k)
    (k : ℕ) : ∀ K : Set Y, IsCompact K → ∀ V, IsOpen V → K ⊆ V →
      ∃ V', IsOpen V' ∧ K ⊆ V' ∧ V' ⊆ V ∧ θ.IsFiniteImage (i ⁻¹' V') (i ⁻¹' V) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro K hK V hV hKV
  choose O hO hxO hOV hfin using fun x : K ↦ hloc k x.1 V hV (hKV x.2)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover O hO fun x hx ↦
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxO ⟨x, hx⟩⟩
  obtain ⟨L, hL, hLO, hKL⟩ := hK.finite_compact_cover t O (fun x _ ↦ hO x) ht
  classical
  have key : ∀ s : Finset K, ∃ V', IsOpen V' ∧ (⋃ x ∈ s, L x) ⊆ V' ∧
      V' ⊆ V ∧ θ.IsFiniteImage (i ⁻¹' V') (i ⁻¹' V) k := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact ⟨∅, isOpen_empty, by simp, Set.empty_subset _,
        by rw [Set.preimage_empty]; exact isFiniteImage_empty _⟩
    | insert a s has hs =>
      obtain ⟨W, hW, hsW, hWV, hWf⟩ := hs
      rw [Finset.set_biUnion_insert]
      cases k with
      | zero =>
        refine ⟨O a ∪ W, (hO a).union hW, Set.union_subset_union (hLO a) hsW,
          Set.union_subset (hOV a) hWV, ?_⟩
        rw [Set.preimage_union, ← Set.union_self (i ⁻¹' V)]
        exact (hfin a).union_zero hWf
      | succ k =>
        have hM : IsCompact (⋃ x ∈ s, L x) :=
          s.finite_toSet.isCompact_biUnion fun x _ ↦ hL x
        obtain ⟨N, hN, hMN, hNOW, hNf⟩ := ih k k.lt_succ_self _ ((hL a).inter_right hM.isClosed)
          (O a ∩ W) ((hO a).inter hW) (Set.inter_subset_inter (hLO a) hsW)
        obtain ⟨U₁, U₂, hU₁, hU₂, h₁, h₂, hdis⟩ :=
          SeparatedNhds.of_isCompact_isCompact ((hL a).diff hN) (hM.diff hN)
            (Set.disjoint_left.2 fun x hx hx' ↦ hx.2 (hMN ⟨hx.1, hx'.1⟩))
        refine ⟨O a ∩ (N ∪ U₁) ∪ W ∩ (N ∪ U₂),
          ((hO a).inter (hN.union hU₁)).union (hW.inter (hN.union hU₂)),
          Set.union_subset_union
            (fun x hx ↦ ⟨hLO a hx, (em (x ∈ N)).imp id fun h ↦ h₁ ⟨hx, h⟩⟩)
            (fun x hx ↦ ⟨hsW hx, (em (x ∈ N)).imp id fun h ↦ h₂ ⟨hx, h⟩⟩),
          Set.union_subset (Set.inter_subset_left.trans (hOV a))
            (Set.inter_subset_left.trans hWV), ?_⟩
        rw [Set.preimage_union, ← Set.union_self (i ⁻¹' V)]
        refine IsFiniteImage.union (((hO a).inter (hN.union hU₁)).preimage hi)
          ((hW.inter (hN.union hU₂)).preimage hi) (Set.preimage_mono Set.inter_subset_left)
          (Set.preimage_mono Set.inter_subset_left) (Set.preimage_mono (hOV a))
          (Set.preimage_mono hWV) (hfin a) hWf (hNf.mono ?_ subset_rfl)
        rintro x ⟨⟨-, hx₁ | hx₁⟩, ⟨-, hx₂ | hx₂⟩⟩
        · exact hx₁
        · exact hx₁
        · exact hx₂
        · exact absurd hx₂ (Set.disjoint_left.1 hdis hx₁)
  rw [hKL]
  exact key t

/-- Over a compact space, finite generation near points gives a finitely generated homology. -/
theorem exists_fg_cyclesIn_le [IsNoetherianRing R] [T2Space Y] [CompactSpace Y] {i : X → Y}
    (hi : Continuous i)
    (hloc : ∀ (k : ℕ) (y : Y) (V : Set Y), IsOpen V → y ∈ V →
      ∃ V', IsOpen V' ∧ y ∈ V' ∧ V' ⊆ V ∧ θ.IsFiniteImage (i ⁻¹' V') (i ⁻¹' V) k)
    (k : ℕ) : θ.IsFiniteImage Set.univ Set.univ k := by
  obtain ⟨V', -, hV', -, h⟩ := exists_isFiniteImage_of_local hi hloc k Set.univ isCompact_univ
    Set.univ isOpen_univ subset_rfl
  exact h.mono (fun x _ ↦ hV' (Set.mem_univ _)) (fun x _ ↦ Set.mem_univ x)

/-- The homology of a set with finite image in itself is finitely generated. -/
theorem IsFiniteImage.finite_homology [IsNoetherianRing R] {A : Set X}
    (h : θ.IsFiniteImage A A k) : Module.Finite R (θ.Homology A k) := by
  obtain ⟨F, hF, hle⟩ := h
  have hB : θ.boundariesIn A k ≤ θ.cyclesIn A k := by
    rintro _ ⟨w, hw, rfl⟩
    cases k with
    | zero => exact θ.boundary_mem_within hw
    | succ k => exact ⟨θ.boundary_mem_within hw, (Submodule.mem_bot R).2 (θ.boundary_boundary w)⟩
  have := isNoetherian_of_fg_of_noetherian F hF
  obtain ⟨s, hs⟩ := Submodule.FG.of_le_of_isNoetherian
    (inf_le_left : F ⊓ θ.cyclesIn A k ≤ F)
  classical
  have hsmem : ∀ y ∈ s, y ∈ θ.cyclesIn A k := fun y hy ↦
    (hs ▸ Submodule.subset_span hy : y ∈ F ⊓ θ.cyclesIn A k).2
  refine ⟨⟨s.attach.image fun y ↦
    relClass θ.boundary (twistedWithin R A) (fun _ ↦ ⊥) k ⟨y.1, hsmem y.1 y.2⟩,
    eq_top_iff.2 fun z _ ↦ ?_⟩⟩
  obtain ⟨⟨c, hc⟩, rfl⟩ := relClass_surjective z
  obtain ⟨f, hf, b, hb, hfb⟩ := Submodule.mem_sup.1 (hle hc)
  have hfc : f ∈ F ⊓ θ.cyclesIn A k :=
    ⟨hf, by rw [eq_sub_of_add_eq hfb]; exact sub_mem hc (hB hb)⟩
  let S : Submodule R (relCycles θ.boundary (twistedWithin R A) (fun _ ↦ ⊥) k) :=
    (Submodule.span R (s.attach.image fun y ↦
      relClass θ.boundary (twistedWithin R A) (fun _ ↦ ⊥) k ⟨y.1, hsmem y.1 y.2⟩ : Set _)).comap
      (relClass θ.boundary (twistedWithin R A) (fun _ ↦ ⊥) k)
  have hfS : f ∈ S.map (Submodule.subtype _) := by
    refine Submodule.span_le.2 (fun y hy ↦ ?_) (hs ▸ hfc)
    exact ⟨⟨y, hsmem y hy⟩, Submodule.subset_span
      (Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩)), rfl⟩
  obtain ⟨⟨f', hf'⟩, hfS, e : f' = f⟩ := hfS
  subst e
  obtain ⟨w, hw, rfl⟩ := hb
  rw [show relClass θ.boundary (twistedWithin R A) (fun _ ↦ ⊥) k ⟨c, hc⟩ =
      relClass θ.boundary (twistedWithin R A) (fun _ ↦ ⊥) k ⟨f', hf'⟩ from ?_]
  · exact hfS
  · rw [← sub_eq_zero, ← map_sub, relClass_eq_zero]
    exact ⟨w, hw, (Submodule.mem_bot R).2 (by simp [← hfb])⟩

end EdgeTwist

end Canon
