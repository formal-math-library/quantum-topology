import Canon.Other.Proofs.TQFT.Extended.TagDiffeo

/-!
# A union as a submanifold of one space

A disjoint union is diffeomorphic to a submanifold lying in two disjoint open sets and agreeing on
them with copies of the two summands.

## Main definitions

* `SignedSubmanifold.Tagging.mergeMap`: the map into a union given by a map into each copy.

## Main results

* `SignedSubmanifold.Tagging.desc_spec`.
-/

open Set Filter Topology

noncomputable section

namespace Canon.SignedSubmanifold.Tagging

variable {V V' W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] (T : Tagging V V')

/-- The map into a union given by a map into each copy, the first one on `U`. -/
def mergeMap (U : Set W) (f g : W → V) (w : W) : V' :=
  open scoped Classical in
  if w ∈ U then T.left.toFun (f w) else T.right.toFun (g w)

variable [NormedAddCommGroup W] [NormedSpace ℝ W] {ε : Type*} [InvolutiveNeg ε] {d : ℕ}
  {M₁ M₂ : SignedSubmanifold ε d V} {N N₁ N₂ : SignedSubmanifold ε d W} {U₁ U₂ : Set W}
  {f₁ f₂ : V → W} {g₁ g₂ : W → V}

/-- A union is diffeomorphic to a submanifold agreeing on two disjoint open sets with copies of the
summands and contained in them. -/
theorem desc_spec (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hd : Disjoint U₁ U₂)
    (hN₁ : N₁.carrier ⊆ U₁) (hN₂ : N₂.carrier ⊆ U₂) (hN : N.carrier ⊆ U₁ ∪ U₂)
    (h₁ : AgreeOn U₁ N N₁) (h₂ : AgreeOn U₂ N N₂) (hf₁ : IsSignedMap f₁ M₁ N₁)
    (hg₁ : IsSignedMap g₁ N₁ M₁) (hgf₁ : LeftInvOn g₁ f₁ M₁.carrier)
    (hfg₁ : LeftInvOn f₁ g₁ N₁.carrier) (hf₂ : IsSignedMap f₂ M₂ N₂)
    (hg₂ : IsSignedMap g₂ N₂ M₂) (hgf₂ : LeftInvOn g₂ f₂ M₂.carrier)
    (hfg₂ : LeftInvOn f₂ g₂ N₂.carrier) :
    IsSignedMap (T.desc f₁ f₂) (T.union M₁ M₂) N ∧
      IsSignedMap (T.mergeMap U₁ g₁ g₂) N (T.union M₁ M₂) ∧
      LeftInvOn (T.mergeMap U₁ g₁ g₂) (T.desc f₁ f₂) (T.union M₁ M₂).carrier ∧
      LeftInvOn (T.desc f₁ f₂) (T.mergeMap U₁ g₁ g₂) N.carrier := by
  have m₁ : ∀ x ∈ M₁.carrier, f₁ x ∈ U₁ := fun x hx ↦ hN₁ (hf₁.1 hx)
  have m₂ : ∀ x ∈ M₂.carrier, f₂ x ∈ U₂ := fun x hx ↦ hN₂ (hf₂.1 hx)
  refine ⟨.of_local ?_ ?_, .of_local ?_ ?_, ?_, ?_⟩
  · rintro q (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · rw [T.desc_left]
      exact (h₁ _ (m₁ x hx)).1.2 (hf₁.1 hx)
    · rw [T.desc_right]
      exact (h₂ _ (m₂ x hx)).1.2 (hf₂.1 hx)
  · rintro p (hp | hp)
    · refine ⟨M₁.map T.left (T.subset_left M₁), N₁, f₁ ∘ T.left.invFun,
        hf₁.comp (isSignedMap_map_inv _ _), ?_, ?_⟩
      · filter_upwards [T.left.isOpen_target.mem_nhds (T.mem_target_left hp)] with q hq
        exact ⟨(T.agreeOn_union_left M₁ M₂ q hq).1, (T.agreeOn_union_left M₁ M₂ q hq).2,
          fun _ ↦ if_pos hq⟩
      · obtain ⟨x, hx, rfl⟩ := hp
        rw [T.desc_left]
        exact fun v a h ↦ ((h₁ _ (m₁ x hx)).2 v a).2 h
    · refine ⟨M₂.map T.right (T.subset_right M₂), N₂, f₂ ∘ T.right.invFun,
        hf₂.comp (isSignedMap_map_inv _ _), ?_, ?_⟩
      · filter_upwards [T.right.isOpen_target.mem_nhds (T.mem_target_right hp)] with q hq
        exact ⟨(T.agreeOn_union_right M₁ M₂ q hq).1, (T.agreeOn_union_right M₁ M₂ q hq).2,
          fun _ ↦ if_neg (disjoint_right.1 T.disjoint hq)⟩
      · obtain ⟨x, hx, rfl⟩ := hp
        rw [T.desc_right]
        exact fun v a h ↦ ((h₂ _ (m₂ x hx)).2 v a).2 h
  · intro w hw
    rcases hN hw with h | h
    · simp only [mergeMap, if_pos h]
      exact Or.inl ⟨_, hg₁.1 ((h₁ w h).1.1 hw), rfl⟩
    · simp only [mergeMap, if_neg (disjoint_right.1 hd h)]
      exact Or.inr ⟨_, hg₂.1 ((h₂ w h).1.1 hw), rfl⟩
  · intro w hw
    rcases hN hw with h | h
    · refine ⟨N₁, M₁.map T.left (T.subset_left M₁), T.left.toFun ∘ g₁,
        (isSignedMap_map _ _).comp hg₁, ?_, fun v a hv ↦ Or.inl hv⟩
      filter_upwards [hU₁.mem_nhds h] with q hq
      exact ⟨(h₁ q hq).1, (h₁ q hq).2, fun _ ↦ if_pos hq⟩
    · refine ⟨N₂, M₂.map T.right (T.subset_right M₂), T.right.toFun ∘ g₂,
        (isSignedMap_map _ _).comp hg₂, ?_, fun v a hv ↦ Or.inr hv⟩
      filter_upwards [hU₂.mem_nhds h] with q hq
      exact ⟨(h₂ q hq).1, (h₂ q hq).2, fun _ ↦ if_neg (disjoint_right.1 hd hq)⟩
  · rintro q (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · rw [T.desc_left, mergeMap, if_pos (m₁ x hx), hgf₁ hx]
    · rw [T.desc_right, mergeMap, if_neg (disjoint_right.1 hd (m₂ x hx)), hgf₂ hx]
  · intro w hw
    rcases hN hw with h | h
    · rw [mergeMap, if_pos h, T.desc_left, hfg₁ ((h₁ w h).1.1 hw)]
    · rw [mergeMap, if_neg (disjoint_right.1 hd h), T.desc_right, hfg₂ ((h₂ w h).1.1 hw)]

end Canon.SignedSubmanifold.Tagging
