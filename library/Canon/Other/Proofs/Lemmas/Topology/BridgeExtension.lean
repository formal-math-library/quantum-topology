import Canon.Other.Proofs.Lemmas.Topology.CocycleHom
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Values on paths across a bridge

An open set `B` meets an open set `A` in two simply connected parts, and the two cover the space.
Values on the paths of `A` extend to the space, trivially within `B`, with any given value on the
paths in `B` from a point of one part to a point of the other.

## Main results

* `Canon.exists_pathValue_of_bridge`
-/

noncomputable section

open Set Topology
open scoped unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Canon

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-- Values on the paths of an open set extend across a bridge, with any value over it. -/
theorem exists_pathValue_of_bridge [LocallyPathConnectedSpace X]
    (hsmall : ∀ x : X, ∀ O ∈ 𝓝 x, ∃ N ⊆ O, IsOpen N ∧ x ∈ N ∧ IsSimplyConnected N)
    {A B P M : Set X} (hA : IsOpen A) (hB : IsOpen B) (hcov : ∀ x, x ∈ A ∨ x ∈ B)
    (hAB : A ∩ B = P ∪ M) (hP : IsOpen P) (hM : IsOpen M) (hd : Disjoint P M)
    (hPs : IsSimplyConnected P) (hMs : IsSimplyConnected M) (Φ : ∀ a b : A, Quotient a b → G)
    (hΦ : ∀ (a b c : A) (γ : Quotient a b) (δ : Quotient b c),
      Φ a c (γ.trans δ) = Φ b c δ * Φ a b γ)
    {p m : X} (hp : p ∈ P) (hm : m ∈ M) (ε : G) :
    ∃ Ψ : ∀ a b : X, Quotient a b → G,
      (∀ (a b c : X) (γ : Quotient a b) (δ : Quotient b c),
        Ψ a c (γ.trans δ) = Ψ b c δ * Ψ a b γ) ∧
      (∀ (a b : A) (γ : Quotient a b),
        Ψ a b (γ.map ⟨Subtype.val, continuous_subtype_val⟩) = Φ a b γ) ∧
      ∀ (a b : B) (γ : Quotient a b), (a : X) = p → (b : X) = m →
        Ψ a b (γ.map ⟨Subtype.val, continuous_subtype_val⟩) = ε := by
  classical
  have hPA : P ⊆ A := fun x hx => (hAB.ge (.inl hx)).1
  have hMA : M ⊆ A := fun x hx => (hAB.ge (.inr hx)).1
  have := hPs.simplyConnectedSpace
  have := hMs.simplyConnectedSpace
  have hrefl : ∀ a : A, Φ a a (mk (Path.refl a)) = 1 := fun a => by
    have := hΦ a a a (mk (Path.refl a)) (mk (Path.refl a))
    rwa [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl, left_eq_mul] at this
  -- the gauge on the bridge
  let g : X → G := fun z =>
    if h : z ∈ P then
      Φ _ _ (mk ((PathConnectedSpace.somePath (⟨p, hp⟩ : P) ⟨z, h⟩).map
        (continuous_inclusion hPA)))
    else if h : z ∈ M then
      Φ _ _ (mk ((PathConnectedSpace.somePath (⟨m, hm⟩ : M) ⟨z, h⟩).map
        (continuous_inclusion hMA))) * ε
    else 1
  have hloc : ∀ {S : Set X} (hSA : S ⊆ A) [SimplyConnectedSpace S] (c : S) {a b : S} (q : Path a b),
      Φ _ _ (mk (q.map (continuous_inclusion hSA))) *
          Φ _ _ (mk ((PathConnectedSpace.somePath c a).map (continuous_inclusion hSA))) =
        Φ _ _ (mk ((PathConnectedSpace.somePath c b).map (continuous_inclusion hSA))) := by
    intro S hSA _ c a b q
    rw [← hΦ, ← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans]
    exact congrArg (Φ _ _) (Path.Homotopic.Quotient.eq.2
      ((SimplyConnectedSpace.paths_homotopic _ _).map ⟨_, continuous_inclusion hSA⟩))
  have hsame : ∀ (a b a' b' : A) (q : Path a b) (q' : Path a' b'), (∀ t, (q t : X) = q' t) →
      Φ a b (mk q) = Φ a' b' (mk q') := by
    intro a b a' b' q q' h
    obtain rfl : a = a' := Subtype.ext (by simpa using h 0)
    obtain rfl : b = b' := Subtype.ext (by simpa using h 1)
    rw [show q = q' from Path.ext (funext fun t => Subtype.ext (h t))]
  obtain ⟨Ψ, hΨ, hΨA, hΨB⟩ := exists_pathValue_of_two_open hA hB hcov
    (fun x => by
      obtain ⟨N, hNA, hN, hxN, hs⟩ := hsmall x A (hA.mem_nhds x.2)
      have := hs.simplyConnectedSpace
      exact ⟨Subtype.val ⁻¹' N, (hN.preimage continuous_subtype_val).mem_nhds hxN, fun a l hl =>
        (SimplyConnectedSpace.paths_homotopic
          ({ toFun := fun t => ⟨l t, hl t⟩
             continuous_toFun := (continuous_subtype_val.comp l.continuous).subtype_mk _
             source' := Subtype.ext (congrArg Subtype.val l.source :)
             target' := Subtype.ext (congrArg Subtype.val l.target :) } :
            Path (⟨a, by simpa using hl 0⟩ : N) ⟨a, by simpa using hl 0⟩) (Path.refl _)).map
          ⟨inclusion hNA, continuous_inclusion hNA⟩⟩)
    (fun x => by
      obtain ⟨N, hNB, hN, hxN, hs⟩ := hsmall x B (hB.mem_nhds x.2)
      have := hs.simplyConnectedSpace
      exact ⟨Subtype.val ⁻¹' N, (hN.preimage continuous_subtype_val).mem_nhds hxN, fun a l hl =>
        (SimplyConnectedSpace.paths_homotopic
          ({ toFun := fun t => ⟨l t, hl t⟩
             continuous_toFun := (continuous_subtype_val.comp l.continuous).subtype_mk _
             source' := Subtype.ext (congrArg Subtype.val l.source :)
             target' := Subtype.ext (congrArg Subtype.val l.target :) } :
            Path (⟨a, by simpa using hl 0⟩ : N) ⟨a, by simpa using hl 0⟩) (Path.refl _)).map
          ⟨inclusion hNB, continuous_inclusion hNB⟩⟩)
    Φ hΦ (fun a b _ => g b * (g a)⁻¹) (fun a b c _ _ => by group)
    (fun a b a' b' q q' h => by
      have ha : (a : X) = a' := by simpa using h 0
      have hb : (b : X) = b' := by simpa using h 1
      have hmem : ∀ t, (q t : X) ∈ A ∩ B := fun t => ⟨(q t).2, h t ▸ (q' t).2⟩
      show _ = g (b' : X) * (g (a' : X))⁻¹
      rw [← ha, ← hb, eq_mul_inv_iff_mul_eq]
      rcases isPreconnected_iff_subset_of_disjoint.1
          (isPreconnected_range (continuous_subtype_val.comp q.continuous)) P M hP hM
          (range_subset_iff.2 fun t => hAB.le (hmem t))
          (eq_empty_of_forall_notMem fun z hz => disjoint_left.1 hd hz.2.1 hz.2.2) with hs | hs
      · have hin : ∀ t, (q t : X) ∈ P := fun t => hs (mem_range_self t)
        have ha' : (a : X) ∈ P := by simpa using hin 0
        have hb' : (b : X) ∈ P := by simpa using hin 1
        simp only [g, dif_pos ha', dif_pos hb']
        exact hloc hPA ⟨p, hp⟩ (a := ⟨a, ha'⟩) (b := ⟨b, hb'⟩)
          { toFun := fun t => ⟨q t, hin t⟩
            continuous_toFun := (continuous_subtype_val.comp q.continuous).subtype_mk _
            source' := Subtype.ext (congrArg Subtype.val q.source :)
            target' := Subtype.ext (congrArg Subtype.val q.target :) }
      · have hin : ∀ t, (q t : X) ∈ M := fun t => hs (mem_range_self t)
        have ha' : (a : X) ∈ M := by simpa using hin 0
        have hb' : (b : X) ∈ M := by simpa using hin 1
        simp only [g, dif_neg (disjoint_right.1 hd ha'), dif_neg (disjoint_right.1 hd hb'),
          dif_pos ha', dif_pos hb', ← mul_assoc]
        exact congrArg (· * ε) (hloc hMA ⟨m, hm⟩ (a := ⟨a, ha'⟩) (b := ⟨b, hb'⟩)
          { toFun := fun t => ⟨q t, hin t⟩
            continuous_toFun := (continuous_subtype_val.comp q.continuous).subtype_mk _
            source' := Subtype.ext (congrArg Subtype.val q.source :)
            target' := Subtype.ext (congrArg Subtype.val q.target :) }))
  refine ⟨Ψ, hΨ, hΨA, fun a b γ ha hb => ?_⟩
  have h1 : g p = 1 := by
    simp only [g, dif_pos hp]
    rw [← hrefl ⟨p, hPA hp⟩]
    exact congrArg (Φ _ _) (Path.Homotopic.Quotient.eq.2
      ((SimplyConnectedSpace.paths_homotopic _ (Path.refl _)).map ⟨_, continuous_inclusion hPA⟩))
  have h2 : g m = ε := by
    simp only [g, dif_neg (disjoint_right.1 hd hm), dif_pos hm]
    rw [show Φ _ _ (mk ((PathConnectedSpace.somePath (⟨m, hm⟩ : M) ⟨m, hm⟩).map
        (continuous_inclusion hMA))) = 1 from ?_, one_mul]
    rw [← hrefl ⟨m, hMA hm⟩]
    exact congrArg (Φ _ _) (Path.Homotopic.Quotient.eq.2
      ((SimplyConnectedSpace.paths_homotopic _ (Path.refl _)).map ⟨_, continuous_inclusion hMA⟩))
  rw [hΨB, ha, hb, h1, h2, inv_one, mul_one]

end Canon

end
