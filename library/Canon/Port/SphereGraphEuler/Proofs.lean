/-
Euler's formula for graphs in the sphere: proof.
-/
import Canon.Lemmas.SphereArcs.Euler
import Canon.Lemmas.Surface.EmbeddedSphereGraph.Count
import Canon.Port.SphereGraphEuler.Statements

/-!
# Euler's formula for graphs in the sphere: proof

The graph with the middles of its edges is a system of arcs between points, so the complement has
Euler characteristic `2 - |V| + |D|/2`, the sum over the faces.  A face of characteristic one has
connected complement, hence connected frontier, so it is at one part of the graph only, and in
the graph on that part Euler's inequality leaves room for one boundary walk only.
-/

noncomputable section

open Set Metric Function AlgebraicTopology

namespace Surface.EmbeddedSphereGraph

universe u v

/-- Euler's formula for graphs in the sphere.

Route: Mayer–Vietoris over the arcs gives the Euler characteristics
(`SphereArcs.ArcSystem.eulerCharacteristic_compl_carrier`); a face of characteristic one has
connected frontier, and `sameCycle_of_connected` applies to the part of the graph there. -/
theorem exists_eulerChar_proved {V : Type u} {D : Type v} [Finite V] [Nonempty V] [Finite D]
    (G : EmbeddedSphereGraph V D) (hbase : Function.Surjective G.base) (hF : G.faces.Finite) :
    (∀ R ∈ G.faces, eulerCharacteristic ↥R ≤ 1) ∧
      2 * (Nat.card V : ℤ) - Nat.card D + 2 * ∑ R ∈ hF.toFinset, eulerCharacteristic ↥R = 4 ∧
      (∀ R ∈ G.faces, eulerCharacteristic ↥R = 1 → IsConnected Rᶜ) ∧
      ∀ d d', eulerCharacteristic ↥(G.face d) = 1 → G.face d' = G.face d →
        G.faceStep.SameCycle d d' := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite D
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨d₀, -⟩ := hbase v₀
  obtain ⟨A, hA, hcard⟩ := G.exists_half
  set T := G.arcSystem A hA d₀
  have hcar := G.carrier_arcSystem A hA d₀
  obtain ⟨hH, hχ⟩ := T.eulerCharacteristic_compl_carrier (x := G.node A) (fun _ => rfl) Finset.univ
  rw [hcar] at hH hχ
  obtain ⟨hfin, hsum⟩ := SphereArcs.exists_eulerCharacteristic_regions G.isClosed_carrier
    (S := hF.toFinset) hF.coe_toFinset hH
  have hface : ∀ {R}, R ∈ G.faces → IsOpen R ∧ IsConnected R ∧ IsHomologyFinite ↥R 2 := by
    intro R hR
    refine ⟨?_, ?_, hfin R (hF.mem_toFinset.2 hR)⟩ <;> obtain ⟨x, hx, rfl⟩ := hR
    · exact @IsOpen.connectedComponentIn _ _ SphereArcs.locallyConnectedSpace_S2 _ _
        G.isClosed_carrier.isOpen_compl
    · exact isConnected_connectedComponentIn_iff.2 hx
  have hcompl : ∀ {R}, R ∈ G.faces → eulerCharacteristic ↥R = 1 → IsPreconnected Rᶜ :=
    fun hR he => SphereArcs.isPreconnected_compl_of_eulerCharacteristic_eq_one (hface hR).1
      (hface hR).2.1 (hface hR).2.2 he
  refine ⟨fun R hR => SphereArcs.eulerCharacteristic_le_one (hface hR).1 (hface hR).2.1
    (hface hR).2.2, ?_, fun R hR he => ⟨⟨G.chart v₀ 0, fun h => ?_⟩, hcompl hR he⟩,
    fun d d' he hdd' => ?_⟩
  · rw [hsum, Fintype.card_sum, Finset.card_univ] at hχ
    simp only [Nat.card_eq_fintype_card] at hcard ⊢
    push_cast at hχ
    have hcard' : 2 * (Fintype.card A : ℤ) = Fintype.card D := mod_cast hcard
    linarith
  · obtain ⟨x, -, rfl⟩ := hR
    exact connectedComponentIn_subset _ _ h (Or.inl ⟨v₀, rfl⟩)
  · obtain ⟨f, S, -, hf, hpre, -, -⟩ := G.exists_count A hA hcard d₀
    have hflip : ∀ d, f (Sum.inl (G.base (G.flip d))) = f (Sum.inl (G.base d)) := fun d => by
      rw [hf, hf, G.chosen_flip]
    have hpart : ∀ d, f (Sum.inl (G.base d)) ∈ T.touched f Finset.univ (G.face d) := fun d =>
      T.mem_touched (G.vertex_mem_closure_face d)
        (Or.inl (mem_biUnion (x := (Sum.inl (G.base d) : V ⊕ A)) rfl rfl))
    have hlab : ∀ e ∈ (Finset.univ : Finset D), f (T.first e) = f (T.last e) := fun e _ => hf e
    obtain ⟨hRo, hRc, -⟩ := hface (G.face_mem_faces d)
    have hfr := SphereArcs.isPreconnected_frontier hRo hRc (hcompl (G.face_mem_faces d) he)
    have hsub : frontier (G.face d) ⊆ T.carrier Finset.univ := by
      rw [hcar, hRo.frontier_eq]
      rintro z ⟨hz, hz'⟩
      by_contra hzc
      rw [G.face_eq] at hz hz'
      exact hz' (@SphereArcs.closure_connectedComponentIn_inter_subset _ _
        SphereArcs.locallyConnectedSpace_S2 _ G.isClosed_carrier.isOpen_compl (G.midSector d) z
        ⟨hz, hzc⟩)
    have hone : (T.touched f Finset.univ (G.face d)).card ≤ 1 := by
      have hfront : ∀ {r}, r ∈ T.touched f Finset.univ (G.face d) →
          ∃ z, z ∈ frontier (G.face d) ∧ z ∈ T.part f Finset.univ r := fun hr => by
        simp only [SphereArcs.ArcSystem.touched, Finset.mem_filter] at hr
        obtain ⟨-, z, hz, hzp⟩ := hr
        refine ⟨z, ?_, hzp⟩
        rw [hRo.frontier_eq]
        exact ⟨hz, fun hzR => G.face_subset d hzR
          (hcar ▸ T.part_subset_carrier f _ _ hzp)⟩
      refine Finset.card_le_one.2 fun p hp q hq => by_contra fun hne => ?_
      obtain ⟨z, hz, hzp⟩ := hfront hp
      obtain ⟨w, hw, hwq⟩ := hfront hq
      obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hfr _ _
        (T.isClosed_part f Finset.univ p)
        ((Set.toFinite {r | r ≠ p}).isClosed_biUnion fun r _ => T.isClosed_part f Finset.univ r)
        (fun y hy => by
          obtain ⟨v, hv⟩ := T.exists_mem_part f (hsub hy)
          by_cases h : f v = p
          exacts [Or.inl (h ▸ hv), Or.inr (mem_biUnion (show f v ∈ {r | r ≠ p} from h) hv)])
        ⟨z, hz, hzp⟩ ⟨w, hw, mem_biUnion (show q ∈ {r | r ≠ p} from Ne.symm hne) hwq⟩
      obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.1 hy'
      exact (T.disjoint_part hlab (Ne.symm hr)).ne_of_mem hy hyr rfl
    set q := f (Sum.inl (G.base d))
    have hq : f (Sum.inl (G.base d')) = q :=
      Finset.card_le_one.1 hone _ (hdd' ▸ hpart d') _ (hpart d)
    let P : V → Prop := fun v => f (Sum.inl v) = q
    have hP : ∀ a, P (G.base a) → P (G.base (G.flip a)) := fun a ha => (hflip a).trans ha
    set H := G.restrict P hP
    have : Nonempty {v // P v} := ⟨⟨G.base d, rfl⟩⟩
    have hbaseH : Surjective H.base := by
      rintro ⟨v, hv⟩
      obtain ⟨a, rfl⟩ := hbase v
      exact ⟨⟨a, hv⟩, rfl⟩
    have hconn : ∀ r : Setoid {a // P (G.base a)}, (∀ x, r x (H.rotation.symm x)) →
        (∀ x, r x (H.flip x)) → ∀ x y, r x y := by
      intro r hrot hrflip
      have hsame : ∀ {a b : {a // P (G.base a)}}, G.base a = G.base b → r a b := fun {a b} hab => by
        refine Equiv.Perm.sameCycle_setoid_le (τ := H.rotation) (fun x => r.symm ?_)
          (H.sameCycle_of_base_eq (Subtype.ext hab))
        simpa using hrot (H.rotation x)
      suffices ∀ x, r ⟨d, rfl⟩ x from fun x y => r.trans (r.symm (this x)) (this y)
      by_contra! hno
      obtain ⟨a, ha⟩ := hno
      -- the vertices reached from the dart would be a part of their own
      let Q : V → Prop := fun v => ∃ b : {b // P (G.base b)}, G.base b = v ∧ r ⟨d, rfl⟩ b
      have hQflip : ∀ e, Q (G.base e) → Q (G.base (G.flip e)) := by
        rintro e ⟨b, hb, hb'⟩
        have he : P (G.base e) := hb ▸ b.2
        exact ⟨H.flip ⟨e, he⟩, rfl, r.trans hb' (r.trans (hsame hb) (hrflip _))⟩
      have hQiff : ∀ e, Q (G.base (G.flip e)) ↔ Q (G.base e) := fun e =>
        ⟨fun h => G.flip_flip e ▸ hQflip _ h, hQflip e⟩
      let Q' : V ⊕ A → Prop := Sum.elim Q fun h => Q (G.base h)
      have hQd : Q (G.base d) := ⟨⟨d, rfl⟩, rfl, r.refl _⟩
      have hQa : ¬ Q (G.base a) := fun ⟨b, hb, hb'⟩ => ha (r.trans hb' (hsame hb))
      let f' : V ⊕ A → V ⊕ A := fun x =>
        if Q' x then Sum.inl (G.base d) else Sum.inl (G.base a)
      have hf' : ∀ e ∈ (Finset.univ : Finset D), f' (T.first e) = f' (T.last e) := fun e _ => by
        have hiff : Q (G.base e) ↔ Q (G.base (G.chosen A hA e : D)) := by
          unfold chosen
          split_ifs
          · rfl
          · exact (hQiff e).symm
        exact if_congr hiff rfl rfl
      have hne : (Sum.inl (G.base d) : V ⊕ A) ≠ Sum.inl (G.base a) := fun h =>
        hQa (Sum.inl_injective h ▸ hQd)
      have hpiece : ∀ (g : V ⊕ A → V ⊕ A) v, G.chart v 0 ∈
          T.part g Finset.univ (g (Sum.inl v)) := fun g v =>
        Or.inl (mem_biUnion (x := (Sum.inl v : V ⊕ A)) rfl rfl)
      obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 (hpre q) _ _
        (T.isClosed_part f' Finset.univ (Sum.inl (G.base d)))
        (T.isClosed_part f' Finset.univ (Sum.inl (G.base a)))
        (fun x hx => by
          obtain ⟨v, hv⟩ := T.exists_mem_part f' (T.part_subset_carrier _ _ _ hx)
          by_cases h : Q' v <;> simp only [f', h, if_true, if_false] at hv
          exacts [Or.inl hv, Or.inr hv])
        ⟨_, hpiece f (G.base d), by simpa [f', Q', hQd] using hpiece f' (G.base d)⟩
        ⟨_, a.2 ▸ hpiece f (G.base a), by simpa [f', Q', hQa] using hpiece f' (G.base a)⟩
      exact (T.disjoint_part hf' hne).ne_of_mem hx hx' rfl
    have hsec : H.face ⟨d, rfl⟩ = H.face ⟨d', hq⟩ := by
      have h1 := G.face_subset_restrict (hP := hP) ⟨d, rfl⟩
        (G.face_eq d ▸ mem_connectedComponentIn (G.midSector_notMem d))
      have h2 := G.face_subset_restrict (hP := hP) ⟨d', hq⟩
        (hdd' ▸ G.face_eq d ▸ mem_connectedComponentIn (G.midSector_notMem d))
      rw [H.face_eq_of_mem h1, H.face_eq_of_mem h2]
    obtain ⟨n, hn⟩ := (H.sameCycle_of_connected hbaseH hconn hsec).exists_nat_pow_eq
    refine ⟨n, ?_⟩
    rw [zpow_natCast]
    have hval : ∀ (k : ℕ) (b : {b // P (G.base b)}),
        ((H.faceStep ^ k) b : D) = (G.faceStep ^ k) b := fun k b => by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
        rfl
    rw [← hval n ⟨d, rfl⟩, hn]

end Surface.EmbeddedSphereGraph

end
