/-
Absorbing vertices into a link of edges.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.LinkedWeights
import Canon.QuantumHyperbolic.StateSum.Proofs.TriangleMove
import Canon.QuantumHyperbolic.StateSum.Proofs.StellarWeights
import Canon.QuantumHyperbolic.StateSum.Proofs.SphereLinks

/-!
# Absorbing vertices into a link of edges

A triangle move puts a free vertex on the link. A vertex next to the link is reached along the
link of a vertex on it: each edge met on the way is subdivided and its new middle is put on the
link at once, so that one round leaves one free vertex fewer, and in the end there is none.

## Main results

* `QuantumHyperbolic.exists_hamiltonian_isLinkEdges`
-/

noncomputable section

open Set
open Manifold3

namespace QuantumHyperbolic

variable {M : Type*} [TopologicalSpace M] {W : Weights M ℕ} {H : Finset (Finset ℕ)} {L : Set M}

/-- The vertices on none of the chosen edges. -/
def freeVertices (hfin : W.faces.Finite) (H : Finset (Finset ℕ)) : Finset ℕ :=
  (hfin.toFinset.biUnion id).filter fun u => ∀ e ∈ H, u ∉ e

/-- A free vertex is a vertex on none of the chosen edges. -/
theorem mem_freeVertices {hfin : W.faces.Finite} {u : ℕ} :
    u ∈ freeVertices hfin H ↔ {u} ∈ W.faces ∧ ∀ e ∈ H, u ∉ e := by
  simp only [freeVertices, Finset.mem_filter, Finset.mem_biUnion, Set.Finite.mem_toFinset, id]
  exact and_congr_left fun _ => ⟨fun ⟨s, hs, hu⟩ => W.mono s hs _
    (Finset.singleton_subset_iff.2 hu) (Finset.singleton_nonempty u),
    fun h => ⟨_, h, Finset.mem_singleton_self u⟩⟩

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A free vertex of a triangle on an edge of the link is put on the link by a triangle move. -/
theorem IsLinkEdges.exists_absorb (hH : IsLinkEdges W H L) (P : VertexMaps W)
    (hfin : W.faces.Finite) {a b m : ℕ} (hab : {a, b} ∈ H) (ht : {a, b, m} ∈ W.faces)
    (hm : ∀ e ∈ H, m ∉ e) :
    ∃ (W' : Weights M ℕ) (_ : VertexMaps W') (H' : Finset (Finset ℕ)) (hfin' : W'.faces.Finite),
      IsLinkEdges W' H' L ∧ W'.faces = W.faces ∧ {a, m} ∈ H' ∧
        freeVertices hfin' H' = (freeVertices hfin H).erase m := by
  have hne : a ≠ b := fun h => by
    have := hH.card_eq_two _ hab
    simp [h] at this
  have ham : a ≠ m := fun h => hm _ hab (by simp [h])
  have hbm : b ≠ m := fun h => hm _ hab (by simp [h])
  obtain ⟨Φ, hΦ, hfix⟩ := P.exists_triangleMove hne ham hbm ht
  have hamf : ({a, m} : Finset ℕ) ∈ W.faces :=
    W.mono _ ht _ (by intro x; simp; tauto) (Finset.insert_nonempty _ _)
  have hmbf : ({m, b} : Finset ℕ) ∈ W.faces :=
    W.mono _ ht _ (by intro x; simp; tauto) (Finset.insert_nonempty _ _)
  set H' : Finset (Finset ℕ) := insert {a, m} (insert {m, b} (H.erase {a, b}))
  have hfix' : ∀ e ∈ H.erase {a, b}, ∀ p ∈ W.closedFace e, Φ p = p := fun e he => by
    obtain ⟨he', heH⟩ := Finset.mem_erase.1 he
    exact hfix e (hH.mem_faces e heH) (hH.card_eq_two e heH).le (hm e heH) he'
  refine ⟨W.comap Φ, P.comap Φ, H', hfin, ⟨?_, ?_, fun x => ?_, ?_⟩, rfl,
    Finset.mem_insert_self _ _, ?_⟩
  · simp only [H', Finset.forall_mem_insert]
    exact ⟨hamf, hmbf, fun e he => hH.mem_faces e (Finset.mem_of_mem_erase he)⟩
  · simp only [H', Finset.forall_mem_insert]
    exact ⟨Finset.card_pair ham, Finset.card_pair hbm.symm,
      fun e he => hH.card_eq_two e (Finset.mem_of_mem_erase he)⟩
  · have h1 : ({a, m} : Finset ℕ) ∉ insert {m, b} (H.erase {a, b}) := by
      simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      exact ⟨fun h => hne (by
        have := h ▸ Finset.mem_insert_self a _
        simpa [ham] using this), fun _ h => hm _ h (by simp)⟩
    have h2 : ({m, b} : Finset ℕ) ∉ H.erase {a, b} := fun h =>
      hm _ (Finset.mem_of_mem_erase h) (Finset.mem_insert_self m _)
    have hdec : (H.filter (x ∈ ·)).card = ((H.erase {a, b}).filter (x ∈ ·)).card +
        if x = a ∨ x = b then 1 else 0 := by
      conv_lhs => rw [← Finset.insert_erase hab]
      rw [Finset.filter_insert]
      by_cases hx : x = a ∨ x = b
      · rw [if_pos (by simpa using hx), if_pos hx, Finset.card_insert_of_notMem (by simp)]
      · rw [if_neg (by simpa using hx), if_neg hx, add_zero]
    have hnew : (H'.filter (x ∈ ·)).card = ((H.erase {a, b}).filter (x ∈ ·)).card +
        (if x = m ∨ x = b then 1 else 0) + if x = a ∨ x = m then 1 else 0 := by
      simp only [H', Finset.filter_insert, Finset.mem_insert, Finset.mem_singleton]
      by_cases hx : x = a ∨ x = m <;> by_cases hy : x = m ∨ x = b <;>
        simp [hx, hy, Finset.card_insert_of_notMem, h2, Finset.mem_filter] <;>
        simp_all
    rcases eq_or_ne x m with rfl | hxm
    · have h0 : ((H.erase {a, b}).filter (x ∈ ·)).card = 0 :=
        Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun e he =>
          hm e (Finset.mem_of_mem_erase he))
      exact Or.inr (by simp [hnew, h0])
    · have := hH.degree x
      have hsame : (H'.filter (x ∈ ·)).card = (H.filter (x ∈ ·)).card := by
        rw [hnew, hdec]
        rcases eq_or_ne x a with rfl | hxa
        · simp [hxm, hne]
        · simp [hxm, hxa]
      rwa [hsame]
  · rw [← Φ.preimage_image L, ← hH.iUnion_eq, image_iUnion₂]
    simp only [H', Finset.set_biUnion_insert, Weights.closedFace_comap, ← preimage_iUnion₂,
      ← preimage_union]
    congr 1
    conv_rhs => rw [← Finset.insert_erase hab, Finset.set_biUnion_insert, hΦ, union_assoc]
    congr 2
    exact iUnion₂_congr fun e he =>
      ((show EqOn Φ id (W.closedFace e) from hfix' e he).image_eq.trans (image_id _)).symm
  · ext x
    refine (mem_freeVertices (W := W.comap Φ) (hfin := hfin)).trans ?_
    rw [Finset.mem_erase, mem_freeVertices]
    simp only [H', Finset.forall_mem_insert, Finset.mem_erase]
    show ({x} ∈ W.faces ∧ _) ↔ _
    constructor
    · rintro ⟨hx, hxam, hxmb, hrest⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxam hxmb
      refine ⟨hxam.2, hx, fun e he hxe => ?_⟩
      rcases eq_or_ne e {a, b} with rfl | hne'
      · simp [hxam.1, hxmb.2] at hxe
      · exact hrest e ⟨hne', he⟩ hxe
    · rintro ⟨hxm, hx, hfree⟩
      have hxab := hfree _ hab
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxab
      exact ⟨hx, by simp [hxab.1, hxm], by simp [hxab.2, hxm], fun e he => hfree e he.2⟩

/-- Along a walk in the link of a vertex of the link, from a neighbour on the link to a free
vertex, one free vertex is lost. -/
theorem exists_absorb_walk (n : ℕ) : ∀ (W : Weights M ℕ) (_ : VertexMaps W)
    (H : Finset (Finset ℕ)) (hfin : W.faces.Finite) (_ : IsLinkEdges W H L) (a : ℕ)
    (f : ℕ → ℕ), (∀ i ≤ n, f i ≠ a) → {a, f 0} ∈ H →
    (∀ i < n, {a, f i, f (i + 1)} ∈ W.faces) → f n ∈ freeVertices hfin H →
    ∃ (W' : Weights M ℕ) (_ : VertexMaps W') (H' : Finset (Finset ℕ)) (hfin' : W'.faces.Finite),
      IsLinkEdges W' H' L ∧
        (freeVertices hfin' H').card < (freeVertices hfin H).card := by
  induction n with
  | zero =>
    intro W _ H hfin _ a f _ h0 _ hn
    exact absurd (by simp) ((mem_freeVertices.1 hn).2 _ h0)
  | succ n ih =>
    intro W P H hfin hH a f hfa h0 hstep hn
    have htri := hstep 0 n.succ_pos
    by_cases hfree : ∀ e ∈ H, f 1 ∉ e
    · obtain ⟨W', P', H', hfin', hH', -, -, hfr⟩ := hH.exists_absorb P hfin h0 htri hfree
      refine ⟨W', P', H', hfin', hH', hfr ▸ Finset.card_erase_lt_of_mem ?_⟩
      exact mem_freeVertices.2 ⟨W.mono _ htri _ (by simp) (Finset.singleton_nonempty _), hfree⟩
    have hshift : ∀ i ≤ n, f (i + 1) ≠ a := fun i hi => hfa _ (Nat.succ_le_succ hi)
    by_cases h1 : {a, f 1} ∈ H
    · exact ih W P H hfin hH a (fun i => f (i + 1)) hshift h1
        (fun i hi => hstep (i + 1) (Nat.succ_lt_succ hi)) hn
    have hf01 : f 0 ≠ f 1 := fun h => h1 (h ▸ h0)
    have hfna : f n.succ ≠ f 1 := fun h => hfree (h ▸ (mem_freeVertices.1 hn).2)
    obtain ⟨c, hc⟩ : ∃ c, c ∉ hfin.toFinset.biUnion id := Infinite.exists_notMem_finset _
    have hcf : ∀ s ∈ W.faces, c ∉ s := fun s hs hcs =>
      hc (Finset.mem_biUnion.2 ⟨s, hfin.mem_toFinset.2 hs, hcs⟩)
    have haxf : ({a, f 1} : Finset ℕ) ∈ W.faces :=
      W.mono _ htri _ (by intro x; simp; tauto) (Finset.insert_nonempty _ _)
    have hax : a ≠ f 1 := (hfa 1 (by omega)).symm
    have hca : c ≠ a := fun h => hcf _ haxf (by simp [h])
    obtain ⟨W₁, P₁, hW₁, hfinW₁, hface⟩ := P.exists_stellar hax haxf
      (fun h => hcf _ h (Finset.mem_singleton_self c))
    have hfin₁ := hfinW₁ hfin
    have hkeep : ∀ e ∈ H, ¬ ({a, f 1} : Finset ℕ) ⊆ e := fun e he h => h1 (by
      rwa [Finset.eq_of_subset_of_card_le h (by rw [hH.card_eq_two e he, Finset.card_pair hax])])
    have hH₁ : IsLinkEdges W₁ H L :=
      ⟨fun e he => (hW₁ e).2 (Or.inl ⟨hH.mem_faces e he, hkeep e he⟩), hH.card_eq_two, hH.degree,
        by rw [← hH.iUnion_eq]; exact iUnion₂_congr fun e he =>
          hface e (hH.mem_faces e he) (hkeep e he)⟩
    have hnew : ∀ x y : ℕ, c ≠ x → c ≠ y → ¬ (x = f 1 ∨ y = f 1) → x ≠ a → y ≠ a →
        {a, x, y} ∈ W.faces → ({a, x, y} : Finset ℕ) ∈ W₁.faces := fun x y _ _ hxy _ _ hf =>
      (hW₁ _).2 (Or.inl ⟨hf, fun h => by
        have := h (show f 1 ∈ ({a, f 1} : Finset ℕ) by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton, hax.symm, false_or] at this
        exact hxy (this.imp Eq.symm Eq.symm)⟩)
    have hcone : ∀ x : ℕ, x ≠ f 1 → {a, f 1, x} ∈ W.faces →
        ({a, c, x} : Finset ℕ) ∈ W₁.faces := fun x hx hf => by
      have hcx : c ≠ x := fun h => hcf _ hf (by simp [h])
      have her : ({a, c, x} : Finset ℕ).erase c = {a, x} := by
        ext y; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · tauto
        · rintro (rfl | rfl)
          exacts [⟨hca.symm, Or.inl rfl⟩, ⟨hcx.symm, Or.inr (Or.inr rfl)⟩]
      refine (hW₁ _).2 (Or.inr ⟨by simp, ?_, ?_⟩)
      · rw [her]
        intro h
        have := h (show f 1 ∈ ({a, f 1} : Finset ℕ) by simp)
        simp [hax.symm, hx.symm] at this
      · rw [her]
        convert hf using 1
        ext y
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
    have hc₁ : ∀ e ∈ H, c ∉ e := fun e he => hcf e (hH.mem_faces e he)
    have htri₁ : ({a, f 0, c} : Finset ℕ) ∈ W₁.faces := by
      rw [show ({a, f 0, c} : Finset ℕ) = {a, c, f 0} by rw [Finset.pair_comm]]
      exact hcone (f 0) hf01 (by rwa [Finset.pair_comm (f 0) (f 1)] at htri)
    obtain ⟨W₂, P₂, H₂, hfin₂, hH₂, hf₂, hac, hfr₂⟩ := hH₁.exists_absorb P₁ hfin₁ h0 htri₁ hc₁
    -- the vertices met afterwards, the subdivided one replaced by the middle
    let g : ℕ → ℕ := fun i => if f (i + 1) = f 1 then c else f (i + 1)
    have hfree_eq : freeVertices hfin₂ H₂ = freeVertices hfin H := by
      ext x
      rw [hfr₂, Finset.mem_erase, mem_freeVertices, mem_freeVertices]
      constructor
      · rintro ⟨hxc, hx, hx'⟩
        rcases (hW₁ _).1 hx with ⟨h, -⟩ | ⟨h, -⟩
        · exact ⟨h, hx'⟩
        · exact absurd (Finset.mem_singleton.1 h).symm hxc
      · rintro ⟨hx, hx'⟩
        exact ⟨fun h => hcf _ hx (by simp [h]), (hW₁ _).2 (Or.inl ⟨hx, fun h => hax (by
          have h1 := h (Finset.mem_insert_self a _)
          have h2 := h (show f 1 ∈ ({a, f 1} : Finset ℕ) by simp)
          simp only [Finset.mem_singleton] at h1 h2
          exact h1.trans h2.symm)⟩), hx'⟩
    obtain ⟨W', P', H', hfin', hH', hlt⟩ := ih W₂ P₂ H₂ hfin₂ hH₂ a g
      (fun i hi => by
        simp only [g]
        split_ifs
        exacts [hca, hshift i hi])
      (by simpa [g] using hac)
      (fun i hi => by
        rw [hf₂]
        have hf := hstep (i + 1) (Nat.succ_lt_succ hi)
        have hcx : ∀ y ∈ ({a, f (i + 1), f (i + 1 + 1)} : Finset ℕ), c ≠ y :=
          fun y hy h => hcf _ hf (h ▸ hy)
        simp only [g]
        split_ifs with hp hq hq
        · rw [Finset.pair_eq_singleton]
          refine (hW₁ _).2 (Or.inr ⟨by simp, ?_, ?_⟩)
          · intro h
            have := h (show f 1 ∈ ({a, f 1} : Finset ℕ) by simp)
            simp [hax.symm] at this
          · convert haxf using 1
            ext y
            simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
            tauto
        · exact hcone _ hq (hp ▸ hf)
        · rw [Finset.pair_comm]
          exact hcone _ hp (by rw [Finset.pair_comm]; exact hq ▸ hf)
        · exact hnew _ _ (hcx _ (by simp)) (hcx _ (by simp)) (not_or.2 ⟨hp, hq⟩)
            (hshift i hi.le) (hshift (i + 1) hi) hf)
      (by rw [hfree_eq]; simpa [g, hfna] using hn)
    exact ⟨W', P', H', hfin', hH', hfree_eq ▸ hlt⟩

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Vertices next to one of the link have a walk in its link to a neighbour on the link. -/
theorem exists_walk {T : Finset (Finset ℕ)} (hT : ∀ t, t ∈ T ↔ t ∈ W.faces ∧ t.card = 4)
    {a x y : ℕ} (hxa : x ≠ a) (hya : y ≠ a) {t t' : Finset ℕ} (ht : t ∈ T) (hat : a ∈ t)
    (hx : x ∈ t) (hy : y ∈ t')
    (hc : Relation.ReflTransGen
      (fun s s' => s ∈ T ∧ s' ∈ T ∧ a ∈ s ∩ s' ∧ 3 ≤ (s ∩ s').card) t t') :
    ∃ (n : ℕ) (f : ℕ → ℕ), f 0 = x ∧ f n = y ∧ (∀ i ≤ n, f i ≠ a) ∧
      ∀ i < n, {a, f i, f (i + 1)} ∈ W.faces := by
  have hface : ∀ s ∈ T, ∀ u ∈ s, ∀ v ∈ s, a ∈ s → ({a, u, v} : Finset ℕ) ∈ W.faces :=
    fun s hs u hu v hv ha => W.mono s ((hT s).1 hs).1 _
      (by simp [Finset.insert_subset_iff, hu, hv, ha]) (Finset.insert_nonempty _ _)
  induction hc generalizing y with
  | refl =>
    exact ⟨1, fun i => if i = 0 then x else y, rfl, rfl,
      fun i _ => by simp only; split_ifs <;> assumption,
      fun i hi => by obtain rfl : i = 0 := (by omega); simpa using hface t ht x hx y hy hat⟩
  | @tail s s' _ hss ih =>
    obtain ⟨hs, hs', has, hcard⟩ := hss
    obtain ⟨z, hz, hza⟩ := Finset.exists_mem_ne (show 1 < (s ∩ s').card by omega) a
    obtain ⟨n, f, hf0, hfn, hfa, hfs⟩ := ih hza (Finset.mem_inter.1 hz).1
    refine ⟨n + 1, fun i => if i ≤ n then f i else y, by simp [hf0], by simp, fun i _ => ?_,
      fun i hi => ?_⟩
    · simp only
      split_ifs with h
      exacts [hfa i h, hya]
    · simp only [show i ≤ n by omega, if_true]
      split_ifs with h
      · exact hfs i (by omega)
      · obtain rfl : i = n := by omega
        rw [hfn]
        exact hface s' hs' z (Finset.mem_inter.1 hz).2 y hy (Finset.mem_inter.1 has).2

/-- A tame link in a closed connected oriented 3-manifold is a union of edges, two at every
vertex, of weights with vertex maps. -/
theorem exists_hamiltonian_isLinkEdges [ConnectedSpace M] (μ : TopManifold.ROrientation ℤ 3 M)
    (hL : L.Nonempty) {W : Weights M ℕ} (P : VertexMaps W) (hfin : W.faces.Finite)
    (hH : IsLinkEdges W H L) :
    ∃ (W' : Weights M ℕ) (_ : VertexMaps W') (H' : Finset (Finset ℕ)),
      W'.faces.Finite ∧ IsLinkEdges W' H' L ∧
        ∀ a, {a} ∈ W'.faces → (H'.filter (a ∈ ·)).card = 2 := by
  classical
  induction hN : (freeVertices hfin H).card using Nat.strong_induction_on
    generalizing W H with
  | _ N ih =>
  rcases (freeVertices hfin H).eq_empty_or_nonempty with h0 | ⟨u₀, hu₀⟩
  · refine ⟨W, P, H, hfin, hH, fun a ha => (hH.degree a).resolve_left fun h => ?_⟩
    refine Finset.notMem_empty a (h0 ▸ mem_freeVertices.2 ⟨ha, fun e he hae => ?_⟩)
    exact Finset.notMem_empty e (Finset.card_eq_zero.1 h ▸ Finset.mem_filter.2 ⟨he, hae⟩)
  -- some simplex has a free vertex and one on the link
  obtain ⟨s, hs, u, hu, a, ha, e₀, he₀, hae₀, huf⟩ : ∃ s ∈ W.faces, ∃ u ∈ s, ∃ a ∈ s, ∃ e ∈ H,
      a ∈ e ∧ u ∈ freeVertices hfin H := by
    by_contra! hno
    let A : Set M := ⋃ s ∈ {s ∈ W.faces | ∀ v ∈ s, v ∈ freeVertices hfin H}, W.closedFace s
    let B : Set M := ⋃ s ∈ {s ∈ W.faces | ∀ v ∈ s, v ∉ freeVertices hfin H}, W.closedFace s
    have hAc : IsClosed A := (hfin.subset fun s h => h.1).isClosed_biUnion
      fun s _ => Weights.isClosed_closedFace s
    have hBc : IsClosed B := (hfin.subset fun s h => h.1).isClosed_biUnion
      fun s _ => Weights.isClosed_closedFace s
    have hAB : univ ⊆ A ∪ B := fun p _ => by
      by_cases h : ∀ v ∈ W.carrier p, v ∈ freeVertices hfin H
      · exact Or.inl (mem_iUnion₂.2 ⟨_, ⟨W.carrier_mem p, h⟩, fun _ h => h⟩)
      · push Not at h
        obtain ⟨b, hb, hbf⟩ := h
        refine Or.inr (mem_iUnion₂.2 ⟨_, ⟨W.carrier_mem p, fun v hv hvf => ?_⟩, fun _ h => h⟩)
        have hbe : ∃ e ∈ H, b ∈ e := by
          by_contra! hh
          exact hbf (mem_freeVertices.2 ⟨W.mono _ (W.carrier_mem p) _
            (Finset.singleton_subset_iff.2 hb) (Finset.singleton_nonempty b), hh⟩)
        obtain ⟨e, he, hbe⟩ := hbe
        exact hno _ (W.carrier_mem p) v hv b hb e he hbe hvf
    have hA : A.Nonempty := by
      obtain ⟨p, hp⟩ := W.exists_point _ (mem_freeVertices.1 hu₀).1 (fun _ => 1) (by simp) (by simp)
      refine ⟨p, mem_iUnion₂.2 ⟨{u₀}, ⟨(mem_freeVertices.1 hu₀).1, by simpa using hu₀⟩,
        fun v hv => ?_⟩⟩
      by_contra h
      rw [W.mem_carrier, hp v, indicator_of_notMem (by simpa using h)] at hv
      exact lt_irrefl _ hv
    have hB : B.Nonempty := by
      obtain ⟨p, hp⟩ := hL
      rw [← hH.iUnion_eq] at hp
      obtain ⟨e, he, hpe⟩ := mem_iUnion₂.1 hp
      exact ⟨p, mem_iUnion₂.2 ⟨e, ⟨hH.mem_faces e he,
        fun v hv hvf => (mem_freeVertices.1 hvf).2 e he hv⟩, hpe⟩⟩
    obtain ⟨p, -, hpA, hpB⟩ := isPreconnected_closed_iff.1 isPreconnected_univ A B hAc hBc hAB
      (by simpa using hA) (by simpa using hB)
    obtain ⟨s, ⟨-, hsA⟩, hps⟩ := mem_iUnion₂.1 hpA
    obtain ⟨s', ⟨-, hsB⟩, hps'⟩ := mem_iUnion₂.1 hpB
    obtain ⟨v, hv⟩ := Weights.carrier_nonempty (W := W) p
    exact hsB v (hps' hv) (hsA v (hps hv))
  have hua : u ≠ a := fun h => (mem_freeVertices.1 huf).2 e₀ he₀ (h ▸ hae₀)
  obtain ⟨w, hwa, haw⟩ : ∃ w, w ≠ a ∧ ({a, w} : Finset ℕ) ∈ H := by
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (hH.card_eq_two e₀ he₀)
    rcases Finset.mem_insert.1 hae₀ with rfl | h
    · exact ⟨y, hxy.symm, he₀⟩
    · rw [Finset.mem_singleton] at h
      subst h
      exact ⟨x, hxy, by rwa [Finset.pair_comm]⟩
  have : Nonempty M := inferInstance
  set T := hfin.toFinset.filter fun t => t.card = 4
  have hT : ∀ t, t ∈ T ↔ t ∈ W.faces ∧ t.card = 4 := fun t => by simp [T]
  obtain ⟨-, hconn, -⟩ := exists_sphereLinks P hT μ hfin
  obtain ⟨t, ht, hwt, htc⟩ := P.exists_tetrahedron (hH.mem_faces _ haw)
  obtain ⟨t', ht', hut, htc'⟩ := P.exists_tetrahedron hs
  have hat : a ∈ t := hwt (Finset.mem_insert_self a _)
  obtain ⟨n, f, hf0, hfn, hfa, hfs⟩ := exists_walk hT hwa hua ((hT t).2 ⟨ht, htc⟩) hat
    (hwt (by simp)) (hut hu) (hconn a t ((hT t).2 ⟨ht, htc⟩) t' ((hT t').2 ⟨ht', htc'⟩) hat
      (hut ha))
  obtain ⟨W', P', H', hfin', hH', hlt⟩ := exists_absorb_walk n W P H hfin hH a f hfa
    (hf0.symm ▸ haw) hfs (hfn.symm ▸ huf)
  exact ih _ (hN ▸ hlt) P' hfin' hH' rfl

end QuantumHyperbolic

end
