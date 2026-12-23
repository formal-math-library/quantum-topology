import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Colour
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.StrandSpots

/-!
# Some strands of a normal diagram

Some loops and arcs of a diagram in normal position form a diagram in normal position, the
segments over them being its inverse image. Two embedded diagrams with one shadow have the same
shadows of strands.

## Main definitions

* `Canon.Skein.Tangle.select`

## Main results

* `Canon.SurfaceGluing.IsNormal.exists_isNormal_select`
* `Canon.Skein.Tangle.IsEmbeddedDiagram.exists_strandEquiv`
-/

noncomputable section

open Set Function
open scoped Manifold

namespace Canon

open Skein

variable {S : MarkedSurface}

namespace Skein.Tangle

variable (α : Tangle S.punctured) {n m : ℕ}

/-- The tangle of some loops and arcs of a tangle. -/
def select (f : Fin n → Fin α.numLoops) (g : Fin m → Fin α.numArcs) (hf : Injective f)
    (hg : Injective g) : Tangle S.punctured where
  numLoops := n
  numArcs := m
  loop := α.loop ∘ f
  arc := α.arc ∘ g
  isTangleBand :=
    { loops :=
        ⟨fun _ => α.isTangleBand.loops.smooth _, fun _ => α.isTangleBand.loops.periodic _,
          fun _ _ s t h => (α.isTangleBand.loops.injective _ _ s t h).imp (fun e => hf e) id,
          fun _ t => α.isTangleBand.loops.independent _ t⟩
      smooth := fun _ => α.isTangleBand.smooth _
      injective := fun _ _ s hs t ht h =>
        (α.isTangleBand.injective _ _ s hs t ht h).imp (fun e => hg e) id
      disjoint := fun _ _ => α.isTangleBand.disjoint _ _
      loop_height := fun _ => α.isTangleBand.loop_height _
      arc_height := fun _ => α.isTangleBand.arc_height _
      loop_interior := fun _ => α.isTangleBand.loop_interior _
      arc_interior := fun _ => α.isTangleBand.arc_interior _
      end_boundary := fun _ => α.isTangleBand.end_boundary _
      transverse := fun _ => α.isTangleBand.transverse _
      independent := fun _ => α.isTangleBand.independent _
      vertical := fun _ => α.isTangleBand.vertical _
      heights_ne := fun p q hne => α.isTangleBand.heights_ne (g p.1, p.2) (g q.1, q.2) fun e =>
        hne (Prod.ext (hg (congrArg Prod.fst e)) (congrArg Prod.snd e :)) }

variable {α} {f : Fin n → Fin α.numLoops} {g : Fin m → Fin α.numArcs} {hf : Injective f}
  {hg : Injective g}

/-- The framed points of the selected strands. -/
lemma mem_support_select_iff {x : FramedPoint S.punctured} :
    x ∈ (α.select f g hf hg).support ↔
      ∃ s, ∃ t ∈ times s, α.strands (Sum.map f g s) t = x := by
  constructor
  · rintro (hx | hx)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact ⟨.inl i, t, trivial, rfl⟩
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
      exact ⟨.inr i, t, ht, rfl⟩
  · rintro ⟨i | i, t, ht, rfl⟩
    exacts [.inl (mem_iUnion.2 ⟨i, t, rfl⟩), .inr (mem_iUnion.2 ⟨i, t, ht, rfl⟩)]

namespace IsEmbeddedDiagram

/-- Some strands of an embedded diagram are one. -/
lemma select (hd : α.IsEmbeddedDiagram) : (α.select f g hf hg).IsEmbeddedDiagram :=
  ⟨fun _ => hd.1 _, fun _ => hd.2.1 _,
    fun _ _ s t h => (hd.2.2.1 _ _ s t h).imp (fun e => hf e) id,
    fun _ _ => hd.2.2.2.1 _ _,
    fun _ _ s hs t ht h => (hd.2.2.2.2 _ _ s hs t ht h).imp (fun e => hg e) id⟩

/-- Two embedded diagrams with one shadow have the same shadows of strands, those of loops for
loops. -/
theorem exists_strandEquiv {γ : Tangle S.punctured} (hα : α.IsEmbeddedDiagram)
    (hγ : γ.IsEmbeddedDiagram) (h : Prod.fst '' γ.image = Prod.fst '' α.image) :
    ∃ κ : Fin γ.numLoops ⊕ Fin γ.numArcs ≃ Fin α.numLoops ⊕ Fin α.numArcs, ∀ s,
      strandPos α (κ s) '' times (κ s) = strandPos γ s '' times s ∧
        (κ s).isRight = s.isRight := by
  have hne : ∀ {δ : Tangle S.punctured} (s : Fin δ.numLoops ⊕ Fin δ.numArcs),
      (strandPos δ s '' times s).Nonempty := fun {δ} s => by
    rcases s with i | i
    exacts [⟨_, 0, trivial, rfl⟩, ⟨_, 0, left_mem_Icc.2 zero_le_one, rfl⟩]
  have hpc : ∀ {δ : Tangle S.punctured} (s : Fin δ.numLoops ⊕ Fin δ.numArcs),
      IsPreconnected (strandPos δ s '' times s) := fun {δ} s =>
    (IdealTriangulation.isPreconnected_times s).image _
      (contMDiffOn_strandPos (T := δ) s).continuousOn
  have hsub : ∀ {δ : Tangle S.punctured} (s : Fin δ.numLoops ⊕ Fin δ.numArcs),
      strandPos δ s '' times s ⊆ Prod.fst '' δ.image := fun {δ} s =>
    fun _ ⟨t, ht, e⟩ => Tangle.mem_fst_image_iff.2 ⟨s, t, ht, e⟩
  have key : ∀ {α γ : Tangle S.punctured}, α.IsEmbeddedDiagram → γ.IsEmbeddedDiagram →
      Prod.fst '' γ.image = Prod.fst '' α.image → ∀ s, ∃ r,
        strandPos α r '' times r = strandPos γ s '' times s := by
    intro α γ hα hγ h s
    obtain ⟨x, hx⟩ := hne s
    obtain ⟨r, t, ht, rfl⟩ := Tangle.mem_fst_image_iff.1 ((hsub s).trans h.subset hx)
    exact ⟨r, Subset.antisymm
      (hγ.subset_strandPos_image (hpc r) ((hsub r).trans h.symm.subset) ⟨t, ht, rfl⟩ hx)
      (hα.subset_strandPos_image (hpc s) ((hsub s).trans h.subset) hx ⟨t, ht, rfl⟩)⟩
  have huniq : ∀ {δ : Tangle S.punctured}, δ.IsEmbeddedDiagram → ∀ r r',
      strandPos δ r '' times r = strandPos δ r' '' times r' → r = r' := by
    intro δ hδ r r' e
    obtain ⟨x, hx⟩ := hne r
    obtain ⟨t, ht, rfl⟩ := id hx
    obtain ⟨t', ht', e'⟩ := e.subset hx
    exact (hδ.eq_of_strandPos_eq ht ht' e'.symm).1
  choose a ha using key hα hγ h
  choose b hb using key hγ hα h.symm
  refine ⟨⟨a, b, fun s => huniq hγ _ _ ((hb _).trans (ha s)),
    fun r => huniq hα _ _ ((ha _).trans (hb r))⟩, fun s => ⟨ha s, ?_⟩⟩
  -- exactly the arcs reach the boundary
  have hbd : ∀ {δ : Tangle S.punctured} (r : Fin δ.numLoops ⊕ Fin δ.numArcs),
      r.isRight = true ↔ ∃ x ∈ strandPos δ r '' times r, (𝓡∂ 2).IsBoundaryPoint x := by
    intro δ r
    rcases r with i | i
    · refine ⟨fun e => by simp at e, fun ⟨x, ⟨t, _, hxe⟩, hx⟩ => ?_⟩
      subst hxe
      exact absurd hx (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (δ.isTangleBand.loop_interior i t))
    · exact ⟨fun _ => ⟨_, ⟨_, endTime_mem false, rfl⟩, δ.isTangleBand.end_boundary i false⟩,
        fun _ => rfl⟩
  exact Bool.eq_iff_iff.2 (by rw [hbd, hbd, Equiv.coe_fn_mk, ha s])

end IsEmbeddedDiagram

end Skein.Tangle

namespace SurfaceGluing.IsNormal

variable {G : SurfaceGluing S} {Tp : ∀ k, IdealTriangulation (G.piece k)}
  {α : Tangle S.punctured} {β : ∀ k, Tangle (G.piece k).punctured} {n m : ℕ}
  {f : Fin n → Fin α.numLoops} {g : Fin m → Fin α.numArcs} {hf : Injective f} {hg : Injective g}

/-- **Some strands of a normal diagram are normal**: the segments over them form their inverse
image, as each segment lies over one strand. -/
theorem exists_isNormal_select (hn : G.IsNormal Tp α β) :
    ∃ β', G.IsNormal Tp (α.select f g hf hg) β' := by
  classical
  have hd := hn.isEmbeddedDiagram
  let P : ∀ k, Finset (Fin (β k).numArcs) := fun k => Finset.univ.filter fun j =>
    ∃ u ∈ Icc (0 : ℝ) 1, G.framedProj k ((β k).arc j u) ∈ (α.select f g hf hg).support
  let β' : ∀ k, Tangle (G.piece k).punctured := fun k =>
    (β k).select id (fun i => (P k).orderEmbOfFin rfl i) injective_id
      ((P k).orderEmbOfFin rfl).injective
  refine ⟨β', fun k => Set.ext fun x => ?_, hd.select, fun k => hn.numLoops_eq k,
    fun k i => hn.endEdge_ne k _⟩
  show x ∈ (β' k).support ↔ G.framedProj k x ∈ (α.select f g hf hg).support
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · rcases hx with hx | hx
    · obtain ⟨i, -⟩ := mem_iUnion.1 hx
      exact (Fin.cast (hn.numLoops_eq k) i).elim0
    obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hx
    set j := (P k).orderEmbOfFin rfl i
    obtain ⟨u₀, hu₀, h₀⟩ := (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem (P k) rfl i)).2
    obtain ⟨s, t₀, ht₀, e₀⟩ := Tangle.mem_support_select_iff.1 h₀
    have hK : IsPreconnected ((fun u => G.proj k ((β k).arc j u).proj.1) '' Icc 0 1) :=
      isPreconnected_Icc.image _ ((G.proj_contMDiff k).continuous.comp_continuousOn
        (contMDiffOn_strandPos (T := β k) (.inr j)).continuousOn)
    have hsub : (fun u => G.proj k ((β k).arc j u).proj.1) '' Icc 0 1 ⊆
        Prod.fst '' α.image := fun _ ⟨w, hw, e⟩ => e ▸ (hn.isPreimage.shadow_eq k).subset
      (Tangle.mem_fst_image_iff.2 ⟨.inr j, w, hw, rfl⟩)
    have hmem : G.proj k ((β k).arc j u₀).proj.1 ∈
        strandPos α (Sum.map f g s) '' times (Sum.map f g s) :=
      ⟨t₀, by rcases s with i | i <;> exact ht₀,
        congrArg (fun z : FramedPoint S.punctured => z.proj.1) e₀⟩
    obtain ⟨t, ht, et⟩ := hd.subset_strandPos_image hK hsub ⟨u₀, hu₀, rfl⟩ hmem ⟨u, hu, rfl⟩
    have hαj : G.framedProj k ((β k).arc j u) ∈ α.support :=
      (hn.isPreimage k).subset (.inr (mem_iUnion.2 ⟨j, u, hu, rfl⟩))
    obtain ⟨s', t', ht', e'⟩ : ∃ s', ∃ t' ∈ times s',
        α.strands s' t' = G.framedProj k ((β k).arc j u) := by
      rcases hαj with h | h
      · obtain ⟨i, t, e⟩ := mem_iUnion.1 h
        exact ⟨.inl i, t, trivial, e⟩
      · obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 h
        exact ⟨.inr i, t, ht, e⟩
    obtain ⟨rfl, M, hM, rfl⟩ := hd.eq_of_strandPos_eq ht ht'
      (et.trans (congrArg (fun z : FramedPoint S.punctured => z.proj.1) e').symm)
    exact Tangle.mem_support_select_iff.2
      ⟨s, t + M, by rcases s with i | i <;> exact ht', e'⟩
  · obtain ⟨s, t, ht, e⟩ := Tangle.mem_support_select_iff.1 hx
    have hxβ : x ∈ (β k).support := by
      refine (hn.isPreimage k).superset ?_
      show G.framedProj k x ∈ α.support
      rw [← e]
      rcases s with i | i
      exacts [.inl (mem_iUnion.2 ⟨f i, t, rfl⟩), .inr (mem_iUnion.2 ⟨g i, t, ht, rfl⟩)]
    rcases hxβ with hx' | hx'
    · obtain ⟨i, -⟩ := mem_iUnion.1 hx'
      exact (Fin.cast (hn.numLoops_eq k) i).elim0
    obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 hx'
    obtain ⟨i, rfl⟩ : j ∈ Set.range ((P k).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, u, hu, hx⟩)
    exact .inr (mem_iUnion.2 ⟨i, u, hu, rfl⟩)

end SurfaceGluing.IsNormal

end Canon

end
