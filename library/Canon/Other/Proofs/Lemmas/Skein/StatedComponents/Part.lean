import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.Push
import Canon.Other.Proofs.Lemmas.Skein.Stated.Circle
import Canon.Other.Proofs.Lemmas.Skein.StateSumEmpty
import Canon.Other.Proofs.Lemmas.Skein.Stated.TangleRemoval

/-!
# The part of a tangle over a closed and open part of a surface

The components of a stated tangle over a closed and open part `U` form a stated tangle over `U`,
unique up to isotopy; its class changes neither under isotopy of the tangle nor does it see the
order of stacking.

## Main definitions

* `Canon.Skein.IsOpensPart`: a stated tangle over `U` is the part over `U` of one over the surface;
* `Canon.Skein.IsOpensSelection`: the components over `U`, which form a part;
* `Canon.Skein.StatedTangle.opensPart`: a choice of a part.
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {U : Opens F}

/-- Arcs matter on `[0,1]` only. -/
lemma IsTangleBand.congr_eqOn {n m : ℕ} {loop : Fin n → ℝ → FramedPoint F}
    {arc arc' : Fin m → ℝ → FramedPoint F} (h : IsTangleBand loop arc)
    (e : ∀ i, EqOn (arc' i) (arc i) (Icc 0 1)) : IsTangleBand loop arc' := by
  have hvel : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      arcVelocity (fun u => (arc' i u).proj) t = arcVelocity (fun u => (arc i u).proj) t :=
    fun i t ht => by
      have he : ∀ u ∈ Icc (0 : ℝ) 1, (arc' i u).proj = (arc i u).proj := fun u hu => by rw [e i hu]
      show mfderivWithin 𝓘(ℝ) thickeningModel _ (Icc 0 1) t (1 : ℝ) = _
      rw [mfderivWithin_congr he (he t ht)]
      rfl
  refine ⟨h.loops, fun i => (h.smooth i).congr (e i), fun i j s hs t ht ep => ?_,
    fun i j s t ht ep => ?_, h.loop_height, fun i t ht => ?_, h.loop_interior,
    fun i t ht => ?_, fun i b => ?_, fun i b => ?_, fun i t ht => ?_, fun i b => ?_,
    fun p q hpq hs => ?_⟩
  · rw [e i hs, e j ht] at ep
    exact h.injective i j s hs t ht ep
  · rw [e j ht] at ep
    exact h.disjoint i j s t ht ep
  · rw [e i ht]
    exact h.arc_height i t ht
  · rw [e i (Ioo_subset_Icc_self ht)]
    exact h.arc_interior i t ht
  · rw [e i (endTime_mem b)]
    exact h.end_boundary i b
  · rw [hvel i _ (endTime_mem b)]
    exact h.transverse i b
  · rw [hvel i t ht, e i ht]
    exact h.independent i t ht
  · rw [e i (endTime_mem b)]
    exact h.vertical i b
  · rw [e _ (endTime_mem p.2), e _ (endTime_mem q.2)] at hs ⊢
    exact h.heights_ne p q hpq hs

/-- Framed points over a closed and open part are smoothly retracted to that part. -/
lemma exists_framedRetraction (hU : IsClosed (U : Set F)) [Nonempty U] :
    ∃ g : FramedPoint F → FramedPoint U,
      ContMDiff thickeningModel.tangent thickeningModel.tangent ∞ g ∧
      ∀ q, g (opensFramed U q) = q := by
  classical
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let r : F → U := fun x => if h : x ∈ U then ⟨x, h⟩ else u₀
  have hr : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ r := fun x => by
    by_cases hx : x ∈ U
    · refine (contMDiffAt_subtype_iff (f := r) (x := (⟨x, hx⟩ : U))).1 ?_
      rw [show (fun y : U => r y) = id from funext fun y => dif_pos y.2]
      exact contMDiffAt_id
    · exact contMDiffAt_const.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU.isOpen_compl.mem_nhds hx) fun y (hy : y ∉ U) => dif_neg hy)
  have hr' : ContMDiff thickeningModel thickeningModel ∞ (Prod.map r (id : ℝ → ℝ)) :=
    hr.prodMap (contMDiff_id (I := 𝓘(ℝ, ℝ)))
  refine ⟨_, hr'.contMDiff_tangentMap (m := ∞) (by simp), fun q => ?_⟩
  have he : Prod.map r (id : ℝ → ℝ) ∘ Prod.map (Subtype.val : U → F) (id : ℝ → ℝ) = id :=
    funext fun x => Prod.ext (dif_pos x.1.2) rfl
  rw [← tangentMap_opensThick, ← tangentMap_comp_at q (hr'.mdifferentiableAt (by simp))
    (((contMDiff_subtype_val (n := ∞)).prodMap
      (contMDiff_id (I := 𝓘(ℝ, ℝ)))).mdifferentiableAt (by simp)), he, tangentMap_id]
  rfl

/-- `β` is the part over `U` of `α`: its framed points and its signed ends are those of `α` over
`U`. -/
def IsOpensPart (α : StatedTangle F) (β : StatedTangle U) : Prop :=
  β.support = opensFramed U ⁻¹' α.support ∧ β.statedEnds = opensEnd U ⁻¹' α.statedEnds

/-- The stated tangle `β` over `U` consists of the components of `α` over `U`, renumbered. -/
structure IsOpensSelection (α : StatedTangle F) (β : StatedTangle U)
    (σ : Fin β.numLoops → Fin α.numLoops) (τ : Fin β.numArcs → Fin α.numArcs) : Prop where
  injective_loop : Injective σ
  injective_arc : Injective τ
  loop_eq : ∀ k t, opensFramed U (β.loop k t) = α.loop (σ k) t
  arc_eq : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, opensFramed U (β.arc k t) = α.arc (τ k) t
  state_eq : ∀ k b, β.state (k, b) = α.state (τ k, b)
  mem_range_loop : ∀ i t, (α.loop i t).proj.1 ∈ U → i ∈ range σ
  mem_range_arc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (α.arc i t).proj.1 ∈ U → i ∈ range τ

/-- The components over `U` form the part over `U`. -/
theorem IsOpensSelection.isOpensPart {α : StatedTangle F} {β : StatedTangle U}
    {σ : Fin β.numLoops → Fin α.numLoops} {τ : Fin β.numArcs → Fin α.numArcs}
    (h : IsOpensSelection α β σ τ) : IsOpensPart α β := by
  refine ⟨Set.ext fun z => ⟨?_, ?_⟩, Set.ext fun q => ⟨?_, ?_⟩⟩
  · rintro (hz | hz)
    · obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hz
      exact .inl (mem_iUnion.2 ⟨σ k, t, (h.loop_eq k t).symm⟩)
    · obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hz
      exact .inr (mem_iUnion.2 ⟨τ k, t, ht, (h.arc_eq k t ht).symm⟩)
  · rintro (hz | hz)
    · obtain ⟨i, t, hi⟩ := mem_iUnion.1 hz
      obtain ⟨k, rfl⟩ := h.mem_range_loop i t (by rw [hi]; exact z.proj.1.2)
      exact .inl (mem_iUnion.2 ⟨k, t, opensFramed_injective ((h.loop_eq k t).trans hi)⟩)
    · obtain ⟨i, t, ht, hi⟩ := mem_iUnion.1 hz
      obtain ⟨k, rfl⟩ := h.mem_range_arc i t ht (by rw [hi]; exact z.proj.1.2)
      exact .inr (mem_iUnion.2 ⟨k, t, ht, opensFramed_injective ((h.arc_eq k t ht).trans hi)⟩)
  · rintro ⟨⟨k, b⟩, rfl⟩
    exact ⟨(τ k, b), Prod.ext (congrArg (·.proj) (h.arc_eq k _ (endTime_mem b)).symm :)
      (h.state_eq k b).symm⟩
  · rintro ⟨⟨i, b⟩, hi⟩
    obtain ⟨k, rfl⟩ := h.mem_range_arc i _ (endTime_mem b) (by
      rw [show (α.arc i (endTime b)).proj.1 = (q.1.1 : F) from
        congrArg (fun w : (F × ℝ) × ℤˣ => w.1.1) hi]
      exact q.1.1.2)
    refine ⟨(k, b), opensEnd_injective (Eq.trans ?_ hi)⟩
    exact Prod.ext (congrArg (·.proj) (h.arc_eq k _ (endTime_mem b)) :) (h.state_eq k b)

/-- Two parts over `U` of one tangle are isotopic. -/
theorem IsOpensPart.isIsotopic [T2Space F] {α : StatedTangle F} {β β' : StatedTangle U}
    (h : IsOpensPart α β) (h' : IsOpensPart α β') : β.IsIsotopic β' := by
  refine StatedTangle.isIsotopic_of_support_eq (h.1.trans h'.1.symm) fun p q e => ?_
  have hm : ((β.endPoint p).proj, β.state p) ∈ β'.statedEnds := by
    rw [h'.2, ← h.2]
    exact ⟨p, rfl⟩
  obtain ⟨q', hq'⟩ := hm
  obtain rfl : q' = q := β'.endPoint_injective ((congrArg Prod.fst hq').trans e)
  exact congrArg Prod.snd hq'

/-- The members of a smooth family of stated tangles have parts over a closed and open part that
are one step of isotopy apart. -/
theorem exists_parts_of_family (hU : IsClosed (U : Set F)) {n m : ℕ}
    {Φ : Fin n → ℝ × ℝ → FramedPoint F} {Ψ : Fin m → ℝ × ℝ → FramedPoint F}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ i))
    (hΨ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ i) (univ ×ˢ Icc 0 1))
    (hb : ∀ s, IsTangleBand (fun i t => Φ i (s, t)) fun i t => Ψ i (s, t))
    (st : Fin m × Bool → ℤˣ) :
    ∃ A B : StatedTangle U, A.IsotopyStep B ∧
      (∃ σ τ, IsOpensSelection
        ⟨⟨n, m, fun i t => Φ i (0, t), fun i t => Ψ i (0, t), hb 0⟩, st⟩ A σ τ) ∧
      ∃ σ τ, IsOpensSelection
        ⟨⟨n, m, fun i t => Φ i (1, t), fun i t => Ψ i (1, t), hb 1⟩, st⟩ B σ τ := by
  classical
  rcases isEmpty_or_nonempty U with hE | hN
  · have : IsEmpty (FramedPoint U) := ⟨fun q => hE.elim q.proj.1⟩
    have : IsEmpty ((U × ℝ) × ℤˣ) := ⟨fun q => hE.elim q.1.1⟩
    refine ⟨.empty U, .empty U, StatedTangle.isotopyStep_refl _, ⟨Fin.elim0, Fin.elim0, ?_⟩,
      Fin.elim0, Fin.elim0, ?_⟩ <;>
    exact ⟨fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0,
      fun k => k.elim0, fun _ _ h => hE.elim ⟨_, h⟩, fun _ _ _ h => hE.elim ⟨_, h⟩⟩
  obtain ⟨g, hg, hgo⟩ := exists_framedRetraction hU
  have hog : ∀ z : FramedPoint F, z.proj.1 ∈ U → opensFramed U (g z) = z := fun z hz => by
    obtain ⟨q, rfl⟩ := mem_range_opensFramed_iff.2 hz
    rw [hgo]
  have hpr : Continuous fun z : FramedPoint F => z.proj.1 :=
    continuous_fst.comp (Bundle.contMDiff_proj (IB := thickeningModel) (n := ∞)
      (TangentSpace thickeningModel : F × ℝ → Type _)).continuous
  have hUc : IsClopen (U : Set F) := ⟨hU, U.isOpen⟩
  have hl : ∀ i p, (Φ i (0, 0)).proj.1 ∈ U ↔ (Φ i p).proj.1 ∈ U := fun i p => by
    have hc : IsPreconnected ((fun p => (Φ i p).proj.1) '' univ) :=
      isPreconnected_univ.image _ (hpr.comp (hΦ i).continuous).continuousOn
    exact ⟨fun h => hc.subset_isClopen hUc ⟨_, ⟨_, trivial, rfl⟩, h⟩ ⟨p, trivial, rfl⟩,
      fun h => hc.subset_isClopen hUc ⟨_, ⟨_, trivial, rfl⟩, h⟩ ⟨_, trivial, rfl⟩⟩
  have hz : ((0 : ℝ), (0 : ℝ)) ∈ univ ×ˢ Icc (0 : ℝ) 1 := ⟨trivial, left_mem_Icc.2 zero_le_one⟩
  have ha : ∀ i, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1,
      (Ψ i (0, 0)).proj.1 ∈ U ↔ (Ψ i p).proj.1 ∈ U := fun i p hp => by
    have hc : IsPreconnected ((fun p => (Ψ i p).proj.1) '' univ ×ˢ Icc (0 : ℝ) 1) :=
      (isPreconnected_univ.prod isPreconnected_Icc).image _
        (hpr.comp_continuousOn (hΨ i).continuousOn)
    exact ⟨fun h => hc.subset_isClopen hUc ⟨_, ⟨_, hz, rfl⟩, h⟩ ⟨p, hp, rfl⟩,
      fun h => hc.subset_isClopen hUc ⟨_, ⟨_, hp, rfl⟩, h⟩ ⟨_, hz, rfl⟩⟩
  let eL := Fintype.equivFin {i : Fin n // (Φ i (0, 0)).proj.1 ∈ U}
  let eA := Fintype.equivFin {i : Fin m // (Ψ i (0, 0)).proj.1 ∈ U}
  let σ := fun k => (eL.symm k).1
  let τ := fun k => (eA.symm k).1
  have hσ : Injective σ := Subtype.val_injective.comp eL.symm.injective
  have hτ : Injective τ := Subtype.val_injective.comp eA.symm.injective
  have hΦg : ∀ k p, opensFramed U (g (Φ (σ k) p)) = Φ (σ k) p := fun k p =>
    hog _ ((hl _ p).1 (eL.symm k).2)
  have hΨg : ∀ k, ∀ p ∈ univ ×ˢ Icc (0 : ℝ) 1, opensFramed U (g (Ψ (τ k) p)) = Ψ (τ k) p :=
    fun k p hp => hog _ ((ha _ p hp).1 (eA.symm k).2)
  have hsl : ∀ s : ℝ, MapsTo (fun t : ℝ => (s, t)) (Icc 0 1) (univ ×ˢ Icc (0 : ℝ) 1) :=
    fun s t ht => ⟨trivial, ht⟩
  have hband : ∀ s, IsTangleBand (fun k t => g (Φ (σ k) (s, t))) fun k t => g (Ψ (τ k) (s, t)) := by
    intro s
    have hpair : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => (s, t) :=
      (contDiff_const.prodMk contDiff_id).contMDiff
    refine (isTangleBand_opensFramed_iff (isEdgeReflecting_of_isClosed hU)
      (fun k => hg.comp ((hΦ (σ k)).comp hpair)) fun k => hg.comp_contMDiffOn
        ((hΨ (τ k)).comp hpair.contMDiffOn (hsl s))).1 ?_
    show IsTangleBand (fun k t => opensFramed U (g (Φ (σ k) (s, t))))
      fun k t => opensFramed U (g (Ψ (τ k) (s, t)))
    rw [show (fun k t => opensFramed U (g (Φ (σ k) (s, t)))) = fun k t => Φ (σ k) (s, t) from
      funext fun k => funext fun t => hΦg k _]
    exact ((hb s).select hσ hτ).congr_eqOn fun k t ht => hΨg k _ (hsl s ht)
  let M : ℝ → StatedTangle U := fun s =>
    ⟨⟨_, _, fun k t => g (Φ (σ k) (s, t)), fun k t => g (Ψ (τ k) (s, t)), hband s⟩,
      fun p => st (τ p.1, p.2)⟩
  have hpart : ∀ s, IsOpensSelection
      ⟨⟨n, m, fun i t => Φ i (s, t), fun i t => Ψ i (s, t), hb s⟩, st⟩ (M s) σ τ := fun s =>
    { injective_loop := hσ
      injective_arc := hτ
      loop_eq := fun k t => hΦg k _
      arc_eq := fun k t ht => hΨg k _ (hsl s ht)
      state_eq := fun _ _ => rfl
      mem_range_loop := fun i t h => ⟨eL ⟨i, (hl i _).2 h⟩, by simp [σ]⟩
      mem_range_arc := fun i t ht h => ⟨eA ⟨i, (ha i _ (hsl s ht)).2 h⟩, by simp [τ]⟩ }
  refine ⟨M 0, M 1, ⟨Equiv.refl _, fun _ => false, ⟨Equiv.refl _, fun _ => false,
    fun k p => g (Φ (σ k) p), fun k p => g (Ψ (τ k) p), fun k => hg.comp (hΦ _),
    fun k => hg.comp_contMDiffOn (hΨ _), hband, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => by simp [M]⟩, ⟨σ, τ, hpart 0⟩, σ, τ, hpart 1⟩

/-- The components of a tangle over a closed and open part form a tangle there. -/
theorem exists_isOpensSelection (hU : IsClosed (U : Set F)) (α : StatedTangle F) :
    ∃ (β : StatedTangle U) (σ : Fin β.numLoops → Fin α.numLoops)
      (τ : Fin β.numArcs → Fin α.numArcs), IsOpensSelection α β σ τ := by
  obtain ⟨A, -, -, ⟨σ, τ, h⟩, -⟩ := exists_parts_of_family hU (Φ := fun i p => α.loop i p.2)
    (Ψ := fun i p => α.arc i p.2)
    (fun i => (α.isTangleBand.loops.smooth i).comp contDiff_snd.contMDiff)
    (fun i => (α.isTangleBand.smooth i).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)
    (fun _ => α.isTangleBand) α.state
  exact ⟨A, σ, τ, h⟩

/-- A chosen part of a tangle over a closed and open part. -/
def StatedTangle.opensPart (hU : IsClosed (U : Set F)) (α : StatedTangle F) : StatedTangle U :=
  (exists_isOpensSelection hU α).choose

lemma StatedTangle.isOpensPart_opensPart (hU : IsClosed (U : Set F)) (α : StatedTangle F) :
    IsOpensPart α (α.opensPart hU) :=
  let ⟨_, _, h⟩ := (exists_isOpensSelection hU α).choose_spec
  h.isOpensPart

/-- The first and the last member of a family that carries one stated tangle to another have their
framed points and their signed ends. -/
lemma StatedTangle.family_eq_ends {x y : StatedTangle F} {e : Fin x.numArcs ≃ Fin y.numArcs}
    {r : Fin x.numArcs → Bool} {e' : Fin x.numLoops ≃ Fin y.numLoops}
    {r' : Fin x.numLoops → Bool} {Φ : Fin x.numLoops → ℝ × ℝ → FramedPoint F}
    {Ψ : Fin x.numArcs → ℝ × ℝ → FramedPoint F} (h0 : ∀ i t, Φ i (0, t) = x.loop i t)
    (h0' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (0, t) = x.arc i t)
    (h1 : ∀ i t, Φ i (1, t) = y.loop (e' i) (if r' i then -t else t))
    (h1' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (1, t) = y.arc (e i) (if r i then 1 - t else t))
    (hb : ∀ s, IsTangleBand (fun i t => Φ i (s, t)) fun i t => Ψ i (s, t))
    (hs : ∀ i b, y.state (e i, xor (r i) b) = x.state (i, b)) :
    let M : ℝ → StatedTangle F :=
      fun s => ⟨⟨_, _, fun i t => Φ i (s, t), fun i t => Ψ i (s, t), hb s⟩, x.state⟩
    ((M 0).support = x.support ∧ (M 0).statedEnds = x.statedEnds) ∧
      (M 1).support = y.support ∧ (M 1).statedEnds = y.statedEnds := by
  intro M
  have hend : ∀ i b, Ψ i (1, endTime b) = y.endPoint (e i, xor (r i) b) := fun i b => by
    rw [h1' i _ (endTime_mem b), Tangle.endPoint]
    cases r i <;> cases b <;> simp [endTime]
  refine ⟨⟨congrArg₂ (· ∪ ·) (iUnion_congr fun i => congrArg range (funext (h0 i)))
      (iUnion_congr fun i => image_congr (h0' i)), congrArg range (funext fun p =>
      Prod.ext (congrArg (·.proj) (h0' p.1 _ (endTime_mem p.2))) rfl)⟩,
    congrArg₂ (· ∪ ·) ?_ ?_, Set.ext fun q => ⟨?_, ?_⟩⟩
  · refine (iUnion_congr fun i => ?_).trans (e'.surjective.iUnion_comp fun j => range (y.loop j))
    show range (fun t => Φ i (1, t)) = _
    rw [funext (h1 i)]
    cases r' i
    · rfl
    · exact (Surjective.range_comp neg_surjective (y.loop (e' i)))
  · refine (iUnion_congr fun i => ?_).trans
      (e.surjective.iUnion_comp fun j => y.arc j '' Icc 0 1)
    show (fun t => Ψ i (1, t)) '' Icc 0 1 = _
    rw [image_congr (h1' i), ← image_image (y.arc (e i))]
    cases r i
    · simp
    · exact congrArg _ (by simp [image_const_sub_Icc])
  · rintro ⟨⟨i, b⟩, rfl⟩
    exact ⟨(e i, xor (r i) b), Prod.ext (congrArg (·.proj) (hend i b).symm) (hs i b)⟩
  · rintro ⟨⟨j, c⟩, rfl⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    refine ⟨(i, xor (r i) c), Prod.ext ?_ ((hs i _).symm.trans (by simp))⟩
    have h := congrArg (·.proj) (hend i (xor (r i) c))
    rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at h
    exact h

/-- Isotopic tangles have isotopic parts. -/
theorem StatedTangle.IsIsotopic.opensPart [T2Space F] (hU : IsClosed (U : Set F))
    {α β : StatedTangle F} (h : α.IsIsotopic β) :
    (α.opensPart hU).IsIsotopic (β.opensPart hU) := by
  induction h with
  | rel x y h =>
    obtain ⟨e, r, ⟨e', r', Φ, Ψ, hΦ, hΨ, hb, h0, h0', h1, h1'⟩, hs⟩ := h
    obtain ⟨A, B, hAB, ⟨_, _, hA⟩, _, _, hB⟩ := exists_parts_of_family hU hΦ hΨ hb x.state
    replace hA := hA.isOpensPart
    replace hB := hB.isOpensPart
    obtain ⟨⟨e₀, f₀⟩, e₁, f₁⟩ := StatedTangle.family_eq_ends h0 h0' h1 h1' hb hs
    exact .trans _ A _ ((x.isOpensPart_opensPart hU).isIsotopic
        ⟨hA.1.trans (congrArg _ e₀), hA.2.trans (congrArg _ f₀)⟩)
      (.trans _ B _ (.rel _ _ hAB) (.symm _ _ ((y.isOpensPart_opensPart hU).isIsotopic
        ⟨hB.1.trans (congrArg _ e₁), hB.2.trans (congrArg _ f₁)⟩)))
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The preimage of a squeezed set is the squeezed preimage. -/
lemma preimage_heightMap_opensFramed (a b : ℝ) (S : Set (FramedPoint F)) :
    opensFramed U ⁻¹' (heightMap a b '' S) = heightMap a b '' (opensFramed U ⁻¹' S) := by
  ext z
  constructor
  · rintro ⟨w, hw, e⟩
    have hwU : w.proj.1 ∈ U := by
      have : w.proj.1 = (z.proj.1 : F) := congrArg (fun v : FramedPoint F => v.proj.1) e
      rw [this]
      exact z.proj.1.2
    obtain ⟨w', rfl⟩ := mem_range_opensFramed_iff.2 hwU
    exact ⟨w', hw, opensFramed_injective e⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, hw, rfl⟩

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The preimage of squeezed ends are the squeezed preimages. -/
lemma preimage_heightEnd_opensEnd (a b : ℝ) (S : Set ((F × ℝ) × ℤˣ)) :
    opensEnd U ⁻¹' (StatedTangle.heightEnd a b '' S) =
      StatedTangle.heightEnd a b '' (opensEnd U ⁻¹' S) := by
  ext z
  constructor
  · rintro ⟨⟨⟨x, h⟩, ε⟩, hw, e⟩
    have hxU : x ∈ U := by
      have : x = (z.1.1 : F) := congrArg (fun v : (F × ℝ) × ℤˣ => v.1.1) e
      rw [this]
      exact z.1.1.2
    exact ⟨((⟨x, hxU⟩, h), ε), hw, opensEnd_injective e⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, hw, rfl⟩

/-- The part of a stack is the stack of the parts. -/
theorem IsOpensPart.stack {α α' : StatedTangle F} {β β' : StatedTangle U}
    (h : IsOpensPart α β) (h' : IsOpensPart α' β') :
    IsOpensPart (α.stack α') (β.stack β') := by
  constructor
  · rw [StatedTangle.support_stack, StatedTangle.support_stack, preimage_union,
      preimage_heightMap_opensFramed, preimage_heightMap_opensFramed, h.1, h'.1]
  · rw [StatedTangle.statedEnds_stack, StatedTangle.statedEnds_stack, preimage_union,
      preimage_heightEnd_opensEnd, preimage_heightEnd_opensEnd, h.2, h'.2]

/-- A tangle over `U` is its own part. -/
theorem isOpensPart_pushOpens (hU : IsEdgeReflecting U) (α : StatedTangle U) :
    IsOpensPart (α.pushOpens hU) α :=
  ⟨((congrArg _ (α.toTangle.support_pushOpens hU)).trans
      (preimage_image_eq _ opensFramed_injective)).symm,
    ((congrArg _ (α.statedEnds_pushOpens hU)).trans
      (preimage_image_eq _ opensEnd_injective)).symm⟩

/-- A tangle with no framed point over `U` has empty part there. -/
theorem isOpensPart_empty {α : StatedTangle F} (h : ∀ z ∈ α.support, z.proj.1 ∉ U) :
    IsOpensPart α (StatedTangle.empty U) := by
  constructor
  · rw [show (StatedTangle.empty U).support = ∅ from (Tangle.support_eq_empty_iff _).2 ⟨rfl, rfl⟩]
    symm
    exact eq_empty_iff_forall_notMem.2 fun z hz => h _ hz z.proj.1.2
  · rw [StatedTangle.statedEnds_empty]
    refine (eq_empty_iff_forall_notMem.2 ?_).symm
    rintro q ⟨p, hp⟩
    refine h _ (α.endPoint_mem_support p) ?_
    rw [show (α.endPoint p).proj.1 = (q.1.1 : F) from congrArg (fun v : (F × ℝ) × ℤˣ => v.1.1) hp]
    exact q.1.1.2

end Canon.Skein

end
