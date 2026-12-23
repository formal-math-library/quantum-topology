import Canon.Other.Proofs.Lemmas.Skein.Reduced.CornerUnion
import Canon.Other.Proofs.Lemmas.Skein.Reduced.Parallel
import Canon.Other.Proofs.Lemmas.Skein.Stated.EndRemoval
import Canon.Other.Proofs.Lemmas.Skein.Splitting.Triangle.PieceMember
import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.Simple
import Canon.Other.Proofs.Lemmas.Skein.Stated.TangleRemoval

/-!
# The signed Müller diagrams span the reduced stated skein algebra

A word in corner arcs with signs `-` times a tangle with all signs `+` is reduced to simple
diagrams for the last factor. If an arc of one is parallel to the corner of a letter, the two
cancel. If not, the word and the diagram together are one diagram with the chords on top, and
moving its ends to positive order costs a unit.

## Main results

* `Canon.Skein.ReducedStatedSkeinAlgebra.span_signedMullerBasis_eq_top`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

/-- Isotopy keeps the property that all signs are `+`. -/
lemma StatedTangle.IsIsotopic.isPlus {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {α β : StatedTangle F}
    (h : α.IsIsotopic β) : α.IsPlus ↔ β.IsPlus := by
  induction h with
  | rel α β h =>
    obtain ⟨e, r, -, hs⟩ := h
    refine ⟨fun hα q => ?_, fun hβ p => (hs p.1 p.2).symm.trans (hβ _)⟩
    have := hs (e.symm q.1) (xor (r (e.symm q.1)) q.2)
    simp only [Equiv.apply_symm_apply, ← Bool.xor_assoc, bne_self_eq_false, Bool.false_xor] at this
    exact this.trans (hα _)
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

variable {S : MarkedSurface} {R : Type*} [CommRing R] {u : Rˣ}

/-- A marked point with a corner chart there. -/
abbrev CornerLetter (S : MarkedSurface) : Type _ :=
  {a : S.carrier × (EuclideanHalfSpace 2 → S.carrier) // IsCornerChart S a.1 a.2}

namespace CornerLetter

/-- The chord of a letter with both signs `-` and higher end after the marked point. -/
@[reducible] def arc (a : CornerLetter S) (y : ℝ) : StatedTangle S.punctured :=
  a.2.chordArc y (hb := 1 / 4) (ha := 3 / 4) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ (by norm_num) (-1) (-1)

variable (u) in
/-- The class of a letter. -/
def val (a : CornerLetter S) : ReducedStatedSkeinAlgebra S u :=
  ReducedStatedSkeinAlgebra.mk S u (a.arc 0)

lemma mk_arc (a : CornerLetter S) (y : ℝ) :
    ReducedStatedSkeinAlgebra.mk S u (a.arc y) = a.val u :=
  ReducedStatedSkeinAlgebra.mk_congr (a.2.isIsotopic_chordArc _ _ _ _ _ _ Iff.rfl _ _)

lemma state_arc (a : CornerLetter S) (y : ℝ) (p : (a.arc y).End) : (a.arc y).state p = -1 := by
  obtain ⟨i, b⟩ := p
  cases b <;> rfl

/-- Two letters commute up to a unit. -/
lemma exists_unit_val_mul (a b : CornerLetter S) :
    ∃ c : Rˣ, a.val u * b.val u = (c : R) • (b.val u * a.val u) := by
  obtain ⟨y, hy⟩ := a.2.exists_chordArc_disjoint (b.arc 0).toTangle
  set α := a.arc y
  set β := b.arc 0
  have hd : (α.stack β).toTangle.IsEmbeddedDiagram :=
    StatedTangle.isEmbeddedDiagram_stack (a.2.isEmbeddedDiagram_chordArc _ _ _ _ _ _)
      (b.2.isEmbeddedDiagram_chordArc _ _ _ _ _ _) (hy _ _ _ _ _)
  let arc : Fin (1 + 1) → ℝ → FramedPoint S.punctured := fun i => (β.stack α).arc (Fin.rev i)
  have hband : IsTangleBand (β.stack α).loop arc :=
    (β.stack α).isTangleBand.select injective_id Fin.rev_injective
  have hm : ∀ (γ δ : CornerLetter S) y z (p : ((γ.arc y).stack (δ.arc z)).End),
      ((γ.arc y).stack (δ.arc z)).state p = -1 := by
    rintro γ δ y z ⟨i, b⟩
    induction i using Fin.addCases with
    | left i => exact (StatedTangle.state_stack_left _ _ i b).trans (state_arc ..)
    | right i => exact (StatedTangle.state_stack_right _ _ i b).trans (state_arc ..)
  obtain ⟨c, hc⟩ := StatedTangle.exists_unit_mk_of_shadow_eq (u := u) hd hband
    (fun i => (i : Fin 0).elim0) (fun i => (i : Fin 0).elim0)
    (fun i t _ => by
      induction i using Fin.addCases with
      | left k =>
        obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact (congrArg (fun j => ((β.stack α).arc j t).proj.1) (show Fin.rev (Fin.castAdd 1
          (0 : Fin 1)) = Fin.natAdd 1 (0 : Fin 1) from by decide)).trans
            ((StatedTangle.proj_arc_stack_right (α := β) (β := α) (0 : Fin 1) t).trans
              (StatedTangle.proj_arc_stack_left (α := α) (β := β) (0 : Fin 1) t).symm)
      | right k =>
        obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact (congrArg (fun j => ((β.stack α).arc j t).proj.1) (show Fin.rev (Fin.natAdd 1
          (0 : Fin 1)) = Fin.castAdd 1 (0 : Fin 1) from by decide)).trans
            ((StatedTangle.proj_arc_stack_left (α := β) (β := α) (0 : Fin 1) t).trans
              (StatedTangle.proj_arc_stack_right (α := α) (β := β) (0 : Fin 1) t).symm))
    (fun i t ht => by
      have hd' : (β.stack α).toTangle.IsEmbeddedDiagram :=
        StatedTangle.isEmbeddedDiagram_stack (b.2.isEmbeddedDiagram_chordArc _ _ _ _ _ _)
          (a.2.isEmbeddedDiagram_chordArc _ _ _ _ _ _)
          fun x hx z hz e => hy _ _ _ _ _ z hz x hx e.symm
      exact hd'.2.1 _ t ht)
    fun p q _ _ _ => .inl ((hm a b y 0 p).trans (hm a b y 0 q).symm)
  refine ⟨c, ?_⟩
  rw [← a.mk_arc (u := u) y]
  change ReducedStatedSkeinAlgebra.mk S u α * ReducedStatedSkeinAlgebra.mk S u β =
    (c : R) • (ReducedStatedSkeinAlgebra.mk S u β * ReducedStatedSkeinAlgebra.mk S u α)
  rw [ReducedStatedSkeinAlgebra.mk_mul_mk, ReducedStatedSkeinAlgebra.mk_mul_mk,
    ReducedStatedSkeinAlgebra.mk, hc, map_smul]
  congr 1
  refine ReducedStatedSkeinAlgebra.mk_congr (StatedTangle.isIsotopic_of_support_eq ?_
    fun p q _ => (hm b a 0 y q).trans (hm a b y 0 p).symm)
  exact congrArg₂ (· ∪ ·) rfl
    (Fin.revPerm.surjective.iUnion_comp fun i => (β.stack α).arc i '' Icc 0 1)

/-- A letter moves to the end of a word up to a unit. -/
lemma exists_unit_val_mul_prod (a : CornerLetter S) :
    ∀ L : List (CornerLetter S), ∃ c : Rˣ,
      a.val u * (L.map (val u)).prod = (c : R) • ((L.map (val u)).prod * a.val u)
  | [] => ⟨1, by simp⟩
  | b :: L => by
    obtain ⟨c, hc⟩ := a.exists_unit_val_mul (u := u) b
    obtain ⟨d, hd⟩ := exists_unit_val_mul_prod a L
    refine ⟨c * d, ?_⟩
    rw [List.map_cons, List.prod_cons, ← mul_assoc, hc, smul_mul_assoc, mul_assoc, hd,
      mul_smul_comm, smul_smul, Units.val_mul, mul_assoc]

end CornerLetter

namespace ReducedStatedSkeinAlgebra

variable (hproper : ∀ {p : S.carrier} {ψ : EuclideanHalfSpace 2 → S.carrier}
  (hψ : IsCornerChart S p ψ), IsBadArc S (hψ.cornerArc (-1) 1))

include hproper in
/-- A word in letters times a simple diagram with all signs `+` is one simple diagram with the
chords above the rest. -/
private lemma exists_union {Q : StatedTangle S.punctured} (hQ : Q.toTangle.IsSimple)
    (hp : Q.IsPlus) : ∀ L : List (CornerLetter S), ∃ U : StatedTangle S.punctured,
      mk S u U = (L.map (CornerLetter.val u)).prod * mk S u Q ∧ U.toTangle.IsSimple ∧
      (∀ i, ((∀ b, U.state (i, b) = -1) ∧ ∃ a ∈ L, U.toTangle.IsParallelToCorner i a.1.1) ∨
        (∀ b, U.state (i, b) = 1) ∧ ∃ j, U.toTangle.AreHomotopicArcs i Q.toTangle j) ∧
      ∀ p q, U.state p = -1 → U.state q = 1 → (U.endPoint q).height < (U.endPoint p).height
  | [] => ⟨Q, by simp, hQ, fun i => .inr ⟨fun b => hp (i, b), i,
      Tangle.AreHomotopicArcs.of_eqOn false fun _ _ => rfl⟩,
      fun p _ h => absurd (h.symm.trans (hp p)) (by decide)⟩
  | a :: L => by
    obtain ⟨U, hU, ⟨hUd, hUl, hUa⟩, hkind, hhigh⟩ := exists_union hQ hp L
    obtain ⟨y, hy⟩ := a.2.exists_chordArc_disjoint U.toTangle
    set α := a.arc y
    refine ⟨α.stack U, ?_, ⟨StatedTangle.isEmbeddedDiagram_stack
      (a.2.isEmbeddedDiagram_chordArc _ _ _ _ _ _) hUd (hy _ _ _ _ _), fun i => ?_, fun i => ?_⟩,
      fun i => ?_, fun p q hp' hq' => ?_⟩
    · rw [List.map_cons, List.prod_cons, mul_assoc, ← hU, ← mk_mul_mk, a.mk_arc]
    · induction i using Fin.addCases with
      | left k => exact k.elim0
      | right k =>
        rintro ⟨f, hf, e⟩
        exact hUl k ⟨f, hf, e.trans (congrArg range (funext fun t =>
          StatedTangle.proj_loop_stack_right k t))⟩
    · induction i using Fin.addCases with
      | left k =>
        obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact fun h => a.2.not_isTrivialArc_chordArc (fun hφ => hproper hφ) y _ _ _ _ _
          (h.of_shadows (T' := α.toTangle) (Fin.castAdd _) (Fin.castAdd _)
            (Fin.castAdd_injective _ _) rfl StatedTangle.proj_arc_stack_left
              StatedTangle.proj_loop_stack_left)
      | right k =>
        exact fun h => hUa k (h.of_shadows (T' := U.toTangle) (Fin.natAdd _) (Fin.natAdd _)
          (Fin.natAdd_injective _ _) rfl StatedTangle.proj_arc_stack_right
            StatedTangle.proj_loop_stack_right)
    · induction i using Fin.addCases with
      | left k =>
        obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
        refine .inl ⟨fun b => (StatedTangle.state_stack_left α U (0 : Fin 1) b).trans
          (a.state_arc y _), a, List.mem_cons_self ..,
          -1, -1, a.2.cornerArc (-1) (-1), (0 : Fin 1), a.2.isCornerArc _ _,
          (Tangle.AreHomotopicArcs.of_eqOn (T' := α.toTangle) (j := (0 : Fin 1)) false
            fun t _ => StatedTangle.proj_arc_stack_left (α := α) (β := U) (0 : Fin 1) t).trans
              (a.2.areHomotopicArcs_chordArc y _ _ _ _ _ _ _).symm⟩
      | right k =>
        have hk : (α.stack U).toTangle.AreHomotopicArcs (Fin.natAdd _ k) U.toTangle k :=
          Tangle.AreHomotopicArcs.of_eqOn false fun t _ => StatedTangle.proj_arc_stack_right k t
        rcases hkind k with ⟨hs, b, hb, hpar⟩ | ⟨hs, j, hj⟩
        · exact .inl ⟨fun c => by simpa using hs c, b, List.mem_cons_of_mem _ hb,
            hpar.of_areHomotopicArcs hk⟩
        · exact .inr ⟨fun c => by simpa using hs c, j, hk.trans hj⟩
    · obtain ⟨i, b⟩ := p
      obtain ⟨j, c⟩ := q
      induction j using Fin.addCases with
      | left j =>
        exact absurd
          (((StatedTangle.state_stack_left α U j c).trans (a.state_arc y _)).symm.trans hq')
          (by decide)
      | right j =>
        simp only [Fin.append_right] at hq'
        rw [StatedTangle.endPoint_stack_right]
        induction i using Fin.addCases with
        | left i =>
          rw [StatedTangle.endPoint_stack_left]
          have h1 := U.isTangleBand.arc_height j _ (endTime_mem c)
          have h2 := α.isTangleBand.arc_height i _ (endTime_mem b)
          simp only [FramedPoint.height, heightMap, Tangle.endPoint] at h1 h2 ⊢
          linarith [h1.2, h2.1]
        | right i =>
          simp only [Fin.append_right] at hp'
          rw [StatedTangle.endPoint_stack_right]
          have h := hhigh (i, b) (j, c) hp' hq'
          simp only [FramedPoint.height, heightMap] at h ⊢
          linarith

include hproper in
/-- When no arc of the simple factor is parallel to the corner of a letter, the word is a unit
times a diagram of Müller's basis. -/
private lemma word_mem_of_not_parallel
    (hb : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x)
    {Q : StatedTangle S.punctured} (hQ : Q.toTangle.IsSimple) (hp : Q.IsPlus)
    (L : List (CornerLetter S))
    (hnot : ∀ a ∈ L, ∀ j, ¬Q.toTangle.IsParallelToCorner j a.1.1) :
    (L.map (CornerLetter.val u)).prod * mk S u Q ∈
      Submodule.span R (signedMullerBasis S u) := by
  obtain ⟨U, hU, ⟨hUd, hUl, hUa⟩, hkind, hhigh⟩ := exists_union (u := u) hproper hQ hp L
  obtain ⟨v, hv, hpos⟩ := hUd.exists_positive_endHeights hb
  set W : StatedTangle S.punctured := ⟨hUd.withEndHeights v hv, U.state⟩ with hW
  have hWd := hUd.isEmbeddedDiagram_withEndHeights hv
  have hheight : ∀ z : U.End, ((hUd.withEndHeights v hv).endPoint z).height = v z := fun z =>
    congrArg Prod.snd (hUd.proj_endPoint_withEndHeights hv z)
  have hex : ∀ p q, U.toTangle.endComponent p = U.toTangle.endComponent q →
      (U.endPoint p).height < (U.endPoint q).height →
      ((hUd.withEndHeights v hv).endPoint q).height <
        ((hUd.withEndHeights v hv).endPoint p).height → U.MayExchange p q := by
    intro p q hcomp hlt hgt
    rcases Int.units_eq_one_or (U.state p) with hsp | hsp <;>
      rcases Int.units_eq_one_or (U.state q) with hsq | hsq
    · exact .inl (hsp.trans hsq.symm)
    · have hm : HasMarkedCircle (U.endPoint p).proj.1 :=
        hb _ ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1
          (U.isTangleBand.end_boundary p.1 p.2))
      refine .inr ⟨hm, .inr ⟨?_, hsq, hsp⟩⟩
      have hne : (U.endPoint p).proj.1 ≠ (U.endPoint q).proj.1 := fun e => by
        obtain ⟨-, h⟩ := hUd.2.2.2.2 p.1 q.1 _ (endTime_mem p.2) _ (endTime_mem q.2) e
        obtain ⟨h', -⟩ := hUd.2.2.2.2 p.1 q.1 _ (endTime_mem p.2) _ (endTime_mem q.2) e
        have hpq : p = q := Prod.ext h' (by
          revert h; cases p.2 <;> cases q.2 <;> simp [endTime])
        rw [hpq] at hlt
        exact lt_irrefl _ hlt
      refine (boundaryPrecedes_or ((Tangle.sameBoundaryEdge_iff_endComponent_eq p q).2 hcomp)
        hne).resolve_left fun h => ?_
      exact (hgt.trans (hpos p q h)).false
    · exact absurd hlt (hhigh p q hsp hsq).le.not_gt
    · exact .inl (hsp.trans hsq.symm)
  obtain ⟨c, hc⟩ := StatedTangle.exists_unit_mk_of_shadow_eq (u := u) hUd
    (hUd.withEndHeights v hv).isTangleBand (fun _ _ => rfl) hWd.1 (fun _ _ _ => rfl) hWd.2.1 hex
  rw [← hU, mk, hc, map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨W, ?_, rfl⟩)
  have hhom : ∀ i : Fin U.numArcs, W.toTangle.AreHomotopicArcs i U.toTangle i := fun i =>
    Tangle.AreHomotopicArcs.of_eqOn false fun _ _ => rfl
  refine ⟨⟨hWd, fun i => hUl i, fun i h => hUa i (h.of_shadows (T' := U.toTangle) id id
    injective_id rfl (fun _ _ => rfl) fun _ _ => rfl)⟩, hpos, fun i hi b => ?_, fun q => ?_⟩
  · rcases hkind i with ⟨-, a, -, ha⟩ | ⟨hs, -⟩
    · exact absurd (ha.of_areHomotopicArcs (hhom i)) (hi _)
    · exact hs b
  by_cases hminus : ∃ i, W.toTangle.IsParallelToCorner i q ∧ U.state (i, false) = -1
  · obtain ⟨i, hi, hsi⟩ := hminus
    refine ⟨-1, fun j hj b => ?_⟩
    rcases hkind j with ⟨hs, -⟩ | ⟨-, k, hk⟩
    · exact hs b
    rcases hkind i with ⟨-, a, ha, hia⟩ | ⟨hs, -⟩
    · obtain ⟨_, _, β, m, hβ, hjm⟩ := hj
      obtain ⟨_, _, β', m', hβ', him⟩ := hi
      refine absurd (hia.of_areHomotopicArcs ?_) (hnot a ha k)
      exact hk.symm.trans ((hhom j).symm.trans (hjm.trans ((hβ.areHomotopicArcs hβ' m m').trans
        (him.symm.trans (hhom i)))))
    · exact absurd ((hs false).symm.trans hsi) (by decide)
  · push Not at hminus
    refine ⟨1, fun j hj b => ?_⟩
    rcases hkind j with ⟨hs, -⟩ | ⟨hs, -⟩
    · exact absurd (hs false) (hminus j hj)
    · exact hs b

include hproper in
/-- Words in letters times tangles with all signs `+` are spanned by Müller's basis. -/
private lemma word_mem
    (hb : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x)
    (n : ℕ) : ∀ (L : List (CornerLetter S)) (P : StatedTangle S.punctured), P.IsPlus →
      L.length + P.numArcs = n → (L.map (CornerLetter.val u)).prod * mk S u P ∈
        Submodule.span R (signedMullerBasis S u) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L P hP hn
  obtain ⟨P₁, hiso, -, -, hmem⟩ :=
    StatedSkeinAlgebra.exists_positioned_mem_span_simpleClasses u hb P
  refine (Submodule.span_le (p := ((Submodule.span R (signedMullerBasis S u)).comap
    ((LinearMap.mulLeft R ((L.map (CornerLetter.val u)).prod)).comp
      (quotientMap S u).toLinearMap)))).2 ?_ hmem
  rintro _ ⟨Q, hQ, -, hE, rfl⟩
  change (L.map (CornerLetter.val u)).prod * mk S u Q ∈
    Submodule.span R (signedMullerBasis S u)
  have hQp : Q.IsPlus := fun z => by
    obtain ⟨w, hw⟩ := hE ⟨z, rfl⟩
    exact (congrArg Prod.snd hw).symm.trans (hiso.isPlus.1 hP w)
  have hle : Q.numArcs ≤ P.numArcs := by
    have h := Set.ncard_le_ncard hE (Set.finite_range _)
    rw [MarkedSurface.ncard_statedEnds, MarkedSurface.ncard_statedEnds] at h
    rw [MarkedSurface.numArcs_eq hiso]
    omega
  by_cases hcase : ∃ a ∈ L, ∃ j, Q.toTangle.IsParallelToCorner j a.1.1
  swap
  · push Not at hcase
    exact word_mem_of_not_parallel hproper hb hQ hQp L hcase
  obtain ⟨a, ha, j, hj⟩ := hcase
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem ha
  obtain ⟨d, hd⟩ := a.exists_unit_val_mul_prod (u := u) L₂
  obtain ⟨c, Q', hlt, hQ', hmk⟩ :=
    IsCornerChart.exists_smul_cornerArc_mul (u := u)
      (fun z hz => hb _ ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hz)) a.2 hQ.1 hQp j hj
  have hcancel : a.val u * mk S u (a.2.cornerArc 1 1) = 1 :=
    a.2.mk_chordArc_mul_cornerArc (hproper a.2) 0 _ _ (by norm_num)
  have e : ((L₁ ++ a :: L₂).map (CornerLetter.val u)).prod * mk S u Q =
      ((d : R) * c) • (((L₁ ++ L₂).map (CornerLetter.val u)).prod * mk S u Q') := by
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    rw [hmk, hd, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul]
    simp only [mul_assoc]
    rw [← mul_assoc (a.val u), hcancel, one_mul, mul_comm c]
  rw [e]
  refine Submodule.smul_mem _ _ (ih ((L₁ ++ L₂).length + Q'.numArcs) ?_ _ _ hQ' rfl)
  simp only [List.length_append, List.length_cons] at hn ⊢
  omega

include hproper in
/-- With a marked point on every boundary circle and no trivial corner arc, Müller's diagrams with
signs span the reduced stated skein algebra. -/
theorem span_signedMullerBasis_eq_top
    (hb : ∀ x ∈ S.boundary, ∃ p ∈ S.marked, p ∈ connectedComponentIn S.boundary x) :
    Submodule.span R (signedMullerBasis S u) = ⊤ := by
  have hword : cornerWordSpan S u ≤ Submodule.span R (signedMullerBasis S u) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, β, hl, hβ, rfl⟩
    obtain ⟨L, rfl⟩ : ∃ L : List (CornerLetter S), L.map (CornerLetter.val u) = l := by
      induction l with
      | nil => exact ⟨[], rfl⟩
      | cons d l ih =>
        obtain ⟨p, ψ, hψ, rfl⟩ := hl d (List.mem_cons_self ..)
        obtain ⟨L, rfl⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
        exact ⟨⟨(p, ψ), hψ⟩ :: L, rfl⟩
    exact word_mem hproper hb _ L β hβ rfl
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, rfl⟩ := quotientMap_surjective (S := S) (u := u) x
  refine (Submodule.span_le (p := (Submodule.span R (signedMullerBasis S u)).comap
    (quotientMap S u).toLinearMap)).2 ?_
      ((StatedSkeinAlgebra.span_simple_eq_top u hb).ge (Submodule.mem_top (x := y)))
  rintro _ ⟨β, -, -, rfl⟩
  exact hword (mk_mem_cornerWordSpan hb hproper β)

end ReducedStatedSkeinAlgebra

end Canon.Skein

end
