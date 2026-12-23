import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Join

/-!
# Cutting arrangements at points

A ribbon graph is a joinable arrangement. Such an arrangement can be cut at finitely many points,
so that these lie neither inside an arc nor on a circle, without changing its picture.

## Main definitions

* `Canon.EmbeddedRibbonGraph.arrangement`, `Canon.Skein.RibbonArrangement.innerPoints`.

## Main results

* `Canon.Skein.RibbonArrangement.IsJoinable.exists_split`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open Skein

namespace EmbeddedRibbonGraph

variable (T : EmbeddedRibbonGraph κ Coupon I M)

/-- The pieces of a ribbon graph as an arrangement. -/
def arrangement : RibbonArrangement κ Coupon I M where
  Loop := Fin T.numLoops
  Arc := Fin T.numEdges
  Square := Fin T.numCoupons
  finite_loop := inferInstance
  finite_arc := inferInstance
  finite_square := inferInstance
  loop := T.loop
  arc := T.edge
  square := T.coupon
  loopColour := T.loopColour
  arcColour := T.edgeColour
  label := T.label

/-- An end is attached in the arrangement when it is at a place. -/
lemma isAttached_arrangement {i : Fin T.numEdges} {b : Fin 2} {x : Σ c, (T.label c).Port}
    (h : T.endpoint (i, b) = Sum.inl x) : T.arrangement.IsAttached (i, b) :=
  ⟨⟨x.1, x.2⟩, (T.attached i b x.1 x.2 h).2.2.1⟩

/-- The pieces of a ribbon graph form a joinable arrangement. -/
lemma isJoinable_arrangement : T.arrangement.IsJoinable where
  loop_regular i := ⟨T.contMDiffOn_band (Sum.inl i),
    fun t _ => T.linearIndependent_band (Sum.inl i) (mem_univ t)⟩
  loop_periodic := T.isFramedLinkBand.periodic
  loop_injective := T.isFramedLinkBand.injective
  arc_regular i := ⟨T.smooth_edge i, T.independent_edge i⟩
  arc_meet k l s hs t ht h := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (T.injOn_edge (x₁ := (k, s)) (x₂ := (l, t)) hs ht h)
    exact .inl ⟨h1, h2⟩
  loop_ne_arc := T.loop_ne_edge
  smooth_square := T.smooth_coupon
  immersed_square := T.immersed_coupon
  injOn_square c d p hp q hq h :=
    Prod.ext_iff.1 (T.injOn_coupon (x₁ := (c, p)) (x₂ := (d, q)) hp hq h)
  loop_notMem_square := T.loop_notMem_coupon
  arc_notMem_square := T.edge_notMem_coupon
  end_notMem_square := fun ⟨i, b⟩ hq c => by
    rcases hx : T.endpoint (i, b) with x | k
    · exact absurd (T.isAttached_arrangement hx) hq
    · exact T.end_notMem_coupon i b k hx c
  port_used := fun ⟨c, p⟩ => by
    obtain ⟨⟨i, b⟩, hq⟩ := T.endpoint.surjective (Sum.inl ⟨c, p⟩)
    exact ⟨(i, b), (T.attached i b c p hq).2.2.1⟩
  attached k b c p h := by
    rcases hx : T.endpoint (k, b) with ⟨c', q⟩ | e
    · obtain ⟨h1, h2, h3, h4⟩ := T.attached k b c' q hx
      have hpos : T.coupon c' ((T.label c').portPoint q) = T.coupon c ((T.label c).portPoint p) :=
        h3.symm.trans h
      obtain ⟨hc, hp⟩ := Prod.ext_iff.1 (T.injOn_coupon (x₁ := (c', (T.label c').portPoint q))
        (x₂ := (c, (T.label c).portPoint p)) ((T.label c').portPoint_mem q)
        ((T.label c).portPoint_mem p) hpos)
      obtain rfl : c' = c := hc
      obtain rfl := (T.label c').portPoint_injective hp
      exact ⟨h1, h2, h4⟩
    · exact absurd ⟨_, (T.label c).portPoint_mem p, h.symm⟩ (T.end_notMem_coupon k b e hx c)

/-- The picture of the arrangement is that of the graph. -/
lemma picture_arrangement : T.arrangement.picture = RibbonPicture.ofGraph T := by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) rfl
  · rintro (h | h) <;> obtain ⟨i, t, ht, r, hr, rfl⟩ := mem_iUnion.1 h
    exacts [⟨Sum.inl i, t, mem_univ t, r, hr, rfl⟩, ⟨Sum.inr i, t, ht, r, hr, rfl⟩]
  · rintro ⟨i | i, t, ht, r, hr, rfl⟩
    exacts [.inl (mem_iUnion.2 ⟨i, t, mem_univ t, r, hr, rfl⟩),
      .inr (mem_iUnion.2 ⟨i, t, ht, r, hr, rfl⟩)]

/-- A set without free ends of the graph has all its ends paired. -/
lemma isPairedIn_arrangement {S : Set M}
    (h : ∀ i b k, T.endpoint (i, b) = Sum.inr k → (T.edge i ((b : ℕ) : ℝ)).proj ∉ S) :
    T.arrangement.IsPairedIn S := by
  have key : ∀ i b, ¬T.arrangement.IsAttached (i, b) →
      T.arrangement.endPoint (i, b) ∈ S → False := fun i b hn hm => by
    rcases hx : T.endpoint (i, b) with x | k
    exacts [hn (T.isAttached_arrangement hx), h i b k hx hm]
  exact fun i => ⟨fun hn hm => (key i 1 hn hm).elim, fun hn hm => (key i 0 hn hm).elim⟩

end EmbeddedRibbonGraph

namespace Skein.RibbonArrangement

variable (A : RibbonArrangement κ Coupon I M)

/-- The points inside arcs and those of circles. -/
def innerPoints : Set M :=
  (⋃ i, range fun t => (A.loop i t).proj) ∪ ⋃ k, (fun t => (A.arc k t).proj) '' Ioo 0 1

variable {A}

namespace IsJoinable

variable (hA : A.IsJoinable)
include hA

/-- A circle can be cut at a point into an arc that goes on as itself. -/
lemma exists_split_loop (j : A.Loop) (s : ℝ) :
    ∃ B : RibbonArrangement κ Coupon I M, B.IsJoinable ∧ B.picture = A.picture ∧
      (∀ S, A.IsPairedIn S → B.IsPairedIn S) ∧
      B.innerPoints ⊆ A.innerPoints \ {(A.loop j s).proj} := by
  classical
  set new : ℝ → TangentBundle I M := fun x => A.loop j (s + x)
  have hs : ContDiff ℝ ∞ fun x : ℝ => s + x := contDiff_const.add contDiff_id
  have hI := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  have hnew : IsRegularBand new (Icc 0 1) :=
    (hA.loop_regular j).comp hs (fun x => by simp) (mapsTo_univ _ _) hI
  let arc' : Option A.Arc → ℝ → TangentBundle I M := fun o => o.elim new A.arc
  let B : RibbonArrangement κ Coupon I M :=
    { Loop := {i // i ≠ j}, Arc := Option A.Arc, Square := A.Square
      finite_loop := inferInstance, finite_arc := inferInstance, finite_square := inferInstance
      loop := fun i => A.loop i.1, arc := arc', square := A.square
      loopColour := fun i => A.loopColour i.1
      arcColour := fun o => o.elim (A.loopColour j) A.arcColour, label := A.label }
  have hsm : ∀ u, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (A.loop j) u := fun u =>
    contMDiffOn_univ.1 (hA.loop_regular j).smooth u
  have hself : B.IsJunction none none := by
    refine ⟨fun u => A.loop j (s + u), fun x => x - 1, id, rfl, Eventually.of_forall fun u =>
      (hsm _).comp u hs.contMDiff.contMDiffAt, contDiff_id.sub contDiff_const, fun x => by simp,
      sub_self 1, contDiff_id, fun x => by simp, rfl, Eventually.of_forall fun x => ?_, .rfl⟩
    show A.loop j (s + x) = A.loop j (s + (x - 1))
    rw [← add_sub_assoc, hA.loop_periodic j |>.sub_eq]
  have hJ : ∀ {a a'}, A.IsJunction a a' → B.IsJunction (some a) (some a') := fun h =>
    h.of_hasEndAs (.refl _ _) (.refl _ _) rfl rfl
  have hends : ∀ b : Fin 2, ∀ c, B.endPoint (none, b) ∉ A.square c '' Icc (0 : ℝ × ℝ) 1 :=
    fun b c => hA.loop_notMem_square j _ c
  have hatt : ∀ {a b}, A.IsAttached (a, b) → B.IsAttached (some a, b) := fun ⟨z, hz⟩ => ⟨z, hz⟩
  refine ⟨B, ?_, ?_, fun S hS => ?_, ?_⟩
  · exact
    { loop_regular := fun i => hA.loop_regular _
      loop_periodic := fun i => hA.loop_periodic _
      loop_injective := fun i i' x y h => by
        obtain ⟨e, hk⟩ := hA.loop_injective _ _ x y h
        exact ⟨Subtype.ext e, hk⟩
      arc_regular := fun o => by
        cases o with
        | none => exact hnew
        | some a => exact hA.arc_regular a
      arc_meet := fun o o' x hx y hy h => by
        cases o with
        | none =>
          cases o' with
          | none =>
            obtain ⟨-, k, hk⟩ := hA.loop_injective j j (s + x) (s + y) h
            have hk1 : ((k : ℤ) : ℝ) ≤ 1 := by linarith [hx.1, hy.2]
            have hk2 : (-1 : ℝ) ≤ k := by linarith [hx.2, hy.1]
            have hk1' : k ≤ 1 := by exact_mod_cast hk1
            have hk2' : -1 ≤ k := by exact_mod_cast hk2
            interval_cases k <;> push_cast at hk
            · exact .inr (.inl ⟨by linarith [hx.2, hy.1], by linarith [hx.2, hy.1], hself⟩)
            · exact .inl ⟨rfl, by linarith⟩
            · exact .inr (.inr ⟨by linarith [hx.1, hy.2], by linarith [hx.1, hy.2], hself⟩)
          | some a => exact absurd h (hA.loop_ne_arc j a _ y hy)
        | some a =>
          cases o' with
          | none => exact absurd h.symm (hA.loop_ne_arc j a _ x hx)
          | some a' =>
            rcases hA.arc_meet a a' x hx y hy h with h | h | h
            exacts [.inl ⟨congrArg some h.1, h.2⟩, .inr (.inl ⟨h.1, h.2.1, hJ h.2.2⟩),
              .inr (.inr ⟨h.1, h.2.1, hJ h.2.2⟩)]
      loop_ne_arc := fun i o x y hy h => by
        cases o with
        | none => exact i.2 (hA.loop_injective _ _ x (s + y) h).1
        | some a => exact hA.loop_ne_arc _ a x y hy h
      smooth_square := hA.smooth_square
      immersed_square := hA.immersed_square
      injOn_square := hA.injOn_square
      loop_notMem_square := fun i => hA.loop_notMem_square _
      arc_notMem_square := fun o x hx c => by
        cases o with
        | none => exact hA.loop_notMem_square j _ c
        | some a => exact hA.arc_notMem_square a x hx c
      end_notMem_square := fun q hq c => by
        obtain ⟨o, b⟩ := q
        cases o with
        | none => exact hends b c
        | some a => exact hA.end_notMem_square (a, b) (mt hatt hq) c
      port_used := fun z => by
        obtain ⟨⟨a, b⟩, hq⟩ := hA.port_used z
        exact ⟨(some a, b), hq⟩
      attached := fun o b c p h => by
        cases o with
        | none => exact absurd ⟨_, (A.label c).portPoint_mem p, h.symm⟩ (hends b c)
        | some a => exact hA.attached a b c p h }
  · have hk : framedPoints new (A.loopColour j) (Icc 0 1) =
        framedPoints (A.loop j) (A.loopColour j) univ := by
      have hp : Periodic (fun x => A.loop j (s + x)) 1 := fun x => by
        simp only [← add_assoc]
        exact hA.loop_periodic j _
      rw [← framedPoints_univ ((hA.loop_regular j).comp hs (fun x => by simp) (mapsTo_univ _ _)
        uniqueDiffOn_univ) hp]
      exact framedPoints_comp (hA.loop_regular j) hs (fun x => by simp) (mapsTo_univ _ _)
        (fun y _ => ⟨y - s, mem_univ _, by ring⟩) uniqueDiffOn_univ
    refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) rfl
    · rintro (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
      · exact .inl (mem_iUnion.2 ⟨i.1, hi⟩)
      · cases i with
        | none => exact .inl (mem_iUnion.2 ⟨j, hk ▸ hi⟩)
        | some a => exact .inr (mem_iUnion.2 ⟨a, hi⟩)
    · rintro (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
      · by_cases e : i = j
        · subst e
          exact .inr (mem_iUnion.2 ⟨none, show d ∈ framedPoints new _ _ from hk.symm ▸ hi⟩)
        · exact .inl (mem_iUnion.2 ⟨⟨i, e⟩, hi⟩)
      · exact .inr (mem_iUnion.2 ⟨some i, hi⟩)
  · intro o
    cases o with
    | none => exact ⟨fun _ _ => ⟨none, hself⟩, fun _ _ => ⟨none, hself⟩⟩
    | some a =>
      exact ⟨fun hn hm => ((hS a).1 (mt hatt hn) hm).elim fun l hl => ⟨some l, hJ hl⟩,
        fun hn hm => ((hS a).2 (mt hatt hn) hm).elim fun l hl => ⟨some l, hJ hl⟩⟩
  · rintro x (h | h) <;> simp only [mem_iUnion] at h
    · obtain ⟨i, t, rfl⟩ := h
      refine ⟨.inl (mem_iUnion.2 ⟨i.1, t, rfl⟩), fun e => i.2 ?_⟩
      exact (hA.loop_injective _ _ t s e).1
    · obtain ⟨o, t, ht, rfl⟩ := h
      cases o with
      | none =>
        refine ⟨.inl (mem_iUnion.2 ⟨j, s + t, rfl⟩), fun e => ?_⟩
        obtain ⟨-, k, hk⟩ := hA.loop_injective j j (s + t) s e
        have hk1 : ((k : ℤ) : ℝ) < 0 := by linarith [ht.1]
        have hk2 : (-1 : ℝ) < k := by linarith [ht.2]
        have hk1' : k < 0 := by exact_mod_cast hk1
        have hk2' : -1 < k := by exact_mod_cast hk2
        omega
      | some a =>
        exact ⟨.inr (mem_iUnion.2 ⟨a, t, ht, rfl⟩),
          fun e => hA.loop_ne_arc j a s t (Ioo_subset_Icc_self ht) (e : _ = _).symm⟩

/-- An arc can be cut at an inner point into two. -/
lemma exists_split_arc (k : A.Arc) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ B : RibbonArrangement κ Coupon I M, B.IsJoinable ∧ B.picture = A.picture ∧
      (∀ S, A.IsPairedIn S → B.IsPairedIn S) ∧
      B.innerPoints ⊆ A.innerPoints \ {(A.arc k s).proj} := by
  classical
  have hf₁ : ContDiff ℝ ∞ fun x : ℝ => s * x := contDiff_const.mul contDiff_id
  have hf₂ : ContDiff ℝ ∞ fun x : ℝ => s + (1 - s) * x :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have hd₁ : ∀ x : ℝ, 0 < deriv (fun x : ℝ => s * x) x := fun x => by simp [hs.1]
  have hd₂ : ∀ x : ℝ, 0 < deriv (fun x : ℝ => s + (1 - s) * x) x := fun x => by simp [hs.2]
  have hI := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
  have hm₁ : MapsTo (fun x : ℝ => s * x) (Icc 0 1) (Icc 0 s) := fun x hx =>
    ⟨mul_nonneg hs.1.le hx.1, mul_le_of_le_one_right hs.1.le hx.2⟩
  have hm₂ : MapsTo (fun x : ℝ => s + (1 - s) * x) (Icc 0 1) (Icc s 1) := fun x hx =>
    ⟨by nlinarith [hx.1, hs.2], by nlinarith [hx.2, hs.2]⟩
  have hsub₁ : Icc 0 s ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hs.2.le
  have hsub₂ : Icc s 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hs.1.le
  set low : ℝ → TangentBundle I M := fun x => A.arc k (s * x)
  set high : ℝ → TangentBundle I M := fun x => A.arc k (s + (1 - s) * x)
  let arc' : Option A.Arc → ℝ → TangentBundle I M :=
    fun o => o.elim high fun a => if a = k then low else A.arc a
  let B : RibbonArrangement κ Coupon I M :=
    { Loop := A.Loop, Arc := Option A.Arc, Square := A.Square
      finite_loop := inferInstance, finite_arc := inferInstance, finite_square := inferInstance
      loop := A.loop, arc := arc', square := A.square
      loopColour := A.loopColour
      arcColour := fun o => A.arcColour (o.getD k), label := A.label }
  let top : A.Arc → Option A.Arc := fun a => if a = k then none else some a
  have hcol : ∀ a, B.arcColour (top a) = A.arcColour a := fun a => by
    by_cases h : a = k <;> simp [B, top, h]
  have hend₀ : ∀ a : A.Arc, HasEndAs (arc' (some a)) (A.arc a) 0 := fun a => by
    by_cases h : a = k
    · refine ⟨fun x => s * x, hf₁, hd₁, by simp, Eventually.of_forall fun x => ?_⟩
      simp [arc', low, h]
    · simpa [arc', h] using HasEndAs.refl (A.arc a) 0
  have hend₁ : ∀ a : A.Arc, HasEndAs (arc' (top a)) (A.arc a) 1 := fun a => by
    by_cases h : a = k
    · refine ⟨fun x => s + (1 - s) * x, hf₂, hd₂, by simp, Eventually.of_forall fun x => ?_⟩
      simp [arc', top, high, h]
    · simpa [arc', top, h] using HasEndAs.refl (A.arc a) 1
  have hJ : ∀ {a a'}, A.IsJunction a a' → B.IsJunction (top a) (some a') := fun {a a'} h =>
    h.of_hasEndAs (hend₁ a) (hend₀ a') (hcol a) rfl
  have hmid : B.IsJunction (some k) none := by
    refine ⟨fun u => A.arc k (s + u), fun x => s * x - s, fun x => (1 - s) * x, rfl, ?_,
      hf₁.sub contDiff_const, fun x => by simp [hs.1], by ring,
      contDiff_const.mul contDiff_id, fun x => by simp [hs.2], mul_zero _,
      Eventually.of_forall fun x => ?_, Eventually.of_forall fun x => rfl⟩
    · have hev : ∀ᶠ u in 𝓝 (0 : ℝ), s + u ∈ Ioo (0 : ℝ) 1 :=
        ((continuous_const.add continuous_id).tendsto' 0 s (by simp)).eventually
          (Ioo_mem_nhds hs.1 hs.2)
      filter_upwards [hev] with u hu
      exact ((hA.arc_regular k).smooth.contMDiffAt (Icc_mem_nhds hu.1 hu.2)).comp u
        (contDiff_const.add contDiff_id).contMDiff.contMDiffAt
    · show arc' (some k) x = A.arc k (s + (s * x - s))
      simp [arc', low]
  have hpm₁ : (B.arc (some k) 1).proj = (A.arc k s).proj := by simp [B, arc', low]
  have hpm₀ : (B.arc none 0).proj = (A.arc k s).proj := by simp [B, arc', high]
  have hsrc : ∀ o : Option A.Arc, ∀ x ∈ Icc (0 : ℝ) 1, ∃ (a : A.Arc) (x' : ℝ),
      x' ∈ Icc (0 : ℝ) 1 ∧ B.arc o x = A.arc a x' ∧ (x ∈ Ioo (0 : ℝ) 1 → x' ∈ Ioo (0 : ℝ) 1) ∧
      ((∃ a₀, o = some a₀ ∧ a₀ ≠ k ∧ a = a₀ ∧ x' = x) ∨ (o = some k ∧ a = k ∧ x' = s * x) ∨
        (o = none ∧ a = k ∧ x' = s + (1 - s) * x)) := by
    intro o x hx
    rcases o with _ | a
    · exact ⟨k, _, hsub₂ (hm₂ hx), rfl,
        fun h => ⟨by nlinarith [h.1, hs.1, hs.2], by nlinarith [h.2, hs.2]⟩,
        .inr (.inr ⟨rfl, rfl, rfl⟩)⟩
    · by_cases h : a = k
      · subst h
        exact ⟨a, s * x, hsub₁ (hm₁ hx), by simp [B, arc', low],
          fun h => ⟨mul_pos hs.1 h.1, by nlinarith [h.2, hs.1, hs.2]⟩,
          .inr (.inl ⟨rfl, rfl, rfl⟩)⟩
      · exact ⟨a, x, hx, by simp [B, arc', h], id, .inl ⟨a, rfl, h, rfl, rfl⟩⟩
  have hhit₁ : ∀ o x a x', x ∈ Icc (0 : ℝ) 1 → x' = 1 →
      ((∃ a₀, o = some a₀ ∧ a₀ ≠ k ∧ a = a₀ ∧ x' = x) ∨ (o = some k ∧ a = k ∧ x' = s * x) ∨
        (o = none ∧ a = k ∧ x' = s + (1 - s) * x)) → x = 1 ∧ o = top a := by
    rintro o x a x' hx e (⟨a₀, rfl, ha, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨e, by simp [top, ha]⟩
    · nlinarith [hx.2, hs.1, hs.2]
    · exact ⟨by nlinarith [hx.2, hs.2], by simp [top]⟩
  have hhit₀ : ∀ o x a x', x ∈ Icc (0 : ℝ) 1 → x' = 0 →
      ((∃ a₀, o = some a₀ ∧ a₀ ≠ k ∧ a = a₀ ∧ x' = x) ∨ (o = some k ∧ a = k ∧ x' = s * x) ∨
        (o = none ∧ a = k ∧ x' = s + (1 - s) * x)) → x = 0 ∧ o = some a := by
    rintro o x a x' hx e (⟨a₀, rfl, ha, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨e, rfl⟩
    · exact ⟨(mul_eq_zero.1 e).resolve_left hs.1.ne', rfl⟩
    · nlinarith [hx.1, hs.1, hs.2]
  have hpt₀ : ∀ a, B.endPoint (some a, 0) = A.endPoint (a, 0) := fun a =>
    congrArg (fun x : TangentBundle I M => x.proj) (hend₀ a).apply_eq
  have hpt₁ : ∀ a, B.endPoint (top a, 1) = A.endPoint (a, 1) := fun a =>
    congrArg (fun x : TangentBundle I M => x.proj) (hend₁ a).apply_eq
  have hatt₀ : ∀ a, A.IsAttached (a, 0) → B.IsAttached (some a, 0) := fun a ⟨z, hz⟩ =>
    ⟨z, (hpt₀ a).trans hz⟩
  have hatt₁ : ∀ a, A.IsAttached (a, 1) → B.IsAttached (top a, 1) := fun a ⟨z, hz⟩ =>
    ⟨z, (hpt₁ a).trans hz⟩
  have hcases₁ : ∀ o : Option A.Arc, o = some k ∨ ∃ a, o = top a := fun o => by
    rcases o with _ | a
    · exact .inr ⟨k, by simp [top]⟩
    · by_cases h : a = k
      exacts [.inl (h ▸ rfl), .inr ⟨a, by simp [top, h]⟩]
  have hmidSq : ∀ c, (A.arc k s).proj ∉ A.square c '' Icc (0 : ℝ × ℝ) 1 :=
    hA.arc_notMem_square k s hs
  refine ⟨B, ?_, ?_, fun S hS => ?_, ?_⟩
  · exact
    { loop_regular := hA.loop_regular
      loop_periodic := hA.loop_periodic
      loop_injective := hA.loop_injective
      arc_regular := fun o => by
        have h := (hA.arc_regular k)
        rcases o with _ | a
        · exact h.comp hf₂ hd₂ (fun x hx => hsub₂ (hm₂ hx)) hI
        · by_cases e : a = k
          · simpa [B, arc', e] using h.comp hf₁ hd₁ (fun x hx => hsub₁ (hm₁ hx)) hI
          · simpa [B, arc', e] using hA.arc_regular a
      arc_meet := fun o o' x hx y hy he => by
        obtain ⟨a, x', hx', ha, -, hc⟩ := hsrc o x hx
        obtain ⟨a', y', hy', ha', -, hc'⟩ := hsrc o' y hy
        rw [ha, ha'] at he
        rcases hA.arc_meet a a' x' hx' y' hy' he with ⟨rfl, rfl⟩ | ⟨e1, e2, hj⟩ | ⟨e1, e2, hj⟩
        · rcases hc with ⟨a₀, rfl, h1, e1, f1⟩ | ⟨rfl, e1, f1⟩ | ⟨rfl, e1, f1⟩ <;>
            rcases hc' with ⟨a₁, rfl, h2, e2, f2⟩ | ⟨rfl, e2, f2⟩ | ⟨rfl, e2, f2⟩
          · exact .inl ⟨congrArg some (e1.symm.trans e2), f1.symm.trans f2⟩
          · exact absurd (e1.symm.trans e2) h1
          · exact absurd (e1.symm.trans e2) h1
          · exact absurd (e2.symm.trans e1) h2
          · exact .inl ⟨rfl, mul_left_cancel₀ hs.1.ne' (f1.symm.trans f2)⟩
          · have := f1.symm.trans f2
            exact .inr (.inl ⟨by nlinarith [hx.2, hy.1, hs.1, hs.2],
              by nlinarith [hx.2, hy.1, hs.1, hs.2], hmid⟩)
          · exact absurd (e2.symm.trans e1) h2
          · have := f1.symm.trans f2
            exact .inr (.inr ⟨by nlinarith [hy.2, hx.1, hs.1, hs.2],
              by nlinarith [hy.2, hx.1, hs.1, hs.2], hmid⟩)
          · refine .inl ⟨rfl, mul_left_cancel₀ (sub_pos.2 hs.2).ne' ?_⟩
            linarith [f1.symm.trans f2]
        · obtain ⟨hx1, rfl⟩ := hhit₁ o x a x' hx e1 hc
          obtain ⟨hy0, rfl⟩ := hhit₀ o' y a' y' hy e2 hc'
          exact .inr (.inl ⟨hx1, hy0, hJ hj⟩)
        · obtain ⟨hy1, rfl⟩ := hhit₁ o' y a' y' hy e2 hc'
          obtain ⟨hx0, rfl⟩ := hhit₀ o x a x' hx e1 hc
          exact .inr (.inr ⟨hx0, hy1, hJ hj⟩)
      loop_ne_arc := fun i o t y hy => by
        obtain ⟨a, y', hy', ha, -⟩ := hsrc o y hy
        rw [ha]
        exact hA.loop_ne_arc i a t y' hy'
      smooth_square := hA.smooth_square
      immersed_square := hA.immersed_square
      injOn_square := hA.injOn_square
      loop_notMem_square := hA.loop_notMem_square
      arc_notMem_square := fun o x hx c => by
        obtain ⟨a, x', -, ha, hin, -⟩ := hsrc o x (Ioo_subset_Icc_self hx)
        rw [ha]
        exact hA.arc_notMem_square a x' (hin hx) c
      end_notMem_square := fun ⟨o, b⟩ => by
        revert b
        refine Fin.forall_fin_two.2 ⟨fun hq c => ?_, fun hq c => ?_⟩
        · rcases o with _ | a
          · simpa [endPoint, hpm₀] using hmidSq c
          · rw [hpt₀]
            exact hA.end_notMem_square (a, 0) (mt (hatt₀ a) hq) c
        · rcases hcases₁ o with rfl | ⟨a, rfl⟩
          · simpa [endPoint, hpm₁] using hmidSq c
          · rw [hpt₁]
            exact hA.end_notMem_square (a, 1) (mt (hatt₁ a) hq) c
      port_used := fun z => by
        obtain ⟨⟨a, b⟩, hq⟩ := hA.port_used z
        obtain rfl | rfl := end_eq_zero_or_one b
        · exact ⟨(some a, 0),
            (congrArg (fun x : TangentBundle I M => x.proj) (hend₀ a).apply_eq).trans hq⟩
        · exact ⟨(top a, 1),
            (congrArg (fun x : TangentBundle I M => x.proj) (hend₁ a).apply_eq).trans hq⟩
      attached := fun o => by
        refine Fin.forall_fin_two.2 ⟨fun c p h => ?_, fun c p h => ?_⟩
        · rcases o with _ | a
          · exact absurd ⟨_, (A.label c).portPoint_mem p,
              h.symm.trans (by simpa [endPoint] using hpm₀)⟩ (hmidSq c)
          · exact (hend₀ a).attachesAt (hA.arc_regular a) (hA.attached a 0 c p
              ((congrArg (fun x : TangentBundle I M => x.proj) (hend₀ a).apply_eq).symm.trans h))
        · rcases hcases₁ o with rfl | ⟨a, rfl⟩
          · exact absurd ⟨_, (A.label c).portPoint_mem p,
              h.symm.trans (by simpa [endPoint] using hpm₁)⟩ (hmidSq c)
          · rw [hcol]
            exact (hend₁ a).attachesAt (hA.arc_regular a) (hA.attached a 1 c p
              ((congrArg (fun x : TangentBundle I M => x.proj) (hend₁ a).apply_eq).symm.trans h)) }
  · have hsu₁ : SurjOn (fun x : ℝ => s * x) (Icc 0 1) (Icc 0 s) := fun y hy =>
      ⟨y / s, ⟨div_nonneg hy.1 hs.1.le, (div_le_one hs.1).2 hy.2⟩, mul_div_cancel₀ y hs.1.ne'⟩
    have hsu₂ : SurjOn (fun x : ℝ => s + (1 - s) * x) (Icc 0 1) (Icc s 1) := fun y hy => by
      have h0 : 0 < 1 - s := sub_pos.2 hs.2
      refine ⟨(y - s) / (1 - s), ⟨div_nonneg (by linarith [hy.1]) h0.le,
        (div_le_one h0).2 (by linarith [hy.2])⟩, ?_⟩
      show s + (1 - s) * ((y - s) / (1 - s)) = y
      rw [mul_div_cancel₀ _ h0.ne']
      ring
    have hU : Icc (0 : ℝ) s ∪ Icc s 1 = Icc 0 1 := Icc_union_Icc_eq_Icc hs.1.le hs.2.le
    have hr := hA.arc_regular k
    have hk : framedPoints (A.arc k) (A.arcColour k) (Icc 0 1) =
        framedPoints low (A.arcColour k) (Icc 0 1) ∪
          framedPoints high (A.arcColour k) (Icc 0 1) := by
      rw [framedPoints_comp (hr.mono hsub₁ (uniqueDiffOn_Icc hs.1)) hf₁ hd₁ hm₁ hsu₁ hI,
        framedPoints_comp (hr.mono hsub₂ (uniqueDiffOn_Icc hs.2)) hf₂ hd₂ hm₂ hsu₂ hI,
        ← framedPoints_union (hU.symm ▸ hr) (uniqueDiffOn_Icc hs.1) (uniqueDiffOn_Icc hs.2), hU]
    refine Prod.ext (congrArg₂ (· ∪ ·) rfl (Set.ext fun d => ⟨fun h => ?_, fun h => ?_⟩)) rfl <;>
      obtain ⟨o, ho⟩ := mem_iUnion.1 h
    · rcases o with _ | a
      · exact mem_iUnion.2 ⟨k, hk ▸ Or.inr ho⟩
      · refine mem_iUnion.2 ⟨a, ?_⟩
        by_cases e : a = k
        · subst e
          exact hk ▸ Or.inl (by simpa [B, arc'] using ho)
        · simpa [B, arc', e] using ho
    · by_cases e : o = k
      · subst e
        rcases (hk ▸ ho : d ∈ _ ∪ _) with h | h
        exacts [mem_iUnion.2 ⟨some o, by simpa [B, arc'] using h⟩, mem_iUnion.2 ⟨none, h⟩]
      · exact mem_iUnion.2 ⟨some o, by simpa [B, arc', e] using ho⟩
  · intro o
    refine ⟨fun hn hm => ?_, fun hn hm => ?_⟩
    · rcases hcases₁ o with rfl | ⟨a, rfl⟩
      · exact ⟨none, hmid⟩
      · obtain ⟨l, hl⟩ := (hS a).1 (mt (hatt₁ a) hn) (hpt₁ a ▸ hm)
        exact ⟨some l, hJ hl⟩
    · rcases o with _ | a
      · exact ⟨some k, hmid⟩
      · obtain ⟨l, hl⟩ := (hS a).2 (mt (hatt₀ a) hn) (hpt₀ a ▸ hm)
        exact ⟨top l, hJ hl⟩
  · rintro x (h | h) <;> simp only [mem_iUnion] at h
    · obtain ⟨i, t, rfl⟩ := h
      exact ⟨.inl (mem_iUnion.2 ⟨i, t, rfl⟩),
        fun e => hA.loop_ne_arc i k t s (Ioo_subset_Icc_self hs) e⟩
    · obtain ⟨o, t, ht, rfl⟩ := h
      obtain ⟨a, t', ht', ha, hin, hc⟩ := hsrc o t (Ioo_subset_Icc_self ht)
      dsimp only
      rw [ha]
      refine ⟨.inr (mem_iUnion.2 ⟨a, t', hin ht, rfl⟩), fun e => ?_⟩
      rcases hA.arc_meet a k t' ht' s (Ioo_subset_Icc_self hs) e with ⟨rfl, rfl⟩ | h | h
      · rcases hc with ⟨a₀, -, h1, e1, -⟩ | ⟨-, -, f1⟩ | ⟨-, -, f1⟩
        · exact h1 e1.symm
        · nlinarith [ht.2, hs.1]
        · nlinarith [ht.1, hs.2]
      · exact hs.1.ne' h.2.1
      · exact hs.2.ne h.2.1

omit hA in
/-- A joinable arrangement can be cut so that given points lie neither inside an arc nor on a
circle, keeping the picture and the pairing of ends. -/
theorem exists_split (hA : A.IsJoinable) (X : Finset M) :
    ∃ B : RibbonArrangement κ Coupon I M, B.IsJoinable ∧ B.picture = A.picture ∧
      (∀ S, A.IsPairedIn S → B.IsPairedIn S) ∧ B.innerPoints ⊆ A.innerPoints \ X := by
  classical
  induction X using Finset.induction_on with
  | empty => exact ⟨A, hA, rfl, fun _ h => h, by simp⟩
  | insert x X _ ih =>
    obtain ⟨B, hB, hpic, hpair, hsub⟩ := ih
    obtain ⟨C, hC, hpic', hpair', hsub'⟩ : ∃ C : RibbonArrangement κ Coupon I M, C.IsJoinable ∧
        C.picture = B.picture ∧ (∀ S, B.IsPairedIn S → C.IsPairedIn S) ∧
        C.innerPoints ⊆ B.innerPoints \ {x} := by
      by_cases hx : x ∈ B.innerPoints
      · rcases hx with h | h <;> simp only [mem_iUnion] at h
        · obtain ⟨i, s, rfl⟩ := h
          exact hB.exists_split_loop i s
        · obtain ⟨k, s, hs, rfl⟩ := h
          exact hB.exists_split_arc k hs
      · exact ⟨B, hB, rfl, fun _ h => h, fun y hy => ⟨hy, fun e => hx (e ▸ hy)⟩⟩
    refine ⟨C, hC, hpic'.trans hpic, fun S h => hpair' S (hpair S h), fun y hy => ?_⟩
    obtain ⟨h1, h2⟩ := hsub' hy
    obtain ⟨h3, h4⟩ := hsub h1
    exact ⟨h3, by simp only [Finset.coe_insert, mem_insert_iff]; exact not_or.2 ⟨h2, h4⟩⟩

end IsJoinable

end Skein.RibbonArrangement

end Canon

end
