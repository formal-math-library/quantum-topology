import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.FramedCurve
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Incidence

/-!
# Arrangements of framed circles, arcs and squares

An arrangement consists of framed circles, framed arcs and labelled squares. In a joinable one
they are apart, except that an end of an arc may lie at a place of a square, as in a ribbon
graph, or at a junction, where another arc goes on along the same smooth curve. When every end
lies at a place, an arrangement is a closed ribbon graph.

## Main definitions

* `Canon.Skein.RibbonArrangement`, `Canon.Skein.RibbonArrangement.picture`,
  `Canon.Skein.RibbonArrangement.IsJunction`, `Canon.Skein.RibbonArrangement.IsJoinable`.

## Main results

* `Canon.Skein.RibbonArrangement.IsJoinable.exists_graph_of_not_junction`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

universe u v w

variable (κ : Type u) (Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type w) [TopologicalSpace M] [ChartedSpace H M]

/-- Finitely many framed circles, framed arcs and squares, with colours and labels. -/
structure RibbonArrangement where
  /-- The circles. -/
  Loop : Type
  /-- The arcs. -/
  Arc : Type
  /-- The squares. -/
  Square : Type
  finite_loop : Finite Loop
  finite_arc : Finite Arc
  finite_square : Finite Square
  /-- The circles as framed curves. -/
  loop : Loop → ℝ → TangentBundle I M
  /-- The arcs as framed curves. -/
  arc : Arc → ℝ → TangentBundle I M
  /-- The squares. -/
  square : Square → ℝ × ℝ → M
  /-- The colours of the circles. -/
  loopColour : Loop → κ
  /-- The colours of the arcs. -/
  arcColour : Arc → κ
  /-- What the squares carry. -/
  label : Square → CouponLabel κ Coupon

variable {κ Coupon I M}

/-- A framed arc attaches at its end `b` to the place `p` of a square as in a ribbon graph. -/
def AttachesAt (γ : ℝ → TangentBundle I M) (c : κ) (b : Fin 2) (sq : ℝ × ℝ → M)
    (lab : CouponLabel κ Coupon) (p : lab.Port) : Prop :=
  c = (lab.portEnd p).1 ∧ decide (b = 1) = lab.arrives p ∧
    ∃ a e : ℝ, 0 < (if (lab.portEnd p).2 then a else -a) ∧ a * e < 0 ∧
      velocityIn γ (Icc 0 1) ((b : ℕ) : ℝ) =
        a • differential 𝓘(ℝ, ℝ × ℝ) I sq (lab.portPoint p) (0, 1) ∧
      ((γ ((b : ℕ) : ℝ)).2 : E) =
        e • differential 𝓘(ℝ, ℝ × ℝ) I sq (lab.portPoint p) (1, 0)

/-- Near its end `b` the arc `γ` is the arc `γ'` after an increasing change of parameter. -/
def HasEndAs (γ γ' : ℝ → TangentBundle I M) (b : Fin 2) : Prop :=
  ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 < deriv ρ x) ∧ ρ ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ) ∧
    γ =ᶠ[𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ)] fun u => γ' (ρ u)

/-- Every arc has its own ends. -/
lemma HasEndAs.refl (γ : ℝ → TangentBundle I M) (b : Fin 2) : HasEndAs γ γ b :=
  ⟨id, contDiff_id, fun x => by simp, rfl, .rfl⟩

/-- An arc with the end of another passes through the point of that end. -/
lemma HasEndAs.apply_eq {γ γ' : ℝ → TangentBundle I M} {b : Fin 2} (h : HasEndAs γ γ' b) :
    γ ((b : ℕ) : ℝ) = γ' ((b : ℕ) : ℝ) := by
  obtain ⟨ρ, -, -, hb, he⟩ := h
  simp only [he.self_of_nhdsWithin (arcEnd_mem_Icc b), hb]

/-- An increasing function fixing an end of the unit interval keeps the interval near it. -/
lemma tendsto_nhdsWithin_end {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hm : StrictMono ρ) {b : Fin 2}
    (hb : ρ ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ)) :
    Tendsto ρ (𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ)) (𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(hρ.tendsto' _ _ hb).mono_left nhdsWithin_le_nhds, ?_⟩
  have hlim : Tendsto ρ (𝓝[Icc (0 : ℝ) 1] ((b : ℕ) : ℝ)) (𝓝 ((b : ℕ) : ℝ)) :=
    (hρ.tendsto' _ _ hb).mono_left nhdsWithin_le_nhds
  fin_cases b <;> simp at hb hlim ⊢
  · refine ⟨?_, (hlim.eventually (eventually_lt_nhds one_pos)).mono fun x hx => hx.le⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hb ▸ hm.monotone hx
  · refine ⟨(hlim.eventually (eventually_gt_nhds one_pos)).mono fun x hx => hx.le, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hb ▸ hm.monotone hx

variable [IsManifold I ∞ M]

/-- The velocity at an end is a positive multiple of that of an arc with the same end. -/
lemma HasEndAs.exists_velocity_eq {γ γ' : ℝ → TangentBundle I M} {b : Fin 2}
    (h : HasEndAs γ γ' b) (hγ' : IsRegularBand γ' (Icc 0 1)) :
    ∃ d : ℝ, 0 < d ∧ velocityIn γ (Icc 0 1) ((b : ℕ) : ℝ) =
      d • velocityIn γ' (Icc 0 1) ((b : ℕ) : ℝ) := by
  obtain ⟨ρ, hρ, hρ', hb, he⟩ := h
  have hI := arcEnd_mem_Icc b
  refine ⟨deriv ρ ((b : ℕ) : ℝ), hρ' _, ?_⟩
  rw [velocityIn_congr_nhds he hI]
  obtain ⟨V, hV, hm⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    ((tendsto_nhdsWithin_end hρ.continuous (strictMono_of_deriv_pos hρ') hb).eventually
      self_mem_nhdsWithin)
  obtain ⟨V', hV'sub, hV'o, hbV'⟩ := mem_nhds_iff.1 hV
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ∩ V') :=
    (uniqueDiffOn_Icc zero_lt_one).inter hV'o
  have hmem : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 ∩ V' := ⟨hI, hbV'⟩
  have hres := hγ'.velocityIn_comp hρ (D := Icc 0 1 ∩ V')
    (fun x hx => hm ⟨hV'sub hx.2, hx.1⟩) hmem (hu _ hmem)
  rw [hb] at hres
  rw [← hres]
  exact (DFunLike.congr_fun (mfderivWithin_inter (I := 𝓘(ℝ)) (I' := I)
    (f := fun u => (γ' (ρ u)).proj) (hV'o.mem_nhds hbV')) (1 : ℝ)).symm

/-- An arc with the end of an arc that attaches attaches too. -/
lemma HasEndAs.attachesAt {γ γ' : ℝ → TangentBundle I M} {b : Fin 2} {c : κ}
    {sq : ℝ × ℝ → M} {lab : CouponLabel κ Coupon} {p : lab.Port} (h : HasEndAs γ γ' b)
    (hγ' : IsRegularBand γ' (Icc 0 1)) (ha : AttachesAt γ' c b sq lab p) :
    AttachesAt γ c b sq lab p := by
  obtain ⟨hc, hd, a, e, hs, hae, hv, hf⟩ := ha
  obtain ⟨d, hdpos, hdv⟩ := h.exists_velocity_eq hγ'
  refine ⟨hc, hd, d * a, e, ?_, ?_, by rw [hdv, hv, mul_smul], ?_⟩
  · split_ifs at hs ⊢
    exacts [mul_pos hdpos hs, by rw [← mul_neg]; exact mul_pos hdpos hs]
  · rw [mul_assoc]
    exact mul_neg_of_pos_of_neg hdpos hae
  · rw [← hf]
    exact congrArg (fun x : TangentBundle I M => (x.2 : E)) h.apply_eq

namespace RibbonArrangement

variable (A : RibbonArrangement κ Coupon I M)

instance : Finite A.Loop := A.finite_loop

instance : Finite A.Arc := A.finite_arc

instance : Finite A.Square := A.finite_square

/-- The point of an end of an arc. -/
def endPoint (q : A.Arc × Fin 2) : M := (A.arc q.1 ((q.2 : ℕ) : ℝ)).proj

/-- The point of a place of a square. -/
def portAt (x : Σ c, (A.label c).Port) : M := A.square x.1 ((A.label x.1).portPoint x.2)

/-- An end is attached when it lies at a place. -/
def IsAttached (q : A.Arc × Fin 2) : Prop := ∃ x, A.endPoint q = A.portAt x

/-- The decorated points and the squares of an arrangement. -/
def picture : RibbonPicture κ Coupon I M :=
  ((⋃ i, framedPoints (A.loop i) (A.loopColour i) univ) ∪
      ⋃ k, framedPoints (A.arc k) (A.arcColour k) (Icc 0 1),
    range fun c => (fun p : Icc (0 : ℝ × ℝ) 1 => A.square c p, A.label c))

/-- A curve `g` that two arcs follow at their common end, each by an increasing change of
parameter. -/
structure IsJoint (k l : A.Arc) (g : ℝ → TangentBundle I M) (α β : ℝ → ℝ) : Prop where
  colour_eq : A.arcColour k = A.arcColour l
  smooth : ∀ᶠ u in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ) I.tangent ∞ g u
  smooth_left : ContDiff ℝ ∞ α
  deriv_left : ∀ x, 0 < deriv α x
  left_one : α 1 = 0
  smooth_right : ContDiff ℝ ∞ β
  deriv_right : ∀ x, 0 < deriv β x
  right_zero : β 0 = 0
  eq_left : A.arc k =ᶠ[𝓝[Icc (0 : ℝ) 1] 1] fun u => g (α u)
  eq_right : A.arc l =ᶠ[𝓝[Icc (0 : ℝ) 1] 0] fun u => g (β u)

/-- The arc `k` goes on as the arc `l`: near their ends they run along one smooth curve. -/
def IsJunction (k l : A.Arc) : Prop := ∃ g α β, A.IsJoint k l g α β

/-- The unattached ends in a set are at junctions. -/
def IsPairedIn (S : Set M) : Prop :=
  ∀ k, (¬A.IsAttached (k, 1) → A.endPoint (k, 1) ∈ S → ∃ l, A.IsJunction k l) ∧
    (¬A.IsAttached (k, 0) → A.endPoint (k, 0) ∈ S → ∃ l, A.IsJunction l k)

/-- The circles, arcs and squares meet only where ends of arcs lie at places of squares, as in a
ribbon graph, and at junctions. -/
structure IsJoinable : Prop where
  loop_regular : ∀ i, IsRegularBand (A.loop i) univ
  loop_periodic : ∀ i, Periodic (A.loop i) 1
  loop_injective : ∀ i j s t, (A.loop i s).proj = (A.loop j t).proj → i = j ∧ ∃ k : ℤ, t = s + k
  arc_regular : ∀ k, IsRegularBand (A.arc k) (Icc 0 1)
  arc_meet : ∀ k l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    (A.arc k s).proj = (A.arc l t).proj → (k = l ∧ s = t) ∨
      (s = 1 ∧ t = 0 ∧ A.IsJunction k l) ∨ (s = 0 ∧ t = 1 ∧ A.IsJunction l k)
  loop_ne_arc : ∀ i k s, ∀ t ∈ Icc (0 : ℝ) 1, (A.loop i s).proj ≠ (A.arc k t).proj
  smooth_square : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (A.square c)
  immersed_square : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
    Injective (differential 𝓘(ℝ, ℝ × ℝ) I (A.square c) p)
  injOn_square : ∀ c d, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
    A.square c p = A.square d q → c = d ∧ p = q
  loop_notMem_square : ∀ i s c, (A.loop i s).proj ∉ A.square c '' Icc (0 : ℝ × ℝ) 1
  arc_notMem_square : ∀ k, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ c,
    (A.arc k t).proj ∉ A.square c '' Icc (0 : ℝ × ℝ) 1
  end_notMem_square : ∀ q, ¬A.IsAttached q → ∀ c,
    A.endPoint q ∉ A.square c '' Icc (0 : ℝ × ℝ) 1
  port_used : ∀ x, ∃ q, A.endPoint q = A.portAt x
  attached : ∀ k b c (p : (A.label c).Port), A.endPoint (k, b) = A.portAt ⟨c, p⟩ →
    AttachesAt (A.arc k) (A.arcColour k) b (A.square c) (A.label c) p

variable {A}

/-- The two arcs at a junction have one colour. -/
lemma IsJunction.colour_eq {k l : A.Arc} (h : A.IsJunction k l) :
    A.arcColour k = A.arcColour l := by
  obtain ⟨g, α, β, h⟩ := h
  exact h.colour_eq

/-- The two arcs at a junction meet there, with one framing. -/
lemma IsJunction.arc_eq {k l : A.Arc} (h : A.IsJunction k l) : A.arc k 1 = A.arc l 0 := by
  obtain ⟨g, α, β, -, -, -, -, hα, -, -, hβ, hk, hl⟩ := h
  rw [hk.self_of_nhdsWithin (right_mem_Icc.2 zero_le_one),
    hl.self_of_nhdsWithin (left_mem_Icc.2 zero_le_one)]
  simp only [hα, hβ]

/-- The two arcs at a junction meet there. -/
lemma IsJunction.endPoint_eq {k l : A.Arc} (h : A.IsJunction k l) :
    A.endPoint (k, 1) = A.endPoint (l, 0) := by
  have := congrArg (fun x : TangentBundle I M => x.proj) h.arc_eq
  simpa [endPoint] using this

namespace IsJoinable

variable (hA : A.IsJoinable)
include hA

/-- An arc goes on as one arc at most. -/
lemma junction_right_unique {k l l' : A.Arc} (h : A.IsJunction k l) (h' : A.IsJunction k l') :
    l = l' := by
  have he : (A.arc l 0).proj = (A.arc l' 0).proj :=
    congrArg (fun x : TangentBundle I M => x.proj) (h.arc_eq.symm.trans h'.arc_eq)
  rcases hA.arc_meet l l' 0 (left_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one) he with
    h | h | h
  exacts [h.1, absurd h.1 zero_ne_one, absurd h.2.1 zero_ne_one]

/-- An arc is gone on to by one arc at most. -/
lemma junction_left_unique {k k' l : A.Arc} (h : A.IsJunction k l) (h' : A.IsJunction k' l) :
    k = k' := by
  have he : (A.arc k 1).proj = (A.arc k' 1).proj :=
    congrArg (fun x : TangentBundle I M => x.proj) (h.arc_eq.trans h'.arc_eq.symm)
  rcases hA.arc_meet k k' 1 (right_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one) he with
    h | h | h
  exacts [h.1, absurd h.2.1 one_ne_zero, absurd h.1 one_ne_zero]

/-- The ends at a junction are not attached. -/
lemma not_isAttached_of_junction {k l : A.Arc} (h : A.IsJunction k l) :
    ¬A.IsAttached (k, 1) ∧ ¬A.IsAttached (l, 0) := by
  have key : ∀ x, A.endPoint (k, 1) = A.portAt x → False := fun ⟨c, p⟩ hx => by
    have h1 := (hA.attached k 1 c p hx).2.1
    have h0 := (hA.attached l 0 c p (h.endPoint_eq.symm.trans hx)).2.1
    exact absurd (h1.trans h0.symm) (by decide)
  exact ⟨fun ⟨x, hx⟩ => key x hx, fun ⟨x, hx⟩ => key x (h.endPoint_eq.trans hx)⟩

/-- A joinable arrangement without junctions is a ribbon graph, whose free ends lie outside every
set in which the unattached ends are paired. -/
theorem exists_graph_of_not_junction (hno : ∀ k l, ¬A.IsJunction k l) {S : Set M}
    (hp : A.IsPairedIn S) :
    ∃ T : EmbeddedRibbonGraph κ Coupon I M, RibbonPicture.ofGraph T = A.picture ∧
      ∀ i b e, T.endpoint (i, b) = Sum.inr e → (T.edge i ((b : ℕ) : ℝ)).proj ∉ S := by
  classical
  set eL := (Finite.equivFin A.Loop).symm
  set eA := (Finite.equivFin A.Arc).symm
  set eC := (Finite.equivFin A.Square).symm
  let P : RibbonPieces κ Coupon I M := ⟨Nat.card A.Loop, Nat.card A.Arc, Nat.card A.Square,
    fun i => A.loop (eL i), fun k => A.arc (eA k), fun c => A.square (eC c),
    fun i => A.loopColour (eL i), fun k => A.arcColour (eA k), fun c => A.label (eC c)⟩
  have hPatt : ∀ q : Fin P.numEdges × Fin 2, A.IsAttached (eA q.1, q.2) → P.IsAttached q :=
    fun q hq => by
      obtain ⟨⟨c, p⟩, hx⟩ := hq
      obtain ⟨c, rfl⟩ := eC.surjective c
      exact ⟨⟨c, p⟩, hx⟩
  have hP : P.IsValid :=
    { isFramedLinkBand :=
        { smooth := fun i => contMDiffOn_univ.1 (hA.loop_regular _).smooth
          periodic := fun i => hA.loop_periodic _
          injective := fun i j s t h => by
            obtain ⟨he, hk⟩ := hA.loop_injective _ _ s t h
            exact ⟨eL.injective he, hk⟩
          independent := fun i t => by
            have := (hA.loop_regular (eL i)).independent t (mem_univ t)
            simp only [velocityIn, mfderivWithin_univ] at this
            exact this }
      smooth_edge := fun k => (hA.arc_regular _).smooth
      independent_edge := fun k t ht => (hA.arc_regular _).independent t ht
      smooth_coupon := fun c => hA.smooth_square _
      immersed_coupon := fun c => hA.immersed_square _
      injOn_edge := fun x hx y hy h => by
        rcases hA.arc_meet _ _ _ hx _ hy h with h | h | h
        exacts [Prod.ext (eA.injective h.1) h.2, absurd h.2.2 (hno _ _), absurd h.2.2 (hno _ _)]
      injOn_coupon := fun x hx y hy h => by
        obtain ⟨h1, h2⟩ := hA.injOn_square _ _ _ hx _ hy h
        exact Prod.ext (eC.injective h1) h2
      loop_ne_edge := fun i j s t ht => hA.loop_ne_arc _ _ s t ht
      loop_notMem_coupon := fun i s c => hA.loop_notMem_square _ s _
      edge_notMem_coupon := fun k t ht c => hA.arc_notMem_square _ t ht _
      free_notMem := fun q hq c => hA.end_notMem_square _ (mt (hPatt q) hq) _
      port_used := fun ⟨c, p⟩ => by
        obtain ⟨⟨k, b⟩, hq⟩ := hA.port_used ⟨eC c, p⟩
        obtain ⟨k, rfl⟩ := eA.surjective k
        exact ⟨(k, b), hq⟩
      attached := fun k b c p h => hA.attached (eA k) b (eC c) p h }
  refine ⟨hP.toGraph, Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) ?_, fun i b e he hm => ?_⟩
  · rintro ⟨e, t, ht, r, hr, rfl⟩
    rcases e with i | i
    · exact .inl (mem_iUnion.2 ⟨eL i, t, mem_univ t, r, hr, rfl⟩)
    · exact .inr (mem_iUnion.2 ⟨eA i, t, ht, r, hr, rfl⟩)
  · rintro (h | h) <;> obtain ⟨i, t, ht, r, hr, rfl⟩ := mem_iUnion.1 h
    · obtain ⟨i, rfl⟩ := eL.surjective i
      exact ⟨Sum.inl i, t, mem_univ t, r, hr, rfl⟩
    · obtain ⟨i, rfl⟩ := eA.surjective i
      exact ⟨Sum.inr i, t, ht, r, hr, rfl⟩
  · exact eC.surjective.range_comp
      (fun c => ((fun p : Icc (0 : ℝ × ℝ) 1 => A.square c p, A.label c) :
        (Icc (0 : ℝ × ℝ) 1 → M) × CouponLabel κ Coupon))
  · have hn : ¬A.IsAttached (eA i, b) := mt (hPatt (i, b)) (hP.not_isAttached he)
    obtain rfl | rfl := (by fin_cases b <;> simp : b = 0 ∨ b = 1)
    · obtain ⟨l, hl⟩ := (hp (eA i)).2 hn hm
      exact hno _ _ hl
    · obtain ⟨l, hl⟩ := (hp (eA i)).1 hn hm
      exact hno _ _ hl

end IsJoinable

end RibbonArrangement

end Canon.Skein

end
