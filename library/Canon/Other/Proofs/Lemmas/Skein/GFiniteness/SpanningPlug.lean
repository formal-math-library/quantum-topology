import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningLayouts
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningRows
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepLayoutParts
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Collar

/-!
# A closed graph around a branching layout

The strands that fan out to the top face of a branching layout are ended outside the cube by small
squares, which gives a closed graph in the range of a chart with the picture of the layout in the
closed cube.

## Main definitions

* `Canon.Skein.BranchShape.plugSquare`: the squares above the cube.

## Main statements

* `Canon.Skein.BranchShape.exists_plugged`: the closed graph.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open RibbonExamples (Space)

universe u v w

/-- A ramp is at its first place below it and at its second place above it. -/
lemma ramp_eq {u v A B t : ℝ} (hAB : A < B) :
    (t ≤ A → u + (v - u) * heightRamp A B t = u) ∧
      (B ≤ t → u + (v - u) * heightRamp A B t = v) :=
  ⟨fun h => by rw [heightRamp_of_le hAB h, mul_zero, add_zero],
    fun h => by rw [heightRamp_of_ge hAB h]; ring⟩

namespace BranchShape

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {x y : TangleEnd κ} {l r : List (TangleEnd κ)} (L : BranchShape l.length r.length)

/-- The end that a fan strand shows. -/
def fanEnd (l r : List (TangleEnd κ)) : Fin l.length ⊕ Fin r.length → TangleEnd κ :=
  Sum.elim l.get r.get

/-- The place of a fan strand on the top face. -/
def fanPlace : Fin l.length ⊕ Fin r.length → ℝ :=
  Sum.elim L.leftPlace L.rightPlace

/-- Different fan strands reach different places. -/
lemma fanPlace_injective : Injective L.fanPlace := by
  rintro (i | i) (j | j) h
  · exact congrArg Sum.inl (L.leftPlace_strictMono.injective h)
  · exact absurd h ((L.leftPlace_mem i).2.trans (L.rightPlace_mem j).1).ne
  · exact absurd h ((L.leftPlace_mem j).2.trans (L.rightPlace_mem i).1).ne'
  · exact congrArg Sum.inr (L.rightPlace_strictMono.injective h)

/-- Half widths that keep the squares at the places apart exist. -/
lemma exists_plugWidth : ∃ d > 0, ∀ i j, i ≠ j → 2 * d < |L.fanPlace i - L.fanPlace j| := by
  have h : ∀ q : (Fin l.length ⊕ Fin r.length) × (Fin l.length ⊕ Fin r.length),
      ∀ᶠ d in 𝓝[>] (0 : ℝ), q.1 ≠ q.2 → 2 * d < |L.fanPlace q.1 - L.fanPlace q.2| := by
    intro q
    by_cases hq : q.1 = q.2
    · exact Eventually.of_forall fun _ h => absurd hq h
    have hpos : 0 < |L.fanPlace q.1 - L.fanPlace q.2| :=
      abs_pos.2 (sub_ne_zero.2 fun e => hq (L.fanPlace_injective e))
    filter_upwards [Ioo_mem_nhdsGT (half_pos hpos)] with d hd _ using by linarith [hd.2]
  obtain ⟨d, hd, hd0⟩ := ((eventually_all.2 h).and self_mem_nhdsWithin).exists
  exact ⟨d, hd0, fun i j hij => hd (i, j) hij⟩

variable {d : ℝ} (hd : 0 < d) (plug : ∀ z : TangleEnd κ, Coupon [z] [])

/-- The squares above the cube that end the fans. -/
def plugSquare (i : Fin l.length ⊕ Fin r.length) : FlatSquare κ Coupon :=
  centredSquare (L.fanPlace i) hd 2 one_pos ⟨[fanEnd l r i], [], plug _⟩

variable {ν : ℝ} (hν : 0 < ν) (e : Coupon [] [x, y]) (f : Coupon [x] l) (g : Coupon [y] r)

/-- Where the ends of the strands of the plugged layout lie. -/
def plugPort : (Bool ⊕ (Fin l.length ⊕ Fin r.length)) × Bool →
    Σ c, ((Sum.elim (L.square e f g) (L.plugSquare hd plug)) c).label.Port
  | (.inl k, false) => ⟨.inl none,
      .inr ⟨bif k then 1 else 0, by cases k <;> simp [square, centredSquare]⟩⟩
  | (.inl false, true) => ⟨.inl (some false), .inl (0 : Fin 1)⟩
  | (.inl true, true) => ⟨.inl (some true), .inl (0 : Fin 1)⟩
  | (.inr (.inl i), false) => ⟨.inl (some false), .inr i⟩
  | (.inr (.inr i), false) => ⟨.inl (some true), .inr i⟩
  | (.inr i, true) => ⟨.inr i, .inl (0 : Fin 1)⟩

/-- Every place of the plugged layout is used. -/
lemma plugPort_surjective : Surjective (L.plugPort hd plug e f g) := by
  rintro ⟨(_ | _ | _) | i, p | p⟩
  · exact Fin.elim0 p
  · change Fin 2 at p
    fin_cases p
    exacts [⟨(.inl false, false), rfl⟩, ⟨(.inl true, false), rfl⟩]
  · change Fin 1 at p
    obtain rfl := Subsingleton.elim p 0
    exact ⟨(.inl false, true), rfl⟩
  · exact ⟨(.inr (.inl p), false), rfl⟩
  · change Fin 1 at p
    obtain rfl := Subsingleton.elim p 0
    exact ⟨(.inl true, true), rfl⟩
  · exact ⟨(.inr (.inr p), false), rfl⟩
  · change Fin 1 at p
    obtain rfl := Subsingleton.elim p 0
    exact ⟨(.inr i, true), by rcases i with i | i <;> rfl⟩
  · exact Fin.elim0 p

/-- The end of a strand lies at its place. -/
lemma map_plugPort (q : (Bool ⊕ (Fin l.length ⊕ Fin r.length)) × Bool) :
    ((Sum.elim (L.square e f g) (L.plugSquare hd plug)) (L.plugPort hd plug e f g q).1).map
        (((Sum.elim (L.square e f g) (L.plugSquare hd plug))
          (L.plugPort hd plug e f g q).1).label.portPoint (L.plugPort hd plug e f g q).2) =
      (L.strand hν x y q.1).point ((L.strand hν x y q.1).endHeight q.2) := by
  obtain ⟨i, b⟩ := q
  rcases i with k | i | i <;> cases b
  · cases k <;>
    · refine (centredSquare_map_portPoint one_half_pos _ _ _).trans ?_
      ext j
      fin_cases j
      · exact ((ramp_eq (v := L.centre _) (show (-1 / 2 : ℝ) < -1 / 4 by norm_num)).1 le_rfl).symm
      · show (-3 / 4 : ℝ) + 1 / 4 = -1 / 2
        norm_num
      · rfl
  · cases k <;>
    · refine (centredSquare_map_portPoint (L.halfWidth_pos _) _ _ _).trans ?_
      ext j
      fin_cases j
      · refine portPlace_one.trans ((ramp_eq (show (-1 / 2 : ℝ) < -1 / 4 by norm_num)).2 ?_).symm
        show (-1 / 4 : ℝ) ≤ L.bottom _
        linarith [L.bottom_pos false, L.bottom_pos true]
      · rfl
      · rfl
  · refine (centredSquare_map_portPoint (L.halfWidth_pos false) _ _ _).trans ?_
    ext j
    fin_cases j
    · exact ((ramp_eq (L.top_lt _)).1 le_rfl).symm
    · rfl
    · rfl
  · refine (centredSquare_map_portPoint hd _ _ _).trans ?_
    ext j
    fin_cases j
    · exact portPlace_one.trans ((ramp_eq (L.top_lt _)).2
        (show L.rampEnd ≤ 2 by linarith [L.rampEnd_le])).symm
    · rfl
    · rfl
  · refine (centredSquare_map_portPoint (L.halfWidth_pos true) _ _ _).trans ?_
    ext j
    fin_cases j
    · exact ((ramp_eq (L.top_lt _)).1 le_rfl).symm
    · rfl
    · rfl
  · refine (centredSquare_map_portPoint hd _ _ _).trans ?_
    ext j
    fin_cases j
    · exact portPlace_one.trans ((ramp_eq (L.top_lt _)).2
        (show L.rampEnd ≤ 2 by linarith [L.rampEnd_le])).symm
    · rfl
    · rfl

/-- A ramp is level in its parameter above the ramp. -/
lemma deriv_fan_x (i : Fin l.length ⊕ Fin r.length) {t : ℝ} (ht : L.rampEnd < t) :
    deriv (L.strand hν x y (.inr i)).x t = 0 := by
  have h : (L.strand hν x y (.inr i)).x =ᶠ[𝓝 t] fun _ => L.fanPlace i := by
    filter_upwards [lt_mem_nhds ht] with u hu
    rcases i with i | i <;> exact (ramp_eq (L.top_lt _)).2 hu.le
  rw [h.deriv_eq, deriv_const]

/-- A strand of a branching layout is inside the cube from the sides and above the bottom. -/
lemma strand_mem (i : Bool ⊕ (Fin l.length ⊕ Fin r.length)) {t : ℝ}
    (ht : (L.strand hν x y i).lo ≤ t) :
    (L.strand hν x y i).x t ∈ Ioo (-1) 1 ∧ -1 < t ∧ (L.strand hν x y i).w t = 0 := by
  obtain ⟨w0, w1⟩ := L.wall_mem
  rcases i with k | i | i
  · have hp := portPlace_mem (c := 0) (d := 1 / 2) one_half_pos
      (show (bif k then 1 else 0) < 2 by cases k <;> simp)
    refine ⟨ramp_mem ⟨by linarith [hp.1], by linarith [hp.2]⟩ ?_ _ _ t,
      by linarith [show (-1 / 2 : ℝ) ≤ t from ht], rfl⟩
    cases k
    · exact ⟨by linarith [L.left_mem.1, L.halfWidth_pos false],
        by linarith [L.left_mem.2, L.halfWidth_pos false]⟩
    · exact ⟨by linarith [L.right_mem.1, L.halfWidth_pos true],
        by linarith [L.right_mem.2, L.halfWidth_pos true]⟩
  · exact ⟨⟨(L.left_lt hν i t).1, (L.left_lt hν i t).2.trans w1⟩,
      by linarith [show L.bottom false + L.height false ≤ t from ht, L.bottom_pos false,
        L.height_pos false], rfl⟩
  · exact ⟨⟨w0.trans (L.lt_right hν i t).1, (L.lt_right hν i t).2⟩,
      by linarith [show L.bottom true + L.height true ≤ t from ht, L.bottom_pos true,
        L.height_pos true], rfl⟩

/-- A square of the layout lies in the open cube, below the height where the fans are vertical. -/
lemma square_mem (j : Option Bool) (p : Icc (0 : ℝ × ℝ) 1) :
    |(L.square e f g j).map p 0| < 1 ∧ -1 < (L.square e f g j).map p 1 ∧
      (L.square e f g j).map p 1 < L.rampEnd ∧ (L.square e f g j).map p 2 = 0 := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, hz⟩ := (L.square e f g j).map_mem p
  refine ⟨abs_lt.2 ⟨?_, ?_⟩, ?_, ?_, hz.trans (by rcases j with _ | _ | _ <;> rfl)⟩
  all_goals
    rcases j with _ | _ | _ <;> simp [square, centredSquare] at a0 a1 b0 b1 ⊢ <;>
    linarith [L.left_mem.1, L.left_mem.2, L.right_mem.1, L.right_mem.2, L.bottom_pos false,
      L.bottom_pos true, L.height_pos false, L.height_pos true, L.top_lt false, L.top_lt true,
      L.halfWidth_pos false, L.halfWidth_pos true, L.wall_mem.1, L.wall_mem.2, L.rampEnd_le]

include hd in
/-- The squares above the cube start at height two. -/
lemma two_le_plug (i : Fin l.length ⊕ Fin r.length) (p : Icc (0 : ℝ × ℝ) 1) :
    2 ≤ (L.plugSquare hd plug i).map p 1 := by
  have := ((L.plugSquare hd plug i).map_mem p).2.1.1
  simpa [plugSquare, centredSquare] using this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

open RibbonTangle in
/-- With squares above the cube a branching layout makes a closed graph in the range of a chart,
whose picture in the closed cube is that of the layout and which is collared below the top face. -/
theorem exists_plugged [FiniteDimensional ℝ E] {o : ManifoldOrientation I M}
    {φ : RibbonExamples.Space → M} (hφ : IsPositiveEmbedding o φ) (hB : L.rampEnd < 1)
    (plug : ∀ z : TangleEnd κ, Coupon [z] []) (hν : 0 < ν) :
    ∃ S : ClosedEmbeddedRibbonGraph κ Coupon I M, S.1.image ⊆ range φ ∧
      (RibbonPicture.ofGraph S.1).restrict (φ '' closedBox) =
        ((stepPicture (L.strand hν x y) (L.square e f g)).restrict closedBox).map φ ∧
      ∃ δ, IsCollared (φ ∘ halfTurnCube) S δ := by
  obtain ⟨d, hd, hsep⟩ := L.exists_plugWidth
  set Q := Sum.elim (L.square e f g) (L.plugSquare hd plug)
  have hχ : ContMDiff (𝓡 3) I ∞ φ ∧ Injective φ ∧ ∀ p, Injective (mfderiv (𝓡 3) I φ p) :=
    ⟨hφ.2.1, hφ.1.injective, fun p => (hφ.bijective_mfderiv p).1⟩
  have hsq : ∀ (j : Option Bool) (p : ℝ × ℝ) (hp : p ∈ Icc (0 : ℝ × ℝ) 1) (i : _) (t : ℝ),
      t ∈ Ioo (L.strand hν x y i).lo (L.strand hν x y i).hi →
      (L.strand hν x y i).point t ≠ (L.square e f g j).map p := by
    intro j p hp i t ht he
    obtain ⟨a, b, -⟩ := (L.square e f g j).map_mem ⟨p, hp⟩
    have e0 : (L.strand hν x y i).x t = (L.square e f g j).map p 0 := congrArg (fun z => z 0) he
    have e1 : t = (L.square e f g j).map p 1 := congrArg (fun z => z 1) he
    have hcl : L.centre false < L.wall :=
      lt_of_le_of_lt (by linarith [L.halfWidth_pos false]) L.left_mem.2
    have hcr : L.wall < L.centre true :=
      lt_of_lt_of_le L.right_mem.1 (by linarith [L.halfWidth_pos true])
    obtain ⟨t0, t1⟩ := ht
    rw [← e0] at a
    rw [← e1] at b
    rcases j with _ | _ | _ <;> rcases i with k | i | i <;>
      simp [square, centredSquare] at a b <;>
      simp [strand, rampStrand] at t0 t1
    · linarith
    · linarith [L.bottom_pos false, L.height_pos false]
    · linarith [L.bottom_pos true, L.height_pos true]
    · cases k
      · linarith
      · have := congrArg (fun z : RibbonExamples.Space => z 0) (L.leg_point hν (x := x) (y := y)
          true (show (-1 / 4 : ℝ) ≤ t by linarith [L.bottom_pos false]))
        simp at this
        change (L.strand hν x y (.inl true)).x t = _ at this
        linarith [L.left_mem.2]
    · linarith
    · linarith [(L.lt_right hν (x := x) (y := y) i t).1, L.left_mem.2]
    · cases k
      · have := congrArg (fun z : RibbonExamples.Space => z 0) (L.leg_point hν (x := x) (y := y)
          false (show (-1 / 4 : ℝ) ≤ t by linarith [L.bottom_pos true]))
        simp at this
        change (L.strand hν x y (.inl false)).x t = _ at this
        linarith [L.right_mem.1]
      · linarith
    · linarith [(L.left_lt hν (x := x) (y := y) i t).2, L.right_mem.1]
    · linarith
  have hSS : ∀ i j, i ≠ j → ∀ s ∈ Icc (L.strand hν x y i).lo (L.strand hν x y i).hi,
      ∀ t ∈ Icc (L.strand hν x y j).lo (L.strand hν x y j).hi,
        φ ((L.strand hν x y i).point s) ≠ φ ((L.strand hν x y j).point t) := by
    intro i j hij s hs t ht he
    have he' := hφ.1.injective he
    obtain rfl : s = t := congrArg (fun z => z 1) he'
    exact L.strand_point_ne hν i j hij _ hs ht he'
  have hbij := bijective_place (χ := fun _ => φ) (S := L.strand hν x y) (χ' := fun _ => φ)
    (Q := Q) (fun _ => hφ.1.injective)
    (fun q => congrArg φ (L.map_plugPort hd plug hν e f g q).symm) hSS
    (L.plugPort_surjective hd plug e f g)
  have hL : (StepLayout.ofPlaces (fun _ => φ) (L.strand hν x y) (fun _ => φ) Q
      (L.plugPort hd plug e f g) hbij).IsLaidOut I := by
    refine StepLayout.isLaidOut_ofPlaces hbij (fun _ => hχ) (fun _ => hχ) hSS ?_ ?_ fun i b => ?_
    · intro c c' hcc p hp q hq he
      have he' := hφ.1.injective he
      have e0 := congrArg (fun z => z 0) he'
      have e1 := congrArg (fun z => z 1) he'
      simp only at e0 e1
      rcases c with j | i <;> rcases c' with j' | i'
      · obtain ⟨a, b, -⟩ := (L.square e f g j).map_mem ⟨p, hp⟩
        obtain ⟨a', b', -⟩ := (L.square e f g j').map_mem ⟨q, hq⟩
        simp only [Sum.elim_inl] at e0 e1
        rw [e0] at a
        rw [e1] at b
        rcases j with _ | _ | _ <;> rcases j' with _ | _ | _ <;>
          first
            | exact hcc rfl
            | (simp [square, centredSquare] at a b a' b'
               linarith [L.bottom_pos false, L.bottom_pos true, L.left_mem.2, L.right_mem.1])
      · have := (L.square_mem e f g j ⟨p, hp⟩).2.2.1
        have h2 := L.two_le_plug hd plug i' ⟨q, hq⟩
        simp only [Sum.elim_inl, Sum.elim_inr] at e1
        linarith [L.rampEnd_le]
      · have := (L.square_mem e f g j' ⟨q, hq⟩).2.2.1
        have h2 := L.two_le_plug hd plug i ⟨p, hp⟩
        simp only [Sum.elim_inl, Sum.elim_inr] at e1
        linarith [L.rampEnd_le]
      · obtain ⟨a, -, -⟩ := (L.plugSquare hd plug i).map_mem ⟨p, hp⟩
        obtain ⟨a', -, -⟩ := (L.plugSquare hd plug i').map_mem ⟨q, hq⟩
        simp only [Sum.elim_inr] at e0
        rw [e0] at a
        simp [plugSquare, centredSquare] at a a'
        have h := hsep i i' fun h => hcc (congrArg Sum.inr h)
        rcases abs_choice (L.fanPlace i - L.fanPlace i') with h' | h' <;> rw [h'] at h <;> linarith
    · intro i t ht c p hp he
      have he' := hφ.1.injective he
      rcases c with j | k
      · exact hsq j p hp i t ht he'
      · have h2 := L.two_le_plug hd plug k ⟨p, hp⟩
        have e1 := congrArg (fun z => z 1) he'
        simp only [Sum.elim_inr, StepStrand.point_apply_one] at e1
        have hhi : (L.strand hν x y i).hi ≤ 2 := by
          rcases i with k' | _ | _
          · show L.bottom k' ≤ 2
            linarith [L.top_lt k', L.height_pos k', L.rampEnd_le]
          all_goals exact le_rfl
        linarith [ht.2]
    · refine ⟨?_, ?_, (Q (L.plugPort hd plug e f g (i, b)).1).corner,
        (Q (L.plugPort hd plug e f g (i, b)).1).width,
        (Q (L.plugPort hd plug e f g (i, b)).1).height,
        FlatSquare.width_pos _, FlatSquare.height_pos _, Eventually.of_forall fun _ => rfl,
        L.map_plugPort hd plug hν e f g (i, b)⟩
      · rcases i with (_ | _) | _ | _ <;> cases b <;> rfl
      · rcases i with (_ | _) | _ | _ <;> cases b <;> rfl
  have hpic : RibbonPicture.ofGraph (StepLayout.graph hL).1 =
      (stepPicture (L.strand hν x y) Q).map φ := by
    rw [StepLayout.ofGraph_graph_eq, StepLayout.layoutPicture_ofPlaces, map_stepPicture_eq]
  refine ⟨StepLayout.graph hL, ?_, ?_, (1 - L.rampEnd) / 2, ?_⟩
  · rw [StepLayout.image_graph]
    rintro z (h | h) <;> obtain ⟨_, t, _, rfl⟩ := mem_iUnion.1 h <;> exact mem_range_self _
  · rw [hpic, RibbonPicture.restrict_map, hφ.1.injective.preimage_image]
    refine congrArg (RibbonPicture.map φ) (Prod.ext rfl (Set.ext fun c => ⟨?_, ?_⟩))
    · rintro ⟨⟨j | i, rfl⟩, p, hp⟩
      · exact ⟨⟨j, rfl⟩, p, hp⟩
      · have := L.two_le_plug hd plug i p
        have h1 := (abs_le.1 (hp 1)).2
        simp only [Q, Sum.elim_inr] at h1
        linarith
    · rintro ⟨⟨j, rfl⟩, p, hp⟩
      exact ⟨⟨.inl j, rfl⟩, p, hp⟩
  · have hδ : 0 < (1 - L.rampEnd) / 2 := by linarith
    have hfun : halfTurnCube = axisScale ![-1, -1, 1] := by
      funext z; ext k
      fin_cases k <;> simp [halfTurnCube]
    have hd' : ∀ z v, mfderiv (𝓡 3) I (φ ∘ halfTurnCube) z v =
        mfderiv (𝓡 3) I φ (halfTurnCube z) (halfTurnCube v) := by
      intro z v
      have hs : MDifferentiableAt (𝓡 3) (𝓡 3) halfTurnCube z := by
        rw [hfun]; exact (axisScale _).differentiableAt.mdifferentiableAt
      rw [mfderiv_comp z (hφ.2.1.mdifferentiable (by simp) _) hs]
      show mfderiv (𝓡 3) I φ (halfTurnCube z) (mfderiv (𝓡 3) (𝓡 3) halfTurnCube z v) = _
      rw [hfun, mfderiv_eq_fderiv, (axisScale _).fderiv]
      rfl
    have hpt : ∀ (e' : (StepLayout.graph hL).1.Strand) (t : ℝ),
        t ∈ (StepLayout.graph hL).1.domain e' →
        ∀ z, (StepLayout.graph hL).1.curve e' t = φ (halfTurnCube z) →
        ∃ i, ∃ s ∈ Icc (L.strand hν x y i).lo (L.strand hν x y i).hi, ∃ r : ℝ, 0 < r ∧
          halfTurnCube z = (L.strand hν x y i).point s ∧
          ((StepLayout.graph hL).1.velocity e' t : E) = mfderiv (𝓡 3) I φ (halfTurnCube z)
            (r • (L.strand hν x y i).rate • (L.strand hν x y i).slope s) ∧
          (((StepLayout.graph hL).1.band e' t).2 : E) =
            mfderiv (𝓡 3) I φ (halfTurnCube z) (L.strand hν x y i).framing := by
      intro e' t ht z hz
      have hm : ((StepLayout.graph hL).1.band e' t,
          (⟨(StepLayout.graph hL).1.curve e' t,
            (1 : ℝ) • (StepLayout.graph hL).1.velocity e' t⟩ : TangentBundle I M),
          (StepLayout.graph hL).1.strandColour e') ∈
          ((stepPicture (L.strand hν x y) Q).map φ : RibbonPicture κ Coupon I M).ribbons :=
        hpic ▸ ⟨e', t, ht, 1, one_pos, rfl⟩
      obtain ⟨q, hq, hqe⟩ := hm
      obtain ⟨i, s, hs, r, hr, rfl⟩ := (mem_ribbons_stepPicture _ _).1 hq
      simp only [Prod.mk.injEq] at hqe
      obtain ⟨hb, hv, -⟩ := hqe
      have hp : φ ((L.strand hν x y i).point ((L.strand hν x y i).height s)) =
          φ (halfTurnCube z) := (congrArg Bundle.TotalSpace.proj hb).trans hz
      have hp' := hφ.1.injective hp
      refine ⟨i, _, (L.strand hν x y i).bijOn_height.mapsTo hs, r, hr, hp'.symm, ?_, ?_⟩
      · have := congrArg (fun a : TangentBundle I M => (a.2 : E)) hv
        simp only [one_smul] at this
        rw [← hp']
        exact this.symm
      · rw [← hp']
        exact (congrArg (fun a : TangentBundle I M => (a.2 : E)) hb).symm
    refine ⟨hδ, fun e' t ht z hz he => ?_, fun e' t ht z hz he hle => ?_, fun c p hp z hz he => ?_⟩
    · obtain ⟨i, s, hs, -, -, hz', -, -⟩ := hpt e' t ht z he
      obtain ⟨h0, h1, h2⟩ := L.strand_mem hν i hs.1
      have z0 := congrArg (fun q : RibbonExamples.Space => q 0) hz'
      have z1 := congrArg (fun q : RibbonExamples.Space => q 1) hz'
      have z2 := congrArg (fun q : RibbonExamples.Space => q 2) hz'
      simp [halfTurnCube] at z0 z1 z2
      rw [← z0] at h0
      exact ⟨abs_lt.2 ⟨by linarith [h0.2], by linarith [h0.1]⟩, by simp [z2, h2], by linarith⟩
    · obtain ⟨i, s, hs, r, hr, hz', hv, hf⟩ := hpt e' t ht z he
      have z1 := congrArg (fun q : RibbonExamples.Space => q 1) hz'
      have z2 := congrArg (fun q : RibbonExamples.Space => q 2) hz'
      simp [halfTurnCube] at z1 z2
      have hs' : L.rampEnd < s := by linarith
      rcases i with k | i
      · linarith [show s ≤ L.bottom k from hs.2, L.top_lt k, L.height_pos k]
      refine ⟨z2.trans (L.strand_mem hν _ hs.1).2.2,
        halfTurnCube (r • (L.strand hν x y (.inr i)).rate • (L.strand hν x y (.inr i)).slope s),
        halfTurnCube (L.strand hν x y (.inr i)).framing, ?_, ?_, ?_, ?_, ?_⟩
      · exact hv.trans ((hd' z _).trans (congrArg _ (halfTurnCube_halfTurnCube _))).symm
      · exact hf.trans ((hd' z _).trans (congrArg _ (halfTurnCube_halfTurnCube _))).symm
      all_goals
        have hsl := L.deriv_fan_x hν (x := x) (y := y) i hs'
        have hw := (L.strand hν x y (.inr i)).width_pos
        have hr' := (L.strand hν x y (.inr i)).rate_pos
        cases hu : (L.strand hν x y (.inr i)).up <;> rw [hu] at hr' <;>
          simp [halfTurnCube, StepStrand.slope, StepStrand.framing, hu, hsl, hr.ne'] at hr' ⊢ <;>
          first
            | exact hr'.ne
            | exact hr'.ne'
            | exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr hr') hw
            | positivity
    · have hm : ((fun q : Icc (0 : ℝ × ℝ) 1 => (StepLayout.graph hL).1.coupon c q),
          (StepLayout.graph hL).1.label c) ∈
          ((stepPicture (L.strand hν x y) Q).map φ : RibbonPicture κ Coupon I M).coupons :=
        hpic ▸ ⟨c, rfl⟩
      obtain ⟨_, ⟨j, rfl⟩, hje⟩ := hm
      have hp' : (Q j).map p = halfTurnCube z :=
        hφ.1.injective ((congrFun (congrArg Prod.fst hje) ⟨p, hp⟩).trans he)
      have z0 := congrArg (fun q : RibbonExamples.Space => q 0) hp'
      have z1 := congrArg (fun q : RibbonExamples.Space => q 1) hp'
      have z2 := congrArg (fun q : RibbonExamples.Space => q 2) hp'
      rcases j with j | i
      · obtain ⟨h0, h1, h1', h2⟩ := L.square_mem e f g j ⟨p, hp⟩
        simp [Q, halfTurnCube] at z0 z1 z2
        dsimp only at h0 h1 h1' h2
        rw [z0, abs_neg] at h0
        refine ⟨fun k => ?_, by linarith⟩
        fin_cases k
        · exact h0
        · exact abs_lt.2 ⟨show -1 < z 1 by linarith [L.rampEnd_le], show z 1 < 1 by linarith⟩
        · show |z 2| < 1
          rw [← z2, h2, abs_zero]; exact one_pos
      · have := L.two_le_plug hd plug i ⟨p, hp⟩
        simp [Q, halfTurnCube] at z1
        linarith [(abs_le.1 (hz 1)).1]

end BranchShape

end Canon.Skein

end
