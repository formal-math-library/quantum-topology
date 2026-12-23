import Canon.Other.Proofs.Lemmas.Skein.Finiteness.LevelMove
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.LevelPath
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ModelBandGraph
import Canon.Other.Proofs.Lemmas.Skein.Layers.WalkKnot

/-!
# Closed walks with given crossings

A list of crossings of levels, closed up through one more crossing, is realised by a closed walk in
the band graph of the model with boundedly many steps for each crossing. The projection of the knot
of the walk, away from its first strand's crossing, has exactly these crossings, below that one.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function
open Fin.NatCast

namespace Canon.Skein

open BandModel (Plane BandData bandBox)
open Canon.ChordCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

/-- The squares passed by a walk, in turn. -/
theorem BandModel.BandData.IsWalk.exists_stops {F : Type*} {G : BandData F}
    {v w : Fin G.numVertices} {L : List (Fin G.numEdges × Bool)} (h : G.IsWalk v L w) :
    ∃ f : ℕ → Fin G.numVertices, f 0 = v ∧ f L.length = w ∧ ∀ i (hi : i < L.length),
      G.sideSquare L[i] = f i ∧ G.sideSquare (L[i].1, !L[i].2) = f (i + 1) := by
  induction h with
  | nil v => exact ⟨fun _ => v, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | @cons d l w _ ih =>
    obtain ⟨f, h0, hn, hf⟩ := ih
    refine ⟨fun i => Nat.rec (G.sideSquare d) (fun j _ => f j) i, rfl, hn, fun i hi => ?_⟩
    match i with
    | 0 => exact ⟨rfl, h0.symm⟩
    | i + 1 => exact hf i (by simpa using hi)

namespace GraphModel

variable (Γ : GraphModel o) {c : Γ.Edge → ℝ} {e₀ : Γ.Edge} {a : ℝ}

/-- The parameter at which the band of an edge passes the level of the edge. -/
def crossingTime (c : Γ.Edge → ℝ) (e : Γ.Edge) : ℝ := 10 * (c e + 3) - 1

/-- The crossing of a step of a walk in the band graph: none on a band between neighbouring
ends. -/
def stepCrossing (x : Fin Γ.bandGraph.numEdges × Bool) : List (Γ.Edge × Bool) :=
  Sum.elim (fun e => [(e, x.2)]) (fun _ => []) (Γ.bandIndex.symm x.1)

/-- The vertex at which a step of a walk ends. -/
def stepVertex (x : Fin Γ.bandGraph.numEdges × Bool) : Γ.Vertex :=
  Γ.squareVertex (Γ.squareIndex.symm (Γ.bandGraph.sideSquare x))

/-- Crossings are followed by a walk of boundedly many steps for each. -/
theorem exists_darts (hc : ∀ e, |c e| ≤ 1) {P : ℝ → Γ.middleSurface} {u b : ℝ} {v w : Γ.Vertex}
    {l : List (Γ.Edge × Bool)} (hl : Γ.Crosses c e₀ a P u b v l w) (x y : Γ.Square)
    (hx : Γ.squareVertex x = v) (hy : Γ.squareVertex y = w) :
    ∃ L, Γ.bandGraph.IsWalk (Γ.squareIndex x) L (Γ.squareIndex y) ∧
      (L.flatMap fun d => Γ.stepCrossing (d.1, !d.2)) = l ∧
      L.length ≤ (2 * Fintype.card Γ.Edge + 1) * l.length + 2 * Fintype.card Γ.Edge := by
  induction hl generalizing x with
  | nil =>
    obtain ⟨L, hL, hlen, hmem⟩ := Γ.exists_walk_of_squareVertex_eq (hx.trans hy.symm)
    refine ⟨L, hL, List.flatMap_eq_nil_iff.2 fun d hd => ?_, by simpa using hlen⟩
    obtain ⟨k, hk, -⟩ := hmem d hd
    simp [stepCrossing, hk]
  | @cons u u₁ u₂ b v w z l hu₁ hu₂ h h₁ _ _ _ ih =>
    have hv : v = Γ.endPoint (z.1, !z.2) :=
      eq_of_mem_star hc (h ⟨u₁, ⟨hu₁, le_rfl⟩, rfl⟩) (halfRect_subset_star _ h₁)
    obtain ⟨L₁, hL₁, hlen₁, hmem₁⟩ := Γ.exists_walk_of_squareVertex_eq (x := x)
      (y := .inl (z.1, !z.2)) (hx.trans hv)
    obtain ⟨L₂, hL₂, hcr₂, hlen₂⟩ := ih (.inl z) rfl hy
    have h₀ : Γ.bandGraph.sideSquare (Γ.bandIndex (.inl z.1), !z.2) =
        Γ.squareIndex (.inl (z.1, !z.2)) := Γ.sideSquare_bandIndex (.inl z.1) (!z.2)
    have h₂ : Γ.bandGraph.sideSquare (Γ.bandIndex (.inl z.1), !!z.2) = Γ.squareIndex (.inl z) := by
      rw [Bool.not_not, Γ.sideSquare_bandIndex]; rfl
    have hnil : (L₁.flatMap fun d => Γ.stepCrossing (d.1, !d.2)) = [] :=
      List.flatMap_eq_nil_iff.2 fun d hd => by
        obtain ⟨k, hk, -⟩ := hmem₁ d hd
        simp [stepCrossing, hk]
    let d₀ : Fin Γ.bandGraph.numEdges × Bool := (Γ.bandIndex (.inl z.1), !z.2)
    refine ⟨L₁ ++ d₀ :: L₂,
      (h₀.symm ▸ hL₁ : Γ.bandGraph.IsWalk _ L₁ (Γ.bandGraph.sideSquare d₀)).append
        (.cons d₀ (h₂.symm ▸ hL₂)), ?_, ?_⟩
    · rw [List.flatMap_append, hnil, List.flatMap_cons, hcr₂]
      simp [stepCrossing, d₀]
    · simp only [List.length_append, List.length_cons]
      nlinarith

variable {Γ}

/-- A square's chart stays in the disc of its vertex. -/
lemma squareChart_mem_middleDisc (x : Γ.Square) {p : Plane} (hp : p ∈ BandModel.vertexBox) :
    Γ.squareChart x p ∈ Γ.middleDisc (Γ.squareVertex x) := by
  rcases x with a | v
  exacts [⟨_, Γ.squareCoord_mem a hp, rfl⟩, ⟨_, Γ.centralSquare_mem v hp, rfl⟩]

/-- A point of the band of an edge beyond the level on one side is in the star of that end. -/
lemma edgeBand_mem_star (hc : ∀ e, |c e| ≤ 1) {e : Γ.Edge} {s : Bool} {p : Plane}
    (hp : p ∈ bandBox 58) (hs : 0 < endSign s * (bandParam p - c e)) :
    Γ.edgeBand e p ∈ Γ.star c (Γ.endPoint (e, s)) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 (hc e)
  by_cases h : |bandParam p| < 2
  · rw [Γ.edgeBand_eq_slab h, pieceAt_mem_star_iff hc (Γ.slabCoord_mem e hp h)]
    exact ⟨s, rfl, by simpa [slabCoord] using hs⟩
  · have h74 : 7 / 4 < endSign s * bandParam p := by
      rcases le_abs'.1 (not_lt.1 h) with h | h <;> cases s <;> simp [endSign] at hs ⊢ <;> linarith
    rw [Γ.edgeBand_eq_radial hp h74]
    exact .inl ⟨_, Γ.radialCoord_mem (a := (e, s)) hp h74, rfl⟩

/-- A path along the band of an edge at a height under a quarter that passes the time of the level
once has that one crossing, below the point at a quarter. -/
theorem crosses_edgeBand (hc : ∀ e, |c e| ≤ 1) {e : Γ.Edge} {d : Bool} {y : ℝ} (hy : y < 1 / 4)
    (hy' : |y| < 1) {P : ℝ → Γ.middleSurface} {u b : ℝ} {T : ℝ → ℝ} (hub : u ≤ b)
    (hT : ContinuousOn T (Icc u b)) (hmono : MonotoneOn (fun t => endSign d * T t) (Icc u b))
    (hbox : ∀ t ∈ Icc u b, T t ∈ Ioo (-(1 / 2)) (58 + 1 / 2))
    (hu : endSign d * (T u - Γ.crossingTime c e) < -1)
    (hb : 1 < endSign d * (T b - Γ.crossingTime c e))
    (hP : ∀ t ∈ Icc u b, P t = Γ.edgeBand e !₂[T t, y]) :
    Γ.Crosses c e₀ (Γ.sideOrdinate (c e₀)) P u b (Γ.endPoint (e, !d)) [(e, d)]
      (Γ.endPoint (e, d)) := by
  obtain ⟨hc₁, hc₂⟩ := abs_le.1 (hc e)
  set g := fun t => endSign d * (T t - Γ.crossingTime c e) with hg
  have hgm : MonotoneOn g (Icc u b) := fun s hs t ht hst => by
    have h : endSign d * T s ≤ endSign d * T t := hmono hs ht hst
    simp only [hg]; linarith
  have hgc : ContinuousOn g (Icc u b) := continuousOn_const.mul (hT.sub continuousOn_const)
  obtain ⟨u₁, hu₁, hgu₁⟩ := intermediate_value_Icc hub hgc
    (show (-1 : ℝ) ∈ Icc (g u) (g b) from ⟨hu.le, by simp only [hg]; linarith⟩)
  obtain ⟨u₂, hu₂, hgu₂⟩ := intermediate_value_Icc hub hgc
    (show (1 : ℝ) ∈ Icc (g u) (g b) from ⟨by simp only [hg]; linarith, hb.le⟩)
  have h12 : u₁ ≤ u₂ := le_of_not_gt fun h => by linarith [hgm hu₂ hu₁ h.le]
  have hbp : ∀ t, bandParam !₂[T t, y] - c e = (T t - Γ.crossingTime c e) / 10 := fun t => by
    simp [bandParam, crossingTime]; ring
  have hbx : ∀ t ∈ Icc u b, !₂[T t, y] ∈ bandBox 58 := fun t ht =>
    ⟨by simpa using (hbox t ht).1, by simpa using (hbox t ht).2, by simpa using hy'⟩
  have hstar : ∀ t ∈ Icc u b, ∀ s, 0 < endSign s * (T t - Γ.crossingTime c e) →
      P t ∈ Γ.star c (Γ.endPoint (e, s)) := fun t ht s hs => by
    rw [hP t ht]
    refine edgeBand_mem_star hc (hbx t ht) ?_
    rw [hbp, ← mul_div_assoc]
    linarith
  have hslab : ∀ t ∈ Icc u₁ u₂, |bandParam !₂[T t, y]| < 2 := fun t ht => by
    have ht' : t ∈ Icc u b := ⟨hu₁.1.trans ht.1, ht.2.trans hu₂.2⟩
    have h1 : -1 ≤ g t := hgu₁ ▸ hgm hu₁ ht' ht.1
    have h2 : g t ≤ 1 := hgu₂ ▸ hgm ht' hu₂ ht.2
    have h3 := hbp t
    rw [abs_lt]
    cases d <;> simp [hg, endSign] at h1 h2 <;> constructor <;> linarith
  have hhalf : ∀ t ∈ Icc u₁ u₂, ∀ s, 0 < endSign s * (T t - Γ.crossingTime c e) →
      P t ∈ Γ.halfRect c (e, s) := fun t ht s hs => by
    have ht' : t ∈ Icc u b := ⟨hu₁.1.trans ht.1, ht.2.trans hu₂.2⟩
    rw [hP t ht', Γ.edgeBand_eq_slab (hslab t ht)]
    refine ⟨_, ⟨Γ.slabCoord_mem e (hbx t ht') (hslab t ht), ?_⟩, rfl⟩
    show 0 < endSign s * (Γ.slabCoord _ 0 - c e)
    simp only [slabCoord, Matrix.cons_val_zero]
    rw [hbp, ← mul_div_assoc]
    linarith
  refine .cons (e, d) hu₁.1 h12 ?_ (hhalf u₁ (left_mem_Icc.2 h12) (!d) ?_)
    (hhalf u₂ (right_mem_Icc.2 h12) d (by simp only [hg] at hgu₂; linarith)) ?_
    (.nil hu₂.2 ?_)
  · rintro _ ⟨t, ht, rfl⟩
    have h : g t ≤ -1 := hgu₁ ▸ hgm ⟨ht.1, ht.2.trans hu₁.2⟩ hu₁ ht.2
    refine hstar t ⟨ht.1, ht.2.trans hu₁.2⟩ (!d) ?_
    cases d <;> simp [hg, endSign] at h ⊢ <;> linarith
  · cases d <;> simp [hg, endSign] at hgu₁ ⊢ <;> linarith
  · rintro _ ⟨t, ht, rfl⟩
    have ht' : t ∈ Icc u b := ⟨hu₁.1.trans ht.1, ht.2.trans hu₂.2⟩
    rw [hP t ht', Γ.edgeBand_eq_slab (hslab t ht)]
    refine ⟨_, ⟨Γ.slabCoord_mem e (hbx t ht') (hslab t ht), fun he h0 => ?_⟩, rfl⟩
    subst he
    simp only [slabCoord, Matrix.cons_val_zero] at h0
    simp only [slabCoord, Matrix.cons_val_one, Matrix.cons_val_fin_one, h0, sideOrdinate]
    have hg0 : 0 < Γ.bandProfile (c e) :=
      (Γ.bandProfile_bounds ((hc e).trans_lt (by norm_num))).1
    refine mul_lt_mul_of_pos_left ?_ hg0
    have hk := Γ.portScale_pos
    have hkl := Γ.portScale_le
    have hpi := Real.two_le_pi
    obtain ⟨hy₁, -⟩ := abs_lt.1 hy'
    have hlo : -(Γ.portScale / 2) < Γ.portScale * y / 2 := by nlinarith
    have hlt : Γ.portScale * y / 2 < Γ.portScale / 8 := by nlinarith
    exact Real.strictMonoOn_tan ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hlt
  · rintro _ ⟨t, ht, rfl⟩
    have h : 1 ≤ g t := hgu₂ ▸ hgm hu₂ ⟨hu₂.1.trans ht.1, ht.2⟩ ht.1
    refine hstar t ⟨hu₂.1.trans ht.1, ht.2⟩ d ?_
    simp only [hg] at h
    linarith

/-- Crossings are kept by an increasing change of the time. -/
theorem Crosses.comp {P : ℝ → Γ.middleSurface} {v : ℝ → ℝ} (hv : Continuous v) (hm : StrictMono v)
    {u₀ b₀ : ℝ} {z w : Γ.Vertex} {l : List (Γ.Edge × Bool)}
    (h : Γ.Crosses c e₀ a P u₀ b₀ z l w) : ∀ {u b}, v u = u₀ → v b = b₀ →
      Γ.Crosses c e₀ a (P ∘ v) u b z l w := by
  have himg : ∀ {x y : ℝ}, v '' Icc x y ⊆ Icc (v x) (v y) := fun {x y} =>
    image_subset_iff.2 fun t ht => ⟨hm.monotone ht.1, hm.monotone ht.2⟩
  induction h with
  | nil hub h =>
    intro u b hu hb
    refine .nil (hm.le_iff_le.1 (by rw [hu, hb]; exact hub)) ?_
    rw [image_comp]
    exact (image_mono (himg.trans (by rw [hu, hb]))).trans h
  | @cons u₀ t₁ t₂ b₀ z w x l h₁le h₂le h h₁ h₂ hr ht ih =>
    intro u b hu hb
    have hle : t₂ ≤ b₀ := ht.le
    have hub : u ≤ b := hm.le_iff_le.1 (by rw [hu, hb]; linarith)
    obtain ⟨s₁, -, hs₁⟩ := intermediate_value_Icc hub hv.continuousOn
      (show t₁ ∈ Icc (v u) (v b) by rw [hu, hb]; exact ⟨h₁le, by linarith⟩)
    obtain ⟨s₂, -, hs₂⟩ := intermediate_value_Icc hub hv.continuousOn
      (show t₂ ∈ Icc (v u) (v b) by rw [hu, hb]; exact ⟨by linarith, hle⟩)
    refine .cons (u₁ := s₁) (u₂ := s₂) x (hm.le_iff_le.1 (by rw [hu, hs₁]; exact h₁le))
      (hm.le_iff_le.1 (by rw [hs₁, hs₂]; exact h₂le)) ?_ (by rwa [comp_apply, hs₁])
      (by rwa [comp_apply, hs₂]) ?_ (ih hs₂ hb)
    · rw [image_comp]
      exact (image_mono (himg.trans (by rw [hu, hs₁]))).trans h
    · rw [image_comp]
      exact (image_mono (himg.trans (by rw [hs₁, hs₂]))).trans hr

variable (Γ) in
/-- The projection of the knot of a closed walk in the band graph. -/
abbrev walkShadow (w : BandModel.ClosedWalk Γ.bandGraph) (t : ℝ) : Γ.middleSurface :=
  (w.walkLoop (𝓡 2) true t).proj.1

/-- A strand of a walk in the band graph has the crossing of its step. -/
theorem crosses_strand (hc : ∀ e, |c e| ≤ 1) (w : BandModel.ClosedWalk Γ.bandGraph)
    {i : Fin (w.size + 1)} (hi : i ≠ 0) {P : ℝ → Γ.middleSurface}
    (hP : ∀ τ ∈ Icc (0 : ℝ) 1, P τ = (w.walkPiece (𝓡 2) true (i, false) τ).proj.1) :
    Γ.Crosses c e₀ (Γ.sideOrdinate (c e₀)) P 0 1 (Γ.stepVertex ((w.step i).1, !(w.step i).2))
      (Γ.stepCrossing (w.step i)) (Γ.stepVertex (w.step i)) := by
  have hG := Γ.isBandGraph_bandGraph
  set Λ := w.layout true
  set ls := w.state true
  have hls : IsState (fun s => (Γ.bandGraph.sideSquare s : ℕ)) ls := w.isState true
  have hΛ : Γ.bandGraph.IsAdmissible Λ ls := w.isAdmissible true hG.width_pos
  set r := (w.exitPort true i).1 with hr
  have hmem := w.exitPort_mem true i
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, c₁, c₂⟩ := hΛ.strand_bounds hls hG hmem
  have hlen := hG.one_le_length r.1
  set T := fun τ => Γ.bandGraph.strandCurve Λ ls r τ 0 with hT
  have hTeq : T = BandModel.pieceTime
      (BandModel.circleWidth (Γ.bandGraph.width * Λ.pos r) - 1 +
        Γ.bandGraph.speed Λ ls (r, false))
      (Γ.bandGraph.length r.1 + 1 - BandModel.circleWidth (Γ.bandGraph.width * Λ.pos r) -
        Γ.bandGraph.speed Λ ls (r, true))
      (Γ.bandGraph.speed Λ ls (r, false)) (Γ.bandGraph.speed Λ ls (r, true)) := funext fun τ => by
    simp [hT, BandData.strandCurve]
  obtain ⟨-, hTmono, -⟩ := BandModel.pieceTime_spec
    (A := BandModel.circleWidth (Γ.bandGraph.width * Λ.pos r) - 1 +
      Γ.bandGraph.speed Λ ls (r, false))
    (B := Γ.bandGraph.length r.1 + 1 - BandModel.circleWidth (Γ.bandGraph.width * Λ.pos r) -
      Γ.bandGraph.speed Λ ls (r, true)) a₁ b₁ (by rw [hr] at *; linarith)
  rw [← hTeq] at hTmono
  have hT0 : T 0 < 1 / 8 ∧ Γ.bandGraph.length r.1 - 1 / 8 < T 1 := by
    rw [hTeq, BandModel.pieceTime_start _ _ _ _ (by norm_num),
      BandModel.pieceTime_end _ _ _ _ (τ := 1) (by norm_num)]
    simp only [sub_self, mul_zero, add_zero, sub_zero]
    constructor <;> linarith
  have hbox : ∀ τ ∈ Icc (0 : ℝ) 1,
      Γ.bandGraph.strandCurve Λ ls r τ ∈ bandBox (Γ.bandGraph.length r.1) := fun τ hτ =>
    hΛ.strandCurve_mem hls hG hmem ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hTc : ContinuousOn T (Icc 0 1) := by
    rw [hTeq]
    exact (BandModel.contDiff_pieceTime.comp (contDiff_const.prodMk (contDiff_const.prodMk
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))))).continuous.continuousOn
  have hy := w.abs_place_le true hi
  set y := w.place true (w.label true i) with hydef
  have hcurve : ∀ τ, Γ.bandGraph.strandCurve Λ ls r τ = !₂[T τ, y] := fun τ => by
    ext k
    fin_cases k
    · rfl
    · rfl
  obtain ⟨ee, b, hstep⟩ : ∃ ee b, w.step i = (ee, b) := ⟨_, _, rfl⟩
  have hr1 : r.1 = ee := by rw [hr]; exact congrArg Prod.fst hstep
  obtain ⟨x, rfl⟩ := Γ.bandIndex.surjective ee
  set θ : ℝ → ℝ := fun τ => if b then τ else 1 - τ with hθ
  have hθm : ∀ τ ∈ Icc (0 : ℝ) 1, θ τ ∈ Icc (0 : ℝ) 1 := fun τ hτ => by
    cases b <;> simp [hθ] <;> exact ⟨by linarith [hτ.1, hτ.2], by linarith [hτ.1, hτ.2]⟩
  have hPθ : ∀ τ ∈ Icc (0 : ℝ) 1, P τ = Γ.bandChart x !₂[T (θ τ), y] := fun τ hτ => by
    rw [hP τ hτ, BandModel.ClosedWalk.walkPiece, if_neg (by simp), ← hcurve]
    show Γ.bandGraph.band r.1 (Γ.bandGraph.strandCurve Λ ls r
      (if (w.step i).2 then τ else 1 - τ)) = _
    rw [hstep, hr1]
    show Γ.bandChart (Γ.bandIndex.symm (Γ.bandIndex x)) _ = _
    rw [Equiv.symm_apply_apply]
  have hlenx : Γ.bandGraph.length r.1 = Γ.bandLength x := by
    rw [hr1]
    show Γ.bandLength (Γ.bandIndex.symm (Γ.bandIndex x)) = _
    rw [Equiv.symm_apply_apply]
  have hvtx : ∀ s, Γ.stepVertex (Γ.bandIndex x, s) = Γ.squareVertex (Γ.bandEnd (x, s)) :=
    fun s => by rw [stepVertex, sideSquare_bandIndex, Equiv.symm_apply_apply]
  simp only [hstep, hvtx, stepCrossing, Equiv.symm_apply_apply]
  rcases x with e | k
  · refine crosses_edgeBand hc (T := fun τ => T (θ τ)) (y := y)
      (by linarith [(abs_le.1 hy).2]) (by linarith) zero_le_one
      (hTc.comp (by cases b <;> simp [hθ] <;> fun_prop) hθm) (fun σ hσ τ hτ hστ => ?_)
      (fun τ hτ => ?_) ?_ ?_ hPθ
    · cases b <;> simp [hθ, endSign]
      · exact hTmono.monotoneOn ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
          ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ (by linarith)
      · exact hTmono.monotoneOn hσ hτ hστ
    · have h := hbox _ (hθm τ hτ)
      rw [hcurve, hlenx] at h
      exact ⟨by simpa using h.1, by simpa [bandLength] using h.2.1⟩
    · obtain ⟨hc₁, hc₂⟩ := abs_le.1 (hc e)
      rw [hlenx] at hT0
      simp only [bandLength, Sum.elim_inl] at hT0
      cases b <;> simp [hθ, endSign, crossingTime] <;> linarith [hT0.1, hT0.2]
    · obtain ⟨hc₁, hc₂⟩ := abs_le.1 (hc e)
      rw [hlenx] at hT0
      simp only [bandLength, Sum.elim_inl] at hT0
      cases b <;> simp [hθ, endSign, crossingTime] <;> linarith [hT0.1, hT0.2]
  · have hN := Γ.isNeighbour_nextEnd k
    have hend : ∀ s, Γ.squareVertex (Γ.bandEnd (.inr k, s)) = Γ.endPoint k := fun s => by
      cases s
      · rfl
      · exact hN.endPoint_eq.symm
    rw [hend, hend]
    refine .nil zero_le_one ?_
    rintro _ ⟨τ, hτ, rfl⟩
    rw [hPθ τ hτ]
    have h := hbox _ (hθm τ hτ)
    rw [hcurve, hlenx] at h
    exact .inl ⟨_, hN.chainCoord_mem h, rfl⟩

/-- A chord of a walk in the band graph stays in the star of the vertex of its square. -/
lemma walkPiece_chord_mem_star (w : BandModel.ClosedWalk Γ.bandGraph) (i : Fin (w.size + 1))
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (w.walkPiece (𝓡 2) true (i, true) τ).proj.1 ∈ Γ.star c (Γ.stepVertex (w.step i)) := by
  have hG := Γ.isBandGraph_bandGraph
  have hn := (w.isAdmissible true hG.width_pos).norm_chordCurve_lt
    (w.isState true : IsState (fun s => (Γ.bandGraph.sideSquare s : ℕ)) (w.state true)) hG
    (w.exitPort_mem true i) (τ := τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  refine .inl (squareChart_mem_middleDisc
    (Γ.squareIndex.symm (Γ.bandGraph.sideSquare (w.step i))) fun k => ?_)
  exact ((PiLp.norm_apply_le (p := 2) _ k).trans_lt hn).trans (by norm_num)

/-- Crossings are realised by a closed walk whose shadow has them away from its first
crossing. -/
theorem exists_walk_crosses (hc : ∀ e, |c e| ≤ 1) {P : ℝ → Γ.middleSurface} {u b : ℝ}
    {l : List (Γ.Edge × Bool)}
    (hl : Γ.Crosses c e₀ (Γ.sideOrdinate (c e₀)) P u b (Γ.endPoint (e₀, true)) l
      (Γ.endPoint (e₀, false))) :
    ∃ w : BandModel.ClosedWalk Γ.bandGraph, w.step 0 = (Γ.bandIndex (.inl e₀), true) ∧
      w.size + 1 ≤ (2 * Fintype.card Γ.Edge + 1) * (l.length + 1) ∧
      ∀ (x : ℝ) (v : ℝ → ℝ), 0 < x → x * (2 * (w.size + 1) : ℕ) < 1 → Continuous v →
        StrictMono v → v 0 = 0 → v 1 = 1 →
        w.walkPath (𝓡 2) true x v 0 = Γ.pieceAt (.inr e₀) !₂[c e₀, Γ.sideOrdinate (c e₀)] →
        ∃ s₁ > 0, ∀ s, 0 < s → s ≤ s₁ → Γ.Crosses c e₀ (Γ.sideOrdinate (c e₀))
          (w.walkPath (𝓡 2) true x v) s (1 - s) (Γ.endPoint (e₀, true)) l
            (Γ.endPoint (e₀, false)) := by
  have hG := Γ.isBandGraph_bandGraph
  obtain ⟨L, hL, hLl, hlen⟩ := Γ.exists_darts hc hl (.inl (e₀, true)) (.inl (e₀, false)) rfl rfl
  obtain ⟨f, hf0, hfn, hf⟩ := hL.exists_stops
  let S : Fin (L.length + 1) → Fin Γ.bandGraph.numEdges × Bool :=
    Fin.cons (Γ.bandIndex (.inl e₀), true) fun k => (L[k].1, !L[k].2)
  have hexit : ∀ i, Γ.bandGraph.sideSquare ((S i).1, (S i).2) = f i := by
    intro i
    induction i using Fin.cases with
    | zero =>
      simp only [S, Fin.cons_zero, Fin.val_zero, hf0]
      exact Γ.sideSquare_bandIndex (.inl e₀) true
    | succ k =>
      simp only [S, Fin.cons_succ, Fin.val_succ]
      exact (hf k k.2).2
  have hentry : ∀ k : Fin L.length,
      Γ.bandGraph.sideSquare ((S k.succ).1, !(S k.succ).2) = f k := fun k => by
    simp only [S, Fin.cons_succ, Bool.not_not]
    exact (hf k k.2).1
  let w : BandModel.ClosedWalk Γ.bandGraph :=
    { size := L.length
      step := S
      forward := rfl
      chain := fun i => by
        rw [hexit]
        induction i using Fin.lastCases with
        | last =>
          rw [Fin.last_add_one, Fin.val_last, hfn]
          exact (Γ.sideSquare_bandIndex (.inl e₀) false).symm
        | cast k => rw [Fin.coeSucc_eq_succ, hentry, Fin.val_castSucc] }
  refine ⟨w, rfl, ?_, fun x v hx hxK hv hm hv0 hv1 hP0 => ?_⟩
  · show L.length + 1 ≤ _
    nlinarith
  set a := Γ.sideOrdinate (c e₀)
  set K : ℝ := ((2 * (w.size + 1) : ℕ) : ℝ) with hK
  have hK2 : 2 ≤ K := by rw [hK]; exact_mod_cast Nat.le_mul_of_pos_right 2 (Nat.succ_pos _)
  have hK0 : 0 < K := by linarith
  have hnext : ∀ (i : Fin (w.size + 1)), (⇑w.walkNext)^[2 * (i : ℕ)] (0, false) = (i, false) ∧
      (⇑w.walkNext)^[2 * (i : ℕ) + 1] (0, false) = (i, true) := fun i => by
    refine ⟨?_, ?_⟩
    · rw [w.walkNext_iterate_two_mul, zero_add]; simp
    · rw [w.walkNext_iterate_two_mul_add_one]; simp
  -- the pieces on their intervals
  have hpiece : ∀ (j : ℕ) t, t ∈ Icc ((j : ℝ) / K) ((j + 1) / K) → t * K - j ∈ Icc (0 : ℝ) 1 ∧
      Γ.walkShadow w t =
        (w.walkPiece (𝓡 2) true ((⇑w.walkNext)^[j] (0, false)) (t * K - j)).proj.1 := by
    intro j t ht
    have h1 := (div_le_iff₀ hK0).1 ht.1
    have h2 := (le_div_iff₀ hK0).1 ht.2
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    have h := w.walkLoop_eq (I := 𝓡 2) true hG j (τ := t * K - j) ⟨by linarith, by linarith⟩
    rw [← hK, add_sub_cancel, mul_div_cancel_right₀ _ hK0.ne'] at h
    show (w.walkLoop (𝓡 2) true t).proj.1 = _
    rw [h]
  have hchord : ∀ i : Fin (w.size + 1), Γ.Crosses c e₀ a (Γ.walkShadow w)
      (((2 * (i : ℕ) + 1 : ℕ) : ℝ) / K) (((2 * (i : ℕ) + 2 : ℕ) : ℝ) / K)
      (Γ.stepVertex (w.step i)) [] (Γ.stepVertex (w.step i)) := fun i => by
    refine .nil (by gcongr; omega) ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨hτ, he⟩ := hpiece (2 * (i : ℕ) + 1) t (by push_cast at ht ⊢; exact ⟨ht.1, by
      convert ht.2 using 2; ring⟩)
    rw [he, (hnext i).2]
    exact walkPiece_chord_mem_star w i hτ
  have hstrand : ∀ i : Fin (w.size + 1), i ≠ 0 → Γ.Crosses c e₀ a (Γ.walkShadow w)
      (((2 * (i : ℕ) : ℕ) : ℝ) / K) (((2 * (i : ℕ) + 1 : ℕ) : ℝ) / K)
      (Γ.stepVertex ((w.step i).1, !(w.step i).2)) (Γ.stepCrossing (w.step i))
      (Γ.stepVertex (w.step i)) := fun i hi => by
    have hv' : StrictMono fun t : ℝ => t * K - (2 * (i : ℕ) : ℕ) := fun s t hst => by
      have := mul_lt_mul_of_pos_right hst hK0
      simp only; linarith
    have h := (crosses_strand (e₀ := e₀) hc w hi (P := fun τ =>
      Γ.walkShadow w ((((2 * (i : ℕ) : ℕ) : ℝ) + τ) / K)) fun τ hτ => ?_).comp (v := fun t : ℝ =>
        t * K - (2 * (i : ℕ) : ℕ)) (by fun_prop) hv'
      (u := ((2 * (i : ℕ) : ℕ) : ℝ) / K) (b := ((2 * (i : ℕ) + 1 : ℕ) : ℝ) / K)
      (by rw [div_mul_cancel₀ _ hK0.ne', sub_self])
      (by rw [div_mul_cancel₀ _ hK0.ne']; push_cast; ring)
    · rw [show ((fun τ => Γ.walkShadow w ((((2 * (i : ℕ) : ℕ) : ℝ) + τ) / K)) ∘ fun t : ℝ =>
          t * K - (2 * (i : ℕ) : ℕ)) = Γ.walkShadow w from funext fun t => by
        simp only [comp_apply, add_sub_cancel, mul_div_cancel_right₀ _ hK0.ne']] at h
      exact h
    · obtain ⟨-, he⟩ := hpiece (2 * (i : ℕ)) (((2 * (i : ℕ) : ℕ) + τ) / K)
        ⟨by gcongr; linarith [hτ.1], by gcongr; exact hτ.2⟩
      rw [he, (hnext i).1, div_mul_cancel₀ _ hK0.ne', add_sub_cancel_left]
  -- from the first chord on
  have hmain : ∀ m (hm' : m ≤ L.length), Γ.Crosses c e₀ a (Γ.walkShadow w) (1 / K)
      (((2 * m + 2 : ℕ) : ℝ) / K) (Γ.endPoint (e₀, true))
      ((L.take m).flatMap fun d => Γ.stepCrossing (d.1, !d.2))
      (Γ.stepVertex (w.step ⟨m, Nat.lt_succ_of_le hm'⟩)) := by
    intro m hm'
    induction m with
    | zero =>
      have h := hchord 0
      have hv₀ : Γ.stepVertex (w.step 0) = Γ.endPoint (e₀, true) := by
        show Γ.stepVertex (Γ.bandIndex (.inl e₀), true) = _
        rw [stepVertex, sideSquare_bandIndex, Equiv.symm_apply_apply]
        rfl
      simpa [hv₀] using h
    | succ m ih =>
      have hlt : m < L.length := hm'
      set i : Fin (w.size + 1) := ⟨m + 1, Nat.succ_lt_succ hlt⟩
      have hne : i ≠ 0 := fun h => by simpa [i] using congrArg Fin.val h
      have hin : Γ.stepVertex ((w.step i).1, !(w.step i).2) =
          Γ.stepVertex (w.step ⟨m, Nat.lt_succ_of_le hlt.le⟩) := by
        simp only [stepVertex]
        rw [show (w.step ⟨m, Nat.lt_succ_of_le hlt.le⟩) =
          ((w.step ⟨m, Nat.lt_succ_of_le hlt.le⟩).1, (w.step ⟨m, Nat.lt_succ_of_le hlt.le⟩).2)
          from rfl, show w.step i = S (Fin.succ ⟨m, hlt⟩) from rfl, hentry]
        exact congrArg (fun y => Γ.squareVertex (Γ.squareIndex.symm y))
          (hexit ⟨m, Nat.lt_succ_of_le hlt.le⟩).symm
      have h := (hin ▸ hstrand i hne).trans (hchord i)
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.flatMap_append,
        List.flatMap_singleton]
      have hS : Γ.stepCrossing (w.step i) = Γ.stepCrossing (L[m].1, !L[m].2) := rfl
      rw [List.append_nil, hS] at h
      exact (ih hlt.le).trans h
  have hlast : Γ.stepVertex (w.step ⟨L.length, Nat.lt_succ_self _⟩) = Γ.endPoint (e₀, false) := by
    rw [stepVertex, show (w.step ⟨L.length, _⟩) = ((S (Fin.last _)).1, (S (Fin.last _)).2) from rfl,
      hexit, Fin.val_last, hfn, Equiv.symm_apply_apply]
    rfl
  have hall := hmain L.length le_rfl
  rw [List.take_length, hLl, hlast, show ((2 * L.length + 2 : ℕ) : ℝ) / K = 1 by
    rw [hK, show 2 * (w.size + 1) = 2 * L.length + 2 from rfl]
    exact div_self (by positivity)] at hall
  -- the first strand around its crossing
  set q := Γ.crossingTime c e₀ with hq
  obtain ⟨hd, -, -⟩ := w.firstTime_spec true hG
  have hΛ := w.isAdmissible true hG.width_pos
  have hbox : ∀ τ ∈ Icc (0 : ℝ) 1, !₂[w.firstTime true τ, (1 : ℝ) / 4] ∈ bandBox 58 :=
      fun τ hτ => by
    have h := hΛ.strandCurve_mem (w.isState true : IsState
      (fun s => (Γ.bandGraph.sideSquare s : ℕ)) (w.state true)) hG (w.exitPort_mem true 0)
      (τ := τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    rw [w.strandCurve_first] at h
    have hl : Γ.bandGraph.length (Γ.bandIndex (.inl e₀)) = 58 := by simp [bandGraph, bandLength]
    exact hl ▸ h
  have hfirst : ∀ τ ∈ Icc (0 : ℝ) 1,
      (w.walkPiece (𝓡 2) true (0, false) τ).proj.1 =
        Γ.edgeBand e₀ !₂[w.firstTime true τ, 1 / 4] := fun τ _ => by
    rw [BandModel.ClosedWalk.walkPiece, if_neg (by simp)]
    show Γ.bandGraph.band (Γ.bandIndex (.inl e₀))
      (Γ.bandGraph.strandCurve _ _ (w.exitPort true 0).1 (if true then τ else 1 - τ)) = _
    rw [if_pos rfl, w.strandCurve_first]
    show Γ.bandChart (Γ.bandIndex.symm (Γ.bandIndex (.inl e₀))) _ = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hfirst' : ∀ t, t ∈ Icc 0 (1 / K) →
      t * K ∈ Icc (0 : ℝ) 1 ∧
        Γ.walkShadow w t = Γ.edgeBand e₀ !₂[w.firstTime true (t * K), 1 / 4] := by
    intro t ht
    obtain ⟨hτ, he⟩ := hpiece 0 t (by simpa using ht)
    simp only [Nat.cast_zero, sub_zero] at hτ he
    exact ⟨hτ, he.trans (hfirst _ hτ)⟩
  have hmono : StrictMonoOn (w.firstTime true) (Icc 0 1) := strictMonoOn_of_deriv_pos
    (convex_Icc _ _) (w.contDiff_firstTime true).continuous.continuousOn
    fun t ht => hd t (interior_subset ht)
  have hxI : x ∈ Icc 0 (1 / K) := ⟨hx.le, (le_div_iff₀ hK0).2 hxK.le⟩
  have hq0 : w.firstTime true (x * K) = q := by
    obtain ⟨hc₁, hc₂⟩ := abs_le.1 (hc e₀)
    have hqb : (!₂[q, (1 : ℝ) / 4] : Plane) ∈ bandBox 58 := by
      refine ⟨?_, ?_, ?_⟩ <;> simp [hq, crossingTime] <;> norm_num <;> linarith
    have he : Γ.edgeBand e₀ !₂[w.firstTime true (x * K), 1 / 4] =
        Γ.edgeBand e₀ !₂[q, 1 / 4] := by
      have h1 : w.walkPath (𝓡 2) true x v 0 = Γ.walkShadow w x := by
        simp [BandModel.ClosedWalk.walkPath, hv0]
      rw [← (hfirst' x hxI).2, ← h1, hP0, hq, crossingTime,
        Γ.edgeBand_side e₀ (by linarith [hc e₀])]
    simpa using congrArg (fun p : Plane => p 0)
      (Γ.eq_of_edgeBand_eq (hbox _ (hfirst' x hxI).1) hqb he).2
  have hstarT : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s, 0 < endSign s * (w.firstTime true τ - q) →
      Γ.edgeBand e₀ !₂[w.firstTime true τ, 1 / 4] ∈ Γ.star c (Γ.endPoint (e₀, s)) :=
    fun τ hτ s hs => by
      refine edgeBand_mem_star hc (hbox τ hτ) ?_
      rw [show bandParam !₂[w.firstTime true τ, 1 / 4] - c e₀ = (w.firstTime true τ - q) / 10 by
        simp [bandParam, hq, crossingTime]; ring, ← mul_div_assoc]
      linarith
  have hafter : ∀ α, x < α → α ≤ 1 / K → Γ.Crosses c e₀ a (Γ.walkShadow w) α (1 / K)
      (Γ.endPoint (e₀, true)) [] (Γ.endPoint (e₀, true)) := fun α hα hα' => by
    refine .nil hα' ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨hτ, he⟩ := hfirst' t ⟨by linarith [hx, ht.1], ht.2⟩
    rw [he]
    refine hstarT _ hτ true ?_
    have := hmono (hfirst' x hxI).1 hτ (mul_lt_mul_of_pos_right (hα.trans_le ht.1) hK0)
    simp [endSign]
    linarith
  have hbefore : ∀ β, 1 ≤ β → β < 1 + x → Γ.Crosses c e₀ a (Γ.walkShadow w) 1 β
      (Γ.endPoint (e₀, false)) [] (Γ.endPoint (e₀, false)) := fun β hβ hβ' => by
    refine .nil hβ ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht' : t - 1 ∈ Icc 0 (1 / K) :=
      ⟨by linarith [ht.1], by linarith [ht.2, hxI.2]⟩
    obtain ⟨hτ, he⟩ := hfirst' (t - 1) ht'
    have hper : Γ.walkShadow w (t - 1) = Γ.walkShadow w t :=
      congrArg (fun p => p.proj.1) ((w.periodic_walkLoop (𝓡 2) true).sub_eq t)
    rw [← hper, he]
    refine hstarT _ hτ false ?_
    have := hmono hτ (hfirst' x hxI).1
      (mul_lt_mul_of_pos_right (show t - 1 < x by linarith [ht.2]) hK0)
    simp [endSign]
    linarith
  -- short enough ends
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), x + v s < 1 / K ∧ 1 < x + v (1 - s) := by
    refine Filter.Eventually.and ?_ ?_
    · exact (show Continuous fun s => x + v s by fun_prop).continuousAt.eventually_lt
        continuousAt_const (by rw [hv0, add_zero]; exact (lt_div_iff₀ hK0).2 hxK)
    · exact continuousAt_const.eventually_lt
        (show Continuous fun s => x + v (1 - s) by fun_prop).continuousAt
        (by simp [hv1]; linarith)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  refine ⟨δ, hδ, fun s hs hsδ => ?_⟩
  obtain ⟨h1, h2⟩ : x + v s < 1 / K ∧ 1 < x + v (1 - s) :=
    hδ' (show s ∈ Metric.closedBall (0 : ℝ) δ by simpa [abs_of_pos hs] using hsδ)
  have hcross := ((hafter (x + v s) (by linarith [hv0 ▸ hm hs]) h1.le).trans hall).trans
    (hbefore (x + v (1 - s)) h2.le (by linarith [hv1 ▸ hm (show 1 - s < 1 by linarith)]))
  rw [List.nil_append, List.append_nil] at hcross
  exact hcross.comp (v := fun t => x + v t) (continuous_const.add hv)
    (fun s t hst => add_lt_add_right (hm hst) x) rfl rfl

end GraphModel

end Canon.Skein

end
