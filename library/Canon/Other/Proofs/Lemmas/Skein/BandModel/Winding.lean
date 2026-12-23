import Canon.Other.Proofs.Lemmas.Skein.BandModel.LayoutLink
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.CyclicWinding

/-!
# The winding of a laid out chord diagram

For a map of the surface to the circle each band of a band graph has an integer, so that the
parity of the winding of every laid out diagram is that of the sum of the integers of its strands.
The integer comes from angles of the map on the squares and on the bands, compared where a band
leaves a square.
-/

noncomputable section

open Set Function Real Canon.ChordCalculus
open scoped Manifold ContDiff

namespace Canon.Skein.BandModel

open BandData

/-- A continuous map to the circle has an angle on an open convex set of the plane. -/
theorem exists_angle_on {U : Set Plane} (hU : IsOpen U) (hc : Convex ℝ U) (hne : U.Nonempty)
    {g : Plane → Circle} (hg : ContinuousOn g U) :
    ∃ θ : Plane → ℝ, ContinuousOn θ U ∧ ∀ x ∈ U, Circle.exp (θ x) = g x := by
  classical
  have : ContractibleSpace U := hc.contractibleSpace hne
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  obtain ⟨θ, hθ, hl⟩ :=
    exists_continuous_circleExp_lift (continuousOn_iff_continuous_domRestrict.1 hg)
  refine ⟨fun x => if h : x ∈ U then θ ⟨x, h⟩ else 0,
    continuousOn_iff_continuous_domRestrict.2 (hθ.congr fun x => ?_), fun x hx => ?_⟩
  · simp
  · simpa [hx] using hl ⟨x, hx⟩

/-- The box of a vertex is convex. -/
lemma convex_vertexBox : Convex ℝ vertexBox := fun x hx y hy a b ha hb hab i => by
  have h := (convex_Ioo (-3 : ℝ) 3) (abs_lt.1 (hx i)) (abs_lt.1 (hy i)) ha hb hab
  exact abs_lt.2 (by simpa using h)

/-- The rectangle of a band is convex. -/
lemma convex_bandBox (L : ℝ) : Convex ℝ (bandBox L) := by
  rintro x ⟨x₁, x₂, x₃⟩ y ⟨y₁, y₂, y₃⟩ a b ha hb hab
  have h0 := (convex_Ioo (-(1 / 2)) (L + 1 / 2)) ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ha hb hab
  have h1 := (convex_Ioo (-1 : ℝ) 1) (abs_lt.1 x₃) (abs_lt.1 y₃) ha hb hab
  simp only [smul_eq_mul, mem_Ioo] at h0 h1
  exact ⟨by simpa using h0.1, by simpa using h0.2, abs_lt.2 ⟨by simpa using h1.1,
    by simpa using h1.2⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {G : BandData F} {q : F → Circle}

/-- The part of the rectangle of a band next to a side: before `1 / 2` at the start, and after
`length - 1 / 2` at the end. -/
def BandData.sidePart (G : BandData F) (s : Fin G.numEdges × Bool) : Set Plane :=
  {x ∈ bandBox (G.length s.1) | if s.2 then G.length s.1 - 1 / 2 < x 0 else x 0 < 1 / 2}

omit [TopologicalSpace F] in
/-- The part next to a side is convex. -/
lemma BandData.convex_sidePart (s : Fin G.numEdges × Bool) : Convex ℝ (G.sidePart s) := by
  have e : G.sidePart s = bandBox (G.length s.1) ∩
      {x : Plane | if s.2 then G.length s.1 - 1 / 2 < x 0 else x 0 < 1 / 2} := rfl
  rw [e]
  refine (convex_bandBox _).inter ?_
  have hlin : IsLinearMap ℝ fun x : Plane => x 0 := ⟨fun _ _ => by simp, fun _ _ => by simp⟩
  cases s.2
  · simpa using convex_halfSpace_lt hlin (1 / 2)
  · simpa using convex_halfSpace_gt hlin (G.length s.1 - 1 / 2)

/-- The point of the box of the square met by a band next to a side. -/
def BandData.sidePort (G : BandData F) (s : Fin G.numEdges × Bool) (x : Plane) : Plane :=
  bif s.2 then inPort (G.tgtSide s.1) G.width (G.length s.1) x
  else outPort (G.srcSide s.1) G.width x

/-- Next to a side the band is the square. -/
lemma IsBandGraph.sidePort_spec (hG : IsBandGraph o G) {s : Fin G.numEdges × Bool} {x : Plane}
    (hx : x ∈ G.sidePart s) :
    G.sidePort s x ∈ vertexBox ∧
      G.band s.1 x = G.disc (G.sideSquare s) (G.sidePort s x) := by
  obtain ⟨e, b⟩ := s
  obtain ⟨⟨h₁, h₂, h₃⟩, h₄⟩ := hx
  have hw := hG.width_pos
  have hw' := hG.width_le
  obtain ⟨h₅, h₆⟩ := abs_lt.1 h₃
  have h₇ : (|G.width| * |x 1|) ^ 2 ≤ 1 / 4 := by
    rw [abs_of_pos hw]
    nlinarith [mul_le_mul hw' h₃.le (abs_nonneg _)
        (by norm_num), mul_nonneg hw.le (abs_nonneg (x 1))]
  cases b
  · simp only [Bool.false_eq_true, if_false] at h₄
    refine ⟨fun i => ?_, hG.band_start e x ⟨h₁, h₂, h₃⟩ h₄⟩
    refine lt_of_le_of_lt ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (p := 2) _ i)) ?_
    show ‖quarterTurn _ _‖ < 3
    rw [norm_quarterTurn]
    refine (abs_lt_of_sq_lt_sq ?_ (by norm_num)).trans_le' (le_abs_self _)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
    nlinarith [h₇]
  · simp only [if_true] at h₄
    refine ⟨fun i => ?_, hG.band_end e x ⟨h₁, h₂, h₃⟩ h₄⟩
    refine lt_of_le_of_lt ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (p := 2) _ i)) ?_
    show ‖quarterTurn _ _‖ < 3
    rw [norm_quarterTurn]
    refine (abs_lt_of_sq_lt_sq ?_ (by norm_num)).trans_le' (le_abs_self _)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
    nlinarith [h₇]

/-- Angles of a map to the circle on the squares and on the bands differ by an integral number of
turns at each side. -/
theorem IsBandGraph.exists_angles (hG : IsBandGraph o G) (hq : Continuous q) :
    ∃ (θd : Fin G.numVertices → Plane → ℝ) (θb : Fin G.numEdges → Plane → ℝ)
      (k : Fin G.numEdges × Bool → ℤ),
      (∀ v, ContinuousOn (θd v) vertexBox ∧
        ∀ y ∈ vertexBox, Circle.exp (θd v y) = q (G.disc v y)) ∧
      (∀ e, ContinuousOn (θb e) (bandBox (G.length e)) ∧
        ∀ x ∈ bandBox (G.length e), Circle.exp (θb e x) = q (G.band e x)) ∧
      ∀ s, ∀ x ∈ G.sidePart s,
        θd (G.sideSquare s) (G.sidePort s x) = θb s.1 x + k s * (2 * π) := by
  have h0 : ∀ e, (0 : Plane) ∈ bandBox (G.length e) := fun e => by
    have := hG.one_le_length e
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith
  have hd : ∀ v, ∃ θ : Plane → ℝ, ContinuousOn θ vertexBox ∧
      ∀ y ∈ vertexBox, Circle.exp (θ y) = q (G.disc v y) := fun v =>
    exists_angle_on isOpen_vertexBox convex_vertexBox ⟨0, fun i => by simp⟩
      (hq.comp_continuousOn (hG.disc_patch v).smooth.continuousOn)
  have hb : ∀ e, ∃ θ : Plane → ℝ, ContinuousOn θ (bandBox (G.length e)) ∧
      ∀ x ∈ bandBox (G.length e), Circle.exp (θ x) = q (G.band e x) := fun e =>
    exists_angle_on (isOpen_bandBox _) (convex_bandBox _) ⟨0, h0 e⟩
      (hq.comp_continuousOn (hG.band_patch e).smooth.continuousOn)
  choose θd hθd using hd
  choose θb hθb using hb
  have hk : ∀ s, ∃ k : ℤ, ∀ x ∈ G.sidePart s,
      θd (G.sideSquare s) (G.sidePort s x) = θb s.1 x + k * (2 * π) := by
    intro s
    have hs : ∀ x ∈ G.sidePart s, ∃ k : ℤ,
        θd (G.sideSquare s) (G.sidePort s x) - θb s.1 x = k * (2 * π) := fun x hx => by
      obtain ⟨hm, he⟩ := hG.sidePort_spec hx
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (((hθd _).2 _ hm).trans
        ((congrArg q he.symm).trans ((hθb _).2 x hx.1).symm))
      exact ⟨k, by linarith⟩
    have hport : Continuous (G.sidePort s) := by
      obtain ⟨e, b⟩ := s
      have hturn : ∀ (j : Fin 4) (f : Plane → Plane), Continuous f →
          Continuous fun x => quarterTurn j (f x) := fun j f hf => by
        fin_cases j <;> simp [quarterTurn] <;> fun_prop
      cases b
      · exact hturn (G.srcSide e) (fun x => !₂[1 + x 0, G.width * x 1]) (by fun_prop)
      · exact hturn (G.tgtSide e) (fun x => !₂[1 + (G.length e - x 0), -(G.width * x 1)])
          (by fun_prop)
    have hcont : ContinuousOn
        (fun x => θd (G.sideSquare s) (G.sidePort s x) - θb s.1 x) (G.sidePart s) :=
      (((hθd _).1).comp hport.continuousOn fun x hx => (hG.sidePort_spec hx).1).sub
        ((hθb _).1.mono fun x hx => hx.1)
    rcases (G.sidePart s).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
    · exact ⟨0, by simp [he]⟩
    obtain ⟨k, hk⟩ := hs x₀ hx₀
    have : PreconnectedSpace (G.sidePart s) :=
      Subtype.preconnectedSpace (convex_sidePart s).isPreconnected
    refine ⟨k, fun x hx => ?_⟩
    have h1 : θd (G.sideSquare s) (G.sidePort s x) - θb s.1 x =
        θd (G.sideSquare s) (G.sidePort s x₀) - θb s.1 x₀ :=
      eq_of_forall_mem_two_pi_multiples (continuousOn_iff_continuous_domRestrict.1 hcont)
        (fun y => hs y y.2) ⟨x, hx⟩ ⟨x₀, hx₀⟩
    linarith
  choose k hk using hk
  exact ⟨θd, θb, k, hθd, hθb, hk⟩

omit [TopologicalSpace F] in
/-- A direction picks one piece on each strand, so a product over its starts of a value of their
strands is the product over the strands. -/
lemma prod_starts_eq {M : Type*} [CommMonoid M] (f : Fin G.numEdges → M)
    {l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}
    (hl : IsState (fun s => (G.sideSquare s : ℕ)) l) {A : Set (Port (Fin G.numEdges))} [Fintype A]
    (hA : ∀ p ∈ A, p ∈ ends l) (hAm : ∀ p ∈ ends l, p ∈ A ↔ mate l p ∉ A)
    (hAp : ∀ p ∈ A, partner (mate l p) ∈ A) :
    ∏ p : A, f (mate l p.1).1.1 =
      ((ends l).map fun u => if u.2 then 1 else f u.1.1).prod := by
  classical
  rw [← List.prod_toFinset _ hl.nodup,
    show ∏ u ∈ (ends l).toFinset, (if u.2 then 1 else f u.1.1) =
      ∏ u ∈ (ends l).toFinset.filter (fun u => u.2 = false), f u.1.1 by
    rw [Finset.prod_filter]; exact Finset.prod_congr rfl fun u _ => by cases u.2 <;> simp]
  refine Finset.prod_bij (fun p _ => ((mate l p.1).1, false)) (fun p _ => ?_)
    (fun p _ p' _ he => ?_) (fun u hu => ?_) fun p _ => by simp
  · simp only [Finset.mem_filter, List.mem_toFinset, and_true]
    exact G.mem_both hl (hl.mate_spec (hA _ p.2)).1 false
  · obtain ⟨hqe, hqi, -, -⟩ := hl.mate_spec (hA _ p.2)
    obtain ⟨hqe', hqi', -, -⟩ := hl.mate_spec (hA _ p'.2)
    have hs : (mate l p.1).1 = (mate l p'.1).1 := (Prod.mk.inj he).1
    by_cases hb : (mate l p.1).2 = (mate l p'.1).2
    · exact Subtype.ext (by rw [← hqi, ← hqi', Prod.ext hs hb])
    · have hpa : partner (mate l p.1) = mate l p'.1 := Prod.ext hs (by
        cases h1 : (mate l p.1).2 <;> cases h2 : (mate l p'.1).2 <;>
          simp [partner, h1, h2] at hb ⊢)
      exact absurd (hpa ▸ hAp _ p.2) ((hAm _ (hA _ p'.2)).1 p'.2)
  · simp only [Finset.mem_filter, List.mem_toFinset] at hu
    obtain ⟨hue, hu2⟩ := hu
    have hstrand : ∀ v, v ∈ ends l → v ∉ A → v.1 = u.1 →
        ∃ p, ∃ _ : p ∈ (Finset.univ : Finset A), ((mate l p.1).1, false) = u := by
      intro v hv hvA hv1
      have hw : mate l v ∈ A := by_contra fun hn => hvA ((hAm v hv).2 hn)
      refine ⟨⟨mate l v, hw⟩, Finset.mem_univ _, ?_⟩
      rw [(hl.mate_spec hv).2.1, hv1, ← hu2]
    by_cases huA : u ∈ A
    · obtain ⟨⟨⟨a, ha⟩, b⟩, he⟩ := (bijective_pieceSucc hl hA hAp).2 (⟨u, huA⟩, false)
      have he' : partner (mate l a) = u := by cases b <;> simp [pieceSucc] at he ⊢; exact he
      exact hstrand _ (hl.mate_spec (hA a ha)).1 ((hAm a (hA a ha)).1 ha) (by rw [← he']; rfl)
    · exact hstrand u hue huA rfl

/-- Where a chord leaves a port the angle on the square exceeds that on the band by the integer of
the side. -/
lemma BandData.IsAdmissible.angle_jump {l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}
    {Λ : Layout (Fin G.numEdges)} (hΛ : G.IsAdmissible Λ l)
    (hl : IsState (fun s => (G.sideSquare s : ℕ)) l) (hG : IsBandGraph o G)
    {θd : Fin G.numVertices → Plane → ℝ} {θb : Fin G.numEdges → Plane → ℝ}
    {k : Fin G.numEdges × Bool → ℤ}
    (hk : ∀ s, ∀ x ∈ G.sidePart s,
      θd (G.sideSquare s) (G.sidePort s x) = θb s.1 x + k s * (2 * π))
    {u : Port (Fin G.numEdges)} (hu : u ∈ ends l) :
    θd (G.sideSquare (side u)) (G.chordCurve Λ u (mate l u) 0) =
      θb u.1.1 (G.strandCurve Λ l u.1 (if u.2 then 1 else 0)) + k (side u) * (2 * π) := by
  have hband := hΛ.band_strandCurve_near hl hG hu (t := 0) (by norm_num)
  have hstart := hΛ.chordCurve_start hl hu (t := 0) (by norm_num)
  simp only [sub_zero, add_zero] at hband hstart
  rw [← hstart] at hband
  set x := G.strandCurve Λ l u.1 (if u.2 then 1 else 0) with hxdef
  have hx : x ∈ G.sidePart (side u) := by
    refine ⟨hΛ.strandCurve_mem hl hG hu (by cases u.2 <;> simp <;> norm_num), ?_⟩
    obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, c₁, c₂⟩ := hΛ.strand_bounds hl hG hu
    have := hG.one_le_length u.1.1
    cases hu2 : u.2
    · simp [hxdef, side, hu2, strandCurve, pieceTime_start]
      linarith
    · simp [hxdef, side, hu2, strandCurve]
      rw [pieceTime_end _ _ _ _ (by norm_num)]
      linarith
  obtain ⟨hm, he⟩ := hG.sidePort_spec hx
  rw [(hG.disc_patch _).injOn (vertexSquare_subset_vertexBox (mem_vertexSquare_of_norm_lt
    (hΛ.norm_chordCurve_lt hl hG hu (τ := 0) ⟨by norm_num, by norm_num⟩))) hm
    (hband.symm.trans he)]
  exact hk _ x hx

/-- For a map to the circle each band has an integer, such that the parity of the winding of the
link of any laid out diagram is that of their sum over its strands. -/
theorem IsBandGraph.exists_windingSign [T2Space F] (hG : IsBandGraph o G) (hq : Continuous q) :
    ∃ w : Fin G.numEdges → ℤ, ∀ (l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))),
      IsState (fun s => (G.sideSquare s : ℕ)) l → ∀ Λ, G.IsAdmissible Λ l →
      ∀ L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), L.support = G.supportSet I Λ l →
        L.windingSign (fun x => q x.1) =
          ((ends l).map fun u => if u.2 then 1 else (w u.1.1).negOnePow).prod := by
  classical
  obtain ⟨θd, θb, k, hθd, hθb, hk⟩ := hG.exists_angles hq
  refine ⟨fun e => k (e, false) + k (e, true), fun l hl Λ hΛ L hL => ?_⟩
  obtain ⟨A, hA, hAm, hAp⟩ := hl.exists_starts
  have : Finite A := ((List.finite_toSet (ends l)).subset hA).to_subtype
  have := Fintype.ofFinite A
  set succ : Equiv.Perm (A × Bool) :=
    Equiv.ofBijective (G.pieceSucc l A hAp) (bijective_pieceSucc hl hA hAp)
  let dir : Bool → ℝ → ℝ := fun b τ => if b then 1 - τ else τ
  let θ : A × Bool → ℝ → ℝ := fun x τ =>
    if x.2 then θb (mate l x.1.1).1.1 (G.strandCurve Λ l (mate l x.1.1).1 (dir (mate l x.1.1).2 τ))
    else θd (G.sideSquare (side x.1.1)) (G.chordCurve Λ x.1.1 (mate l x.1.1) τ)
  have hcurves : ∀ p ∈ ends l, Continuous (fun τ => G.chordCurve Λ p (mate l p) τ) ∧
      Continuous fun τ => G.strandCurve Λ l p.1 τ := fun p hp => by
    obtain ⟨h1, h2⟩ := contDiff_curves (Λs := fun _ => Λ) ⟨fun _ => contDiff_const,
      fun _ => contDiff_const, fun _ => contDiff_const, fun _ => contDiff_const, contDiff_const⟩
      (fun _ => hΛ) hl hG hp
    exact ⟨by simpa only [Function.comp_def] using
        h1.continuous.comp (Continuous.prodMk_right (0 : ℝ)),
      by simpa only [Function.comp_def] using
        h2.continuous.comp (Continuous.prodMk_right (0 : ℝ))⟩
  have hdir : ∀ b τ, τ ∈ Icc (0 : ℝ) 1 → dir b τ ∈ Ioo (-(1 / 3)) (4 / 3 : ℝ) := fun b τ hτ => by
    cases b <;> simp [dir] <;> constructor <;> linarith [hτ.1, hτ.2]
  have hchord : ∀ p ∈ ends l, ∀ τ ∈ Icc (0 : ℝ) 1,
      G.chordCurve Λ p (mate l p) τ ∈ vertexBox := fun p hp τ hτ =>
    vertexSquare_subset_vertexBox (mem_vertexSquare_of_norm_lt
      (hΛ.norm_chordCurve_lt hl hG hp ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
  let n : A × Bool → ℤ := fun x =>
    if x.2 then -k (side (partner (mate l x.1.1))) else k (side (mate l x.1.1))
  have hcont : ∀ x, ContinuousOn (θ x) (Icc 0 1) := by
    intro x
    obtain ⟨⟨p, hp⟩, b⟩ := x
    have hpe := hA p hp
    have hqe := (hl.mate_spec hpe).1
    cases b
    · simp only [θ, Bool.false_eq_true, if_false]
      exact (hθd _).1.comp (hcurves p hpe).1.continuousOn fun τ hτ => hchord p hpe τ hτ
    · simp only [θ, if_true]
      refine (hθb _).1.comp (((hcurves _ hqe).2.comp ?_).continuousOn)
        fun τ hτ => hΛ.strandCurve_mem hl hG hqe (hdir _ _ hτ)
      cases (mate l p).2 <;> simp [dir] <;> fun_prop
  have hlift : ∀ x, ∀ τ ∈ Icc (0 : ℝ) 1,
      Circle.exp (θ x τ) = q (G.piece I Λ l A x τ).proj.1 := by
    intro x τ hτ
    obtain ⟨⟨p, hp⟩, b⟩ := x
    have hpe := hA p hp
    have hqe := (hl.mate_spec hpe).1
    cases b
    · simp only [θ, piece, Bool.false_eq_true, if_false]
      exact (hθd _).2 _ (hchord p hpe τ hτ)
    · simp only [θ, piece, if_true]
      exact (hθb _).2 _ (hΛ.strandCurve_mem hl hG hqe (hdir _ _ hτ))
  have hn : ∀ x, θ x 1 = θ (succ x) 0 + n x * (2 * π) := by
    intro x
    obtain ⟨⟨p, hp⟩, b⟩ := x
    have hpe := hA p hp
    obtain ⟨hqe, hqi, -, -⟩ := hl.mate_spec hpe
    cases b
    · have h := hΛ.angle_jump hl hG hk hqe
      rw [G.sideSquare_mate hl hpe, G.chordCurve_mate hl hpe, sub_zero] at h
      show θ (⟨p, hp⟩, false) 1 = θ (⟨p, hp⟩, true) 0 + _
      simp only [θ, n, dir, Bool.false_eq_true, if_false, if_true, sub_zero]
      exact h
    · have h := hΛ.angle_jump hl hG hk (hl.partner_mem _ hqe)
      show θ (⟨p, hp⟩, true) 1 = θ (⟨partner (mate l p), _⟩, false) 0 + _
      simp only [θ, n, dir, Bool.false_eq_true, if_false, if_true]
      rw [h]
      cases hm : (mate l p).2 <;> simp [partner, hm]
  have hfam := isPieceFamily (I := I) (Λs := fun _ => Λ) ⟨fun _ => contDiff_const,
    fun _ => contDiff_const, fun _ => contDiff_const, fun _ => contDiff_const, contDiff_const⟩
    (fun _ => hΛ) hl hG hA hAm hAp succ fun _ => rfl
  rw [hfam.windingSign_eq_prod 0 (q := fun x => q x.1) (hq.comp continuous_fst) hcont hlift hn
    (hL.trans (hΛ.iUnion_piece hl hA hAm hAp).symm)]
  -- the product over the pieces
  have e : ∀ p : A, (n (p, false)).negOnePow * (n (p, true)).negOnePow =
      (k ((mate l p.1).1.1, false) + k ((mate l p.1).1.1, true)).negOnePow := fun p => by
    simp only [n, Bool.false_eq_true, if_false, if_true, Int.negOnePow_neg, Int.negOnePow_add]
    simp only [side, partner]
    cases (mate l p.1).2 <;> simp [mul_comm]
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, mul_comm ((n (_, true)).negOnePow), e]
  exact prod_starts_eq (fun e => (k (e, false) + k (e, true)).negOnePow) hl hA hAm hAp

end Canon.Skein.BandModel
