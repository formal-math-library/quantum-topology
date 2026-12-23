import Canon.Other.Proofs.Lemmas.Skein.Encircling.StrandFamily

/-!
# Strands that are graphs over the second axis

A strand of a box that is a graph over the second axis is a path in the plane of the other two
coordinates, and a framing with no second coordinate is a nowhere vanishing path there as well.
A linear homotopy of two such paths that misses the other framed points of the box is an isotopy.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.Encircling

open LineKink (Space axis IsLocalFamily)

/-- The point at height `y` over the point `x` of the plane of the first and third coordinates. -/
def graphPt (x : ℝ × ℝ) (y : ℝ) : Space := !₂[x.1, y, x.2]

@[simp] lemma graphPt_zero (x : ℝ × ℝ) (y : ℝ) : graphPt x y 0 = x.1 := rfl

@[simp] lemma graphPt_one (x : ℝ × ℝ) (y : ℝ) : graphPt x y 1 = y := rfl

@[simp] lemma graphPt_two (x : ℝ × ℝ) (y : ℝ) : graphPt x y 2 = x.2 := rfl

lemma graphPt_eq_self (p : Space) : graphPt (p 0, p 2) (p 1) = p := by
  ext i; fin_cases i <;> rfl

lemma graphPt_zero_eq_axis (y : ℝ) : graphPt 0 y = axis y := by
  ext i; fin_cases i <;> simp [axis]

lemma graphPt_frame_vertical : graphPt (0, 1) 0 = vertical := by
  ext i; fin_cases i <;> simp [vertical]

lemma graphPt_mem_modelBox {x : ℝ × ℝ} {y : ℝ} :
    graphPt x y ∈ modelBox ↔ |x.1| < 1 ∧ |y| < 1 ∧ |x.2| < 1 := by
  simp [modelBox, Fin.forall_fin_succ]

/-- The vertically framed graph of a path. -/
def graphSet (f : ℝ → ℝ × ℝ) : Set (Space × Space) :=
  {q | q.1 0 = (f (q.1 1)).1 ∧ q.1 2 = (f (q.1 1)).2 ∧ q.2 = vertical}

/-- The graph of a path with a framing that has no second coordinate. -/
def framedGraph (P v : ℝ → ℝ × ℝ) : Set (Space × Space) :=
  range fun y => (graphPt (P y) y, graphPt (v y) 0)

lemma framedGraph_vertical (P : ℝ → ℝ × ℝ) :
    framedGraph P (fun _ => (0, 1)) = graphSet P := by
  ext ⟨p, v⟩
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨rfl, rfl, graphPt_frame_vertical⟩
  · rintro ⟨h0, h2, h3⟩
    refine ⟨p 1, Prod.ext ?_ (graphPt_frame_vertical.trans h3.symm)⟩
    conv_rhs => rw [← graphPt_eq_self p]
    exact congrArg (fun x => graphPt x (p 1)) (Prod.ext h0.symm h2.symm)

lemma graphSet_zero : graphSet (fun _ => 0) = axisSet := by
  rw [← framedGraph_vertical]
  exact congrArg range (funext fun y => Prod.ext (graphPt_zero_eq_axis y) graphPt_frame_vertical)

lemma mem_lineSet {X : Finset ℝ} {q : Space × Space} :
    q ∈ lineSet X ↔ ∃ x ∈ X, q ∈ graphSet fun _ => (x, 0) := by
  simp only [lineSet, graphSet, mem_ofPred_eq]
  exact ⟨fun ⟨h0, h⟩ => ⟨_, h0, rfl, h⟩, fun ⟨x, hx, h0, h⟩ => ⟨h0 ▸ hx, h⟩⟩

lemma mem_image_fst_graphSet {f : ℝ → ℝ × ℝ} {p : Space} :
    p ∈ Prod.fst '' graphSet f ↔ (p 0, p 2) = f (p 1) := by
  rw [Prod.ext_iff]
  exact ⟨by rintro ⟨q, hq, rfl⟩; exact ⟨hq.1, hq.2.1⟩,
    fun h => ⟨(p, vertical), ⟨h.1, h.2, rfl⟩, rfl⟩⟩

lemma isClosed_image_fst_graphSet {f : ℝ → ℝ × ℝ} (hf : Continuous f) :
    IsClosed (Prod.fst '' graphSet f) := by
  rw [show Prod.fst '' graphSet f = {p : Space | (p 0, p 2) = f (p 1)} from
    ext fun p => mem_image_fst_graphSet]
  exact isClosed_eq (by fun_prop) (hf.comp (by fun_prop))

lemma mem_image_fst_lineSet {X : Finset ℝ} {p : Space} :
    p ∈ Prod.fst '' lineSet X ↔ p 0 ∈ X ∧ p 2 = 0 :=
  ⟨by rintro ⟨q, hq, rfl⟩; exact ⟨hq.1, hq.2.1⟩,
    fun h => ⟨(p, vertical), ⟨h.1, h.2, rfl⟩, rfl⟩⟩

lemma isClosed_image_fst_lineSet (X : Finset ℝ) : IsClosed (Prod.fst '' lineSet X) := by
  rw [show Prod.fst '' lineSet X = (fun p : Space => (p 0, p 2)) ⁻¹' ((X : Set ℝ) ×ˢ {0}) from
    ext fun p => mem_image_fst_lineSet]
  exact (X.finite_toSet.isClosed.prod isClosed_singleton).preimage (by fun_prop)

/-- A path of the plane that is constant at the origin near the faces of the box and stays in
it. -/
structure IsPath (P : ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiff ℝ ∞ P
  eq_zero : ∀ y, 1 / 2 ≤ |y| → P y = 0
  mem_box : ∀ y, |(P y).1| < 1 ∧ |(P y).2| < 1

/-- A framing path: smooth and vertical near the faces of the box. -/
structure IsFrame (v : ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiff ℝ ∞ v
  eq_vertical : ∀ y, 1 / 2 ≤ |y| → v y = (0, 1)

lemma isPath_zero : IsPath fun _ => 0 :=
  ⟨contDiff_const, fun _ _ => rfl, fun _ => by simp⟩

lemma isFrame_vertical : IsFrame fun _ => (0, 1) := ⟨contDiff_const, fun _ _ => rfl⟩

/-- The point at the time `s` of the smoothed segment from `a` to `b`. -/
def blend (s : ℝ) (a b : ℝ × ℝ) : ℝ × ℝ :=
  (1 - Real.smoothTransition s) • a + Real.smoothTransition s • b

lemma blend_eq_zero_left {s : ℝ} (hs : s ≤ 0) (a b : ℝ × ℝ) : blend s a b = a := by
  simp [blend, Real.smoothTransition.zero_of_nonpos hs]

lemma blend_eq_one_right {s : ℝ} (hs : 1 ≤ s) (a b : ℝ × ℝ) : blend s a b = b := by
  simp [blend, Real.smoothTransition.one_of_one_le hs]

@[simp] lemma blend_self (s : ℝ) (a : ℝ × ℝ) : blend s a a = a := by
  rw [blend, ← add_smul]; simp

lemma abs_blend_lt {s c : ℝ} {a b : ℝ × ℝ} (ha : |a.1| < c ∧ |a.2| < c)
    (hb : |b.1| < c ∧ |b.2| < c) : |(blend s a b).1| < c ∧ |(blend s a b).2| < c := by
  have h := LineKink.smoothTransition_mem s
  simp only [blend, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  exact ⟨LineKink.abs_mix_lt h ha.1 hb.1, LineKink.abs_mix_lt h ha.2 hb.2⟩

/-- The family of graphs of moving paths with moving framings. -/
def graphCurve (P V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : Space × Space :=
  (graphPt (P p) p.2, graphPt (V p) 0)

lemma memberSet_graphCurve (P V : ℝ × ℝ → ℝ × ℝ) (s : ℝ) :
    memberSet (graphCurve P V) s = framedGraph (fun y => P (s, y)) fun y => V (s, y) := rfl

/-- Moving paths that stay in the box with moving framings that do not vanish form a family. -/
lemma isLocalFamily_graphCurve {P V : ℝ × ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ P) (hV : ContDiff ℝ ∞ V)
    (hP₀ : ∀ s y, 1 / 2 ≤ |y| → P (s, y) = 0) (hV₀ : ∀ s y, 1 / 2 ≤ |y| → V (s, y) = (0, 1))
    (hbox : ∀ s y, |(P (s, y)).1| < 1 ∧ |(P (s, y)).2| < 1) (hne : ∀ s y, V (s, y) ≠ 0) :
    IsLocalFamily (graphCurve P V) where
  smooth := by
    refine ContDiff.prodMk ?_ ?_ <;> refine contDiff_euclidean.2 fun i => ?_
    · fin_cases i
      exacts [hP.fst, contDiff_snd, hP.snd]
    · fin_cases i
      exacts [hV.fst, contDiff_const, hV.snd]
  standard s σ h := by
    simp only [graphCurve, hP₀ s σ h, hV₀ s σ h, graphPt_zero_eq_axis, graphPt_frame_vertical]
  mem_box s σ h := graphPt_mem_modelBox.2 ⟨(hbox s σ).1, by linarith, (hbox s σ).2⟩
  injective s a b e := by simpa [graphCurve] using congrArg (fun p : Space => p 1) e
  independent s σ := by
    have hd : HasDerivAt (fun y => (graphCurve P V (s, y)).1 1)
        (deriv (fun y => (graphCurve P V (s, y)).1) σ 1) σ := by
      have hsm : DifferentiableAt ℝ (fun y => (graphCurve P V (s, y)).1) σ := by
        refine (ContDiff.differentiable (n := ∞) ?_ (by simp)) σ
        have hP' := hP.comp ((contDiff_const (c := s)).prodMk contDiff_id)
        refine contDiff_euclidean.2 fun i => ?_
        fin_cases i
        exacts [hP'.fst, contDiff_id, hP'.snd]
      exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt σ
        hsm.hasDerivAt
    have h1 : deriv (fun y => (graphCurve P V (s, y)).1) σ 1 = 1 :=
      hd.unique (by simpa [graphCurve] using hasDerivAt_id' σ)
    rw [LinearIndependent.pair_iff]
    intro x z e
    have e1 := congrArg (fun p : Space => p 1) e
    simp [graphCurve] at e1
    obtain rfl : x = 0 := e1.resolve_right fun h0 => one_ne_zero (h1.symm.trans h0)
    refine ⟨rfl, ?_⟩
    by_contra hz
    refine hne s σ (Prod.ext ?_ ?_)
    · simpa [graphCurve, hz] using congrArg (fun p : Space => p 0) e
    · simpa [graphCurve, hz] using congrArg (fun p : Space => p 2) e

/-- The family of framed graphs from one path and framing to another. -/
def graphFamily (P₀ P₁ v₀ v₁ : ℝ → ℝ × ℝ) : ℝ × ℝ → Space × Space :=
  graphCurve (fun p => blend p.1 (P₀ p.2) (P₁ p.2)) fun p => blend p.1 (v₀ p.2) (v₁ p.2)

variable {P₀ P₁ v₀ v₁ : ℝ → ℝ × ℝ}

lemma contDiff_blend {f g : ℝ → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => blend p.1 (f p.2) (g p.2) :=
  ((contDiff_const.sub LineKink.contDiff_step).smul (hf.comp contDiff_snd)).add
    (LineKink.contDiff_step.smul (hg.comp contDiff_snd))

lemma isLocalFamily_graphFamily (h₀ : IsPath P₀) (h₁ : IsPath P₁) (hv₀ : IsFrame v₀)
    (hv₁ : IsFrame v₁) (hne : ∀ s y, blend s (v₀ y) (v₁ y) ≠ 0) :
    IsLocalFamily (graphFamily P₀ P₁ v₀ v₁) :=
  isLocalFamily_graphCurve (contDiff_blend h₀.smooth h₁.smooth)
    (contDiff_blend hv₀.smooth hv₁.smooth)
    (fun s y h => by simp [h₀.eq_zero y h, h₁.eq_zero y h])
    (fun s y h => by simp [hv₀.eq_vertical y h, hv₁.eq_vertical y h])
    (fun _ y => abs_blend_lt (h₀.mem_box y) (h₁.mem_box y)) hne

lemma memberSet_graphFamily_zero :
    memberSet (graphFamily P₀ P₁ v₀ v₁) 0 = framedGraph P₀ v₀ := by
  simp [memberSet, framedGraph, graphFamily, graphCurve, blend_eq_zero_left le_rfl]

lemma memberSet_graphFamily_one :
    memberSet (graphFamily P₀ P₁ v₀ v₁) 1 = framedGraph P₁ v₁ := by
  simp [memberSet, framedGraph, graphFamily, graphCurve, blend_eq_one_right le_rfl]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {φ : Space → M} {C : Set (TangentBundle I M)}
  {Q : Set (Space × Space)} {L L₀ L₁ : FramedLink I M}

/-- A framed graph that misses the other points may take the place of the strand. -/
lemma IsStrand.exists_holds_path (hS : IsStrand φ C Q L) {P v : ℝ → ℝ × ℝ} (hP : IsPath P)
    (hv : IsFrame v) (hne : ∀ y, v y ≠ 0) (hav : ∀ y, graphPt (P y) y ∉ Prod.fst '' Q) :
    ∃ L', HoldsInBox φ C (framedGraph P v ∪ Q) L' := by
  obtain ⟨L', h⟩ := hS.exists_holds_member (isLocalFamily_graphFamily hP hP hv hv
    fun s y => by simpa using hne y) (fun s y _ => by simpa [graphFamily, graphCurve] using hav y) 0
  exact ⟨L', memberSet_graphFamily_zero (P₀ := P) (v₀ := v) ▸ h⟩

/-- Two framed graphs in place of the strand give isotopic links when the linear homotopy of
their paths misses the other points and that of their framings does not vanish. -/
lemma IsStrand.isIsotopic_paths (hS : IsStrand φ C Q L) (h₀ : IsPath P₀) (h₁ : IsPath P₁)
    (hv₀ : IsFrame v₀) (hv₁ : IsFrame v₁) (hne : ∀ s y, blend s (v₀ y) (v₁ y) ≠ 0)
    (hav : ∀ s y, |y| < 1 → graphPt (blend s (P₀ y) (P₁ y)) y ∉ Prod.fst '' Q)
    (hL₀ : HoldsInBox φ C (framedGraph P₀ v₀ ∪ Q) L₀)
    (hL₁ : HoldsInBox φ C (framedGraph P₁ v₁ ∪ Q) L₁) : L₀.IsIsotopic L₁ :=
  hS.isIsotopic (isLocalFamily_graphFamily h₀ h₁ hv₀ hv₁ hne) hav
    (memberSet_graphFamily_zero (P₀ := P₀) (v₀ := v₀) ▸ hL₀)
    (memberSet_graphFamily_one (P₁ := P₁) (v₁ := v₁) ▸ hL₁)

end Canon.Skein.Encircling
