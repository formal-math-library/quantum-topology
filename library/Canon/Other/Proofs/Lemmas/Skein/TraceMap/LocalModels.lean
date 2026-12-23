import Canon.Other.Proofs.Lemmas.Skein.LocalModel.BendProfile
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.TripleSum
import Canon.Other.Proofs.Skein.SkeinModule

/-!
# The crossing and its smoothings as pairs of arcs

Inside the open cube the crossing and its two smoothings are each two arcs, and together they join
the four boundary points `(±1, 0, 0)`, `(0, ±1, 0)` in the three possible ways.
-/

noncomputable section

open Set
open scoped Manifold ContDiff MatrixGroups

namespace Canon.Skein

/-- The point with the given coordinates. -/
def modelPoint (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[x, y, z]

@[simp] lemma modelPoint_zero (x y z : ℝ) : modelPoint x y z 0 = x := rfl
@[simp] lemma modelPoint_one (x y z : ℝ) : modelPoint x y z 1 = y := rfl
@[simp] lemma modelPoint_two (x y z : ℝ) : modelPoint x y z 2 = z := rfl

lemma eq_modelPoint_iff {p : EuclideanSpace ℝ (Fin 3)} {x y z : ℝ} :
    p = modelPoint x y z ↔ p 0 = x ∧ p 1 = y ∧ p 2 = z := by
  refine ⟨by rintro rfl; simp, fun h => ?_⟩
  ext i
  fin_cases i
  exacts [h.1, h.2.1, h.2.2]

lemma modelPoint_mem_modelBox {x y z : ℝ} :
    modelPoint x y z ∈ modelBox ↔ |x| < 1 ∧ |y| < 1 ∧ |z| < 1 := by
  simp [modelBox, Fin.forall_fin_succ]

lemma isOpen_modelBox : IsOpen modelBox := by
  rw [show modelBox = ⋂ i, {p : EuclideanSpace ℝ (Fin 3) | |p i| < 1} from by
    ext p; simp [modelBox]]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

lemma smoothingWidth_lt_one {w : ℝ} (h : |w| < 1) : smoothingWidth w < 1 := by
  rw [smoothingWidth, Real.sqrt_lt' one_pos, one_pow]
  rcases lt_or_ge (w ^ 2) (1 / 4) with h' | h'
  · linarith [bend_le (w ^ 2)]
  · rw [bend_eq_zero h']; nlinarith [sq_abs w, abs_nonneg w]

@[fun_prop]
lemma continuous_modelPoint {X : Type*} [TopologicalSpace X] {f g h : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) : Continuous fun x => modelPoint (f x) (g x) (h x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simpa

@[fun_prop]
lemma continuous_smoothingWidth : Continuous smoothingWidth := by
  unfold smoothingWidth; fun_prop

/-- The upper strand of the crossing. -/
def overArc : C(ℝ, EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun u => modelPoint (2 * u - 1) 0 (bend ((2 * u - 1) ^ 2)), by fun_prop⟩

/-- The lower strand of the crossing. -/
def underArc : C(ℝ, EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun u => modelPoint 0 (2 * u - 1) 0, by fun_prop⟩

/-- An arc of the A-smoothing: `σ = -1` from `(-1, 0, 0)` to `(0, 1, 0)`, `σ = 1` from
`(0, -1, 0)` to `(1, 0, 0)`. -/
def smoothingArc (σ : ℝ) : C(ℝ, EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun u => modelPoint (((2 * u - 1) + σ * smoothingWidth (2 * u - 1)) / 2)
    (((2 * u - 1) - σ * smoothingWidth (2 * u - 1)) / 2) 0, by fun_prop⟩

/-- The reflection in the second coordinate. -/
def flipSecond : C(EuclideanSpace ℝ (Fin 3), EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun p => modelPoint (p 0) (-p 1) (p 2), by fun_prop⟩

lemma crossingModel_inter_modelBox :
    crossingModel ∩ modelBox = overArc '' Ioo 0 1 ∪ underArc '' Ioo 0 1 := by
  ext p
  constructor
  · rintro ⟨⟨h1, h2⟩ | ⟨h0, h2⟩, hbox⟩
    · have := abs_lt.1 (hbox 0)
      refine .inl ⟨(p 0 + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      refine (eq_modelPoint_iff.2 ⟨by ring, h1, ?_⟩).symm
      rw [h2]; ring_nf
    · have := abs_lt.1 (hbox 1)
      exact .inr ⟨(p 1 + 1) / 2, ⟨by linarith, by linarith⟩,
        (eq_modelPoint_iff.2 ⟨h0, by ring, h2⟩).symm⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · refine ⟨.inl ⟨rfl, rfl⟩, modelPoint_mem_modelBox.2 ⟨abs_lt.2 ⟨?_, ?_⟩, by simp, ?_⟩⟩
      · linarith [hu.1]
      · linarith [hu.2]
      · rw [abs_of_nonneg (bend_nonneg _)]; linarith [bend_le ((2 * u - 1) ^ 2)]
    · refine ⟨.inr ⟨rfl, rfl⟩, modelPoint_mem_modelBox.2 ⟨by simp, abs_lt.2 ⟨?_, ?_⟩, by simp⟩⟩
      · linarith [hu.1]
      · linarith [hu.2]

lemma smoothingModelA_inter_modelBox :
    smoothingModelA ∩ modelBox = smoothingArc (-1) '' Ioo 0 1 ∪ smoothingArc 1 '' Ioo 0 1 := by
  ext p
  constructor
  · rintro ⟨⟨h, h2⟩, hbox⟩
    have h0 := abs_lt.1 (hbox 0)
    have h1 := abs_lt.1 (hbox 1)
    have hw : |p 0 + p 1| < 1 := by
      rcases lt_or_ge ((p 0 + p 1) ^ 2) (1 / 4) with hs | hs
      · exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
      · rw [bend_eq_zero hs, neg_zero] at h
        rcases mul_eq_zero.1 h with e | e <;> rw [e] <;> simp [abs_lt, h0, h1]
    obtain ⟨hl, hr⟩ := abs_lt.1 hw
    have hsq : (p 0 - p 1) ^ 2 = smoothingWidth (p 0 + p 1) ^ 2 := by
      rw [sq_smoothingWidth]; linear_combination -4 * h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
    · refine .inr ⟨(p 0 + p 1 + 1) / 2, ⟨by linarith, by linarith⟩,
        (eq_modelPoint_iff.2 ⟨?_, ?_, h2⟩).symm⟩ <;> ring_nf <;> ring_nf at e <;> linarith
    · refine .inl ⟨(p 0 + p 1 + 1) / 2, ⟨by linarith, by linarith⟩,
        (eq_modelPoint_iff.2 ⟨?_, ?_, h2⟩).symm⟩ <;> ring_nf <;> ring_nf at e <;> linarith
  · have key : ∀ σ : ℝ, σ * σ = 1 → ∀ u ∈ Ioo (0 : ℝ) 1,
        smoothingArc σ u ∈ smoothingModelA ∩ modelBox := by
      intro σ hσ u hu
      set w := 2 * u - 1 with hw
      have hr := sq_smoothingWidth w
      have hw' : |w| < 1 := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hσ' : |σ * smoothingWidth w| < 1 := by
        rw [abs_mul, show |σ| = 1 by nlinarith [sq_abs σ, abs_nonneg σ], one_mul,
          abs_of_pos (smoothingWidth_pos w)]
        exact smoothingWidth_lt_one hw'
      refine ⟨⟨?_, rfl⟩, modelPoint_mem_modelBox.2 ⟨?_, ?_, by simp⟩⟩
      · show (w + σ * smoothingWidth w) / 2 * ((w - σ * smoothingWidth w) / 2) =
          -bend (((w + σ * smoothingWidth w) / 2 + (w - σ * smoothingWidth w) / 2) ^ 2)
        rw [show (w + σ * smoothingWidth w) / 2 + (w - σ * smoothingWidth w) / 2 = w by ring]
        linear_combination -(hr / 4) - smoothingWidth w ^ 2 / 4 * hσ
      · obtain ⟨a1, a2⟩ := abs_lt.1 hw'
        obtain ⟨b1, b2⟩ := abs_lt.1 hσ'
        exact abs_lt.2 ⟨by linarith, by linarith⟩
      · obtain ⟨a1, a2⟩ := abs_lt.1 hw'
        obtain ⟨b1, b2⟩ := abs_lt.1 hσ'
        exact abs_lt.2 ⟨by linarith, by linarith⟩
    rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact key _ (by norm_num) u hu
    · exact key _ (by norm_num) u hu

lemma smoothingModelB_inter_modelBox : smoothingModelB ∩ modelBox =
    flipSecond.comp (smoothingArc (-1)) '' Ioo 0 1 ∪
      flipSecond.comp (smoothingArc 1) '' Ioo 0 1 := by
  rw [ContinuousMap.coe_comp, ContinuousMap.coe_comp, image_comp, image_comp, ← image_union,
    ← smoothingModelA_inter_modelBox]
  ext p
  constructor
  · rintro ⟨⟨h, h2⟩, hbox⟩
    refine ⟨modelPoint (p 0) (-p 1) (p 2), ⟨⟨?_, h2⟩, modelPoint_mem_modelBox.2
      ⟨hbox 0, (abs_neg _).trans_lt (hbox 1), hbox 2⟩⟩, ?_⟩
    · simp only [modelPoint_zero, modelPoint_one, ← sub_eq_add_neg]
      linarith
    · exact (eq_modelPoint_iff (p := p).2 ⟨rfl, (neg_neg _).symm, rfl⟩).symm
  · rintro ⟨q, ⟨⟨h, h2⟩, hbox⟩, rfl⟩
    refine ⟨⟨?_, h2⟩, modelPoint_mem_modelBox.2 ⟨hbox 0, by simpa using hbox 1, hbox 2⟩⟩
    show q 0 * -q 1 = bend ((q 0 - -q 1) ^ 2)
    rw [sub_neg_eq_add]
    linarith

lemma smoothingWidth_ends : smoothingWidth (-1) = 1 ∧ smoothingWidth 1 = 1 := by
  constructor <;> rw [smoothingWidth_of_half_le_abs] <;> norm_num

lemma injective_flipSecond : Function.Injective flipSecond := fun p q e => by
  have h0 := congrArg (· 0) e
  have h1 := congrArg (· 1) e
  have h2 := congrArg (· 2) e
  simp [flipSecond] at h0 h1 h2
  ext i
  fin_cases i <;> assumption

lemma injective_smoothingArc (σ : ℝ) : Function.Injective (smoothingArc σ) := fun u v e => by
  have h0 := congrArg (· 0) e
  have h1 := congrArg (· 1) e
  simp [smoothingArc] at h0 h1
  linarith

lemma smoothingArc_ne (u v : ℝ) : smoothingArc (-1) u ≠ smoothingArc 1 v := fun e => by
  have h0 := congrArg (· 0) e
  have h1 := congrArg (· 1) e
  simp [smoothingArc] at h0 h1
  linarith [smoothingWidth_pos (2 * u - 1), smoothingWidth_pos (2 * v - 1)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {o : ManifoldOrientation I M}

omit [FiniteDimensional ℝ E] [T2Space M] in
lemma image_of_agreesWith {φ : EuclideanSpace ℝ (Fin 3) → M} {K : Set (TangentBundle I M)}
    {S : Set (EuclideanSpace ℝ (Fin 3))} {L : FramedLink I M} (h : AgreesWith φ K S L) :
    L.image = Bundle.TotalSpace.proj '' K ∪ φ '' (S ∩ modelBox) := by
  rw [FramedLink.image, h.2, image_union, localPiece, image_image]
  rfl

/-- A link agreeing with a model made of two arcs is a two-arc link. -/
lemma isTwoArcLink_of_agreesWith {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsPositiveEmbedding o φ) {K : Set (TangentBundle I M)}
    {S : Set (EuclideanSpace ℝ (Fin 3))} {L : FramedLink I M} (h : AgreesWith φ K S L)
    {α β : C(ℝ, EuclideanSpace ℝ (Fin 3))} {a b c d : EuclideanSpace ℝ (Fin 3)}
    (ha : α 0 = a) (hb : α 1 = b) (hc : β 0 = c) (hd : β 1 = d)
    (hS : S ∩ modelBox = α '' Ioo 0 1 ∪ β '' Ioo 0 1) (hα : InjOn α (Icc 0 1))
    (hβ : InjOn β (Icc 0 1)) (hαβ : ∀ u v, α u ≠ β v)
    (hends : ∀ p ∈ ({a, b, c, d} : Set _), p ∉ modelBox) :
    IsTwoArcLink ⟨φ, hφ.1.continuous⟩ (φ '' modelBox) (Bundle.TotalSpace.proj '' K)
      L a b c d α β where
  source_left := ha
  target_left := hb
  source_right := hc
  target_right := hd
  image_eq := by
    rw [image_of_agreesWith h, hS, image_union, image_image, image_image]
    rfl
  injOn_left := fun u hu v hv e => hα hu hv (hφ.1.injective e)
  injOn_right := fun u hu v hv e => hβ hu hv (hφ.1.injective e)
  disjoint := Set.disjoint_left.2 fun _ ⟨u, _, hu⟩ ⟨v, _, hv⟩ =>
    hαβ u v (hφ.1.injective (hu.trans hv.symm))
  mapsTo_left u hu := mem_image_of_mem φ (hS.symm ▸ .inl (mem_image_of_mem α hu) :
    α u ∈ S ∩ modelBox).2
  mapsTo_right u hu := mem_image_of_mem φ (hS.symm ▸ .inr (mem_image_of_mem β hu) :
    β u ∈ S ∩ modelBox).2
  ends_notMem := by
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    exact hends p hp (hφ.1.injective e ▸ hq)
  disjoint_outside := h.1
  isClosed := by
    have e : Bundle.TotalSpace.proj '' K = L.image ∩ (φ '' modelBox)ᶜ := by
      rw [image_of_agreesWith h, union_inter_distrib_right,
        inter_eq_left.2 (subset_compl_iff_disjoint_right.2 h.1),
        (disjoint_left.2 fun x hx hx' => hx' (image_mono inter_subset_right hx) :
          Disjoint (φ '' (S ∩ modelBox)) (φ '' modelBox)ᶜ).inter_eq, union_empty]
    rw [e]
    exact (isClosed_image L).inter (hφ.1.isOpenMap _ isOpen_modelBox).isClosed_compl

/-- A crossing and its smoothings are three two-arc links on the four ends of the arcs. -/
theorem exists_isTwoArcLink_triple {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsPositiveEmbedding o φ) {K : Set (TangentBundle I M)} {L LA LB : FramedLink I M}
    (hL : AgreesWith φ K crossingModel L) (hA : AgreesWith φ K smoothingModelA LA)
    (hB : AgreesWith φ K smoothingModelB LB) :
    let a := modelPoint (-1) 0 0
    let b := modelPoint 1 0 0
    let c := modelPoint 0 (-1) 0
    let d := modelPoint 0 1 0
    ∃ α₂ β₂ α₃ β₃, IsTwoArcLink ⟨φ, hφ.1.continuous⟩ (φ '' modelBox) (Bundle.TotalSpace.proj '' K)
        L a b c d overArc underArc ∧
      IsTwoArcLink ⟨φ, hφ.1.continuous⟩ (φ '' modelBox) (Bundle.TotalSpace.proj '' K)
        LA a d c b α₂ β₂ ∧
      IsTwoArcLink ⟨φ, hφ.1.continuous⟩ (φ '' modelBox) (Bundle.TotalSpace.proj '' K)
        LB a c b d α₃ β₃ := by
  intro a b c d
  obtain ⟨hw1, hw2⟩ := smoothingWidth_ends
  have hbend : bend 1 = 0 := bend_eq_zero (by norm_num)
  have hbox : ∀ p ∈ ({a, b, c, d} : Set _), p ∉ modelBox := by
    simp only [mem_insert_iff, mem_singleton_iff]
    rintro p (rfl | rfl | rfl | rfl) hp <;> simp [a, b, c, d, modelPoint_mem_modelBox] at hp
  have h₁ := isTwoArcLink_of_agreesWith (a := a) (b := b) (c := c) (d := d) hφ hL
    (α := overArc) (β := underArc)
    (by simp [overArc, a, hbend]) (by norm_num [overArc, b, hbend])
    (by simp [underArc, c]) (by norm_num [underArc, d]) crossingModel_inter_modelBox
    (fun u _ v _ e => by have := congrArg (· 0) e; simp [overArc] at this; linarith)
    (fun u _ v _ e => by have := congrArg (· 1) e; simp [underArc] at this; linarith)
    (fun u v e => by
      have h0 := congrArg (· 0) e; have h2 := congrArg (· 2) e
      simp [overArc, underArc] at h0 h2
      exact absurd h2 (by rw [h0]; exact (bend_pos (by norm_num)).ne')) hbox
  have h₂ := isTwoArcLink_of_agreesWith (a := a) (b := d) (c := c) (d := b) hφ hA
    (α := smoothingArc (-1)) (β := smoothingArc 1)
    (by simp [smoothingArc, a, hw1]) (by norm_num [smoothingArc, d, hw2])
    (by norm_num [smoothingArc, c, hw1]) (by norm_num [smoothingArc, b, hw2])
    smoothingModelA_inter_modelBox (injective_smoothingArc _).injOn (injective_smoothingArc _).injOn
    smoothingArc_ne
    (fun p hp => hbox p (by simp only [mem_insert_iff, mem_singleton_iff] at hp ⊢; tauto))
  have h₃ := isTwoArcLink_of_agreesWith (a := a) (b := c) (c := d) (d := b) hφ hB
    (α := flipSecond.comp (smoothingArc (-1))) (β := flipSecond.comp (smoothingArc 1))
    (by simp [flipSecond, smoothingArc, a, hw1]) (by norm_num [flipSecond, smoothingArc, c, hw2])
    (by norm_num [flipSecond, smoothingArc, d, hw1])
    (by norm_num [flipSecond, smoothingArc, b, hw2])
    smoothingModelB_inter_modelBox (injective_flipSecond.comp (injective_smoothingArc _)).injOn
    (injective_flipSecond.comp (injective_smoothingArc _)).injOn
    (fun u v e => smoothingArc_ne u v (injective_flipSecond e))
    (fun p hp => hbox p (by simp only [mem_insert_iff, mem_singleton_iff] at hp ⊢; tauto))
  exact ⟨_, _, _, _, h₁, h₂, h₃.reverse_right⟩

variable [PathConnectedSpace M] {x₀ : M} {R : Type*} [CommRing R]

/-- At a Kauffman triple the traces sum to zero. -/
theorem linkTrace_kauffmanTriple (ρ : FundamentalGroup M x₀ →* SL(2, R))
    {L LA LB : FramedLink I M} (h : IsKauffmanTriple o L LA LB) :
    linkTrace ρ L + linkTrace ρ LA + linkTrace ρ LB = 0 := by
  obtain ⟨φ, K, hφ, hL, hA, hB⟩ := h
  obtain ⟨_, _, _, _, h₁, h₂, h₃⟩ := exists_isTwoArcLink_triple hφ hL hA hB
  exact h₁.linkTrace_sum_eq_zero h₂ h₃

end Canon.Skein
