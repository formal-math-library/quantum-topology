import Canon.Other.Proofs.Lemmas.Skein.BandModel.BandCoord
import Canon.Other.Proofs.Lemmas.Skein.BandModel.Realisation
import Canon.Other.Proofs.Lemmas.Skein.ChordCalculus.TurnState

/-!
# Pulling a turn through its band

In a crossingless diagram let the chord `a b` turn back to the side from which it starts, with no
port inside, and let `x` and `y` be the mates of the other ends of its two strands. The path from
`x` through the turn to `y` is homotopic, relative to its ends, to the chord from `x` to `y`: first
the part in the band is drawn back to the near side, then the whole in the square. Both steps avoid
the middle of the strand that leads on from `y`.
-/

noncomputable section

open Set Real Canon.ChordCalculus
open scoped Manifold ContDiff

namespace Canon.Skein.BandModel

open BandData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : ManifoldOrientation I F} {G : BandData F} {Λ Λ' : Layout (Fin G.numEdges)}
  {l m : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}

namespace BandData.IsAdmissible

variable (hΛ : G.IsAdmissible Λ l) (hl : IsState G.sideDisc l)
include hΛ hl

omit [TopologicalSpace F] in
/-- A chord begins on the outward line at its port, one speed away. -/
lemma chordCurve_zero {u : Port (Fin G.numEdges)} (hu : u ∈ ends l) :
    G.chordCurve Λ u (mate l u) 0 = G.foot Λ u + G.speed Λ l u • G.outward u := by
  rw [chordCurve_start hΛ hl hu (by norm_num), sub_zero, mul_one]

omit [TopologicalSpace F] in
/-- A chord ends on the outward line at the mate, one speed away. -/
lemma chordCurve_one {u : Port (Fin G.numEdges)} (hu : u ∈ ends l) :
    G.chordCurve Λ u (mate l u) 1 =
      G.foot Λ (mate l u) + G.speed Λ l (mate l u) • G.outward (mate l u) := by
  rw [← hΛ.chordCurve_zero hl (hl.mate_spec hu).1, G.chordCurve_mate hl hu, sub_zero]

variable (hG : IsBandGraph o G) {u : Port (Fin G.numEdges)} (hu : u ∈ ends l)
include hG hu

/-- A chord is continuous, and so is a strand. -/
lemma continuous_curves :
    Continuous (G.chordCurve Λ u (mate l u)) ∧ Continuous (G.strandCurve Λ l u.1) := by
  obtain ⟨h₁, h₂⟩ := contDiff_curves (Λs := fun _ => Λ) ⟨fun _ => contDiff_const,
    fun _ => contDiff_const, fun _ => contDiff_const, fun _ => contDiff_const,
    contDiff_const⟩ (fun _ => hΛ) hl hG hu
  exact ⟨(h₁.continuous.comp (Continuous.prodMk_right (0 : ℝ)) : _),
    (h₂.continuous.comp (Continuous.prodMk_right (0 : ℝ)) : _)⟩

/-- The band coordinates of the outer end of the turn at a port. -/
lemma bandCoord_foot_add : let z := G.foot Λ u + G.speed Λ l u • G.outward u
    |quarterTurn (-G.sideDir (side u)) z 0 - 1| < 1 / 2 ∧
      |quarterTurn (-G.sideDir (side u)) z 1| < G.width ∧
      G.bandCoord (side u) z 1 = Λ.pos u.1 := by
  intro z
  have hz : quarterTurn (-G.sideDir (side u)) z =
      !₂[circleWidth (G.portHeight Λ u) + G.speed Λ l u, G.portHeight Λ u] := by
    simp only [z, foot_add_smul, quarterTurn_neg_quarterTurn]
  obtain ⟨c₀, c₁⟩ := circleWidth_mem (hΛ.abs_portHeight_le hG hu)
  obtain ⟨s₀, s₁⟩ := hΛ.speed_mem hl hG hu
  have hr := hΛ.radius_le u hu
  have hw := hG.width_pos
  have hp : |G.width * Λ.pos u.1| < G.width := by
    rw [abs_mul, abs_of_pos hw]
    nlinarith [hΛ.pos_le u hu]
  refine ⟨?_, ?_, ?_⟩
  · rw [hz]
    simp only [Matrix.cons_val_zero, abs_lt]
    constructor <;> linarith
  · rw [hz]
    rcases u with ⟨r, _ | _⟩ <;> simpa [portHeight] using hp
  · rcases u with ⟨r, _ | _⟩ <;> simp only [side] at hz <;>
      simp [bandCoord, side, hz, portHeight, hw.ne']

/-- Some time inside a strand is the middle of its band. -/
lemma exists_strandCurve_middle :
    ∃ τ ∈ Ioo (0 : ℝ) 1,
      G.strandCurve Λ l u.1 (if u.2 then 1 - τ else τ) 0 = G.length u.1.1 / 2 := by
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, c₁, c₂⟩ := hΛ.strand_bounds hl hG hu
  have hL := hG.one_le_length u.1.1
  have hc : Continuous fun τ => G.strandCurve Λ l u.1 τ 0 :=
    (PiLp.continuous_apply 2 _ 0).comp (hΛ.continuous_curves hl hG hu).2
  obtain ⟨τ, hτ, he⟩ := intermediate_value_Ioo (zero_le_one' ℝ) hc.continuousOn
    (show G.length u.1.1 / 2 ∈ Ioo (G.strandCurve Λ l u.1 0 0) (G.strandCurve Λ l u.1 1 0) by
      simp only [strandCurve, Matrix.cons_val_zero,
        pieceTime_start _ _ _ _ (show (0 : ℝ) ≤ 1 / 3 by norm_num),
        pieceTime_end _ _ _ _ (show (2 / 3 : ℝ) ≤ 1 by norm_num), mem_Ioo, mul_zero, add_zero,
        sub_self, mul_zero, sub_zero]
      constructor <;> linarith)
  rcases hb : u.2
  · exact ⟨τ, hτ, by simpa using he⟩
  · exact ⟨1 - τ, ⟨by linarith [hτ.2], by linarith [hτ.1]⟩, by simpa using he⟩

end BandData.IsAdmissible

/-- The strand from a port begins where the chord at that port begins. -/
lemma band_strand_eq_disc_chord (hG : IsBandGraph o G) (hΛ : G.IsAdmissible Λ l)
    (hl : IsState G.sideDisc l) {u : Port (Fin G.numEdges)} (hu : u ∈ ends l) :
    G.band u.1.1 (G.strandCurve Λ l u.1 (if u.2 then 1 else 0)) =
      G.disc (G.sideSquare (side u)) (G.chordCurve Λ u (mate l u) 0) := by
  have h := hΛ.band_strandCurve_near hl hG hu (t := 0) (by norm_num)
  rw [sub_zero, add_zero, mul_one] at h
  rw [h, hΛ.chordCurve_zero hl hu]

/-- The path through a turn is homotopic to the chord past it, off a point of the strand that
follows. -/
theorem exists_turnHomotopy (hG : IsBandGraph o G) (hΛ : G.IsAdmissible Λ l)
    (hl : IsState G.sideDisc l) (hΛ' : G.IsAdmissible Λ' m) (hm : IsState G.sideDisc m)
    {a b x y : Port (Fin G.numEdges)} (ha : a ∈ ends l) (hx : x ∈ ends l) (hx' : x ∈ ends m)
    (hab : side a = side b) (hmab : mate l a = b) (hmx : mate l x = partner a)
    (hmy : mate l (partner b) = y) (hxy : mate m x = y)
    (hnd : [a, b, partner a, partner b, x, y].Nodup)
    (hinner : ∀ q ∈ ends l, ¬Between (key G.sidePos a, key G.sidePos b) (key G.sidePos q))
    (hpos : Λ'.pos = Λ.pos) (hsx : G.speed Λ' m x = G.speed Λ l x)
    (hsy : G.speed Λ' m y = G.speed Λ l y) :
    ∃ τ₀ ∈ Ioo (0 : ℝ) 1, ∃ T : ℝ × ℝ → F, ContinuousOn T (Icc 0 1 ×ˢ Icc 0 1) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1,
        T (0, τ / 5) = (G.chordPoint I Λ l x τ).proj.1 ∧
        T (0, (1 + τ) / 5) = (G.strandPoint I Λ l (partner a).1
          (if (partner a).2 then 1 - τ else τ)).proj.1 ∧
        T (0, (2 + τ) / 5) = (G.chordPoint I Λ l a τ).proj.1 ∧
        T (0, (3 + τ) / 5) = (G.strandPoint I Λ l b.1 (if b.2 then 1 - τ else τ)).proj.1 ∧
        T (0, (4 + τ) / 5) = (G.chordPoint I Λ l (partner b) τ).proj.1 ∧
        T (1, τ) = (G.chordPoint I Λ' m x τ).proj.1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, T (s, 0) = (G.chordPoint I Λ l x 0).proj.1 ∧
        T (s, 1) = (G.chordPoint I Λ l (partner b) 1).proj.1) ∧
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        T p ≠ (G.strandPoint I Λ l y.1 (if y.2 then 1 - τ₀ else τ₀)).proj.1 := by
  -- ports and strands
  obtain ⟨a', ha'⟩ : ∃ p, p = partner a := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ p, p = partner b := ⟨_, rfl⟩
  rw [← ha', ← hb'] at hnd
  rw [← ha'] at hmx
  rw [← hb'] at hmy
  simp only [← ha', ← hb']
  have hbe : b ∈ ends l := hmab ▸ (hl.mate_spec ha).1
  have hae' : a' ∈ ends l := ha' ▸ hl.partner_mem a ha
  have hbe' : b' ∈ ends l := hb' ▸ hl.partner_mem b hbe
  have hye : y ∈ ends l := hmy ▸ (hl.mate_spec hbe').1
  have hss : side a' = side b' := by rw [ha', hb']; exact side_partner hab
  obtain ⟨hab₁, hab₂⟩ : a.1.1 = b.1.1 ∧ a.2 = b.2 := Prod.mk.inj hab
  have he₁ : a'.1 = a.1 := by rw [ha']; rfl
  have he₂ : b'.1 = b.1 := by rw [hb']; rfl
  have hd₁ : a'.2 = !a.2 := by rw [ha']; rfl
  have hd₂ : b'.2 = !b.2 := by rw [hb']; rfl
  set e := a.1.1 with he
  set L := G.length e
  obtain ⟨τ₀, hτ₀, hmid⟩ := hΛ.exists_strandCurve_middle hl hG hye
  set qy := G.strandCurve Λ l y.1 (if y.2 then 1 - τ₀ else τ₀)
  have hτy : (if y.2 then 1 - τ₀ else τ₀) ∈ Icc (0 : ℝ) 1 := by
    cases y.2 <;> simp <;> constructor <;> linarith [hτ₀.1, hτ₀.2]
  have hqy : qy ∈ bandBox (G.length y.1.1) :=
    hΛ.strandCurve_mem hl hG hye ⟨by linarith [hτy.1], by linarith [hτy.2]⟩
  -- the point to be avoided is in no square and in the band of `y` only
  have hoff : ∀ v z, z ∈ vertexSquare → G.disc v z ≠ G.band y.1.1 qy := fun v z hz h => by
    have hL := hG.one_le_length y.1.1
    rcases hG.band_square _ v _ hqy ⟨z, hz, h⟩ with ⟨h₀, -⟩ | ⟨h₀, -⟩ <;>
      rw [hmid] at h₀ <;> linarith
  -- the interval across the band that contains the turn and not the strand of `y`
  set lo := min (G.width * Λ.pos a.1 - 2 * Λ.radius a) (G.width * Λ.pos b.1 - 2 * Λ.radius b)
  set hi := max (G.width * Λ.pos a.1 + 2 * Λ.radius a) (G.width * Λ.pos b.1 + 2 * Λ.radius b)
  let J : Set Plane := {p | p ∈ bandBox L ∧ G.width * p 1 ∈ Icc lo hi}
  have hJc : Convex ℝ J := by
    rintro p ⟨⟨p₀, p₁, p₂⟩, p₃, p₄⟩ q ⟨⟨q₀, q₁, q₂⟩, q₃, q₄⟩ s t hs ht hst
    obtain ⟨p₅, p₆⟩ := abs_lt.1 p₂
    obtain ⟨q₅, q₆⟩ := abs_lt.1 q₂
    have h₁ := convex_Ioo (-(1 / 2) : ℝ) (L + 1 / 2) ⟨p₀, p₁⟩ ⟨q₀, q₁⟩ hs ht hst
    have h₂ := convex_Ioo (-1 : ℝ) 1 ⟨p₅, p₆⟩ ⟨q₅, q₆⟩ hs ht hst
    have h₃ := convex_Icc lo hi ⟨p₃, p₄⟩ ⟨q₃, q₄⟩ hs ht hst
    simp only [smul_eq_mul] at h₁ h₂ h₃
    refine ⟨⟨?_, ?_, abs_lt.2 ⟨?_, ?_⟩⟩, ?_⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exacts [h₁.1, h₁.2, h₂.1, h₂.2, by convert h₃ using 1; ring]
  have hrp := hΛ.radius_pos a ha
  have hrq := hΛ.radius_pos b hbe
  have hya : y.1 ≠ a.1 := fun h => by
    have : y = a ∨ y = a' := by
      rw [ha']
      obtain ⟨r, c⟩ := y
      obtain ⟨r', c'⟩ := a
      cases c <;> cases c' <;> simp_all [partner]
    rcases this with rfl | rfl <;> simp at hnd
  have hyb : y.1 ≠ b.1 := fun h => by
    have : y = b ∨ y = b' := by
      rw [hb']
      obtain ⟨r, c⟩ := y
      obtain ⟨r', c'⟩ := b
      cases c <;> cases c' <;> simp_all [partner]
    rcases this with rfl | rfl <;> simp at hnd
  have hyJ : ∀ p ∈ J, y.1.1 = e → p ≠ qy := by
    rintro p ⟨-, hp⟩ hey rfl
    have h1 : qy 1 = Λ.pos y.1 := by simp [qy, strandCurve]
    rw [h1] at hp
    set q : Port (Fin G.numEdges) := (y.1, a.2)
    have hq : q ∈ ends l := G.mem_both hl hye a.2
    have hbet := hinner q hq
    obtain ⟨⟨ea, i⟩, ca⟩ := a
    obtain ⟨⟨eb, j⟩, cb⟩ := b
    obtain ⟨⟨ey, k⟩, cy⟩ := y
    simp only at he hey hab₁ hab₂
    obtain rfl : ey = ea := hey.trans he
    obtain rfl : ey = eb := hab₁
    obtain rfl : ca = cb := hab₂
    have hki : k ≠ i := fun h => hya (by simp [h])
    have hkj : k ≠ j := fun h => hyb (by simp [h])
    simp only [Between, key, side, q, Prod.Lex.toLex_lt_toLex, lt_self_iff_false, false_or,
      true_and] at hbet
    have hout : (k < i ∧ k < j) ∨ (i < k ∧ j < k) := by
      cases ca <;> simp at hbet <;> omega
    rcases hout with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have s₁ := hΛ.separated q hq _ ha (by simp [q]) h₁
      have s₂ := hΛ.separated q hq _ hbe (by simp [q]) h₂
      have := hΛ.radius_pos q hq
      simp only [q] at s₁ s₂ this
      rcases min_le_iff.1 hp.1 with h | h <;> simp only at h <;> linarith
    · have s₁ := hΛ.separated _ ha q hq (by simp [q]) h₁
      have s₂ := hΛ.separated _ hbe q hq (by simp [q]) h₂
      have := hΛ.radius_pos q hq
      simp only [q] at s₁ s₂ this
      rcases le_max_iff.1 hp.2 with h | h <;> simp only at h <;> linarith
  have hband : ∀ p ∈ J, G.band e p ≠ G.band y.1.1 qy := fun p hp h => by
    by_cases hey : y.1.1 = e
    · rw [hey] at h hqy
      exact hyJ p hp hey ((hG.band_patch e).injOn hp.1 hqy h)
    · exact (hG.band_disjoint (Ne.symm hey)).notMem_of_mem_left (mem_image_of_mem _ hp.1)
        (h ▸ mem_image_of_mem _ hqy)
  -- band coordinates along the turn
  let cl : ℝ → ℝ := fun v => projIcc (0 : ℝ) 1 zero_le_one v
  have hcl : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  have hclm : ∀ v, cl v ∈ Icc (0 : ℝ) 1 := fun v => (projIcc (0 : ℝ) 1 zero_le_one v).2
  have hcle : ∀ v ∈ Icc (0 : ℝ) 1, cl v = v := fun v hv => by simp [cl, projIcc_of_mem _ hv]
  have hcl0 : ∀ v, v ≤ 0 → cl v = 0 := fun v hv => by simp [cl, projIcc_of_le_left _ hv]
  have hcl1 : ∀ v, 1 ≤ v → cl v = 1 := fun v hv => by simp [cl, projIcc_of_right_le _ hv]
  let ω₁ : ℝ → Plane := fun τ => G.strandCurve Λ l a'.1 (if a'.2 then 1 - τ else τ)
  let ω₂ : ℝ → Plane := fun τ => G.bandCoord (side a) (G.chordCurve Λ a b τ)
  let ω₃ : ℝ → Plane := fun τ => G.strandCurve Λ l b.1 (if b.2 then 1 - τ else τ)
  have hrev : ∀ (c : Bool) τ, τ ∈ Icc (0 : ℝ) 1 → (if c then 1 - τ else τ) ∈ Icc (0 : ℝ) 1 :=
    fun c τ hτ => by cases c <;> simp <;> constructor <;> linarith [hτ.1, hτ.2]
  have hω₁ : ∀ τ ∈ Icc (0 : ℝ) 1, ω₁ τ ∈ J := fun τ hτ => by
    have h := hrev a'.2 τ hτ
    refine ⟨?_, ?_⟩
    · simpa [ω₁, he₁, L, he] using hΛ.strandCurve_mem hl hG hae'
        (τ := if a'.2 then 1 - τ else τ) ⟨by linarith [h.1], by linarith [h.2]⟩
    · simp only [ω₁, he₁, strandCurve, Matrix.cons_val_one, mem_Icc, lo, hi, min_le_iff,
        le_max_iff]
      constructor <;> left <;> simp <;> linarith
  have hω₃ : ∀ τ ∈ Icc (0 : ℝ) 1, ω₃ τ ∈ J := fun τ hτ => by
    have h := hrev b.2 τ hτ
    refine ⟨?_, ?_⟩
    · simpa [ω₃, hab₁, L] using hΛ.strandCurve_mem hl hG hbe
        (τ := if b.2 then 1 - τ else τ) ⟨by linarith [h.1], by linarith [h.2]⟩
    · simp only [ω₃, strandCurve, Matrix.cons_val_one, mem_Icc, lo, hi, min_le_iff, le_max_iff]
      constructor <;> right <;> simp <;> linarith
  have hω₂ : ∀ τ ∈ Icc (0 : ℝ) 1, ω₂ τ ∈ J ∧
      G.band e (ω₂ τ) = G.disc (G.sideSquare (side a)) (G.chordCurve Λ a b τ) := fun τ hτ => by
    obtain ⟨h₁, h₂, -, h₄⟩ := hΛ.bandCoord_chordCurve hl hG ha (by rw [hmab]; exact hab.symm) hτ
    rw [hmab] at h₁ h₂ h₄
    exact ⟨⟨h₁, h₄⟩, h₂.symm⟩
  -- the far ends in the square of `x`
  set s := side a' with hs
  set V := G.sideSquare s
  have hV₁ : G.sideSquare (side x) = V := by
    rw [← G.sideSquare_mate hl hx, hmx]
  have hV₂ : G.sideSquare (side b') = V := by rw [← hss]
  obtain ⟨p₁, hp₁⟩ : ∃ p, p = G.foot Λ a' + G.speed Λ l a' • G.outward a' := ⟨_, rfl⟩
  obtain ⟨p₄, hp₄⟩ : ∃ p, p = G.foot Λ b' + G.speed Λ l b' • G.outward b' := ⟨_, rfl⟩
  let seg : ℝ → Plane := fun t => (1 - t) • p₁ + t • p₄
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, G.bandCoord s (seg t) ∈ J ∧
      G.band e (G.bandCoord s (seg t)) = G.disc V (seg t) ∧ ‖seg t‖ < 1 := by
    intro t ht
    obtain ⟨a₀, a₁, a₂⟩ := hΛ.bandCoord_foot_add hl hG hae'
    obtain ⟨b₀, b₁, b₂⟩ := hΛ.bandCoord_foot_add hl hG hbe'
    rw [← hp₁, ← hs] at a₀ a₁ a₂
    rw [← hp₄, ← hss] at b₀ b₁ b₂
    have hz : quarterTurn (-G.sideDir s) (seg t) = (1 - t) • quarterTurn (-G.sideDir s) p₁ +
        t • quarterTurn (-G.sideDir s) p₄ := by
      rw [show seg t = p₁ + t • p₄ + (-t) • p₁ by simp only [seg]; module, quarterTurn_add_smul,
        quarterTurn_add_smul]
      module
    have hw := hG.width_pos
    have h0 : |quarterTurn (-G.sideDir s) (seg t) 0 - 1| < 1 / 2 := by
      rw [abs_lt] at a₀ b₀ ⊢
      have := convex_Ioo (-(1 / 2) : ℝ) (1 / 2) a₀ b₀ (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at this
      rw [hz]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      constructor <;> linarith [this.1, this.2]
    have h1 : |quarterTurn (-G.sideDir s) (seg t) 1| < G.width := by
      rw [abs_lt] at a₁ b₁ ⊢
      have := convex_Ioo (-G.width) G.width a₁ b₁ (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at this
      rw [hz]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      constructor <;> linarith [this.1, this.2]
    obtain ⟨hm₁, hm₂⟩ := hG.disc_eq_band_bandCoord s h0 h1
    have hs1 : s.1 = e := by rw [hs, ha']; rfl
    have hco : G.bandCoord s (seg t) 1 = (1 - t) * Λ.pos a.1 + t * Λ.pos b.1 := by
      rw [← he₁, ← he₂, ← a₂, ← b₂]
      obtain ⟨se, sc⟩ := s
      cases sc <;> simp [bandCoord, hz] <;> field_simp
      all_goals ring
    rw [hs1] at hm₁ hm₂
    refine ⟨⟨hm₁, ?_⟩, hm₂.symm, ?_⟩
    · rw [hco]
      have := convex_Icc lo hi (x := G.width * Λ.pos a.1) (y := G.width * Λ.pos b.1)
        ⟨(min_le_left _ _).trans (by linarith),
          le_trans (by linarith) (le_max_left _ _)⟩
        ⟨(min_le_right _ _).trans (by linarith), le_trans (by linarith) (le_max_right _ _)⟩
        (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
      simp only [smul_eq_mul] at this
      convert this using 1
      ring
    · have n₁ : p₁ ∈ Metric.ball (0 : Plane) 1 := by
        rw [mem_ball_zero_iff, hp₁, ← hΛ.chordCurve_zero hl hae']
        exact hΛ.norm_chordCurve_lt hl hG hae' ⟨by norm_num, by norm_num⟩
      have n₄ : p₄ ∈ Metric.ball (0 : Plane) 1 := by
        rw [mem_ball_zero_iff, hp₄, ← hΛ.chordCurve_zero hl hbe']
        exact hΛ.norm_chordCurve_lt hl hG hbe' ⟨by norm_num, by norm_num⟩
      exact mem_ball_zero_iff.1
        (convex_ball 0 1 n₁ n₄ (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t))
  let χ₀ : ℝ → Plane := G.chordCurve Λ x a'
  let χ₄ : ℝ → Plane := G.chordCurve Λ b' y
  let χ : ℝ → Plane := G.chordCurve Λ' x y
  have hχ₀1 : χ₀ 1 = p₁ := by
    have h := hΛ.chordCurve_one hl hx
    rw [hmx] at h; rw [hp₁]; exact h
  have hχ₄0 : χ₄ 0 = p₄ := by
    have h := hΛ.chordCurve_zero hl hbe'
    rw [hmy] at h; rw [hp₄]; exact h
  have hχ0 : χ 0 = χ₀ 0 := by
    have h := hΛ'.chordCurve_zero hm hx'
    have h' := hΛ.chordCurve_zero hl hx
    rw [hxy, hsx] at h
    rw [hmx] at h'
    show G.chordCurve Λ' x y 0 = G.chordCurve Λ x a' 0
    rw [h, h']
    simp only [foot, portHeight, hpos]
  have hχ1 : χ 1 = χ₄ 1 := by
    have h := hΛ'.chordCurve_one hm hx'
    have h' := hΛ.chordCurve_one hl hbe'
    rw [hxy, hsy] at h
    rw [hmy] at h'
    show G.chordCurve Λ' x y 1 = G.chordCurve Λ b' y 1
    rw [h, h']
    simp only [foot, portHeight, hpos]
  have hnorm : ∀ τ ∈ Icc (0 : ℝ) 1, ‖χ₀ τ‖ < 1 ∧ ‖χ₄ τ‖ < 1 ∧ ‖χ τ‖ < 1 := fun τ hτ => by
    have hm' : τ ∈ Ioo (-(1 / 3)) (4 / 3 : ℝ) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have h₀ := hΛ.norm_chordCurve_lt hl hG hx hm'
    have h₄ := hΛ.norm_chordCurve_lt hl hG hbe' hm'
    have h := hΛ'.norm_chordCurve_lt hm hG hx' hm'
    rw [hmx] at h₀
    rw [hmy] at h₄
    rw [hxy] at h
    exact ⟨h₀, h₄, h⟩
  -- the junctions
  have hj₁ : G.band e (ω₁ 0) = G.disc V p₁ := by
    have h := band_strand_eq_disc_chord hG hΛ hl hae'
    rw [hΛ.chordCurve_zero hl hae', ← hp₁] at h
    simpa [ω₁, he₁, he, hs, V] using h
  have hj₄ : G.band e (ω₃ 1) = G.disc V p₄ := by
    have h := band_strand_eq_disc_chord hG hΛ hl hbe'
    rw [hΛ.chordCurve_zero hl hbe', ← hp₄, hV₂] at h
    rw [← h]
    simp only [ω₃, hd₂, he₂, hab₁]
    cases b.2 <;> simp
  have hj₂ : ω₁ 1 = ω₂ 0 := by
    refine (hG.band_patch e).injOn (hω₁ 1 (by simp)).1 (hω₂ 0 (by simp)).1.1 ?_
    rw [(hω₂ 0 (by simp)).2]
    have h := band_strand_eq_disc_chord hG hΛ hl ha
    rw [hmab] at h
    rw [← h]
    simp only [ω₁, hd₁, he₁, ← he]
    cases a.2 <;> simp
  have hj₃ : ω₂ 1 = ω₃ 0 := by
    refine (hG.band_patch e).injOn (hω₂ 1 (by simp)).1.1 (hω₃ 0 (by simp)).1 ?_
    rw [(hω₂ 1 (by simp)).2]
    have h := band_strand_eq_disc_chord hG hΛ hl hbe
    rw [hΛ.chordCurve_zero hl hbe] at h
    have h₁ := hΛ.chordCurve_one hl ha
    rw [hmab] at h₁
    rw [h₁, show G.sideSquare (side a) = G.sideSquare (side b) by rw [hab], ← h]
    simp only [ω₃, hab₁]
    cases b.2 <;> simp
  let Ω : ℝ → Plane := fun v => if v ≤ 2 then ω₁ (cl (v - 1)) else
    if v ≤ 3 then ω₂ (cl (v - 2)) else ω₃ (cl (v - 3))
  let S : ℝ → ℝ := fun v => cl ((v - 1) / 3)
  let Ψ : ℝ → Plane := fun v => if v ≤ 1 then χ₀ (cl v) else
    if v ≤ 4 then seg (S v) else χ₄ (cl (v - 4))
  have hΩJ : ∀ v, Ω v ∈ J := fun v => by
    simp only [Ω]
    split_ifs
    exacts [hω₁ _ (hclm _), (hω₂ _ (hclm _)).1, hω₃ _ (hclm _)]
  have hdirc : ∀ c : Bool, Continuous fun τ : ℝ => if c then 1 - τ else τ := fun c => by
    cases c <;> simp <;> fun_prop
  have hcω₁ : Continuous ω₁ := (hΛ.continuous_curves hl hG hae').2.comp (hdirc _)
  have hcω₂ : Continuous ω₂ := by
    have h := (hΛ.continuous_curves hl hG ha).1
    rw [hmab] at h
    exact (G.continuous_bandCoord _).comp h
  have hcω₃ : Continuous ω₃ := (hΛ.continuous_curves hl hG hbe).2.comp (hdirc _)
  have hcχ₀ : Continuous χ₀ := by
    have h := (hΛ.continuous_curves hl hG hx).1
    rwa [hmx] at h
  have hcχ₄ : Continuous χ₄ := by
    have h := (hΛ.continuous_curves hl hG hbe').1
    rwa [hmy] at h
  have hcχ : Continuous χ := by
    have h := (hΛ'.continuous_curves hm hG hx').1
    rwa [hxy] at h
  have hcseg : Continuous seg := by fun_prop
  have hΩc : Continuous Ω := by
    refine Continuous.if_le (hcω₁.comp (hcl.comp (continuous_id.sub continuous_const)))
      (Continuous.if_le (hcω₂.comp (hcl.comp (continuous_id.sub continuous_const)))
        (hcω₃.comp (hcl.comp (continuous_id.sub continuous_const))) continuous_id continuous_const
        fun v hv => ?_) continuous_id continuous_const fun v hv => ?_
    · subst hv
      norm_num [hcl0, hcl1, hj₃]
    · subst hv
      norm_num [hcl0, hcl1, hj₂]
  have hΨc : Continuous Ψ := by
    refine Continuous.if_le (hcχ₀.comp hcl)
      (Continuous.if_le (hcseg.comp (hcl.comp (by fun_prop)))
        (hcχ₄.comp (hcl.comp (continuous_id.sub continuous_const))) continuous_id continuous_const
        fun v hv => ?_) continuous_id continuous_const fun v hv => ?_
    · subst hv
      norm_num [S, hcl0, hcl1, hχ₄0, seg]
    · subst hv
      norm_num [S, hcl0, hcl1, hχ₀1, seg]
  have hΨn : ∀ v, ‖Ψ v‖ < 1 := fun v => by
    simp only [Ψ]
    split_ifs
    exacts [(hnorm _ (hclm _)).1, (hseg _ (hclm _)).2.2, (hnorm _ (hclm _)).2.1]
  let Φ₁ : ℝ × ℝ → Plane := fun p => (1 - cl p.1) • Ω p.2 + cl p.1 • G.bandCoord s (seg (S p.2))
  let Φ₂ : ℝ × ℝ → Plane := fun p => (1 - cl p.1) • Ψ p.2 + cl p.1 • χ (cl (p.2 / 5))
  have hΦ₁J : ∀ p, Φ₁ p ∈ J := fun p => hJc (hΩJ _) (hseg _ (hclm _)).1
    (sub_nonneg.2 (hclm _).2) (hclm _).1 (sub_add_cancel _ _)
  have hΦ₂n : ∀ p, Φ₂ p ∈ Metric.ball (0 : Plane) 1 := fun p =>
    convex_ball 0 1 (mem_ball_zero_iff.2 (hΨn _)) (mem_ball_zero_iff.2 (hnorm _ (hclm _)).2.2)
      (sub_nonneg.2 (hclm _).2) (hclm _).1 (sub_add_cancel _ _)
  let K₁ : ℝ × ℝ → F := fun p => if p.2 ≤ 1 then G.disc V (χ₀ (cl p.2)) else
    if p.2 ≤ 4 then G.band e (Φ₁ p) else G.disc V (χ₄ (cl (p.2 - 4)))
  let K₂ : ℝ × ℝ → F := fun p => G.disc V (Φ₂ p)
  have hsq : ∀ z : Plane, ‖z‖ < 1 → z ∈ vertexBox := fun z hz =>
    vertexSquare_subset_vertexBox (mem_vertexSquare_of_norm_lt hz)
  have hcd : ∀ {P : Type} [TopologicalSpace P] (f : P → Plane), Continuous f →
      (∀ p, ‖f p‖ < 1) → Continuous fun p => G.disc V (f p) := fun f hf hn =>
    (hG.disc_patch V).smooth.continuousOn.comp_continuous hf fun p => hsq _ (hn p)
  have hΦ₁c : Continuous Φ₁ := by
    have := (G.continuous_bandCoord s).comp (hcseg.comp (hcl.comp
      (show Continuous fun v : ℝ => (v - 1) / 3 by fun_prop)))
    exact ((continuous_const.sub (hcl.comp continuous_fst)).smul (hΩc.comp continuous_snd)).add
      ((hcl.comp continuous_fst).smul (this.comp continuous_snd))
  have hΦ₂c : Continuous Φ₂ :=
    ((continuous_const.sub (hcl.comp continuous_fst)).smul (hΨc.comp continuous_snd)).add
      ((hcl.comp continuous_fst).smul (hcχ.comp (hcl.comp (continuous_snd.div_const _))))
  have hK₁c : Continuous K₁ := by
    refine Continuous.if_le (hcd _ (hcχ₀.comp (hcl.comp continuous_snd))
        fun p => (hnorm _ (hclm _)).1)
      (Continuous.if_le ((hG.band_patch e).smooth.continuousOn.comp_continuous hΦ₁c
          fun p => (hΦ₁J p).1)
        (hcd _ (hcχ₄.comp (hcl.comp (continuous_snd.sub continuous_const)))
          fun p => (hnorm _ (hclm _)).2.1) continuous_snd continuous_const fun p hp => ?_)
      continuous_snd continuous_const fun p hp => ?_
    · have h : G.band e (G.bandCoord s (seg 1)) = G.band e (ω₃ 1) := by
        rw [(hseg 1 (by simp)).2.1, hj₄]; simp [seg]
      have h' : G.bandCoord s (seg 1) = ω₃ 1 :=
        (hG.band_patch e).injOn (hseg 1 (by simp)).1.1 (hω₃ 1 (by simp)).1 h
      show G.band e (Φ₁ p) = G.disc V (χ₄ (cl (p.2 - 4)))
      simp only [Φ₁, Ω, S, hp]
      norm_num [hcl0, hcl1, h', hχ₄0]
      rw [← add_smul, sub_add_cancel, one_smul, hj₄]
    · have h : G.band e (G.bandCoord s (seg 0)) = G.band e (ω₁ 0) := by
        rw [(hseg 0 (by simp)).2.1, hj₁]; simp [seg]
      have h' : G.bandCoord s (seg 0) = ω₁ 0 :=
        (hG.band_patch e).injOn (hseg 0 (by simp)).1.1 (hω₁ 0 (by simp)).1 h
      rw [if_pos (by linarith : p.2 ≤ 4)]
      simp only [Φ₁, Ω, S, hp]
      norm_num [hcl0, hcl1, h', hχ₀1]
      rw [← add_smul, sub_add_cancel, one_smul, hj₁]
  have hK₁1 : ∀ v, K₁ (1, v) = K₂ (0, v) := fun v => by
    have h0 : cl 0 = 0 := hcl0 0 le_rfl
    have h1 : cl 1 = 1 := hcl1 1 le_rfl
    simp only [K₁, K₂, Φ₁, Φ₂, Ψ, h0, h1]
    split_ifs <;> simp [(hseg _ (hclm _)).2.1, S]
  let T : ℝ × ℝ → F := fun p =>
    if p.1 ≤ 1 / 2 then K₁ (2 * p.1, 5 * p.2) else K₂ (2 * p.1 - 1, 5 * p.2)
  have hTc : Continuous T := by
    refine Continuous.if_le (hK₁c.comp (by fun_prop))
      (((hcd _ hΦ₂c fun p => mem_ball_zero_iff.1 (hΦ₂n p))).comp
        (show Continuous fun p : ℝ × ℝ => (2 * p.1 - 1, 5 * p.2) by fun_prop))
      continuous_fst continuous_const fun p hp => ?_
    simp only [hp]
    norm_num
    exact hK₁1 _
  refine ⟨τ₀, hτ₀, T, hTc.continuousOn, fun τ hτ => ?_, fun σ hσ => ?_, fun p _ => ?_⟩
  · obtain ⟨t₀, t₁⟩ := hτ
    have hfive : ∀ i : ℝ, T (0, (i + τ) / 5) = K₁ (0, i + τ) := fun i => by
      simp only [T, mul_zero, mul_div_cancel₀ _ (show (5 : ℝ) ≠ 0 by norm_num)]
      norm_num
    have hΦ0 : ∀ v, Φ₁ (0, v) = Ω v := fun v => by simp [Φ₁, hcl0 0 le_rfl]
    have hcx : (G.chordPoint I Λ l x τ).proj.1 = G.disc V (χ₀ τ) := by
      simp only [chordPoint, verticalPoint_fst, hmx, hV₁, χ₀]
    have hcb : (G.chordPoint I Λ l b' τ).proj.1 = G.disc V (χ₄ τ) := by
      simp only [chordPoint, verticalPoint_fst, hmy, hV₂, χ₄]
    have h0 := hfive 0
    rw [zero_add] at h0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h0, hcx]
      simp only [K₁, if_pos t₁, hcle τ ⟨t₀, t₁⟩]
    · rw [hfive]
      simp only [strandPoint, verticalPoint_fst, he₁, ← he, K₁, hΦ0]
      rcases t₀.eq_or_lt with rfl | t₀'
      · norm_num [hcl1, hχ₀1]
        simpa [ω₁, he₁] using hj₁.symm
      · rw [if_neg (by linarith), if_pos (by linarith)]
        simp only [Ω, if_pos (show 1 + τ ≤ 2 by linarith), ω₁, he₁,
          hcle (1 + τ - 1) ⟨by linarith, by linarith⟩]
        norm_num
    · rw [hfive]
      simp only [chordPoint, verticalPoint_fst, hmab, K₁, hΦ0]
      rw [if_neg (by linarith), if_pos (by linarith), ← (hω₂ τ ⟨t₀, t₁⟩).2]
      congr 1
      simp only [Ω]
      rcases t₀.eq_or_lt with rfl | t₀'
      · norm_num [hcl1, hj₂]
      · rw [if_neg (by linarith), if_pos (by linarith), hcle _ ⟨by linarith, by linarith⟩]
        norm_num
    · rw [hfive]
      simp only [strandPoint, verticalPoint_fst, ← hab₁, K₁, hΦ0]
      rw [if_neg (by linarith), if_pos (by linarith)]
      congr 1
      simp only [Ω, if_neg (show ¬3 + τ ≤ 2 by linarith)]
      rcases t₀.eq_or_lt with rfl | t₀'
      · norm_num [hcl1, hj₃, ω₃]
      · rw [if_neg (by linarith), hcle _ ⟨by linarith, by linarith⟩]
        norm_num [ω₃]
    · rw [hfive, hcb]
      simp only [K₁, if_neg (show ¬4 + τ ≤ 1 by linarith), hΦ0]
      rcases t₀.eq_or_lt with rfl | t₀'
      · norm_num [Ω, hcl1, hj₄, hχ₄0]
      · rw [if_neg (by linarith), hcle _ ⟨by linarith, by linarith⟩]
        norm_num
    · simp only [chordPoint, verticalPoint_fst, hxy, hV₁, T, K₂, Φ₂]
      norm_num [hcl1, hcle τ ⟨t₀, t₁⟩, χ]
  · have hends : ∀ i, (i = 0 ∨ i = 5) → T (σ, i / 5) = K₁ (0, i) := by
      intro i hi
      simp only [T, mul_div_cancel₀ _ (show (5 : ℝ) ≠ 0 by norm_num)]
      rcases hi with rfl | rfl <;>
        norm_num [K₁, K₂, Φ₂, Ψ, hcl0, hcl1, hχ0, hχ1, ← add_smul]
    constructor
    · have h := hends 0 (.inl rfl)
      rw [zero_div] at h
      rw [h]
      simp only [chordPoint, verticalPoint_fst, hmx, hV₁, K₁]
      norm_num [hcl0, χ₀]
    · have h := hends 5 (.inr rfl)
      rw [div_self (by norm_num)] at h
      rw [h]
      simp only [chordPoint, verticalPoint_fst, hmy, hV₂, K₁]
      norm_num [hcl1, χ₄]
  · show T p ≠ G.band y.1.1 qy
    simp only [T, K₁, K₂]
    split_ifs
    · exact hoff V _ (mem_vertexSquare_of_norm_lt (hnorm _ (hclm _)).1)
    · exact hband _ (hΦ₁J _)
    · exact hoff V _ (mem_vertexSquare_of_norm_lt (hnorm _ (hclm _)).2.1)
    · exact hoff V _ (mem_vertexSquare_of_norm_lt (mem_ball_zero_iff.1 (hΦ₂n _)))

end Canon.Skein.BandModel

end
