import Canon.Other.Proofs.Lemmas.Skein.Bigon.Strip

/-!
# Tangles in the bigon given by curves in strip coordinates

A vertically framed tangle over the bigon can be given by the coordinates and the height of each
component. Two of them are isotopic if the linear family between the coordinates stays a tangle.
-/

noncomputable section

open Set Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Bigon

open Real (smoothTransition)

/-- A curve over the bigon in strip coordinates, with its height. -/
structure StripCurve where
  /-- The position across the strip, from `0` on the left edge to `1` on the right. -/
  x : ℝ → ℝ
  /-- The position along the strip. -/
  y : ℝ → ℝ
  /-- The height. -/
  z : ℝ → ℝ

namespace StripCurve

/-- The curve with framing of length `r`. -/
def band (c : StripCurve) (r t : ℝ) : FramedPoint bigon.punctured :=
  stripFrame (c.x t) (c.y t) (c.z t) r

/-- The three coordinates at a time. -/
def coord (c : StripCurve) (t : ℝ) : ℝ × ℝ × ℝ := (c.x t, c.y t, c.z t)

/-- The curve between two curves at parameter `p`. -/
def mix (p : ℝ) (c d : StripCurve) : StripCurve where
  x t := (1 - p) * c.x t + p * d.x t
  y t := (1 - p) * c.y t + p * d.y t
  z t := (1 - p) * c.z t + p * d.z t

@[simp] lemma mix_zero (c d : StripCurve) : mix 0 c d = c := by simp [mix]

@[simp] lemma mix_one (c d : StripCurve) : mix 1 c d = d := by simp [mix]

/-- All three coordinates are smooth. -/
def IsSmooth (c : StripCurve) : Prop :=
  ContDiff ℝ ∞ c.x ∧ ContDiff ℝ ∞ c.y ∧ ContDiff ℝ ∞ c.z

/-- The conditions on a single closed component. -/
structure IsLoop (c : StripCurve) : Prop where
  smooth : c.IsSmooth
  periodic : ∀ t, c.coord (t + 1) = c.coord t
  mem : ∀ t, c.x t ∈ Ioo (0 : ℝ) 1 ∧ c.z t ∈ Ioo (0 : ℝ) 1
  regular : ∀ t, deriv c.x t ≠ 0 ∨ deriv c.y t ≠ 0
  injective : ∀ s t, c.coord s = c.coord t → ∃ k : ℤ, t = s + k

/-- The conditions on a single arc. -/
structure IsArc (c : StripCurve) : Prop where
  smooth : c.IsSmooth
  ends : ∀ b, c.x (endTime b) = 0 ∨ c.x (endTime b) = 1
  interior : ∀ t ∈ Ioo (0 : ℝ) 1, c.x t ∈ Ioo (0 : ℝ) 1
  height : ∀ t ∈ Icc (0 : ℝ) 1, c.z t ∈ Ioo (0 : ℝ) 1
  transverse : ∀ b, deriv c.x (endTime b) ≠ 0
  regular : ∀ t ∈ Icc (0 : ℝ) 1, deriv c.x t ≠ 0 ∨ deriv c.y t ≠ 0
  injective : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c.coord s = c.coord t → s = t
  ends_ne : c.x (endTime false) = c.x (endTime true) → c.z (endTime false) ≠ c.z (endTime true)

lemma IsArc.x_mem {c : StripCurve} (h : c.IsArc) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    c.x t ∈ Icc (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le ht.1 with e | h0
  · subst e; rcases h.ends false with e | e <;> simp_all [endTime]
  rcases eq_or_lt_of_le ht.2 with e | h1
  · subst e; rcases h.ends true with e | e <;> simp_all [endTime]
  exact Ioo_subset_Icc_self (h.interior t ⟨h0, h1⟩)

/-- The conditions on two different arcs. -/
structure AreDisjoint (c d : StripCurve) : Prop where
  coord_ne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c.coord s ≠ d.coord t
  ends_ne : ∀ b b', c.x (endTime b) = d.x (endTime b') → c.z (endTime b) ≠ d.z (endTime b')

lemma AreDisjoint.symm {c d : StripCurve} (h : AreDisjoint c d) : AreDisjoint d c :=
  ⟨fun s hs t ht e => h.coord_ne t ht s hs e.symm, fun b b' e => (h.ends_ne b' b e.symm).symm⟩

end StripCurve

open StripCurve

/-- Curves in strip coordinates that make a tangle. -/
structure IsStripTangle {n m : ℕ} (loop : Fin n → StripCurve) (arc : Fin m → StripCurve) :
    Prop where
  loops : ∀ i, (loop i).IsLoop
  arcs : ∀ i, (arc i).IsArc
  loops_ne : ∀ i j, i ≠ j → ∀ s t, (loop i).coord s ≠ (loop j).coord t
  loop_arc_ne : ∀ i j s, ∀ t ∈ Icc (0 : ℝ) 1, (loop i).coord s ≠ (arc j).coord t
  arcs_disjoint : ∀ i j, i ≠ j → AreDisjoint (arc i) (arc j)

lemma band_eq_of_coord_eq {c d : StripCurve} {r t : ℝ} (h : c.coord t = d.coord t) :
    c.band r t = d.band r t := by
  simp only [coord, Prod.mk.injEq] at h
  simp only [band, h]

lemma coord_eq_of_proj_eq {c d : StripCurve} {r r' s t : ℝ} (hc : c.x s ∈ Icc (0 : ℝ) 1)
    (hd : d.x t ∈ Icc (0 : ℝ) 1) (h : (c.band r s).proj = (d.band r' t).proj) :
    c.coord s = d.coord t := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨e1, e2⟩ := stripPoint_inj hc hd h1
  exact Prod.ext e1 (Prod.ext e2 h2)

lemma linearIndependent_velocity {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (w : ℝ) {r : ℝ}
    (hr : r ≠ 0) :
    LinearIndependent ℝ ![((v, w) : EuclideanSpace ℝ (Fin 2) × ℝ), (0, r)] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Prod.fst_zero, smul_eq_zero] at h1
  have ha : a = 0 := h1.resolve_right hv
  simp [ha, hr] at h2
  exact ⟨ha, h2⟩

namespace IsStripTangle

variable {n m : ℕ} {loop : Fin n → StripCurve} {arc : Fin m → StripCurve}

lemma isTangleBand (h : IsStripTangle loop arc) {r : ℝ} (hr : 0 < r) :
    IsTangleBand (fun i => (loop i).band r) (fun i => (arc i).band r) where
  loops :=
    { smooth := fun i => contMDiffOn_univ.1 <| contMDiffOn_stripFrame (h.loops i).smooth.1
        (h.loops i).smooth.2.1 (h.loops i).smooth.2.2 contDiff_const
        fun t _ => Ioo_subset_Icc_self ((h.loops i).mem t).1
      periodic := fun i t => by
        have e := (h.loops i).periodic t
        simp only [coord, Prod.mk.injEq] at e
        simp only [band, e]
      injective := fun i j s t e => by
        have e' := coord_eq_of_proj_eq (Ioo_subset_Icc_self ((h.loops i).mem s).1)
          (Ioo_subset_Icc_self ((h.loops j).mem t).1) e
        obtain rfl : i = j := by_contra fun hne => h.loops_ne i j hne s t e'
        exact ⟨rfl, (h.loops i).injective s t e'⟩
      independent := fun i t => by
        rw [show curveVelocity thickeningModel (fun u => ((loop i).band r u).proj) t = _ from
          curveVelocity_stripFrame (h.loops i).smooth.1 (h.loops i).smooth.2.1
            (h.loops i).smooth.2.2 (fun u => Ioo_subset_Icc_self ((h.loops i).mem u).1) r t]
        exact linearIndependent_velocity
          (chartJac_ne_zero _ (stripVelocity_ne_zero ((h.loops i).regular t))) _ hr.ne' }
  smooth i := contMDiffOn_stripFrame (h.arcs i).smooth.1 (h.arcs i).smooth.2.1
    (h.arcs i).smooth.2.2 contDiff_const fun _ ht => (h.arcs i).x_mem ht
  injective i j s hs t ht e := by
    have e' := coord_eq_of_proj_eq ((h.arcs i).x_mem hs) ((h.arcs j).x_mem ht) e
    obtain rfl : i = j := by_contra fun hne => (h.arcs_disjoint i j hne).coord_ne s hs t ht e'
    exact ⟨rfl, (h.arcs i).injective s hs t ht e'⟩
  disjoint i j s t ht e := h.loop_arc_ne i j s t ht
    (coord_eq_of_proj_eq (Ioo_subset_Icc_self ((h.loops i).mem s).1) ((h.arcs j).x_mem ht) e)
  loop_height i t := ((h.loops i).mem t).2
  arc_height i t ht := (h.arcs i).height t ht
  loop_interior i t := isInteriorPoint_stripPoint ((h.loops i).mem t).1 _
  arc_interior i t ht := isInteriorPoint_stripPoint ((h.arcs i).interior t ht) _
  end_boundary i b := (isBoundaryPoint_stripPoint ((h.arcs i).x_mem (endTime_mem b)) _).2
    ((h.arcs i).ends b)
  transverse i b := by
    rw [show arcVelocity (fun u => ((arc i).band r u).proj) (endTime b) = _ from
      arcVelocity_stripFrame (h.arcs i).smooth.1 (h.arcs i).smooth.2.1 (h.arcs i).smooth.2.2
        (fun _ ht => (h.arcs i).x_mem ht) r (endTime_mem b)]
    exact chartJac_stripVelocity_end ((h.arcs i).ends b) _ ((h.arcs i).transverse b)
  independent i t ht := by
    rw [show arcVelocity (fun u => ((arc i).band r u).proj) t = _ from
      arcVelocity_stripFrame (h.arcs i).smooth.1 (h.arcs i).smooth.2.1 (h.arcs i).smooth.2.2
        (fun _ ht => (h.arcs i).x_mem ht) r ht]
    exact linearIndependent_velocity
      (chartJac_ne_zero _ (stripVelocity_ne_zero ((h.arcs i).regular t ht))) _ hr.ne'
  vertical i b := ⟨r, hr, rfl⟩
  heights_ne := by
    rintro ⟨i, b⟩ ⟨j, b'⟩ hne hs
    have e := eq_of_sameBoundaryEdge_stripPoint ((h.arcs i).ends b) ((h.arcs j).ends b') hs
    show (arc i).z (endTime b) ≠ (arc j).z (endTime b')
    rcases eq_or_ne i j with rfl | hij
    · cases b <;> cases b' <;> first | exact absurd rfl hne | exact (h.arcs i).ends_ne e |
        exact ((h.arcs i).ends_ne e.symm).symm
    · exact (h.arcs_disjoint i j hij).ends_ne b b' e

/-- The tangle with vertical framing of length `r`. -/
@[simps]
def tangle (h : IsStripTangle loop arc) {r : ℝ} (hr : 0 < r) : Tangle bigon.punctured where
  numLoops := n
  numArcs := m
  loop i := (loop i).band r
  arc i := (arc i).band r
  isTangleBand := h.isTangleBand hr

/-- The stated tangle with sign `ν i` at time `0` and `μ i` at time `1` of arc `i`. -/
def stated (h : IsStripTangle loop arc) {r : ℝ} (hr : 0 < r) (ν μ : Fin m → ℤˣ) :
    StatedTangle bigon.punctured :=
  ⟨h.tangle hr, fun p => cond p.2 (μ p.1) (ν p.1)⟩

/-- A linear family of strip tangles is an isotopy. -/
theorem isIsotopic {loop' : Fin n → StripCurve} {arc' : Fin m → StripCurve}
    (h : IsStripTangle loop arc) (h' : IsStripTangle loop' arc') {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') (ν μ : Fin m → ℤˣ)
    (hmix : ∀ p ∈ Ioo (0 : ℝ) 1, IsStripTangle (fun i => StripCurve.mix p (loop i) (loop' i))
      fun i => StripCurve.mix p (arc i) (arc' i)) :
    (h.stated hr ν μ).IsIsotopic (h'.stated hr' ν μ) := by
  have hS : ∀ s, IsStripTangle (fun i => StripCurve.mix (smoothTransition s) (loop i) (loop' i))
      fun i => StripCurve.mix (smoothTransition s) (arc i) (arc' i) := fun s => by
    rcases eq_or_lt_of_le (smoothTransition.nonneg s) with e | h0
    · simpa [← e] using h
    rcases eq_or_lt_of_le (smoothTransition.le_one s) with e | h1
    · simpa [e] using h'
    exact hmix _ ⟨h0, h1⟩
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have key : ∀ f g : ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (1 - smoothTransition p.1) * f p.2 + smoothTransition p.1 * g p.2 := fun f g hf hg =>
    ((contDiff_const.sub ht).mul (hf.comp contDiff_snd)).add (ht.mul (hg.comp contDiff_snd))
  let Φ : StripCurve → StripCurve → ℝ × ℝ → FramedPoint bigon.punctured := fun c d p =>
    (StripCurve.mix (smoothTransition p.1) c d).band
      ((1 - smoothTransition p.1) * r + smoothTransition p.1 * r') p.2
  have hΦ : ∀ c d : StripCurve, c.IsSmooth → d.IsSmooth → ∀ T : Set ℝ,
      (∀ s, ∀ t ∈ T, (StripCurve.mix (smoothTransition s) c d).x t ∈ Icc (0 : ℝ) 1) →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ c d) (univ ×ˢ T) :=
    fun c d hc hd T hT => contMDiffOn_stripFrame (key _ _ hc.1 hd.1) (key _ _ hc.2.1 hd.2.1)
      (key _ _ hc.2.2 hd.2.2)
      (((contDiff_const.sub ht).mul contDiff_const).add (ht.mul contDiff_const))
      fun p hp => hT p.1 p.2 hp.2
  refine .rel _ _ ⟨Equiv.refl _, fun _ => false, ⟨Equiv.refl _, fun _ => false,
    fun i => Φ (loop i) (loop' i), fun i => Φ (arc i) (arc' i), fun i => ?_,
    fun i => hΦ _ _ (h.arcs i).smooth (h'.arcs i).smooth _ fun s t ht => ((hS s).arcs i).x_mem ht,
    fun s => (hS s).isTangleBand (r := (1 - smoothTransition s) * r + smoothTransition s * r') ?_,
    fun i t => ?_, fun i t _ => ?_, fun i t => ?_,
    fun i t _ => ?_⟩, fun i b => ?_⟩
  · refine contMDiffOn_univ.1 ?_
    simpa using hΦ _ _ (h.loops i).smooth (h'.loops i).smooth univ fun s t _ =>
      Ioo_subset_Icc_self (((hS s).loops i).mem t).1
  · rcases eq_or_lt_of_le (smoothTransition.le_one s) with e | e
    · simp [e, hr']
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hr)
        (mul_nonneg (smoothTransition.nonneg s) hr'.le)
  all_goals (simp [Φ, stated, tangle, smoothTransition.zero, smoothTransition.one] <;> rfl)

/-- Renumbering the components gives an isotopic tangle. -/
theorem isIsotopic_of_eqOn {n' m' : ℕ} {loop' : Fin n' → StripCurve} {arc' : Fin m' → StripCurve}
    (h : IsStripTangle loop arc) (h' : IsStripTangle loop' arc') {r : ℝ} (hr : 0 < r)
    (e' : Fin n ≃ Fin n') (e : Fin m ≃ Fin m') (hl : ∀ i t, (loop' (e' i)).coord t =
      (loop i).coord t)
    (ha : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (arc' (e i)).coord t = (arc i).coord t)
    (ν μ : Fin m → ℤˣ) (ν' μ' : Fin m' → ℤˣ) (hν : ∀ i, ν' (e i) = ν i)
    (hμ : ∀ i, μ' (e i) = μ i) :
    (h.stated hr ν μ).IsIsotopic (h'.stated hr ν' μ') := by
  refine .rel _ _ ⟨e, fun _ => false, ⟨e', fun _ => false,
    fun i p => (loop i).band r p.2, fun i p => (arc i).band r p.2,
    fun i => ((h.isTangleBand hr).loops.smooth i).comp contDiff_snd.contMDiff,
    fun i => ((h.isTangleBand hr).smooth i).comp contDiff_snd.contMDiff.contMDiffOn fun p
        hp => hp.2,
    fun _ => h.isTangleBand hr, fun _ _ => rfl, fun _ _ _ => rfl, fun i t => ?_,
    fun i t ht => ?_⟩, fun i b => ?_⟩
  · exact (band_eq_of_coord_eq (hl i t)).symm
  · exact (band_eq_of_coord_eq (ha i t ht)).symm
  · cases b
    exacts [hν i, hμ i]

end IsStripTangle

end Canon.Skein.Bigon

end
