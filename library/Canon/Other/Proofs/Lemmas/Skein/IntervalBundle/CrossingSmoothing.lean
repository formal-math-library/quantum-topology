import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.ResolutionWindow
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.SmoothedDisc

/-!
# The smoothings in any crossing window

Over the disc of a crossing window of a link at the resolved crossing, as soon as it contains the
core square, the A-smoothing is smoothed with sign minus one and the B-smoothing with sign one:
each of the four branches outside the core square is continued by one of the two arcs.
-/

noncomputable section

open Set Filter Function Bundle Topology Module
open scoped Manifold ContDiff

namespace Canon

namespace IsAxisPair

variable {u v : ℝ × ℝ} (h : IsAxisPair u v)
include h

/-- A point of an axis is a multiple of one of the two vectors, by its distance from the
origin. -/
lemma exists_smul {z : ℝ × ℝ} (hz : z.1 = 0 ∨ z.2 = 0) :
    ∃ t : ℝ, (z = t • u ∨ z = t • v) ∧ t ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
  obtain ⟨x, y⟩ := z
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz with e | e <;>
    simp only at e <;> subst e <;>
      solve
        | (refine ⟨x, ?_⟩; simp) | (refine ⟨y, ?_⟩; simp)
        | (refine ⟨-x, ?_⟩; simp) | (refine ⟨-y, ?_⟩; simp)

/-- Multiples of the two vectors lie on the axes, at the distance of the factor. -/
lemma smul_mem_axis (t : ℝ) :
    (((t • u).1 = 0 ∨ (t • u).2 = 0) ∧ (t • u).1 ^ 2 + (t • u).2 ^ 2 = t ^ 2) ∧
      ((t • v).1 = 0 ∨ (t • v).2 = 0) ∧ (t • v).1 ^ 2 + (t • v).2 ^ 2 = t ^ 2 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- The vectors are independent. -/
lemma eq_zero_of_smul_eq {s t : ℝ} (e : s • u = t • v) : s = 0 ∧ t = 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [Prod.ext_iff] at e <;> constructor <;> linarith [e.1, e.2]

/-- The vectors are nonzero. -/
lemma ne_zero : u ≠ 0 ∧ v ≠ 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Prod.ext_iff]

/-- The sums of the first coordinate and `ε` times the second on the two vectors differ by the
factor `ε` and do not vanish. -/
lemma level {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    v.1 + ε * v.2 = ε * (u.1 + ε * u.2) ∧ u.1 + ε * u.2 ≠ 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hε with rfl | rfl <;> norm_num

end IsAxisPair

namespace Skein

/-- The arcs of the smoothing with sign `ε`, seen from above. -/
def smoothingPlane (ε σ w : ℝ) : ℝ × ℝ :=
  ((w + σ * smoothingWidth w) / 2, -(ε * ((w - σ * smoothingWidth w) / 2)))

/-- The arcs are continuous. -/
lemma continuous_smoothingPlane (ε σ : ℝ) : Continuous (smoothingPlane ε σ) := by
  unfold smoothingPlane; fun_prop

/-- An arc leaves the core square on the first axis at one end and on the second at the other. -/
lemma smoothingPlane_ends {ε σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    smoothingPlane ε σ (σ * (3 / 4)) = (σ * (3 / 4), 0) ∧
      smoothingPlane ε σ (-(σ * (3 / 4))) = (0, ε * σ * (3 / 4)) := by
  have h1 : smoothingWidth (3 / 4) = 3 / 4 := by
    rw [smoothingWidth_of_half_le_abs (by norm_num)]; norm_num
  have h2 : smoothingWidth (-(3 / 4)) = 3 / 4 := by
    rw [smoothingWidth_of_half_le_abs (by norm_num)]; norm_num
  rcases hσ with rfl | rfl <;>
    simp only [smoothingPlane, one_mul, neg_one_mul, neg_neg, h1, h2, Prod.mk.injEq] <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

/-- Over the core square the A-smoothing consists of the two arcs. -/
lemma mem_coreSquare_smoothingModelA_iff {z : ℝ × ℝ} :
    (z ∈ coreSquare ∧ !₂[z.1, z.2, 0] ∈ smoothingModelA) ↔
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ w ∈ Icc (-(3 / 4) : ℝ) (3 / 4),
        smoothingPlane (-1) σ w = z := by
  have hkey : ∀ σ w, smoothingPlane (-1) σ w = z ↔ smoothingPoint σ w = !₂[z.1, z.2, 0] := by
    intro σ w
    simp [PiLp.ext_iff, Fin.forall_fin_succ, smoothingPlane, Prod.ext_iff]
  have hiff : (z ∈ coreSquare ∧ !₂[z.1, z.2, 0] ∈ smoothingModelA) ↔
      !₂[z.1, z.2, 0] ∈ smoothingModelA ∩ smoothingCore := by
    simp [coreSquare, smoothingCore, and_comm]
  simp only [hkey, hiff, smoothingModelA_core, mem_union, mem_image]
  constructor
  · rintro (h | h)
    exacts [⟨-1, .inr rfl, h⟩, ⟨1, .inl rfl, h⟩]
  · rintro ⟨σ, rfl | rfl, h⟩
    exacts [.inr h, .inl h]

/-- Over the core square the B-smoothing consists of the two arcs reflected. -/
lemma mem_coreSquare_smoothingModelB_iff {z : ℝ × ℝ} :
    (z ∈ coreSquare ∧ !₂[z.1, z.2, 0] ∈ smoothingModelB) ↔
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ w ∈ Icc (-(3 / 4) : ℝ) (3 / 4),
        smoothingPlane 1 σ w = z := by
  have hkey : ∀ σ w, smoothingPlane 1 σ w = z ↔ smoothingPlane (-1) σ w = (z.1, -z.2) := by
    intro σ w
    simp only [smoothingPlane, Prod.ext_iff]
    constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by linarith⟩
  simp only [hkey, ← mem_coreSquare_smoothingModelA_iff]
  refine and_congr (by simp [coreSquare]) ?_
  rw [← (flipSecond_mem_iff !₂[z.1, z.2, 0]).1]
  refine iff_of_eq (congrArg (· ∈ smoothingModelA) ?_)
  ext i; fin_cases i <;> simp [flipSecond]

end Skein

namespace FibreWindow

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {W U : FibreWindow I o p}
  {L L₁ LA LB T : FramedLink J M} {w : TurnForms o} {r : ℝ}

/-- Over a crossing window the shadow of the link is the two axes. -/
lemma IsCrossingWindow.mem_shadow_iff (hU : U.IsCrossingWindow L) {z : ℝ × ℝ} :
    U.base z ∈ p '' L.image ↔ z.1 = 0 ∨ z.2 = 0 := by
  obtain ⟨h₁, h₂, -, -, -, hUL⟩ := hU
  constructor
  · rintro ⟨y, hy, e⟩
    obtain ⟨q, hq, rfl⟩ := hUL.subset ⟨hy, z, e.symm⟩
    obtain rfl : planeProj q = z := U.planeProj_eq e
    rcases hq with hq | hq
    exacts [.inr hq.1, .inl hq.1]
  · rintro (h | h)
    · refine ⟨U.space !₂[0, z.2, h₂ z.2], (hUL.symm.subset ⟨_, .inr ⟨by simp, by simp⟩, rfl⟩).1, ?_⟩
      rw [U.proj_space]
      exact congrArg U.base (by simp [planeProj, Prod.ext_iff, h])
    · refine ⟨U.space !₂[z.1, 0, h₁ z.1], (hUL.symm.subset ⟨_, .inl ⟨by simp, by simp⟩, rfl⟩).1, ?_⟩
      rw [U.proj_space]
      exact congrArg U.base (by simp [planeProj, Prod.ext_iff, h])

/-- Over a crossing window the link crosses itself at the centre only. -/
lemma IsCrossingWindow.eq_of_mem_shadowCrossings (hU : U.IsCrossingWindow L) {x : F}
    (hx : x ∈ L.shadowCrossings p) (hxU : x ∈ range U.base) : x = U.base 0 := by
  obtain ⟨h₁, h₂, -, -, -, hUL⟩ := hU
  obtain ⟨y, hy, z, hz, hne, rfl, e⟩ := hx
  obtain ⟨a, ha, rfl⟩ := hUL.subset ⟨hy, hxU⟩
  obtain ⟨b, hb, rfl⟩ := hUL.subset ⟨hz, by rw [mem_preimage, e]; exact hxU⟩
  have hab : planeProj b = planeProj a := U.planeProj_eq (by rw [e, U.proj_space])
  simp only [planeProj, Prod.ext_iff] at hab
  rw [U.proj_space]
  refine congrArg U.base ?_
  have hsame : ¬(a 2 = b 2) := fun h2 => hne <| congrArg U.space <| by
    ext i; fin_cases i
    exacts [hab.1.symm, hab.2.symm, h2]
  rcases ha, hb with ⟨⟨ha1, ha2⟩ | ⟨ha0, ha2⟩, ⟨hb1, hb2⟩ | ⟨hb0, hb2⟩⟩
  · exact absurd (by rw [ha2, hb2, hab.1]) hsame
  · exact Prod.ext (hab.1.symm.trans hb0) ha1
  · exact Prod.ext ha0 (hab.2.symm.trans hb1)
  · exact absurd (by rw [ha2, hb2, hab.2]) hsame

/-- The two branches of a crossing window cross the rim transversally. -/
theorem IsCrossingWindow.isTransverseToRim (hU : U.IsCrossingWindow L)
    (hr : L.IsRegularShadow I p) : U.IsTransverseToRim L := by
  intro i t ht
  obtain ⟨h₁, h₂, -, -, -, hUL⟩ := hU
  have hrange := U.proj_mem_range_of_mem_tube (U.rim_subset L ht).2
  have hev : ∀ᶠ s in 𝓝 t, p (L.curve i s) ∈ range U.base :=
    ((L.continuous_curve i).continuousAt.eventually_mem
      (U.isPositiveEmbedding.1.isOpen_range.mem_nhds (U.range_space.symm.subset hrange))).mono
        fun s hs => U.range_space.subset hs
  set x := U.coord L i
  have hmem : ∀ᶠ s in 𝓝 t,
      (x s 1 = 0 ∧ x s 2 = h₁ (x s 0)) ∨ (x s 0 = 0 ∧ x s 2 = h₂ (x s 1)) := hev.mono fun s hs => by
    obtain ⟨q, hq, e⟩ := hUL.subset ⟨L.proj_band_mem_image i s, hs⟩
    rwa [show x s = q from U.isPositiveEmbedding.1.injective ((U.space_coord L hs).trans e.symm)]
  have hone : axisDistSq (x t) = 1 := by
    have := ht
    rw [← U.space_coord L hrange] at this
    exact (U.space_mem_rim_iff (this.1)).1 this
  have hd : DifferentiableAt ℝ x t := (U.contDiffAt_coord L hrange).differentiableAt (by simp)
  have hc : ∀ k, HasDerivAt (fun s => x s k) (deriv x t k) t := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  have key : ∀ k l : Fin 3, (k = 0 ∧ l = 1) ∨ (k = 1 ∧ l = 0) → (∀ᶠ s in 𝓝 t, x s l = 0) →
      deriv (fun s => axisDistSq (x s)) t ≠ 0 := by
    intro k l hkl hl
    have hdl : deriv x t l = 0 :=
      (hc l).deriv.symm.trans ((EventuallyEq.deriv_eq hl).trans (deriv_const t 0))
    have he : (fun s => axisDistSq (x s)) =ᶠ[𝓝 t] fun s => x s k ^ 2 := hl.mono fun s hs => by
      rcases hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [axisDistSq, hs]
    rw [he.deriv_eq, ((hc k).fun_pow 2).deriv]
    have hsq : x t k ^ 2 = 1 := he.self_of_nhds.symm.trans hone
    intro h0
    simp only [Nat.cast_ofNat, mul_eq_zero, pow_one, OfNat.ofNat_ne_zero, false_or,
      Nat.add_one_sub_one] at h0
    have hk0 : deriv x t k = 0 := h0.resolve_left fun e => by simp [e] at hsq
    refine hr.immersed i t ((U.shadowVelocity_eq L hev).trans ?_)
    refine (congrArg _ (((hc 0).prodMk (hc 1)).deriv.trans ?_)).trans (map_zero _)
    rcases hkl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hk0, hdl] <;> rfl
  rcases hmem.self_of_nhds with ⟨h1, -⟩ | ⟨h0, -⟩
  · have hne : x t 0 ≠ 0 := fun h => by simp [axisDistSq, h, h1] at hone
    refine key 0 1 (.inl ⟨rfl, rfl⟩) ?_
    filter_upwards [hmem, (hc 0).continuousAt.eventually_ne hne] with s hs hs'
    exact (hs.resolve_right fun h => hs' h.1).1
  · have hne : x t 1 ≠ 0 := fun h => by simp [axisDistSq, h, h0] at hone
    refine key 1 0 (.inr ⟨rfl, rfl⟩) ?_
    filter_upwards [hmem, (hc 1).continuousAt.eventually_ne hne] with s hs hs'
    exact (hs.resolve_left fun h => hs' h.1).1

variable [T2Space F] [T2Space M]

omit [T2Space F] in
/-- A component inside the disc is a whole component of the link over it. -/
lemma connectedComponentIn_subset_range (L : FramedLink J M) (i : Fin L.numComponents) :
    connectedComponentIn (L.image ∩ U.tube 1) (L.curve i 0) ⊆ range (L.curve i) := by
  set C := ⋃ k ∈ ({i}ᶜ : Set (Fin L.numComponents)), range (L.curve k)
  have hC : IsClosed C := (Set.toFinite _).isClosed_biUnion fun k _ => L.isClosed_range_curve k
  have hd : range (L.curve i) ∩ C = ∅ := eq_empty_iff_forall_notMem.2 fun y ⟨hy, hyC⟩ => by
    obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 hyC
    exact (L.disjoint_range_curve hk).notMem_of_mem_left hyk hy
  rintro y hy
  have hsub : connectedComponentIn (L.image ∩ U.tube 1) (L.curve i 0) ⊆ range (L.curve i) ∪ C :=
    fun z hz => by
      obtain ⟨k, t, rfl⟩ :=
        FramedLink.mem_image_iff.1 (connectedComponentIn_subset _ _ hz).1
      by_cases hk : k = i
      exacts [.inl (hk ▸ mem_range_self t), .inr (mem_iUnion₂.2 ⟨k, hk, mem_range_self t⟩)]
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    (L.isClosed_range_curve i) hC hsub (by rw [hd, inter_empty]) with h | h
  · exact h hy
  · by_cases h0 : L.curve i 0 ∈ L.image ∩ U.tube 1
    · exact absurd (h (mem_connectedComponentIn h0))
        fun hC' => eq_empty_iff_forall_notMem.1 hd _ ⟨mem_range_self 0, hC'⟩
    · rw [connectedComponentIn_eq_empty h0] at hy
      exact hy.elim

/-- A smoothing with given arcs is smoothed over the disc of every crossing window that contains
the core square. -/
theorem isSmoothedOver_of_smoothing {K : Set (TangentBundle J M)}
    {S : Set (EuclideanSpace ℝ (Fin 3))} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hS₀ : ∀ q ∈ S, q 2 = 0)
    (hS : ∀ {z : ℝ × ℝ}, (z ∈ coreSquare ∧ !₂[z.1, z.2, 0] ∈ S) ↔
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ w ∈ Icc (-(3 / 4) : ℝ) (3 / 4), smoothingPlane ε σ w = z)
    (hp : Continuous p) (hr : L.IsRegularShadow I p) (hU : U.IsCrossingWindow L)
    (h0 : U.base 0 = W.base 0) (hr1 : r ^ 2 < 1) (hsub : W.base '' coreSquare ⊆ U.closedDisc r)
    (hover : ∀ y ∈ L.image, p y ∈ range W.base → y ∈ W.space '' crossingModel)
    (h₁ : AgreesWith W.space K crossingModel L) (hT : AgreesWith W.space K S T)
    (heq : L.image \ p ⁻¹' (W.base '' coreSquare) = T.image \ p ⁻¹' (W.base '' coreSquare))
    (hcross : T.shadowCrossings p ⊆ L.shadowCrossings p \ {W.base 0}) :
    U.IsSmoothedOver ε T := by
  set D := W.base '' coreSquare with hDdef
  set I₀ := Icc (-(3 / 4) : ℝ) (3 / 4)
  set A := T.image ∩ U.tube 1
  obtain ⟨u, v, f, g, huv, hfc, hfm, hf0, hgc, hgm, hg0, hfg⟩ := exists_axisChange h₁ hU h0.symm
    (hsub.trans (U.closedDisc_subset_range r))
  have hUinj := U.isSurfaceWindow.2.1
  have h00 : (0 : ℝ) ∈ I₀ := by norm_num [I₀]
  have hcore : ∀ a ∈ I₀, ((a, 0) : ℝ × ℝ) ∈ coreSquare ∧ ((0, a) : ℝ × ℝ) ∈ coreSquare :=
    fun a ha => ⟨⟨abs_le.2 ha, by norm_num⟩, by norm_num, abs_le.2 ha⟩
  have hfD : ∀ a ∈ I₀, U.base (f a • u) ∈ D ∧ U.base (g a • v) ∈ D := fun a ha =>
    ⟨⟨_, (hcore a ha).1, (hfg a ha).1.symm⟩, ⟨_, (hcore a ha).2, (hfg a ha).2.symm⟩⟩
  have hsq : ∀ {t : ℝ} {z : ℝ × ℝ}, z.1 ^ 2 + z.2 ^ 2 = t ^ 2 → U.base z ∈ D → t ^ 2 ≤ r ^ 2 := by
    intro t z e hz
    obtain ⟨z', hz', e'⟩ := hsub hz
    rw [← e, ← hUinj e']
    exact hz'
  have hax : ∀ x ∈ D, x ∈ p '' L.image →
      ∃ a ∈ I₀, x = U.base (f a • u) ∨ x = U.base (g a • v) := by
    rintro _ ⟨z, hz, rfl⟩ ⟨y, hy, e⟩
    obtain ⟨q, hq, rfl⟩ := hover y hy (e ▸ mem_range_self z)
    obtain rfl := W.planeProj_eq e
    rcases hq with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨q 0, abs_le.1 hz.1, .inl
        ((congrArg W.base (Prod.ext rfl h1 : planeProj q = (q 0, 0))).trans
          (hfg _ (abs_le.1 hz.1)).1.symm)⟩
    · exact ⟨q 1, abs_le.1 hz.2, .inr
        ((congrArg W.base (Prod.ext h1 rfl : planeProj q = (0, q 1))).trans
          (hfg _ (abs_le.1 hz.2)).2.symm)⟩
  have hKu : ∀ t, U.base (t • u) ∈ D → ∃ a ∈ I₀, t = f a := fun t ht => by
    obtain ⟨a, ha, e | e⟩ := hax _ ht (hU.mem_shadow_iff.2 (huv.smul_mem_axis t).1.1)
    · exact ⟨a, ha, smul_left_injective ℝ huv.ne_zero.1 (hUinj e)⟩
    · exact ⟨0, h00, (huv.eq_zero_of_smul_eq (hUinj e)).1.trans hf0.symm⟩
  have hKv : ∀ t, U.base (t • v) ∈ D → ∃ a ∈ I₀, t = g a := fun t ht => by
    obtain ⟨a, ha, e | e⟩ := hax _ ht (hU.mem_shadow_iff.2 (huv.smul_mem_axis t).2.1)
    · exact ⟨0, h00, (huv.eq_zero_of_smul_eq (hUinj e).symm).2.trans hg0.symm⟩
    · exact ⟨a, ha, smul_left_injective ℝ huv.ne_zero.2 (hUinj e)⟩
  -- the arcs
  have harc : ∀ σ, (σ = 1 ∨ σ = -1) → ∀ s ∈ I₀, W.base (smoothingPlane ε σ s) ∈ p '' A := by
    intro σ hσ s hs
    obtain ⟨hz, hzS⟩ := hS.2 ⟨σ, hσ, s, hs, rfl⟩
    set z := smoothingPlane ε σ s
    have hpr : p (W.space !₂[z.1, z.2, 0]) = W.base z := by
      rw [W.proj_space]; simp [planeProj]
    refine ⟨W.space !₂[z.1, z.2, 0], ⟨?_, ?_⟩, hpr⟩
    · rw [image_of_agreesWith hT]
      exact .inr ⟨_, ⟨hzS, fun i => by
        fin_cases i
        exacts [lt_of_le_of_lt (by simpa using hz.1) (by norm_num : (3 / 4 : ℝ) < 1),
          lt_of_le_of_lt (by simpa using hz.2) (by norm_num : (3 / 4 : ℝ) < 1), by simp]⟩, rfl⟩
    · rw [tube_eq_preimage, mem_preimage, hpr]
      exact U.closedDisc_mono (by nlinarith) (hsub ⟨z, hz, rfl⟩)
  -- the branches outside the core square
  have hτ : ∀ {τ : ℝ}, τ = 1 ∨ τ = -1 → τ * (3 / 4) ∈ I₀ := by
    rintro τ (rfl | rfl) <;> norm_num [I₀]
  have hseg : ∀ (e : ℝ × ℝ) (φ : ℝ → ℝ), StrictMonoOn φ I₀ →
      (∀ t : ℝ, ((t • e).1 = 0 ∨ (t • e).2 = 0) ∧ (t • e).1 ^ 2 + (t • e).2 ^ 2 = t ^ 2) →
      (∀ a ∈ I₀, U.base (φ a • e) ∈ D) → (∀ t, U.base (t • e) ∈ D → ∃ a ∈ I₀, t = φ a) →
      ∀ τ : ℝ, (τ = 1 ∨ τ = -1) → U.base (φ (τ * (3 / 4)) • e) ∈ p '' A →
      ∀ t ∈ uIcc (φ (τ * (3 / 4))) τ, U.base (t • e) ∈ p '' A := by
    intro e φ hm haxis hφD hK τ hτ' hend t ht
    rcases eq_or_ne t (φ (τ * (3 / 4))) with rfl | hne
    · exact hend
    obtain ⟨hb₁, hb₂⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1
      ((hsq (haxis _).2 (hφD _ (hτ hτ'))).trans_lt hr1))
    have hnD : U.base (t • e) ∉ D := fun hD => by
      obtain ⟨a, ha, rfl⟩ := hK t hD
      rcases hτ' with rfl | rfl
      · rw [uIcc_of_le hb₂.le] at ht
        exact hne (le_antisymm (hm.monotoneOn ha (hτ (.inl rfl)) (by linarith [ha.2])) ht.1)
      · rw [uIcc_of_ge hb₁.le] at ht
        exact hne (le_antisymm ht.2 (hm.monotoneOn (hτ (.inr rfl)) ha (by linarith [ha.1])))
    obtain ⟨y, hy, e'⟩ := hU.mem_shadow_iff.2 (haxis t).1
    refine ⟨y, ⟨(heq.subset ⟨hy, ?_⟩).1, ?_⟩, e'⟩
    · rw [mem_preimage, e']; exact hnD
    rw [tube_eq_preimage, mem_preimage, e']
    refine ⟨t • e, ?_, rfl⟩
    show _ ≤ (1 : ℝ) ^ 2
    rw [(haxis t).2]
    have : |t| ≤ 1 := abs_le.2 <| by
      rcases hτ' with rfl | rfl
      · rw [uIcc_of_le hb₂.le] at ht; exact ⟨by linarith [ht.1], ht.2⟩
      · rw [uIcc_of_ge hb₁.le] at ht; exact ⟨ht.1, by linarith [ht.2]⟩
    nlinarith [sq_abs t, abs_nonneg t]
  -- the connected pieces of the shadow
  set C : ℝ → Set F := fun σ => (fun t => U.base (t • u)) '' uIcc (f (σ * (3 / 4))) σ ∪
    (W.base ∘ smoothingPlane ε σ) '' I₀ ∪
    (fun t => U.base (t • v)) '' uIcc (g (ε * σ * (3 / 4))) (ε * σ) with hCdef
  have hεσ : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → ε * σ = 1 ∨ ε * σ = -1 := by
    rintro σ (rfl | rfl) <;> rcases hε with rfl | rfl <;> norm_num
  have hneg : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → -(σ * (3 / 4)) ∈ I₀ := by
    rintro σ (rfl | rfl) <;> norm_num [I₀]
  have hmeet : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 →
      U.base (f (σ * (3 / 4)) • u) = W.base (smoothingPlane ε σ (σ * (3 / 4))) ∧
      U.base (g (ε * σ * (3 / 4)) • v) = W.base (smoothingPlane ε σ (-(σ * (3 / 4)))) :=
    fun hσ => by
    rw [(smoothingPlane_ends hσ).1, (smoothingPlane_ends hσ).2]
    exact ⟨(hfg _ (hτ hσ)).1, (hfg _ (hτ (hεσ hσ))).2⟩
  have hCsub : ∀ σ, (σ = 1 ∨ σ = -1) → C σ ⊆ p '' A := by
    intro σ hσ
    refine union_subset (union_subset ?_ ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩
      refine hseg u f hfm (fun t => (huv.smul_mem_axis t).1) (fun a ha => (hfD a ha).1) hKu σ hσ
        ?_ t ht
      rw [(hmeet hσ).1]; exact harc σ hσ _ (hτ hσ)
    · rintro _ ⟨s, hs, rfl⟩
      exact harc σ hσ s hs
    · rintro _ ⟨t, ht, rfl⟩
      refine hseg v g hgm (fun t => (huv.smul_mem_axis t).2) (fun a ha => (hfD a ha).2) hKv _
        (hεσ hσ) ?_ t ht
      rw [(hmeet hσ).2]; exact harc σ hσ _ (hneg hσ)
  have hconn : ∀ σ, (σ = 1 ∨ σ = -1) → IsPreconnected (C σ) := by
    intro σ hσ
    have hline : ∀ e : ℝ × ℝ, Continuous fun t : ℝ => U.base (t • e) := fun e =>
      U.isSurfaceWindow.1.continuous.comp (continuous_id.smul continuous_const)
    refine ((isPreconnected_uIcc.image _ (hline u).continuousOn).union' ?_
      (isPreconnected_Icc.image _ (W.isSurfaceWindow.1.continuous.comp
        (continuous_smoothingPlane ε σ)).continuousOn)).union' ?_
      (isPreconnected_uIcc.image _ (hline v).continuousOn)
    · exact ⟨_, ⟨_, left_mem_uIcc, rfl⟩, _, hτ hσ, (hmeet hσ).1.symm⟩
    · exact ⟨_, .inr ⟨_, hneg hσ, (hmeet hσ).2.symm⟩, _, left_mem_uIcc, rfl⟩
  have hjoin : ∀ σ, (σ = 1 ∨ σ = -1) → ∀ y ∈ A, ∀ z ∈ A, p y ∈ C σ → p z ∈ C σ →
      U.IsSimpleOverDisc T → U.IsJoined T y z := fun σ hσ y hy z hz hyC hzC hs =>
    isJoined_of_isPreconnected hp hs hy hz (hconn σ hσ) (hCsub σ hσ) hyC hzC
  -- every point over the disc lies in one of them
  have hout : ∀ (e : ℝ × ℝ) (φ : ℝ → ℝ), ContinuousOn φ I₀ → (∀ a ∈ I₀, U.base (φ a • e) ∈ D) →
      ∀ t : ℝ, t ^ 2 ≤ 1 → U.base (t • e) ∉ D →
      ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ t ∈ uIcc (φ (τ * (3 / 4))) τ := by
    intro e φ hc hφD t ht hnD
    obtain ⟨ht1, ht2⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one t).1 ht)
    rcases lt_or_ge t (φ (-1 * (3 / 4))) with h | h
    · exact ⟨-1, .inr rfl, mem_uIcc.2 (.inr ⟨ht1, h.le⟩)⟩
    rcases le_or_gt t (φ (1 * (3 / 4))) with h' | h'
    · obtain ⟨a, ha, rfl⟩ := intermediate_value_Icc (by norm_num) hc
        (show t ∈ Icc (φ (-(3 / 4))) (φ (3 / 4)) by
          rw [neg_one_mul] at h; rw [one_mul] at h'; exact ⟨h, h'⟩)
      exact absurd (hφD a ha) hnD
    · exact ⟨1, .inl rfl, mem_uIcc.2 (.inl ⟨h'.le, ht2⟩)⟩
  have hcover : ∀ y ∈ A, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ p y ∈ C σ := by
    intro y hy
    by_cases hyD : p y ∈ D
    · obtain ⟨z, hz, e⟩ := hyD
      have hyi := hy.1
      rw [image_of_agreesWith hT] at hyi
      rcases hyi with hyK | ⟨q, ⟨hqS, -⟩, rfl⟩
      · have hyL : y ∈ L.image := by rw [image_of_agreesWith h₁]; exact .inl hyK
        obtain ⟨q, hq, rfl⟩ := hover y hyL ⟨z, e⟩
        obtain rfl := W.planeProj_eq e.symm
        exact absurd (mem_image_of_mem _ (mem_modelBox_of_mem_crossingModel hq
          (lt_of_le_of_lt hz.1 (by norm_num)) (lt_of_le_of_lt hz.2 (by norm_num))))
          (hT.1.notMem_of_mem_left hyK)
      · obtain rfl := W.planeProj_eq e.symm
        have hq : !₂[(planeProj q).1, (planeProj q).2, 0] = q := by
          ext i; fin_cases i <;> simp [planeProj, hS₀ q hqS]
        obtain ⟨σ, hσ, s, hs, es⟩ := hS.1 ⟨hz, hq.symm ▸ hqS⟩
        exact ⟨σ, hσ, .inl (.inr ⟨s, hs, by rw [comp_apply, es, W.proj_space]⟩)⟩
    · have hyL := (heq.symm.subset ⟨hy.1, hyD⟩).1
      obtain ⟨z, hz, e⟩ := (U.tube_eq_preimage 1).subset hy.2
      obtain ⟨t, hzt, ht⟩ := huv.exists_smul (hU.mem_shadow_iff.1 ⟨y, hyL, e.symm⟩)
      have ht1 : t ^ 2 ≤ 1 := ht ▸ (by simpa using hz)
      rw [← e] at hyD ⊢
      rcases hzt with rfl | rfl
      · obtain ⟨τ, hτ', htτ⟩ := hout u f hfc (fun a ha => (hfD a ha).1) t ht1 hyD
        exact ⟨τ, hτ', .inl (.inl ⟨t, htτ, rfl⟩)⟩
      · obtain ⟨τ, hτ', htτ⟩ := hout v g hgc (fun a ha => (hfD a ha).2) t ht1 hyD
        refine ⟨ε * τ, hεσ hτ', .inr ⟨t, ?_, rfl⟩⟩
        rwa [← mul_assoc, show ε * ε = 1 by rcases hε with rfl | rfl <;> norm_num, one_mul]
  have hsimple : U.IsSimpleOverDisc T := fun y hy z hz e => by
    by_contra hne
    obtain ⟨hxL, hx0⟩ := hcross ⟨y, hy.1, z, hz.1, hne, rfl, e.symm⟩
    exact hx0 ((hU.eq_of_mem_shadowCrossings hxL (U.proj_mem_range_of_mem_tube hy.2)).trans h0)
  have hD' : L.image \ p ⁻¹' U.closedDisc r = T.image \ p ⁻¹' U.closedDisc r := by
    ext y
    constructor <;> rintro ⟨hy, hyr⟩
    exacts [⟨(heq.subset ⟨hy, fun h => hyr (hsub h)⟩).1, hyr⟩,
      ⟨(heq.symm.subset ⟨hy, fun h => hyr (hsub h)⟩).1, hyr⟩]
  have hrimD : ∀ y ∈ U.rim T, p y ∉ U.closedDisc r := by
    rintro y ⟨-, q, hq, rfl⟩ ⟨z, hz, e⟩
    rw [← U.planeProj_eq e.symm] at hz
    exact absurd (le_of_eq_of_le (Eq.symm hq) hz) (not_le.2 hr1)
  have htrans : U.IsTransverseToRim T := (hU.isTransverseToRim hr).congr hp hD'
    (U.isCompact_closedDisc r).isClosed hrimD
  -- the ends of the pieces on the rim
  set c := u.1 + ε * u.2
  obtain ⟨hv, hc0⟩ := huv.level hε
  have hunit : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → σ ^ 2 = 1 := by rintro σ (rfl | rfl) <;> norm_num
  have hends : ∀ σ, (σ = 1 ∨ σ = -1) → ∀ z ∈ ({σ • u, (ε * σ) • v} : Set (ℝ × ℝ)),
      U.base z ∈ C σ ∧ z.1 + ε * z.2 = σ * c ∧ z.1 ^ 2 + z.2 ^ 2 = 1 := by
    rintro σ hσ z (rfl | rfl)
    · refine ⟨.inl (.inl ⟨σ, right_mem_uIcc, rfl⟩), by simp [c]; ring, ?_⟩
      rw [(huv.smul_mem_axis σ).1.2, hunit hσ]
    · refine ⟨.inr ⟨ε * σ, right_mem_uIcc, rfl⟩, ?_, ?_⟩
      · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        linear_combination ε * σ * hv + σ * c * hunit hε
      · rw [(huv.smul_mem_axis _).2.2, hunit (hεσ hσ)]
  have hrim : ∀ σ, (σ = 1 ∨ σ = -1) → ∀ z ∈ ({σ • u, (ε * σ) • v} : Set (ℝ × ℝ)),
      ∃ y ∈ U.rim T, p y = U.base z := by
    intro σ hσ z hz
    obtain ⟨hzC, -, hz1⟩ := hends σ hσ z hz
    obtain ⟨y, ⟨hy, q, -, rfl⟩, e⟩ := hCsub σ hσ hzC
    refine ⟨_, ⟨hy, q, ?_, rfl⟩, e⟩
    obtain rfl := U.planeProj_eq e
    exact hz1
  have hclass : ∀ y ∈ U.rim T, ∀ a, p y = U.base a → ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      a ∈ ({σ • u, (ε * σ) • v} : Set (ℝ × ℝ)) := by
    intro y hy a ha
    have hyD : p y ∉ D := fun h => hrimD y hy (hsub h)
    have hyL := (heq.symm.subset ⟨hy.1, hyD⟩).1
    obtain ⟨t, hat, ht⟩ := huv.exists_smul (hU.mem_shadow_iff.1 ⟨y, hyL, ha⟩)
    obtain ⟨-, q, hq, rfl⟩ := hy
    obtain rfl := U.planeProj_eq ha
    have ht' : t = 1 ∨ t = -1 := sq_eq_one_iff.1 (ht.trans hq)
    rcases hat with e | e
    · exact ⟨t, ht', .inl e⟩
    · refine ⟨ε * t, hεσ ht', .inr ?_⟩
      rw [e, ← mul_assoc, show ε * ε = 1 by rcases hε with rfl | rfl <;> norm_num, one_mul]
      rfl
  refine ⟨hsimple, htrans, ?_, fun y hy z hz a b ha hb => ?_⟩
  · rw [discCircles, ncard_eq_zero, eq_empty_iff_forall_notMem]
    intro i (hi : range (T.curve i) ⊆ U.openTube 1)
    have hy : T.curve i 0 ∈ A :=
      ⟨T.proj_band_mem_image i 0, U.openTube_subset_tube 1 (hi (mem_range_self 0))⟩
    obtain ⟨σ, hσ, hyC⟩ := hcover _ hy
    obtain ⟨z, hz, e⟩ := hrim σ hσ (σ • u) (.inl rfl)
    have hzC : p z ∈ C σ := e ▸ (hends σ hσ _ (.inl rfl)).1
    have := hjoin σ hσ _ hy z (U.rim_subset T hz) hyC hzC hsimple
    exact ((U.rim_eq T).subset hz).2 (hi (connectedComponentIn_subset_range T i this))
  · obtain ⟨σ, hσ, hσa⟩ := hclass y hy a ha
    obtain ⟨τ, hτ', hτb⟩ := hclass z hz b hb
    obtain ⟨hyC, hya, -⟩ := hends σ hσ a hσa
    obtain ⟨hzC, hzb, -⟩ := hends τ hτ' b hτb
    rw [← ha] at hyC
    rw [← hb] at hzC
    refine ⟨fun hj => ?_, fun hab => ?_⟩
    · obtain ⟨a', ha', hne⟩ : ∃ a' ∈ ({σ • u, (ε * σ) • v} : Set (ℝ × ℝ)), a' ≠ a := by
        rcases hσa with rfl | rfl
        · exact ⟨_, .inr rfl, fun e => by
            obtain ⟨h, -⟩ := huv.eq_zero_of_smul_eq e.symm
            rcases hσ with rfl | rfl <;> norm_num at h⟩
        · exact ⟨_, .inl rfl, fun e => by
            obtain ⟨h, -⟩ := huv.eq_zero_of_smul_eq e
            rcases hσ with rfl | rfl <;> norm_num at h⟩
      obtain ⟨y', hy', ey'⟩ := hrim σ hσ a' ha'
      obtain ⟨hy'C, hy'a, -⟩ := hends σ hσ a' ha'
      rw [← ey'] at hy'C
      have hjy : U.IsJoined T y y' :=
        hjoin σ hσ y (U.rim_subset T hy) y' (U.rim_subset T hy') hyC hy'C hsimple
      obtain ⟨y'', -, -, hcomp⟩ := U.exists_partner hp htrans hy
      have hyy : y' ≠ y := fun e => hne (hUinj (by rw [← ey', ← ha, e]))
      have e1 : y' = y'' := (hcomp.subset ⟨hjy, hy'⟩).resolve_left hyy
      rcases hcomp.subset ⟨hj, hz⟩ with e | e
      · rw [hUinj (hb.symm.trans (e ▸ ha) : U.base b = U.base a)]
      · rw [hUinj (hb.symm.trans (by rw [e, ← e1]; exact ey') : U.base b = U.base a'), hya, hy'a]
    · have hστ : σ = τ := mul_right_cancel₀ hc0 (hya.symm.trans (hab.trans hzb))
      exact hjoin σ hσ y (U.rim_subset T hy) z (U.rim_subset T hz) hyC (hστ ▸ hzC) hsimple

/-- Over every crossing window at the centre whose disc contains the core square the smoothings
are smoothed with signs minus one and one. -/
theorem IsResolution.isSmoothedOver [FiniteDimensional ℝ E] [IsManifold I ∞ F]
    (h : W.IsResolution w L LA LB) (hp : ContMDiff J I ∞ p) (hr : L.IsRegularShadow I p)
    (hU : U.IsCrossingWindow L) (h0 : U.base 0 = W.base 0) (hr1 : r ^ 2 < 1)
    (hsub : W.base '' coreSquare ⊆ U.closedDisc r) :
    U.IsSmoothedOver (-1) LA ∧ U.IsSmoothedOver 1 LB := by
  obtain ⟨hA', hB'⟩ := h.image_diff_eq
  obtain ⟨⟨-, cA⟩, -, cB⟩ := h.isRegularShadow hp hr
  obtain ⟨K, L₁, himg, -, h₁, hA, hB⟩ := h.agrees
  have hc₁ : L₁.shadowCrossings p = L.shadowCrossings p := by
    simp only [FramedLink.shadowCrossings, himg]
  have hU₁ : U.IsCrossingWindow L₁ := by
    obtain ⟨a, b, ha, hb, hlt, e⟩ := hU
    exact ⟨a, b, ha, hb, hlt, by rw [himg]; exact e⟩
  have hover : ∀ y ∈ L₁.image, p y ∈ range W.base → y ∈ W.space '' crossingModel :=
    himg ▸ h.over
  rw [← himg] at hA' hB'
  have hr₁ := hr.of_image_eq hp himg
  exact ⟨isSmoothedOver_of_smoothing (.inr rfl) (fun q hq => hq.2)
      mem_coreSquare_smoothingModelA_iff hp.continuous hr₁ hU₁ h0 hr1 hsub hover h₁ hA hA'
      (by rw [hc₁, cA]),
    isSmoothedOver_of_smoothing (.inl rfl) (fun q hq => hq.2)
      mem_coreSquare_smoothingModelB_iff hp.continuous hr₁ hU₁ h0 hr1 hsub hover h₁ hB hB'
      (by rw [hc₁, cB])⟩

end FibreWindow

end Canon

end
