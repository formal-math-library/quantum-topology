import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FamilyFraming
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# Skein classes of the embedded members of a family

When the class of a framed link only depends on its curves, a family of closed curves gives a
class for each time at which it is embedded, and this class is constant on intervals of such times.
-/

noncomputable section

open Set Filter Bundle Function Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein

open FramedLink (IsSmoothFamily)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- The curves of `L` are those of the member of `Φ` at the time `s`. -/
def IsMemberAt (Φ : Fin n → ℝ × ℝ → TangentBundle I M) (s : ℝ) (L : FramedLink I M) : Prop :=
  ∃ e : Fin L.numComponents ≃ Fin n, ∀ i t, L.curve i t = (Φ (e i) (s, t)).proj

lemma IsMemberAt.congr {Φ Ψ : Fin n → ℝ × ℝ → TangentBundle I M} {s s' : ℝ} {L : FramedLink I M}
    (hL : IsMemberAt Φ s L) (h : ∀ i t, (Ψ i (s', t)).proj = (Φ i (s, t)).proj) :
    IsMemberAt Ψ s' L :=
  let ⟨e, he⟩ := hL
  ⟨e, fun i t => (he i t).trans (h _ t).symm⟩

omit [IsManifold I ∞ M] in
/-- Whether a member is embedded at a parameter only depends on its curves. -/
lemma isEmbeddedAt_congr {Φ Ψ : Fin n → ℝ × ℝ → TangentBundle I M} {s s' : ℝ}
    (h : ∀ i t, (Ψ i (s', t)).proj = (Φ i (s, t)).proj) {i : Fin n} {t : ℝ}
    (he : IsEmbeddedAt I Φ (i, s, t)) : IsEmbeddedAt I Ψ (i, s', t) := by
  refine ⟨?_, fun j u e => he.2 j u ((h i t).symm.trans (e.trans (h j u)))⟩
  show curveVelocity I (fun u => (Ψ i (s', u)).proj) t ≠ 0
  rw [show (fun u => (Ψ i (s', u)).proj) = fun u => (Φ i (s, u)).proj from funext (h i)]
  exact he.1

/-- A link is embedded as a member. -/
lemma IsMemberAt.isEmbeddedAt {Φ : Fin n → ℝ × ℝ → TangentBundle I M} {s : ℝ}
    {L : FramedLink I M} (hL : IsMemberAt Φ s L) (i : Fin n) (t : ℝ) :
    IsEmbeddedAt I Φ (i, s, t) := by
  obtain ⟨e, he⟩ := hL
  obtain ⟨i, rfl⟩ := e.surjective i
  refine ⟨fun h => (L.isFramedLinkBand.independent i t).ne_zero 0 ?_, fun j u eq => ?_⟩
  · rw [show (fun u => (L.band i u).proj) = fun u => (Φ (e i) (s, u)).proj from funext (he i)]
    exact h
  · obtain ⟨j, rfl⟩ := e.surjective j
    obtain ⟨rfl, hk⟩ := L.isFramedLinkBand.injective i j t u
      ((he i t).trans (eq.trans (he j u).symm))
    exact ⟨rfl, hk⟩

variable [FiniteDimensional ℝ E] [T2Space M]

/-- An embedded member is the member of a framed link. -/
lemma exists_isMemberAt (hE : finrank ℝ E = 3) {Φ : Fin n → ℝ × ℝ → TangentBundle I M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hper : ∀ i s, Periodic (fun t => Φ i (s, t)) 1) {s : ℝ}
    (hemb : ∀ i t, IsEmbeddedAt I Φ (i, s, t)) : ∃ L : FramedLink I M, IsMemberAt Φ s L := by
  obtain ⟨Ψ, -, hproj, hband⟩ := exists_framed_near hE hΦ hper hemb
  exact ⟨⟨n, fun i t => Ψ i (s, t), hband.self_of_nhds⟩, Equiv.refl _, fun i t => hproj i (s, t)⟩

section Invariant

variable {α : Type*} {f : FramedLink I M → α}
  (hiso : ∀ L L' : FramedLink I M, L.IsIsotopic L' → f L = f L')
  (hfree : ∀ (L L' : FramedLink I M) (e : Fin L.numComponents ≃ Fin L'.numComponents),
    (∀ i t, L'.curve (e i) t = L.curve i t) → f L = f L')

omit [FiniteDimensional ℝ E] [T2Space M] in
include hfree in
/-- An invariant that forgets the framing takes one value on the links of one member. -/
lemma IsMemberAt.invariant_eq {Φ : Fin n → ℝ × ℝ → TangentBundle I M} {s : ℝ}
    {L L' : FramedLink I M} (h : IsMemberAt Φ s L) (h' : IsMemberAt Φ s L') : f L = f L' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine hfree L L' (e.trans e'.symm) fun i t => ?_
  simp [he, he']

include hiso hfree in
/-- An isotopy invariant that forgets the framing is the same at all times of an interval on
which a family of closed curves is embedded. -/
theorem invariant_eq_of_forall_isEmbeddedAt (hE : finrank ℝ E = 3)
    {Φ : Fin n → ℝ × ℝ → TangentBundle I M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hper : ∀ i s, Periodic (fun t => Φ i (s, t)) 1) {a b : ℝ}
    (hemb : ∀ s ∈ uIcc a b, ∀ i t, IsEmbeddedAt I Φ (i, s, t)) {L L' : FramedLink I M}
    (hL : IsMemberAt Φ a L) (hL' : IsMemberAt Φ b L') : f L = f L' := by
  choose K hK using fun s : uIcc a b => exists_isMemberAt hE hΦ hper (hemb s.1 s.2)
  have hloc : IsLocallyConstant fun s => f (K s) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
    obtain ⟨Ψ, hΨ, hproj, hband⟩ := exists_framed_near hE hΦ hper (hemb s.1 s.2)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hband
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds s.1 hδ)] with s' hs'
    let σ : ℝ → ℝ := fun r => s.1 + (s'.1 - s.1) * Real.smoothTransition r
    have hσ : ∀ r, σ r ∈ Metric.ball s.1 δ := fun r => by
      simp only [σ, Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul,
        abs_of_nonneg (Real.smoothTransition.nonneg r)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one r)).trans_lt hs'
    have hfam : IsSmoothFamily fun i (p : ℝ × ℝ) => Ψ i (σ p.1, p.2) :=
      ⟨fun i => (hΨ i).comp ((contDiff_const.add (contDiff_const.mul
        (Real.smoothTransition.contDiff.comp contDiff_fst))).prodMk contDiff_snd).contMDiff,
        fun r => hball (hσ r)⟩
    rw [(hK s').invariant_eq hfree (L' := hfam.member 1) ⟨Equiv.refl _, fun i t => ?_⟩,
      (hK s).invariant_eq hfree (L' := hfam.member 0) ⟨Equiv.refl _, fun i t => ?_⟩]
    · exact (hiso _ _ hfam.isIsotopic).symm
    · simp [IsSmoothFamily.member, FramedLink.curve, σ]
      exact hproj i _
    · simp [IsSmoothFamily.member, FramedLink.curve, σ]
      exact hproj i _
  have : PreconnectedSpace (uIcc a b) := Subtype.preconnectedSpace isPreconnected_uIcc
  rw [hL.invariant_eq hfree (hK ⟨a, left_mem_uIcc⟩), hL'.invariant_eq hfree
      (hK ⟨b, right_mem_uIcc⟩)]
  exact hloc.apply_eq_of_preconnectedSpace _ _

end Invariant

variable {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ}

variable (hfree : ∀ (L L' : FramedLink I M) (e : Fin L.numComponents ≃ Fin L'.numComponents),
  (∀ i t, L'.curve (e i) t = L.curve i t) → SkeinModule.mk o R A L = SkeinModule.mk o R A L')

omit [T2Space M] in
include hfree in
/-- When the class forgets the framing, the links of one member have the same class. -/
lemma IsMemberAt.mk_eq {Φ : Fin n → ℝ × ℝ → TangentBundle I M} {s : ℝ} {L L' : FramedLink I M}
    (h : IsMemberAt Φ s L) (h' : IsMemberAt Φ s L') :
    SkeinModule.mk o R A L = SkeinModule.mk o R A L' :=
  h.invariant_eq hfree h'

include hfree in
/-- The class is the same at all times of an interval on which the family is embedded. -/
theorem mk_eq_of_forall_isEmbeddedAt (hE : finrank ℝ E = 3)
    {Φ : Fin n → ℝ × ℝ → TangentBundle I M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i))
    (hper : ∀ i s, Periodic (fun t => Φ i (s, t)) 1) {a b : ℝ}
    (hemb : ∀ s ∈ uIcc a b, ∀ i t, IsEmbeddedAt I Φ (i, s, t)) {L L' : FramedLink I M}
    (hL : IsMemberAt Φ a L) (hL' : IsMemberAt Φ b L') :
    SkeinModule.mk o R A L = SkeinModule.mk o R A L' :=
  invariant_eq_of_forall_isEmbeddedAt (fun _ _ h => SkeinModule.mk_eq_mk_of_isIsotopic h) hfree hE
    hΦ hper hemb hL hL'

end Canon.Skein
