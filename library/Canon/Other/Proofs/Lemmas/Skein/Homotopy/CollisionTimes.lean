import Canon.Other.Proofs.Lemmas.Skein.Homotopy.RegularFamily

/-!
# The times at which a family of links meets fixed curves

Regular hits are isolated, so on a compact time interval there are finitely many of them. Hence a
framed link is isotopic, inside any neighbourhood of it, to one that avoids finitely many given
closed curves.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace FramedLink.IsSmoothFamily

variable {n : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle I M}

/-- A change of the time variable of a smooth family of framed links. -/
lemma comp_time (h : IsSmoothFamily Φ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) :
    IsSmoothFamily fun i p => Φ i (σ p.1, p.2) :=
  ⟨fun i => (h.1 i).comp ((hσ.comp contDiff_fst).prodMk contDiff_snd).contMDiff, fun s => h.2 (σ s)⟩

/-- Any two members of a smooth family of framed links are isotopic. -/
lemma isIsotopic_member (h : IsSmoothFamily Φ) (a b : ℝ) :
    (h.member a).IsIsotopic (h.member b) :=
  .rel _ _ ⟨Equiv.refl _, fun _ => false, fun i p => Φ i (a + p.1 * (b - a), p.2),
    (h.comp_time (contDiff_const.add (contDiff_id.mul contDiff_const))).1,
    (h.comp_time (contDiff_const.add (contDiff_id.mul contDiff_const))).2,
    fun i t => by simp [member], fun i t => by simp [member]; rfl⟩

lemma mem_image_member (h : IsSmoothFamily Φ) {s : ℝ} {x : M} :
    x ∈ (h.member s).image ↔ ∃ i, ∃ t ∈ Ico (0 : ℝ) 1, (Φ i (s, t)).proj = x := by
  rw [mem_image]
  refine ⟨fun ⟨i, t, e⟩ => ⟨i, Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, ?_⟩,
    fun ⟨i, t, _, e⟩ => ⟨i, t, e⟩⟩
  have := ((h.2 s).periodic i).sub_int_mul_eq (x := t) ⌊t⌋
  rw [mul_one] at this
  rw [Int.fract, this]
  exact e

end FramedLink.IsSmoothFamily

namespace Skein

open FramedLink (IsSmoothFamily)

variable {n : ℕ} {ι : Type*} {k : ι → ℝ → M} {Φ : Fin n → ℝ × ℝ → TangentBundle I M}

/-- The hits of a family with given curves at the times of `S`, one for each period. -/
def hits (Φ : Fin n → ℝ × ℝ → TangentBundle I M) (k : ι → ℝ → M) (S : Set ℝ) :
    Set (Fin n × ι × ℝ × ℝ × ℝ) :=
  {x | x.2.2.1 ∈ S ∧ x.2.2.2.1 ∈ Ico (0 : ℝ) 1 ∧ x.2.2.2.2 ∈ Ico (0 : ℝ) 1 ∧
    (Φ x.1 (x.2.2.1, x.2.2.2.1)).proj = k x.2.1 x.2.2.2.2}

/-- All hits in a compact set of times are regular. -/
def IsRegularOn (Φ : Fin n → ℝ × ℝ → TangentBundle I M) (k : ι → ℝ → M) (S : Set ℝ) : Prop :=
  ∀ i j (q : ℝ × ℝ × ℝ), q.1 ∈ S → q.2.1 ∈ Icc (0 : ℝ) 1 → q.2.2 ∈ Icc (0 : ℝ) 1 →
    IsRegularHit I (Φ i) (k j) q

omit [IsManifold I ∞ M] in
lemma IsRegularOn.mono {S T : Set ℝ} (h : IsRegularOn Φ k T) (hST : S ⊆ T) : IsRegularOn Φ k S :=
  fun i j q hq => h i j q (hST hq)

/-- A member of a family is disjoint from a curve of period one iff there is no hit at its time. -/
lemma disjoint_member_range_iff (h : IsSmoothFamily Φ) (hk : ∀ j, Periodic (k j) 1) {s : ℝ} :
    (∀ j, Disjoint (h.member s).image (range (k j))) ↔ ∀ x ∈ hits Φ k {s}, False := by
  constructor
  · rintro hd ⟨i, j, s', t, u⟩ ⟨rfl, ht, -, e⟩
    exact (hd j).le_bot ⟨h.mem_image_member.2 ⟨i, t, ht, e⟩, u, rfl⟩
  · refine fun hno j => Set.disjoint_left.2 fun x hx ⟨u, hu⟩ => ?_
    obtain ⟨i, t, ht, e⟩ := h.mem_image_member.1 hx
    refine hno (i, j, s, t, Int.fract u) ⟨rfl, ht, ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩, ?_⟩
    have := (hk j).sub_int_mul_eq (x := u) ⌊u⌋
    rw [mul_one] at this
    show _ = k j (Int.fract u)
    rw [Int.fract, this, hu, e]

variable [FiniteDimensional ℝ E] [T2Space M] [Finite ι]

/-- Regular hits in a compact set of times are finitely many. -/
lemma finite_hits (hΦ : IsSmoothFamily Φ) (hk : ∀ j, ContMDiff 𝓘(ℝ) I ∞ (k j)) {S : Set ℝ}
    (hS : IsCompact S) (hreg : IsRegularOn Φ k S) : (hits Φ k S).Finite := by
  refine Set.Finite.subset (Set.finite_iUnion fun i : Fin n => Set.finite_iUnion fun j : ι =>
    (?_ : ((fun q => (i, j, q)) '' {q : ℝ × ℝ × ℝ | q.1 ∈ S ∧ q.2.1 ∈ Icc (0 : ℝ) 1 ∧
      q.2.2 ∈ Icc (0 : ℝ) 1 ∧ (Φ i (q.1, q.2.1)).proj = k j q.2.2}).Finite))
    fun ⟨i, j, q⟩ ⟨h1, h2, h3, h4⟩ => mem_iUnion₂.2 ⟨i, j, q,
      ⟨h1, Ico_subset_Icc_self h2, Ico_subset_Icc_self h3, h4⟩, rfl⟩
  refine Set.Finite.image _ ?_
  set C := {q : ℝ × ℝ × ℝ | q.1 ∈ S ∧ q.2.1 ∈ Icc (0 : ℝ) 1 ∧ q.2.2 ∈ Icc (0 : ℝ) 1 ∧
    (Φ i (q.1, q.2.1)).proj = k j q.2.2}
  have hC : IsCompact C := by
    have e : C = (S ×ˢ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩
        {q | (Φ i (q.1, q.2.1)).proj = k j q.2.2} := by
      ext q; simp only [C, mem_inter_iff, mem_prod, mem_ofPred_eq]; tauto
    rw [e]
    refine (hS.prod (isCompact_Icc.prod isCompact_Icc)).inter_right (isClosed_eq ?_ ?_)
    · exact ((FiberBundle.continuous_proj E _).comp (hΦ.1 i).continuous).comp (by fun_prop)
    · exact (hk j).continuous.comp (by fun_prop)
  refine hC.finite (isDiscrete_iff_nhdsNE.2 fun q hq => inf_principal_eq_bot.2 ?_)
  exact (eventually_not_hit (hΦ.1 i _) (hk j _) (hreg i j q hq.1 hq.2.1 hq.2.2.1) hq.2.2.2).mono
    fun q' hne hq' => hne hq'.2.2.2

/-- Every framed link is isotopic, inside any neighbourhood of it, to a framed link avoiding
finitely many given closed curves. -/
theorem exists_isotopic_disjoint (hE : Module.finrank ℝ E = 3) (L : FramedLink I M)
    (hk : ∀ j, ContMDiff 𝓘(ℝ) I ∞ (k j)) (hper : ∀ j, Periodic (k j) 1) {V : Set M}
    (hV : IsOpen V) (hLV : L.image ⊆ V) :
    ∃ L' : FramedLink I M, L.IsIsotopic L' ∧ L'.image ⊆ V ∧
      ∀ j, Disjoint L'.image (range (k j)) := by
  obtain ⟨Ψ, hΨ, hout, hin, hreg⟩ := exists_regular_family hE hk
    (FramedLink.isSmoothFamily_const L) (η := 1 / 4) (by norm_num) (O := univ ×ˢ V)
    (isOpen_univ.prod hV) fun i p _ => ⟨trivial, hLV (L.proj_band_mem_image i p.2)⟩
  have hfin := finite_hits (S := Icc (1 / 4) (1 - 1 / 4)) hΨ hk isCompact_Icc
    fun i j q hq => hreg i j q hq
  obtain ⟨s, hs, hnot⟩ := ((Icc_infinite (show (1 / 4 : ℝ) < 1 - 1 / 4 by norm_num)).sdiff
    (hfin.image fun x => x.2.2.1)).nonempty
  have h0 : L.IsIsotopic (hΨ.member 0) :=
    FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => hout i (0, t) (by simp)
  refine ⟨hΨ.member s, .trans _ _ _ h0 (hΨ.isIsotopic_member 0 s), fun x hx => ?_,
    (disjoint_member_range_iff hΨ hper).2 fun x hx => hnot ⟨x, ⟨?_, hx.2⟩, hx.1⟩⟩
  · obtain ⟨i, t, ht, rfl⟩ := hΨ.mem_image_member.1 hx
    exact (hin i (s, t) ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, Ico_subset_Icc_self ht⟩).2
  · rw [show x.2.2.1 = s from hx.1]; exact hs

end Skein

end Canon
