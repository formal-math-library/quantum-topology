/-
Tests of collars at infinity.
-/
import Canon.Published3.Topology.CollarAtInfinity
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Collars at infinity, tested

* A space has a collar at infinity on `L` exactly when `L` is compact and the half-open cylinder on
  `L` is a closed part of the space with a compact complement and with `L` as boundary.
* The sphere is the base of a collar at infinity of a Euclidean space.
* The identity of a cylinder is no collar at infinity, since the cylinder has two ends. Neither is
  the line in the circle, as its tails are not closed.
* A space with a collar on a space that is not empty is not compact; with an empty one it is.
-/

namespace Published3.CollarAtInfinitySanity

open Set Metric Topology

variable {L M : Type*} [TopologicalSpace L] [TopologicalSpace M] {e : L × ℝ → M}

/-! ### Properties -/

omit [TopologicalSpace L] [TopologicalSpace M] in
/-- The compact part and the half-open cylinder cover the space. -/
theorem union_eq_univ (t : ℝ) : e '' {p | t ≤ p.2} ∪ (e '' {p | t < p.2})ᶜ = univ := by
  have h : {p : L × ℝ | t < p.2} ⊆ {p | t ≤ p.2} :=
    fun p hp => show t ≤ p.2 from le_of_lt hp
  exact eq_univ_of_forall fun x => (em (x ∈ e '' {p | t < p.2})).imp (fun hx => image_mono h hx) id

/-- The compact part and the half-open cylinder meet in `L × {t}`. -/
theorem inter_eq (h : IsCollarAtInfinity e) (t : ℝ) :
    e '' {p | t ≤ p.2} ∩ (e '' {p | t < p.2})ᶜ = range fun x => e (x, t) := by
  ext x
  constructor
  · rintro ⟨⟨⟨l, s⟩, hs, rfl⟩, h'⟩
    obtain rfl : t = s := le_antisymm hs (not_lt.1 fun hlt => h' ⟨_, hlt, rfl⟩)
    exact ⟨l, rfl⟩
  · rintro ⟨l, rfl⟩
    refine ⟨⟨_, le_refl t, rfl⟩, ?_⟩
    rintro ⟨p, hp, hpe⟩
    rw [h.isOpenEmbedding.injective hpe] at hp
    exact lt_irrefl t hp

/-- The space `L` is compact. -/
theorem compactSpace (h : IsCollarAtInfinity e) : CompactSpace L := by
  have h1 : IsCompact (range fun x : L => e (x, 0)) := by
    rw [← inter_eq h 0]
    exact (h.isCompact_compl_tail 0).inter_left (h.isClosed_tail 0)
  have h2 : IsEmbedding fun x : L => e (x, 0) :=
    h.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  exact isCompact_univ_iff.1 (h2.isCompact_iff.2 (by rwa [image_univ]))

/-- A compact space has no collar at infinity on a space with a point. -/
theorem isEmpty_of_compactSpace [CompactSpace M] (h : IsCollarAtInfinity e) : IsEmpty L := by
  by_contra hL
  obtain ⟨l⟩ := not_isEmpty_iff.1 hL
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n : ℕ => e '' {p | (n : ℝ) ≤ p.2})
    (fun n => image_mono fun p hp => show (n : ℝ) ≤ p.2 from
      le_trans (by push_cast; linarith) (show ((n + 1 : ℕ) : ℝ) ≤ p.2 from hp))
    (fun n => ⟨e (l, n), (l, n), le_refl (n : ℝ), rfl⟩) (h.isClosed_tail _).isCompact
    fun n => h.isClosed_tail _
  obtain ⟨⟨l', s⟩, -, rfl⟩ := mem_iInter.1 hx 0
  obtain ⟨n, hn⟩ := exists_nat_gt s
  obtain ⟨p, hp, hpe⟩ := mem_iInter.1 hx n
  rw [h.isOpenEmbedding.injective hpe] at hp
  exact absurd (show (n : ℝ) ≤ s from hp) hn.not_ge

/-- A map from the empty space is a collar at infinity exactly if the space is compact. -/
theorem isCollarAtInfinity_iff_of_isEmpty [IsEmpty L] : IsCollarAtInfinity e ↔ CompactSpace M := by
  constructor
  · intro h
    have h0 := h.isCompact_compl_tail 0
    rwa [eq_empty_of_isEmpty {p : L × ℝ | 0 < p.2}, image_empty, compl_empty,
      isCompact_univ_iff] at h0
  · intro h
    refine ⟨.of_continuous_injective_isOpenMap (by fun_prop) (Function.injective_of_subsingleton e)
      fun U _ => ?_, fun t => ?_, fun t => ?_⟩
    · rw [eq_empty_of_isEmpty U, image_empty]
      exact isOpen_empty
    · rw [eq_empty_of_isEmpty {p : L × ℝ | t ≤ p.2}, image_empty]
      exact isClosed_empty
    · rw [eq_empty_of_isEmpty {p : L × ℝ | t < p.2}, image_empty, compl_empty]
      exact isCompact_univ

/-- The half-open form of the notion. The space `M` has a collar at infinity on `L` exactly when `L`
is compact and the cylinder `L × [0, ∞)` is embedded as a closed part of `M`, in which the open
cylinder `L × (0, ∞)` is open with a compact complement. -/
theorem exists_isCollarAtInfinity_iff : (∃ e : L × ℝ → M, IsCollarAtInfinity e) ↔ CompactSpace L ∧
    ∃ h : L × Ici (0 : ℝ) → M, IsClosedEmbedding h ∧ IsOpen (h '' {p | 0 < (p.2 : ℝ)}) ∧
      IsCompact (h '' {p | 0 < (p.2 : ℝ)})ᶜ := by
  constructor
  · rintro ⟨e, he⟩
    let i : L × Ici (0 : ℝ) → L × ℝ := Prod.map id Subtype.val
    have hi : IsEmbedding i := IsEmbedding.id.prodMap .subtypeVal
    have h1 : (e ∘ i) '' {p | 0 < (p.2 : ℝ)} = e '' {p | 0 < p.2} := by
      rw [image_comp]
      congr 1
      ext p
      exact ⟨fun ⟨q, hq, hp⟩ => hp ▸ hq,
        fun hp => ⟨(p.1, ⟨p.2, show 0 ≤ p.2 from le_of_lt hp⟩), hp, rfl⟩⟩
    refine ⟨compactSpace he, e ∘ i, ⟨he.isOpenEmbedding.isEmbedding.comp hi, ?_⟩, ?_, ?_⟩
    · rw [range_comp]
      convert he.isClosed_tail 0
      ext p
      exact ⟨fun ⟨q, hp⟩ => hp ▸ q.2.2, fun hp => ⟨(p.1, ⟨p.2, hp⟩), rfl⟩⟩
    · exact h1 ▸ he.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const continuous_snd)
    · exact h1 ▸ he.isCompact_compl_tail 0
  · rintro ⟨hL, h, hh, ho, hc⟩
    let i : L × ℝ → L × Ici (0 : ℝ) :=
      Prod.map id (codRestrict Real.exp _ fun t => (Real.exp_pos t).le)
    have hi : IsEmbedding i :=
      IsEmbedding.id.prodMap (Real.isOpenEmbedding_exp.isEmbedding.codRestrict _ _)
    have key : ∀ S : Set ℝ, (h ∘ i) '' {p | Real.exp p.2 ∈ S} =
        h '' {p | (p.2 : ℝ) ∈ S ∩ Ioi 0} := by
      intro S
      rw [image_comp]
      congr 1
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨hq, Real.exp_pos _⟩
      · rintro ⟨hp, h0⟩
        have h1 : Real.exp (Real.log p.2) = p.2 := Real.exp_log h0
        exact ⟨(p.1, Real.log p.2), by rwa [mem_ofPred_eq, h1], Prod.ext rfl (Subtype.ext h1)⟩
    have he : IsOpenEmbedding (h ∘ i) := by
      refine ⟨hh.isEmbedding.comp hi, ?_⟩
      have h1 := key univ
      rw [univ_inter] at h1
      rw [← image_univ]
      exact h1 ▸ ho
    refine ⟨h ∘ i, he, fun t => ?_, fun t => ?_⟩
    · have h1 : {p : L × ℝ | t ≤ p.2} = {p | Real.exp p.2 ∈ Ici (Real.exp t)} := by ext; simp
      rw [h1, key]
      have h2 : {p : L × Ici (0 : ℝ) | (p.2 : ℝ) ∈ Ici (Real.exp t) ∩ Ioi 0} =
          {p | Real.exp t ≤ p.2} := by
        ext p
        exact ⟨fun hp => hp.1, fun hp => ⟨hp, (Real.exp_pos t).trans_le hp⟩⟩
      rw [h2]
      exact hh.isClosedMap _ (isClosed_le continuous_const (by fun_prop))
    · have h1 : IsCompact (h '' univ ×ˢ (Subtype.val ⁻¹' Icc 0 (Real.exp t))) :=
        (isCompact_univ.prod (isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage
          isCompact_Icc)).image hh.continuous
      refine (hc.union h1).of_isClosed_subset
        (he.isOpenMap _ (isOpen_lt continuous_const continuous_snd)).isClosed_compl fun x hx => ?_
      by_cases h0 : x ∈ h '' {p | 0 < (p.2 : ℝ)}
      · obtain ⟨p, hp, rfl⟩ := h0
        refine Or.inr ⟨p, ⟨trivial, p.2.2, not_lt.1 fun hlt => hx ?_⟩, rfl⟩
        have h2 : {p : L × ℝ | t < p.2} = {p | Real.exp p.2 ∈ Ioi (Real.exp t)} := by ext; simp
        rw [h2, key]
        exact ⟨p, ⟨hlt, hp⟩, rfl⟩
      · exact Or.inl h0

/-- The parameter of the cylinder can be shifted. -/
theorem shift (h : IsCollarAtInfinity e) (a : ℝ) :
    IsCollarAtInfinity fun p : L × ℝ => e (p.1, p.2 + a) := by
  let f : L × ℝ ≃ₜ L × ℝ := (Homeomorph.refl L).prodCongr (Homeomorph.addRight a)
  have key : ∀ S : Set ℝ, (fun p : L × ℝ => e (p.1, p.2 + a)) '' {p | p.2 + a ∈ S} =
      e '' {p | p.2 ∈ S} := by
    intro S
    have : {p : L × ℝ | p.2 + a ∈ S} = f ⁻¹' {p | p.2 ∈ S} := rfl
    rw [this, show (fun p : L × ℝ => e (p.1, p.2 + a)) = e ∘ f from rfl, image_comp,
      image_preimage_eq _ f.surjective]
  refine ⟨h.isOpenEmbedding.comp f.isOpenEmbedding, fun t => ?_, fun t => ?_⟩
  · have h1 : {p : L × ℝ | t ≤ p.2} = {p | p.2 + a ∈ Ici (t + a)} := by ext; simp
    rw [h1, key]
    exact h.isClosed_tail (t + a)
  · have h1 : {p : L × ℝ | t < p.2} = {p | p.2 + a ∈ Ioi (t + a)} := by ext; simp
    rw [h1, key]
    exact h.isCompact_compl_tail (t + a)

/-! ### Examples -/

/-- Example.  The end of a Euclidean space, or of any proper normed space, is the cylinder on the
unit sphere: the direction and the logarithm of the norm. -/
theorem isCollarAtInfinity_sphere (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] :
    IsCollarAtInfinity fun p : sphere (0 : E) 1 × ℝ => Real.exp p.2 • (p.1 : E) := by
  let f : sphere (0 : E) 1 × ℝ ≃ₜ ({0}ᶜ : Set E) :=
    ((Homeomorph.refl _).prodCongr Real.expOrderIso.toHomeomorph).trans
      (homeomorphUnitSphereProd E).symm
  have hf : (fun p : sphere (0 : E) 1 × ℝ => Real.exp p.2 • (p.1 : E)) = Subtype.val ∘ f := rfl
  have hn : ∀ p : sphere (0 : E) 1 × ℝ, ‖Real.exp p.2 • (p.1 : E)‖ = Real.exp p.2 := by
    intro p
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, Real.abs_exp]
  have key : ∀ S : Set ℝ, (fun p : sphere (0 : E) 1 × ℝ => Real.exp p.2 • (p.1 : E)) ''
      {p | Real.exp p.2 ∈ S} = {v | ‖v‖ ∈ S ∩ Ioi 0} := by
    intro S
    ext v
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨by rw [hn]; exact hp, by rw [hn]; exact Real.exp_pos _⟩
    · rintro ⟨hv, h0⟩
      obtain ⟨p, hp⟩ := f.surjective ⟨v, by simpa using h0⟩
      refine ⟨p, ?_, congrArg Subtype.val hp⟩
      have : Real.exp p.2 • (p.1 : E) = v := congrArg Subtype.val hp
      rw [← this, hn] at hv
      exact hv
  refine ⟨hf ▸ isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp f.isOpenEmbedding,
    fun t => ?_, fun t => ?_⟩
  · have h1 : {p : sphere (0 : E) 1 × ℝ | t ≤ p.2} = {p | Real.exp p.2 ∈ Ici (Real.exp t)} := by
      ext; simp
    have h2 : {v : E | ‖v‖ ∈ Ici (Real.exp t) ∩ Ioi 0} = {v | Real.exp t ≤ ‖v‖} := by
      ext v
      exact ⟨fun h => h.1, fun h => ⟨h, (Real.exp_pos t).trans_le h⟩⟩
    rw [h1, key, h2]
    exact isClosed_le continuous_const continuous_norm
  · have h1 : {p : sphere (0 : E) 1 × ℝ | t < p.2} = {p | Real.exp p.2 ∈ Ioi (Real.exp t)} := by
      ext; simp
    have h2 : {v : E | ‖v‖ ∈ Ioi (Real.exp t) ∩ Ioi 0}ᶜ = closedBall 0 (Real.exp t) := by
      ext v
      rw [mem_closedBall_zero_iff]
      exact ⟨fun h => not_lt.1 fun h' => h ⟨h', (Real.exp_pos t).trans h'⟩,
        fun h h' => h'.1.not_ge h⟩
    rw [h1, key, h2]
    exact isCompact_closedBall _ _

/-- A cylinder has two ends, and one tail of it has no compact complement. -/
theorem not_isCollarAtInfinity_id [Nonempty L] : ¬ IsCollarAtInfinity (id : L × ℝ → L × ℝ) := by
  intro h
  have h1 := (h.isCompact_compl_tail 0).image continuous_snd
  have h2 : Prod.snd '' (id '' {p : L × ℝ | 0 < p.2})ᶜ = Iic 0 := by
    ext t
    simp
  rw [h2] at h1
  exact not_bddBelow_Iic 0 h1.bddBelow

/-- The line in its one-point compactification, the circle, is no collar at infinity: it is open and
the complements of its open tails are compact, but its tails are not closed. -/
theorem not_isCollarAtInfinity_onePoint :
    IsOpenEmbedding (fun p : Unit × ℝ => (p.2 : OnePoint ℝ)) ∧
      (∀ t : ℝ, IsCompact ((fun p : Unit × ℝ => (p.2 : OnePoint ℝ)) '' {p | t < p.2})ᶜ) ∧
        ¬ IsCollarAtInfinity fun p : Unit × ℝ => (p.2 : OnePoint ℝ) := by
  have h1 : IsOpenEmbedding (fun p : Unit × ℝ => (p.2 : OnePoint ℝ)) :=
    OnePoint.isOpenEmbedding_coe.comp (Homeomorph.uniqueProd Unit ℝ).isOpenEmbedding
  refine ⟨h1, fun t => ?_, fun h => ?_⟩
  · exact (h1.isOpenMap _ (isOpen_lt continuous_const continuous_snd)).isClosed_compl.isCompact
  · have h2 := h.isClosed_tail 0
    have h3 : (fun p : Unit × ℝ => (p.2 : OnePoint ℝ)) '' {p | 0 ≤ p.2} = (↑) '' Ici (0 : ℝ) := by
      ext x
      simp
    rw [h3, OnePoint.isClosed_image_coe] at h2
    exact not_bddAbove_Ici 0 h2.2.bddAbove

end Published3.CollarAtInfinitySanity
