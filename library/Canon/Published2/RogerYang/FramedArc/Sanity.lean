import Canon.Published2.RogerYang.FramedArc
import Canon.Lemmas.Skein.HalfPlaneBand

/-!
# Tests for framed arcs of a punctured surface

The vertical band over the segment between two punctures of the plane is a framed arc. Each strip of
a generalized framed link is a framed arc, and a framed arc is a generalized framed link. There is
no arc without punctures. -/

namespace Published2.RogerYang.FramedArcSanity

open Set Skein
open scoped Manifold ContDiff

section

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar}

/-- Each strip of a generalized framed link is a framed arc. -/
theorem isFramedArc_of_isLinkParam {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar × ℝ} (h : Skein.RogerYang.IsLinkParam V c a) (j : Fin m) :
    IsFramedArc V (a j) := by
  obtain ⟨-, -, h3, h4, h5, h6, h7, h8, -⟩ := h
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, ?_, fun _ => h3 j, fun _ => h4 j,
    fun i i' p hp p' hp' h => ⟨Subsingleton.elim _ _, (h5 j j p hp p' hp' h).2⟩, fun _ => h6 j,
    fun _ => h7 j, fun _ => h8 j, ?_⟩
  · rintro p ⟨i, -⟩
    exact i.elim0
  · rw [Set.disjoint_left]
    rintro p ⟨i, -⟩
    exact i.elim0

/-- The points of a framed arc form a generalized framed link. -/
theorem exists_link [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {a : ℝ × ℝ → Sbar × ℝ}
    (h : IsFramedArc V a) : ∃ L : Skein.RogerYang.Link V, L.1 = a '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
  refine ⟨⟨_, 0, 1, _, _, h, rfl⟩, ?_⟩
  ext x
  constructor
  · rintro (⟨i, -⟩ | hx)
    · exact i.elim0
    · obtain ⟨_, hx'⟩ := mem_iUnion.1 hx
      exact hx'
  · exact fun hx => Or.inr (mem_iUnion.2 ⟨0, hx⟩)

/-- The two ends of a framed arc lie over punctures, so there is none without punctures. -/
theorem not_isFramedArc_empty (a : ℝ × ℝ → Sbar × ℝ) : ¬ IsFramedArc (∅ : Set Sbar) a := fun h =>
  (h.2.2.2.2.2.1 0 (0, 0) (by constructor <;> constructor <;> norm_num)).2 (Or.inl rfl)

end

/-- The point `(x, 0)` of the plane. -/
noncomputable def pt (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  x • EuclideanSpace.single 0 1

theorem pt_injective : Function.Injective pt := fun x y h => by
  simpa [pt] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h

/-- The vertical band over the segment between the punctures `(0, 0)` and `(1, 0)` of the plane is a
framed arc. -/
theorem isFramedArc_segment :
    IsFramedArc ({pt 0, pt 1} : Set (EuclideanSpace ℝ (Fin 2))) fun p => (pt p.1, p.2) := by
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : ∀ p, HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun p : ℝ × ℝ => (pt p.1, p.2)) p L := fun p => by
    rw [← modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (L.hasFDerivAt (x := p)).hasMFDerivAt
  have hinj : Function.Injective fun p : ℝ × ℝ => (pt p.1, p.2) := fun p q h =>
    Prod.ext (pt_injective (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, ?_, fun _ => ContMDiff.contMDiffOn ?_, fun _ p hp => ?_,
    fun _ _ p _ p' _ h => ⟨Subsingleton.elim _ _, hinj h⟩, fun _ p _ => ?_, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ _ h => h, ?_⟩
  · rintro p ⟨i, -⟩
    exact i.elim0
  · exact ContMDiff.prodMk (contMDiff_iff_contDiff.2 (by unfold pt; fun_prop))
      (contMDiff_iff_contDiff.2 (by fun_prop))
  · rw [mfderivWithin_eq_mfderiv (HalfPlaneBand.uniqueMDiffOn_bandRect p hp)
      (hL p).mdifferentiableAt, (hL p).mfderiv]
    intro (v : ℝ × ℝ) (w : ℝ × ℝ) (h : L v = L w)
    exact hinj h
  · simp only [mem_insert_iff, mem_singleton_iff, pt_injective.eq_iff]
  · rw [Set.disjoint_left]
    rintro p ⟨i, -⟩
    exact i.elim0

end Published2.RogerYang.FramedArcSanity
