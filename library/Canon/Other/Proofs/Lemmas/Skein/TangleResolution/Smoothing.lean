import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Bridge
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.PieceGluing
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Reroute
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Strand

/-!
# Every crossing of a stated tangle in a column has its two smoothings

A stated tangle that is a crossing in a column is cut at the ends of the middle of the crossing.
The middle is exchanged for the arcs of a smoothing, which continue the outer pieces smoothly, so
the pieces glue to a stated tangle that is the smoothing in the column and equal elsewhere.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {ψ : EuclideanSpace ℝ (Fin 2) → F} {c r : ℝ}
  {K : Set (FramedPoint F)} {E : Set ((F × ℝ) × ℤˣ)} {α : StatedTangle F}

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  [T2Space F] in
/-- The ends of the middle of the crossing are ends of arcs of the smoothing. -/
lemma smoothingPoint_ends :
    smoothingPoint 1 (3 / 4) = upperModel (3 / 4) ∧
      smoothingPoint 1 (-(3 / 4)) = lowerModel (-(3 / 4)) ∧
      smoothingPoint (-1) (-(3 / 4)) = upperModel (-(3 / 4)) ∧
      smoothingPoint (-1) (3 / 4) = lowerModel (3 / 4) := by
  have hp : smoothingWidth (3 / 4) = 3 / 4 ∧ smoothingWidth (-(3 / 4)) = 3 / 4 := by
    constructor <;> rw [smoothingWidth_of_half_le_abs] <;> norm_num
  have hb : bend ((3 / 4) ^ 2) = 0 ∧ bend ((-(3 / 4)) ^ 2) = 0 :=
    ⟨bend_eq_zero (by norm_num), bend_eq_zero (by norm_num)⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, smoothingPoint_zero,
        smoothingPoint_one, smoothingPoint_two, upperModel, lowerModel, modelPoint_zero,
        modelPoint_one, modelPoint_two, hp.1, hp.2, hb.1, hb.2] <;> ring

/-- The middle strand of a model, run over the unit interval. -/
def middleStrand (m : ℝ → EuclideanSpace ℝ (Fin 3)) (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  m (3 / 4 * (2 * u - 1))

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  [T2Space F] in
/-- The middle of the crossing is the middle of its two strands. -/
lemma crossing_core_eq :
    crossingModel ∩ smoothingCore =
      middleStrand upperModel '' Icc 0 1 ∪ middleStrand lowerModel '' Icc 0 1 := by
  ext p
  constructor
  · rintro ⟨⟨h1, h2⟩ | ⟨h0, h2⟩, hc⟩
    · obtain ⟨ha, hb⟩ := abs_le.1 hc.1
      refine .inl ⟨(p 0 / (3 / 4) + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      refine (eq_modelPoint_iff.2 ⟨by ring, h1, ?_⟩).symm
      rw [h2]; ring_nf
    · obtain ⟨ha, hb⟩ := abs_le.1 hc.2.1
      exact .inr ⟨(p 1 / (3 / 4) + 1) / 2, ⟨by linarith, by linarith⟩,
        (eq_modelPoint_iff.2 ⟨h0, by ring, h2⟩).symm⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;>
      have ha : |3 / 4 * (2 * u - 1)| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · refine ⟨.inl ⟨rfl, rfl⟩, ha, by norm_num [middleStrand, upperModel], ?_⟩
      simp only [middleStrand, upperModel, modelPoint_two]
      rw [abs_of_nonneg (bend_nonneg _)]
      linarith [bend_le ((3 / 4 * (2 * u - 1)) ^ 2)]
    · exact ⟨.inr ⟨rfl, rfl⟩, by norm_num [middleStrand, lowerModel], ha,
        by norm_num [middleStrand, lowerModel]⟩

/-- The middle strands of the crossing of a tangle in a column are two pieces of a cutting of it,
and the ends of these pieces are at the ends of the middle. -/
lemma exists_middlePieces (hψ : IsPlaneChartMap ψ) (hK : IsColumn (ψ ∘ planePoint) modelBox c r K)
    (hα : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E crossingModel ∅ α) :
    ∃ (cut : α.Comp → Fin 6 → ℝ) (i₁ i₂ : α.Comp × Fin 5) (β₁ β₂ : Bool),
      α.IsCutting cut ∧ i₁ ≠ i₂ ∧
      (∀ e : (α.Comp × Fin 5) × Bool, e.1 = i₁ ∨ e.1 = i₂ →
        cut e.1.1 e.1.2.castSucc + (α.cutPieces cut).endPar e ∈ α.innerTimes e.1.1) ∧
      (α.cutPieces cut).piece i₁ '' Icc 0 ((α.cutPieces cut).len i₁) =
        columnPoint ψ c r '' (middleStrand upperModel '' Icc 0 1) ∧
      (α.cutPieces cut).piece i₂ '' Icc 0 ((α.cutPieces cut).len i₂) =
        columnPoint ψ c r '' (middleStrand lowerModel '' Icc 0 1) ∧
      (α.cutPieces cut).endPt (i₁, β₁) = columnArc ψ c r 1 (3 / 4) ∧
      (α.cutPieces cut).endPt (i₁, !β₁) = columnArc ψ c r (-1) (-(3 / 4)) ∧
      (α.cutPieces cut).endPt (i₂, β₂) = columnArc ψ c r (-1) (3 / 4) ∧
      (α.cutPieces cut).endPt (i₂, !β₂) = columnArc ψ c r 1 (-(3 / 4)) := by
  obtain ⟨hr, -, -, -⟩ := id hK
  have hmem : ∀ p ∈ crossingModel ∩ smoothingCore, columnPoint ψ c r p ∈ α.support := fun p hp =>
    hα.1.symm.subset (.inr (mem_image_of_mem _ ⟨hp.1, smoothingCore_subset hp.2⟩))
  have hstrand : ∀ m : ℝ → EuclideanSpace ℝ (Fin 3), Continuous m → Injective m →
      middleStrand m '' Icc 0 1 ⊆ crossingModel ∩ smoothingCore →
      ∃ k a b, α.IsStrandInterval k a b ∧
        α.compPath k '' Icc a b = columnPoint ψ c r '' (middleStrand m '' Icc 0 1) ∧
        (α.compPath k a = columnPoint ψ c r (m (-(3 / 4))) ∧
            α.compPath k b = columnPoint ψ c r (m (3 / 4)) ∨
          α.compPath k a = columnPoint ψ c r (m (3 / 4)) ∧
            α.compPath k b = columnPoint ψ c r (m (-(3 / 4)))) := by
    intro m hm hmi hsub
    obtain ⟨k, a, b, hI, himg, hends⟩ := Tangle.exists_strandInterval (T := α.toTangle)
      (δ := fun u => column (ψ ∘ planePoint) c r (middleStrand m u))
      (by
        have hp : Continuous (planePoint : EuclideanSpace ℝ (Fin 3) → _) := by
          unfold planePoint; fun_prop
        have hm' : Continuous (middleStrand m) := hm.comp (by fun_prop)
        exact ((hψ.isOpenEmbedding.continuous.comp hp).comp hm').prodMk (by fun_prop))
      (fun u hu v hv e => by
        have := hmi (column_injective hψ hr.ne' e)
        linarith)
      (fun u hu => ⟨_, hmem _ (hsub (mem_image_of_mem _ hu)), rfl⟩)
      fun u hu => hψ.isInteriorPoint _
    have hlift : ∀ t ∈ Icc a b, ∀ u ∈ Icc (0 : ℝ) 1,
        (α.compPath k t).proj = column (ψ ∘ planePoint) c r (middleStrand m u) →
        α.compPath k t = columnPoint ψ c r (middleStrand m u) := fun t ht u hu e =>
      (eq_columnPoint_of_agrees hψ hK hα (α.isBandWithinAt_compPath (hI.inner ht)).2
        (smoothingCore_subset (hsub (mem_image_of_mem _ hu)).2) e).2
    have h0 : middleStrand m 0 = m (-(3 / 4)) := by simp [middleStrand]
    have h1 : middleStrand m 1 = m (3 / 4) := by norm_num [middleStrand]
    refine ⟨k, a, b, hI, ?_, ?_⟩
    · ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        obtain ⟨u, hu, e⟩ := himg.subset (mem_image_of_mem _ ht)
        exact ⟨_, mem_image_of_mem _ hu, (hlift t ht u hu e.symm).symm⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        obtain ⟨t, ht, e⟩ := himg.symm.subset (mem_image_of_mem _ hu)
        exact ⟨t, ht, hlift t ht u hu e⟩
    · have ha : a ∈ Icc a b := ⟨le_rfl, hI.lt.le⟩
      have hb : b ∈ Icc a b := ⟨hI.lt.le, le_rfl⟩
      rcases hends with ⟨e0, e1⟩ | ⟨e1, e0⟩
      · exact .inl ⟨(hlift a ha 0 ⟨le_rfl, zero_le_one⟩ e0).trans (by rw [h0]),
          (hlift b hb 1 ⟨zero_le_one, le_rfl⟩ e1).trans (by rw [h1])⟩
      · exact .inr ⟨(hlift a ha 1 ⟨zero_le_one, le_rfl⟩ e1).trans (by rw [h1]),
          (hlift b hb 0 ⟨le_rfl, zero_le_one⟩ e0).trans (by rw [h0])⟩
  obtain ⟨k₁, a₁, b₁, hI₁, himg₁, hend₁⟩ := hstrand upperModel
    (by unfold upperModel modelPoint; fun_prop)
    (fun x y e => by simpa [upperModel] using congrArg (fun p => p 0) e)
    (crossing_core_eq ▸ subset_union_left)
  obtain ⟨k₂, a₂, b₂, hI₂, himg₂, hend₂⟩ := hstrand lowerModel
    (by unfold lowerModel modelPoint; fun_prop)
    (fun x y e => by simpa [lowerModel] using congrArg (fun p => p 1) e)
    (crossing_core_eq ▸ subset_union_right)
  obtain ⟨cut, j₁, j₂, hcut, hne, hp₁, hp₂⟩ := Tangle.exists_cuts hI₁ hI₂ fun s hs t ht e => by
    obtain ⟨_, ⟨u, hu, rfl⟩, e1⟩ := himg₁.subset (mem_image_of_mem _ hs)
    obtain ⟨_, ⟨v, hv, rfl⟩, e2⟩ := himg₂.subset (mem_image_of_mem _ ht)
    rw [← e1, ← e2, proj_columnPoint, proj_columnPoint] at e
    have hp := column_injective hψ hr.ne' e
    have h0 := congrArg (fun p => p 0) hp
    have h2 := congrArg (fun p => p 2) hp
    simp [middleStrand, upperModel, lowerModel] at h0 h2
    rw [h0] at h2
    norm_num at h2
    exact (bend_pos (by norm_num : (0 : ℝ) < 1 / 4)).ne' h2
  have hpiece : ∀ {k j a b}, Tangle.IsPieceAt cut k j a b →
      ((α.cutPieces cut).piece (k, j) '' Icc 0 ((α.cutPieces cut).len (k, j)) =
        α.compPath k '' Icc a b) ∧
      (α.cutPieces cut).endPt ((k, j), false) = α.compPath k a ∧
      (α.cutPieces cut).endPt ((k, j), true) = α.compPath k b := by
    intro k j a b hp
    refine ⟨?_, ?_, ?_⟩
    · show (fun t => α.compPath k (cut k j.castSucc + t)) '' Icc 0 (cut k j.succ - cut k j.castSucc)
          = _
      simp only [hp.start, hp.length]
      rw [← image_image (α.compPath k) (fun t => a + t), image_const_add_Icc, add_zero,
        add_sub_cancel]
    · rw [Tangle.cutPieces_endPt]
      simpa [Tangle.cutIndex] using hp.start 0
    · rw [Tangle.cutPieces_endPt]
      simpa [Tangle.cutIndex] using hp.finish 0
  have hinner : ∀ {k j a b}, Tangle.IsPieceAt cut k j a b → α.IsStrandInterval k a b → ∀ β : Bool,
      cut k j.castSucc + (α.cutPieces cut).endPar ((k, j), β) ∈ α.innerTimes k := by
    intro k j a b hp hI β
    rcases k with i | i
    · trivial
    · have e := fun τ => hp.start τ
      obtain ⟨ha, hb⟩ := hcut.arc i
      have hne0 : ∀ β', ((((.inr i : α.Comp), j), β')) ∈ (α.cutPieces cut).glued := fun β' => by
        by_contra hf
        have hbd := (Tangle.isValid_cutPieces hcut).free_boundary _ hf
        refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 ?_ hbd
        cases β'
        · rw [(hpiece hp).2.1]
          exact α.isTangleBand.arc_interior i a (hI.inner ⟨le_rfl, hI.lt.le⟩)
        · rw [(hpiece hp).2.2]
          exact α.isTangleBand.arc_interior i b (hI.inner ⟨hI.lt.le, le_rfl⟩)
      exact Tangle.mem_Ioo_of_ne_free hcut ((Tangle.isValid_cutPieces hcut).endPar_mem (_, β))
        fun β' hf => absurd (hne0 β') hf
  obtain ⟨f₁, f₂, f₃, f₄⟩ := smoothingPoint_ends
  obtain ⟨P₁, s₁, e₁⟩ := hpiece hp₁
  obtain ⟨P₂, s₂, e₂⟩ := hpiece hp₂
  have hins : ∀ e : (α.Comp × Fin 5) × Bool, e.1 = (k₁, j₁) ∨ e.1 = (k₂, j₂) →
      cut e.1.1 e.1.2.castSucc + (α.cutPieces cut).endPar e ∈ α.innerTimes e.1.1 := by
    rintro ⟨i, β⟩ (rfl | rfl)
    exacts [hinner hp₁ hI₁ β, hinner hp₂ hI₂ β]
  rcases hend₁ with ⟨u0, u1⟩ | ⟨u1, u0⟩ <;> rcases hend₂ with ⟨l0, l1⟩ | ⟨l1, l0⟩
  · exact ⟨cut, (k₁, j₁), (k₂, j₂), true, true, hcut, hne, hins, P₁.trans himg₁, P₂.trans himg₂,
      by rw [e₁, u1, columnArc, f₁], by rw [Bool.not_true, s₁, u0, columnArc, f₃],
      by rw [e₂, l1, columnArc, f₄], by rw [Bool.not_true, s₂, l0, columnArc, f₂]⟩
  · exact ⟨cut, (k₁, j₁), (k₂, j₂), true, false, hcut, hne, hins, P₁.trans himg₁, P₂.trans himg₂,
      by rw [e₁, u1, columnArc, f₁], by rw [Bool.not_true, s₁, u0, columnArc, f₃],
      by rw [s₂, l1, columnArc, f₄], by rw [Bool.not_false, e₂, l0, columnArc, f₂]⟩
  · exact ⟨cut, (k₁, j₁), (k₂, j₂), false, true, hcut, hne, hins, P₁.trans himg₁, P₂.trans himg₂,
      by rw [s₁, u1, columnArc, f₁], by rw [Bool.not_false, e₁, u0, columnArc, f₃],
      by rw [e₂, l1, columnArc, f₄], by rw [Bool.not_true, s₂, l0, columnArc, f₂]⟩
  · exact ⟨cut, (k₁, j₁), (k₂, j₂), false, false, hcut, hne, hins, P₁.trans himg₁, P₂.trans himg₂,
      by rw [s₁, u1, columnArc, f₁], by rw [Bool.not_false, e₁, u0, columnArc, f₃],
      by rw [s₂, l1, columnArc, f₄], by rw [Bool.not_false, e₂, l0, columnArc, f₂]⟩

/-- A stated tangle that is a crossing in a column over a chart has its A-smoothing there. -/
theorem exists_agreesInColumn_smoothingModelA (hψ : IsPlaneChartMap ψ)
    (hK : IsColumn (ψ ∘ planePoint) modelBox c r K)
    (hα : AgreesInColumn (ψ ∘ planePoint) modelBox c r K E crossingModel ∅ α) :
    ∃ β : StatedTangle F,
      AgreesInColumn (ψ ∘ planePoint) modelBox c r K E smoothingModelA ∅ β := by
  classical
  obtain ⟨hr, -, -, hdisjK⟩ := id hK
  obtain ⟨cut, i₁, i₂, β₁, β₂, hcut, hne, hins, himg₁, himg₂, e₁t, e₁f, e₂t, e₂f⟩ :=
    exists_middlePieces hψ hK hα
  set P := α.cutPieces cut with hPdef
  have hP : P.IsValid := Tangle.isValid_cutPieces hcut
  have hPs : P.support = α.support := Tangle.support_cutPieces hcut
  set R : Set (α.Comp × Fin 5) := {i₁, i₂} with hR
  set turn : α.Comp × Fin 5 → Bool :=
    fun i => if i = i₁ then !β₁ else if i = i₂ then !β₂ else false with hturn
  set ρ : Equiv.Perm ((α.Comp × Fin 5) × Bool) := (Equiv.swap (i₁, false) (i₂, false)).trans
    (Involutive.toPerm (Pieces.turnEnd turn) (Pieces.turnEnd_turnEnd turn)) with hρ
  have hρ₁ : ρ (i₁, false) = (i₂, !β₂) ∧ ρ (i₁, true) = (i₁, β₁) ∧
      ρ (i₂, false) = (i₁, !β₁) ∧ ρ (i₂, true) = (i₂, β₂) := by
    simp [ρ, Pieces.turnEnd, turn, Equiv.swap_apply_def, hne, hne.symm]
  have hρfix : ∀ i ∉ R, ∀ b, ρ (i, b) = (i, b) := fun i hi b => by
    simp only [hR, mem_insert_iff, mem_singleton_iff, not_or] at hi
    simp [ρ, Pieces.turnEnd, turn, Equiv.swap_apply_def, hi.1, hi.2]
  set sgn : α.Comp × Fin 5 → ℝ := fun i => if i = i₁ then 1 else -1 with hsgn
  have hsgn' : ∀ i, sgn i = 1 ∨ sgn i = -1 := fun i => by
    simp only [sgn]; split_ifs <;> simp
  set eps : Bool → ℝ := fun b => cond b 1 (-1) with heps
  -- every end of the middle
  have hend : ∀ i ∈ R, ∀ b,
      P.endPt (ρ (i, b)) = columnArc ψ c r (sgn i) (eps b * (3 / 4)) ∧ (ρ (i, b)).1 ∈ R := by
    rintro i (rfl | rfl) b <;> cases b
    · exact ⟨by rw [hρ₁.1]; simpa [sgn, eps] using e₂f, by simp [hρ₁.1, R]⟩
    · exact ⟨by rw [hρ₁.2.1]; simpa [sgn, eps] using e₁t, by simp [hρ₁.2.1, R]⟩
    · exact ⟨by rw [hρ₁.2.2.1]; simpa [sgn, eps, hne.symm] using e₁f, by simp [hρ₁.2.2.1, R]⟩
    · exact ⟨by rw [hρ₁.2.2.2]; simpa [sgn, eps, hne.symm] using e₂t, by simp [hρ₁.2.2.2, R]⟩
  have hsymm : ∀ e, e.1 ∈ R → (ρ.symm e).1 ∈ R := fun e he => by
    by_contra h
    have := hρfix _ h (ρ.symm e).2
    rw [Prod.mk.eta, Equiv.apply_symm_apply] at this
    exact h (this ▸ he)
  have hRimg : ∀ z, (∃ i ∈ R, z ∈ P.piece i '' Icc 0 (P.len i)) ↔
      z ∈ columnPoint ψ c r '' (crossingModel ∩ smoothingCore) := fun z => by
    rw [crossing_core_eq, image_union, ← himg₁, ← himg₂]
    simp [R]
  have hcore : ∀ z ∈ α.support, ∀ p ∈ smoothingCore, z.proj = column (ψ ∘ planePoint) c r p →
      z = columnPoint ψ c r p ∧ ∃ i ∈ R, ∃ t ∈ Icc 0 (P.len i), P.piece i t = z := by
    intro z hz p hp e
    obtain ⟨hpc, rfl⟩ := eq_columnPoint_of_agrees hψ hK hα hz (smoothingCore_subset hp) e
    obtain ⟨i, hi, t, ht, e'⟩ := (hRimg _).2 (mem_image_of_mem _ ⟨hpc, hp⟩)
    exact ⟨rfl, i, hi, t, ht, e'⟩
  have hsuppR : ∀ i, ∀ t ∈ Icc 0 (P.len i), P.piece i t ∈ α.support := fun i t ht =>
    hPs ▸ .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)
  have hspc : ∀ σ w : ℝ, (σ = 1 ∨ σ = -1) → |w| ≤ 3 / 4 →
      smoothingPoint σ w ∈ smoothingCore := fun σ w hσ hw => smoothingPoint_mem_core hσ hw
  have hepsle : ∀ b, |eps b * (3 / 4)| ≤ 3 / 4 := fun b => by cases b <;> norm_num [eps]
  have hinjend : ∀ i ∈ R, ∀ i' ∈ R, ∀ w b, |w| ≤ 3 / 4 →
      smoothingPoint (sgn i') w = smoothingPoint (sgn i) (eps b * (3 / 4)) →
        i' = i ∧ w = eps b * (3 / 4) := by
    intro i hi i' hi' w b hw e
    have hs : sgn i' = sgn i := by
      by_contra h
      have hneg : sgn i = -sgn i' := by
        rcases hsgn' i' with h1 | h1 <;> rcases hsgn' i with h2 | h2 <;>
          simp [h1, h2] at h ⊢
      exact smoothingPoint_ne (hsgn' i') w (eps b * (3 / 4)) (hneg ▸ e)
    refine ⟨?_, smoothingPoint_injective _ (hs ▸ e)⟩
    rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl <;> first | rfl |
      (simp [sgn, hne.symm] at hs; norm_num at hs)
  -- a glued neighbour of the middle is outside it
  have hout : ∀ e, e.1 ∈ R → (P.partner e).1 ∉ R ∧ e ∈ P.glued := by
    intro e he
    have hg : e ∈ P.glued := by
      by_contra hf
      refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 ?_ (hP.free_boundary e hf)
      have := hend _ (hsymm e he) (ρ.symm e).2
      rw [Prod.mk.eta, Equiv.apply_symm_apply] at this
      rw [this.1]
      exact hψ.isInteriorPoint _
    refine ⟨fun hp => hP.partner_ne e hg ?_, hg⟩
    obtain ⟨ha, -⟩ := hend _ (hsymm e he) (ρ.symm e).2
    obtain ⟨hb, -⟩ := hend _ (hsymm _ hp) (ρ.symm (P.partner e)).2
    rw [Prod.mk.eta, Equiv.apply_symm_apply] at ha hb
    rw [hP.endPt_partner hg, ha] at hb
    obtain ⟨h1, h2⟩ := hinjend _ (hsymm _ hp) _ (hsymm e he) _ _ (hepsle _)
      (column_injective hψ hr.ne' (congrArg Bundle.TotalSpace.proj hb))
    refine ρ.symm.injective (Prod.ext h1.symm ?_)
    have h3 := mul_right_cancel₀ (by norm_num : (3 / 4 : ℝ) ≠ 0) h2
    revert h3
    cases (ρ.symm e).2 <;> cases (ρ.symm (P.partner e)).2 <;> norm_num [eps]
  -- a piece outside the middle meets it at its ends only
  have hmeet : ∀ j ∉ R, ∀ s ∈ Icc 0 (P.len j), ∀ p ∈ smoothingCore,
      (P.piece j s).proj = column (ψ ∘ planePoint) c r p →
      ∃ i ∈ R, ∃ b, (P.partner (ρ (i, b))).1 = j ∧ s = P.endPar (P.partner (ρ (i, b))) ∧
        p = smoothingPoint (sgn i) (eps b * (3 / 4)) ∧
        P.piece j s = columnArc ψ c r (sgn i) (eps b * (3 / 4)) := by
    intro j hj s hs p hp e
    obtain ⟨hz, i, hi, t, ht, hit⟩ := hcore _ (hsuppR j s hs) p hp e
    rcases hP.injective i j t ht s hs (congrArg Bundle.TotalSpace.proj hit) with
      ⟨rfl, -⟩ | ⟨a, ha, ha1, ha2, ha3, ha4⟩
    · exact absurd hi hj
    obtain ⟨h1, -⟩ := hend _ (hsymm a (ha1 ▸ hi)) (ρ.symm a).2
    rw [Prod.mk.eta, Equiv.apply_symm_apply] at h1
    have hzz : P.piece j s = P.endPt a := by
      rw [← hP.endPt_partner ha, Pieces.endPt, ha3, ha4]
    refine ⟨_, hsymm a (ha1 ▸ hi), (ρ.symm a).2, ?_, ?_, ?_, hzz.trans h1⟩
    · rw [Prod.mk.eta, Equiv.apply_symm_apply, ha3]
    · rw [Prod.mk.eta, Equiv.apply_symm_apply, ha4]
    · rw [hzz, h1] at e
      exact (column_injective hψ hr.ne' e).symm
  -- the germs at the ends of the middle
  have hgerm : ∀ i ∈ R, ∀ b, ∃ g : ℝ → ℝ, (∀ᶠ τ in 𝓝 0, ContDiffAt ℝ ∞ g τ) ∧
      g 0 = eps b * (3 / 4) ∧ 0 < eps b * deriv g 0 ∧
      P.outward (ρ (i, b)) =ᶠ[𝓝 0] fun τ => columnArc ψ c r (sgn i) (g τ) := by
    intro i hi b
    obtain ⟨hpt, hρR⟩ := hend i hi b
    set e := ρ (i, b)
    obtain ⟨hpR, hg⟩ := hout e hρR
    have hform : ∀ τ, P.outward e τ = α.compPath e.1.1
        (cut e.1.1 e.1.2.castSucc + P.endPar e + cond e.2 1 (-1) * τ) := fun τ => by
      obtain ⟨⟨k, j⟩, _ | _⟩ := e <;>
        simp [Pieces.outward, Pieces.endPar, hPdef, Tangle.cutPieces]
      congr 1; ring
    have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ w : ℝ, |w| ≤ 3 / 4 →
        (α.compPath e.1.1 (cut e.1.1 e.1.2.castSucc + P.endPar e + cond e.2 1 (-1) * τ)).proj ≠
          column (ψ ∘ planePoint) c r (smoothingPoint (sgn i) w) := by
      filter_upwards [nhdsWithin_le_nhds (hP.germ e hg), self_mem_nhdsWithin,
        nhdsWithin_le_nhds (gt_mem_nhds (hP.len_pos (P.partner e).1))] with τ hτ hpos hlt w hw hc
      rw [← hform, hτ] at hc
      set t := cond (P.partner e).2 (P.len (P.partner e).1 - τ) τ with ht
      have hto : P.outward (P.partner e) (-τ) = P.piece (P.partner e).1 t := by
        rw [ht]
        cases h : (P.partner e).2 <;> simp [Pieces.outward, h, sub_eq_add_neg]
      have htm : t ∈ Ioo 0 (P.len (P.partner e).1) := by
        have : (0 : ℝ) < τ := hpos
        rw [ht]
        cases h : (P.partner e).2 <;> constructor <;> simp <;> linarith
      rw [hto] at hc
      obtain ⟨i', -, b', hb1, hb2, -⟩ :=
        hmeet _ hpR t (Ioo_subset_Icc_self htm) _ (hspc _ w (hsgn' i) hw) hc
      simp only [Pieces.endPar, hb1] at hb2
      rcases Bool.eq_false_or_eq_true (P.partner (ρ (i', b'))).2 with h | h <;>
        simp only [h, cond_true, cond_false] at hb2 <;> linarith [htm.1, htm.2]
    obtain ⟨g, hg1, hg2, hg3, hg4⟩ := exists_columnGerm hψ hK hα (hsgn' i)
      (by cases b <;> simp [eps] : eps b = 1 ∨ eps b = -1)
      (d := cond e.2 1 (-1)) (by cases e.2 <;> norm_num)
      (hins e (by simpa [R] using hρR))
      (by
        have h0 := congrArg Bundle.TotalSpace.proj hpt
        exact h0)
      hev
    exact ⟨g, hg1, hg2, hg3, (EventuallyEq.of_eq (funext hform)).trans hg4⟩
  choose! g hgs hg0 hgd hgerm using hgerm
  have harc : ∀ i ∈ R, ∃ (U : ℝ) (h : ℝ → ℝ), 0 < U ∧
      (∀ t ∈ Icc 0 U, IsBandWithinAt (columnArc ψ c r (sgn i) ∘ h) univ t) ∧
      InjOn h (Icc 0 U) ∧ h '' Icc 0 U = Icc (-(3 / 4)) (3 / 4) ∧ h 0 = -(3 / 4) ∧ h U = 3 / 4 ∧
      (fun τ => h (-τ)) =ᶠ[𝓝 0] g i false ∧ (fun τ => h (U + τ)) =ᶠ[𝓝 0] g i true :=
    fun i hi => exists_continuingArc hψ hr.ne' (hgs i hi false) (hgs i hi true)
      (by simpa [eps] using hg0 i hi false) (by simpa [eps] using hg0 i hi true)
      (by simpa [eps] using hgd i hi false) (by simpa [eps] using hgd i hi true)
  choose! U h hU hband hinj himg h0 hU1 hst hfin using harc
  set Q : α.Comp × Fin 5 → ℝ → FramedPoint F :=
    fun i => if i ∈ R then columnArc ψ c r (sgn i) ∘ h i else P.piece i with hQ
  set L : α.Comp × Fin 5 → ℝ := fun i => if i ∈ R then U i else P.len i with hL
  have hQR : ∀ i ∈ R, Q i = columnArc ψ c r (sgn i) ∘ h i ∧ L i = U i := fun i hi => by
    simp [Q, L, hi]
  have hQn : ∀ i ∉ R, Q i = P.piece i ∧ L i = P.len i := fun i hi => by simp [Q, L, hi]
  have hhle : ∀ i ∈ R, ∀ t ∈ Icc 0 (U i), |h i t| ≤ 3 / 4 := fun i hi t ht =>
    abs_le.2 ((himg i hi).subset (mem_image_of_mem _ ht))
  have hr' : P.IsRerouting Q L ρ R := by
    refine ⟨fun i hi => ⟨(hQn i hi).1, (hQn i hi).2, hρfix i hi⟩,
      fun i hi b => (hout _ (hend i hi b).2).2, fun i hi => (hQR i hi).2 ▸ hU i hi,
      fun i hi t ht => ?_, fun i hi t ht => ?_, fun i hi t ht => ?_, fun i hi b => ?_,
      fun i hi j hj s hs t ht e => ?_, fun i hi t ht j hj s hs e => ?_⟩
    · rw [(hQR i hi).1]
      exact hband i hi t ((hQR i hi).2 ▸ ht)
    · rw [(hQR i hi).1]
      exact height_columnPoint_mem hK (smoothingCore_subset
        (hspc _ _ (hsgn' i) (hhle i hi t ((hQR i hi).2 ▸ ht))))
    · rw [(hQR i hi).1]
      exact hψ.isInteriorPoint _
    · refine EventuallyEq.trans ?_ (hgerm i hi b).symm
      cases b
      · filter_upwards [hst i hi] with τ hτ
        show Q i (-τ) = _
        rw [(hQR i hi).1, comp_apply, hτ]
      · filter_upwards [hfin i hi] with τ hτ
        show Q i (L i + τ) = _
        rw [(hQR i hi).1, (hQR i hi).2, comp_apply, hτ]
    · rw [(hQR i hi).1, (hQR j hj).1] at e
      rw [(hQR i hi).2] at hs
      rw [(hQR j hj).2] at ht
      have he := column_injective hψ hr.ne' e
      have hij : i = j := by
        by_contra hij
        refine smoothingPoint_ne (hsgn' i) (h i s) (h j t) (he.trans ?_)
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
          first | exact absurd rfl hij | simp [sgn, hne.symm]
      subst hij
      exact ⟨rfl, hinj i hi hs ht (smoothingPoint_injective _ he)⟩
    · rw [(hQR i hi).1] at e
      rw [(hQR i hi).2] at ht
      obtain ⟨i', hi', b, hb1, hb2, hb3, -⟩ :=
        hmeet j hj s hs _ (hspc _ _ (hsgn' i) (hhle i hi t ht)) e.symm
      obtain ⟨rfl, hw⟩ := hinjend i' hi' i hi _ b (hhle i hi t ht) hb3
      refine ⟨b, ?_, hb1, hb2⟩
      have hUi := (hU i hi).le
      cases b
      · show t = 0
        exact hinj i hi ht ⟨le_rfl, hUi⟩ (by rw [hw, h0 i hi]; norm_num [eps])
      · show t = L i
        rw [(hQR i hi).2]
        exact hinj i hi ht ⟨hUi, le_rfl⟩ (by rw [hw, hU1 i hi]; norm_num [eps])
  obtain ⟨T, hT, hTe⟩ := (hr'.isValid hP).exists_tangle
  rw [hr'.freePoints_eq, Tangle.freePoints_cutPieces hcut] at hTe
  have hq : ∀ p : T.End, ∃ q : α.End, α.endPoint q = T.endPoint p := fun p =>
    hTe.subset (mem_range_self p)
  choose q hq using hq
  refine ⟨⟨T, fun p => α.state (q p)⟩, ?_, ?_⟩
  · show T.support = _
    rw [hT, hr'.support_eq, columnPiece_eq]
    have harcs : (⋃ i ∈ R, Q i '' Icc 0 (L i)) =
        columnPoint ψ c r '' (smoothingModelA ∩ smoothingCore) := by
      have key : ∀ i ∈ R, Q i '' Icc 0 (L i) =
          columnArc ψ c r (sgn i) '' Icc (-(3 / 4)) (3 / 4) := fun i hi => by
        rw [(hQR i hi).1, (hQR i hi).2, image_comp, himg i hi]
      rw [iUnion₂_congr key, smoothingModelA_core, image_union, image_image, image_image,
        hR, biUnion_pair]
      simp only [sgn, if_true, hne.symm, if_false]
      exact union_comm _ _
    rw [harcs]
    refine subset_antisymm ?_ ?_
    · rintro z (hz | ⟨p, hp, rfl⟩)
      · obtain ⟨j, hj, s, hs, rfl⟩ := mem_iUnion₂.1 hz
        rcases hα.1.subset (hsuppR j s hs) with hk | ⟨p, hp, e⟩
        · exact .inl hk
        by_cases hc : p ∈ smoothingCore
        · obtain ⟨i, -, b, -, -, -, e'⟩ := hmeet j hj s hs p hc
            (congrArg Bundle.TotalSpace.proj e.symm)
          exact .inr ⟨_, ⟨smoothingPoint_mem_modelA (hsgn' i) (hepsle b),
            smoothingCore_subset (hspc _ _ (hsgn' i) (hepsle b))⟩, e'.symm⟩
        · exact .inr ⟨p, (crossingModel_diff_core.subset ⟨hp, hc⟩).1, e⟩
      · exact .inr ⟨p, ⟨hp.1, smoothingCore_subset hp.2⟩, rfl⟩
    · have hold : ∀ z ∈ α.support, z ∉ columnPoint ψ c r '' (crossingModel ∩ smoothingCore) →
          z ∈ ⋃ i ∈ Rᶜ, P.piece i '' Icc 0 (P.len i) := fun z hz hn => by
        rw [← hPs] at hz
        obtain ⟨i, hi⟩ := mem_iUnion.1
            (hz.resolve_left fun h => (mem_iUnion.1 h).elim fun k _ => k.elim)
        exact mem_iUnion₂.2 ⟨i, fun hiR => hn ((hRimg z).1 ⟨i, hiR, hi⟩), hi⟩
      rintro z (hz | ⟨p, hp, rfl⟩)
      · refine .inl (hold z (hα.1.symm.subset (.inl hz)) ?_)
        rintro ⟨p, hp, rfl⟩
        exact hdisjK.notMem_of_mem_left (mem_image_of_mem _ hz)
          (mem_image_of_mem _ (smoothingCore_subset hp.2))
      · by_cases hc : p ∈ smoothingCore
        · exact .inr ⟨p, ⟨hp.1, hc⟩, rfl⟩
        · have hp' := (crossingModel_diff_core.symm.subset ⟨hp, hc⟩).1
          refine .inl (hold _ (hα.1.symm.subset (.inr (mem_image_of_mem _ hp'))) ?_)
          rintro ⟨p', hp'', e⟩
          exact hc (column_injective hψ hr.ne' (congrArg Bundle.TotalSpace.proj e) ▸ hp''.2)
  · rw [← hα.2]
    ext x
    simp only [StatedTangle.statedEnds, mem_range]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨q p, by rw [hq]⟩
    · rintro ⟨p', rfl⟩
      obtain ⟨p, hp⟩ := hTe.symm.subset (mem_range_self p')
      refine ⟨p, ?_⟩
      have : q p = p' := α.endPoint_injective (by rw [hq, hp])
      show ((T.endPoint p).proj, α.state (q p)) = _
      rw [this, hp]

end Canon.Skein

end
