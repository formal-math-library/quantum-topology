import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.InteriorPush

/-!
# Isotopy invariants of links in the interior

A function of framed links that is invariant under isotopies through the interior of a manifold
with boundary extends from the links in the interior to an isotopy invariant of all framed links:
push a link inward.
-/

noncomputable section

open Set Bundle Function
open scoped Manifold ContDiff

namespace Canon.FramedLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- An inward family applied to a framed link gives a framed link at each time. -/
def inwardMap {g : ℝ → M → M} (hg : IsInwardFamily I g) (s : ℝ) (L : FramedLink I M) :
    FramedLink I M :=
  (isSmoothFamily_map L hg.contMDiff hg.injective hg.immersed).member s

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- At time zero an inward family does nothing to framed points. -/
lemma tangentMap_inwardFamily_zero {g : ℝ → M → M} (hg : IsInwardFamily I g)
    (x : TangentBundle I M) : tangentMap I I (g 0) x = x := by
  rw [show g 0 = id from funext hg.map_zero, tangentMap_id, id]

variable {X : Type*}

/-- `f` takes equal values on the ends of an isotopy that runs through the interior. -/
def IsInteriorInvariant (f : FramedLink I M → X) : Prop :=
  ∀ (L L' : FramedLink I M) (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (r : Fin L.numComponents → Bool) (Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M),
    IsSmoothFamily Φ → (∀ i p, I.IsInteriorPoint (Φ i p).proj) →
    (∀ i t, Φ i (0, t) = L.band i t) →
    (∀ i t, Φ i (1, t) = L'.band (e i) (if r i then -t else t)) → f L = f L'

variable [T2Space M] {f : FramedLink I M → X}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Over the times of `[0, 1]` a family of links covers only the image of a compact square. -/
lemma IsSmoothFamily.proj_mem_square {n : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle I M}
    (h : IsSmoothFamily Φ) (i : Fin n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    (Φ i (u, t)).proj ∈ ⋃ j, (fun p => (Φ j p).proj) '' (Icc 0 1 ×ˢ Icc 0 1) := by
  refine mem_iUnion.2 ⟨i, (u, Int.fract t),
    ⟨hu, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
  have := ((h.2 u).periodic i).int_mul ⌊t⌋ (Int.fract t)
  rw [mul_one, Int.fract_add_floor] at this
  exact congrArg TotalSpace.proj this.symm

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- That image is compact. -/
lemma IsSmoothFamily.isCompact_square {n : ℕ} {Φ : Fin n → ℝ × ℝ → TangentBundle I M}
    (h : IsSmoothFamily Φ) :
    IsCompact (⋃ j, (fun p => (Φ j p).proj) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
  isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image
    ((FiberBundle.continuous_proj E _).comp (h.1 i).continuous)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- An isotopy pushed by one member of an inward family runs through the interior. -/
lemma IsInteriorInvariant.eq_inwardMap (hf : IsInteriorInvariant f) {g : ℝ → M → M}
    (hg : IsInwardFamily I g) {L L' : FramedLink I M}
    (e : Fin L.numComponents ≃ Fin L'.numComponents) (r : Fin L.numComponents → Bool)
    {Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M} (hΦ : IsSmoothFamily Φ)
    (hint : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, I.IsInteriorPoint (g 1 (Φ i (u, t)).proj))
    (h0 : ∀ i t, Φ i (0, t) = L.band i t)
    (h1 : ∀ i t, Φ i (1, t) = L'.band (e i) (if r i then -t else t)) :
    f (inwardMap hg 1 L) = f (inwardMap hg 1 L') :=
  hf _ _ e r (fun i p => tangentMap I I (g 1) (Φ i (Real.smoothTransition p.1, p.2)))
    ⟨fun i => ((hg.contMDiff_apply 1).contMDiff_tangentMap le_rfl).comp
        ((hΦ.1 i).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
          contDiff_snd).contMDiff),
      fun u => (hΦ.2 (Real.smoothTransition u)).map (hg.contMDiff_apply 1) (hg.injective 1)
        (hg.immersed 1)⟩
    (fun i p => hint i _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ _)
    (fun i t => by
      simp only [Real.smoothTransition.zero]
      exact congrArg (tangentMap I I (g 1)) (h0 i t))
    (fun i t => by
      simp only [Real.smoothTransition.one]
      exact congrArg (tangentMap I I (g 1)) (h1 i t))

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A link in the interior may be pushed further without changing the value. -/
lemma IsInteriorInvariant.inwardMap_eq_self (hf : IsInteriorInvariant f) {g : ℝ → M → M}
    (hg : IsInwardFamily I g) {L : FramedLink I M}
    (hL : ∀ i t, I.IsInteriorPoint (L.curve i t)) : f L = f (inwardMap hg 1 L) :=
  hf _ _ (Equiv.refl _) (fun _ => false) (fun i p => tangentMap I I (g p.1) (L.band i p.2))
    (isSmoothFamily_map L hg.contMDiff hg.injective hg.immersed)
    (fun i p => hg.isInteriorPoint p.1 (hL i p.2))
    (fun _ _ => tangentMap_inwardFamily_zero hg _) fun _ _ => rfl

/-- Two inward pushes of one link into the interior have the same value. -/
lemma IsInteriorInvariant.inwardMap_eq (hf : IsInteriorInvariant f) {g g' : ℝ → M → M}
    (hg : IsInwardFamily I g) (hg' : IsInwardFamily I g') {L : FramedLink I M}
    (hL : ∀ i t, I.IsInteriorPoint (g 1 (L.curve i t)))
    (hL' : ∀ i t, I.IsInteriorPoint (g' 1 (L.curve i t))) :
    f (inwardMap hg 1 L) = f (inwardMap hg' 1 L) := by
  have hF := fun {k : ℝ → M → M} (hk : IsInwardFamily I k) =>
    isSmoothFamily_map L hk.contMDiff hk.injective hk.immersed
  obtain ⟨h, hh, hint⟩ := exists_inward_family (I := I)
    ((hF hg).isCompact_square.union (hF hg').isCompact_square)
  have key : ∀ {k : ℝ → M → M} (hk : IsInwardFamily I k),
      (∀ i t, I.IsInteriorPoint (k 1 (L.curve i t))) →
      (∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, I.IsInteriorPoint (h 1 (k u (L.curve i t)))) →
      f (inwardMap hh 1 L) = f (inwardMap hk 1 L) := fun {k} hk h1 hk' =>
    (hf.eq_inwardMap hh (L := L) (L' := inwardMap hk 1 L) (Equiv.refl _) (fun _ => false) (hF hk) hk'
      (fun i t => tangentMap_inwardFamily_zero hk _) fun _ _ => rfl).trans
      (hf.inwardMap_eq_self hh h1).symm
  exact (key hg hL fun i u hu t =>
      hint 1 one_ne_zero _ (.inl ((hF hg).proj_mem_square i hu t))).symm.trans
    (key hg' hL' fun i u hu t => hint 1 one_ne_zero _ (.inr ((hF hg').proj_mem_square i hu t)))

/-- A function of links invariant under isotopies through the interior extends, from the links in
the interior, to a function of all links that is invariant under isotopy. -/
theorem IsInteriorInvariant.exists_extension (hf : IsInteriorInvariant f) :
    ∃ f' : FramedLink I M → X, (∀ L L', L.IsIsotopic L' → f' L = f' L') ∧
      ∀ L : FramedLink I M, (∀ i t, I.IsInteriorPoint (L.curve i t)) → f' L = f L := by
  have hpush : ∀ L : FramedLink I M, ∃ g : ℝ → M → M, IsInwardFamily I g ∧
      ∀ i t, I.IsInteriorPoint (g 1 (L.curve i t)) := fun L => by
    obtain ⟨g, hg, hgK⟩ := exists_inward_family (I := I) (isSmoothFamily_const L).isCompact_square
    exact ⟨g, hg, fun i t => hgK 1 one_ne_zero _
      ((isSmoothFamily_const L).proj_mem_square i (u := 0) ⟨le_rfl, zero_le_one⟩ t)⟩
  choose g hg hgL using hpush
  refine ⟨fun L => f (inwardMap (hg L) 1 L), fun L L' h => ?_,
    fun L hL => (hf.inwardMap_eq_self (hg L) hL).symm⟩
  induction h with
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel L L' h =>
    obtain ⟨e, r, Φ, hsm, hband, h0, h1⟩ := h
    have hΦ : IsSmoothFamily Φ := ⟨hsm, hband⟩
    obtain ⟨k, hk, hkK⟩ := exists_inward_family (I := I) hΦ.isCompact_square
    have hmem : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, I.IsInteriorPoint (k 1 (Φ i (u, t)).proj) :=
      fun i u hu t => hkK 1 one_ne_zero _ (hΦ.proj_mem_square i hu t)
    refine ((hf.inwardMap_eq (hg L) hk (hgL L) fun i t => ?_).trans
      (hf.eq_inwardMap hk e r hΦ hmem h0 h1)).trans (hf.inwardMap_eq hk (hg L') (fun j t => ?_)
        (hgL L'))
    · simpa only [h0, FramedLink.curve] using hmem i 0 ⟨le_rfl, zero_le_one⟩ t
    · obtain ⟨i, rfl⟩ := e.surjective j
      have := hmem i 1 ⟨zero_le_one, le_rfl⟩ (if r i then -t else t)
      rw [h1] at this
      cases hr : r i <;> simp_all [FramedLink.curve]

end Canon.FramedLink

end
