import Canon.Other.Proofs.Lemmas.Skein.ParallelCopies.Interpolation
import Canon.Other.Proofs.Skein.SkeinModule.Lift
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Parallel copies are unique up to isotopy

In a Hausdorff manifold two choices of the same numbers of parallel copies of the components of a
framed link are isotopic, whatever bands and heights are used. So the skein threading a polynomial
along a framed link does not depend on them.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- A band with the framed curve as its central longitude is a constant family of bands. -/
theorem IsSmoothBand.isBandFamily {e : ℝ × ℝ → M} {δ : ℝ} (h : IsSmoothBand I e δ)
    {b : ℝ → TangentBundle I M} (hb : ∀ t, b t = bandLongitude I e 0 t) :
    IsStripFamily I b fun z : ℝ × ℝ × ℝ => e z.2 := by
  refine ⟨h.smooth.comp contDiff_snd.contMDiff, fun _ s => h.periodic s,
    fun u t => (congrArg Bundle.TotalSpace.proj (hb t)).symm, fun u t => ?_⟩
  have hc := ((h.smooth.mdifferentiableAt (by simp)).hasMFDerivAt).comp (0 : ℝ)
    (((hasFDerivAt_const t (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))).hasMFDerivAt)
  refine Eq.trans ?_ (congrArg (fun p : TangentBundle I M => (p.2 : E)) (hb t)).symm
  rw [curveVelocity, show (fun s => e (t, s)) = e ∘ fun s => (t, id s) from rfl, hc.mfderiv]
  rfl

namespace FramedLink

/-- On fixed disjoint bands the heights may be moved as long as their order on each band is
kept. -/
theorem isIsotopic_heights {n : ℕ} {e : Fin n → ℝ × ℝ → M} {δ : ℝ}
    (he : ∀ c, IsSmoothBand I (e c) δ)
    (hd : ∀ c c' t t' s s', |s| ≤ δ → |s'| ≤ δ → e c (t, s) = e c' (t', s') → c = c')
    {L L' : FramedLink I M} (σ : Fin L.numComponents ≃ Fin L'.numComponents)
    {κ : Fin L.numComponents → Fin n} {x y : Fin L.numComponents → ℝ}
    (hx : ∀ i j, κ i = κ j → x i = x j → i = j)
    (hxy : ∀ i j, κ i = κ j → x i < x j → y i < y j)
    (hxδ : ∀ j, |x j| < δ) (hyδ : ∀ j, |y j| < δ)
    (hL : ∀ j t, L.band j t = bandLongitude I (e (κ j)) (x j) t)
    (hL' : ∀ j t, L'.band (σ j) t = bandLongitude I (e (κ j)) (y j) t) : L.IsIsotopic L' := by
  set z : ℝ → Fin L.numComponents → ℝ := fun a j =>
    (1 - Real.smoothTransition a) * x j + Real.smoothTransition a * y j
  have hz : ∀ a i j, κ i = κ j → x i < x j → z a i < z a j := by
    intro a i j hc hlt
    have h0 := Real.smoothTransition.nonneg a
    rcases eq_or_lt_of_le (Real.smoothTransition.le_one a) with h1 | h1
    · simp only [z, h1]; linarith [hxy i j hc hlt]
    · simp only [z]
      nlinarith [hxy i j hc hlt, mul_lt_mul_of_pos_left hlt (sub_pos.2 h1)]
  refine .rel _ _ ⟨σ, fun _ => false, fun j p => bandLongitude I (e (κ j)) (z p.1 j) p.2,
    fun j => ?_, fun a => isFramedLinkBand_bandLongitude (κ := κ) (x := z a) he hd (fun i j hc h => ?_) fun j => ?_,
    fun j t => by simp [z, hL], fun j t => by simp [z, hL']⟩
  · have hV : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
        fun p : ℝ × ℝ => (⟨p, ((0, 1) : ℝ × ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
      contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
    have hp : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => (p.2, z p.1 j) :=
      (contDiff_snd.prodMk ((((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)
        ).mul contDiff_const)).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
          contDiff_const))).contMDiff
    exact ((((he (κ j)).smooth.contMDiff_tangentMap (m := ∞) le_rfl).comp hV).comp hp)
  · by_contra hij
    rcases lt_trichotomy (x i) (x j) with hlt | heq | hlt
    · exact (hz a i j hc hlt).ne h
    · exact hij (hx i j hc heq)
    · exact (hz a j i hc.symm hlt).ne h.symm
  · have h0 := Real.smoothTransition.nonneg a
    have h1 := Real.smoothTransition.le_one a
    obtain ⟨a₁, a₂⟩ := abs_lt.1 (hxδ j)
    obtain ⟨b₁, b₂⟩ := abs_lt.1 (hyδ j)
    rw [abs_lt]
    rcases eq_or_lt_of_le h1 with h1 | h1
    · simp only [z, h1]; constructor <;> linarith
    · simp only [z]
      constructor <;> nlinarith [mul_lt_mul_of_pos_left a₁ (sub_pos.2 h1),
        mul_lt_mul_of_pos_left a₂ (sub_pos.2 h1), mul_le_mul_of_nonneg_left b₁.le h0,
        mul_le_mul_of_nonneg_left b₂.le h0]

/-- The copies of each component may be numbered by increasing height. -/
theorem exists_sorted {n N : ℕ} {i : Fin n → ℕ} (f : Fin N ≃ (c : Fin n) × Fin (i c))
    {x : Fin N → ℝ} (hx : ∀ j j', (f j).1 = (f j').1 → x j = x j' → j = j') :
    ∃ g : Fin N ≃ (c : Fin n) × Fin (i c), (∀ j, (g j).1 = (f j).1) ∧
      ∀ c (k l : Fin (i c)), k < l → x (g.symm ⟨c, k⟩) < x (g.symm ⟨c, l⟩) := by
  let v : ∀ c, Fin (i c) → ℝ := fun c k => x (f.symm ⟨c, k⟩)
  refine ⟨f.trans (Equiv.sigmaCongrRight fun c => (Tuple.sort (v c)).symm), fun j => rfl,
    fun c k l hkl => ?_⟩
  show v c (Tuple.sort (v c) k) < v c (Tuple.sort (v c) l)
  refine lt_of_le_of_ne (Tuple.monotone_sort (v c) hkl.le) fun e => hkl.ne ?_
  have := hx _ _ (by simp) e
  simpa using this

variable [T2Space M]

/-- Parallel copies of a framed link, in the same numbers, are isotopic. -/
theorem IsParallelCopies.isIsotopic {K L L' : FramedLink I M} {i : Fin K.numComponents → ℕ}
    (h : K.IsParallelCopies i L) (h' : K.IsParallelCopies i L') : L.IsIsotopic L' := by
  obtain ⟨e, δ, he, hd, hK, f, x, hx, hxδ, hL⟩ := h
  obtain ⟨e', δ', he', hd', hK', f', x', hx', hxδ', hL'⟩ := h'
  obtain ⟨g, hg, hgs⟩ := exists_sorted f hx
  obtain ⟨g', hg', hgs'⟩ := exists_sorted f' hx'
  rcases Nat.eq_zero_or_pos L.numComponents with h0 | hpos
  · have h0' : L'.numComponents = 0 := by
      simpa [h0] using (Fintype.card_congr (g'.trans g.symm) :)
    exact .rel _ _ (.of_band_eq (finCongr (h0.trans h0'.symm)) (fun _ => false)
      fun j => absurd j.2 (by simp [h0]))
  have hδ : 0 < δ := (abs_nonneg _).trans_lt (hxδ ⟨0, hpos⟩)
  have hδ' : 0 < δ' := (abs_nonneg _).trans_lt
    (hxδ' ((g.trans g'.symm) ⟨0, hpos⟩))
  choose G hG η hη hη' using fun c =>
    IsStripFamily.exists_family ((he c).isBandFamily (hK c)) ((he' c).isBandFamily (hK' c))
  obtain ⟨ε, hε, hεw⟩ := K.exists_width hG
  obtain ⟨ρ, hρ, hρη⟩ : ∃ ρ > 0, ∀ c, ρ ≤ η c := by
    have : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ c, ρ ≤ η c :=
      eventually_all.2 fun c => nhdsWithin_le_nhds (Iic_mem_nhds (hη c))
    obtain ⟨ρ, hρ, hρ'⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨ρ, hρ', hρ⟩
  set d := min (min ε ρ) (min δ δ') / δ with hddef
  have hd0 : 0 < d := div_pos (lt_min (lt_min hε hρ) (lt_min hδ hδ')) hδ
  set y : Fin L.numComponents → ℝ := fun j => d * x j with hydef
  have hy : ∀ j, |y j| < min (min ε ρ) (min δ δ') := fun j => by
    rw [hydef]
    simp only [abs_mul, abs_of_pos hd0]
    calc d * |x j| < d * δ := mul_lt_mul_of_pos_left (hxδ j) hd0
      _ = _ := div_mul_cancel₀ _ hδ.ne'
  simp only [lt_min_iff] at hy
  set κ : Fin L.numComponents → Fin K.numComponents := fun j => (g j).1
  have hκ : ∀ j, (f j).1 = κ j := fun j => (hg j).symm
  have hxκ : ∀ a b, κ a = κ b → x a = x b → a = b := fun a b hc =>
    hx a b (by rw [hκ, hκ, hc])
  have hyκ : ∀ a b, κ a = κ b → y a = y b → a = b := fun a b hc hab =>
    hxκ a b hc (mul_left_cancel₀ hd0.ne' hab)
  let M₁ : FramedLink I M := ⟨L.numComponents, fun j t => bandLongitude I (e (κ j)) (y j) t,
    isFramedLinkBand_bandLongitude he hd hyκ fun j => (hy j).2.1⟩
  let M₂ : FramedLink I M := ⟨L.numComponents, fun j t => bandLongitude I (e' (κ j)) (y j) t,
    isFramedLinkBand_bandLongitude he' hd' hyκ fun j => (hy j).2.2⟩
  have s1 : L.IsIsotopic M₁ := isIsotopic_heights he hd (Equiv.refl _) hxκ
    (fun a b _ hab => mul_lt_mul_of_pos_left hab hd0) hxδ (fun j => (hy j).2.1)
    (fun j t => by rw [hL, hκ]) fun j t => rfl
  have hnear : ∀ j t (u : ℝ) (e₀ : ℝ × ℝ → M),
      (∀ c t s, |s| < η c → c = κ j → G c (u, t, s) = e₀ (t, s)) →
      bandLongitude I (fun p => G (κ j) (u, p)) (y j) t = bandLongitude I e₀ (y j) t := by
    intro j t u e₀ h
    have hlt : |y j| < η (κ j) := lt_of_lt_of_le (hy j).1.2 (hρη _)
    have hev : (fun p : ℝ × ℝ => G (κ j) (u, p)) =ᶠ[𝓝 (t, y j)] e₀ := by
      filter_upwards [(isOpen_lt (by fun_prop : Continuous fun p : ℝ × ℝ => |p.2|)
        continuous_const).mem_nhds (show |((t, y j) : ℝ × ℝ).2| < η (κ j) from hlt)] with p hp
      exact h _ p.1 p.2 hp rfl
    refine Bundle.TotalSpace.ext hev.eq_of_nhds ?_
    show HEq (mfderiv 𝓘(ℝ, ℝ × ℝ) I _ (t, y j) ((0, 1) : ℝ × ℝ))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I _ (t, y j) ((0, 1) : ℝ × ℝ))
    rw [hev.mfderiv_eq]
    rfl
  have s2 : M₁.IsIsotopic M₂ := K.isIsotopic_bandLongitude hG hεw (Equiv.refl _) hyκ
    (fun j => (hy j).1.1)
    (fun j t => (hnear j t 0 (e (κ j)) fun c t s hs hc => hc ▸ (hη' c t s hs).1).symm)
    fun j t => (hnear j t 1 (e' (κ j)) fun c t s hs hc => hc ▸ (hη' c t s hs).2).symm
  let σ := g.trans g'.symm
  have hσ : ∀ j, (f' (σ j)).1 = κ j := fun j => by
    rw [← hg', show g' (σ j) = g j from g'.apply_symm_apply _]
  have s3 : M₂.IsIsotopic L' := isIsotopic_heights he' hd' σ hyκ (y := fun j => x' (σ j))
    (fun a b hc hab => ?_) (fun j => (hy j).2.2) (fun j => hxδ' _) (fun j t => rfl)
    fun j t => by rw [hL', hσ]
  · exact .trans _ _ _ s1 (.trans _ _ _ s2 s3)
  · have hab' : x a < x b := lt_of_mul_lt_mul_left hab hd0.le
    obtain ⟨⟨c, k⟩, rfl⟩ := g.symm.surjective a
    obtain ⟨⟨c', l⟩, rfl⟩ := g.symm.surjective b
    obtain rfl : c = c' := by simpa [κ] using hc
    have hkl : k < l := by
      rcases lt_trichotomy k l with h | rfl | h
      · exact h
      · exact absurd hab' (lt_irrefl _)
      · exact absurd hab' (lt_asymm (hgs c l k h))
    simpa [σ] using hgs' c k l hkl

end FramedLink

namespace SkeinModule

variable [FiniteDimensional ℝ E] [T2Space M] {R : Type*} [CommRing R]

/-- In a Hausdorff manifold at most one skein is obtained by threading a polynomial along a framed
link. -/
theorem IsThreading.unique {o : ManifoldOrientation I M} {A : Rˣ} {P : Polynomial R}
    {K : FramedLink I M} {x y : SkeinModule o R A} (hx : IsThreading o A P K x)
    (hy : IsThreading o A P K y) : x = y := by
  obtain ⟨L, hL, rfl⟩ := hx
  obtain ⟨L', hL', rfl⟩ := hy
  exact Finset.sum_congr rfl fun i _ =>
    congrArg _ (mk_eq_mk_of_isIsotopic ((hL i).isIsotopic (hL' i)))

end SkeinModule

end Canon

end
