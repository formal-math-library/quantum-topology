import Canon.Other.Proofs.Lemmas.Skein.Slide.SlideValue
import Canon.Other.Proofs.Lemmas.Skein.Slide.ThreadValue
import Canon.Other.Proofs.Lemmas.Skein.Slide.TurnValue

/-!
# The value of a slide among the components of a link

Two components of a link lie in a plumbing as the pair `x₂` above `x₁`, the others away from it.
A link with the sum `x₃` in place of `x₂`, turned once backwards there, has the same bracket
threaded with the Kirby colour on every component.

## Main results

* `Canon.FramedLink.exists_two_others`: the components other than two given ones as a link.
* `Canon.Skein.Slide.threadValue_slideBand_eq`
* `Canon.Skein.Slide.threadValue_slideBand_even_eq`: the same for the Kirby colour of even colours.
-/

noncomputable section

open Set Function Polynomial Module
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The components other than `i` and `j` form a link, numbered behind these two. -/
theorem FramedLink.exists_two_others (L : FramedLink I M) {i j : Fin L.numComponents}
    (hij : i ≠ j) :
    ∃ (S : FramedLink I M) (f : Fin (2 + S.numComponents) ≃ Fin L.numComponents),
      f (Fin.castAdd _ 0) = i ∧ f (Fin.castAdd _ 1) = j ∧
      (∀ c, f (Fin.natAdd 2 c) ≠ i ∧ f (Fin.natAdd 2 c) ≠ j) ∧
      ∀ c, S.band c = L.band (f (Fin.natAdd 2 c)) := by
  classical
  let κ := Fintype.equivFin {k : Fin L.numComponents // k ≠ i ∧ k ≠ j}
  let S : FramedLink I M :=
    ⟨Fintype.card {k : Fin L.numComponents // k ≠ i ∧ k ≠ j}, fun c => L.band (κ.symm c),
      ⟨fun c => L.isFramedLinkBand.smooth _, fun c => L.isFramedLinkBand.periodic _,
        fun c c' s t h =>
            ⟨κ.symm.injective (Subtype.ext (L.isFramedLinkBand.injective _ _ s t h).1),
          (L.isFramedLinkBand.injective _ _ s t h).2⟩,
        fun c => L.isFramedLinkBand.independent _⟩⟩
  let f : Fin (2 + S.numComponents) → Fin L.numComponents :=
    Fin.addCases ![i, j] fun c => κ.symm c
  have hf : Bijective f := by
    refine ⟨fun a b hab => ?_, fun k => ?_⟩
    · induction a using Fin.addCases with
      | left a => induction b using Fin.addCases with
        | left b =>
          simp only [f, Fin.addCases_left] at hab
          fin_cases a <;> fin_cases b <;> simp_all [Ne.symm hij]
        | right b =>
          simp only [f, Fin.addCases_left, Fin.addCases_right] at hab
          obtain ⟨h₁, h₂⟩ := (κ.symm b).2
          fin_cases a
          · exact absurd hab.symm h₁
          · exact absurd hab.symm h₂
      | right a => induction b using Fin.addCases with
        | left b =>
          simp only [f, Fin.addCases_left, Fin.addCases_right] at hab
          obtain ⟨h₁, h₂⟩ := (κ.symm a).2
          fin_cases b
          · exact absurd hab h₁
          · exact absurd hab h₂
        | right b =>
          simp only [f, Fin.addCases_right] at hab
          rw [κ.symm.injective (Subtype.ext hab)]
    · by_cases hi : k = i
      · exact ⟨Fin.castAdd _ 0, by simp [f, hi]⟩
      · by_cases hj : k = j
        · exact ⟨Fin.castAdd _ 1, by simp [f, hj]⟩
        · exact ⟨Fin.natAdd _ (κ ⟨k, hi, hj⟩), by simp [f]⟩
  refine ⟨S, Equiv.ofBijective f hf, by simp [f], by simp [f], fun c => ?_, fun c => ?_⟩
  · simpa [f] using (κ.symm c).2
  · show L.band (κ.symm c) = _
    simp [f]

namespace Skein.Slide

open SkeinModule Torus SpaceBracket FrameParity WritheForm

variable {R : Type*} [CommRing R] {A : Rˣ}
  {Ψ : punctured × openUnitInterval → EuclideanSpace ℝ (Fin 3)}

/-- A link with components `i`, `j` on a plumbed pair threads as the pair beside the others. -/
private theorem threadEach_eq_pair_union
    (hΨ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ Ψ) (hinj : Injective Ψ)
    (himm : ∀ x, Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) Ψ x))
    (γ δ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured)
    (L S : FramedLink (𝓡 3) E3) (f : Fin (2 + S.numComponents) ≃ Fin L.numComponents)
    (h₀ : L.band (f (Fin.castAdd _ 0)) =
      (plumbedPair hΨ hinj himm γ δ).band (Fin.castAdd 1 (0 : Fin 1)))
    (h₁ : L.band (f (Fin.castAdd _ 1)) =
      (plumbedPair hΨ hinj himm γ δ).band (Fin.natAdd 1 (0 : Fin 1)))
    (hS : ∀ c, S.band c = L.band (f (Fin.natAdd 2 c)))
    (hd : Disjoint (plumbedPair hΨ hinj himm γ δ).image S.image)
    (P : Fin L.numComponents → R[X]) :
    threadEach (standardOrientation 3) A L P =
      threadEach (standardOrientation 3) A ((plumbedPair hΨ hinj himm γ δ).union S hd)
        (Fin.append ![P (f (Fin.castAdd _ 0)), P (f (Fin.castAdd _ 1))]
          fun c => P (f (Fin.natAdd 2 c))) := by
  have h := threadEach_of_band_eq (o := standardOrientation 3) (A := A) (K' := L)
    (K := (plumbedPair hΨ hinj himm γ δ).union S hd) f (fun _ => false) (fun c t => ?_)
    (fun c => P (f c))
  · refine Eq.trans ?_ (h.trans (congrArg _ (funext fun c => ?_)))
    · exact congrArg _ (funext fun c => (congrArg P (f.apply_symm_apply c)).symm)
    · change Fin (2 + S.numComponents) at c
      induction c using Fin.addCases with
      | left c => exact Eq.trans (by fin_cases c <;> rfl) (Fin.append_left _ _ c).symm
      | right c =>
        exact (Fin.append_right (m := 2) (n := S.numComponents) ![_, _]
          (fun c => P (f (Fin.natAdd 2 c))) c).symm
  · show L.band (f c) t =
      Fin.append (plumbedPair hΨ hinj himm γ δ).band S.band c t
    induction c using Fin.addCases with
    | left c =>
      refine Eq.trans ?_ (congrFun (Fin.append_left (m := 2) (n := S.numComponents)
        (plumbedPair hΨ hinj himm γ δ).band S.band c) t).symm
      fin_cases c
      · exact congrFun h₀ t
      · exact congrFun h₁ t
    | right c =>
      exact ((congrFun (Fin.append_right _ _ c) t).trans (congrFun (hS c) t)).symm

/-- The lower band of a pair depends on the lower curve alone. -/
private lemma plumbedPair_band_lower
    (hΨ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ Ψ) (hinj : Injective Ψ)
    (himm : ∀ x, Injective (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) Ψ x))
    (γ γ' δ : SimpleClosedCurve ((𝓡 1).prod (𝓡 1)) punctured) :
    (plumbedPair hΨ hinj himm γ δ).band (Fin.natAdd 1 (0 : Fin 1)) =
      (plumbedPair hΨ hinj himm γ' δ).band (Fin.natAdd 1 (0 : Fin 1)) := rfl

/-- A colour `Ω` that on the core of a plumbing slides every colour in its own expansion keeps the
bracket under the slide, when every component is threaded with it. -/
private theorem threadValue_slideBand_eq_of_band [Nontrivial R]
    (hΨ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ Ψ) (hinj : Injective Ψ)
    (ho : IsOrientationPreserving (thickeningOrientation puncturedOrientation)
      (standardOrientation 3) Ψ)
    (V : TopologicalSpace.Opens E3) (hV : Disjoint (range Ψ) V) (L : FramedLink (𝓡 3) E3)
    {i j : Fin L.numComponents} (hij : i ≠ j)
    (hi : L.band i = (plumbedPair hΨ hinj ho.injective_mfderiv x₂ x₁).band
      (Fin.castAdd 1 (0 : Fin 1)))
    (hj : L.band j = (plumbedPair hΨ hinj ho.injective_mfderiv x₂ x₁).band
      (Fin.natAdd 1 (0 : Fin 1)))
    (hrest : ∀ k, k ≠ i → k ≠ j → range (L.curve k) ⊆ V)
    {L₃ L' : FramedLink (𝓡 3) E3} (e₃ : Fin L.numComponents ≃ Fin L₃.numComponents)
    (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (h₃i : L₃.band (e₃ i) = (plumbedPair hΨ hinj ho.injective_mfderiv x₃ x₁).band
      (Fin.castAdd 1 (0 : Fin 1)))
    (h₃ : ∀ k, k ≠ i → L₃.band (e₃ k) = L.band k)
    (hturn : ∀ (P : Fin L.numComponents → R[X]) (m : ℤ), P i = Chebyshev.S R m →
      threadValue A L' (P ∘ e.symm) =
        (((((-1 : Rˣ) ^ m) * A ^ (m * m + 2 * m)) ^ (-1 : ℤ) : Rˣ) : R) *
          threadValue A L₃ (P ∘ e₃.symm))
    (Ω : R[X]) {n : ℕ} (w : Fin n → R) (m : Fin n → ℕ)
    (hΩ : Ω = ∑ a, w a • Chebyshev.S R (m a : ℤ))
    (hband : ∀ (a : Fin n) (S : FramedLink (𝓡 3) E3) (_ : S.image ⊆ V)
      (Pₛ : Fin S.numComponents → R[X])
      (hd₃ : Disjoint (plumbedPair hΨ hinj ho.injective_mfderiv x₃ x₁).image S.image)
      (hd₂ : Disjoint (plumbedPair hΨ hinj ho.injective_mfderiv x₂ x₁).image S.image),
      spaceBracket A (threadEach (standardOrientation 3) A
          ((plumbedPair hΨ hinj ho.injective_mfderiv x₃ x₁).union S hd₃)
          (Fin.append ![Chebyshev.S R (m a : ℤ), Ω] Pₛ)) =
        twistValue A (m a) * spaceBracket A (threadEach (standardOrientation 3) A
          ((plumbedPair hΨ hinj ho.injective_mfderiv x₂ x₁).union S hd₂)
          (Fin.append ![Chebyshev.S R (m a : ℤ), Ω] Pₛ))) :
    threadValue A L' (fun _ => Ω) = threadValue A L (fun _ => Ω) := by
  classical
  obtain ⟨S, f, hfi, hfj, hf, hS⟩ := L.exists_two_others hij
  have hSV : S.image ⊆ V := fun p hp => by
    obtain ⟨c, t, rfl⟩ := FramedLink.mem_image.1 hp
    refine hrest _ (hf c).1 (hf c).2 ⟨t, ?_⟩
    show (L.band (f (Fin.natAdd 2 c)) t).proj = (S.band c t).proj
    rw [hS]
  have hd : ∀ γ, Disjoint (plumbedPair hΨ hinj ho.injective_mfderiv γ x₁).image S.image :=
    fun γ => hV.mono (image_plumbedPair_subset hΨ hinj ho.injective_mfderiv γ x₁) hSV
  -- one colour at a time on the sliding component
  have key : ∀ a : Fin n,
      threadValue A L' (update (fun _ => Ω) i (Chebyshev.S R (m a : ℤ)) ∘ e.symm) =
        threadValue A L (update (fun _ => Ω) i (Chebyshev.S R (m a : ℤ))) := by
    intro a
    set P : Fin L.numComponents → R[X] := update (fun _ => Ω) i (Chebyshev.S R (m a : ℤ))
    refine (hturn P (m a) (update_self i _ _)).trans ?_
    rw [← SpaceBracket.spaceBracket_threadEach, ← SpaceBracket.spaceBracket_threadEach,
      threadEach_eq_pair_union hΨ hinj ho.injective_mfderiv x₃ x₁ L₃ S (f.trans e₃)
        (by rw [Equiv.trans_apply, hfi, h₃i])
        (by rw [Equiv.trans_apply, hfj, h₃ j hij.symm, hj]; exact plumbedPair_band_lower ..)
        (fun c => (hS c).trans (h₃ _ (hf c).1).symm) (hd x₃) (P ∘ e₃.symm),
      threadEach_eq_pair_union hΨ hinj ho.injective_mfderiv x₂ x₁ L S f (by rw [hfi, hi])
        (by rw [hfj, hj]) hS (hd x₂) P]
    simp only [comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    rw [show P (f (Fin.castAdd _ 0)) = Chebyshev.S R (m a : ℤ) by rw [hfi]; exact update_self ..,
      show P (f (Fin.castAdd _ 1)) = Ω by rw [hfj]; exact update_of_ne hij.symm _ _,
      hband a S hSV _ (hd x₃) (hd x₂), ← mul_assoc]
    convert one_mul _ using 2
    rw [zpow_neg_one, show twistValue A (m a) =
      ((((-1 : Rˣ) ^ (m a : ℤ)) * A ^ ((m a : ℤ) * m a + 2 * m a) : Rˣ) : R) by
        rw [show (m a : ℤ) * m a + 2 * m a = ((m a ^ 2 + 2 * m a : ℕ) : ℤ) by push_cast; ring,
          zpow_natCast, zpow_natCast]
        simp [twistValue], Units.inv_mul]
  rcases n with _ | n
  · have h0 : ∀ (N : FramedLink (𝓡 3) E3) (c : Fin N.numComponents),
        threadValue A N (fun _ => (0 : R[X])) = 0 := fun N c =>
      Finset.sum_eq_zero fun k hk => absurd (Fintype.mem_piFinset.1 hk c) (by simp)
    rw [show Ω = 0 by simp [hΩ], h0 L i, h0 L' (e i)]
  -- expand the colour of the sliding component
  let Q : Fin L.numComponents → Fin (n + 1) → R[X] := fun c a =>
    if c = i then Chebyshev.S R (m a : ℤ) else Ω
  let wc : Fin L.numComponents → Fin (n + 1) → R := fun c a =>
    if c = i then w a else if a = 0 then 1 else 0
  have hsum : (fun _ : Fin L.numComponents => Ω) = fun c => ∑ a, wc c a • Q c a :=
    funext fun c => by
      by_cases hc : c = i
      · simp only [wc, Q, if_pos hc, hΩ]
      · simp [wc, Q, if_neg hc]
  have hsum' : (fun _ : Fin L'.numComponents => Ω) =
      fun c => ∑ a, wc (e.symm c) a • Q (e.symm c) a := funext fun c => congrFun hsum (e.symm c)
  rw [hsum', threadValue_sum, hsum, threadValue_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl _)) _ _ fun g => ?_
  have hQ : (fun c => Q c (g (e c))) =
      update (fun _ => Ω) i (Chebyshev.S R (m (g (e i)) : ℤ)) :=
    funext fun c => by
      rcases eq_or_ne c i with rfl | hc
      · simp [Q]
      · simp [Q, update_of_ne hc, if_neg hc]
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, id_eq, Equiv.symm_symm, comp_apply]
  rw [hQ, ← key (g (e i)), ← hQ, ← e.prod_comp]
  simp only [Equiv.symm_apply_apply]
  simp [comp_def]


/-- **The slide keeps the Kirby bracket**: if components `i`, `j` of a link are the pair `x₂` above
`x₁` of a plumbing and the others are away from it, the component `x₃` with one backward turn in
place of `x₂` gives the same bracket threaded with the Kirby colour. -/
theorem threadValue_slideBand_eq [Nontrivial R]
    (hΨ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ Ψ) (hinj : Injective Ψ)
    (ho : IsOrientationPreserving (thickeningOrientation puncturedOrientation)
      (standardOrientation 3) Ψ)
    (V : TopologicalSpace.Opens E3) (hV : Disjoint (range Ψ) V) (L : FramedLink (𝓡 3) E3)
    {i j : Fin L.numComponents} (hij : i ≠ j)
    (hi : L.band i = (plumbedPair hΨ hinj ho.injective_mfderiv x₂ x₁).band
      (Fin.castAdd 1 (0 : Fin 1)))
    (hj : L.band j = (plumbedPair hΨ hinj ho.injective_mfderiv x₂ x₁).band
      (Fin.natAdd 1 (0 : Fin 1)))
    (hrest : ∀ k, k ≠ i → k ≠ j → range (L.curve k) ⊆ V)
    {L₃ L' : FramedLink (𝓡 3) E3} (e₃ : Fin L.numComponents ≃ Fin L₃.numComponents)
    (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (h₃i : L₃.band (e₃ i) = (plumbedPair hΨ hinj ho.injective_mfderiv x₃ x₁).band
      (Fin.castAdd 1 (0 : Fin 1)))
    (h₃ : ∀ k, k ≠ i → L₃.band (e₃ k) = L.band k)
    (hturn : ∀ (P : Fin L.numComponents → R[X]) (m : ℤ), P i = Chebyshev.S R m →
      threadValue A L' (P ∘ e.symm) =
        (((((-1 : Rˣ) ^ m) * A ^ (m * m + 2 * m)) ^ (-1 : ℤ) : Rˣ) : R) *
          threadValue A L₃ (P ∘ e₃.symm))
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    {r : ℕ} (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1) (hrr : ∀ x : R, (r : R) * x = 0 → x = 0) :
    threadValue A L' (fun _ => kirbyPolynomial A r) =
      threadValue A L (fun _ => kirbyPolynomial A r) := by
  refine threadValue_slideBand_eq_of_band hΨ hinj ho V hV L hij hi hj hrest e₃ e h₃i h₃ hturn _
    (fun a : Fin (r - 1) => kirbyWeight (A⁻¹ ^ 2) 1 (a : ℕ)) (fun a => (a : ℕ)) ?_
    fun a S hSV Pₛ => spaceBracket_threadEach_plumbedPair_band hΨ hinj ho S V hSV hV Pₛ hreg hr
      hA hrr a
  rw [kirbyPolynomial, ← Fin.sum_univ_eq_sum_range]

/-- **The slide keeps the bracket of even colours**: the same for the Kirby colour of even
colours at `A ^ (2 r) = 1`, `r = 2 M + 1`. -/
theorem threadValue_slideBand_even_eq [Nontrivial R]
    (hΨ : ContMDiff (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ)) (𝓡 3) ∞ Ψ) (hinj : Injective Ψ)
    (ho : IsOrientationPreserving (thickeningOrientation puncturedOrientation)
      (standardOrientation 3) Ψ)
    (V : TopologicalSpace.Opens E3) (hV : Disjoint (range Ψ) V) (L : FramedLink (𝓡 3) E3)
    {i j : Fin L.numComponents} (hij : i ≠ j)
    (hi : L.band i = (plumbedPair hΨ hinj ho.injective_mfderiv x₂ x₁).band
      (Fin.castAdd 1 (0 : Fin 1)))
    (hj : L.band j = (plumbedPair hΨ hinj ho.injective_mfderiv x₂ x₁).band
      (Fin.natAdd 1 (0 : Fin 1)))
    (hrest : ∀ k, k ≠ i → k ≠ j → range (L.curve k) ⊆ V)
    {L₃ L' : FramedLink (𝓡 3) E3} (e₃ : Fin L.numComponents ≃ Fin L₃.numComponents)
    (e : Fin L.numComponents ≃ Fin L'.numComponents)
    (h₃i : L₃.band (e₃ i) = (plumbedPair hΨ hinj ho.injective_mfderiv x₃ x₁).band
      (Fin.castAdd 1 (0 : Fin 1)))
    (h₃ : ∀ k, k ≠ i → L₃.band (e₃ k) = L.band k)
    (hturn : ∀ (P : Fin L.numComponents → R[X]) (m : ℤ), P i = Chebyshev.S R m →
      threadValue A L' (P ∘ e.symm) =
        (((((-1 : Rˣ) ^ m) * A ^ (m * m + 2 * m)) ^ (-1 : ℤ) : Rˣ) : R) *
          threadValue A L₃ (P ∘ e₃.symm))
    (hreg : ∀ x : R, (((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R)) * x = 0 → x = 0)
    (h2 : ∀ x : R, 2 * x = 0 → x = 0) {M : ℕ} (hA : A ^ (2 * (2 * M + 1)) = 1)
    (hrr : ∀ x : R, ((2 * M + 1 : ℕ) : R) * x = 0 → x = 0) :
    threadValue A L' (fun _ => ProductToSum.evenKirbyColour A M) =
      threadValue A L (fun _ => ProductToSum.evenKirbyColour A M) := by
  refine threadValue_slideBand_eq_of_band hΨ hinj ho V hV L hij hi hj hrest e₃ e h₃i h₃ hturn _
    (fun a : Fin M => ProductToSum.circleWeight A (2 * ((a : ℕ) : ℤ))) (fun a => 2 * (a : ℕ)) ?_
    fun a S hSV Pₛ => spaceBracket_threadEach_plumbedPair_band_even hΨ hinj ho S V hSV hV Pₛ hreg
      h2 hA hrr a
  simp only [ProductToSum.evenKirbyColour, ← smul_eq_C_mul, Nat.cast_mul, Nat.cast_ofNat,
    ← Fin.sum_univ_eq_sum_range]

end Skein.Slide

end Canon

end
