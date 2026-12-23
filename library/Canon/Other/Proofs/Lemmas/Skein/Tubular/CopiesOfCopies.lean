import Canon.Other.Proofs.Lemmas.Skein.Threading.Union
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Threading

/-!
# Parallel copies of parallel copies

Parallel copies of parallel copies of a framed link are parallel copies of the link: each band of a
copy may be taken inside the band of its component. Hence threading a polynomial along each copy is
threading, along each component, the product of the polynomials of its copies.

## Main results

* `Canon.FramedLink.IsParallelCopies.exists_copies`
* `Canon.SkeinModule.threadEach_sum`
* `Canon.SkeinModule.threadEach_eq_prod_of_copies`
* `Canon.SkeinModule.exists_threadEach_eq_prod`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- The longitudes of a band moved across itself are longitudes of the band. -/
lemma bandLongitude_shift {e : ℝ × ℝ → M} (he : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ e) (a u t : ℝ) :
    bandLongitude I (fun p => e (p + (0, a))) u t = bandLongitude I e (u + a) t := by
  have hp : ((t, u) : ℝ × ℝ) + (0, a) = (t, u + a) := by simp
  have htr : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p + (0, a)) (t, u)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
    ((hasFDerivAt_id (t, u)).add_const _).hasMFDerivAt
  have hc := ((he.mdifferentiableAt (by simp) (x := (t, u) + ((0 : ℝ), a))).hasMFDerivAt).comp
    (t, u) htr
  refine Bundle.TotalSpace.ext (congrArg e hp) (heq_of_eq ?_)
  show mfderiv 𝓘(ℝ, ℝ × ℝ) I (e ∘ fun p => p + (0, a)) (t, u) ((0, 1) : ℝ × ℝ) =
    mfderiv 𝓘(ℝ, ℝ × ℝ) I e (t, u + a) ((0, 1) : ℝ × ℝ)
  rw [hc.mfderiv, hp]
  rfl

omit [IsManifold I ∞ M] in
/-- A narrow band inside an embedded band is embedded. -/
lemma IsSmoothBand.shift {e : ℝ × ℝ → M} {δ ε a : ℝ} (h : IsSmoothBand I e δ) (hε : 0 < ε)
    (ha : |a| + ε ≤ δ) : IsSmoothBand I (fun p => e (p + (0, a))) ε := by
  have hb : ∀ s, |s| ≤ ε → |s + a| ≤ δ := fun s hs =>
    (abs_add_le _ _).trans (by linarith)
  have hp : ∀ t s : ℝ, ((t, s) : ℝ × ℝ) + (0, a) = (t, s + a) := fun t s => by simp
  refine ⟨hε, h.smooth.comp (contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const)),
    fun s t => ?_, fun t t' s s' hs hs' heq => ?_, fun t s hs => ?_⟩
  · show e (_ + _) = e (_ + _)
    rw [hp, hp]
    exact h.periodic (s + a) t
  · rw [hp, hp] at heq
    obtain ⟨h1, h2⟩ := h.injective t t' _ _ (hb s hs) (hb s' hs') heq
    exact ⟨add_right_cancel h1, h2⟩
  · have htr : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => p + (0, a)) (t, s)
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
      ((hasFDerivAt_id (t, s)).add_const _).hasMFDerivAt
    have hc := ((h.smooth.mdifferentiableAt
        (by simp) (x := (t, s) + ((0 : ℝ), a))).hasMFDerivAt).comp
      (t, s) htr
    show Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (e ∘ fun p => p + (0, a)) (t, s))
    rw [hc.mfderiv, hp]
    exact h.immersion t _ (hb s hs)

namespace FramedLink

/-- Parallel copies of parallel copies are parallel copies, with the multiplicities of the copies
of each component added. -/
theorem IsParallelCopies.exists_copies {K L : FramedLink I M} {i : Fin K.numComponents → ℕ}
    (h : K.IsParallelCopies i L) :
    ∃ f : Fin L.numComponents → Fin K.numComponents,
      (∀ c, (Finset.univ.filter fun x => f x = c).card = i c) ∧
      ∀ j : Fin L.numComponents → ℕ, ∃ N : FramedLink I M, L.IsParallelCopies j N ∧
        K.IsParallelCopies (fun c => ∑ x ∈ Finset.univ.filter (fun x => f x = c), j x) N := by
  classical
  obtain ⟨e, δ, he, hd, hK, f₀, s, hs, hsδ, hL⟩ := h
  set f : Fin L.numComponents → Fin K.numComponents := fun x => (f₀ x).1 with hf
  refine ⟨f, fun c => ?_, fun j => ?_⟩
  · rw [← Fintype.card_subtype, ← Fintype.card_fin (i c)]
    exact Fintype.card_congr ((f₀.subtypeEquiv fun x => Iff.rfl).trans
      (Equiv.sigmaSubtype (β := fun c => Fin (i c)) c))
  -- the room between the copies
  obtain ⟨η, hη, hroom, hgap⟩ : ∃ η > 0, (∀ x, |s x| + η < δ) ∧
      ∀ x y, f x = f y → x ≠ y → 2 * η < |s x - s y| := by
    let T : Finset ℝ := {1} ∪ (Finset.univ.image fun x => (δ - |s x|) / 2) ∪
      ((Finset.univ.filter fun p : Fin L.numComponents × Fin L.numComponents =>
        f p.1 = f p.2 ∧ p.1 ≠ p.2).image fun p => |s p.1 - s p.2| / 4)
    have hT : T.Nonempty := ⟨1, by simp [T]⟩
    have hpos : ∀ u ∈ T, 0 < u := fun u hu => by
      simp only [T, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hu
      rcases hu with (rfl | ⟨x, rfl⟩) | ⟨p, ⟨hp, hne⟩, rfl⟩
      · exact one_pos
      · linarith [hsδ x]
      · have : s p.1 ≠ s p.2 := fun h' => hne (hs _ _ hp h')
        have := abs_pos.2 (sub_ne_zero.2 this)
        linarith
    refine ⟨T.min' hT, hpos _ (T.min'_mem hT), fun x => ?_, fun x y hxy hne => ?_⟩
    · have := T.min'_le ((δ - |s x|) / 2) (by simp [T])
      linarith [hsδ x]
    · have := T.min'_le (|s x - s y| / 4) (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨(x, y), by simp [hxy, hne], rfl⟩))
      have := hpos _ (T.min'_mem hT)
      linarith
  let u : (Σ x, Fin (j x)) → ℝ := fun p => η * (p.2 : ℕ) / ((j p.1 : ℕ) + 1)
  have hu : ∀ p, |u p| < η := fun p => by
    have hp : ((p.2 : ℕ) : ℝ) + 1 ≤ (j p.1 : ℕ) := by exact_mod_cast p.2.2
    have h1 : (0 : ℝ) ≤ (p.2 : ℕ) := Nat.cast_nonneg _
    rw [abs_of_nonneg (by positivity), div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith) hη
  have hu' : ∀ x (k k' : Fin (j x)), u ⟨x, k⟩ = u ⟨x, k'⟩ → k = k' := fun x k k' hk => by
    simp only [u] at hk
    have h0 : ((j x : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    rw [div_left_inj' h0, mul_right_inj' hη.ne'] at hk
    exact Fin.ext (by exact_mod_cast hk)
  have hsub : ∀ x, IsSmoothBand I (fun p => e (f x) (p + (0, s x))) η := fun x =>
    (he (f x)).shift hη (hroom x).le
  have hsubd : ∀ x y t t' a b, |a| ≤ η → |b| ≤ η →
      e (f x) ((t, a) + (0, s x)) = e (f y) ((t', b) + (0, s y)) → x = y := by
    intro x y t t' a b ha hb hab
    simp only [Prod.mk_add_mk, add_zero] at hab
    have hax : |a + s x| ≤ δ := (abs_add_le _ _).trans (by linarith [hroom x])
    have hby : |b + s y| ≤ δ := (abs_add_le _ _).trans (by linarith [hroom y])
    have hc := hd _ _ _ _ _ _ hax hby hab
    rw [← hc] at hab
    obtain ⟨hst, -⟩ := (he _).injective _ _ _ _ hax hby hab
    by_contra hne
    have := hgap x y hc hne
    rw [show s x - s y = b - a by linarith] at this
    linarith [abs_sub b a]
  let σ : Fin (∑ x, j x) ≃ Σ x, Fin (j x) := finSigmaFinEquiv.symm
  have hinj : ∀ q q', (σ q).1 = (σ q').1 → u (σ q) = u (σ q') → q = q' := fun q q' hq hs' => by
    apply σ.injective
    generalize σ q = p at hq hs' ⊢
    generalize σ q' = p' at hq hs' ⊢
    obtain ⟨x, k⟩ := p
    obtain ⟨x', k'⟩ := p'
    obtain rfl : x = x' := hq
    exact congrArg _ (hu' x k k' hs')
  let N : FramedLink I M := ⟨∑ x, j x,
    fun q t => bandLongitude I (fun p => e (f (σ q).1) (p + (0, s (σ q).1))) (u (σ q)) t,
    isFramedLinkBand_bandLongitude (e := fun x p => e (f x) (p + (0, s x)))
      (κ := fun q => (σ q).1) (x := fun q => u (σ q)) hsub hsubd hinj
      fun q => hu _⟩
  have hband : ∀ q t, N.band q t = bandLongitude I (e (f (σ q).1)) (u (σ q) + s (σ q).1) t :=
    fun q t => bandLongitude_shift (he _).smooth _ _ _
  refine ⟨N, ⟨fun x p => e (f x) (p + (0, s x)), η, hsub, hsubd, fun x t => ?_, σ,
    fun q => u (σ q), hinj, fun q => hu _, fun q t => rfl⟩, ?_⟩
  · rw [bandLongitude_shift (he _).smooth, zero_add]
    exact hL x t
  let τ₁ : (Σ x, Fin (j x)) ≃ Σ c, Σ x : {x // f x = c}, Fin (j x.1) :=
    { toFun := fun p => ⟨f p.1, ⟨p.1, rfl⟩, p.2⟩
      invFun := fun p => ⟨p.2.1.1, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨c, ⟨x, rfl⟩, k⟩; rfl }
  let τ := τ₁.trans (Equiv.sigmaCongrRight fun c => Fintype.equivFinOfCardEq
    (n := ∑ x ∈ Finset.univ.filter (fun x => f x = c), j x) (by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      exact (Finset.sum_subtype _ (fun x => by simp) j).symm))
  have hτ : ∀ p, (τ p).1 = f p.1 := fun p => rfl
  refine ⟨e, δ, he, hd, hK, σ.trans τ, fun q => u (σ q) + s (σ q).1, fun q q' hq hs' => ?_,
    fun q => (abs_add_le _ _).trans_lt (by linarith [hroom (σ q).1, hu (σ q)]), fun q t => ?_⟩
  · have hq' : f (σ q).1 = f (σ q').1 := hq
    have hs'' : u (σ q) + s (σ q).1 = u (σ q') + s (σ q').1 := hs'
    by_cases hne : (σ q).1 = (σ q').1
    · exact hinj q q' hne (by rw [hne] at hs''; exact add_right_cancel hs'')
    · have := hgap _ _ hq' hne
      rw [show s (σ q).1 - s (σ q').1 = u (σ q') - u (σ q) by linarith] at this
      linarith [abs_sub (u (σ q')) (u (σ q)), hu (σ q), hu (σ q')]
  · rw [hband, Equiv.trans_apply, hτ]

end FramedLink

namespace SkeinModule

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] {o : ManifoldOrientation I M}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- The sum that threads polynomials may run over any exponents that include theirs. -/
theorem threadEach_eq_sum_of_subset (K : FramedLink I M) (P : Fin K.numComponents → Polynomial R)
    {s : Fin K.numComponents → Finset ℕ} (hP : ∀ c, (P c).support ⊆ s c) :
    threadEach o A K P =
      ∑ i ∈ Fintype.piFinset s, (∏ c, (P c).coeff (i c)) • mk o R A (K.parallel i) :=
  Finset.sum_subset (Fintype.piFinset_subset _ _ hP) fun i _ hn => by
    simp only [Fintype.mem_piFinset, Polynomial.mem_support_iff, not_forall, not_not] at hn
    obtain ⟨c, hc⟩ := hn
    rw [Finset.prod_eq_zero (Finset.mem_univ c) hc, zero_smul]

/-- Threading is additive in the polynomial on one component. -/
theorem threadEach_update_add (K : FramedLink I M) (P : Fin K.numComponents → Polynomial R)
    (c₀ : Fin K.numComponents) (p q : Polynomial R) :
    threadEach o A K (update P c₀ (p + q)) =
      threadEach o A K (update P c₀ p) + threadEach o A K (update P c₀ q) := by
  classical
  let s : Fin K.numComponents → Finset ℕ := fun c =>
    (P c).support ∪ p.support ∪ q.support ∪ (p + q).support
  have hs : ∀ r : Polynomial R, r.support ⊆ p.support ∪ q.support ∪ (p + q).support →
      ∀ c, (update P c₀ r c).support ⊆ s c := fun r hr c => by
    rcases eq_or_ne c c₀ with rfl | hc
    · rw [update_self]
      exact hr.trans (by intro x hx; simp only [s, Finset.mem_union] at hx ⊢; tauto)
    · rw [update_of_ne hc]
      intro x hx; simp only [s, Finset.mem_union]; tauto
  rw [threadEach_eq_sum_of_subset K _ (hs _ Finset.subset_union_right),
    threadEach_eq_sum_of_subset K _ (hs p (by intro x hx; simp [hx])),
    threadEach_eq_sum_of_subset K _ (hs q (by intro x hx; simp [hx])), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_smul]
  congr 1
  have h : ∀ r : Polynomial R, ∏ c, (update P c₀ r c).coeff (i c) =
      r.coeff (i c₀) * ∏ c ∈ Finset.univ.erase c₀, (P c).coeff (i c) := fun r => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c₀), update_self]
    congr 1
    exact Finset.prod_congr rfl fun c hc => by rw [update_of_ne (Finset.ne_of_mem_erase hc)]
  rw [h, h, h, Polynomial.coeff_add, add_mul]

/-- Threading is linear in the polynomial on each component. -/
theorem threadEach_sum (K : FramedLink I M) {ι : Fin K.numComponents → Type*}
    [∀ c, Fintype (ι c)] (w : ∀ c, ι c → R) (Q : ∀ c, ι c → Polynomial R) :
    threadEach o A K (fun c => ∑ a, w c a • Q c a) =
      ∑ g : ∀ c, ι c, (∏ c, w c (g c)) • threadEach o A K fun c => Q c (g c) := by
  classical
  let s : Fin K.numComponents → Finset ℕ := fun c =>
    (∑ a, w c a • Q c a).support ∪ Finset.univ.biUnion fun a => (Q c a).support
  rw [threadEach_eq_sum_of_subset K _ (s := s) fun c => Finset.subset_union_left]
  simp only [fun g : ∀ c, ι c => threadEach_eq_sum_of_subset (o := o) (A := A) K (fun c => Q c
      (g c))
    (s := s) fun c => (Finset.subset_biUnion_of_mem
    (fun a => (Q c a).support) (Finset.mem_univ (g c))).trans Finset.subset_union_right,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul, Fintype.prod_sum,
    Finset.sum_smul, Finset.prod_mul_distrib, smul_smul]

/-- Threading a power of the variable along each component gives any parallel copies. -/
theorem threadEach_X_pow {K N : FramedLink I M} {m : Fin K.numComponents → ℕ}
    (h : K.IsParallelCopies m N) :
    threadEach o A K (fun c => Polynomial.X ^ m c) = mk o R A N := by
  classical
  have hs : Fintype.piFinset (fun c => ((Polynomial.X : Polynomial R) ^ m c).support) ⊆ {m} :=
    fun i hi => Finset.mem_singleton.2 <| funext fun c => by
      have := Fintype.mem_piFinset.1 hi c
      simp [Polynomial.coeff_X_pow] at this
      exact this.1
  rw [threadEach, Finset.sum_subset hs fun i _ hn => ?_, Finset.sum_singleton]
  · simp only [Polynomial.coeff_X_pow_self, Finset.prod_const_one, one_smul]
    exact mk_eq_mk_of_isIsotopic ((K.isParallelCopies_parallel m).isIsotopic h)
  · simp only [Fintype.mem_piFinset, Polynomial.mem_support_iff, not_forall, not_not] at hn
    obtain ⟨c, hc⟩ := hn
    rw [Finset.prod_eq_zero (Finset.mem_univ c) hc, zero_smul]

/-- When the parallel copies of the components of `L` are those of their images under `f` in `K`,
threading polynomials along `L` is threading their products over the fibres along `K`, at every
parameter. -/
theorem threadEach_eq_prod_of_copies {K L : FramedLink I M}
    {f : Fin L.numComponents → Fin K.numComponents}
    (hN : ∀ j : Fin L.numComponents → ℕ, ∃ N : FramedLink I M, L.IsParallelCopies j N ∧
      K.IsParallelCopies (fun c => ∑ x ∈ Finset.univ.filter (fun x => f x = c), j x) N)
    (Q : Fin L.numComponents → Polynomial R) :
    threadEach o A L Q =
      threadEach o A K fun c => ∏ x ∈ Finset.univ.filter (fun x => f x = c), Q x := by
  classical
  choose N hLN hKN using hN
  let B : ℕ := Finset.univ.sup (fun x => (Q x).natDegree) + 1
  have hQ : ∀ x, Q x = ∑ n : Fin B, (Q x).coeff n • (Polynomial.X : Polynomial R) ^ (n : ℕ) :=
    fun x => by
      conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (p := Q x) (n := B)
        (Nat.lt_succ_of_le (Finset.le_sup (f := fun x => (Q x).natDegree) (Finset.mem_univ x)))]
      rw [Finset.sum_range]
      simp only [Polynomial.smul_eq_C_mul]
  have hL : threadEach o A L Q = ∑ g : Fin L.numComponents → Fin B,
      (∏ x, (Q x).coeff (g x)) • threadEach o A K
        fun c => Polynomial.X ^ ∑ x ∈ Finset.univ.filter (fun x => f x = c), (g x : ℕ) := by
    conv_lhs => rw [show Q = _ from funext hQ]
    rw [threadEach_sum]
    exact Finset.sum_congr rfl fun g _ => congrArg _
      ((threadEach_X_pow (hLN fun x => (g x : ℕ))).trans (threadEach_X_pow (hKN _)).symm)
  have hK : ∀ c, ∏ x ∈ Finset.univ.filter (fun x => f x = c), Q x =
      ∑ g : {x // f x = c} → Fin B,
        (∏ x, (Q x.1).coeff (g x)) • Polynomial.X ^ ∑ x, (g x : ℕ) := fun c => by
    rw [Finset.prod_subtype _ (p := fun x => f x = c) (fun x => by simp)]
    conv_lhs => enter [2, x]; rw [hQ x.1]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_smul, Finset.prod_pow_eq_pow_sum]
  simp only [hK]
  rw [hL, threadEach_sum]
  refine Fintype.sum_equiv (((Equiv.sigmaFiberEquiv f).symm.arrowCongr (Equiv.refl _)).trans
    (Equiv.piCurry fun _ _ => Fin B)) _ _ fun g => congrArg₂ _ ?_ (congrArg _ (funext fun c => ?_))
  · rw [← (Equiv.sigmaFiberEquiv f).prod_comp, Fintype.prod_sigma]
    rfl
  · rw [Finset.sum_subtype _ (p := fun x => f x = c) (fun x => by simp)]
    rfl

/-- Threading polynomials along parallel copies is threading, along each component, the product
of the polynomials of its copies. -/
theorem exists_threadEach_eq_prod {K L : FramedLink I M} {i : Fin K.numComponents → ℕ}
    (h : K.IsParallelCopies i L) :
    ∃ f : Fin L.numComponents → Fin K.numComponents,
      (∀ c, (Finset.univ.filter fun x => f x = c).card = i c) ∧
      ∀ Q : Fin L.numComponents → Polynomial R, threadEach o A L Q =
        threadEach o A K fun c => ∏ x ∈ Finset.univ.filter (fun x => f x = c), Q x := by
  obtain ⟨f, hf, hN⟩ := h.exists_copies
  exact ⟨f, hf, threadEach_eq_prod_of_copies hN⟩

end SkeinModule

end Canon
