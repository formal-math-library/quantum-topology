/-
Tests for `Canon.Skein.SignTransparentPolynomial`: polynomials transparent up to a sign.
-/
import Canon.Skein.SignTransparentPolynomial
import Canon.Skein.TransparentPolynomial.Sanity
import Canon.Knot.Mod2Intersection.Sanity
import Canon.Lemmas.Skein.BandCoreKnot
import Canon.Lemmas.Skein.BandFamilyEnds
import Canon.Lemmas.Skein.ChebyshevFrobenius.ThreadSpectators
import Canon.Lemmas.Skein.TorusLinkClass
import Canon.Lemmas.Skein.Transparency.ChebyshevSigned
import Canon.Lemmas.Skein.Transparency.IntersectionNumber
import Canon.Lemmas.Manifold.CircleVelocity

/-!
# Tests of the polynomials transparent up to a sign

* For the sign `1` the condition follows from transparency in the sense of
  `Skein.IsTransparent` (`isSignTransparent_one_of_isTransparent`): constants are
  `1`-transparent, and at `ξ = -1` every polynomial is.
* The zero polynomial is `μ`-transparent for both signs, and the `μ`-transparent polynomials
  are closed under sums and scalar multiples.
* A value in the thickened torus: the longitude pushed down across the meridian is an isotopy
  with the mod 2 intersection number `1` (`isMod2IntersectionNumber_pushedBand`), so a
  `μ`-transparent polynomial `p` satisfies `p(K) ∪ K₁ = μ (p(K) ∪ K₂)` for the meridian `K` and
  the longitudes `K₁`, `K₂` above and below it (`thread_bands_eq_of_isSignTransparent`).
* The exponent of the sign is well defined: an isotopy of framed knots as in the definition has
  exactly one mod 2 intersection number with the knot (`existsUnique_isMod2IntersectionNumber`); for
  the pushed longitude it is `1` (`isMod2IntersectionNumber_pushedBand_iff`).
* The examples: if `ξ ^ 4` is an `N`-th root of unity, the Chebyshev polynomial `T_N` is
  `μ`-transparent at `ξ` for the sign `μ = ξ ^ (2 N)` (`isSignTransparent_chebyshev`).
* The polynomial `z = T_1` is `μ`-transparent at `ξ` exactly when `ξ ^ 2 = μ`
  (`isSignTransparent_X_iff`): for the sign `1` at `ξ = 1` and `ξ = -1`, and for the sign `-1` at the
  two square roots of `-1` (`isSignTransparent_neg_one_X`).  There the two sides of the condition at
  the crossing of the meridian and the longitude are opposite (`thread_X_bands_eq_neg`).
* The sign matters: a nonzero constant is not `(-1)`-transparent, at any `ξ`
  (`not_isSignTransparent_neg_one_C`, `isSignTransparent_C_iff`,
  `exists_isSignTransparent_one_not_neg_one`).
-/

noncomputable section

namespace Skein.SignTransparentPolynomialSanity

open scoped Manifold ContDiff
open Polynomial Set
open TransparentPolynomialSanity

section General

/-- **The sign `1`.**  A polynomial that is transparent at `ξ`, in the sense of
`Skein.IsTransparent`, is `1`-transparent at `ξ`: the two ends of an isotopy of framed knots are
isotopic framed knots, and the sign `1 ^ n` is `1` whatever the intersection number. -/
theorem isSignTransparent_one_of_isTransparent {ξ : ℂˣ} {p : ℂ[X]} (h : IsTransparent ξ p) :
    IsSignTransparent 1 ξ p := by
  intro E _ _ H _ I M _ _ _ _ _ o b F K n hdim hb hF hband h1 h2 _ _
  have hb1 : IsBandFamily I (fun _ : Fin 1 => b 1) :=
    hb.reindex (σ := fun _ : Fin 1 => (1 : Fin 3)) (Function.injective_of_subsingleton _)
  have hb2 : IsBandFamily I (fun _ : Fin 1 => b 2) :=
    hb.reindex (σ := fun _ : Fin 1 => (2 : Fin 3)) (Function.injective_of_subsingleton _)
  have hiso := FramedLink.isotopicB_ofSet_of_band_family hF hband
  rw [h1, h2] at hiso
  rw [h E H I M o b _ _ hdim hb (FramedLink.coe_ofSet_bandSet hb1)
    (FramedLink.coe_ofSet_bandSet hb2) hiso, one_pow, Units.val_one, one_smul]

/-- Constants are `1`-transparent. -/
theorem isSignTransparent_one_C (ξ : ℂˣ) (c : ℂ) : IsSignTransparent 1 ξ (C c) :=
  isSignTransparent_one_of_isTransparent (isTransparent_C ξ c)

/-- At `ξ = -1` every polynomial is `1`-transparent. -/
theorem isSignTransparent_one_neg_one (p : ℂ[X]) : IsSignTransparent 1 (-1) p :=
  isSignTransparent_one_of_isTransparent (isTransparent_neg_one p)

/-- The zero polynomial is `μ`-transparent for both signs. -/
theorem isSignTransparent_zero (μ : ℤˣ) (ξ : ℂˣ) : IsSignTransparent μ ξ 0 := by
  intro E _ _ H _ I M _ _ _ _ _ o b F K n _ _ _ _ _ _ _ _
  rw [thread_eq_zero o ξ ![(0 : ℂ[X]), X] ![b 0, b 1] (i := 0) rfl,
    thread_eq_zero o ξ ![(0 : ℂ[X]), X] ![b 0, b 2] (i := 0) rfl, smul_zero]

/-- The sum of two `μ`-transparent polynomials is `μ`-transparent. -/
theorem isSignTransparent_add {μ : ℤˣ} {ξ : ℂˣ} {p q : ℂ[X]} (hp : IsSignTransparent μ ξ p)
    (hq : IsSignTransparent μ ξ q) : IsSignTransparent μ ξ (p + q) := by
  intro E _ _ H _ I M _ _ _ _ _ o b F K n hdim hb hF hband h1 h2 hK hn
  have e : ∀ r : ℂ[X], (![r, X] : Fin 2 → ℂ[X]) = Function.update ![(0 : ℂ[X]), X] 0 r := by
    intro r
    funext i
    fin_cases i <;> simp
  rw [e (p + q), thread_update_add, thread_update_add, ← e p, ← e q,
    hp E H I M o b F K n hdim hb hF hband h1 h2 hK hn,
    hq E H I M o b F K n hdim hb hF hband h1 h2 hK hn, smul_add]

/-- A scalar multiple of a `μ`-transparent polynomial is `μ`-transparent. -/
theorem isSignTransparent_smul {μ : ℤˣ} {ξ : ℂˣ} {p : ℂ[X]} (hp : IsSignTransparent μ ξ p)
    (c : ℂ) : IsSignTransparent μ ξ (c • p) := by
  intro E _ _ H _ I M _ _ _ _ _ o b F K n hdim hb hF hband h1 h2 hK hn
  have e : ∀ r : ℂ[X], (![r, X] : Fin 2 → ℂ[X]) = Function.update ![(0 : ℂ[X]), X] 0 r := by
    intro r
    funext i
    fin_cases i <;> simp
  rw [e (c • p), thread_update_smul, thread_update_smul, ← e p,
    hp E H I M o b F K n hdim hb hF hband h1 h2 hK hn, smul_comm]

end General

/-! ### The exponent of the sign -/

section Exponent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- **The exponent is well defined.**  For three disjoint framed knots `K`, `K₁`, `K₂` of an oriented
3-manifold, with the bands `b 0`, `b 1`, `b 2`, an isotopy of framed knots from `K₁` to `K₂` has
exactly one mod 2 intersection number with `K`. -/
theorem existsUnique_isMod2IntersectionNumber (o : Manifold.Orientation I M)
    (hdim : Module.finrank ℝ E = 3) {b : Fin 3 → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {F : ℝ → ℝ × ℝ → M} (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => F q.1 q.2)
    (hband : ∀ u ∈ Icc (1 : ℝ) 2, IsBandFamily I fun _ : Fin 1 => F u) (h1 : F 1 = b 1)
    (h2 : F 2 = b 2) {K : Knot.Link I M 1} (hK : ∀ x, K 0 x = b 0 (x / (2 * Real.pi), 0)) :
    ∃! n : ZMod 2, Knot.IsMod2IntersectionNumber I (fun x t => F t (x / (2 * Real.pi), 0)) K n := by
  obtain ⟨Φ, -, -, -, h⟩ := exists_push_isMod2IntersectionNumber o hdim hb hF hband h1 h2 hK
  exact ⟨_, h, fun n hn => isMod2IntersectionNumber_unique o hdim (hb.reindex
    (σ := fun _ : Fin 1 => (0 : Fin 3)) (Function.injective_of_subsingleton _)) hK hn h⟩

end Exponent

/-! ### Chebyshev polynomials at roots of unity -/

section Chebyshev

/-- **The Chebyshev polynomials are sign-transparent.**  For `N ≥ 1` and a nonzero complex number `ξ`
such that `ξ ^ 4` is an `N`-th root of unity, the number `ξ ^ (2 N)` is a sign `μ`, and the Chebyshev
polynomial `T_N`, normalised by `T_0 = 2` and `T_1 = z`, is `μ`-transparent at `ξ`. -/
theorem isSignTransparent_chebyshev {ξ : ℂˣ} {N : ℕ} (hN : 0 < N) (hξ : ((ξ : ℂ) ^ 4) ^ N = 1)
    {μ : ℤˣ} (hμ : (ξ : ℂ) ^ (2 * N) = ((μ : ℤ) : ℂ)) :
    IsSignTransparent μ ξ (Chebyshev.C ℂ N) := by
  intro E _ _ H _ I M _ _ _ _ _ o b F K n hdim hb hF hband h1 h2 hK hn
  have hb0 : IsBandFamily I (fun _ : Fin 1 => b 0) :=
    hb.reindex (σ := fun _ : Fin 1 => (0 : Fin 3)) (Function.injective_of_subsingleton _)
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨Φ, hΦ, hfix, htr, hn'⟩ :=
    exists_push_isMod2IntersectionNumber o hdim hb hF hband h1 h2 hK
  -- the pushed isotopy
  let G : ℝ → ℝ × ℝ → M := fun u p => Φ 1 (F u p)
  have hGband : ∀ t ∈ Icc (1 : ℝ) 2, IsBandFamily I fun _ : Fin 1 => G t := fun t ht =>
    (hband t ht).comp_of_injOn (hΦ.contMDiff_apply 1) (hΦ.injective 1 hu1).injOn
      (fun x _ => hΦ.injective_mfderiv 1 hu1 x) fun x hx => by
        obtain ⟨i, s, t', ht', rfl⟩ := hx
        exact (hΦ.isInteriorPoint_apply_iff hu1).2 ((hband t ht).2.2.2.2 i s t' ht')
  have hG1 : ∀ s t, |t| ≤ 1 → G 1 (s, t) = b 1 (s, t) := fun s t ht =>
    (congrArg (fun g : ℝ × ℝ → M => Φ 1 (g (s, t))) h1).trans (hfix 1 0 s t ht)
  have hG2 : ∀ s t, |t| ≤ 1 → G 2 (s, t) = b 2 (s, t) := fun s t ht =>
    (congrArg (fun g : ℝ × ℝ → M => Φ 1 (g (s, t))) h2).trans (hfix 1 1 s t ht)
  -- the threaded band with an end of the pushed isotopy
  have happ : ∀ {α : Type} (x y : α), Fin.append (fun _ : Fin 1 => x)
      (Fin.snoc (α := fun _ => α) Fin.elim0 y) = ![x, y] := by
    intro α x y
    funext i
    fin_cases i <;> rfl
  have hfam : ∀ (i : Fin 2) (g : ℝ × ℝ → M), IsBandFamily I (fun _ : Fin 1 => g) →
      (∀ s t, |t| ≤ 1 → g (s, t) = b i.succ (s, t)) →
      IsBandFamily I (Fin.append (fun _ : Fin 1 => b 0)
        (Fin.snoc (α := fun _ => ℝ × ℝ → M) Fin.elim0 g)) := by
    intro i g hg hgb
    have e : (Fin.snoc (α := fun _ => ℝ × ℝ → M) Fin.elim0 g : Fin 1 → ℝ × ℝ → M) =
        fun _ => g := by
      funext j
      fin_cases j
      rfl
    rw [e]
    refine hb0.append hg (disjoint_left.2 ?_)
    rintro _ ⟨_, s, t, ht, rfl⟩ ⟨_, s', t', ht', h⟩
    exact Fin.succ_ne_zero i
      (hb.2.2.2.1 _ _ _ _ _ _ ht' ht ((hgb s' t' ht').symm.trans h)).1
  have heq := (Transparency.threadFamily_chebyshev_append_snoc hdim o ξ hN hξ
    (b := fun _ : Fin 1 => b 0) (c := Fin.elim0) (F := G) ((hΦ.contMDiff_apply 1).comp hF) hGband
    (hfam 0 _ (hGband 1 ⟨le_rfl, one_le_two⟩) hG1) (hfam 1 _ (hGband 2 ⟨one_le_two, le_rfl⟩) hG2)
    (fun _ _ _ i => i.elim0) fun _ x _ => htr x trivial).2
  -- the number of hits is the intersection number
  have hset : {p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ p.2 ∈ Icc (1 : ℝ) 2 ∧
      ∃ (_ : Fin 1) (y : ℝ), G p.2 (p.1, 0) = b 0 (y, 0)} =
      {p : ℝ × ℝ | p.1 ∈ Ico (0 : ℝ) 1 ∧ p.2 ∈ Icc (1 : ℝ) 2 ∧
        ∃ y : ℝ, Φ 1 (F p.2 (p.1, 0)) = b 0 (y, 0)} := by
    ext p
    exact and_congr_right fun _ => and_congr_right fun _ => exists_const (Fin 1)
  have hP : Fin.append (fun _ : Fin 1 => Chebyshev.C ℂ N) (fun _ : Fin (0 + 1) => X) =
      ![Chebyshev.C ℂ N, X] := by
    funext i
    fin_cases i <;> rfl
  have hcongr : ∀ (g g' : ℝ × ℝ → M), (∀ s t, |t| ≤ 1 → g (s, t) = g' (s, t)) →
      threadFamily o ξ ![Chebyshev.C ℂ N, X] ![b 0, g] =
        threadFamily o ξ ![Chebyshev.C ℂ N, X] ![b 0, g'] := fun g g' h =>
    KCF.thread_congr_of_eqOn (fun i s t ht => by
      fin_cases i
      · rfl
      · exact h s t ht) _
  rw [hset, ← isMod2IntersectionNumber_unique o hdim hb0 hK hn hn', hP, happ, happ, hcongr _ _ hG1,
    hcongr _ _ hG2, hμ] at heq
  rw [heq, ← Int.cast_smul_eq_zsmul ℂ]
  push_cast
  rfl

/-- **A nonzero `(-1)`-transparent polynomial.**  At the two square roots `ξ` of `-1` the polynomial
`z` is `(-1)`-transparent: a framed knot that is moved by an isotopy through another one changes the
element of the skein module by the sign `-1` at each crossing. -/
theorem isSignTransparent_neg_one_X {ξ : ℂˣ} (hξ : (ξ : ℂ) ^ 2 = -1) :
    IsSignTransparent (-1) ξ X := by
  have h := isSignTransparent_chebyshev (ξ := ξ) (μ := -1) one_pos
    (by linear_combination ((ξ : ℂ) ^ 2 - 1) * hξ) (by simpa using hξ)
  rwa [Nat.cast_one, Chebyshev.C_one] at h

end Chebyshev

/-! ### The thickened torus: the longitude pushed across the meridian -/

section Torus

open TorusProductToSum

/-- The longitude of the thickened torus pushed down across the meridian, an isotopy once its
curves at the times of `[1, 2]` are known to be knots (`hL`), has the mod 2 intersection number
`1` with the meridian: the two curves of the torus cross in one point. -/
theorem isMod2IntersectionNumber_torus_longitude
    (K : Knot.Link (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ) 1)
    (hK : ∀ x, K 0 x = ((Circle.exp x, (1 : Circle)), (0 : ℝ)))
    (hL : ∀ t ∈ Icc (1 : ℝ) 2,
      ∃ L : Knot.Link (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ) 1,
        L 0 = fun x => (((1 : Circle), Circle.exp x), 9 - 6 * t)) :
    Knot.IsMod2IntersectionNumber (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (fun x t => (((1 : Circle), Circle.exp x), 9 - 6 * t)) K 1 := by
  have hfst : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × ℝ → ℝ) := contDiff_fst.contMDiff
  have hlin : ContDiff ℝ ∞ fun p : ℝ × ℝ => 9 - 6 * p.2 :=
    contDiff_const.sub (contDiff_const.mul contDiff_snd)
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × ℝ => (((1 : Circle), Circle.exp p.1), 9 - 6 * p.2) :=
    (contMDiff_const.prodMk (contMDiff_circleExp.comp hfst)).prodMk hlin.contMDiff
  have hKf : (K 0 : ℝ → (Circle × Circle) × ℝ) =
      fun y => ((Circle.exp y, (1 : Circle)), (0 : ℝ)) := funext hK
  -- the pushed longitude is an isotopy between the longitudes at the heights `3` and `-3`
  have hiso : Knot.IsKnotIsotopy (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (range fun x : ℝ => (((1 : Circle), Circle.exp x), 9 - 6 * (1 : ℝ)))
      (range fun x : ℝ => (((1 : Circle), Circle.exp x), 9 - 6 * (2 : ℝ)))
      fun x t => (((1 : Circle), Circle.exp x), 9 - 6 * t) :=
    ⟨Knot.contMDiffOn_prod_of_contMDiffOn_self hsm.contMDiffOn, hL, rfl, rfl⟩
  -- the meridian, at the height `0`, is disjoint from both
  have hdisj : Disjoint (range (K 0))
      (range (fun x : ℝ => (((1 : Circle), Circle.exp x), 9 - 6 * (1 : ℝ))) ∪
        range fun x : ℝ => (((1 : Circle), Circle.exp x), 9 - 6 * (2 : ℝ))) := by
    rw [Set.disjoint_left]
    rintro _ ⟨θ, rfl⟩ (⟨x, hx⟩ | ⟨x, hx⟩)
    · rw [hK] at hx
      have h2 : (9 : ℝ) - 6 * 1 = 0 := congrArg Prod.snd hx
      norm_num at h2
    · rw [hK] at hx
      have h2 : (9 : ℝ) - 6 * 2 = 0 := congrArg Prod.snd hx
      norm_num at h2
  have h := Knot.Mod2IntersectionSanity.isMod2IntersectionNumber_of_transverse
    (I := ((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
    (F := fun x t => (((1 : Circle), Circle.exp x), 9 - 6 * t)) (K := K)
    (S := {((0 : ℝ), (3 / 2 : ℝ))}) hiso hdisj ?_ ?_
  · simpa using h
  · -- transversality
    intro x t ht θ hθ v
    have hexp : ∀ y : ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp y
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp y) :=
      fun y => (Manifold.mdifferentiableAt_circleExp y).hasMFDerivAt
    -- the differential of the meridian
    have hKd : HasMFDerivAt 𝓘(ℝ, ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (fun y : ℝ => ((Circle.exp y, (1 : Circle)), (0 : ℝ))) θ
        (((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ).prod 0).prod 0) :=
      ((hexp θ).prodMk (hasMFDerivAt_const (1 : Circle) θ)).prodMk
        (hasMFDerivAt_const (0 : ℝ) θ)
    -- the differential of the pushed longitude
    have hfd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × ℝ → ℝ) (x, t)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) := hasFDerivAt_fst.hasMFDerivAt
    have hld : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun p : ℝ × ℝ => 9 - 6 * p.2) (x, t)
        ((-6 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      have h' := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, t))).const_mul
        (6 : ℝ)).const_sub (9 : ℝ)
      refine HasFDerivAt.hasMFDerivAt (h'.congr_fderiv ?_)
      ext <;> simp
    have hHd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (fun p : ℝ × ℝ => (((1 : Circle), Circle.exp p.1), 9 - 6 * p.2)) (x, t)
        (((0 : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod
          ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp x).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))).prod
          ((-6 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
      ((hasMFDerivAt_const (1 : Circle) (x, t)).prodMk ((hexp x).comp (x, t) hfd)).prodMk hld
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) ((univ : Set ℝ) ×ˢ Icc (1 : ℝ) 2) (x, t) :=
      Knot.uniqueDiffOn_strip.uniqueMDiffOn (x, t) ⟨mem_univ _, ht⟩
    have e1 := hHd.hasMFDerivWithinAt.mfderivWithin hu
    have e2 := hKd.mfderiv
    -- the two velocities span the circle directions
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hfin
      (Manifold.circleExpVelocity_ne_zero θ) v.1.1
    obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hfin
      (Manifold.circleExpVelocity_ne_zero x) v.1.2
    refine ⟨(a, -(v.2) / 6), c, ?_⟩
    have e1' : (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (fun p : ℝ × ℝ => (((1 : Circle), Circle.exp p.1), 9 - 6 * p.2))
        (univ ×ˢ Icc 1 2) (x, t) (a, -(v.2) / 6) :
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) =
        (((0 : EuclideanSpace ℝ (Fin 1)), a • Manifold.circleExpVelocity x),
          (-6 : ℝ) * (-(v.2) / 6)) := by
      have h1 := congrArg (fun L : ℝ × ℝ →L[ℝ]
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ => L (a, -(v.2) / 6)) e1
      refine h1.trans ?_
      refine Prod.ext (Prod.ext rfl ?_) rfl
      exact Manifold.mfderiv_circleExp_apply x a
    have e2' : (mfderiv 𝓘(ℝ, ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (K 0) θ c :
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) =
        ((c • Manifold.circleExpVelocity θ, (0 : EuclideanSpace ℝ (Fin 1))), (0 : ℝ)) := by
      rw [hKf]
      have h1 := congrArg (fun L : ℝ →L[ℝ]
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ => L c) e2
      refine h1.trans ?_
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      exact Manifold.mfderiv_circleExp_apply θ c
    refine (congrArg₂ (fun u w : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ =>
      u + w) e1' e2').trans ?_
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · show (0 : EuclideanSpace ℝ (Fin 1)) + c • Manifold.circleExpVelocity θ = v.1.1
      rw [zero_add]
      exact hc
    · show a • Manifold.circleExpVelocity x + (0 : EuclideanSpace ℝ (Fin 1)) = v.1.2
      rw [add_zero]
      exact ha
    · show (-6 : ℝ) * (-(v.2) / 6) + 0 = v.2
      ring
  · -- the points sent to the meridian
    intro p
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨⟨le_rfl, by positivity⟩, ⟨by norm_num, by norm_num⟩, 0, ?_⟩
      rw [hK]
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · exact Circle.exp_zero
      · exact Circle.exp_zero.symm
      · show (0 : ℝ) = 9 - 6 * (3 / 2)
        norm_num
    · rintro ⟨hx, -, θ, hθ⟩
      rw [hK] at hθ
      have h1 : (1 : Circle) = Circle.exp p.1 := congrArg (fun q => q.1.2) hθ
      have h2 : (0 : ℝ) = 9 - 6 * p.2 := congrArg Prod.snd hθ
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h1.symm
      have hπ := Real.pi_pos
      have hm0 : (m : ℝ) = 0 := by
        have h3 : (0 : ℝ) ≤ m * (2 * Real.pi) := hm ▸ hx.1
        have h4 : (m : ℝ) * (2 * Real.pi) < 2 * Real.pi := hm ▸ hx.2
        have h5 : (-1 : ℝ) < m := by
          by_contra hneg
          have hle : (m : ℝ) ≤ -1 := not_lt.1 hneg
          nlinarith
        have h6 : (m : ℝ) < 1 := by
          by_contra hge
          have hle : (1 : ℝ) ≤ m := not_lt.1 hge
          nlinarith
        have h7 : (-1 : ℤ) < m := by exact_mod_cast h5
        have h8 : m < 1 := by exact_mod_cast h6
        have h9 : m = 0 := by omega
        simp [h9]
      refine Prod.ext ?_ ?_
      · show p.1 = 0
        rw [hm, hm0, zero_mul]
      · show p.2 = 3 / 2
        linarith

/-- The band of the longitude of the thickened torus at the height `9 - 6 u`.  For the times
`1 ≤ u ≤ 2` it moves from the height `3` down to the height `-3`, across the meridian at the
height `0`. -/
def pushedBand (u : ℝ) : ℝ × ℝ → (Circle × Circle) × ℝ :=
  verticalBand (Torus.slopeParam 0 1) (fun _ => 9 - 6 * u) 1

/-- The pushed band is smooth in the time and the point of the plane together. -/
theorem contMDiff_pushedBand :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ × ℝ => pushedBand q.1 q.2 :=
  contMDiff_verticalBand_family (γ := fun q : ℝ × ℝ => Torus.slopeParam 0 1 q.2)
    ((Torus.contMDiff_slopeParam 0 1).comp (contMDiff_iff_contDiff.2 contDiff_snd))
    (h := fun q : ℝ × ℝ => 9 - 6 * q.1) (by fun_prop) (r := fun _ => 1) contDiff_const

/-- At every time the pushed band is an embedded annulus. -/
theorem isBandFamily_pushedBand (u : ℝ) :
    IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => pushedBand u :=
  isBandFamily_verticalBand_const (I := (𝓡 1).prod (𝓡 1))
    (γ := fun _ : Fin 1 => Torus.slopeParam 0 1) (m := fun _ => 9 - 6 * u) (r := fun _ => 1)
    (fun _ => one_pos) (fun _ => Torus.contMDiff_slopeParam _ _)
    (fun _ => Torus.periodic_slopeParam _ _)
    (fun _ t => Torus.mfderiv_slopeParam_ne_zero (Or.inr one_ne_zero) t)
    (fun _ _ _ e => (Torus.slopeParam_eq_iff isCoprime_one_right).1 e)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ _ => BoundarylessManifold.isInteriorPoint)

/-- The pushed band starts at the band of the longitude at the height `3`. -/
theorem pushedBand_one : pushedBand 1 = bands 1 := by
  funext p
  simp only [pushedBand, bands, verticalBand_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  norm_num

/-- The pushed band ends at the band of the longitude at the height `-3`. -/
theorem pushedBand_two : pushedBand 2 = bands 2 := by
  funext p
  simp only [pushedBand, bands, verticalBand_apply, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  norm_num

/-- **The value `1` of the intersection number.**  The core of the pushed band crosses the core
of the band of the meridian once: the mod 2 intersection number of the isotopy and the meridian
is `1`. -/
theorem isMod2IntersectionNumber_pushedBand
    (K : Knot.Link (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ) 1)
    (hK : ∀ x, K 0 x = bands 0 (x / (2 * Real.pi), 0)) :
    Knot.IsMod2IntersectionNumber (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (fun x t => pushedBand t (x / (2 * Real.pi), 0)) K 1 := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have e : (fun x t => pushedBand t (x / (2 * Real.pi), 0)) =
      fun x t : ℝ => (((1 : Circle), Circle.exp x), 9 - 6 * t) := by
    funext x t
    simp only [pushedBand, verticalBand_apply, Torus.slopeParam, Int.cast_zero, Int.cast_one,
      mul_zero, zero_mul, Circle.exp_zero, mul_one, add_zero]
    rw [mul_div_cancel₀ x hpi]
  rw [e]
  refine isMod2IntersectionNumber_torus_longitude K (fun x => ?_) fun t _ => ?_
  · rw [hK]
    simp only [bands, verticalBand_apply, Torus.slopeParam, Matrix.cons_val_zero, Int.cast_zero,
      Int.cast_one, mul_zero, zero_mul, Circle.exp_zero, mul_one, add_zero]
    rw [mul_div_cancel₀ x hpi]
  · -- at every time the core of the pushed band is a knot
    obtain ⟨L, hL⟩ := (isBandFamily_pushedBand t).exists_coreKnot 0
    exact ⟨L, funext fun x => (hL x).trans (congrFun (congrFun e x) t)⟩

/-- **The value at the crossing.**  For a `μ`-transparent polynomial `p`, threaded along the
meridian `K` of the thickened torus, pushing the longitude down across the meridian multiplies
by the sign: `p(K) ∪ K₁ = μ (p(K) ∪ K₂)`, where `K₁` and `K₂` are the longitudes at the heights
`3` and `-3`. -/
theorem thread_bands_eq_of_isSignTransparent {μ : ℤˣ} {ξ : ℂˣ} {p : ℂ[X]}
    (h : IsSignTransparent μ ξ p) :
    threadFamily (thickenedOrientation Surface.torusOrientation) ξ ![p, X] ![bands 0, bands 1] =
      ((μ : ℤˣ) : ℤ) •
        threadFamily (thickenedOrientation Surface.torusOrientation) ξ ![p, X] ![bands 0, bands 2] := by
  obtain ⟨K, hK⟩ := isBandFamily_bands.exists_coreKnot 0
  have hdim : Module.finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) = 3 := by
    simp [Module.finrank_prod]
  have key := h _ _ _ _ (thickenedOrientation Surface.torusOrientation) bands pushedBand K 1 hdim
    isBandFamily_bands contMDiff_pushedBand (fun u _ => isBandFamily_pushedBand u) pushedBand_one
    pushedBand_two hK (isMod2IntersectionNumber_pushedBand K hK)
  have e1 : (1 : ZMod 2).val = 1 := rfl
  rwa [e1, pow_one] at key

/-! ### Constants: the sign matters -/

/-- The framed knot swept out by one of the two bands of the longitude has the class `(0, 1)_T`,
an element of the basis of the skein algebra of the torus. -/
theorem mk_bands_longitude (ξ : ℂˣ) (j : Fin 3) (hj : j ≠ 0) :
    SkeinModule.mk (thickenedOrientation Surface.torusOrientation) ℂ ξ
      (FramedLink.ofSet _ (bandSet fun _ : Fin 1 => bands j)) = torusThreaded ℂ ξ (0, 1) := by
  have e : (fun _ : Fin 1 => bands j) =
      fun _ : Fin 1 => verticalBand (Torus.slopeParam 0 1) (fun _ => ![0, 3, -3] j) 1 := by
    funext i
    fin_cases j
    · exact absurd rfl hj
    · rfl
    · rfl
  rw [e, bandSet_verticalBand_const (fun _ : Fin 1 => Torus.slopeParam 0 1)
    (fun _ => ![0, 3, -3] j) (r := fun _ => 1) (fun _ => one_pos), iUnion_const,
    range_slopeParam_eq_torusCurve]
  exact mk_ofSet_torusCurve_prod_Icc ℂ ξ isCoprime_one_right (by linarith)

/-- **The sign matters.**  A nonzero constant `c` is not `(-1)`-transparent, at any `ξ`: pushing
the longitude across the meridian would give `c [K₁] = -c [K₂]`, but the two longitudes have the
same nonzero class. -/
theorem not_isSignTransparent_neg_one_C (ξ : ℂˣ) {c : ℂ} (hc : c ≠ 0) :
    ¬ IsSignTransparent (-1) ξ (C c) := by
  intro h
  have key := thread_bands_eq_of_isSignTransparent h
  have hb := isBandFamily_bands
  have hb1 : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => bands 1) :=
    hb.reindex (σ := fun _ : Fin 1 => (1 : Fin 3)) (Function.injective_of_subsingleton _)
  have hb2 : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => bands 2) :=
    hb.reindex (σ := fun _ : Fin 1 => (2 : Fin 3)) (Function.injective_of_subsingleton _)
  rw [thread_C_X _ ξ (isBandFamily_pair hb (i := 0) (j := 1) (by decide)) c
      (FramedLink.coe_ofSet_bandSet hb1),
    thread_C_X _ ξ (isBandFamily_pair hb (i := 0) (j := 2) (by decide)) c
      (FramedLink.coe_ofSet_bandSet hb2),
    mk_bands_longitude ξ 1 (by decide), mk_bands_longitude ξ 2 (by decide)] at key
  obtain ⟨co, -, hco⟩ := exists_coord_torusThreaded ℂ ξ
  have h01 : IsRep ((0, 1) : ℤ × ℤ) := Or.inr ⟨rfl, one_pos⟩
  have k := congrArg (co (0, 1)) key
  rw [map_zsmul, map_smul, hco _ _ h01 h01, if_pos rfl, smul_eq_mul, mul_one, Units.val_neg,
    Units.val_one, neg_one_zsmul] at k
  exact hc (by linear_combination k / 2)

/-- A constant polynomial `c` is `μ`-transparent at `ξ` exactly when `μ = 1` or `c = 0`. -/
theorem isSignTransparent_C_iff (μ : ℤˣ) (ξ : ℂˣ) (c : ℂ) :
    IsSignTransparent μ ξ (C c) ↔ μ = 1 ∨ c = 0 := by
  constructor
  · intro h
    rcases Int.units_eq_one_or μ with rfl | rfl
    · exact Or.inl rfl
    · right
      by_contra hc
      exact not_isSignTransparent_neg_one_C ξ hc h
  · rintro (rfl | rfl)
    · exact isSignTransparent_one_C ξ c
    · rw [C_0]
      exact isSignTransparent_zero μ ξ

/-- The two signs give different conditions: the constant `1` is `1`-transparent and not
`(-1)`-transparent, at `ξ = 1` for instance. -/
theorem exists_isSignTransparent_one_not_neg_one :
    ∃ (ξ : ℂˣ) (p : ℂ[X]), IsSignTransparent 1 ξ p ∧ ¬ IsSignTransparent (-1) ξ p :=
  ⟨1, C 1, isSignTransparent_one_C 1 1, not_isSignTransparent_neg_one_C 1 one_ne_zero⟩

/-! ### The polynomial `z` -/

/-- The meridian together with the longitude above it: the class `ξ (1, -1)_T + ξ⁻¹ (1, 1)_T`
of the skein algebra of the torus. -/
theorem thread_X_X_bands_one (ξ : ℂˣ) :
    threadFamily (thickenedOrientation Surface.torusOrientation) ξ ![X, X] ![bands 0, bands 1] =
      (ξ : ℂ) • torusThreaded ℂ ξ (1, -1) + ((ξ⁻¹ : ℂˣ) : ℂ) • torusThreaded ℂ ξ (1, 1) := by
  have hI : (-1 : ℝ) < 1 := by norm_num
  have hXX : (![X, X] : Fin 2 → ℂ[X]) = fun _ => X := by
    funext i
    fin_cases i <;> rfl
  have hp1 := isBandFamily_pair isBandFamily_bands (i := 0) (j := 1) (by decide)
  have e1 : torusCurve (-1) 0 = torusCurve 1 0 := by
    ext x
    simp only [torusCurve, zpow_neg, zpow_one, zpow_zero, mem_range]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z⁻¹, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z⁻¹, by simp⟩
  have c1 : IsCoprime (-1 : ℤ) 1 := isCoprime_one_right
  have c2 : IsCoprime (1 : ℤ) 1 := isCoprime_one_right
  have up := mk_torusCurve_union_of_det_eq_one ℂ ξ (p := 0) (q := 1) (r := -1) (s := 0)
    (by norm_num) (a := 2) (b := 4) (c := -1) (d := 1) (a₀ := -1) (b₀ := 1) (a₁ := -1)
    (b₁ := 1) (by norm_num) hI (by norm_num) hI hI
    (L := FramedLink.ofSet _ (bandSet ![bands 0, bands 1]))
    (L0 := FramedLink.ofSet _ (torusCurve (-1) 1 ×ˢ Icc (-1 : ℝ) 1))
    (Li := FramedLink.ofSet _ (torusCurve 1 1 ×ˢ Icc (-1 : ℝ) 1))
    (by
      rw [FramedLink.coe_ofSet_bandSet hp1, TransparentPolynomialSanity.bandSet_pair 1 (by decide),
        union_comm, e1]
      norm_num)
    (by
      rw [coe_ofSet_torusCurve_prod_Icc c1 hI]
      norm_num)
    (by
      rw [coe_ofSet_torusCurve_prod_Icc c2 hI]
      norm_num)
  rw [hXX, thread_X _ ξ hp1 _ (FramedLink.coe_ofSet_bandSet hp1), up,
    mk_ofSet_torusCurve_prod_Icc ℂ ξ c1 hI, mk_ofSet_torusCurve_prod_Icc ℂ ξ c2 hI]
  have e2 : ((-1 : ℤ), (1 : ℤ)) = -((1 : ℤ), (-1 : ℤ)) := by simp
  rw [e2, torusThreaded_neg]

/-- The meridian together with the longitude below it: the class `ξ (1, 1)_T + ξ⁻¹ (1, -1)_T`
of the skein algebra of the torus, with the two coefficients exchanged. -/
theorem thread_X_X_bands_two (ξ : ℂˣ) :
    threadFamily (thickenedOrientation Surface.torusOrientation) ξ ![X, X] ![bands 0, bands 2] =
      (ξ : ℂ) • torusThreaded ℂ ξ (1, 1) + ((ξ⁻¹ : ℂˣ) : ℂ) • torusThreaded ℂ ξ (1, -1) := by
  have hI : (-1 : ℝ) < 1 := by norm_num
  have hXX : (![X, X] : Fin 2 → ℂ[X]) = fun _ => X := by
    funext i
    fin_cases i <;> rfl
  have hp2 := isBandFamily_pair isBandFamily_bands (i := 0) (j := 2) (by decide)
  have c1 : IsCoprime (1 : ℤ) 1 := isCoprime_one_right
  have c2 : IsCoprime (1 : ℤ) (-1) := isCoprime_one_left
  have down := mk_torusCurve_union_of_det_eq_one ℂ ξ (p := 1) (q := 0) (r := 0) (s := 1)
    (by norm_num) (a := -1) (b := 1) (c := -4) (d := -2) (a₀ := -1) (b₀ := 1) (a₁ := -1)
    (b₁ := 1) hI (by norm_num) (by norm_num) hI hI
    (L := FramedLink.ofSet _ (bandSet ![bands 0, bands 2]))
    (L0 := FramedLink.ofSet _ (torusCurve 1 1 ×ˢ Icc (-1 : ℝ) 1))
    (Li := FramedLink.ofSet _ (torusCurve 1 (-1) ×ˢ Icc (-1 : ℝ) 1))
    (by
      have e3 : (![0, 3, -3] : Fin 3 → ℝ) 2 = -3 := rfl
      rw [FramedLink.coe_ofSet_bandSet hp2,
        TransparentPolynomialSanity.bandSet_pair 2 (by decide), e3]
      norm_num)
    (by
      rw [coe_ofSet_torusCurve_prod_Icc c1 hI]
      norm_num)
    (by
      rw [coe_ofSet_torusCurve_prod_Icc c2 hI]
      norm_num)
  rw [hXX, thread_X _ ξ hp2 _ (FramedLink.coe_ofSet_bandSet hp2), down,
    mk_ofSet_torusCurve_prod_Icc ℂ ξ c1 hI, mk_ofSet_torusCurve_prod_Icc ℂ ξ c2 hI]

/-- **The polynomial `z` and the sign.**  If the polynomial `z` is `μ`-transparent at `ξ`, then
`ξ ^ 2 = μ`.  In the skein algebra of the torus the meridian and the longitude have the products
`ξ (1, -1)_T + ξ⁻¹ (1, 1)_T` and `ξ (1, 1)_T + ξ⁻¹ (1, -1)_T` in the two orders, and the first is
`μ` times the second only if `ξ = μ ξ⁻¹`. -/
theorem sq_eq_of_isSignTransparent_X {μ : ℤˣ} {ξ : ℂˣ} (h : IsSignTransparent μ ξ X) :
    (ξ : ℂ) ^ 2 = (((μ : ℤˣ) : ℤ) : ℂ) := by
  have key := thread_bands_eq_of_isSignTransparent h
  rw [thread_X_X_bands_one, thread_X_X_bands_two] at key
  obtain ⟨co, -, hco⟩ := exists_coord_torusThreaded ℂ ξ
  have h11 : IsRep ((1, 1) : ℤ × ℤ) := Or.inl one_pos
  have h1m : IsRep ((1, -1) : ℤ × ℤ) := Or.inl one_pos
  have hne : ((1, -1) : ℤ × ℤ) ≠ (1, 1) := by decide
  have k := congrArg (co (1, -1)) key
  rw [map_zsmul] at k
  simp only [map_add, map_smul, hco _ _ h1m h1m, hco _ _ h1m h11, if_neg hne, if_true,
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at k
  rw [zsmul_eq_mul] at k
  have hinv : (ξ : ℂ) * ((ξ⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  calc (ξ : ℂ) ^ 2 = (ξ : ℂ) * (ξ : ℂ) := sq _
    _ = (ξ : ℂ) * ((((μ : ℤˣ) : ℤ) : ℂ) * ((ξ⁻¹ : ℂˣ) : ℂ)) := by rw [← k]
    _ = (((μ : ℤˣ) : ℤ) : ℂ) := by linear_combination (((μ : ℤˣ) : ℤ) : ℂ) * hinv

/-- **The polynomial `z`.**  It is `μ`-transparent at `ξ` exactly when `ξ ^ 2 = μ`. -/
theorem isSignTransparent_X_iff (μ : ℤˣ) (ξ : ℂˣ) :
    IsSignTransparent μ ξ X ↔ (ξ : ℂ) ^ 2 = (((μ : ℤˣ) : ℤ) : ℂ) := by
  refine ⟨sq_eq_of_isSignTransparent_X, fun h => ?_⟩
  have hμ : (((μ : ℤˣ) : ℤ) : ℂ) ^ 2 = 1 := by
    rcases Int.units_eq_one_or μ with rfl | rfl <;> norm_num
  have h1 := isSignTransparent_chebyshev (ξ := ξ) (μ := μ) one_pos
    (by rw [pow_one, show (ξ : ℂ) ^ 4 = ((ξ : ℂ) ^ 2) ^ 2 by ring, h, hμ]) (by rwa [mul_one])
  rwa [Nat.cast_one, Chebyshev.C_one] at h1

/-- The polynomial `z` is not `1`-transparent at `ξ` unless `ξ ^ 2 = 1`. -/
theorem not_isSignTransparent_one_X {ξ : ℂˣ} (hξ : (ξ : ℂ) ^ 2 ≠ 1) :
    ¬ IsSignTransparent 1 ξ X := fun h =>
  hξ (by simpa using sq_eq_of_isSignTransparent_X h)

/-- The polynomial `z` is not `(-1)`-transparent at `ξ` unless `ξ ^ 2 = -1`. -/
theorem not_isSignTransparent_neg_one_X {ξ : ℂˣ} (hξ : (ξ : ℂ) ^ 2 ≠ -1) :
    ¬ IsSignTransparent (-1) ξ X := fun h =>
  hξ (by simpa using sq_eq_of_isSignTransparent_X h)

/-- For some nonzero complex number `ξ` the polynomial `z` is not `1`-transparent at `ξ`, while
at `ξ = -1` it is (`isSignTransparent_one_neg_one`): the condition depends on `ξ`. -/
theorem exists_not_isSignTransparent_one_X : ∃ ξ : ℂˣ, ¬ IsSignTransparent 1 ξ X := by
  refine ⟨Units.mk0 2 two_ne_zero, not_isSignTransparent_one_X ?_⟩
  rw [Units.val_mk0]
  norm_num

end Torus

/-! ### The intersection number is `1` only -/

section Uniqueness

/-- **The intersection number at the crossing is `1` only.**  For the longitude of the thickened
torus pushed down across the meridian the residue `0` is no mod 2 intersection number: any map of
the annulus that is homotopic to it relative to the boundary and transversal to the meridian
meets it an odd number of times. -/
theorem eq_one_of_isMod2IntersectionNumber_pushedBand
    {K : Knot.Link (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ) 1}
    (hK : ∀ x, K 0 x = bands 0 (x / (2 * Real.pi), 0)) {n : ZMod 2}
    (h : Knot.IsMod2IntersectionNumber (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (fun x t => pushedBand t (x / (2 * Real.pi), 0)) K n) : n = 1 :=
  isMod2IntersectionNumber_unique (thickenedOrientation Surface.torusOrientation)
    (by simp [Module.finrank_prod]) (isBandFamily_bands.reindex
      (σ := fun _ : Fin 1 => (0 : Fin 3)) (Function.injective_of_subsingleton _)) hK h
    (isMod2IntersectionNumber_pushedBand K hK)

/-- The mod 2 intersection numbers of the pushed longitude with the meridian are exactly the
residue `1`. -/
theorem isMod2IntersectionNumber_pushedBand_iff
    (K : Knot.Link (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ) 1)
    (hK : ∀ x, K 0 x = bands 0 (x / (2 * Real.pi), 0)) (n : ZMod 2) :
    Knot.IsMod2IntersectionNumber (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (fun x t => pushedBand t (x / (2 * Real.pi), 0)) K n ↔ n = 1 :=
  ⟨fun h => eq_one_of_isMod2IntersectionNumber_pushedBand hK h,
    fun h => h ▸ isMod2IntersectionNumber_pushedBand K hK⟩

/-- **The value `X` at a square root of `-1`.**  For `ξ ^ 2 = -1` the meridian and the longitude
above it are minus the meridian and the longitude below it: the sign `(-1) ^ n` with the only
intersection number `n = 1` of this isotopy. -/
theorem thread_X_bands_eq_neg {ξ : ℂˣ} (hξ : (ξ : ℂ) ^ 2 = -1) :
    threadFamily (thickenedOrientation Surface.torusOrientation) ξ ![X, X] ![bands 0, bands 1] =
      -threadFamily (thickenedOrientation Surface.torusOrientation) ξ ![X, X] ![bands 0, bands 2] := by
  have hinv : ((ξ⁻¹ : ℂˣ) : ℂ) = -(ξ : ℂ) := by
    have h1 : (ξ : ℂ) * ((ξ⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv ξ
    linear_combination (-(ξ : ℂ)) * h1 + ((ξ⁻¹ : ℂˣ) : ℂ) * hξ
  rw [thread_X_X_bands_one, thread_X_X_bands_two, hinv]
  module

end Uniqueness

end Skein.SignTransparentPolynomialSanity

end
