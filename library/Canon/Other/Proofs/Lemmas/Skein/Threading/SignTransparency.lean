import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.CrossingSwitch
import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.Domain
import Canon.Other.Proofs.Lemmas.Skein.Threading.Separated
import Canon.Other.Proofs.Lemmas.Skein.Slide.ColourPeriodicity
import Canon.Other.Proofs.Lemmas.Skein.Slide.SublinkThread
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.ParallelValue

/-!
# Threaded components that strands pass up to a sign

When `A ^ (2 r) = -1` a strand passes through a knot threaded with `T_r` at the cost of a sign,
as two strands do at `A = I`. So the brackets at `A` and at `I` of a link beside such a knot have
a product that only sees the isotopy class of the link, and the factor `T_r` in the colour of a
component is a constant times the change of sign of `X` in each colour by the parity of its
linking with the component.

## Main results

* `Canon.SpatialFramedLink.threadValue_chebyshev_mul`
* `Canon.SpatialFramedLink.exists_threadValue_chebyshev_mul_set`
* `Canon.Skein.SpaceBracket.threadValue_eq_of_dvd_sub`
* `Canon.Skein.SpaceBracket.dvd_chebyshevC_mul_colourSum_sub`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon

namespace Skein

open SkeinModule (threadEach threadEach_X threadBeside threadEach_of_band_eq)
open SpaceBracket WritheForm

variable {A : ℂˣ} {r : ℕ}

/-- The product of the brackets at `A`, with `T_r` on the knot, and at `I` of a link beside a knot
is that of the knot times that of the link. -/
theorem spaceBracket_threadBeside_mul (hA : (A : ℂ) ^ (2 * r) = -1)
    (L K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hd : Disjoint L.image K.image)
    (hK : K.numComponents = 1) :
    spaceBracket A (threadBeside (standardOrientation 3) A (Chebyshev.C ℂ (r : ℤ)) L K hd) *
        spaceBracket unitI (threadBeside (standardOrientation 3) unitI X L K hd) =
      spaceBracket A (threadEach (standardOrientation 3) A K fun _ => Chebyshev.C ℂ (r : ℤ)) *
          spaceBracket unitI (threadEach (standardOrientation 3) unitI K fun _ => X) *
        (spaceBracket A (SkeinModule.mk (standardOrientation 3) ℂ A L) *
          spaceBracket unitI (SkeinModule.mk (standardOrientation 3) ℂ unitI L)) := by
  have h4 : (A : ℂ) ^ (4 * r) = 1 := by
    rw [show 4 * r = 2 * r * 2 by omega, pow_mul, hA]
    norm_num
  have hI : (unitI : ℂ) ^ (4 * 1) = 1 := by norm_num
  set f : ∀ L K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)), Disjoint L.image K.image → ℂ :=
    fun L K hd => if K.numComponents = 1 then
      spaceBracket A (threadBeside (standardOrientation 3) A (Chebyshev.C ℂ (r : ℤ)) L K hd) *
        spaceBracket unitI (threadBeside (standardOrientation 3) unitI X L K hd) else 0 with hf
  have hinv : IsPairInvariant (standardOrientation 3) f := {
    involutive := fun _ => rfl
    family := fun n m Γ Δ hΓ hΔ hd _ => by
      simp only [hf]
      show (if m = 1 then _ else _) = if m = 1 then _ else _
      rw [SkeinModule.threadBeside_eq_of_family (Chebyshev.C ℂ (r : ℤ)) hΓ hΔ hd 0 1,
        SkeinModule.threadBeside_eq_of_family X hΓ hΔ hd 0 1]
    support := fun hd hd' e => by
      simp only [hf]
      rw [SkeinModule.threadBeside_eq_of_support_eq (Chebyshev.C ℂ (r : ℤ)) hd hd' e,
        SkeinModule.threadBeside_eq_of_support_eq X hd hd' e]
    crossing := fun hd hd' hφ h₁ h₂ a b c => by
      simp only [hf, id]
      split_ifs with hK'
      · rw [canPassThrough_chebyshev _ h4 hd hd' hK' hφ h₁ h₂ a b c, hA, map_smul]
        have := canPassThrough_chebyshev (standardOrientation 3) hI hd hd' hK' hφ h₁ h₂ a b c
        rw [Nat.cast_one, Chebyshev.C_one] at this
        rw [this, map_smul]
        simp
      · rfl }
  obtain ⟨R₀, hR₀⟩ := K.isCompact_image.isBounded.subset_closedBall 0
  set c : ℝ := max R₀ 0 + 1 with hc_def
  have hc : 0 < c := by positivity
  have hsmall : ∀ x ∈ K.image, ∀ i, |x i| < c := fun x hx i => by
    have h := mem_closedBall_zero_iff.1 (hR₀ hx)
    calc |x i| = ‖x i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ := PiLp.norm_apply_le x i
      _ < c := by rw [hc_def]; linarith [le_max_left R₀ 0]
  obtain ⟨L', hiso, hfar⟩ := exists_isIsotopic_far L (4 * c)
  have hd' : Disjoint L'.image K.image := disjoint_left.2 fun x hx hxK => by
    linarith [hfar x hx, (abs_lt.1 (hsmall x hxK 0)).2]
  have h := hinv.eq_of_isIsotopic finrank_euclideanSpace_fin hiso K hd hd'
  simp only [hf, if_pos hK] at h
  rw [h, threadBeside_eq_smul_of_far _ L' K hd' hc hfar hsmall,
    threadBeside_eq_smul_of_far _ L' K hd' hc hfar hsmall, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, SkeinModule.mk_eq_mk_of_isIsotopic hiso, SkeinModule.mk_eq_mk_of_isIsotopic hiso]
  ring

open Classical in
/-- The same for one component of a link. -/
theorem threadValue_update_chebyshev_mul (hA : (A : ℂ) ^ (2 * r) = -1)
    (N : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (a : Fin N.numComponents) :
    threadValue A N (Function.update (fun _ => X) a (Chebyshev.C ℂ (r : ℤ))) *
        threadValue unitI N (fun _ => X) =
      threadValue A N (Function.update (fun _ => 1) a (Chebyshev.C ℂ (r : ℤ))) *
          threadValue unitI N (Function.update (fun _ => 1) a X) *
        (threadValue A N (Function.update (fun _ => X) a 1) *
          threadValue unitI N (Function.update (fun _ => X) a 1)) := by
  let κ := Fintype.equivFin {x : Fin N.numComponents // x ≠ a}
  let ι : Fin (Fintype.card {x : Fin N.numComponents // x ≠ a}) ↪ Fin N.numComponents :=
    κ.symm.toEmbedding.trans (Embedding.subtype _)
  let ια : Fin 1 ↪ Fin N.numComponents := ⟨fun _ => a, fun _ _ _ => Subsingleton.elim _ _⟩
  set L := N.sublink ι with hL
  set K := N.sublink ια with hK
  have hd : Disjoint L.image K.image := disjoint_left.2 fun x hx hx' => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    obtain ⟨j, s, hs⟩ := FramedLink.mem_image.1 hx'
    exact (κ.symm i).2 ((N.isFramedLinkBand.injective a (ι i) s t hs).1).symm
  let g : Fin (L.numComponents + K.numComponents) → Fin N.numComponents :=
    Fin.addCases (fun i => ι i) fun j => ια j
  have hg : Bijective g := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · induction x using Fin.addCases with
      | left x => induction y using Fin.addCases with
        | left y =>
          simp only [g, Fin.addCases_left] at h
          exact congrArg _ (ι.injective h)
        | right y =>
          simp only [g, Fin.addCases_left, Fin.addCases_right] at h
          exact absurd h (κ.symm x).2
      | right x => induction y using Fin.addCases with
        | left y =>
          simp only [g, Fin.addCases_left, Fin.addCases_right] at h
          exact absurd h.symm (κ.symm y).2
        | right y =>
          exact congrArg _ (Subsingleton.elim (α := Fin 1) x y)
    · rcases eq_or_ne y a with rfl | hy
      · exact ⟨Fin.natAdd L.numComponents (0 : Fin 1), Fin.addCases_right _⟩
      · refine ⟨Fin.castAdd K.numComponents (κ ⟨y, hy⟩), (Fin.addCases_left _).trans ?_⟩
        show (κ.symm (κ ⟨y, hy⟩) : Fin N.numComponents) = y
        rw [κ.symm_apply_apply]
  have hband : ∀ c t, N.band (g c) t = (L.union K hd).band c t := fun c t => by
    induction c using Fin.addCases with
    | left i =>
      exact (congrArg (fun b => N.band b t) (Fin.addCases_left _)).trans
        (congrFun (Fin.append_left L.band K.band i) t).symm
    | right j =>
      exact (congrArg (fun b => N.band b t) (Fin.addCases_right _)).trans
        (congrFun (Fin.append_right L.band K.band j) t).symm
  have hbeside : ∀ (B : ℂˣ) (T : ℂ[X]),
      spaceBracket B (threadBeside (standardOrientation 3) B T L K hd) =
        threadValue B N (Function.update (fun _ => X) a T) := by
    intro B T
    rw [← spaceBracket_threadEach]
    refine congrArg _ ?_
    have h := threadEach_of_band_eq (o := standardOrientation 3) (A := B)
      (K := L.union K hd) (K' := N) (Equiv.ofBijective g hg) (fun _ => false) hband (Fin.append (fun _ => X) fun _ => T)
    refine h.symm.trans (congrArg (threadEach (standardOrientation 3) B N) (funext fun y => ?_))
    obtain ⟨c, rfl⟩ := hg.2 y
    refine (congrArg (Fin.append (fun _ => X) fun _ => T)
      ((Equiv.ofBijective g hg).symm_apply_apply c)).trans ?_
    induction c using Fin.addCases with
    | left i =>
      simp only [g, Fin.append_left, Fin.addCases_left]
      show X = Function.update (fun _ => X) a T (κ.symm i).1
      rw [update_of_ne (κ.symm i).2]
    | right j =>
      simp only [g, Fin.append_right, Fin.addCases_right]
      show T = Function.update (fun _ => X) a T a
      rw [update_self]
  have hknot : ∀ (B : ℂˣ) (T : ℂ[X]),
      spaceBracket B (threadEach (standardOrientation 3) B K fun _ => T) =
        threadValue B N (Function.update (fun _ => 1) a T) := fun B T => by
    refine (spaceBracket_threadEach B _ _).trans (Eq.trans ?_
      (threadValue_sublink B N ια _ fun c hc => update_of_ne (fun e => hc ⟨0, e.symm⟩) _ _).symm)
    exact congrArg (threadValue B K) (funext fun j => by
      rw [show ια j = a from rfl, update_self])
  have hlink : ∀ B : ℂˣ, spaceBracket B (SkeinModule.mk (standardOrientation 3) ℂ B L) =
      threadValue B N (Function.update (fun _ => X) a 1) := fun B => by
    rw [← threadEach_X (o := standardOrientation 3) (A := B) L, spaceBracket_threadEach]
    refine Eq.trans ?_ (threadValue_sublink B N ι _ fun c hc => ?_).symm
    · exact congrArg (threadValue B L) (funext fun i => show X = Function.update (fun _ => X) a 1 (κ.symm i).1 by
        rw [update_of_ne (κ.symm i).2])
    · rcases eq_or_ne c a with rfl | hc'
      · exact update_self ..
      · exact absurd ⟨κ ⟨c, hc'⟩, by simp [ι]⟩ hc
  have h := spaceBracket_threadBeside_mul hA L K hd rfl
  rw [hbeside, hbeside, hknot, hknot, hlink, hlink] at h
  simpa using h

namespace SpaceBracket

/-- Scalars come out of the colours. -/
theorem threadValue_smul {R : Type*} [CommRing R] (B : Rˣ)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (w : Fin L.numComponents → R)
    (P : Fin L.numComponents → R[X]) :
    threadValue B L (fun c => w c • P c) = (∏ c, w c) * threadValue B L P := by
  have h := SkeinModule.threadEach_sum (o := standardOrientation 3) (A := B) L
    (ι := fun _ => Unit) (fun c _ => w c) (fun c _ => P c)
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  rw [← spaceBracket_threadEach, ← spaceBracket_threadEach, h, map_smul, smul_eq_mul]

/-- At a `4r`-th root of unity the bracket only sees the colours modulo the colour `r - 1`. -/
theorem threadValue_eq_of_dvd_sub (hr : 1 ≤ r) (hA : A ^ (4 * r) = 1)
    (hA2 : ((A ^ (2 : ℤ) : ℂˣ) : ℂ) ≠ ((A ^ (-2 : ℤ) : ℂˣ) : ℂ))
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) {P P' : Fin L.numComponents → ℂ[X]}
    (h : ∀ c, Chebyshev.S ℂ ((r : ℤ) - 1) ∣ P c - P' c) :
    threadValue A L P = threadValue A L P' := by
  classical
  have step : ∀ (P : Fin L.numComponents → ℂ[X]) i (p p' : ℂ[X]),
      Chebyshev.S ℂ ((r : ℤ) - 1) ∣ p - p' →
        threadValue A L (Function.update P i p) = threadValue A L (Function.update P i p') := by
    rintro P i p p' ⟨Q, hQ⟩
    obtain rfl : p = p' + Chebyshev.S ℂ ((r : ℤ) - 1) * Q := eq_add_of_sub_eq' hQ
    rw [← spaceBracket_threadEach, ← spaceBracket_threadEach, SkeinModule.threadEach_update_add,
      map_add, spaceBracket_threadEach_colour_mul_eq_zero
        (fun x hx => (mul_eq_zero.1 hx).resolve_left (sub_ne_zero.2 hA2)) hr hA
        (fun x hx => (mul_eq_zero.1 hx).resolve_left (by exact_mod_cast (by omega : r ≠ 0))),
      add_zero]
  have key : ∀ s : Finset (Fin L.numComponents),
      threadValue A L (fun c => if c ∈ s then P' c else P c) = threadValue A L P := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      set Q : Fin L.numComponents → ℂ[X] := fun c => if c ∈ s then P' c else P c
      have e₁ : (fun c => if c ∈ insert i s then P' c else P c) = Function.update Q i (P' i) := by
        funext c
        rcases eq_or_ne c i with rfl | hc <;> simp [Q, *]
      have e₂ : Q = Function.update Q i (P i) := by
        funext c
        rcases eq_or_ne c i with rfl | hc <;> simp [Q, *]
      rw [e₁, ← step Q i _ _ (h i), ← e₂]
      exact ih
  simpa using (key Finset.univ).symm

/-- Modulo the colour `r - 1` the factor `T_r` multiplies a combination of the colours below
`r - 1` that is symmetric up to sign by a constant. -/
theorem dvd_chebyshevC_mul_colourSum_sub (r : ℕ) (w : ℕ → ℂ)
    (hw : ∀ c < r - 1, w (r - 2 - c) = (-1) ^ r * w c) :
    Chebyshev.S ℂ ((r : ℤ) - 1) ∣
      Chebyshev.C ℂ (r : ℤ) * (∑ c ∈ Finset.range (r - 1), w c • Chebyshev.S ℂ (c : ℤ)) -
        (-2 * (-1) ^ r : ℂ) • ∑ c ∈ Finset.range (r - 1), w c • Chebyshev.S ℂ (c : ℤ) := by
  have hone : (-1 : ℂ) ^ r * (-1) ^ r = 1 := by rw [← mul_pow]; norm_num
  conv in (-2 * (-1) ^ r : ℂ) • _ =>
    rw [← Finset.sum_range_reflect (fun c => w c • Chebyshev.S ℂ (c : ℤ)) (r - 1)]
  rw [Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun c hc => ?_
  have hc' := Finset.mem_range.1 hc
  have e := chebyshevC_mul_S (R := ℂ) ((c : ℤ) + 1) ((r : ℤ) - 1)
  rw [show r - 1 - 1 - c = r - 2 - c by omega,
    show ((r - 2 - c : ℕ) : ℤ) = (r : ℤ) - 1 - ((c : ℤ) + 1) by omega, hw c hc', mul_smul_comm,
    chebyshevC_mul_S, show (c : ℤ) + r = r - 1 + (c + 1) by ring,
    show (c : ℤ) - r = -((r : ℤ) - 1 - (c + 1)) - 2 by ring, Chebyshev.S_neg_sub_two,
    smul_smul, show (-2 * (-1) ^ r : ℂ) * ((-1) ^ r * w c) = w c * (-2) by
      linear_combination (-2 * w c) * hone,
    ← smul_smul, ← smul_sub]
  rw [smul_eq_C_mul]
  refine Dvd.dvd.mul_left ⟨Chebyshev.C ℂ ((c : ℤ) + 1), ?_⟩ _
  rw [mul_comm, e, show (-2 : ℂ) • Chebyshev.S ℂ ((r : ℤ) - 1 - ((c : ℤ) + 1)) =
    -(2 * Chebyshev.S ℂ ((r : ℤ) - 1 - ((c : ℤ) + 1))) by
      rw [neg_smul, smul_eq_C_mul, map_ofNat]]
  ring

end SpaceBracket

end Skein

namespace SpatialFramedLink

open Skein Skein.SpaceBracket Skein.WritheForm

variable {A : ℂˣ} {r : ℕ} (F : SpatialFramedLink)

open Classical in
/-- The factor `T_r` on a component of parallel copies. -/
theorem threadValue_chebyshev_mul_monomial (hA : (A : ℂ) ^ (2 * r) = -1)
    (i : Fin F.toFramedLink.numComponents) (m : Fin F.toFramedLink.numComponents → ℕ) :
    threadValue A F.toFramedLink
        (fun c => (if c = i then Chebyshev.C ℂ (r : ℤ) else 1) * X ^ m c) =
      threadValue A F.toFramedLink (Function.update (fun _ => 1) i (Chebyshev.C ℂ (r : ℤ))) *
        (∏ c, ((-1 : ℂ) ^ F.linkingMatrix c i) ^ m c) *
          threadValue A F.toFramedLink (fun c => X ^ m c) := by
  set m' := Function.update m i (m i + 1) with hm'
  set N := F.toFramedLink.parallel m'
  have hNp := F.toFramedLink.isParallelCopies_parallel m'
  obtain ⟨f, hf, hN⟩ := hNp.exists_copies
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < (Finset.univ.filter fun x => f x = i).card by
    rw [hf, hm', update_self]; omega)
  rw [Finset.mem_filter] at ha
  have hprod : ∀ (B : ℂˣ) (u v : ℂ[X]), threadValue B N (Function.update (fun _ => u) a v) =
      threadValue B F.toFramedLink (fun c => (if c = i then v else 1) * u ^ m c) := by
    intro B u v
    rw [← spaceBracket_threadEach, ← spaceBracket_threadEach,
      SkeinModule.threadEach_eq_prod_of_copies hN]
    refine congrArg (fun P => spaceBracket B
      (SkeinModule.threadEach (standardOrientation 3) B F.toFramedLink P)) (funext fun c => ?_)
    rcases eq_or_ne c i with rfl | hc
    · rw [Finset.prod_update_of_mem (Finset.mem_filter.2 ha), if_pos rfl, Finset.prod_const,
        Finset.card_sdiff, hf]
      simp [hm', ha.2]
    · rw [Finset.prod_update_of_notMem (fun h => hc ((Finset.mem_filter.1 h).2.symm.trans ha.2)),
        if_neg hc, one_mul, Finset.prod_const, hf, hm', update_of_ne hc]
  have hone : ∀ (B : ℂˣ) (v : ℂ[X]), threadValue B N (Function.update (fun _ => 1) a v) =
      threadValue B F.toFramedLink (Function.update (fun _ => 1) i v) := fun B v => by
    rw [hprod]
    congr 1
    funext c
    rcases eq_or_ne c i with rfl | hc <;> simp [*]
  have hJ : ∀ M : Fin F.toFramedLink.numComponents → ℕ, threadValue unitI F.toFramedLink (fun c => X ^ M c) =
      2 ^ (∑ c, M c) * Complex.I ^ ∑ c, ∑ k, (M c : ℤ) * M k * F.linkingMatrix c k := fun M => by
    rw [← spaceBracket_threadEach, SkeinModule.threadEach_X_pow (F.toFramedLink.isParallelCopies_parallel M)]
    exact F.spaceBracket_parallel_unitI M (F.toFramedLink.isParallelCopies_parallel M)
  have h := Skein.threadValue_update_chebyshev_mul hA N a
  have hX : (fun _ : Fin N.numComponents => (X : ℂ[X])) = Function.update (fun _ => X) a X :=
    (update_eq_self a (fun _ => (X : ℂ[X]))).symm
  rw [hX, update_idem, update_idem, hone, hone, hprod, hprod, hprod, hprod] at h
  let δ : Fin F.toFramedLink.numComponents → ℕ := fun c => if c = i then 1 else 0
  have e₁ : (fun c => (if c = i then (X : ℂ[X]) else 1) * X ^ m c) = fun c => X ^ m' c := by
    funext c
    rcases eq_or_ne c i with rfl | hc <;> simp [pow_succ', *]
  have e₂ : (fun c => (if c = i then (1 : ℂ[X]) else 1) * X ^ m c) = fun c => X ^ m c := by simp
  have e₃ : Function.update (fun _ => (1 : ℂ[X])) i X = fun c => X ^ δ c := by
    funext c
    rcases eq_or_ne c i with rfl | hc <;> simp [δ, *]
  rw [e₁, e₂, e₃, hJ, hJ, hJ] at h
  set s : ℤ := ∑ c, (m c : ℤ) * F.linkingMatrix c i with hs
  have hsum : (∑ c, m' c) = (∑ c, δ c) + ∑ c, m c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases eq_or_ne c i with rfl | hc
    · simp [hm', δ]; omega
    · simp [hm', δ, hc]
  have hq : (∑ c, ∑ k, (m' c : ℤ) * m' k * F.linkingMatrix c k) =
      (∑ c, ∑ k, (δ c : ℤ) * δ k * F.linkingMatrix c k) +
        (∑ c, ∑ k, (m c : ℤ) * m k * F.linkingMatrix c k) + 2 * s := by
    have hm'' : ∀ c, (m' c : ℤ) = δ c + m c := fun c => by
      rcases eq_or_ne c i with rfl | hc
      · simp [hm', δ]; ring
      · simp [hm', δ, hc]
    have hsymm : ∀ c k : Fin F.toFramedLink.numComponents,
        F.linkingMatrix c k = F.linkingMatrix k c :=
      fun c k => (F.isSymm_linkingMatrix.apply c k).symm
    have h1 : ∑ c, ∑ k, (δ c : ℤ) * m k * F.linkingMatrix c k = s := by
      rw [Fintype.sum_eq_single i fun c hc => by simp [δ, hc], hs]
      exact Finset.sum_congr rfl fun k _ => by
        rw [hsymm i k]; simp [δ]
    have h2 : ∑ c, ∑ k, (m c : ℤ) * δ k * F.linkingMatrix c k = s := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Fintype.sum_eq_single i fun k hk => by simp [δ, hk]]
      simp [δ]
    calc _ = ∑ c, ∑ k, ((δ c : ℤ) * δ k * F.linkingMatrix c k +
          m c * m k * F.linkingMatrix c k + (δ c * m k * F.linkingMatrix c k +
            m c * δ k * F.linkingMatrix c k)) := by
          simp only [hm'']
          exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by
          simp only [Finset.sum_add_distrib, h1, h2]
          ring
  have hsign : ∏ c, ((-1 : ℂ) ^ F.linkingMatrix c i) ^ m c = (-1) ^ s := by
    rw [hs]
    have key : ∀ t : Finset (Fin F.toFramedLink.numComponents),
        ∏ c ∈ t, ((-1 : ℂ) ^ F.linkingMatrix c i) ^ m c =
          (-1) ^ ∑ c ∈ t, (m c : ℤ) * F.linkingMatrix c i := fun t => by
      induction t using Finset.induction_on with
      | empty => exact Finset.prod_empty.trans (zpow_zero _).symm
      | insert c t hc ih =>
        refine (Finset.prod_insert hc).trans (Eq.trans ?_
          (congrArg ((-1 : ℂ) ^ ·) (Finset.sum_insert hc)).symm)
        rw [ih, zpow_add₀ (by norm_num), mul_comm (m c : ℤ), zpow_mul, zpow_natCast]
    exact key _
  rw [hsum, hq, zpow_add₀ Complex.I_ne_zero, zpow_add₀ Complex.I_ne_zero, zpow_mul,
    show Complex.I ^ (2 : ℤ) = -1 by norm_num [zpow_ofNat], pow_add] at h
  rw [hsign]
  have h1 : ((-1 : ℂ) ^ s) * (-1) ^ s = 1 := by rw [← mul_zpow]; norm_num
  have h0 : ∀ (n : ℕ) (q : ℤ), (2 : ℂ) ^ n * Complex.I ^ q ≠ 0 := fun n q =>
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (zpow_ne_zero _ Complex.I_ne_zero)
  refine mul_right_cancel₀ (mul_ne_zero (h0 (∑ c, δ c)
    (∑ c, ∑ k, (δ c : ℤ) * δ k * F.linkingMatrix c k)) (h0 (∑ c, m c)
    (∑ c, ∑ k, (m c : ℤ) * m k * F.linkingMatrix c k))) ?_
  linear_combination ((-1 : ℂ) ^ s) * h -
    (threadValue A F.toFramedLink fun c => (if c = i then Chebyshev.C ℂ (r : ℤ) else 1) * X ^ m c) *
      (2 ^ (∑ c, δ c) * Complex.I ^ (∑ c, ∑ k, (δ c : ℤ) * δ k * F.linkingMatrix c k) *
        (2 ^ (∑ c, m c) * Complex.I ^ ∑ c, ∑ k, (m c : ℤ) * m k * F.linkingMatrix c k)) * h1

open Classical in
/-- The factor `T_r` in the colour of a component changes the sign of `X` in every colour by the
parity of its linking with that component, up to a constant. -/
theorem threadValue_chebyshev_mul (hA : (A : ℂ) ^ (2 * r) = -1)
    (i : Fin F.toFramedLink.numComponents) (P : Fin F.toFramedLink.numComponents → ℂ[X]) :
    threadValue A F.toFramedLink
        (fun c => (if c = i then Chebyshev.C ℂ (r : ℤ) else 1) * P c) =
      threadValue A F.toFramedLink (Function.update (fun _ => 1) i (Chebyshev.C ℂ (r : ℤ))) *
        threadValue A F.toFramedLink
          (fun c => (P c).comp (C ((-1 : ℂ) ^ F.linkingMatrix c i) * X)) := by
  let B : ℕ := Finset.univ.sup (fun c => (P c).natDegree) + 1
  have hP : ∀ c, P c = ∑ n : Fin B, (P c).coeff n • X ^ (n : ℕ) := fun c => by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (p := P c) (n := B)
      (Nat.lt_succ_of_le (Finset.le_sup (f := fun c => (P c).natDegree) (Finset.mem_univ c)))]
    rw [Finset.sum_range]
    simp only [smul_eq_C_mul]
  set ε : Fin F.toFramedLink.numComponents → ℂ := fun c => (-1 : ℂ) ^ F.linkingMatrix c i
  have hl : (fun c => (if c = i then Chebyshev.C ℂ (r : ℤ) else 1) * P c) = fun c =>
      ∑ n : Fin B, (P c).coeff n •
        ((if c = i then Chebyshev.C ℂ (r : ℤ) else 1) * X ^ (n : ℕ)) := funext fun c => by
    conv_lhs => rw [hP c, Finset.mul_sum]
    simp only [mul_smul_comm]
  have hr' : (fun c => (P c).comp (C (ε c) * X)) = fun c =>
      ∑ n : Fin B, ((P c).coeff n * ε c ^ (n : ℕ)) • (X : ℂ[X]) ^ (n : ℕ) := funext fun c => by
    conv_lhs => rw [hP c]
    simp only [Polynomial.sum_comp, smul_comp, X_pow_comp, ← smul_eq_C_mul, smul_pow,
      smul_smul]
  rw [show (fun c => (P c).comp (C ((-1 : ℂ) ^ F.linkingMatrix c i) * X)) = _ from hr', hl,
    ← spaceBracket_threadEach, ← spaceBracket_threadEach A F.toFramedLink (fun c => ∑ n : Fin B, _),
    SkeinModule.threadEach_sum, SkeinModule.threadEach_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul, map_smul, spaceBracket_threadEach, spaceBracket_threadEach,
    F.threadValue_chebyshev_mul_monomial hA i fun c => (g c : ℕ), Finset.prod_mul_distrib,
    smul_eq_mul, smul_eq_mul]
  simp only [ε]
  ring_nf
  exact mul_right_comm _ _ _

/-- The factor `T_r` in the colours of the components of a set changes, up to a constant, the sign
of `X` in every colour by the parity of its linking with the set. -/
theorem exists_threadValue_chebyshev_mul_set (hA : (A : ℂ) ^ (2 * r) = -1)
    (s : Finset (Fin F.toFramedLink.numComponents)) :
    ∃ τ : ℂ, ∀ P : Fin F.toFramedLink.numComponents → ℂ[X],
      threadValue A F.toFramedLink
          (fun c => (if c ∈ s then Chebyshev.C ℂ (r : ℤ) else 1) * P c) =
        τ * threadValue A F.toFramedLink
          (fun c => (P c).comp (C ((-1 : ℂ) ^ (∑ i ∈ s, F.linkingMatrix c i)) * X)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, fun P => ?_⟩
    simp only [Finset.notMem_empty, if_false, one_mul]
    refine congrArg (threadValue A F.toFramedLink) (funext fun c => ?_)
    rw [show (∑ i ∈ (∅ : Finset (Fin F.toFramedLink.numComponents)), F.linkingMatrix c i) = 0 from
      Finset.sum_empty, zpow_zero, map_one, one_mul, Polynomial.comp_X]
  | insert i s hi ih =>
    obtain ⟨τ, hτ⟩ := ih
    set ε : Fin F.toFramedLink.numComponents → ℂ := fun c => (-1 : ℂ) ^ F.linkingMatrix c i
    let w : Fin F.toFramedLink.numComponents → ℂ := fun c => if c ∈ s then ε c ^ r else 1
    refine ⟨threadValue A F.toFramedLink (Function.update (fun _ => 1) i (Chebyshev.C ℂ (r : ℤ))) * (∏ c, w c) * τ,
      fun P => ?_⟩
    have hcheb : ∀ c, (Chebyshev.C ℂ (r : ℤ)).comp (C (ε c) * X) =
        ε c ^ r • Chebyshev.C ℂ (r : ℤ) := fun c => by
      rcases Int.even_or_odd (F.linkingMatrix c i) with h | h
      · simp [ε, h.neg_one_zpow]
      · simp [ε, h.neg_one_zpow, Canon.chebyshevC_comp_neg_X, smul_eq_C_mul]
    have e : (fun c => (if c ∈ insert i s then Chebyshev.C ℂ (r : ℤ) else 1) * P c) = fun c =>
        (if c = i then Chebyshev.C ℂ (r : ℤ) else 1) *
          ((if c ∈ s then Chebyshev.C ℂ (r : ℤ) else 1) * P c) := funext fun c => by
      rcases eq_or_ne c i with rfl | hc <;> simp [*]
    have e' : (fun c => (((if c ∈ s then Chebyshev.C ℂ (r : ℤ) else 1) * P c)).comp
        (C (ε c) * X)) = fun c => w c •
          ((if c ∈ s then Chebyshev.C ℂ (r : ℤ) else 1) * (P c).comp (C (ε c) * X)) :=
      funext fun c => by
        rw [mul_comp]
        split_ifs with hc <;> simp [w, hc, hcheb, one_comp]
    rw [e, F.threadValue_chebyshev_mul hA i, show (fun c => (((if c ∈ s then Chebyshev.C ℂ (r : ℤ)
      else 1) * P c)).comp (C ((-1 : ℂ) ^ F.linkingMatrix c i) * X)) = _ from e',
      threadValue_smul, hτ]
    have e'' : (fun c => ((P c).comp (C (ε c) * X)).comp
        (C ((-1 : ℂ) ^ (∑ k ∈ s, F.linkingMatrix c k)) * X)) = fun c => (P c).comp
          (C ((-1 : ℂ) ^ (∑ k ∈ insert i s, F.linkingMatrix c k)) * X) := funext fun c => by
      rw [Polynomial.comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, show (∑ k ∈ insert i s, F.linkingMatrix c k) =
          F.linkingMatrix c i + ∑ k ∈ s, F.linkingMatrix c k from Finset.sum_insert hi,
        zpow_add₀ (by norm_num)]
    rw [show (fun c => ((P c).comp (C (ε c) * X)).comp _) = _ from e'']
    ring

end SpatialFramedLink

end Canon

end
