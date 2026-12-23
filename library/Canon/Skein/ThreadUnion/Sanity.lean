/-
Tests for a threaded link with spectators.
-/
import Canon.Knot.Mod2Intersection
import Canon.Lemmas.Knot.PlaneFraming
import Canon.Lemmas.Skein.BandCoreKnot
import Canon.Lemmas.Skein.BandFamilyEnds
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.CableInvariance
import Canon.Lemmas.Skein.ChebyshevFrobenius.ThreadSpectators
import Canon.Lemmas.Skein.Stack
import Canon.Lemmas.Skein.Threading
import Canon.Lemmas.Skein.ThreadUnion
import Canon.Lemmas.Skein.Transparency.ChebyshevSigned
import Canon.Lemmas.Skein.TwistThreading
import Canon.Skein.ThreadUnion
import Canon.Skein.Threading.Sanity

/-!
# Tests for `Skein.threadUnion`

Without spectators the element is the threading of `p`, and without threaded components it is the
class of the spectators; threading `X` gives the class of the union and threading `1` deletes the
threaded link.  For a knot the element is the sum of the coefficients times the classes of
parallel copies of the knot together with the spectators.  Two functionals tell apart threaded
and spectator components.  In a thickened surface a threaded link above the spectators gives the
product of the two elements, and below them the product in the other order; on the torus moving
the longitude across a meridian threaded by `T_N` multiplies by the sign `A ^ (2 N)`.

Two links are disjoint exactly when their bands together are a family of bands.  An isotopy of
framed links has isotopic ends; constant families and a rising cylinder are isotopies, two
cylinders moving through each other are not.  The longitude pushed across the meridian meets it in
one point and across two meridians in two.  A circle sinking through a linked circle has parity
`1`, one that only touches has none, and for a transverse isotopy and a knot the parity is a
mod 2 intersection number in the sense of `Knot.IsMod2IntersectionNumber`.

The bands are a harmless choice: thin bands around disjoint cores are disjoint, and width and
parametrisation do not change the element.  The cores of an isotopy of framed links are isotopies
of knots, and two framed knots with one core and different framings are not isotopic.
-/

namespace Skein.ThreadUnionSanity

open scoped Manifold ContDiff
open Polynomial Set

/-- An index of two families put together is an index of the first or of the second. -/
theorem exists_fin_add {m n : ℕ} {P : Fin (m + n) → Prop} :
    (∃ i, P i) ↔ (∃ i, P (Fin.castAdd n i)) ∨ ∃ i, P (Fin.natAdd m i) := by
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.addCases with
    | left i => exact .inl ⟨i, hi⟩
    | right i => exact .inr ⟨i, hi⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩) <;> exact ⟨_, hi⟩

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {R : Type*} [CommRing R] (o : Manifold.Orientation I M) (A : Rˣ)

/-- Without spectators the element is `p(L)`. -/
theorem threadUnion_fin_zero_right {m : ℕ} (p : R[X]) (b : Fin m → ℝ × ℝ → M)
    (c : Fin 0 → ℝ × ℝ → M) : threadUnion o A p b c = thread o A p b := by
  unfold thread
  simp only [threadUnion_eq_threadFamily]
  congr 1 <;> funext i <;> induction i using Fin.addCases with
    | left i => exact Fin.append_left _ _ i
    | right i => exact i.elim0

/-- Without threaded components the element is the class of the spectators. -/
theorem threadUnion_fin_zero_left {n : ℕ} (p : R[X]) (b : Fin 0 → ℝ × ℝ → M)
    {c : Fin n → ℝ × ℝ → M} (hbc : IsBandFamily I (Fin.append b c)) (L : FramedLink I M)
    (hL : (L : Set M) = bandSet c) : threadUnion o A p b c = SkeinModule.mk o R A L := by
  have hP : Fin.append (fun _ : Fin 0 => p) (fun _ : Fin n => (X : R[X])) = fun _ => X := by
    funext i
    induction i using Fin.addCases with
    | left i => exact i.elim0
    | right i => exact Fin.append_right _ _ i
  have hs : bandSet (Fin.append b c) = bandSet c := by
    ext x
    simp only [bandSet, Set.mem_ofPred_eq, exists_fin_add, Fin.append_left, Fin.append_right,
      IsEmpty.exists_iff, false_or]
  simp only [threadUnion_eq_threadFamily]
  rw [hP]
  exact Skein.thread_X o A hbc L (hL.trans hs.symm)

/-- Threading `X` gives the class of the union of the two links. -/
theorem threadUnion_X {m n : ℕ} {b : Fin m → ℝ × ℝ → M} {c : Fin n → ℝ × ℝ → M}
    (hbc : IsBandFamily I (Fin.append b c)) (L : FramedLink I M)
    (hL : (L : Set M) = bandSet b ∪ bandSet c) :
    threadUnion o A (X : R[X]) b c = SkeinModule.mk o R A L := by
  have hP : Fin.append (fun _ : Fin m => (X : R[X])) (fun _ : Fin n => (X : R[X])) =
      fun _ => X := by
    funext i
    induction i using Fin.addCases <;> simp
  have hs : bandSet (Fin.append b c) = bandSet b ∪ bandSet c := by
    ext x
    simp only [bandSet, Set.mem_union, Set.mem_ofPred_eq, exists_fin_add, Fin.append_left,
      Fin.append_right]
  simp only [threadUnion_eq_threadFamily]
  rw [hP]
  exact Skein.thread_X o A hbc L (hL.trans hs.symm)

/-- Threading `1` leaves the spectators alone. -/
theorem threadUnion_one {m n : ℕ} {b : Fin m → ℝ × ℝ → M} {c : Fin n → ℝ × ℝ → M}
    (hbc : IsBandFamily I (Fin.append b c)) (L : FramedLink I M)
    (hL : (L : Set M) = bandSet c) :
    threadUnion o A (1 : R[X]) b c = SkeinModule.mk o R A L := by
  have hP : Fin.append (fun _ : Fin m => (1 : R[X])) (fun _ : Fin n => (X : R[X])) =
      fun i => X ^ Fin.append (fun _ : Fin m => 0) (fun _ : Fin n => 1) i := by
    funext i
    induction i using Fin.addCases <;> simp
  simp only [threadUnion_eq_threadFamily]
  rw [hP, Skein.thread_X_pow]
  congr 1
  refine FramedLink.ext ?_
  rw [Skein.coe_cable hbc, hL]
  ext x
  simp [bandSet, exists_fin_add, CableSanity.parallelStrip_zero, Skein.parallelStrip_one]

/-- Threading a constant `a` along a link with `m` components leaves `a ^ m` times the spectators. -/
theorem threadUnion_C {m n : ℕ} {b : Fin m → ℝ × ℝ → M} {c : Fin n → ℝ × ℝ → M}
    (hbc : IsBandFamily I (Fin.append b c)) (a : R) (L : FramedLink I M)
    (hL : (L : Set M) = bandSet c) :
    threadUnion o A (C a) b c = a ^ m • SkeinModule.mk o R A L := by
  have hP : Fin.append (fun _ : Fin m => C a) (fun _ : Fin n => (X : R[X])) =
      fun i => monomial (Fin.append (fun _ : Fin m => 0) (fun _ : Fin n => 1) i)
        (Fin.append (fun _ : Fin m => a) (fun _ : Fin n => (1 : R)) i) := by
    funext i
    induction i using Fin.addCases <;> simp [monomial_one_one_eq_X, monomial_zero_left]
  simp only [threadUnion_eq_threadFamily]
  rw [hP, Skein.thread_monomial]
  congr 1
  · simp [Fin.prod_univ_add]
  · congr 1
    refine FramedLink.ext ?_
    rw [Skein.coe_cable hbc, hL]
    ext x
    simp [bandSet, exists_fin_add, CableSanity.parallelStrip_zero, Skein.parallelStrip_one]

/-- For a knot the element is the sum of the coefficients of `p` times the classes of the
parallel copies of the knot together with the spectators. -/
theorem threadUnion_knot {n : ℕ} (p : R[X]) (β : ℝ × ℝ → M) (c : Fin n → ℝ × ℝ → M) :
    threadUnion o A p (fun _ : Fin 1 => β) c = p.sum fun j a => a • SkeinModule.mk o R A
      (cable I (Fin.append (fun _ : Fin 1 => β) c) (Fin.append (fun _ : Fin 1 => j) fun _ => 1)) := by
  classical
  have hP : ∀ q : R[X], Fin.append (fun _ : Fin 1 => q) (fun _ : Fin n => (X : R[X])) =
      Function.update (Fin.append (fun _ : Fin 1 => (0 : R[X])) fun _ => X) (Fin.castAdd n 0) q := by
    intro q
    funext i
    induction i using Fin.addCases with
    | left i => rw [Subsingleton.elim i 0]; simp
    | right i =>
      have h : Fin.natAdd 1 i ≠ Fin.castAdd n 0 := by simp [Fin.ext_iff]
      rw [Function.update_of_ne h, Fin.append_right, Fin.append_right]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [threadUnion_eq_threadFamily] at hp hq ⊢
    rw [hP] at hp hq ⊢
    rw [Skein.thread_update_add, hp, hq]
    rw [sum_add_index]
    · exact fun _ => zero_smul R _
    · exact fun _ _ _ => add_smul _ _ _
  | monomial j a =>
    have hQ : Fin.append (fun _ : Fin 1 => monomial j a) (fun _ : Fin n => (X : R[X])) =
        fun i => monomial (Fin.append (fun _ : Fin 1 => j) (fun _ : Fin n => 1) i)
          (Fin.append (fun _ : Fin 1 => a) (fun _ : Fin n => (1 : R)) i) := by
      funext i
      induction i using Fin.addCases <;> simp [monomial_one_one_eq_X]
    simp only [threadUnion_eq_threadFamily]
    rw [hQ, Skein.thread_monomial, sum_monomial_index _ _ (zero_smul R _)]
    simp [Fin.prod_univ_add]

/-- The expression of Definition 2 is the case of two knots: for a band `β` of `K` and a band `γ`
of `K₁` it is the sum of the coefficients of `p` times the classes of links `L j`, where `L j`
consists of `j` parallels of `K` inside its band, and of `K₁`. -/
theorem threadUnion_two_knots (p : R[X]) {β γ : ℝ × ℝ → M}
    (h : IsBandFamily I (Fin.append (fun _ : Fin 1 => β) fun _ : Fin 1 => γ))
    (L : ℕ → FramedLink I M)
    (hL : ∀ j, (L j : Set M) =
      β '' (Set.univ ×ˢ parallelStrip j) ∪ γ '' (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1)) :
    threadUnion o A p (fun _ : Fin 1 => β) (fun _ : Fin 1 => γ) =
      p.sum fun j a => a • SkeinModule.mk o R A (L j) := by
  rw [threadUnion_knot]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine congrArg (fun x => p.coeff j • SkeinModule.mk o R A x) (FramedLink.ext ?_)
  rw [Skein.coe_cable h, hL]
  ext x
  simp [Fin.append, Fin.addCases, Skein.parallelStrip_one, abs_le]

/-- For `A ^ 4 = -1` the coefficient of the empty link vanishes as soon as there is a spectator,
whatever the polynomial. -/
theorem emptyIndicator_threadUnion (hA : (A : R) ^ 4 = -1) {m n : ℕ} {b : Fin m → ℝ × ℝ → M}
    {c : Fin n → ℝ × ℝ → M} (hbc : IsBandFamily I (Fin.append b c)) (p : R[X]) :
    SkeinModule.emptyIndicator o R A hA (threadUnion o A p b c) =
      p.coeff 0 ^ m * (0 : R) ^ n := by
  simp only [threadUnion_eq_threadFamily]
  rw [Skein.emptyIndicator_thread o A hA hbc]
  simp [Fin.prod_univ_add]

/-- For `A ^ 3 = -1` the augmentation is the value of `p` at `A + A⁻¹` on each threaded component
times `A + A⁻¹` on each spectator. -/
theorem augmentation_threadUnion (hA : (A : R) ^ 3 = -1) {m n : ℕ} {b : Fin m → ℝ × ℝ → M}
    {c : Fin n → ℝ × ℝ → M} (hbc : IsBandFamily I (Fin.append b c)) (p : R[X]) :
    SkeinModule.augmentation o R A hA (threadUnion o A p b c) =
      p.eval ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ m * ((A : R) + ((A⁻¹ : Rˣ) : R)) ^ n := by
  simp only [threadUnion_eq_threadFamily]
  rw [ThreadingSanity.augmentation_thread o A hA hbc]
  simp [Fin.prod_univ_add]

/-- The spectators are not threaded: for `A ^ 4 = -1` over a nontrivial ring, threading `1` along
`L` beside a nonempty link differs from threading `1` along all of the union. -/
theorem threadUnion_one_ne_thread [Nontrivial R] (hA : (A : R) ^ 4 = -1) {m n : ℕ} (hn : n ≠ 0)
    {b : Fin m → ℝ × ℝ → M} {c : Fin n → ℝ × ℝ → M} (hbc : IsBandFamily I (Fin.append b c)) :
    threadUnion o A (1 : R[X]) b c ≠ thread o A (1 : R[X]) (Fin.append b c) := by
  intro h
  have h1 := congrArg (SkeinModule.emptyIndicator o R A hA) h
  rw [emptyIndicator_threadUnion o A hA hbc] at h1
  unfold thread at h1
  rw [Skein.emptyIndicator_thread o A hA hbc] at h1
  simp [hn] at h1

end General

/-! ### Thickened surfaces -/

section Stack

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  (o : Manifold.Orientation I F) {R : Type*} [CommRing R] (A : Rˣ)

/-- A threaded link above the spectators: the product `p(L) · L'`. -/
theorem threadUnion_above {m n : ℕ} {b : Fin m → ℝ × ℝ → F × ℝ} {c : Fin n → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c) (p : R[X]) :
    threadUnion (thickenedOrientation o) A p (fun i q => ((b i q).1, Real.exp (b i q).2))
        (fun j q => ((c j q).1, -Real.exp (-(c j q).2))) =
      thread (thickenedOrientation o) A p b * thread (thickenedOrientation o) A X c := by
  simp only [threadUnion_eq_threadFamily]
  exact ThreadingSanity.thread_stack o A hb hc (fun _ => p) fun _ => X

/-- A threaded link below the spectators: the product `L' · p(L)`. -/
theorem threadUnion_below {m n : ℕ} {b : Fin m → ℝ × ℝ → F × ℝ} {c : Fin n → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (hc : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) c) (p : R[X]) :
    threadUnion (thickenedOrientation o) A p (fun i q => ((b i q).1, -Real.exp (-(b i q).2)))
        (fun j q => ((c j q).1, Real.exp (c j q).2)) =
      thread (thickenedOrientation o) A X c * thread (thickenedOrientation o) A p b := by
  unfold thread
  simp only [threadUnion_eq_threadFamily]
  rw [← ThreadingSanity.thread_stack o A hc hb (fun _ => X) fun _ => p]
  set b' : Fin m → ℝ × ℝ → F × ℝ := fun i q => ((b i q).1, -Real.exp (-(b i q).2))
  set c' : Fin n → ℝ × ℝ → F × ℝ := fun j q => ((c j q).1, Real.exp (c j q).2)
  refine Eq.trans ?_ (KCF.thread_comp_equiv (finAddFlip : Fin (m + n) ≃ Fin (n + m)) _ _)
  congr 1 <;> funext i <;> induction i using Fin.addCases <;> simp

/-- A threaded link of several components at different heights is the product of its threaded
parts, one factor for each. -/
theorem threadUnion_stack {m m' : ℕ} {b : Fin m → ℝ × ℝ → F × ℝ} {b' : Fin m' → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b) (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b') (p : R[X])
    (c : Fin 0 → ℝ × ℝ → F × ℝ) :
    threadUnion (thickenedOrientation o) A p
        (Fin.append (fun i q => ((b i q).1, Real.exp (b i q).2))
          fun j q => ((b' j q).1, -Real.exp (-(b' j q).2))) c =
      thread (thickenedOrientation o) A p b * thread (thickenedOrientation o) A p b' :=
  (threadUnion_fin_zero_right _ A p _ c).trans (ThreadingSanity.thread_const_stack o A hb hb' p)

end Stack

/-! ### The sign on the torus -/

section Torus

open scoped Real

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- On the torus, for `A ^ (2 N) = -1`, moving the curve of slope `(r, s)` from below to above
the curve of slope `(p, q)` threaded by `T_N`, which it meets once, changes the sign. -/
theorem threadUnion_torus_skew {p q r s : ℤ} (h : p * s - q * r = 1) {N : ℕ}
    (hA : (A : R) ^ (2 * N) = -1)
    {b c : Fin 1 → ℝ × ℝ → (Circle × Circle) × ℝ}
    (hb : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b)
    (hc : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) c)
    (hbeq : ∀ i x, b i x = ((Circle.exp (2 * π * p * x.1), Circle.exp (2 * π * q * x.1)), x.2))
    (hceq : ∀ i x, c i x = ((Circle.exp (2 * π * r * x.1), Circle.exp (2 * π * s * x.1)), x.2)) :
    threadUnion (thickenedOrientation Surface.torusOrientation) A (Chebyshev.C R N)
        (fun i x => ((b i x).1, Real.exp (b i x).2))
        (fun j x => ((c j x).1, -Real.exp (-(c j x).2))) =
      -threadUnion (thickenedOrientation Surface.torusOrientation) A (Chebyshev.C R N)
        (fun i x => ((b i x).1, -Real.exp (-(b i x).2)))
        (fun j x => ((c j x).1, Real.exp (c j x).2)) := by
  have hrs : IsCoprime r s := ⟨-q, p, by linarith⟩
  rw [threadUnion_above Surface.torusOrientation A hb hc,
    threadUnion_below Surface.torusOrientation A hb hc,
    show b = (fun _ x => ((Circle.exp (2 * π * p * x.1), Circle.exp (2 * π * q * x.1)), x.2)) from
      funext fun i => funext (hbeq i),
    show c = (fun _ x => ((Circle.exp (2 * π * r * x.1), Circle.exp (2 * π * s * x.1)), x.2)) from
      funext fun i => funext (hceq i),
    ThreadingSanity.thread_torus_eq_aeval A hrs X, aeval_X]
  exact ThreadingSanity.thread_chebyshev_torus_anticommute A h hA

end Torus

/-! ### Disjoint links and isotopies -/

section Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- Two links are disjoint exactly when their bands together are a family of bands. -/
theorem areDisjointFramedLinks_iff_append {m n : ℕ} (b : Fin m → ℝ × ℝ → M)
    (c : Fin n → ℝ × ℝ → M) :
    AreDisjointFramedLinks I b c ↔ IsBandFamily I (Fin.append b c) := by
  refine ⟨fun h => h.1.append h.2.1 h.2.2, fun h => ⟨?_, ?_, ?_⟩⟩
  · simpa using h.reindex (σ := Fin.castAdd n) (Fin.castAdd_injective m n)
  · simpa using h.reindex (σ := Fin.natAdd m) (Fin.natAdd_injective n m)
  · rw [Set.disjoint_left]
    rintro x ⟨i, s, t, ht, rfl⟩ ⟨j, s', t', ht', he⟩
    have h1 := h.2.2.2.1 (Fin.natAdd m j) (Fin.castAdd n i) s' t' s t ht' ht
      (by rw [Fin.append_right, Fin.append_left]; exact he)
    have h2 := congrArg Fin.val h1.1
    simp only [Fin.val_natAdd, Fin.val_castAdd] at h2
    omega

/-- Disjointness is symmetric. -/
theorem areDisjointFramedLinks_comm {m n : ℕ} (b : Fin m → ℝ × ℝ → M)
    (c : Fin n → ℝ × ℝ → M) :
    AreDisjointFramedLinks I b c ↔ AreDisjointFramedLinks I c b :=
  ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩

/-- A band that runs twice around its annulus is no framed link, so is disjoint from none. -/
theorem not_areDisjointFramedLinks_doubled {m n : ℕ} (hm : m ≠ 0) (b : Fin m → ℝ × ℝ → M)
    (c : Fin n → ℝ × ℝ → M) (hb : ∀ i s t, b i (s + 1, t) = b i (s, t)) :
    ¬ AreDisjointFramedLinks I (fun i p => b i (2 * p.1, p.2)) c := by
  intro h
  obtain ⟨-, -, k, hk⟩ := h.1.2.2.2.1 ⟨0, Nat.pos_of_ne_zero hm⟩ ⟨0, Nat.pos_of_ne_zero hm⟩
    (1 / 2) 0 0 0 (by simp) (by simp) (by
      show b _ (2 * (1 / 2), 0) = b _ (2 * 0, 0)
      rw [show (2 : ℝ) * (1 / 2) = 0 + 1 by norm_num, hb, mul_zero])
  have h2 : (2 * k + 1 : ℤ) = 0 := by
    have : ((2 * k + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
    exact_mod_cast this
  omega

/-- The empty link is disjoint from every framed link. -/
theorem areDisjointFramedLinks_empty {n : ℕ} {c : Fin n → ℝ × ℝ → M} (hc : IsBandFamily I c) :
    AreDisjointFramedLinks I (Fin.elim0 : Fin 0 → ℝ × ℝ → M) c := by
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, hc, Set.disjoint_left.2 ?_⟩
  rintro x ⟨i, -⟩
  exact i.elim0

/-- A link with a component is not disjoint from itself. -/
theorem not_areDisjointFramedLinks_self {m : ℕ} (hm : m ≠ 0) (b : Fin m → ℝ × ℝ → M) :
    ¬ AreDisjointFramedLinks I b b := fun h =>
  Set.disjoint_left.1 h.2.2 (mem_bandSet b ⟨0, Nat.pos_of_ne_zero hm⟩ (s := 0) (t := 0) (by simp))
    (mem_bandSet b _ (by simp))

/-- An isotopy of framed links is a smooth family of framed links: the isotopies of the cores
follow. -/
theorem isFramedLinkIsotopy_iff {n : ℕ} (G : ℝ → Fin n → ℝ × ℝ → M) :
    IsFramedLinkIsotopy I G ↔
      (∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => G q.1 j q.2) ∧
        ∀ t ∈ Set.Icc (1 : ℝ) 2, IsBandFamily I (G t) := by
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun j => ⟨_, _, ?_, fun t ht => ?_, rfl, rfl⟩⟩⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.2, q.1 / (2 * Real.pi), (0 : ℝ)) :=
      contDiff_snd.prodMk ((contDiff_fst.div_const _).prodMk contDiff_const)
    exact ((h.1 j).comp hf.contMDiff).contMDiffOn
  · obtain ⟨K, hK⟩ := (h.2 t ht).exists_coreKnot j
    exact ⟨K, funext hK⟩

/-- The constant family of a framed link is an isotopy. -/
theorem isFramedLinkIsotopy_const {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) :
    IsFramedLinkIsotopy I fun _ => b :=
  (isFramedLinkIsotopy_iff _).2
    ⟨fun j => (hb.1 j).comp (contMDiff_iff_contDiff.2 contDiff_snd), fun _ _ => hb⟩

/-- An isotopy run backwards is an isotopy. -/
theorem isFramedLinkIsotopy_reverse {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M}
    (h : IsFramedLinkIsotopy I G) : IsFramedLinkIsotopy I fun t => G (3 - t) := by
  refine (isFramedLinkIsotopy_iff _).2 ⟨fun j => ?_, fun t ht => h.2.1 _ ?_⟩
  · have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (3 - q.1, q.2) :=
      (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
    exact (h.1 j).comp hf.contMDiff
  · obtain ⟨h1, h2⟩ := ht
    exact ⟨by linarith, by linarith⟩

/-- The two ends of an isotopy of framed knots are isotopic framed knots. -/
theorem isotopic_ends {F : ℝ → ℝ × ℝ → M}
    (h : IsFramedLinkIsotopy I fun t (_ : Fin 1) => F t) :
    (FramedLink.ofSet I (bandSet fun _ : Fin 1 => F 1)).IsotopicB
      (FramedLink.ofSet I (bandSet fun _ : Fin 1 => F 2)) :=
  FramedLink.isotopicB_ofSet_of_band_family (h.1 0) h.2.1

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] in
/-- An isotopy meets the empty link nowhere. -/
theorem isotopyIntersectionSet_fin_zero (F : ℝ → ℝ × ℝ → M) (b : Fin 0 → ℝ × ℝ → M) :
    isotopyIntersectionSet F b = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hp => hp.2.2.choose.elim0

omit [T2Space M] in
/-- The parity of an isotopy with the empty link is `0`, and no other. -/
theorem isTransverseIntersectionParity_fin_zero (F : ℝ → ℝ × ℝ → M) (b : Fin 0 → ℝ × ℝ → M)
    (d : ZMod 2) : IsTransverseIntersectionParity I F b d ↔ d = 0 := by
  simp [IsTransverseIntersectionParity, isotopyIntersectionSet_fin_zero, eq_comm]

omit [T2Space M] in
/-- An isotopy has at most one parity with a link. -/
theorem isTransverseIntersectionParity_unique {m : ℕ} {F : ℝ → ℝ × ℝ → M}
    {b : Fin m → ℝ × ℝ → M} {d d' : ZMod 2} (h : IsTransverseIntersectionParity I F b d)
    (h' : IsTransverseIntersectionParity I F b d') : d = d' :=
  h.2.2.symm.trans h'.2.2

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] in
/-- The points met on two links together are those met on the first and those met on the
second. -/
theorem isotopyIntersectionSet_append {m n : ℕ} (F : ℝ → ℝ × ℝ → M) (b : Fin m → ℝ × ℝ → M)
    (c : Fin n → ℝ × ℝ → M) :
    isotopyIntersectionSet F (Fin.append b c) =
      isotopyIntersectionSet F b ∪ isotopyIntersectionSet F c := by
  ext p
  simp only [isotopyIntersectionSet, Set.mem_union, Set.mem_ofPred_eq, exists_fin_add,
    Fin.append_left, Fin.append_right, and_or_left]

omit [T2Space M] in
/-- For a transverse isotopy and a single knot, the parity is a mod 2 intersection number in the
sense of `Knot.IsMod2IntersectionNumber`, the circle there being `ℝ / 2π ℤ`. -/
theorem isMod2IntersectionNumber_parity {F : ℝ → ℝ × ℝ → M} {b : Fin 1 → ℝ × ℝ → M} {d : ZMod 2}
    (K : Knot.Link I M 1) (hK : ∀ x, K 0 x = b 0 (x / (2 * Real.pi), 0))
    (hiso : ∃ K₁ K₂ : Set M, Knot.IsKnotIsotopy I K₁ K₂ (fun x t => F t (x / (2 * Real.pi), 0)) ∧
      Disjoint (Set.range (K 0)) (K₁ ∪ K₂))
    (hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => F q.1 q.2)
    (hper : ∀ t ∈ Set.Icc (1 : ℝ) 2, ∀ s r, F t (s + 1, r) = F t (s, r))
    (htr : ∀ x, ∀ t ∈ Set.Icc (1 : ℝ) 2, ∀ θ, F t (x / (2 * Real.pi), 0) = K 0 θ →
      ∀ v : E, ∃ (a : ℝ × ℝ) (c : ℝ),
        (show E from mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => F p.2 (p.1 / (2 * Real.pi), 0))
          (Set.univ ×ˢ Set.Icc 1 2) (x, t) a) + (show E from mfderiv 𝓘(ℝ, ℝ) I (K 0) θ c) = v)
    (hd : IsTransverseIntersectionParity I F b d) :
    Knot.IsMod2IntersectionNumber I (fun x t => F t (x / (2 * Real.pi), 0)) K d := by
  classical
  obtain ⟨-, hfin, rfl⟩ := hd
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hp : ∀ t ∈ Set.Icc (1 : ℝ) 2, ∀ x : ℝ, F t ((x + 2 * Real.pi) / (2 * Real.pi), 0) =
      F t (x / (2 * Real.pi), 0) := fun t ht x => by
    rw [add_div, div_self hπ.ne', hper t ht]
  refine ⟨hiso, fun x t => F t (x / (2 * Real.pi), 0), fun _ x t => F t (x / (2 * Real.pi), 0),
    hfin.toFinset.image (fun p => (2 * Real.pi * p.1, p.2)), fun x t ht => hp t ht x,
    fun _ _ x t ht => hp t ht x, ?_, ?_, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩,
    htr, fun p => ?_, ?_⟩
  · exact (hsm.comp (contMDiff_iff_contDiff.2
      (contDiff_snd.prodMk ((contDiff_fst.div_const _).prodMk contDiff_const)))).contMDiffOn
  · exact (hsm.continuous.comp (by fun_prop :
      Continuous fun q : ℝ × ℝ × ℝ => (q.2.2, (q.2.1 / (2 * Real.pi), (0 : ℝ))))).continuousOn
  · simp only [Finset.mem_image, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨q, ⟨⟨h0, h1⟩, h2, i, y, hq⟩, rfl⟩
      refine ⟨⟨by positivity, by nlinarith⟩, h2, 2 * Real.pi * y, ?_⟩
      rw [Subsingleton.elim i 0] at hq
      show K 0 _ = F q.2 (2 * Real.pi * q.1 / (2 * Real.pi), 0)
      rw [hK, mul_div_cancel_left₀ _ hπ.ne', mul_div_cancel_left₀ _ hπ.ne', hq]
    · rintro ⟨⟨h0, h1⟩, h2, θ, hθ⟩
      refine ⟨(p.1 / (2 * Real.pi), p.2), ⟨⟨by positivity, (div_lt_one hπ).2 h1⟩, h2, 0,
        θ / (2 * Real.pi), ?_⟩, Prod.ext (mul_div_cancel₀ _ hπ.ne') rfl⟩
      rw [← hK]
      exact hθ.symm
  · rw [Finset.card_image_of_injective _ fun p q h => ?_, Set.ncard_eq_toFinset_card _ hfin]
    simp only [Prod.mk.injEq, mul_eq_mul_left_iff, hπ.ne', or_false] at h
    exact Prod.ext h.1 h.2

end Links

/-! ### Choices of bands, and cores -/

section Thinning

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] in
/-- Thinning two families put together thins each of them. -/
theorem thinBand_append {m n : ℕ} (w : ℝ) (b : Fin m → ℝ × ℝ → M) (c : Fin n → ℝ × ℝ → M) :
    thinBand w (Fin.append b c) = Fin.append (thinBand w b) (thinBand w c) := by
  funext i q
  induction i using Fin.addCases <;> simp [thinBand]

/-- **Disjoint framed links have disjoint bands once these are thin.**  If the cores of two
families of bands are disjoint, there is a width below which the thinner bands are disjoint
framed links; conversely thinned disjoint bands have disjoint cores. -/
theorem exists_thin_areDisjointFramedLinks_iff {m n : ℕ} {b : Fin m → ℝ × ℝ → M}
    {c : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hc : IsBandFamily I c) :
    (∀ i j s s', b i (s, 0) ≠ c j (s', 0)) ↔
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
        AreDisjointFramedLinks I (thinBand w b) (thinBand w c) := by
  constructor
  · intro h
    have hbg := hb.isBandGerm
    have hcg := hc.isBandGerm
    have hg : IsBandGerm I (Fin.append b c) := by
      refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i j s s' e => ?_, fun i => ?_⟩
      · induction i using Fin.addCases with
        | left i => simpa using hbg.1 i
        | right i => simpa using hcg.1 i
      · induction i using Fin.addCases with
        | left i => simpa using hbg.2.1 i
        | right i => simpa using hcg.2.1 i
      · induction i using Fin.addCases with
        | left i => rw [Fin.append_left]; exact hbg.2.2.1 i
        | right i => rw [Fin.append_right]; exact hcg.2.2.1 i
      · induction i using Fin.addCases with
        | left i =>
          induction j using Fin.addCases with
          | left j =>
            rw [Fin.append_left, Fin.append_left] at e
            obtain ⟨rfl, hk⟩ := hbg.2.2.2.1 i j s s' e
            exact ⟨rfl, hk⟩
          | right j =>
            rw [Fin.append_left, Fin.append_right] at e
            exact absurd e (h i j s s')
        | right i =>
          induction j using Fin.addCases with
          | left j =>
            rw [Fin.append_right, Fin.append_left] at e
            exact absurd e.symm (h j i s' s)
          | right j =>
            rw [Fin.append_right, Fin.append_right] at e
            obtain ⟨rfl, hk⟩ := hcg.2.2.2.1 i j s s' e
            exact ⟨rfl, hk⟩
      · induction i using Fin.addCases with
        | left i => simpa using hbg.2.2.2.2 i
        | right i => simpa using hcg.2.2.2.2 i
    obtain ⟨ε, hε, hfam⟩ := exists_pos_forall_isBandFamily_thinBand
      (Φ := fun _ => Fin.append b c)
      (fun i => (hg.1 i).comp (contMDiff_iff_contDiff.2 contDiff_snd)) fun _ _ => hg
    refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun w hw hwε => ?_⟩
    rw [areDisjointFramedLinks_iff_append, ← thinBand_append]
    exact hfam 0 ⟨le_rfl, zero_le_one⟩ w hw (hwε.trans (min_le_left _ _))
  · rintro ⟨ε, hε, -, h⟩ i j s s' e
    exact Set.disjoint_left.1 (h ε hε le_rfl).2.2
      ⟨i, s, 0, by simp, by rw [thinBand_apply, mul_zero]⟩
      ⟨j, s', 0, by simp, by rw [thinBand_apply, mul_zero, e]⟩

variable {R : Type*} [CommRing R] (o : Manifold.Orientation I M) (A : Rˣ)

/-- Thinning the bands of two disjoint framed links does not change `p(L) ∪ L'`. -/
theorem threadUnion_thinBand {m n : ℕ} {b : Fin m → ℝ × ℝ → M} {c : Fin n → ℝ × ℝ → M}
    (h : AreDisjointFramedLinks I b c) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (p : R[X]) :
    threadUnion o A p (thinBand w b) (thinBand w c) = threadUnion o A p b c := by
  have e : thinBand w (Fin.append b c) = fun i q => Fin.append b c i (q.1, w * q.2) := by
    funext i q
    exact thinBand_apply w _ i q.1 q.2
  simp only [threadUnion_eq_threadFamily]
  rw [← thinBand_append, e]
  exact KCF.thread_comp_mul_snd ((areDisjointFramedLinks_iff_append b c).1 h)
    (fun _ => hw) (fun _ => hw1) _

/-- **The width is harmless.**  Any two widths at which the thinned bands are disjoint framed
links give the same element `p(L) ∪ L'`. -/
theorem threadUnion_thinBand_eq {m n : ℕ} {b : Fin m → ℝ × ℝ → M} {c : Fin n → ℝ × ℝ → M}
    {w w' : ℝ} (hw : 0 < w) (hw' : 0 < w')
    (h : AreDisjointFramedLinks I (thinBand w b) (thinBand w c))
    (h' : AreDisjointFramedLinks I (thinBand w' b) (thinBand w' c)) (p : R[X]) :
    threadUnion o A p (thinBand w b) (thinBand w c) =
      threadUnion o A p (thinBand w' b) (thinBand w' c) := by
  have key : ∀ {k : ℕ} (B : Fin k → ℝ × ℝ → M) (u v : ℝ), v ≠ 0 →
      thinBand u B = thinBand (u / v) (thinBand v B) := fun B u v hv => by
    funext i q
    obtain ⟨s, t⟩ := q
    rw [thinBand_apply, thinBand_apply, thinBand_apply]
    congr 2
    field_simp
  rcases le_total w w' with hle | hle
  · rw [key b w w' hw'.ne', key c w w' hw'.ne']
    exact threadUnion_thinBand o A h' (div_pos hw hw') ((div_le_one hw').2 hle) p
  · rw [key b w' w hw.ne', key c w' w hw.ne']
    exact (threadUnion_thinBand o A h (div_pos hw' hw) ((div_le_one hw).2 hle) p).symm

/-- **The parametrisation is harmless.**  Two choices of bands that sweep out the same annuli
give the same element `p(L) ∪ L'`. -/
theorem threadUnion_congr_band {m n : ℕ} {b b' : Fin m → ℝ × ℝ → M}
    {c c' : Fin n → ℝ × ℝ → M} (h : AreDisjointFramedLinks I b c)
    (h' : AreDisjointFramedLinks I b' c') (hb : ∀ i, band b i = band b' i)
    (hc : ∀ j, band c j = band c' j) (p : R[X]) :
    threadUnion o A p b c = threadUnion o A p b' c' := by
  have h1 := (areDisjointFramedLinks_iff_append b c).1 h
  have h2 := (areDisjointFramedLinks_iff_append b' c').1 h'
  have he : ∀ i, band (Fin.append b c) i = band (Fin.append b' c') i := by
    intro i
    induction i using Fin.addCases with
    | left i => simpa [band] using hb i
    | right i => simpa [band] using hc i
  simp only [threadUnion_eq_threadFamily, threadFamily]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact SkeinModule.mk_eq_of_isotopic o R A (Relation.EqvGen.symm _ _
    (FramedLink.isotopic_cableBands_of_band_eq h1 h2 he k _ _
      (coe_cable_eq_bandSet_cableBands h2 k) (coe_cable_eq_bandSet_cableBands h1 k)))

/-- The cores of the stages of an isotopy of framed links form, for each component, an isotopy of
knots `H` with `Hₜ` the core of the band at the time `t`. -/
theorem isKnotIsotopy_core {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M} (h : IsFramedLinkIsotopy I G)
    (j : Fin n) :
    Knot.IsKnotIsotopy I (range fun x => G 1 j (x / (2 * Real.pi), 0))
      (range fun x => G 2 j (x / (2 * Real.pi), 0)) fun x t => G t j (x / (2 * Real.pi), 0) :=
  let ⟨_, _, hs, hl, _⟩ := h.2.2 j
  ⟨hs, hl, rfl, rfl⟩

end Thinning

/-! ### Examples -/

section Examples

open scoped Real
open CableSanity

/-- The two round cylinders are disjoint links. -/
theorem areDisjointFramedLinks_cyl :
    AreDisjointFramedLinks (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => cyl 2 0)
      (fun _ : Fin 1 => cyl 2 1) := by
  rw [areDisjointFramedLinks_iff_append]
  have h : Fin.append (fun _ : Fin 1 => cyl 2 0) (fun _ : Fin 1 => cyl 2 1) = cyl 2 := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  exact isBandFamily_cyl 2

/-- Two round cylinders of height two whose cores lie half a unit apart overlap, so they are not
disjoint framed links. -/
theorem not_areDisjointFramedLinks_overlap :
    ¬ AreDisjointFramedLinks (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (fun _ : Fin 1 => verticalBand unitCircleCurve (fun _ => (0 : ℝ)) 1)
      (fun _ : Fin 1 => verticalBand unitCircleCurve (fun _ => (1 / 2 : ℝ)) 1) := fun h =>
  Set.disjoint_left.1 h.2.2 ⟨0, 0, 1 / 2, by norm_num, rfl⟩
    ⟨0, 0, 0, by norm_num, by simp [verticalBand]⟩

/-- A round cylinder rising at constant speed is an isotopy of framed knots. -/
theorem isFramedLinkIsotopy_rising :
    IsFramedLinkIsotopy (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (fun u (_ : Fin 1) => verticalBand unitCircleCurve (fun _ => u) 1) := by
  refine (isFramedLinkIsotopy_iff _).2 ⟨fun _ => ?_, fun u _ => bandConditions_cylinders (fun _ : Fin 1 => u) one_ne_zero
    (W := {t | |t| ≤ 1}) (fun i j _ _ _ _ _ => Subsingleton.elim i j)⟩
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => unitCircleCurve q.2.1 :=
    contDiff_unitCircleCurve.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.1 + 1 * q.2.2 := by fun_prop
  simpa [verticalBand] using h1.contMDiff.prodMk h2.contMDiff

/-- A family of round cylinders that jumps to another height is not an isotopy. -/
theorem not_isFramedLinkIsotopy_jump :
    ¬ IsFramedLinkIsotopy (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (fun u (_ : Fin 1) => verticalBand unitCircleCurve
        (fun _ => if u ≤ 3 / 2 then 0 else 10) 1) := by
  intro h
  have hc : Continuous fun u : ℝ => if u ≤ 3 / 2 then (0 : ℝ) else 10 := by
    have h1 := ((h.1 0).continuous.comp
      (by fun_prop : Continuous fun u : ℝ => (u, (0 : ℝ), (0 : ℝ)))).snd
    simpa [verticalBand, Function.comp_def] using h1
  obtain ⟨u, -, hu⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hc.continuousOn
    (show (5 : ℝ) ∈ Set.Icc _ _ by norm_num)
  dsimp only at hu
  split_ifs at hu <;> norm_num at hu

/-- Two round cylinders moving through each other are not an isotopy of framed links. -/
theorem not_isFramedLinkIsotopy_passing :
    ¬ IsFramedLinkIsotopy (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (fun u (j : Fin 2) => verticalBand unitCircleCurve
        (fun _ => if j = 0 then 6 * u - 9 else 9 - 6 * u) 1) := by
  intro h
  have h1 := ((h.2.1 (3 / 2) ⟨by norm_num, by norm_num⟩).2.2.2.1 0 1 0 0 0 0 (by norm_num)
    (by norm_num) (by simp [verticalBand]; norm_num)).1
  exact absurd h1 (by decide)

/-- The longitude pushed down from height `3` to height `-3` meets the meridian at height `0` in
the one point of parameters `(0, 3 / 2)`. -/
theorem isotopyIntersectionSet_torus :
    isotopyIntersectionSet
      (fun t (x : ℝ × ℝ) => (((1 : Circle), Circle.exp (2 * π * x.1)), 9 - 6 * t + x.2))
      (fun (_ : Fin 1) (x : ℝ × ℝ) => ((Circle.exp (2 * π * x.1), (1 : Circle)), x.2)) =
      {((0 : ℝ), (3 / 2 : ℝ))} := by
  ext ⟨x, t⟩
  simp only [isotopyIntersectionSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq,
    Set.mem_Ico, Set.mem_Icc]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, -, -, y, ⟨-, hx⟩, ht⟩
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 hx
    have hk' : x = k := by
      have : (2 * π) * x = (2 * π) * k := by linarith
      exact mul_left_cancel₀ (by positivity) this
    have hk0 : k = 0 := by
      have a1 : (0 : ℤ) ≤ k := by exact_mod_cast (hk' ▸ hx0 : (0 : ℝ) ≤ k)
      have a2 : k < 1 := by exact_mod_cast (hk' ▸ hx1 : (k : ℝ) < 1)
      omega
    exact ⟨by simp [hk', hk0], by linarith⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨le_rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩, 0, 0, by simp, by norm_num⟩

/-- The longitude which would cross the meridian only at the time `5 / 2`, after the end of the
isotopy, meets it nowhere. -/
theorem isotopyIntersectionSet_torus_late :
    isotopyIntersectionSet
      (fun t (x : ℝ × ℝ) => (((1 : Circle), Circle.exp (2 * π * x.1)), 15 - 6 * t + x.2))
      (fun (_ : Fin 1) (x : ℝ × ℝ) => ((Circle.exp (2 * π * x.1), (1 : Circle)), x.2)) = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro ⟨x, t⟩ ⟨-, ⟨-, ht⟩, i, y, h⟩
  have h2 := congrArg Prod.snd h
  simp only at h2 ht
  linarith

/-- Points met at the two ends of the isotopy count: a moving point that is on one fixed point at
the time `1` and on another at the time `2` meets them at exactly these times. -/
theorem isotopyIntersectionSet_ends :
    isotopyIntersectionSet (fun t (_ : ℝ × ℝ) => ((t, 0) : ℝ × ℝ))
      (fun (i : Fin 2) (_ : ℝ × ℝ) => (((i : ℕ) + 1, 0) : ℝ × ℝ)) = Set.Ico 0 1 ×ˢ {1, 2} := by
  ext ⟨x, t⟩
  simp only [isotopyIntersectionSet, Fin.exists_fin_two, exists_const, Set.mem_ofPred_eq,
    Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, and_true,
    Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_add, one_add_one_eq_two]
  constructor
  · exact fun ⟨hx, _, ht⟩ => ⟨hx, ht⟩
  · rintro ⟨hx, rfl | rfl⟩ <;> exact ⟨hx, by norm_num, by norm_num⟩

/-- Across meridians at the heights `0` and `2` there are two points. -/
theorem ncard_isotopyIntersectionSet_torus_two :
    (isotopyIntersectionSet
      (fun t (x : ℝ × ℝ) => (((1 : Circle), Circle.exp (2 * π * x.1)), 9 - 6 * t + x.2))
      (Fin.append
        (fun (_ : Fin 1) (x : ℝ × ℝ) => ((Circle.exp (2 * π * x.1), (1 : Circle)), x.2))
        (fun (_ : Fin 1) (x : ℝ × ℝ) => ((Circle.exp (2 * π * x.1), (1 : Circle)), 2 + x.2)))).ncard =
      2 := by
  have h2 : isotopyIntersectionSet
      (fun t (x : ℝ × ℝ) => (((1 : Circle), Circle.exp (2 * π * x.1)), 9 - 6 * t + x.2))
      (fun (_ : Fin 1) (x : ℝ × ℝ) => ((Circle.exp (2 * π * x.1), (1 : Circle)), 2 + x.2)) =
      {((0 : ℝ), (7 / 6 : ℝ))} := by
    ext ⟨x, t⟩
    simp only [isotopyIntersectionSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq,
      Set.mem_Ico, Set.mem_Icc]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, -, -, y, ⟨-, hx⟩, ht⟩
      obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 hx
      have hk' : x = k := by
        have : (2 * π) * x = (2 * π) * k := by linarith
        exact mul_left_cancel₀ (by positivity) this
      have hk0 : k = 0 := by
        have a1 : (0 : ℤ) ≤ k := by exact_mod_cast (hk' ▸ hx0 : (0 : ℝ) ≤ k)
        have a2 : k < 1 := by exact_mod_cast (hk' ▸ hx1 : (k : ℝ) < 1)
        omega
      exact ⟨by simp [hk', hk0], by linarith⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨le_rfl, by norm_num⟩, ⟨by norm_num, by norm_num⟩, 0, 0, by simp, by norm_num⟩
  rw [isotopyIntersectionSet_append, isotopyIntersectionSet_torus, h2,
    Set.singleton_union, Set.ncard_pair (by norm_num)]

/-- The horizontal band around the unit circle of space that has come down from height `3` to
height `-3` between the times `1` and `2`. -/
private noncomputable def sinking (t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos (2 * π * x.1), Real.sin (2 * π * x.1), 9 - 6 * t + x.2)

/-- The band around the vertical unit circle with centre `(1, 0, h)`. -/
private noncomputable def upright (h : ℝ) (x : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 + Real.sin (2 * π * x.1), x.2, h - Real.cos (2 * π * x.1))

/-- The band around the horizontal unit circle with centre `(2, 0, 0)`. -/
private noncomputable def touching (x : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (2 - Real.cos (2 * π * x.1), Real.sin (2 * π * x.1), x.2)

private theorem hasFDerivAt_sinking (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => sinking q.2 (q.1, 0))
      (((-Real.sin (2 * π * p.1) * (2 * π)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (((Real.cos (2 * π * p.1) * (2 * π)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((-6 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))) p := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (2 * π)
  simp only [sinking, add_zero]
  refine (h.cos.congr_fderiv ?_).prodMk ((h.sin.congr_fderiv ?_).prodMk ?_)
  · ext <;> simp [mul_assoc]
  · ext <;> simp [mul_assoc]
  · exact (((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul (6 : ℝ)).const_sub 9).congr_fderiv
      (by ext <;> simp)

private theorem hasFDerivAt_upright (h y : ℝ) :
    HasFDerivAt (fun y : ℝ => upright h (y, 0))
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((Real.cos (2 * π * y) * (2 * π), (0, Real.sin (2 * π * y) * (2 * π))) : ℝ × ℝ × ℝ)) y := by
  have d : HasDerivAt (fun y : ℝ => 2 * π * y) (2 * π) y := by
    simpa using (hasDerivAt_id y).const_mul (2 * π)
  simp only [upright]
  refine (d.sin.const_add 1).prodMk ((hasDerivAt_const y (0 : ℝ)).prodMk ?_) |>.hasFDerivAt
  simpa using d.cos.const_sub h

/-- The sinking circle is transverse to every upright circle. -/
private theorem isTransverseOn_sinking_upright (h : ℝ) :
    Manifold.IsTransverseOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ)
      (fun p : ℝ × ℝ => sinking p.2 (p.1, 0)) (fun y : ℝ => upright h (y, 0))
      (Set.univ ×ˢ Set.Icc 1 2) := by
  intro p _ y e
  refine ⟨(hasFDerivAt_sinking p).differentiableAt.mdifferentiableAt,
    (hasFDerivAt_upright h y).differentiableAt.mdifferentiableAt, ?_⟩
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, (hasFDerivAt_sinking p).fderiv,
    (hasFDerivAt_upright h y).fderiv, eq_top_iff]
  simp only [sinking, upright, Prod.mk.injEq, add_zero] at e
  obtain ⟨e1, e2, -⟩ := e
  have hc : Real.cos (2 * π * p.1) = 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * p.1), Real.neg_one_le_sin (2 * π * y)]
  have hs : Real.sin (2 * π * y) = 0 := by linarith
  have hy : Real.cos (2 * π * y) ≠ 0 := fun h0 => by
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * y)]
  intro v _
  obtain ⟨v1, v2, v3⟩ : ℝ × ℝ × ℝ := v
  refine Submodule.mem_sup.2 ⟨_, ⟨(v2 / (2 * π), -v3 / 6), rfl⟩, _,
    ⟨v1 / (Real.cos (2 * π * y) * (2 * π)), rfl⟩, ?_⟩
  show (_ + _ : ℝ × ℝ × ℝ) = (v1, v2, v3)
  have := Real.pi_ne_zero
  simp [hc, hs, e2]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (0 : ℝ) + v1 / (Real.cos (2 * π * y) * (2 * π)) * (Real.cos (2 * π * y) * (2 * π)) = v1
    field_simp
    ring
  · show 2 * π * (v2 / (2 * π)) + v1 / (Real.cos (2 * π * y) * (2 * π)) * 0 = v2
    field_simp
    ring
  · show (-6 : ℝ) * (-v3 / 6) + v1 / (Real.cos (2 * π * y) * (2 * π)) * 0 = v3
    ring

/-- The sinking circle meets the upright circle with centre at height `h`, for `3 < h + 1`
and `|h - 1| < 3`, in the one point `(0, (10 - h) / 6)`. -/
private theorem isotopyIntersectionSet_sinking {h : ℝ} (h1 : |h - 1| < 3) (h2 : 3 < h + 1) :
    isotopyIntersectionSet sinking (fun _ : Fin 1 => upright h) = {((0 : ℝ), (10 - h) / 6)} := by
  ext ⟨x, t⟩
  simp only [isotopyIntersectionSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq,
    Set.mem_Ico, Set.mem_Icc, sinking, upright, add_zero]
  rw [abs_lt] at h1
  constructor
  · rintro ⟨⟨hx0, hx1⟩, ⟨ht1, ht2⟩, -, y, e1, e2, e3⟩
    have hc : Real.cos (2 * π * x) = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (2 * π * x), Real.neg_one_le_sin (2 * π * y)]
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 hc
    have hk' : x = k := mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) (by linarith)
    have hk0 : k = 0 := by
      have a1 : (0 : ℤ) ≤ k := by exact_mod_cast (hk' ▸ hx0 : (0 : ℝ) ≤ k)
      have a2 : k < 1 := by exact_mod_cast (hk' ▸ hx1 : (k : ℝ) < 1)
      omega
    have hs : Real.sin (2 * π * y) = 0 := by linarith
    rcases Real.sin_eq_zero_iff_cos_eq.1 hs with hy | hy
    · exact ⟨by simp [hk', hk0], by linarith⟩
    · linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨⟨le_rfl, by norm_num⟩, ⟨by linarith, by linarith⟩, 0, 0, ?_⟩
    norm_num
    linarith

/-- A circle sinking through a linked upright circle has parity `1`. -/
theorem isTransverseIntersectionParity_sinking :
    IsTransverseIntersectionParity 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun t (x : ℝ × ℝ) => (Real.cos (2 * π * x.1), Real.sin (2 * π * x.1), 9 - 6 * t + x.2))
        (fun (_ : Fin 1) (x : ℝ × ℝ) =>
          (1 + Real.sin (2 * π * x.1), x.2, 7 / 2 - Real.cos (2 * π * x.1))) 1 := by
  have hs := isotopyIntersectionSet_sinking (h := 7 / 2) (by norm_num [abs_lt]) (by norm_num)
  show IsTransverseIntersectionParity 𝓘(ℝ, ℝ × ℝ × ℝ) sinking (fun _ : Fin 1 => upright (7 / 2)) 1
  exact ⟨fun _ => isTransverseOn_sinking_upright _, by simp [hs], by simp [hs]⟩

/-- That circle has no other parity. -/
theorem not_isTransverseIntersectionParity_sinking_zero :
    ¬ IsTransverseIntersectionParity 𝓘(ℝ, ℝ × ℝ × ℝ) sinking
        (fun _ : Fin 1 => upright (7 / 2)) 0 := fun h0 =>
  absurd (isTransverseIntersectionParity_unique h0 isTransverseIntersectionParity_sinking)
    (by decide)

/-- Only the times from `1` to `2` enter: a point moving along an axis which would touch a fixed
point at the time `5 / 2` has parity `0` with it. -/
theorem isTransverseIntersectionParity_late :
    IsTransverseIntersectionParity 𝓘(ℝ, ℝ × ℝ) (fun t (_ : ℝ × ℝ) => ((t, 0) : ℝ × ℝ))
      (fun (_ : Fin 1) (_ : ℝ × ℝ) => ((5 / 2, 0) : ℝ × ℝ)) 0 := by
  have hs : isotopyIntersectionSet (fun t (_ : ℝ × ℝ) => ((t, 0) : ℝ × ℝ))
      (fun (_ : Fin 1) (_ : ℝ × ℝ) => ((5 / 2, 0) : ℝ × ℝ)) = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro p ⟨-, ht, i, y, h⟩
    linarith [(Prod.mk.injEq _ _ _ _ ▸ h : p.2 = 5 / 2 ∧ (0 : ℝ) = 0).1, ht.2]
  refine ⟨fun i p hp y h => ?_, by simp [hs], by simp [hs]⟩
  linarith [congrArg Prod.fst h, hp.2.2]

/-- A circle that is only touched by the sinking circle has no parity: the isotopy is not
transverse to it. -/
theorem not_isTransverseIntersectionParity_touching (d : ZMod 2) :
    ¬ IsTransverseIntersectionParity 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun t (x : ℝ × ℝ) => (Real.cos (2 * π * x.1), Real.sin (2 * π * x.1), 9 - 6 * t + x.2))
      (fun (_ : Fin 1) (x : ℝ × ℝ) =>
        (2 - Real.cos (2 * π * x.1), Real.sin (2 * π * x.1), x.2)) d := by
  rintro ⟨h, -, -⟩
  obtain ⟨-, -, htop⟩ := h 0 ((0 : ℝ), (3 / 2 : ℝ)) ⟨trivial, by norm_num, by norm_num⟩ 0
    (by norm_num)
  have d1 := hasFDerivAt_sinking ((0 : ℝ), (3 / 2 : ℝ))
  have d2 : HasDerivAt (fun y : ℝ => touching (y, 0))
      ((0, (2 * π, 0)) : ℝ × ℝ × ℝ) 0 := by
    have d : HasDerivAt (fun y : ℝ => 2 * π * y) (2 * π) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * π)
    simp only [touching]
    refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ (hasDerivAt_const 0 (0 : ℝ)))
    · simpa using d.cos.const_sub 2
    · simpa using d.sin
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv] at htop
  change LinearMap.range (fderiv ℝ (fun q : ℝ × ℝ => sinking q.2 (q.1, 0)) _).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (fun y : ℝ => touching (y, 0)) 0).toLinearMap = ⊤ at htop
  rw [d1.fderiv, d2.hasFDerivAt.fderiv] at htop
  have hle : (⊤ : Submodule ℝ (ℝ × ℝ × ℝ)) ≤ LinearMap.ker (LinearMap.fst ℝ ℝ (ℝ × ℝ)) := by
    rw [← htop, sup_le_iff]
    constructor <;> rintro _ ⟨q, rfl⟩ <;> simp
  have := hle (x := ((1, (0, 0)) : ℝ × ℝ × ℝ)) trivial
  simp at this

/-- The overlapping cylinders, made thinner, are disjoint framed links. -/
theorem exists_thin_areDisjointFramedLinks_overlap :
    ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧ AreDisjointFramedLinks (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (thinBand w fun _ : Fin 1 => verticalBand unitCircleCurve (fun _ => (0 : ℝ)) 1)
      (thinBand w fun _ : Fin 1 => verticalBand unitCircleCurve (fun _ => (1 / 2 : ℝ)) 1) := by
  have hb := bandConditions_cylinders (fun _ : Fin 1 => (0 : ℝ)) one_ne_zero
    (W := {t | |t| ≤ 1}) fun i j _ _ _ _ _ => Subsingleton.elim i j
  have hc := bandConditions_cylinders (fun _ : Fin 1 => (1 / 2 : ℝ)) one_ne_zero
    (W := {t | |t| ≤ 1}) fun i j _ _ _ _ _ => Subsingleton.elim i j
  obtain ⟨ε, hε, hε1, h⟩ := (exists_thin_areDisjointFramedLinks_iff hb hc).1
    fun i j s s' e => by
      have := congrArg Prod.snd e
      norm_num [verticalBand] at this
  exact ⟨ε, hε, hε1, h ε hε le_rfl⟩

open LaurentPolynomial in
/-- **The framing has to move with the knot.**  In Euclidean space there are two framed knots
with the same core, hence joined by the constant isotopy of knots, that no isotopy of framed
links joins, and whose elements `p(∅) ∪ K` differ: without the framing the comparison of
`p(K) ∪ K₁` with `p(K) ∪ K₂` along an isotopy would be false. -/
theorem exists_isKnotIsotopy_not_isFramedLinkIsotopy :
    ∃ β β' : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) β ∧
      IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) β' ∧
      (∀ s, β' 0 (s, 0) = β 0 (s, 0)) ∧
      Knot.IsKnotIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (range fun x => β 0 (x / (2 * π), 0)) (range fun x => β' 0 (x / (2 * π), 0))
        (fun x _ => β 0 (x / (2 * π), 0)) ∧
      (¬ ∃ G, IsFramedLinkIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) G ∧ G 1 = β ∧ G 2 = β') ∧
      ∀ p : ℤ[T;T⁻¹][X],
        threadUnion (Manifold.Orientation.euclidean 3) (isUnit_T (R := ℤ) 1).unit p Fin.elim0 β ≠
          threadUnion (Manifold.Orientation.euclidean 3) (isUnit_T (R := ℤ) 1).unit p Fin.elim0
            β' := by
  set K := Knot.radialCircle
  obtain ⟨ε, hε, hK⟩ := K.exists_pos_isBandFamily
  obtain ⟨ε', hε', hK'⟩ := (K.twist fun _ => 1).exists_pos_isBandFamily
  have hb := hK ε hε le_rfl
  have hb' := hK' ε' hε' le_rfl
  have hcore : ∀ s, (K.twist fun _ => 1).bandOfWidth ε' 0 (s, 0) = K.bandOfWidth ε 0 (s, 0) :=
    fun s => by simp [Knot.FramedLink.bandOfWidth_zero_right, Knot.FramedLink.twist_toLink]
  have hfr : ((K.twist fun _ => 1).bandLink ε' hb').framing = (K.bandLink ε hb).framing + 1 := by
    rw [K.framing_bandLink_twist _ hb hε hb' hε']
    simp
  refine ⟨_, _, hb, hb', hcore, ?_, ?_, fun p hp => ?_⟩
  · refine ⟨?_, fun t _ => ?_, rfl, congrArg range (funext fun x => (hcore _).symm)⟩
    · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1 / (2 * π), (0 : ℝ)) :=
        (contDiff_fst.div_const _).prodMk contDiff_const
      exact ((hb.1 0).comp hf.contMDiff).contMDiffOn
    · obtain ⟨L, hL⟩ := hb.exists_coreKnot 0
      exact ⟨L, funext hL⟩
  · rintro ⟨G, hG, h1, h2⟩
    have e : ∀ t, (fun _ : Fin 1 => G t 0) = G t := fun t =>
      funext fun i => by rw [Subsingleton.elim i 0]
    have hiso := isotopic_ends (F := fun t => G t 0) (show IsFramedLinkIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) fun t (_ : Fin 1) => G t 0 by
      rwa [show (fun t (_ : Fin 1) => G t 0) = G from funext e])
    have e1 : FramedLink.ofSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (bandSet fun _ : Fin 1 => G 1 0) =
        K.bandLink ε hb := FramedLink.ext (by
      rw [e, h1, FramedLink.coe_ofSet_bandSet hb, Knot.FramedLink.coe_bandLink])
    have e2 : FramedLink.ofSet 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (bandSet fun _ : Fin 1 => G 2 0) =
        (K.twist fun _ => 1).bandLink ε' hb' := FramedLink.ext (by
      rw [e, h2, FramedLink.coe_ofSet_bandSet hb', Knot.FramedLink.coe_bandLink])
    rw [e1, e2] at hiso
    have := hiso.framing_eq
    linarith
  · have hel : ∀ {β : Fin 1 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)},
        IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) β →
        IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (Fin.append (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) β) := fun h => by
      rw [Fin.elim0_append]
      exact h.reindex (σ := Fin.cast (zero_add 1)) (Fin.cast_injective _)
    rw [threadUnion_fin_zero_left _ _ p _ (hel hb) (K.bandLink ε hb) rfl,
      threadUnion_fin_zero_left _ _ p _ (hel hb') _ (Knot.FramedLink.coe_bandLink _ _ hb')] at hp
    have h2 := congrArg (SkeinModule.bracket (isUnit_T (R := ℤ) 1).unit) hp
    obtain ⟨P, oP, hP⟩ := Diagram.PD.exists_isDiagramOf_link K.toLink
    have hcode : ∀ (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (_ : L.toLink = K.toLink)
        (v : ℝ) (h : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (L.bandOfWidth v)),
        KauffmanSphere.IsCode (L.bandLink v h) P := fun L hL v h => by
      refine ⟨_, L.bandOfWidth v, h, oP, Knot.FramedLink.coe_bandLink _ _ h, ?_⟩
      have hcoreL : KauffmanSphere.coreLink (L.bandOfWidth v) h = K.toLink := hL ▸
        Knot.Link.ext fun l t => by
          rw [KauffmanSphere.coreLink_apply, Knot.FramedLink.bandOfWidth_zero_right,
            show 2 * π * (t / (2 * π)) = t by field_simp]
      rw [hcoreL]
      exact hP
    rw [SkeinModule.bracket_mk, SkeinModule.bracket_mk,
      FramedLink.bracket_eq_of_isCode _ (hcode K rfl ε hb),
      FramedLink.bracket_eq_of_isCode _ (hcode (K.twist fun _ => 1) rfl ε' hb'),
      mul_left_inj' (LinkPoly.bracketAt_T_ne_zero P), Units.val_inj] at h2
    have := neg_T_pow_three_zpow_injective h2
    linarith

end Examples

/-! ### An unknot linked once with a threaded knot -/

section Linked

open scoped Real
open CableSanity

/-- The band, before the stacking, of the upright circle linked with the unit circle. -/
noncomputable def meridianBand (_ : Fin 1) (q : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  ((1 + Real.cos (2 * π * q.1) / 2, q.2 / 4), 2 * Real.sin (2 * π * q.1))

/-- The horizontal circle that comes down through the upright one. -/
noncomputable def descendingBand (t : ℝ) (q : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  (unitCircleCurve q.1,
    (2 - t) * (3 * Real.exp (q.2 / 4)) + (t - 1) * -Real.exp (-(q.2 / 4)))

/-- The upright band is a framed knot. -/
theorem isBandFamily_meridianBand : IsBandFamily (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) meridianBand := by
  have hd : ∀ q : ℝ × ℝ, HasFDerivAt (meridianBand 0)
      ((((-Real.sin (2 * π * q.1) * π) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((1 / 4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
          ((4 * π * Real.cos (2 * π * q.1)) • ContinuousLinearMap.fst ℝ ℝ ℝ)) q := by
    intro q
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_mul (2 * π)
    refine (((h.cos.mul_const (1 / 2 : ℝ)).const_add 1).congr_of_eventuallyEq ?_ |>.congr_fderiv
      ?_ |>.prodMk (((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).mul_const (1 / 4 : ℝ)).congr_fderiv
        ?_ |>.congr_of_eventuallyEq ?_)).prodMk ((h.sin.const_mul (2 : ℝ)).congr_fderiv ?_)
    · exact .of_forall fun p => by ring
    · ext <;> simp; ring
    · ext <;> simp
    · exact .of_forall fun p => by ring
    · ext <;> simp; ring
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t _ => ?_, fun i j s t s' t' _ _ h => ?_,
    fun i s t _ => ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiff_iff_contDiff.2 (by unfold meridianBand; fun_prop)
  · simp [meridianBand, mul_add, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv,
      Subsingleton.elim i 0, (hd (s, t)).fderiv]
    intro u v huv
    have e2 := congrArg (fun w : (ℝ × ℝ) × ℝ => w.1.2) huv
    have e1 := congrArg (fun w : (ℝ × ℝ) × ℝ => w.1.1) huv
    have e3 := congrArg (fun w : (ℝ × ℝ) × ℝ => w.2) huv
    change -Real.sin (2 * π * s) * π * u.1 = -Real.sin (2 * π * s) * π * v.1 at e1
    change (1 / 4 : ℝ) * u.2 = 1 / 4 * v.2 at e2
    change 4 * π * Real.cos (2 * π * s) * u.1 = 4 * π * Real.cos (2 * π * s) * v.1 at e3
    replace e2 : u.2 = v.2 := by linarith
    refine Prod.ext ?_ e2
    by_contra hne
    have hs : Real.sin (2 * π * s) = 0 :=
      neg_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_mul_left_iff.1 e1).resolve_left hne)).resolve_right
        Real.pi_ne_zero)
    have hc : Real.cos (2 * π * s) = 0 :=
      (mul_eq_zero.1 ((mul_eq_mul_left_iff.1 e3).resolve_left hne)).resolve_left (by positivity)
    have := Real.sin_sq_add_cos_sq (2 * π * s)
    simp [hs, hc] at this
  · simp only [meridianBand, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨Subsingleton.elim i j, by linarith, ?_⟩
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj (θ := 2 * π * s') (ψ := 2 * π * s) (by linarith) (by linarith))
    exact ⟨k, mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) (by linear_combination hk)⟩
  · exact BoundarylessManifold.isInteriorPoint

/-- The cores of the two circles meet once, at the time `(7 - exp (-2)) / 4`. -/
theorem descending_meets_meridian (x t y : ℝ) (ht : t ∈ Set.Icc (1 : ℝ) 2)
    (h : descendingBand t (x, 0) =
      ((meridianBand 0 (y, 0)).1, Real.exp (meridianBand 0 (y, 0)).2)) :
    Real.cos (2 * π * x) = 1 ∧ Real.sin (2 * π * x) = 0 ∧ Real.cos (2 * π * y) = 0 ∧
      Real.sin (2 * π * y) = -1 ∧ t = (7 - Real.exp (-2)) / 4 := by
  simp only [descendingBand, meridianBand, unitCircleCurve, Prod.mk.injEq, zero_div, neg_zero,
    Real.exp_zero, mul_one, mul_neg] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hy := Real.sin_sq_add_cos_sq (2 * π * y)
  have hx := Real.sin_sq_add_cos_sq (2 * π * x)
  have hy1 := Real.neg_one_le_cos (2 * π * y)
  have hc : Real.cos (2 * π * x) = 1 := by nlinarith
  have hc' : Real.cos (2 * π * y) = 0 := by linarith
  have hs : Real.sin (2 * π * y) = -1 := by
    rcases mul_self_eq_one_iff.1 (show Real.sin (2 * π * y) * Real.sin (2 * π * y) = 1 by
      nlinarith) with e | e
    · have h5 : (2 : ℝ) + 1 ≤ Real.exp 2 := Real.add_one_le_exp 2
      have h6 : (3 : ℝ) < Real.exp 2 := by
        have h7 := Real.add_one_le_exp (1 : ℝ)
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      rw [e, mul_one] at h3
      linarith [ht.1]
    · exact e
  refine ⟨hc, h2, hc', hs, ?_⟩
  rw [hs, show (2 : ℝ) * -1 = -2 by norm_num] at h3
  linarith

/-- The upright circle in the upper half of space. -/
noncomputable def raisedMeridian (i : Fin 1) (q : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  ((meridianBand i q).1, Real.exp (meridianBand i q).2)

/-- The raised upright band is a framed knot. -/
theorem isBandFamily_raisedMeridian : IsBandFamily (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) raisedMeridian :=
  isBandFamily_meridianBand.prodMap_id Real.contDiff_exp fun r => by
    rw [Real.deriv_exp]; exact Real.exp_pos r

/-- Each stage of the descending circle is a framed knot. -/
theorem isBandFamily_descendingBand {t : ℝ} (ht : t ∈ Set.Icc (1 : ℝ) 2) :
    IsBandFamily (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => descendingBand t := by
  have hd : ∀ r : ℝ, HasDerivAt
      (fun r => (2 - t) * (3 * Real.exp (r / 4)) + (t - 1) * -Real.exp (-(r / 4)))
      ((2 - t) * (3 * (Real.exp (r / 4) * (1 / 4))) +
        (t - 1) * -(Real.exp (-(r / 4)) * -(1 / 4))) r := fun r => by
    have h := (hasDerivAt_id r).div_const 4
    exact ((h.exp.const_mul 3).const_mul _).add ((h.neg.exp.neg).const_mul _)
  have h0 : IsBandFamily
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => verticalBand unitCircleCurve (fun _ => (0 : ℝ)) 1 :=
    bandConditions_cylinders (fun _ : Fin 1 => (0 : ℝ)) one_ne_zero (W := {t | |t| ≤ 1})
      fun i j _ _ _ _ _ => Subsingleton.elim i j
  have h1 := h0.prodMap_id
    (h := fun r => (2 - t) * (3 * Real.exp (r / 4)) + (t - 1) * -Real.exp (-(r / 4)))
    (by fun_prop) fun r => by
      rw [(hd r).deriv]
      have e1 := Real.exp_pos (r / 4)
      have e2 := Real.exp_pos (-(r / 4))
      rcases lt_or_ge t 2 with h | h <;> nlinarith [ht.1, ht.2]
  refine (congrArg (IsBandFamily (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) ?_).mp h1
  funext i q
  simp [descendingBand, verticalBand]

/-- At the beginning and at the end the descending band misses the upright one. -/
theorem disjoint_raisedMeridian_descendingBand {t : ℝ} (ht : t = 1 ∨ t = 2) :
    Disjoint (bandSet raisedMeridian) (bandSet fun _ : Fin 1 => descendingBand t) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, y, r, hr, rfl⟩ ⟨_, x, u, hu, he⟩
  simp only [raisedMeridian, descendingBand, meridianBand, unitCircleCurve, Prod.mk.injEq] at he
  obtain ⟨⟨h1, h2⟩, h3⟩ := he
  rcases ht with rfl | rfl <;> norm_num at h3
  · have hr' := abs_le.1 hr
    have hu' := abs_le.1 hu
    have hx := Real.sin_sq_add_cos_sq (2 * π * x)
    have hy := Real.sin_sq_add_cos_sq (2 * π * y)
    have hy1 := Real.neg_one_le_cos (2 * π * y)
    have hc1 : Real.cos (2 * π * y) ≤ 0 := by linarith [Real.cos_le_one (2 * π * x)]
    have hx2 : 15 / 16 ≤ Real.cos (2 * π * x) ^ 2 := by nlinarith
    have hc2 : -(1 / 10) ≤ Real.cos (2 * π * y) := by
      by_contra hc
      nlinarith [lt_of_not_ge hc]
    have e1 : Real.exp (u / 4) ≤ Real.exp (1 / 4) := Real.exp_le_exp.2 (by linarith)
    have e2 : Real.exp (-(1 / 4)) ≤ Real.exp (u / 4) := Real.exp_le_exp.2 (by linarith)
    have e3 := Real.add_one_le_exp (-(1 / 4) : ℝ)
    by_cases hs : Real.sin (2 * π * y) ≤ 0
    · linarith [Real.exp_le_one_iff.2 (show 2 * Real.sin (2 * π * y) ≤ 0 by linarith)]
    · have hs1 : (19 / 20 : ℝ) ≤ Real.sin (2 * π * y) := by nlinarith
      have e5 : Real.exp (1 / 4) * Real.exp (33 / 20) ≤ Real.exp (2 * Real.sin (2 * π * y)) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      have e6 : (10 / 3 : ℝ) - 1 / 100 ≤ Real.exp (33 / 20) := by
        rw [show (33 / 20 : ℝ) = 33 / 40 + 33 / 40 by norm_num, Real.exp_add]
        nlinarith [Real.add_one_le_exp (33 / 40 : ℝ)]
      nlinarith [Real.exp_pos (1 / 4)]
  · linarith [Real.exp_pos (-(u / 4)), Real.exp_pos (2 * Real.sin (2 * π * y))]

/-- The descent is transverse to the upright circle. -/
theorem isTransverseOn_descendingBand (i : Fin 1) :
    Manifold.IsTransverseOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
      (fun q : ℝ × ℝ => descendingBand q.2 (q.1, 0)) (fun y : ℝ => raisedMeridian i (y, 0))
      (Set.univ ×ˢ Set.Icc 1 2) := by
  intro p hp y e
  rw [Subsingleton.elim i 0] at e ⊢
  obtain ⟨hc, hs, hc', hs', -⟩ := descending_meets_meridian _ _ _ hp.2 e
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (2 * π)
  have d1 : HasFDerivAt (fun q : ℝ × ℝ => descendingBand q.2 (q.1, 0))
      ((((-Real.sin (2 * π * p.1) * (2 * π)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((Real.cos (2 * π * p.1) * (2 * π)) • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
          ((-4 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    simp only [descendingBand, unitCircleCurve, zero_div, neg_zero, Real.exp_zero, mul_one]
    refine ((h.cos.congr_fderiv ?_).prodMk (h.sin.congr_fderiv ?_)).prodMk ?_
    · ext <;> simp [mul_assoc]
    · ext <;> simp [mul_assoc]
    · exact ((((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_sub 2).mul_const 3).add
        (((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub_const 1).mul_const (-1))).congr_fderiv
          (by ext <;> simp; norm_num)
  have d2 : HasDerivAt (fun y : ℝ => raisedMeridian 0 (y, 0))
      ((-Real.sin (2 * π * y) * (2 * π) / 2, 0),
        Real.exp (2 * Real.sin (2 * π * y)) * (2 * (Real.cos (2 * π * y) * (2 * π)))) y := by
    have d : HasDerivAt (fun y : ℝ => 2 * π * y) (2 * π) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * π)
    exact (((d.cos.div_const 2).const_add 1).prodMk
      (by simpa using hasDerivAt_const y ((0 : ℝ) / 4))).prodMk ((d.sin.const_mul 2).exp)
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  refine ⟨d1.differentiableAt.mdifferentiableAt, d2.differentiableAt.mdifferentiableAt, ?_⟩
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, d1.fderiv, d2.hasFDerivAt.fderiv, eq_top_iff]
  simp only [hc, hs, hc', hs']
  intro v _
  obtain ⟨⟨v1, v2⟩, v3⟩ : (ℝ × ℝ) × ℝ := v
  refine Submodule.mem_sup.2 ⟨_, ⟨(v2 / (2 * π), -v3 / 4), rfl⟩, _, ⟨v1 / π, rfl⟩, ?_⟩
  show (_ + _ : (ℝ × ℝ) × ℝ) = ((v1, v2), v3)
  have := Real.pi_ne_zero
  simp
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · show (0 : ℝ) + v1 / π * π = v1
    field_simp
    ring
  · show 2 * π * (v2 / (2 * π)) + v1 / π * 0 = v2
    field_simp
    ring
  · show (-4 : ℝ) * (-v3 / 4) + v1 / π * 0 = v3
    ring

/-- The descent meets the upright circle in one point. -/
theorem isotopyIntersectionSet_descendingBand :
    isotopyIntersectionSet descendingBand raisedMeridian =
      {((0 : ℝ), (7 - Real.exp (-2)) / 4)} := by
  ext ⟨x, t⟩
  simp only [isotopyIntersectionSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, ht, i, y, e⟩
    rw [Subsingleton.elim i 0] at e
    obtain ⟨hc, -, -, -, rfl⟩ := descending_meets_meridian _ _ _ ht e
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 hc
    have hk' : x = k := mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) (by linarith)
    have hk0 : k = 0 := by
      have a1 : (0 : ℤ) ≤ k := by exact_mod_cast (hk' ▸ hx.1 : (0 : ℝ) ≤ k)
      have a2 : k < 1 := by exact_mod_cast (hk' ▸ hx.2 : (k : ℝ) < 1)
      omega
    exact ⟨by simp [hk', hk0], rfl⟩
  · rintro ⟨rfl, rfl⟩
    have h1 := Real.exp_pos (-2 : ℝ)
    have h2 : Real.exp (-2 : ℝ) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    refine ⟨⟨le_rfl, by norm_num⟩, ⟨by linarith, by linarith⟩, 0, -1 / 4, ?_⟩
    simp only [raisedMeridian, descendingBand, meridianBand, unitCircleCurve]
    rw [show 2 * π * (-1 / 4 : ℝ) = -(π / 2) by ring]
    norm_num
    ring

/-- Beside a threaded knot in the upper half, the circle in the lower half is worth the value of
the trivial knot. -/
theorem threadUnion_split_circle (oP : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
    {R : Type*} [CommRing R] (A : Rˣ) (p : R[X]) :
    threadUnion (thickenedOrientation oP) A p raisedMeridian
        (fun _ : Fin 1 => descendingBand 2) =
      -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) •
        thread (thickenedOrientation oP) A p raisedMeridian := by
  set c : Fin 1 → ℝ × ℝ → (ℝ × ℝ) × ℝ := fun i q => cyl 1 i (q.1, 1 / 4 * q.2) with hcdef
  have hc : IsBandFamily (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) c := by
    have h : c = fun _ : Fin 1 => verticalBand unitCircleCurve (fun _ => (0 : ℝ)) (1 / 4) := by
      funext i q
      simp [hcdef, Subsingleton.elim i 0, cyl, verticalBand, unitCircleCurve]
    rw [h]
    exact bandConditions_cylinders (fun _ : Fin 1 => (0 : ℝ)) (by norm_num) (W := {t | |t| ≤ 1})
      fun i j _ _ _ _ _ => Subsingleton.elim i j
  have hlow : (fun _ : Fin 1 => descendingBand 2) =
      fun j q => ((c j q).1, -Real.exp (-(c j q).2)) := by
    funext j q
    simp [hcdef, descendingBand, cyl, unitCircleCurve, Subsingleton.elim j 0]
    norm_num
    ring
  have hz := threadUnion_stack oP A isBandFamily_meridianBand
    (show IsBandFamily (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (Fin.elim0 : Fin 0 → ℝ × ℝ → (ℝ × ℝ) × ℝ) from
      ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩)
    p Fin.elim0
  rw [threadUnion_fin_zero_right] at hz
  unfold thread at hz
  rw [thread_fin_zero _ _ _ (Fin.elim0 : Fin 0 → ℝ × ℝ → (ℝ × ℝ) × ℝ), ← SkeinAlgebra.one_def,
    mul_one] at hz
  have hb : thread (thickenedOrientation oP) A p raisedMeridian =
      thread (thickenedOrientation oP) A p meridianBand := by
    unfold thread
    rw [← hz]
    congr 1
    funext i q
    rw [show i = Fin.castAdd 0 i from rfl, Fin.append_left]
    rfl
  rw [hlow, hb, show raisedMeridian =
      fun i q => ((meridianBand i q).1, Real.exp (meridianBand i q).2) from rfl,
    threadUnion_above oP A isBandFamily_meridianBand hc,
    show thread (thickenedOrientation oP) A X c =
        thread (thickenedOrientation oP) A X (cyl 1) from
      KCF.thread_comp_mul_snd (isBandFamily_cyl 1) (fun _ => by norm_num)
        (fun _ => by norm_num) _,
    ThreadingSanity.thread_cyl_eq_eval, eval_X, ← SkeinAlgebra.one_def, mul_smul_comm, mul_one]

/-- **Passing a knot through a threaded knot.**  An unknot linked once with a knot threaded by
`T_N` is worth `μ λ₀` times the threaded knot alone, with `μ = ξ ^ (2 N)` and
`λ₀ = -(ξ² + ξ⁻²)` the value of the trivial knot. -/
theorem threadUnion_linked_circle (oP : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (ξ : ℂˣ)
    {N : ℕ} (hN : 0 < N) (hξ : ((ξ : ℂ) ^ 4) ^ N = 1) :
    threadUnion (thickenedOrientation oP) ξ (Chebyshev.C ℂ N) raisedMeridian
        (fun _ : Fin 1 => descendingBand 1) =
      ((ξ : ℂ) ^ (2 * N) * -((ξ : ℂ) ^ 2 + ((ξ⁻¹ : ℂˣ) : ℂ) ^ 2)) •
        thread (thickenedOrientation oP) ξ (Chebyshev.C ℂ N) raisedMeridian := by
  have hE : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by simp [Module.finrank_prod]
  have hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ)
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ fun q : ℝ × ℝ × ℝ => descendingBand q.1 q.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiff_iff_contDiff.2 (by unfold descendingBand unitCircleCurve; fun_prop)
  have hsnoc : ∀ β : ℝ × ℝ → (ℝ × ℝ) × ℝ,
      Fin.snoc (Fin.elim0 : Fin 0 → ℝ × ℝ → (ℝ × ℝ) × ℝ) β = fun _ : Fin 1 => β :=
    fun β => funext fun i => by
      have : i = Fin.last 0 := Fin.ext (by omega)
      rw [this, Fin.snoc_last]
  have happ : ∀ t, t = 1 ∨ t = 2 →
      IsBandFamily (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (Fin.append raisedMeridian (Fin.snoc
        (Fin.elim0 : Fin 0 → ℝ × ℝ → (ℝ × ℝ) × ℝ) (descendingBand t))) := fun t ht => by
    rw [hsnoc]
    exact isBandFamily_raisedMeridian.append (isBandFamily_descendingBand
      (by rcases ht with rfl | rfl <;> constructor <;> norm_num))
      (disjoint_raisedMeridian_descendingBand ht)
  obtain ⟨-, hjump⟩ := Transparency.threadFamily_chebyshev_append_snoc
    hE (thickenedOrientation oP) ξ hN hξ hF (fun t ht => isBandFamily_descendingBand ht)
    (happ 1 (Or.inl rfl)) (happ 2 (Or.inr rfl)) (fun _ _ _ i => i.elim0)
    isTransverseOn_descendingBand
  change _ = ((ξ : ℂ) ^ (2 * N)) ^
    (((isotopyIntersectionSet descendingBand raisedMeridian).ncard : ℕ) : ZMod 2).val • _ at hjump
  rw [isotopyIntersectionSet_descendingBand, Set.ncard_singleton, Nat.cast_one, ZMod.val_one,
    pow_one, hsnoc, hsnoc, ← threadUnion_eq_threadFamily, ← threadUnion_eq_threadFamily,
    threadUnion_split_circle, smul_smul] at hjump
  exact hjump

end Linked

end Skein.ThreadUnionSanity
