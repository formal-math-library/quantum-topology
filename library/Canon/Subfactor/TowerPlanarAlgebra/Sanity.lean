import Canon.Subfactor.TowerPlanarAlgebra
import Canon.Subfactor.Extremal.Sanity
import Canon.Lemmas.PlanarAlgebra.JonesRelations
import Canon.Lemmas.PlanarAlgebra.PresentationBasics
import Canon.Lemmas.PlanarAlgebra.RightTrace
import Canon.Lemmas.Subfactor.TowerExtremal
import Canon.Lemmas.Subfactor.TowerLeftExpectation
import Canon.Lemmas.Subfactor.TowerLimit
import Canon.Lemmas.Subfactor.TowerMatching
import Canon.Lemmas.Subfactor.TowerPresentationProperties
import Canon.Lemmas.Subfactor.TowerPlanarExtremal
import Canon.Lemmas.Subfactor.TowerPresentationUnique
import Canon.Subfactor.TraceExpectation.Sanity
import Canon.Subfactor.Witnesses.RelativeCommutantFinite

/-!
# Tests for the planar algebra of a Jones tower

* Existence: the tower of every extremal inclusion has such a presentation; in particular one of
  an inclusion of index four, whose loop parameter is `2`, with a first space that is not made of
  scalars.
* Uniqueness: the values of the presentation on all tangles are determined.
* A Jones tower with such a presentation comes from an extremal inclusion.
* The loop parameter is forced: it is the loop value of both shadings, at least `1`, and its square
  is the index.  So the same tower has none for another parameter.
* Values: on a box with one string both closures give `δ` times the trace, and the right trace of
  the first Jones projection is `1`.
-/

namespace Subfactor

namespace TowerPlanarAlgebraSanity

open PlanarAlgebraB VonNeumannAlgebra

universe u v

variable {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-! ### Existence -/

/-- **Existence.** The Jones tower of an extremal inclusion of index `δ ^ 2` has a planar algebra
with loop parameter `δ`. -/
theorem exists_isTowerPlanarAlgebra (hJ : IsJonesTower N M T e tr) (hext : IsExtremal N M)
    {δ : ℝ} (hδ : 0 < δ) (hindex : jonesIndex N M = ENNReal.ofReal (δ ^ 2)) :
    ∃ (incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1)))
      (Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
        (fun k => relativeCommutant (T 0) (T k)) incl),
      IsTowerPlanarAlgebra N M δ T e tr Φ := by
  have h : IsAlgebraicJonesTower T e tr := hJ.isAlgebraic
  have hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹ := Tower.tr_e_one_eq_of_jonesIndex_eq hJ hδ hindex
  have hc0 := Tower.exists_eq_smul_one_of_mem_relativeCommutant_zero hJ
  have hc1 := Tower.exists_eq_smul_one_of_mem_relativeCommutant_one hJ
  obtain ⟨n, a, b, hab, hex⟩ := Tower.exists_isBasisPair_of_isExtremal hJ hext
  obtain ⟨Φ, hΦ⟩ := Tower.exists_isTowerPresentation h hδ hτ
  have hδ0 : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  have hE := Tower.isTraceExpectation_cexp h
  have hE' : ∀ k, IsTraceExpectation tr (relativeCommutant (T 1) (T k))
      (relativeCommutant (T 0) (T k)) (fun x => tr (e 1) • ∑ j, a j * x * b j) :=
    Tower.isTraceExpectation_sum_mul_mul h hab hex hc0
  have hbox : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x := fun k x => hΦ.toFun_box h x
  have hcap : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
        (δ : ℂ) • (tr (e 1) • ∑ j, a j * (x : B) * b j) := fun k x => by
    rw [hΦ.toFun_capLeft h hδ hτ hab, hbox]
  have hclose : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.closeRight (TangleB.box x))) : B) =
        (δ : ℂ) • Tower.cexp T tr k x := fun k x => by
    rw [hΦ.toFun_closeRight h hδ hτ, hbox]
  have hjones : ∀ k i : ℕ, 1 ≤ i → i + 1 ≤ k →
      (Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.jonesE k i)) : B) = (δ : ℂ) • e i :=
    fun k i hi hik => hΦ.toFun_jonesE h hδ hτ hi hik
  have hC := h.presentation_isCStar hδ hE' hE Φ hbox hjones hcap hclose
    (fun k S => hΦ.toFun_star h hδ S) hc0 hc1 hJ.finite_relativeCommutant
  refine ⟨Tower.incl h, Φ, ⟨hJ, hext, hδ, hindex⟩,
    ⟨⟨hC.1.1, hC.1.2.1⟩, hC,
      h.presentation_isSpherical hδ0 hE' hE Φ hbox hjones hcap hclose hc0 hc1⟩,
    fun k x => ⟨hbox k x, Tower.coe_incl h k x, ?_⟩, hjones, _, _, hE', hE,
    fun k x => ⟨hcap k x, hclose k x⟩⟩
  rw [← h.presentation_partitionFunction_closure hE Φ hbox hclose hc0 k x,
    ← Φ.rightTrace_toFun_of k (TangleB.box x), hbox]

/-- **Example (index four).** There is an extremal subfactor of index four whose tower has a
planar algebra with loop parameter `2`; its first space contains more than the scalars. -/
theorem exists_isTowerPlanarAlgebra_index_four :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1)))
      (Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
        (fun k => relativeCommutant (T 0) (T k)) incl),
      jonesIndex N M = 4 ∧ IsJonesTower N M T e tr ∧
        (∃ x : relativeCommutant (T 0) (T 1), ∀ c : ℂ, (x : B) ≠ c • 1) ∧
          IsTowerPlanarAlgebra N M 2 T e tr Φ := by
  obtain ⟨N, M, hN, hM, h4, hext, hirr⟩ :=
    exists_isIIOneFactor_isExtremal_not_isIrreducible
  have hidx : jonesIndex N M = ENNReal.ofReal ((2 : ℝ) ^ 2) := by
    rw [h4]
    norm_num
  have hNM : N ≤ M := hext.2.2.1
  obtain ⟨B, _, _, _, _, T, e, tr, hJ⟩ := exists_isJonesTower_of_jonesIndex_ne_top hN hM hNM
    (by rw [hidx]; exact ENNReal.ofReal_ne_top)
  obtain ⟨incl, Φ, hΦ⟩ := exists_isTowerPlanarAlgebra hJ hext two_pos hidx
  refine ⟨_, _, _, _, N, M, B, _, _, _, _, T, e, tr, incl, Φ, h4, hJ, ?_, hΦ⟩
  by_contra hall
  push Not at hall
  refine hirr ⟨hNM, fun x hx hx' => ?_⟩
  obtain ⟨ι, hι0, -⟩ := hJ.exists_equiv
  have hmem : (ι ⟨x, hx⟩ : B) ∈ relativeCommutant (T 0) (T 1) := by
    refine ⟨(StarSubalgebra.mem_centralizer_iff ℂ).mpr fun g hg => ?_, (ι ⟨x, hx⟩).2⟩
    have key : ∀ g' ∈ T 0, g' * (ι ⟨x, hx⟩ : B) = (ι ⟨x, hx⟩ : B) * g' := fun g' hg' => by
      set y := ι.symm ⟨g', hJ.level_le_succ 0 hg'⟩ with hy
      have hιy : ι y = ⟨g', hJ.level_le_succ 0 hg'⟩ := by rw [hy, ι.apply_symm_apply]
      have hyN : (y : PiLp 2 (fun _ : Fin 2 => GroupVonNeumann.GroupL2 (Equiv.Perm ℕ)) →L[ℂ] _) ∈
          N := (hι0 y).1 (by rw [hιy]; exact hg')
      have h1 : y * ⟨x, hx⟩ = ⟨x, hx⟩ * y := Subtype.ext (mem_commutant_iff.1 hx' _ hyN)
      have h2 := congrArg (fun z => ((ι z : T 1) : B)) h1
      simp only [map_mul, hιy] at h2
      exact h2
    exact ⟨key g hg, key _ (star_mem hg)⟩
  obtain ⟨c, hc⟩ := hall ⟨_, hmem⟩
  refine ⟨c, ?_⟩
  have h3 : (⟨x, hx⟩ : M.toStarSubalgebra) = c • 1 := EquivLike.injective ι (Subtype.ext (by
    rw [map_smul, map_one]
    exact hc))
  exact congrArg Subtype.val h3

/-! ### Uniqueness and the loop parameter -/

variable {δ : ℝ}
  {incl incl' : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}
  {Φ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
    (fun k => relativeCommutant (T 0) (T k)) incl}
  {Φ' : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
    (fun k => relativeCommutant (T 0) (T k)) incl'}

/-- **The loop parameter.** For a Jones tower the parameter is the value of both closed loops, a
number at least one with square the index. -/
theorem loopParameter_eq (hJ : IsJonesTower N M T e tr) (hΦ : IsTowerPlanarAlgebra N M δ T e tr Φ) :
    (∀ s, Φ.loopParameter s = (δ : ℂ)) ∧ 1 ≤ δ ∧ (δ : ℂ) ^ 2 * tr (e 1) = 1 ∧
      jonesIndex N M = ENNReal.ofReal (δ ^ 2) := by
  obtain ⟨-, hS, hbox, hjones, E', E, hE', hE, hclose⟩ := hΦ
  have h := hJ.isAlgebraic
  have hc0 := Tower.exists_eq_smul_one_of_mem_relativeCommutant_zero hJ
  have h1 : Φ.rightTrace 1 1 = (δ : ℂ) := by
    rw [(hbox 1 1).2.2, pow_one, OneMemClass.coe_one, h.tr_one, mul_one]
  have h2 : Φ.loopParameter false = (δ : ℂ) := by
    have h3 := Φ.rightTrace_toFun_of 1 1
    rw [Φ.toFun_of_one, h1] at h3
    exact h3.symm
  obtain ⟨δ', hδ', hloop⟩ :=
    Presentation.IsCStar.exists_one_le_loopParameter hS.isCStar hS.isSpherical
  obtain rfl : δ' = δ := Complex.ofReal_injective (hloop.symm.trans h2)
  have h4 := IsAlgebraicJonesTower.mul_mul_tr_e_one Φ h (fun k x => (hbox k x).1) hE hjones
    (fun k x => (hclose k x).2)
  have hτ : (δ' : ℂ) ^ 2 * tr (e 1) = 1 := by rw [pow_two, mul_assoc, h4]
  refine ⟨fun s => by
    rw [Presentation.IsSpherical.loopParameter_eq_false hS.isSpherical, h2], hδ', hτ, ?_⟩
  rw [hJ.jonesIndex_eq, eq_inv_of_mul_eq_one_right hτ, ← Complex.ofReal_pow, ← Complex.ofReal_inv,
    Complex.ofReal_re, inv_inv]

/-- **Non-example.** The tower has no planar algebra for a parameter whose square is not the
index. -/
theorem not_isTowerPlanarAlgebra (hJ : IsJonesTower N M T e tr)
    (hδ : jonesIndex N M ≠ ENNReal.ofReal (δ ^ 2)) : ¬ IsTowerPlanarAlgebra N M δ T e tr Φ :=
  fun hΦ => hδ (loopParameter_eq hJ hΦ).2.2.2

/-- **Non-example (index four).** A tower of index four has none with parameter `3`, and none
with parameter `-2`, although the square of `-2` is four: a subfactor planar algebra has a
positive loop. -/
theorem not_isTowerPlanarAlgebra_index_four (hJ : IsJonesTower N M T e tr)
    (h4 : jonesIndex N M = 4) :
    ¬ IsTowerPlanarAlgebra N M 3 T e tr Φ ∧ ¬ IsTowerPlanarAlgebra N M (-2) T e tr Φ := by
  refine ⟨not_isTowerPlanarAlgebra hJ ?_, fun hΦ => ?_⟩
  · rw [h4]
    norm_num
  · have := (loopParameter_eq hJ hΦ).2.1
    norm_num at this

/-- **Extremality is forced.** For a Jones tower of index `δ ^ 2` the values on boxes, on `E 1`
and on the closed first string already make the inclusion extremal: straightening `E 1` shows that
`e 1` is independent of `(T 1)' ∩ T 2` for the trace. So no other inclusion has a planar algebra
with these values. -/
theorem isExtremal_of_values (hJ : IsJonesTower N M T e tr) (hδ : 0 < δ)
    (hindex : jonesIndex N M = ENNReal.ofReal (δ ^ 2))
    (hbox : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T k)),
      Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x)
    (hjones : (Φ.toFun 2 (MonoidAlgebra.of ℂ _ (TangleB.jonesE 2 1)) : B) = (δ : ℂ) • e 1)
    {E' : ℕ → B → B}
    (hE' : ∀ k, IsTraceExpectation tr (relativeCommutant (T 1) (T k))
      (relativeCommutant (T 0) (T k)) (E' k))
    (hcap : ∀ (k : ℕ) (x : relativeCommutant (T 0) (T (k + 1))),
      (Φ.toFun (k + 1) (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
        (δ : ℂ) • E' (k + 1) x) :
    IsExtremal N M :=
  Tower.isExtremal_of_toFun_capLeft hJ hδ hindex Φ hbox hjones hE' hcap

/-- **The domain is the source's.** An inclusion with such a planar algebra is extremal. -/
theorem isExtremal_of_isTowerPlanarAlgebra (hJ : IsJonesTower N M T e tr)
    (hΦ : IsTowerPlanarAlgebra N M δ T e tr Φ) : IsExtremal N M := by
  obtain ⟨⟨-, -, hδ, hindex⟩, -, hbox, hjones, E', E, hE', -, hclose⟩ := hΦ
  exact isExtremal_of_values hJ hδ hindex (fun k x => (hbox k x).1) (hjones 2 1 le_rfl le_rfl)
    hE' fun k x => (hclose k x).1

/-- **Uniqueness.** Two such presentations have the same values on all combinations of
tangles. -/
theorem toFun_unique (hJ : IsJonesTower N M T e tr) (hΦ : IsTowerPlanarAlgebra N M δ T e tr Φ)
    (hΦ' : IsTowerPlanarAlgebra N M δ T e tr Φ') (k : ℕ)
    (y : MonoidAlgebra ℂ (TangleB (fun k => relativeCommutant (T 0) (T k)) false k k)) :
    Φ'.toFun k y = Φ.toFun k y := by
  have hδ0 : (δ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le (loopParameter_eq hJ hΦ).2.1).ne'
  obtain ⟨-, -, hbox, hjones, E', E, hE', hE, hclose⟩ := hΦ
  obtain ⟨-, -, hbox', hjones', F', F, hF', hF, hclose'⟩ := hΦ'
  refine hJ.isAlgebraic.presentation_unique (E' := E') hδ0 hE Φ Φ'
    (fun k x => (hbox k x).1) (fun k x => (hbox' k x).1) hjones hjones'
    (fun k x => (hclose k x).1) (fun k x => ?_) (fun k x => (hclose k x).2) (fun k x => ?_) k y
  · rw [(hclose' k x).1, IsTraceExpectation.apply_eq_apply (hF' (k + 1))
      (hE' (k + 1)) x.2]
  · rw [(hclose' k x).2, IsTraceExpectation.apply_eq_apply (hF k) (hE k)
      (inf_le_right (a := StarSubalgebra.centralizer ℂ (T 0 : Set B)) x.2)]

/-! ### Values -/

/-- **Value (one string).** Closing the string of the box of `x` in `(T 0)' ∩ T 1`, on either
side, gives `δ` times the trace of `x`. -/
theorem toFun_closures_one_string (hJ : IsJonesTower N M T e tr)
    (hΦ : IsTowerPlanarAlgebra N M δ T e tr Φ) (x : relativeCommutant (T 0) (T 1)) :
    (Φ.toFun 0 (MonoidAlgebra.of ℂ _ (TangleB.closeRight (TangleB.box x))) : B) =
        ((δ : ℂ) * tr x) • 1 ∧
      (Φ.toFun 1 (MonoidAlgebra.of ℂ _ (TangleB.capLeft (TangleB.box x))) : B) =
        ((δ : ℂ) * tr x) • 1 := by
  obtain ⟨-, -, -, -, E', E, hE', hE, hclose⟩ := hΦ
  have h := hJ.isAlgebraic
  constructor
  · have hmem := (Φ.toFun 0 (MonoidAlgebra.of ℂ _ (TangleB.closeRight (TangleB.box x)))).2
    rw [h.eq_tr_smul_one_of_mem_relativeCommutant
      (Tower.exists_eq_smul_one_of_mem_relativeCommutant_zero hJ) hmem, (hclose 0 x).2, map_smul,
      smul_eq_mul, IsAlgebraicJonesTower.tr_traceExpectation (hE 0)
        (inf_le_right (a := StarSubalgebra.centralizer ℂ (T 0 : Set B)) x.2)]
  · rw [(hclose 0 x).1, h.eq_tr_smul_one_of_mem_relativeCommutant
      (Tower.exists_eq_smul_one_of_mem_relativeCommutant_one hJ)
      ((hE' 1).apply_mem _ x.2).1, IsAlgebraicJonesTower.tr_traceExpectation (hE' 1) x.2,
      smul_smul]

/-- **Value (Jones projection).** The tangle `E 1` on two strings goes to `δ e₁`, an element
whose square is `δ` times itself, and the right trace of `e₁` is `1`. -/
theorem toFun_jonesE_two (hJ : IsJonesTower N M T e tr) (hΦ : IsTowerPlanarAlgebra N M δ T e tr Φ) :
    (Φ.toFun 2 (MonoidAlgebra.of ℂ _ (TangleB.jonesE 2 1)) *
        Φ.toFun 2 (MonoidAlgebra.of ℂ _ (TangleB.jonesE 2 1)) =
      (δ : ℂ) • Φ.toFun 2 (MonoidAlgebra.of ℂ _ (TangleB.jonesE 2 1))) ∧
      ∀ x : relativeCommutant (T 0) (T 2), (x : B) = e 1 → Φ.rightTrace 2 x = 1 := by
  obtain ⟨hloop, -, hτ, -⟩ := loopParameter_eq hJ hΦ
  obtain ⟨-, hS, hbox, hjones, -⟩ := hΦ
  refine ⟨?_, fun x hx => by rw [(hbox 2 x).2.2, hx, hτ]⟩
  apply Subtype.ext
  change (Φ.toFun 2 _ : B) * (Φ.toFun 2 _ : B) = (δ : ℂ) • (Φ.toFun 2 _ : B)
  rw [hjones 2 1 le_rfl le_rfl, smul_mul_smul_comm, hJ.isAlgebraic.e_mul_self 0, smul_smul]

end TowerPlanarAlgebraSanity

end Subfactor
