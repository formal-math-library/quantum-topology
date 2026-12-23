import Canon.Other.Proofs.Lemmas.Skein.Diagram.FlatResolution
import Canon.Other.Proofs.Lemmas.Skein.Diagram.TrivialLoop
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.LayeredTriple.Winding

/-!
# Degrees of a link of the twice-punctured disc from its crossings with two arcs

Cut the twice-punctured disc along the ray from the left puncture to the rim and along the segment
between the punctures. A link whose shadow meets the ray at most `k₂` times and the segment at
most `k₀` times is, in the skein algebra, a combination of monomials in the three standard loops:
the left and outer loops occur at most `k₂` times in all, with the parity of the winding round the
left puncture, and the left and right loops at most `k₀` times in all.

## Main definitions

* `Canon.Skein.TwicePuncturedDisc.leftRay`, `Canon.Skein.TwicePuncturedDisc.middleSegment`
* `Canon.Skein.TwicePuncturedDisc.loopMonomial`: the monomials in the three standard loops.

## Main results

* `Canon.Skein.TwicePuncturedDisc.mk_mem_span_loopMonomial`
* `Canon.Skein.TwicePuncturedDisc.windingSign_left_eq_neg_one_pow_ncard`
* `Canon.Skein.TwicePuncturedDisc.mul_mem_span_loopMonomial`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon.Skein.TwicePuncturedDisc

open LayeredTriple

/-- The open ray of the axis from the left puncture to the rim. -/
def leftRay : Set twicePuncturedDisc := {q | q.1.2 = 0 ∧ q.1.1 < -2}

/-- The open segment between the punctures. -/
def middleSegment : Set twicePuncturedDisc := {q | q.1.2 = 0 ∧ |q.1.1| < 2}

lemma isClosed_leftRay_union_middleSegment : IsClosed (leftRay ∪ middleSegment) := by
  have e : leftRay ∪ middleSegment = {q : twicePuncturedDisc | q.1.2 = 0 ∧ q.1.1 ≤ 2} := by
    ext q
    obtain ⟨-, h1, h2⟩ := mem_twicePuncturedDisc.1 q.2
    simp only [leftRay, middleSegment, mem_union, mem_ofPred_eq]
    constructor
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · exact ⟨h, by linarith⟩
      · exact ⟨h, (abs_lt.1 h').2.le⟩
    · rintro ⟨h, h'⟩
      rcases lt_trichotomy q.1.1 (-2) with hx | hx | hx
      · exact .inl ⟨h, hx⟩
      · exact absurd (Prod.ext hx h) h2
      · exact .inr ⟨h, abs_lt.2 ⟨hx, lt_of_le_of_ne h' fun hx' => h1 (Prod.ext hx' h)⟩⟩
  rw [e]
  exact (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const).inter
    (isClosed_le (continuous_fst.comp continuous_subtype_val) continuous_const)

variable {g : ℝ → twicePuncturedDisc}

/-- A loop off the ray winds evenly round the left puncture. -/
lemma loopSign_left_of_avoids (hg : Continuous g) (hp : Periodic g 1) (h : ∀ t, g t ∉ leftRay) :
    loopSign (fun t => punctureDirection notMem_puncture_left (g t)) = 1 := by
  rw [loopSign_eq_negOnePow (k := 0) ?_, Int.negOnePow_zero]
  refine hasLogShift_of_mem_slitPlane
    (continuous_subtype_val.comp ((continuous_punctureDirection notMem_puncture_left).comp hg))
    (fun t => congrArg (fun q => (punctureDirection notMem_puncture_left q : ℂ)) (hp t)) fun t => ?_
  have hne := axisOffset_ne_zero notMem_puncture_left (g t)
  have hn := norm_pos_iff.2 hne
  show axisOffset (-2) (g t).1 / (‖axisOffset (-2) (g t).1‖ : ℂ) ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff, Complex.div_ofReal_re, Complex.div_ofReal_im]
  by_cases h2 : (g t).1.2 = 0
  · left
    refine div_pos ?_ hn
    show 0 < (g t).1.1 - -2
    have hge : -2 ≤ (g t).1.1 := not_lt.1 fun hlt => h t ⟨h2, hlt⟩
    refine lt_of_le_of_ne (by linarith) fun e => hne (Complex.ext ?_ h2)
    exact e.symm
  · exact .inr (div_ne_zero h2 hn.ne')

/-- A loop off the segment winds round both punctures with one parity. -/
lemma loopSign_left_eq_right_of_avoids (hg : Continuous g) (hp : Periodic g 1)
    (h : ∀ t, g t ∉ middleSegment) :
    loopSign (fun t => punctureDirection notMem_puncture_left (g t)) =
      loopSign fun t => punctureDirection notMem_puncture_right (g t) := by
  let a : ℝ → ℝ := fun s => -2 + 4 * (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)
  have ha : ∀ p : ℝ × ℝ, axisOffset (a p.1) (g p.2).1 ≠ 0 := fun p e => by
    obtain ⟨-, h1, h2⟩ := mem_twicePuncturedDisc.1 (g p.2).2
    have hs := (projIcc (0 : ℝ) 1 zero_le_one p.1).2
    simp only [axisOffset, Complex.ext_iff, Complex.zero_re, Complex.zero_im, a] at e
    refine h p.2 ⟨e.2, abs_lt.2 ⟨lt_of_le_of_ne (by linarith [hs.1]) fun e' => h2 ?_,
      lt_of_le_of_ne (by linarith [hs.2]) fun e' => h1 ?_⟩⟩
    · exact Prod.ext e'.symm e.2
    · exact Prod.ext e' e.2
  let G : ℝ × ℝ → Circle := fun p =>
    ⟨axisOffset (a p.1) (g p.2).1 / (‖axisOffset (a p.1) (g p.2).1‖ : ℂ),
      mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (ha p))])⟩
  have hc : Continuous fun p : ℝ × ℝ => axisOffset (a p.1) (g p.2).1 := by
    refine Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun p : ℝ × ℝ => ((g p.2).1.1 - a p.1, (g p.2).1.2)) ?_
    have := continuous_subtype_val.comp hg
    fun_prop
  have hG : Continuous G := Continuous.subtype_mk
    (hc.div (Complex.continuous_ofReal.comp hc.norm)
      fun p => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (ha p))) _
  have hh := loopSign_eq_of_homotopy hG (fun s t => Subtype.ext (by simp only [G, hp t])) 0 1
  have e0 : a 0 = -2 := by simp [a]
  have e1 : a 1 = 2 := by norm_num [a]
  convert hh using 3 with t t
  · exact Subtype.ext (by simp only [G, e0]; rfl)
  · exact Subtype.ext (by simp only [G, e1]; rfl)

lemma punctureDirection_left_eq_exp_pi_iff (q : twicePuncturedDisc) :
    punctureDirection notMem_puncture_left q = Circle.exp Real.pi ↔ q ∈ leftRay := by
  set z := axisOffset (-2) q.1
  have hn : 0 < ‖z‖ := norm_pos_iff.2 (axisOffset_ne_zero notMem_puncture_left q)
  refine Circle.ext_iff.trans ?_
  rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  show z / (‖z‖ : ℂ) = -1 ↔ _
  rw [div_eq_iff (Complex.ofReal_ne_zero.2 hn.ne'), neg_one_mul, Complex.ext_iff, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero]
  show z.re = _ ∧ q.1.2 = 0 ↔ q.1.2 = 0 ∧ q.1.1 < -2
  have hre : z.re = q.1.1 + 2 := sub_neg_eq_add _ _
  refine ⟨fun ⟨h, h'⟩ => ⟨h', by linarith⟩, fun ⟨h, h'⟩ => ⟨?_, h⟩⟩
  have hz : z = ((q.1.1 + 2 : ℝ) : ℂ) :=
    Complex.ext (hre.trans (Complex.ofReal_re _).symm) (h.trans (Complex.ofReal_im _).symm)
  rw [hz, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonpos (by linarith), neg_neg]

/-- A shadow that crosses the ray transversally and has no crossing there winds round the left
puncture with the parity of its number of points on the ray. -/
theorem windingSign_left_eq_neg_one_pow_ncard
    (L : FramedLink discModel (twicePuncturedDisc × openUnitInterval))
    (hdis : Disjoint
      (L.shadowCrossings (Prod.fst : twicePuncturedDisc × openUnitInterval → twicePuncturedDisc))
      leftRay)
    (htr : ∀ i t, (L.curve i t).1 ∈ leftRay → deriv (fun s => (L.curve i s).1.1.2) t ≠ 0) :
    L.windingSign (fun x => punctureDirection notMem_puncture_left x.1) =
      (-1) ^ (L.shadow ∩ leftRay).ncard := by
  have hd : ∀ i, Differentiable ℝ fun s => (punctureDirection notMem_puncture_left
      (L.curve i s).1 : ℂ) := fun i => mdifferentiable_iff_differentiable.1
    ((mdifferentiable_punctureDirection notMem_puncture_left).comp
      ((L.contMDiff_curve_fst i).mdifferentiable (by simp)))
  have hset : L.image ∩ (fun x : twicePuncturedDisc × openUnitInterval =>
      punctureDirection notMem_puncture_left x.1) ⁻¹' {Circle.exp Real.pi} =
      L.image ∩ Prod.fst ⁻¹' leftRay := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff,
      punctureDirection_left_eq_exp_pi_iff]
  rw [FramedLink.windingSign_eq_neg_one_pow_ncard L hd (c := Circle.exp Real.pi)
    (fun i t ht h0 => ?_), hset]
  · congr 1
    rw [FramedLink.shadow, ← image_inter_preimage, InjOn.ncard_image]
    exact fun x hx y hy e => by_contra fun hne =>
      disjoint_left.1 hdis ⟨x, hx.1, y, hy.1, hne, rfl, e.symm⟩ hx.2
  · have hray := (punctureDirection_left_eq_exp_pi_iff _).1 ht
    have hf : Differentiable ℝ fun s => ((L.curve i s).1 : ℝ × ℝ) :=
      mdifferentiable_iff_differentiable.1 (((contMDiff_subtype_val (n := ∞)).comp
        (L.contMDiff_curve_fst i)).mdifferentiable (by simp))
    set r : ℝ → ℝ := fun s => ‖axisOffset (-2) (L.curve i s).1.1‖
    have hr : r t ≠ 0 := norm_ne_zero_iff.2 (axisOffset_ne_zero notMem_puncture_left _)
    have hrd : DifferentiableAt ℝ r t :=
      (Complex.equivRealProdCLM.symm.differentiableAt.comp t
        (f := fun s => ((L.curve i s).1.1.1 - -2, (L.curve i s).1.1.2)) (by fun_prop)).norm ℝ
        (axisOffset_ne_zero notMem_puncture_left _)
    have h2 : HasDerivAt (fun s => (L.curve i s).1.1.2 / r s)
        (deriv (fun s => (L.curve i s).1.1.2) t / r t) t := by
      have h := (hf.snd t).hasDerivAt.div hrd.hasDerivAt hr
      simp only [show (L.curve i t).1.1.2 = 0 from hray.1, zero_mul, sub_zero] at h
      rwa [sq, ← div_div, mul_div_assoc, div_self hr, mul_one] at h
    have h3 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd i t).hasDerivAt
    rw [h0, map_zero] at h3
    refine htr i t hray
      ((div_eq_zero_iff.1 (h2.unique (h3.congr_of_eventuallyEq ?_))).resolve_right hr)
    exact .of_forall fun s =>
      (Complex.div_ofReal_im (axisOffset (-2) (L.curve i s).1.1) (r s)).symm

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The skein of the monomial with the exponents `n` in the three standard loops. -/
def loopMonomial (n : Fin 3 → ℕ) : SkeinAlgebra orientation R A :=
  SkeinAlgebra.mk orientation R A (standardLoop 0).flatLift ^ n 0 *
    SkeinAlgebra.mk orientation R A (standardLoop 1).flatLift ^ n 1 *
    SkeinAlgebra.mk orientation R A (standardLoop 2).flatLift ^ n 2

/-- The skeins of the standard loops commute. -/
lemma commute_standardLoop (i j : Fin 3) :
    Commute (SkeinAlgebra.mk orientation R A (standardLoop i).flatLift)
      (SkeinAlgebra.mk orientation R A (standardLoop j).flatLift) := by
  obtain ⟨D, e, he⟩ := exists_simpleDiagram_standardLoop fun _ => 1
  have key : ∀ i, SkeinAlgebra.mk orientation R A (D.component (e.symm ⟨i, 0⟩)).flatLift =
      SkeinAlgebra.mk orientation R A (standardLoop i).flatLift := fun i => by
    have hi := he (e.symm ⟨i, 0⟩)
    rw [e.apply_symm_apply] at hi
    exact SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ hi.flatLift
  rw [← key i, ← key j]
  exact SkeinAlgebra.commute_mk_component _ _ _ _ _ _

lemma loopMonomial_zero : loopMonomial R A 0 = 1 := by simp [loopMonomial]

lemma loopMonomial_single (i : Fin 3) :
    loopMonomial R A (Pi.single i 1) =
      SkeinAlgebra.mk orientation R A (standardLoop i).flatLift := by
  fin_cases i <;> simp [loopMonomial]

/-- Monomials multiply by adding exponents. -/
lemma loopMonomial_add (n n' : Fin 3 → ℕ) :
    loopMonomial R A (n + n') = loopMonomial R A n * loopMonomial R A n' := by
  have h := fun i j => (commute_standardLoop R A i j).pow_pow
  simp only [loopMonomial, Pi.add_apply, pow_add]
  rw [((h 2 0 _ _).mul_right (h 2 1 _ _)).mul_mul_mul_comm, (h 1 0 _ _).mul_mul_mul_comm]

/-- Spans of monomials multiply. -/
theorem mul_mem_span_loopMonomial {S T U : Set (Fin 3 → ℕ)} (h : ∀ a ∈ S, ∀ b ∈ T, a + b ∈ U)
    {x y : SkeinAlgebra orientation R A} (hx : x ∈ Submodule.span R (loopMonomial R A '' S))
    (hy : y ∈ Submodule.span R (loopMonomial R A '' T)) :
    x * y ∈ Submodule.span R (loopMonomial R A '' U) := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => x * y ∈ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact Submodule.subset_span ⟨a + b, h a ha b hb, loopMonomial_add R A a b⟩
  · intro y _; rw [zero_mul]; exact zero_mem _
  · intro x _; rw [mul_zero]; exact zero_mem _
  · intro x y z _ _ _ h1 h2; rw [add_mul]; exact add_mem h1 h2
  · intro x y z _ _ _ h1 h2; rw [mul_add]; exact add_mem h1 h2
  · intro r x y _ _ h1; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h1
  · intro r x y _ _ h1; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h1

/-- A simple closed curve is a scalar in the skein algebra, or it is one of the standard loops
and, if this is the left or outer one, meets the ray and winds oddly round the left puncture, and
if it is the left or right one, meets the segment. -/
lemma exists_mk_flatLift_eq_smul_loopMonomial
    (γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc) :
    ∃ (r : R) (n : Fin 3 → ℕ),
      SkeinAlgebra.mk orientation R A γ.flatLift = r • loopMonomial R A n ∧
      ((n 0 + n 2 : ℕ) : ℕ∞) ≤ (γ.range ∩ leftRay).encard ∧
      ((n 0 + n 1 : ℕ) : ℕ∞) ≤ (γ.range ∩ middleSegment).encard ∧
      loopSign (fun t => punctureDirection notMem_puncture_left (γ t)) = (-1) ^ (n 0 + n 2) := by
  by_cases hb : γ.BoundsDisc
  · obtain ⟨u, hu⟩ :=
      SimpleClosedCurve.exists_mk_flatLift_of_boundsDisc (by simp) orientation R A hb
    exact ⟨_, 0, by rw [loopMonomial_zero]; exact hu, by simp, by simp,
      (loopSign_eq_one_of_boundsDisc (continuous_punctureDirection notMem_puncture_left) hb).trans
        (by simp)⟩
  obtain ⟨i, hi⟩ := exists_isIsotopic_standardLoop γ hb
  have hsame : ∀ {a : ℝ} (ha : ((a, 0) : ℝ × ℝ) ∉ twicePuncturedDisc),
      loopSign (fun t => punctureDirection ha (γ t)) =
        loopSign fun t => punctureDirection ha (standardLoop i t) := fun ha => by
    rw [← windingSign_flatLift, ← windingSign_flatLift]
    exact FramedLink.windingSign_eq_of_isIsotopic
      ((continuous_punctureDirection ha).comp continuous_fst) hi.flatLift
  have hray : loopSign (fun t => punctureDirection notMem_puncture_left (γ t)) ≠ 1 →
      (1 : ℕ∞) ≤ (γ.range ∩ leftRay).encard := fun hne => by
    refine one_le_encard_iff_nonempty.2 (not_not.1 fun hc => hne (loopSign_left_of_avoids
      γ.continuous γ.periodic fun t ht => hc ⟨γ t, ⟨t, rfl⟩, ht⟩))
  have hseg : loopSign (fun t => punctureDirection notMem_puncture_left (γ t)) ≠
      loopSign (fun t => punctureDirection notMem_puncture_right (γ t)) →
      (1 : ℕ∞) ≤ (γ.range ∩ middleSegment).encard := fun hne => by
    refine one_le_encard_iff_nonempty.2 (not_not.1 fun hc => hne (loopSign_left_eq_right_of_avoids
      γ.continuous γ.periodic fun t ht => hc ⟨γ t, ⟨t, rfl⟩, ht⟩))
  refine ⟨1, Pi.single i 1, ?_, ?_⟩
  · rw [one_smul, loopMonomial_single]
    exact SkeinAlgebra.mk_eq_of_isIsotopic _ _ _ hi.flatLift
  rw [hsame] at hray hseg ⊢
  rw [hsame] at hseg
  obtain ⟨l1, l2, r1, r2, o1, o2⟩ := loopSign_standardLoop
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  fin_cases i
  · exact ⟨by simpa using hray (l1.trans_ne hne),
      by simpa using hseg ((l1.trans_ne hne).trans_eq l2.symm),
      by simpa [standardLoop] using l1⟩
  · exact ⟨by simp, by simpa using hseg (r1.trans_ne (hne.symm.trans_eq r2.symm)),
      by simpa [standardLoop] using r1⟩
  · exact ⟨by simpa using hray (o1.trans_ne hne), by simp, by simpa [standardLoop] using o1⟩

/-- The product of disjoint simple closed curves is a multiple of a monomial whose degrees are
bounded by their intersections with the ray and with the segment. -/
lemma exists_prod_mk_flatLift_eq_smul_loopMonomial :
    ∀ {m : ℕ} (c : Fin m → SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) twicePuncturedDisc),
      (Pairwise fun i j => Disjoint (c i).range (c j).range) →
      ∃ (r : R) (n : Fin 3 → ℕ),
        (List.ofFn fun i => SkeinAlgebra.mk orientation R A (c i).flatLift).prod =
          r • loopMonomial R A n ∧
        ((n 0 + n 2 : ℕ) : ℕ∞) ≤ ((⋃ i, (c i).range) ∩ leftRay).encard ∧
        ((n 0 + n 1 : ℕ) : ℕ∞) ≤ ((⋃ i, (c i).range) ∩ middleSegment).encard ∧
        (∏ i, loopSign fun t => punctureDirection notMem_puncture_left (c i t)) =
          (-1) ^ (n 0 + n 2) := by
  intro m
  induction m with
  | zero => exact fun c _ => ⟨1, 0, by simp [loopMonomial_zero], by simp, by simp, by simp⟩
  | succ m ih =>
    intro c hd
    obtain ⟨r, n, hprod, h2, h0, hs⟩ :=
      ih (fun i => c i.succ) fun i j hij => hd fun e => hij (Fin.succ_injective m e)
    obtain ⟨r', n', hmk, h2', h0', hs'⟩ := exists_mk_flatLift_eq_smul_loopMonomial R A (c 0)
    have hsplit : ∀ O : Set twicePuncturedDisc, ((⋃ i, (c i).range) ∩ O).encard =
        ((c 0).range ∩ O).encard + ((⋃ i : Fin m, (c i.succ).range) ∩ O).encard := fun O => by
      rw [← encard_union_eq, ← union_inter_distrib_right]
      · congr 2
        ext x
        simp only [mem_union, mem_iUnion, Fin.exists_fin_succ]
      · refine (Disjoint.mono inter_subset_left inter_subset_left ?_)
        exact disjoint_iUnion_right.2 fun i => hd (Fin.succ_ne_zero i).symm
    refine ⟨r' * r, n' + n, ?_, ?_, ?_, ?_⟩
    · rw [List.ofFn_succ, List.prod_cons, hprod, hmk, loopMonomial_add, smul_mul_smul_comm]
    · rw [hsplit, Pi.add_apply, Pi.add_apply, add_add_add_comm, Nat.cast_add]
      exact add_le_add h2' h2
    · rw [hsplit, Pi.add_apply, Pi.add_apply, add_add_add_comm, Nat.cast_add]
      exact add_le_add h0' h0
    · rw [Fin.prod_univ_succ, hs, hs', Pi.add_apply, Pi.add_apply, add_add_add_comm, ← pow_add]

/-- **The arc bound on degrees.** A link whose shadow is regular, has no crossing on the ray or on
the segment, meets the ray at most `k₂` and the segment at most `k₀` times and winds round the
left puncture with the parity of `k₂` lies in the span of the monomials `y ^ a * x ^ c * z ^ b` in
the left, right and outer loop with `a + b ≤ k₂`, `a + b ≡ k₂` modulo two and `a + c ≤ k₀`. -/
theorem mk_mem_span_loopMonomial
    (L : FramedLink discModel (twicePuncturedDisc × openUnitInterval))
    (hr : L.IsRegularShadow 𝓘(ℝ, ℝ × ℝ)
      (Prod.fst : twicePuncturedDisc × openUnitInterval → twicePuncturedDisc))
    (hdis : Disjoint
      (L.shadowCrossings (Prod.fst : twicePuncturedDisc × openUnitInterval → twicePuncturedDisc))
      (leftRay ∪ middleSegment))
    {k₂ k₀ : ℕ} (h₂ : (L.shadow ∩ leftRay).encard ≤ k₂)
    (h₀ : (L.shadow ∩ middleSegment).encard ≤ k₀)
    (hpar : L.windingSign (fun x => punctureDirection notMem_puncture_left x.1) = (-1) ^ k₂) :
    SkeinAlgebra.mk orientation R A L ∈ Submodule.span R (loopMonomial R A ''
      {n | n 0 + n 2 ≤ k₂ ∧ n 0 + n 2 ≡ k₂ [MOD 2] ∧ n 0 + n 1 ≤ k₀}) := by
  refine Submodule.span_le.2 ?_ (SkeinModule.mk_mem_span_flatResolutions (by simp) orientation R A
    isClosed_leftRay_union_middleSegment L hr hdis)
  rintro _ ⟨L', ⟨hf, ⟨N, -, hON, hsh⟩, hsign⟩, rfl⟩
  obtain ⟨c, hc, hd⟩ := L'.exists_simpleClosedCurves_of_isVerticallyFramed hf.isVerticallyFramed
    fun i j s t e => L'.isFramedLinkBand.injective i j s t
      (hf.injOn_fst (L'.proj_band_mem_image i s) (L'.proj_band_mem_image j t) e)
  obtain ⟨r, n, hprod, hn2, hn0, hs⟩ := exists_prod_mk_flatLift_eq_smul_loopMonomial R A c hd
  have hsig : (∏ i, loopSign fun t => punctureDirection notMem_puncture_left (c i t)) =
      (-1) ^ k₂ := by
    rw [← hpar, ← hsign (fun x => punctureDirection notMem_puncture_left x.1)
      ((mdifferentiable_punctureDirection notMem_puncture_left).comp mdifferentiable_fst)]
    exact Finset.prod_congr rfl fun i _ => by simp only [hc]
  have hshadow : (⋃ i, (c i).range) = L'.shadow := by
    ext x
    simp only [FramedLink.mem_shadow, mem_iUnion, ← hc]
    rfl
  have hO : ∀ O ⊆ leftRay ∪ middleSegment, L'.shadow ∩ O = L.shadow ∩ O := fun O hO => by
    rw [← inter_eq_right.2 (hO.trans hON), ← inter_assoc, hsh, inter_assoc]
  rw [hshadow, hO _ subset_union_left] at hn2
  rw [hshadow, hO _ subset_union_right] at hn0
  show SkeinAlgebra.mk orientation R A L' ∈ Submodule.span R _
  rw [SkeinAlgebra.mk_eq_prod_of_isVerticallyFramed orientation R A hf.isVerticallyFramed c hc hd,
    hprod]
  refine Submodule.smul_mem _ r (Submodule.subset_span ⟨n, ⟨?_, ?_, ?_⟩, rfl⟩)
  · exact_mod_cast hn2.trans h₂
  · rw [hs] at hsig
    rcases Nat.even_or_odd (n 0 + n 2) with he | he <;> rcases Nat.even_or_odd k₂ with hk | hk
    · exact (Nat.even_iff.1 he).trans (Nat.even_iff.1 hk).symm
    · rw [he.neg_one_pow, hk.neg_one_pow] at hsig; exact absurd hsig (by decide)
    · rw [he.neg_one_pow, hk.neg_one_pow] at hsig; exact absurd hsig (by decide)
    · exact (Nat.odd_iff.1 he).trans (Nat.odd_iff.1 hk).symm
  · exact_mod_cast hn0.trans h₀

end Canon.Skein.TwicePuncturedDisc

end
