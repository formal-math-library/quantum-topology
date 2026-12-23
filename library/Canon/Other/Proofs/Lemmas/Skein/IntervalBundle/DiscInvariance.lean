import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PairingLoops
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.ClosureValue
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.NullSets
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Invariance in one disc

A function with the laws of the bracket over a disc takes equal values at two links with spokes
that are joined by an isotopy over a smaller disc: both are the same combination of parts without
crossings, because the combination is seen by the brackets of the closures in space.
-/

noncomputable section

open Set Filter Function Bundle Topology Module MeasureTheory
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon

open Skein SpaceBracket

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F}

namespace FibreWindow

variable {W : FibreWindow I o p} {c r : ℝ} {Θ : Set (ℝ × ℝ)} {L L' : FramedLink J M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space F] [T2Space M] in
/-- Some short shift of the axis misses the parts of finitely many links over the disc. -/
theorem exists_axisShift_avoiding (hr : r ≠ 0) (hr1 : r ^ 2 < 1) {ι : Type*} [Finite ι]
    (S : ι → FramedLink J M) :
    ∃ v, IsAxisShift r v ∧ ∀ i, AvoidsPole r v (W.discPart (S i)) := by
  obtain ⟨ε, hε, hgood⟩ := exists_injective_axisShift hr
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  set B : Set (ℝ × ℝ) := ⋃ i, ⋃ j, (fun t => -planeProj (W.coord (S i) j t)) ''
    {t | p ((S i).curve j t) ∈ range W.base}
  have hB : (volume : Measure (ℝ × ℝ)) B = 0 := by
    refine measure_iUnion_null_iff.2 fun i => measure_iUnion_null fun j =>
      null_image_of_finrank_lt _ (by rw [finrank_prod, finrank_self]; norm_num) _ fun t ht => ?_
    exact (((contDiff_planeProj.differentiable (by simp)) _).comp t
      ((W.contDiffAt_coord (S i) ht).differentiableAt (by simp))).neg
  obtain ⟨v, hv, hvB⟩ := exists_mem_notMem_of_null (volume : Measure (ℝ × ℝ))
    (U := Metric.ball 0 (min ε (|r| / 2))) Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self (lt_min hε (half_pos (abs_pos.2 hr)))⟩ hB
  rw [mem_ball_zero_iff, lt_min_iff] at hv
  obtain ⟨hinj, hinj'⟩ := hgood v hv.1
  refine ⟨v, ⟨hr, hr1, hinj, hinj'⟩, fun i z hz h0 => hvB ?_⟩
  obtain ⟨j, t, e⟩ := mem_iUnion.1 hz.1
  have hq : (S i).curve j t = W.space z.proj := congrArg TotalSpace.proj e
  have hcoord : W.coord (S i) j t = z.proj := by
    rw [coord, hq, leftInverse_invFun W.isPositiveEmbedding.1.injective z.proj]
  -- a point on the shifted axis follows the shift entirely
  set a : ℝ := axisWeight r (planeProj z.proj)
  have ha : a ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  simp only [axisDistSq, axisShift] at h0
  have h1 : z.proj 0 + a * v.1 = 0 ∧ z.proj 1 + a * v.2 = 0 := by
    simp at h0
    constructor <;> nlinarith [sq_nonneg (z.proj 0 + a * v.1), sq_nonneg (z.proj 1 + a * v.2)]
  have hv1 := norm_fst_le v
  have hv2 := norm_snd_le v
  rw [Real.norm_eq_abs] at hv1 hv2
  have hone : a = 1 := by
    refine axisWeight_eq_one hr ?_
    show z.proj 0 ^ 2 + z.proj 1 ^ 2 ≤ r ^ 2 / 2
    rw [eq_neg_of_add_eq_zero_left h1.1, eq_neg_of_add_eq_zero_left h1.2]
    have hsq : ∀ x : ℝ, |x| ≤ |r| / 2 → (-(a * x)) ^ 2 ≤ r ^ 2 / 4 := fun x hx => by
      have hax : |a * x| ≤ |r| / 2 := by
        rw [abs_mul, abs_of_nonneg ha.1]
        exact (mul_le_of_le_one_left (abs_nonneg x) ha.2).trans hx
      calc (-(a * x)) ^ 2 = |a * x| ^ 2 := by rw [neg_sq, sq_abs]
        _ ≤ (|r| / 2) ^ 2 := by gcongr
        _ = r ^ 2 / 4 := by rw [div_pow, sq_abs]; norm_num
    linarith [hsq v.1 (hv1.trans hv.2.le), hsq v.2 (hv2.trans hv.2.le)]
  refine mem_iUnion₂.2 ⟨i, j, t, ?_, ?_⟩
  · rw [mem_ofPred_eq, hq, W.proj_space]
    exact mem_range_self _
  · show -planeProj (W.coord (S i) j t) = v
    rw [hcoord]
    rw [hone, one_mul, one_mul] at h1
    simp only [planeProj, Prod.neg_mk]
    exact Prod.ext (by linarith [h1.1]) (by linarith [h1.2])

/-- **Invariance in one disc.** A function with the laws of the bracket over a disc does not
change when the part of a link with spokes moves by an isotopy over a smaller disc. -/
theorem eq_of_isotopy_over_disc (hE : finrank ℝ E = 2) {s : F → M}
    (hps : IsIntervalBundleWithZeroSection I J p s) (w : TurnForms o) (hr : r ≠ 0)
    (hrc : r ^ 2 ≤ Real.exp (-(2 * c))) (hcol : W.IsCollared r L) (hsp : W.HasSpokes c Θ L)
    {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G] [Module R G] {A : Rˣ}
    {ψ : FramedLink J M → G} (hψ : W.IsDiscEvaluation r L w A ψ)
    (hL : W.IsState r L L) (hL' : W.IsState r L L')
    {Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle J M}
    (hΦ : FramedLink.IsSmoothFamily Φ) (h0 : ∀ i t, Φ i (0, t) = L.band i t)
    (hstay : ∀ i t, (∀ a, Φ i (a, t) = L.band i t) ∨ ∀ a, (Φ i (a, t)).proj ∈ W.tube r)
    (h1 : L'.support = (hΦ.member 1).support) : ψ L' = ψ L := by
  classical
  have hp := hps.1
  have hpl := hps.isLineFibred
  have hr1 : r ^ 2 < 1 := hrc.trans_lt (Real.exp_lt_one_iff.2 (by linarith [hsp.pos]))
  have := finite_discPairing hp.continuous hr1 hcol
  have := Fintype.ofFinite (W.DiscPairing r L)
  obtain ⟨v, hv, hpole⟩ := exists_axisShift_avoiding (W := W) hr hr1
    (fun σ : W.DiscPairing r L => σ.state)
  have hspk : ∀ {T : FramedLink J M}, W.IsState r L T → W.HasSpokes c Θ T := fun hT =>
    hsp.of_agreesOutside hT.agreesOutside hrc
  have him : ∀ {T : FramedLink J M}, W.IsState r L T →
      ∀ i t, T.shadowVelocity I p i t ≠ 0 := fun hT => hT.isRegularShadow.immersed
  -- the pairing of the feet by a state
  set foot : ℝ × ℝ → M := fun x => W.space (spokePoint x 0).proj
  have hrimT : ∀ {T : FramedLink J M}, W.IsState r L T → W.rim T = W.rim L := fun hT =>
    (AgreesOutside.rim_eq W hr1 hT.agreesOutside).symm
  have hfootmem : ∀ {T : FramedLink J M}, W.IsState r L T → ∀ x : Θ, foot x.1 ∈ W.rim T :=
    fun hT x => (hspk hT).rim_eq.symm.subset (mem_image_of_mem _ x.2)
  have hpartner : ∀ σ : W.DiscPairing r L, ∀ x : Θ, ∃ y : Θ,
      W.rimPartner σ.state (foot x.1) = foot y.1 := fun σ x => by
    obtain ⟨y, hy, e⟩ := (hspk σ.isState).rim_eq.subset (W.rimPartner_spec hp.continuous
      (hspk σ.isState).isTransverseToRim (hfootmem σ.isState x)).1
    exact ⟨⟨y, hy⟩, e.symm⟩
  choose P hP using hpartner
  have := (W.finite_rim hp.continuous hsp.isTransverseToRim).to_subtype
  have hfinite : Finite Θ := Finite.of_injective
    (fun x : Θ => (⟨foot x.1, hfootmem hL x⟩ : W.rim L))
    (fun x y e => Subtype.ext (W.space_spokePoint_injective (congrArg Subtype.val e)))
  have hsimple : ∀ σ : W.DiscPairing r L,
      W.IsSimpleOverDisc σ.state ∧ W.discCircles σ.state = 0 := fun σ =>
    ⟨σ.2.choose_spec.2.1, σ.2.choose_spec.2.2.1⟩
  -- closures are measured over the Laurent polynomials
  set Λ := ℤ[T;T⁻¹]
  let A₀ : Λˣ := ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
    by rw [← LaurentPolynomial.T_add]; simp, by rw [← LaurentPolynomial.T_add]; simp⟩
  let _ : Module Λ G := Module.compHom G (evalAt A)
  have hsmul : ∀ (a : Λ) (g : G), a • g = evalAt A a • g := fun _ _ => rfl
  have hunit : Units.map (evalAt A).toMonoidHom A₀ = A := Units.ext (by simp [A₀, evalAt_T])
  have hevA : evalAt A (A₀ : Λ) = (A : R) := congrArg Units.val hunit
  have hevA' : evalAt A ((A₀⁻¹ : Λˣ) : Λ) = ((A⁻¹ : Rˣ) : R) :=
    congrArg Units.val ((map_inv (Units.map (evalAt A).toMonoidHom) A₀).trans
      (congrArg (·⁻¹) hunit))
  have hevpow : ∀ n : ℤ, evalAt A (((-(A₀ ^ 3)) ^ n : Λˣ) : Λ) = (((-(A ^ 3)) ^ n : Rˣ) : R) := by
    intro n
    have h : Units.map (evalAt A).toMonoidHom (-(A₀ ^ 3)) = -(A ^ 3) := by
      ext; simp [hevA]
    exact congrArg Units.val ((map_zpow (Units.map (evalAt A).toMonoidHom) _ n).trans
      (congrArg (· ^ n) h))
  let w₀ := w.pullback W.isPositiveEmbedding
  let f : FramedLink J M → G × (W.DiscPairing r L → Λ) := fun T =>
    (ψ T, fun σ => W.closureValue r v A₀ σ.state T)
  have hturn : ∀ {T T' : FramedLink J M}, W.IsState r L T → W.IsState r L T' →
      ∀ (σ : W.DiscPairing r L) {C C' : FramedLink (𝓡 3) E3},
        C.support = W.closureSupport r v T σ.state → C'.support = W.closureSupport r v T' σ.state →
        halfTurns I w p T - halfTurns I w p T' =
          halfTurns 𝓘(ℝ, ℝ × ℝ) w₀ planeProj C - halfTurns 𝓘(ℝ, ℝ × ℝ) w₀ planeProj C' :=
    fun hT hT' σ _ _ hC hC' => halfTurns_sub_eq_of_closure hpl w hv (him hL) hsp (him hT)
      (him hT') (him σ.isState) hT.agreesOutside hT'.agreesOutside (hspk hT) (hspk hT')
      (hspk σ.isState) (hpole σ) hC hC'
  have hf : W.IsDiscEvaluation r L w A₀ f := by
    refine ⟨?_, ?_, ?_⟩
    · intro W' K T TA TB hT hA hB hN hX hXA hXB hiso
      refine Prod.ext ?_ (funext fun σ => ?_)
      · show ψ T = (A₀ : Λ) • ψ TA + ((A₀⁻¹ : Λˣ) : Λ) • ψ TB
        rw [hsmul, hsmul, hevA, hevA']
        exact hψ.crossing W' K T TA TB hT hA hB hN hX hXA hXB hiso
      · simpa [f, Prod.smul_snd] using closureValue_crossing (A := A₀) hp hv (him σ.isState)
          (hspk σ.isState) (hpole σ) (him hT) (him hA) (him hB) (hspk hT) (hspk hA) (hspk hB)
          hN hX hXA hXB
    · intro T Ψ hΨ hT hT₁ hz hproj hfix
      refine Prod.ext (hψ.reframe T Ψ hΨ hT hT₁ hz hproj hfix) (funext fun σ => ?_)
      refine closureValue_eq_of_family hp hv (him σ.isState) (hspk σ.isState) (hpole σ) (him hT)
        (hspk hT) hΨ hz (fun i t => ?_) rfl
      by_cases hm : T.curve i t ∈ W.openTube r
      · exact .inr fun a => hproj i (a, t) ▸ W.openTube_subset_tube r hm
      · exact .inl fun a => hfix i (a, t) hm
    · intro S S₀ hS hS₀ hSs hS₀s hpair hc
      refine Prod.ext ?_ (funext fun σ => ?_)
      · show ψ S = (_ : Λ) • ψ S₀
        rw [hsmul]
        simp only [map_mul, map_pow, map_sub, map_neg, hevA, hevA', hevpow]
        exact hψ.simple S S₀ hS hS₀ hSs hS₀s hpair hc
      · have hex : ∀ x : Θ, ∃ y : Θ, W.rimPartner S₀ (foot x.1) = foot y.1 := fun x => by
          obtain ⟨y, hy, e⟩ := (hspk hS₀).rim_eq.subset (W.rimPartner_spec hp.continuous
            (hspk hS₀).isTransverseToRim (hfootmem hS₀ x)).1
          exact ⟨⟨y, hy⟩, e.symm⟩
        choose Q hQ using hex
        have hsame : ∀ x : Θ, W.rimPartner S (foot x.1) = foot (Q x).1 := fun x => by
          obtain ⟨h1, h2, h3⟩ := W.rimPartner_spec hp.continuous (hspk hS).isTransverseToRim
            (hfootmem hS x)
          obtain ⟨-, -, h3'⟩ := W.rimPartner_spec hp.continuous (hspk hS₀).isTransverseToRim
            (hfootmem hS₀ x)
          rw [← hQ x]
          exact ((h3' _ (by rw [hrimT hS₀, ← hrimT hS]; exact h1)).1
            ((hpair _ (hfootmem hS x) _ h1).1 ((h3 _ h1).2 (.inr rfl)))).resolve_left h2
        obtain ⟨C, hC, he, hval⟩ := closureValue_simple (A := A₀) hpl w₀ hv (him σ.isState)
          (hspk σ.isState) (hpole σ) (him hS) (hspk hS) hSs (hsimple σ).1 hsame (hP σ)
        obtain ⟨C₀, hC₀, he₀, hval₀⟩ := closureValue_simple (A := A₀) hpl w₀ hv (him σ.isState)
          (hspk σ.isState) (hpole σ) (him hS₀) (hspk hS₀) hS₀s (hsimple σ).1 hQ (hP σ)
        simp only [f, Prod.smul_snd, Pi.smul_apply]
        rw [hval, hval₀, smul_eq_mul, hc, (hsimple σ).2, hturn hS hS₀ σ hC hC₀]
        obtain ⟨n, hn⟩ := he
        obtain ⟨n₀, hn₀⟩ := he₀
        rw [hn, hn₀, show (n + n : ℤ) / 2 = (n + n - (n₀ + n₀)) / 2 + (n₀ + n₀) / 2 by omega,
          zpow_add, Units.val_mul, zero_add, add_zero]
        ring
  obtain ⟨a, ha⟩ := hf.exists_coefficients hE hps hr1 hcol hL
  obtain ⟨a', ha'⟩ := hf.exists_coefficients hE hps hr1 hcol hL'
  -- the closures do not see the move
  have hclosed : ∀ σ : W.DiscPairing r L, W.closureValue r v A₀ σ.state L' =
      W.closureValue r v A₀ σ.state L := fun σ =>
    closureValue_eq_of_family hp hv (him σ.isState) (hspk σ.isState) (hpole σ) (him hL)
      (hspk hL) hΦ h0 hstay h1
  suffices hcoef : a' = a by
    have h := congrArg Prod.fst ha'
    rw [hcoef, ← congrArg Prod.fst ha] at h
    exact h
  rcases isEmpty_or_nonempty (W.DiscPairing r L) with _ | ⟨⟨σ₀⟩⟩
  · exact Subsingleton.elim _ _
  set δ : Λ := -(LaurentPolynomial.T 2 : Λ) - LaurentPolynomial.T (-2)
  have hδ : -(A₀ : Λ) ^ 2 - ((A₀⁻¹ : Λˣ) : Λ) ^ 2 = δ := by
    show -(LaurentPolynomial.T 1 : Λ) ^ 2 - (LaurentPolynomial.T (-1) : Λ) ^ 2 = δ
    rw [LaurentPolynomial.T_pow, LaurentPolynomial.T_pow]
    norm_num [δ]
  -- the value of a pair of chosen states
  have hvalue := fun pr σ : W.DiscPairing r L => closureValue_simple (A := A₀) hpl w₀ hv
    (him σ.isState) (hspk σ.isState) (hpole σ) (him pr.isState) (hspk pr.isState) (hsimple pr).1
    (hsimple σ).1 (hP pr) (hP σ)
  choose C hC hev hval using hvalue
  let α : W.DiscPairing r L → Λˣ := fun pr =>
    (-(A₀ ^ 3)) ^ ((halfTurns I w p pr.state - halfTurns I w p σ₀.state) / 2)
  let β : W.DiscPairing r L → Λˣ := fun σ =>
    (-(A₀ ^ 3)) ^ (halfTurns 𝓘(ℝ, ℝ × ℝ) w₀ planeProj (C σ₀ σ) / 2)
  have hsplit : ∀ pr σ, W.closureValue r v A₀ σ.state pr.state =
      δ ^ Gluing.loops (P pr) (P σ) * ((α pr : Λ) * (β σ : Λ)) := fun pr σ => by
    rw [hval pr σ, (hsimple pr).2, (hsimple σ).2, hδ, zero_add, zero_add]
    obtain ⟨n, hn⟩ := hev pr σ
    obtain ⟨n₀, hn₀⟩ := hev σ₀ σ
    have hd := hturn pr.isState σ₀.isState σ (hC pr σ) (hC σ₀ σ)
    simp only [α, β, hd, hn, hn₀, ← Units.val_mul, ← zpow_add]
    congr 3
    omega
  have hgram : ∀ σ, ∑ pr, (a' pr - a pr) * (α pr : Λ) * δ ^ Gluing.loops (P pr) (P σ) = 0 := by
    intro σ
    have e := hclosed σ
    have e1 := congrFun (congrArg Prod.snd ha') σ
    have e2 := congrFun (congrArg Prod.snd ha) σ
    simp only [f, Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      hsplit] at e1 e2
    rw [e1, e2, ← sub_eq_zero, ← Finset.sum_sub_distrib] at e
    refine (β σ).isUnit.mul_left_eq_zero.1 ?_
    rw [Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl fun pr _ => ?_) e
    ring
  have hinv : ∀ pr, Involutive (P pr) := fun pr x => Subtype.ext (W.space_spokePoint_injective (by
    show foot (P pr (P pr x)).1 = foot x.1
    rw [← hP, ← hP, W.rimPartner_rimPartner hp.continuous (hspk pr.isState).isTransverseToRim
      (hfootmem pr.isState x)]))
  have hne : ∀ pr x, P pr x ≠ x := fun pr x e =>
    (W.rimPartner_spec hp.continuous (hspk pr.isState).isTransverseToRim
      (hfootmem pr.isState x)).2.1 (by rw [hP pr x, e])
  have hinj : Injective P := fun pr pr' e => Subtype.ext (funext fun ⟨y, hy⟩ => by
    obtain ⟨x, hx, rfl⟩ := hsp.rim_eq.subset hy
    rw [pr.2.choose_spec.2.2.2, pr'.2.choose_spec.2.2.2]
    show W.rimPartner pr.state (foot x) = W.rimPartner pr'.state (foot x)
    rw [hP pr ⟨x, hx⟩, hP pr' ⟨x, hx⟩, e])
  have hzero := Gluing.eq_zero_of_closure_eq_zero hinv hne hinj
    Gluing.injective_aeval_loopValue hgram
  exact funext fun pr => sub_eq_zero.1 ((α pr).isUnit.mul_left_eq_zero.1 (congrFun hzero pr))

end FibreWindow

end Canon

end
