/-
The top generators of pairs of curves with two crossings.
-/
import Canon.HeegaardFloer.Holomorphic.WhitneyDisk.Sanity
import Canon.Lemmas.FloerTheory.TopGenerator.Torsion
import Canon.Lemmas.FloerTheory.TriangleEdges.StepTriple
import Canon.Lemmas.FloerTheory.TriangleStepTests.CliffordMoves
import Canon.Models.StatementNotions.SignedTriangleMap.FingerPair

/-!
# Top generators of pairs with two crossings

Where two families of curves cross twice, with a bigon off the basepoint from one crossing to the
other, a top generator over the integers is the first crossing at level zero, up to sign.  No disc
has to be counted: the differential lowers the degree by one, so it is a number at each level.  So
it is for the circles of the finger moves, for every path of almost complex structures and all
systems of orientations.

## Main results

* `StatementNotions.exists_eq_single_of_two_crossings`: two crossings.
* `StatementNotions.exists_eq_single_upper`, `StatementNotions.exists_eq_single_lower`: the finger
  moves.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
open FloerTheory.FingerTriangle
open FloerAnalysis.CliffordFinger TorusSphereMaps
open AnalyticDiagram.integralHomology (IsCounted count)
open FarFloer.ContactIndependence (IsIntegralTopGenerator nearlySymmetricFor
  signedNonPositiveDifferential IsHomogeneousTorsionChain)

noncomputable section

namespace StatementNotions

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} {z : S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {o : CoherentOrientation (nearlySymmetricFor V g) (torus a) (torus b)}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **Two crossings**: where two families cross in `x` and `y` alone and a class of index one leads
from `x` to `y` off the basepoint, a top generator is, up to sign, the crossing `x` at level zero,
for every path and every system of orientations. -/
theorem exists_eq_single_of_two_crossings {x y : ↥(torus a ∩ torus b)} (hxy : ∀ w, w = x ∨ w = y)
    (ht : ∀ w, IsTorsionGenerator a b z w)
    {φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y}
    (hμ : IsMaslovIndex a b φ 1) (hn : HasClassMultiplicity SymmetricProductSpace.mk a b z φ 0)
    {θ : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ℤ} (h : IsIntegralTopGenerator a b z B o J θ) :
    ∃ δ : ℤˣ, θ = Finsupp.single (x, ⟨0, self_mem_Iic⟩) (δ : ℤ) := by
  obtain ⟨-, -, M, e, hM, hhom, hcyc, hne, hgen, hmax⟩ := h
  set D := signedNonPositiveDifferential a b z o J with hD
  have h1 : M x - M y = 1 := by simpa using hM x y (ht x) (ht y) φ 1 0 hμ hn
  let c (w w' : ↥(torus a ∩ torus b)) (n : ℤ) : ℤ := count SymmetricProductSpace.mk a b z J
    (w : SymmetricProductSpace S d) w' (fun φ O => o.diskSign (x := w) (y := w') J φ O) n
  have hc : ∀ w w' n, c w w' n ≠ 0 → M w - M w' = 1 - 2 * n := fun w w' n h0 => by
    by_contra hne
    refine h0 ?_
    simp only [c, count]
    split_ifs
    · rfl
    exact finsum_eq_zero_of_forall_eq_zero fun ψ => if_neg fun hψ =>
      hne (hM w w' (ht w) (ht w') ψ 1 n ((hψ.1 1).2 rfl) ((hψ.2 n).2 rfl))
  have hs : ∀ (p : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ))) (r : ℤ), D (Finsupp.single p r) =
      r • ∑ᶠ q : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)),
        Finsupp.single q (c p.1 q.1 ((p.2 : ℤ) - q.2)) := fun p r => by
    rw [hD, signedNonPositiveDifferential, levelDifferential, Finsupp.linearCombination_single]
  have hx : ∀ i r, D (Finsupp.single (x, i) r) = Finsupp.single (y, i) (r * c x y 0) := by
    intro i r
    rw [hs, finsum_eq_single _ (y, i) fun q hq => ?_, sub_self, Finsupp.smul_single, smul_eq_mul]
    rw [Finsupp.single_eq_zero]
    by_contra h0
    have h2 := hc _ _ _ h0
    obtain ⟨w, j⟩ := q
    rcases hxy w with rfl | rfl
    · simp only [sub_self] at h2
      omega
    · refine hq (Prod.ext rfl (Subtype.ext ?_))
      simp only at h2 ⊢
      omega
  have h0 : ∀ v, D v (x, ⟨0, self_mem_Iic⟩) = 0 := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => rw [map_add, Finsupp.add_apply, hv, hw, add_zero]
    | single p r =>
      rw [hs, Finsupp.smul_apply]
      refine smul_eq_zero_of_right _ (finsum_induction (fun m : ↥(torus a ∩ torus b) ×
        ↥(Iic (0 : ℤ)) →₀ ℤ => m (x, ⟨0, self_mem_Iic⟩) = 0) rfl
        (fun v w hv hw => by rw [Finsupp.add_apply, hv, hw, add_zero]) fun q => ?_)
      by_cases hq : q = (x, ⟨0, self_mem_Iic⟩)
      · subst hq
        rw [Finsupp.single_eq_same]
        by_contra h0
        have h2 := hc _ _ _ h0
        have h3 : (p.2 : ℤ) ≤ 0 := p.2.2
        rcases hxy p.1 with hp | hp <;> rw [hp] at h2 <;> simp only [sub_self, sub_zero] at h2 <;>
          omega
      · exact Finsupp.single_eq_of_ne (Ne.symm hq)
  have hx0 : ∀ {k}, e < k → c x y 0 = 0 → M x = k → False := fun {k} hk hc0 hMk => by
    obtain ⟨v, hv⟩ := hmax k (Finsupp.single (x, ⟨0, self_mem_Iic⟩) 1) hk (fun p hp => by
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hp)]
      exact ⟨ht x, by simpa using hMk⟩) (by rw [hx, hc0, mul_zero, Finsupp.single_zero])
    have := h0 v
    rw [hv, Finsupp.single_eq_same] at this
    exact one_ne_zero this
  obtain ⟨p, hp⟩ : θ.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h => by
    exact one_ne_zero (hne 1 (h ▸ by rw [smul_zero]; exact zero_mem _))
  have hdeg := fun q hq => (hhom q hq).2
  obtain ⟨r, rfl⟩ : ∃ r, θ = Finsupp.single p r := by
    refine Finsupp.support_subset_singleton'.1 fun q hq => Finset.mem_singleton.2 ?_
    have h2 := (hdeg q hq).trans (hdeg p hp).symm
    have h3 : q.1 = p.1 := by
      rcases hxy p.1 with h3 | h3 <;> rcases hxy q.1 with h4 | h4 <;> rw [h3, h4] at h2 ⊢ <;> omega
    rw [h3] at h2
    exact Prod.ext h3 (Subtype.ext (by omega))
  have hr : r ≠ 0 := by
    rintro rfl
    simp at hp
  obtain ⟨w, i⟩ := p
  have hi : (i : ℤ) ≤ 0 := i.2
  have he := hdeg _ hp
  rcases hxy w with rfl | rfl
  · have hc0 : c w y 0 = 0 := by
      have h2 := hcyc
      rw [hx, Finsupp.single_eq_zero] at h2
      exact (mul_eq_zero.1 h2).resolve_left hr
    obtain hi0 | hi0 := hi.lt_or_eq
    · exact (hx0 (k := M w) (by simp only at he; omega) hc0 rfl).elim
    obtain rfl : i = ⟨0, self_mem_Iic⟩ := Subtype.ext hi0
    obtain ⟨k, v, hv⟩ := hgen (Finsupp.single (w, ⟨0, self_mem_Iic⟩) 1) (fun q hq => by
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hq)]
      exact ⟨ht w, he⟩) (by rw [hx, hc0, mul_zero, Finsupp.single_zero])
    have h2 := h0 v
    rw [hv, Finsupp.smul_single, ← Finsupp.single_sub, Finsupp.single_eq_same, smul_eq_mul,
      sub_eq_zero] at h2
    exact ⟨⟨r, k, by rw [mul_comm, ← h2], h2.symm⟩, rfl⟩
  · by_cases hc0 : c x w 0 = 0
    · exact (hx0 (k := M x) (by simp only at he; omega) hc0 rfl).elim
    · refine (hc0 (hne _ ⟨Finsupp.single (x, i) r, ?_⟩)).elim
      rw [hx, Finsupp.smul_single, smul_eq_mul, mul_comm]

/-- In a set with two elements two different ones are all. -/
theorem forall_eq_or_eq_of_equiv {α β : Type*} (e : α ≃ β) {p q : α} (h : ∀ w, w = p ∨ w = q)
    {x y : β} (hxy : x ≠ y) (w : β) : w = x ∨ w = y := by
  obtain ⟨w, rfl⟩ := e.surjective w
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  simp only [EmbeddingLike.apply_eq_iff_eq, ne_eq] at hxy ⊢
  rcases h w with rfl | rfl <;> rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> simp_all

/-- **The top generator of a pair with two bigons** and no third crossing. -/
theorem IsBigonPair.exists_eq_single {α β : Fin d → Circle → S} {w : S}
    {x y : SymmetricProductSpace S d}
    {φ : Bool → WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x y}
    {O : Bool → Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (P : IsBigonPair (range ∘ α) (range ∘ β) z w φ O)
    (hα : CurveFamily.IsCurveFamily α) (hβ : CurveFamily.IsCurveFamily β)
    (hαβ : CurveFamily.Crosses α β) (hz : z ∈ offCurves (range ∘ α) (range ∘ β))
    (hx : x ∈ torus (range ∘ α) ∩ torus (range ∘ β))
    (hy : y ∈ torus (range ∘ α) ∩ torus (range ∘ β))
    (ht : IsTorsionGenerator (range ∘ α) (range ∘ β) z ⟨x, hx⟩) {A : Type*}
    (e : A ≃ ↥(torus (range ∘ α) ∩ torus (range ∘ β))) {p q : A} (he : ∀ w, w = p ∨ w = q)
    {o : CoherentOrientation (nearlySymmetricFor V g) (torus (range ∘ α)) (torus (range ∘ β))}
    {θ : ↥(torus (range ∘ α) ∩ torus (range ∘ β)) × ↥(Iic (0 : ℤ)) →₀ ℤ}
    (h : IsIntegralTopGenerator (range ∘ α) (range ∘ β) z B o J θ) :
    ∃ δ : ℤˣ, θ = Finsupp.single (⟨x, hx⟩, ⟨0, self_mem_Iic⟩) (δ : ℤ) := by
  have hμ : IsMaslovIndex (range ∘ α) (range ∘ β) (φ true) 1 := (P.index true 1).2 rfl
  have hn := (P.multiplicity true 0).2 rfl
  have hne : (⟨x, hx⟩ : ↥(torus (range ∘ α) ∩ torus (range ∘ β))) ≠ ⟨y, hy⟩ := fun hxy => by
    obtain rfl : x = y := congrArg Subtype.val hxy
    exact absurd (ht (φ true) 1 0 hμ hn) (by norm_num)
  have hxy := forall_eq_or_eq_of_equiv e he hne
  refine exists_eq_single_of_two_crossings hxy (fun w => ?_) (φ := φ true) hμ hn h
  rcases hxy w with rfl | rfl
  · exact ht
  · exact FloerTheory.TopGenerator.isTorsionGenerator_of_areInOneSpinClass hα hβ hαβ hz ht
      ⟨φ true, 1, 0, hμ, hn⟩

section Finger

open FloerTheory.CliffordMoves
open StabilisationExample (baseSphere)

/-- The longitude and its finger have two crossings. -/
def upperCrossings : ↥(torus (range ∘ TorusSlopes.flat) ∩ torus (range ∘ SineBigon.wave 1)) ≃
    ↥(torus (range ∘ upperCircle) ∩ torus (range ∘ finger)) :=
  isConjugateCurves_shiftedSwap.generatorEquiv.trans isConjugateCurves_heightFlip.generatorEquiv

/-- **The top generator of the finger move of the longitude** is the crossing next to the finger,
for every path and all systems of orientations. -/
theorem exists_eq_single_upper {σ : TripleData (X := baseSphere) upperBase} (hσ : σ.third = finger)
    {o : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
      (torus (range ∘ upperBase.upper)) (torus (range ∘ σ.third))} {J : upperBase.StructurePath}
    {θ : ↥(torus (range ∘ upperBase.upper) ∩ torus (range ∘ σ.third)) × ↥(Iic (0 : ℤ)) →₀ ℤ}
    (h : IsIntegralTopGenerator _ _ upperBase.basepoint σ.marked o J θ) :
    ∃ p : ↥(torus (range ∘ upperBase.upper) ∩ torus (range ∘ σ.third)), p.1 = thetaCorner ∧
      ∃ δ : ℤˣ, θ = Finsupp.single (p, ⟨0, self_mem_Iic⟩) (δ : ℤ) := by
  have hd : 0 < upperBase.genus + 1 - 1 := one_pos
  let N := FloerTheory.TriangleEdges.triple σ hd
  obtain ⟨y, φ, O, P⟩ : ∃ (y : upperBase.SymProduct) (φ : Bool → WhitneyClass
      (torus (range ∘ upperBase.upper)) (torus (range ∘ σ.third)) thetaCorner y) (O : _),
      IsBigonPair (range ∘ upperBase.upper) (range ∘ σ.third) upperBase.basepoint fingerPoint φ O :=
    by
    have h := exists_isBigonPair_finger
    rw [← hσ] at h
    exact h
  obtain ⟨⟨u, hu⟩, -⟩ := Quot.exists_rep (φ true)
  have e : ↥(torus (range ∘ TorusSlopes.flat) ∩ torus (range ∘ SineBigon.wave 1)) ≃
      ↥(torus (range ∘ upperBase.upper) ∩ torus (range ∘ σ.third)) := by
    rw [hσ]
    exact upperCrossings
  have ht : ∀ γ : Fin 1 → Circle → AngleTorus, γ = finger →
      ∀ h : thetaCorner ∈ torus (range ∘ upperCircle) ∩ torus (range ∘ γ),
        IsTorsionGenerator (range ∘ upperCircle) (range ∘ γ) point ⟨thetaCorner, h⟩ := by
    rintro _ rfl h
    obtain ⟨-, M, e, -, hhom, -⟩ := isTopGenerator_finger h
    exact (hhom (⟨thetaCorner, h⟩, ⟨0, self_mem_Iic⟩) (by simp)).1
  exact ⟨⟨thetaCorner, hu.mem_inter.1⟩, rfl, P.exists_eq_single (N.isCurveFamily_curve 1)
    (N.isCurveFamily_curve 2) (N.transverse 1 2 (by decide))
    (fun e => e.elim (N.w_notMem 0 1) (N.w_notMem 0 2)) hu.mem_inter.1 hu.mem_inter.2
    (ht _ hσ hu.mem_inter.1) e SineBigon.eq_upperGen_or_eq_lowerGen h⟩

/-- **The top generator of the finger move of the meridian** likewise. -/
theorem exists_eq_single_lower {σ : TripleData (X := baseSphere) lowerBase} (hσ : σ.third = finger')
    {o : CoherentOrientation (nearlySymmetricFor σ.nearDiagonal σ.metric)
      (torus (range ∘ σ.third)) (torus (range ∘ lowerBase.lower))} {J : lowerBase.StructurePath}
    {θ : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ lowerBase.lower)) × ↥(Iic (0 : ℤ)) →₀ ℤ}
    (h : IsIntegralTopGenerator _ _ lowerBase.basepoint σ.marked o J θ) :
    ∃ p : ↥(torus (range ∘ σ.third) ∩ torus (range ∘ lowerBase.lower)), p.1 = lowerThetaCorner ∧
      ∃ δ : ℤˣ, θ = Finsupp.single (p, ⟨0, self_mem_Iic⟩) (δ : ℤ) := by
  have hd : 0 < lowerBase.genus + 1 - 1 := one_pos
  let N := FloerTheory.TriangleEdges.triple σ hd
  obtain ⟨y, φ, O, P⟩ : ∃ (y : lowerBase.SymProduct) (φ : Bool → WhitneyClass
      (torus (range ∘ σ.third)) (torus (range ∘ lowerBase.lower)) lowerThetaCorner y) (O : _),
      IsBigonPair (range ∘ σ.third) (range ∘ lowerBase.lower) lowerBase.basepoint
        (swap fingerPoint) φ O := by
    have h := exists_isBigonPair_finger'
    rw [← hσ] at h
    exact h
  obtain ⟨⟨u, hu⟩, -⟩ := Quot.exists_rep (φ true)
  have e : ↥(torus (range ∘ TorusSlopes.flat) ∩ torus (range ∘ SineBigon.wave 1)) ≃
      ↥(torus (range ∘ σ.third) ∩ torus (range ∘ lowerBase.lower)) := by
    rw [hσ]
    exact upperCrossings.trans isConjugateCurves_swap.generatorEquiv
  have ht : ∀ γ : Fin 1 → Circle → AngleTorus, γ = finger' →
      ∀ h : lowerThetaCorner ∈ torus (range ∘ γ) ∩ torus (range ∘ lowerCircle),
        IsTorsionGenerator (range ∘ γ) (range ∘ lowerCircle) (swap point)
          ⟨lowerThetaCorner, h⟩ := by
    rintro _ rfl h
    obtain ⟨-, M, e, -, hhom, -⟩ := isTopGenerator_finger' h
    exact (hhom (⟨lowerThetaCorner, h⟩, ⟨0, self_mem_Iic⟩) (by simp)).1
  exact ⟨⟨lowerThetaCorner, hu.mem_inter.1⟩, rfl, P.exists_eq_single (N.isCurveFamily_curve 2)
    (N.isCurveFamily_curve 0) (N.transverse 2 0 (by decide))
    (fun e => e.elim (N.w_notMem 0 2) (N.w_notMem 0 0)) hu.mem_inter.1 hu.mem_inter.2
    (ht _ hσ hu.mem_inter.1) e SineBigon.eq_upperGen_or_eq_lowerGen h⟩

end Finger

end StatementNotions

end
