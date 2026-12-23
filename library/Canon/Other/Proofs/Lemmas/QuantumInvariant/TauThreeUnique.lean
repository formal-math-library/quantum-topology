import Canon.Other.Proofs.Lemmas.Knot.DiagramIndices
import Canon.Other.Proofs.Lemmas.LinearAlgebra.InertiaBlocks
import Canon.Other.Proofs.Lemmas.LinearAlgebra.InertiaEigenvalues
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ParityGaussInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvenKirbyBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyMelvinThree
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold

/-!
# The surgery invariants at level three have one value

All presentations of a manifold give the same value of `τ_ζ` at a root of order three and of
`⟨·⟩'_3`: these depend on the linking matrix `A` alone, through the parity Gauss sum normalised
by the signature and through the nullity of `A`, the first Betti number of the manifold.

## Main results

* `Canon.ClosedOrientedManifold.IsPresentedBy.nullity_eq`
* `Canon.ClosedOrientedManifold.IsWRTInvariant.eq_of_three`
* `Canon.ClosedOrientedManifold.IsSO3RTInvariant.eq_of_three`
-/

noncomputable section

open Complex Matrix Finset
open scoped ComplexConjugate

namespace Canon

/-- The inertia indices of a non-singular symmetric integer matrix sum to its size. -/
theorem IntegralForm.sigPos_add_sigNeg_of_det_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℤ} (hA : A.IsSymm) (hd : A.det ≠ 0) :
    sigPos (IntegralForm.realForm A) + sigNeg (IntegralForm.realForm A) = Fintype.card n := by
  have hH : (A.map (Int.cast : ℤ → ℝ)).IsHermitian := by
    ext i j
    simp [hA.apply]
  obtain ⟨hp, hq⟩ := sigPos_sigNeg_eq_ncard_eigenvalues hH
  have hne : ∀ i, hH.eigenvalues i ≠ 0 := fun i hi => by
    have h := hH.det_eq_prod_eigenvalues
    rw [Finset.prod_eq_zero (mem_univ i) (by simp [hi])] at h
    rw [show (A.map (Int.cast : ℤ → ℝ)).det = (A.det : ℝ) from
      ((Int.castRingHom ℝ).map_det A).symm] at h
    exact hd (Int.cast_eq_zero.1 h)
  have hdis : Disjoint {i | 0 < hH.eigenvalues i} {i | hH.eigenvalues i < 0} :=
    Set.disjoint_left.2 fun i h h' => lt_asymm (show 0 < hH.eigenvalues i from h) h'
  rw [IntegralForm.realForm, hp, hq, ← Set.ncard_union_eq hdis, show {i | 0 < hH.eigenvalues i} ∪
      {i | hH.eigenvalues i < 0} = Set.univ from
    Set.eq_univ_of_forall fun i => (hne i).lt_or_gt.symm, Set.ncard_univ, Nat.card_eq_fintype_card]

namespace ClosedOrientedManifold

variable {M : ClosedOrientedManifold 3} {L L' : SpatialFramedLink}

/-- The nullity of the linking matrix is the first Betti number of the presented manifold, so it
is the same for every presentation. -/
theorem IsPresentedBy.nullity_eq (h : M.IsPresentedBy L) (h' : M.IsPresentedBy L') :
    (L.numComponents : ℤ) - sigPos (IntegralForm.realForm L.linkingMatrix) -
        sigNeg (IntegralForm.realForm L.linkingMatrix) =
      (L'.numComponents : ℤ) - sigPos (IntegralForm.realForm L'.linkingMatrix) -
        sigNeg (IntegralForm.realForm L'.linkingMatrix) := by
  have := h.connectedSpace
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M.carrier)
  suffices key : ∀ F : SpatialFramedLink, M.IsPresentedBy F → (F.numComponents : ℤ) -
      sigPos (IntegralForm.realForm F.linkingMatrix) -
      sigNeg (IntegralForm.realForm F.linkingMatrix) =
        Module.finrank ℤ (AbelianizedFundamentalGroup M.carrier x₀) from
    (key L h).trans (key L' h').symm
  intro F hF
  obtain ⟨φ, hφ, hker, -, -⟩ := hF.exists_linkingForm x₀
  obtain ⟨r, k, B, hB, hB0, hc⟩ := exists_congruent_fromBlocks_zero F.isSymm_linkingMatrix
  obtain ⟨hk, -⟩ := exists_torsion_equiv_matrixCokernel hφ hker hB0 hc
  have hzero : IntegralForm.realForm (0 : Matrix (Fin k) (Fin k) ℤ) =
      QuadraticMap.weightedSumSquares ℝ (0 : Fin k → ℝ) := by
    ext x
    simp [IntegralForm.realForm, Matrix.toQuadraticForm']
  obtain ⟨hp, hq⟩ := IntegralForm.sigPos_fromBlocks B (0 : Matrix (Fin k) (Fin k) ℤ)
  have hn : F.numComponents = r + k := by simpa using hc.card_eq.symm
  have hr := IntegralForm.sigPos_add_sigNeg_of_det_ne_zero hB hB0
  rw [Fintype.card_fin] at hr
  rw [← hc.equivalent_realForm.sigPos_eq, ← hc.equivalent_realForm.sigNeg_eq, hp, hq, hzero,
    QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares, hk, hn]
  simp
  omega

end ClosedOrientedManifold

/-- For `u = ±i` the positive curl gives `1 + u` and the negative one `1 + u⁻¹`. -/
theorem LinkDiagram.bracketEval_kirbyJones_three_curls {z : ℂˣ} {u : ℂ}
    (hzu : (z : ℂ) - (z : ℂ)⁻¹ = u) (hu : u ^ 2 = -1) :
    bracketEval z (curl.kirbyJones 3) = 1 + u ∧
      bracketEval z (curl.mirror.kirbyJones 3) = 1 + u⁻¹ := by
  have key : ∀ (E : LinkDiagram) (k : ℤ), E.IsPlanar → Fintype.card E.Component = 1 →
      ∑ c, E.sign c = k → bracketEval z (E.kirbyJones 3) = 1 + u ^ k := by
    intro E k hE hc hk
    have := Fintype.card_le_one_iff_subsingleton.mp hc.le
    obtain ⟨i⟩ : Nonempty E.Component := Fintype.card_pos_iff.1 (hc ▸ zero_lt_one)
    let _ : Unique E.Component := uniqueOfSubsingleton i
    have hv : ∀ (v : E.Component → Fin 2) x, v x = v default :=
      fun v x => congrArg v (Subsingleton.elim x default)
    rw [bracketEval_kirbyJones_three hzu hu E hE, ← (Equiv.funUnique _ (Fin 2)).symm.sum_comp,
      Fin.sum_univ_two]
    simp [hk]
  refine ⟨?_, ?_⟩
  · rw [key curl 1 (by unfold UnorientedDiagram.IsPlanar; decide +kernel) (by decide +kernel)
      (by decide +kernel), zpow_one]
  · rw [key curl.mirror (-1) (by unfold UnorientedDiagram.IsPlanar; decide +kernel)
      (by decide +kernel) (by decide +kernel), _root_.zpow_neg_one]

namespace SpatialFramedLink

variable {F : SpatialFramedLink} {z : ℂˣ} {x : ℂ}

/-- `τ_ζ` of a framed link at a root of order three is `√2` to the nullity times the normalised
sum of `i ^ (v A v)`, or its conjugate, as `z - z⁻¹` is `i` or `-i`. -/
theorem IsWRTValue.eq_parityGaussSum (h : F.IsWRTValue 3 z x)
    (hz : IsPrimitiveRoot (z : ℂ) 12) :
    let g : ℂ := (Real.sqrt 2 : ℂ) ^ ((F.numComponents : ℤ) -
        sigPos (IntegralForm.realForm F.linkingMatrix) -
        sigNeg (IntegralForm.realForm F.linkingMatrix)) *
      (((Real.sqrt 2 : ℂ) ^ F.numComponents)⁻¹ *
        cexp (-(Real.pi * I / 4 * IntegralForm.signature F.linkingMatrix)) *
        ∑ v : Fin F.numComponents → Fin 2, parityWeight F.linkingMatrix (parityVec v))
    ((z : ℂ) - (z : ℂ)⁻¹ = I ∧ x = g) ∨ ((z : ℂ) - (z : ℂ)⁻¹ = -I ∧ x = conj g) := by
  classical
  intro g
  obtain ⟨D, hD, rfl⟩ := h
  obtain ⟨κ, hκ⟩ := hD.exists_componentEquiv
  obtain ⟨hp, hq⟩ := hD.indices_eq_inertia
  set u : ℂ := (z : ℂ) - (z : ℂ)⁻¹ with hudef
  have hu : u ^ 2 = -1 := by
    have h6 : (z : ℂ) ^ 6 = -1 := (hz.pow (by norm_num) (by norm_num)).eq_neg_one_of_two_right
    have h4 : (z : ℂ) ^ 4 - (z : ℂ) ^ 2 + 1 = 0 := by
      have : ((z : ℂ) ^ 2 + 1) * ((z : ℂ) ^ 4 - (z : ℂ) ^ 2 + 1) = 0 := by linear_combination h6
      refine (mul_eq_zero.mp this).resolve_left fun h => ?_
      exact hz.pow_ne_one_of_pos_of_lt (l := 4) (by norm_num) (by norm_num)
        (by linear_combination ((z : ℂ) ^ 2 - 1) * h)
    have h0 := z.ne_zero
    rw [hudef]
    field_simp
    linear_combination h4
  obtain ⟨hc, hm⟩ := LinkDiagram.bracketEval_kirbyJones_three_curls (z := z) rfl hu
  have hS : bracketEval z (D.kirbyJones 3) = ∑ v : Fin F.numComponents → Fin 2,
      u ^ (parityVec v ⬝ᵥ F.linkingMatrix *ᵥ parityVec v) := by
    rw [LinkDiagram.bracketEval_kirbyJones_three (a := z) rfl hu D hD.represents.isPlanar,
      ← (κ.arrowCongr (Equiv.refl (Fin 2))).sum_comp
        fun v => u ^ (parityVec v ⬝ᵥ F.linkingMatrix *ᵥ parityVec v)]
    refine sum_congr rfl fun v _ => ?_
    rw [← LinkDiagram.sum_sign_mul_eq_dotProduct hκ]
    congr 1
    refine sum_congr rfl fun c _ => ?_
    simp [parityVec, Equiv.arrowCongr]
  set S : ℂ := ∑ v : Fin F.numComponents → Fin 2, parityWeight F.linkingMatrix (parityVec v)
  have hg : g = S / ((1 + I) ^ D.positiveIndex * (1 + I⁻¹) ^ D.negativeIndex) := by
    have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by simp
    have e1 : (1 + I : ℂ) = (Real.sqrt 2 : ℂ) * cexp (Real.pi * I / 4) := by
      rw [show (Real.pi : ℂ) * I / 4 = ((Real.pi / 4 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
        Real.sin_pi_div_four]
      push_cast
      have : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
      linear_combination (-(1 + I) / 2) * this
    have e2 : (1 + I⁻¹ : ℂ) = (Real.sqrt 2 : ℂ) * (cexp (Real.pi * I / 4))⁻¹ := by
      have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
      rw [← div_eq_mul_inv, eq_div_iff (Complex.exp_ne_zero _), Complex.inv_I]
      refine mul_left_cancel₀ hs0 ?_
      linear_combination (-(1 - I)) * e1 - hsq - I_sq
    have hsig : cexp (-(Real.pi * I / 4 * IntegralForm.signature F.linkingMatrix)) =
        cexp (Real.pi * I / 4) ^ ((D.negativeIndex : ℤ) - D.positiveIndex) := by
      rw [← Complex.exp_int_mul, IntegralForm.signature, hp, hq]
      congr 1
      push_cast
      ring
    show (Real.sqrt 2 : ℂ) ^ ((F.numComponents : ℤ) - _ - _) * (_ * _ * S) = _
    rw [e1, e2, mul_pow, mul_pow, hsig, ← hp, ← hq, zpow_sub₀ hs0, zpow_sub₀ hs0,
      zpow_sub₀ (Complex.exp_ne_zero _), zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast,
      zpow_natCast, inv_pow]
    field_simp
  have hval : D.wrtValue 3 z = (∑ v : Fin F.numComponents → Fin 2,
      u ^ (parityVec v ⬝ᵥ F.linkingMatrix *ᵥ parityVec v)) /
        ((1 + u) ^ D.positiveIndex * (1 + u⁻¹) ^ D.negativeIndex) := by
    rw [LinkDiagram.wrtValue, if_neg (by norm_num), hS, hc, hm]
  have h' : u = I ∨ u = -I := sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [hu, Complex.I_sq])
  rcases h' with e | e
  · exact Or.inl ⟨e, by rw [hg, hval, e]; rfl⟩
  · refine Or.inr ⟨e, ?_⟩
    rw [hg, hval, e, map_div₀, map_mul, map_pow, map_pow, map_add, map_add, map_inv₀, map_one,
      Complex.conj_I, map_sum]
    congr 1
    exact sum_congr rfl fun v _ => by rw [parityWeight, map_zpow₀, Complex.conj_I]

end SpatialFramedLink

namespace ClosedOrientedManifold

variable {M : ClosedOrientedManifold 3} {x x' : ℂ}

/-- At a root of order three a manifold has at most one value of `τ_ζ`. -/
theorem IsWRTInvariant.eq_of_three {z : ℂˣ} (h : M.IsWRTInvariant 3 z x)
    (h' : M.IsWRTInvariant 3 z x') : x = x' := by
  obtain ⟨⟨-, hz⟩, L, hL, hx⟩ := h
  obtain ⟨-, L', hL', hx'⟩ := h'
  rw [if_neg (by norm_num)] at hx hx'
  have hz' : IsPrimitiveRoot (z : ℂ) 12 := hz
  have hI : (I : ℂ) ≠ -I := fun e => I_ne_zero (by linear_combination e / 2)
  have e1 := hL.normalised_sum_parityWeight_eq hL'
  have e2 := hL.nullity_eq hL'
  rcases hx.eq_parityGaussSum hz' with ⟨a, b⟩ | ⟨a, b⟩ <;>
    rcases hx'.eq_parityGaussSum hz' with ⟨a', b'⟩ | ⟨a', b'⟩
  · rw [b, b', e2, e1]
  · exact absurd (a.symm.trans a') hI
  · exact absurd (a'.symm.trans a) hI
  · rw [b, b', e2, e1]

/-- At `r = 3` a manifold has at most one value of `⟨·⟩'_r`. -/
theorem IsSO3RTInvariant.eq_of_three {a : ℂˣ} (h : M.IsSO3RTInvariant 3 a x)
    (h' : M.IsSO3RTInvariant 3 a x') : x = x' := by
  obtain ⟨⟨-, -, ha⟩, L, hL, D, hD, rfl⟩ := h
  obtain ⟨-, L', hL', D', hD', rfl⟩ := h'
  have h0 := LinkDiagram.sq_sub_inv_sq_ne_zero ha le_rfl
  set η := LinkDiagram.so3Eta 3 a with hη
  have hη0 : η ≠ 0 := div_ne_zero h0 (mul_ne_zero I_ne_zero (by simp))
  have hη2 : η ^ 2 = 1 := by
    have h6 : (a : ℂ) ^ 6 = 1 := ha.pow_eq_one
    have h4 : (a : ℂ) ^ 4 + (a : ℂ) ^ 2 + 1 = 0 := by
      have : ((a : ℂ) ^ 2 - 1) * ((a : ℂ) ^ 4 + (a : ℂ) ^ 2 + 1) = 0 := by linear_combination h6
      refine (mul_eq_zero.mp this).resolve_left fun h => ?_
      exact ha.pow_ne_one_of_pos_of_lt (l := 2) (by norm_num) (by norm_num)
        (by linear_combination h)
    have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hne : ((a : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 a.ne_zero
    rw [hη, LinkDiagram.so3Eta, Nat.cast_ofNat, div_pow, mul_pow, Complex.I_sq, hs]
    field_simp
    grobner
  have key : ∀ {E : LinkDiagram} {F : SpatialFramedLink}, E.RepresentsFramed F →
      E.so3RTValue 3 a = η * η ^ ((F.numComponents : ℤ) -
        sigPos (IntegralForm.realForm F.linkingMatrix) -
        sigNeg (IntegralForm.realForm F.linkingMatrix)) := by
    intro E F hE
    obtain ⟨hp, hq⟩ := hE.indices_eq_inertia
    rw [LinkDiagram.so3RTValue, LinkDiagram.evenKirbyBracket_three,
      LinkDiagram.evenKirbyBracket_three, map_one, mul_one, mul_one, ← hη, ← zpow_natCast,
      ← zpow_add₀ hη0, ← zpow_one_add₀ hη0, ← hp, ← hq, hE.represents.numComponents_eq]
    have h2 : η ^ (2 * (E.negativeIndex : ℤ)) = 1 := by
      rw [_root_.zpow_mul, zpow_ofNat, hη2, _root_.one_zpow]
    conv_rhs => rw [← mul_one (η ^ _), ← h2, ← zpow_add₀ hη0]
    congr 1
    push_cast
    ring
  rw [key hD, key hD', hL.nullity_eq hL']

end ClosedOrientedManifold

end Canon

end
