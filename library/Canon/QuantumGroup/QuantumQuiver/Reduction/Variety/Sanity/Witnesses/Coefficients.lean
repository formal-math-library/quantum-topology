/-
The semi-invariants of a fibre of the multiplicative moment map are finitely generated.
-/
import Canon.Lemmas.ShortProofs.QuiverFinite.SectionsNoetherian
import Canon.Lemmas.ShortProofs.QuiverReduction.LoopDeterminant
import Canon.Lemmas.ShortProofs.QuiverReductionTests.LocusPoints
import Canon.Lemmas.ShortProofs.QuiverReductionTests.LocusStable

/-!
# Semi-invariant coefficients

If a semi-invariant of a fibre is a combination of others, its coefficients may be taken to be
semi-invariants too, since the group is reductive.  By Hilbert's argument finitely many of the
semi-invariants then generate all of them over the invariants.

## Main results

* `QuantumGroup.VarietySanity.exists_homogeneous_coefficients`: such coefficients.
* `QuantumGroup.VarietySanity.finiteType_semiInvariantAlgebra`: the generators.
-/

noncomputable section

open scoped Polynomial

namespace QuantumGroup.VarietySanity

open SourceTargetQuiver ReductiveDatum
open QuiverFrobenius ShortProofs.QuiverFinite ShortProofs.QuiverReduction
open ShortProofs.QuiverReductionTests

variable {Q : SourceTargetQuiver.{0, 0}} [Fintype Q.I₁] {d : Q.I₀ → ℕ}

/-- The function on `M_fr(Q, d)°` of a polynomial in the coordinates. -/
def ofPolynomial : MvPolynomial (Q.Entry d) ℂ →ₐ[ℂ] FramedLocusRing ℂ Q d := toLocus

variable [DecidableEq Q.I₀]

/-- Functions on `M_fr(Q, d)°` have a common denominator that the action kills. -/
theorem exists_denominator {ι : Type} [Finite ι] (z : ι → FramedLocusRing ℂ Q d) :
    ∃ ζ : FramedLocusRing ℂ Q d,
      (∀ v X', vertexDerivation (FramedLocusRing.action Q d) v X' ζ = 0) ∧
      ∃ p : ι → MvPolynomial (Q.Entry d) ℂ, ∀ i, z i = ofPolynomial (p i) * ζ := by
  have := Fintype.ofFinite ι
  let L := Localization.Away (locusDeterminant ℂ Q d)
  obtain ⟨⟨_, j, rfl⟩, hs⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers (locusDeterminant ℂ Q d)) (S := L) z
  choose p hp using hs
  let δ : FramedLocusRing ℂ Q d := ofPolynomial (locusDeterminant ℂ Q d)
  obtain ⟨u, hu⟩ : IsUnit (δ ^ j) :=
    (IsLocalization.Away.algebraMap_isUnit (S := L) (locusDeterminant ℂ Q d)).pow j
  refine ⟨↑u⁻¹, fun v X' => ?_, p, fun i => ?_⟩
  · set D := vertexDerivation (FramedLocusRing.action Q d) v X'
    have hD : D δ = 0 := by
      have hδ : δ = familyEval (FramedLocusRing.gen ℂ Q d) (locusDeterminant ℂ Q d) :=
        DFunLike.congr_fun (MvPolynomial.algHom_ext fun a =>
          (toLocus_gen a.1 a.2.1 a.2.2).trans (familyEval_X _ a).symm) _
      rw [hδ, familyEval_locusDeterminant]
      refine Finset.prod_induction _ (fun x => D x = 0) (fun a b ha hb => ?_) D.map_one_eq_zero
        fun e _ => ?_
      · rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      · let X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) (FramedLocusRing ℂ Q d) :=
          FramedLocusRing.gen ℂ Q d (.inl e)
        let Y : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) (FramedLocusRing ℂ Q d) :=
          FramedLocusRing.gen ℂ Q d (.inr e)
        change D ((1 + X * Y).det * (1 + Y * X).det) = 0
        have h1 : D (1 + X * Y).det = 0 :=
          derivation_det_eq_zero D (bracket_momentFactor (bracket_locusGen v X') (.inl e))
        rw [Matrix.det_one_add_mul_comm Y X, D.leibniz, h1, smul_zero, add_zero]
    have hu' : D (u : FramedLocusRing ℂ Q d) = 0 := by
      rw [hu, D.leibniz_pow, hD, smul_zero, smul_zero]
    have e := D.leibniz (u : FramedLocusRing ℂ Q d) ↑u⁻¹
    rw [Units.mul_inv, D.map_one_eq_zero, hu', smul_zero, add_zero, smul_eq_mul] at e
    exact (Units.mul_right_eq_zero u).1 e.symm
  · refine (Units.eq_mul_inv_iff_mul_eq u).2 ?_
    rw [hu, mul_comm, ← map_pow]
    exact (Algebra.smul_def (A := L) _ (z i)).symm.trans (hp i).symm

/-- The action on a polynomial times an invariant is that of the derivation. -/
theorem derivation_ofPolynomial_mul {ζ : FramedLocusRing ℂ Q d} {v : Q.I₀}
    {X' : (gl (d v)).lieAlgebra ℂ}
    (hζ : vertexDerivation (FramedLocusRing.action Q d) v X' ζ = 0)
    (p : MvPolynomial (Q.Entry d) ℂ) :
    vertexDerivation (FramedLocusRing.action Q d) v X' (ofPolynomial p * ζ) =
      ofPolynomial (familyDerivation (actingFamily v (lieVectorRep (d v) X')) p) * ζ := by
  rw [Derivation.leibniz, hζ, smul_zero, zero_add, smul_eq_mul, mul_comm]
  refine congrArg (· * ζ) ((locusAction_toLocus v _ p).trans (congrArg toLocus ?_))
  exact derivationAct_ι (A := MvPolynomial (Q.Entry d) ℂ) _ (naturalDerivation v) X' p

/-- A polynomial that the generators multiply by a multiple of the trace, times an invariant, is a
semi-invariant. -/
theorem ofPolynomial_mul_mem_semiInvariants (I : Ideal (FramedLocusRing ℂ Q d)) {θ : Q.I₀ → ℤ}
    {m : ℕ} {ζ : FramedLocusRing ℂ Q d}
    (hζ : ∀ v X', vertexDerivation (FramedLocusRing.action Q d) v X' ζ = 0)
    {x : MvPolynomial (Q.Entry d) ℂ}
    (hx : ∀ v, ∀ A ∈ vertexGenerators v,
      familyDerivation (actingFamily v A) x = (((m : ℂ) * θ v) * A.trace) • x) :
    ofPolynomial x * ζ ∈ (FramedLocusRing.action Q d).semiInvariants I θ m := by
  intro v
  have hne : ∀ p : Fin (d v - 1), lowIndex (d v) p ≠ highIndex (d v) p := fun p => by
    simp [lowIndex, highIndex, Fin.ext_iff]
  have hact := fun X' => derivation_ofPolynomial_mul (hζ v X') x
  refine ⟨fun μ => ?_, fun p => ⟨?_, ?_⟩⟩
  · have hμ : (μ fun _ => θ v) = θ v * ∑ i, μ (Pi.single i 1) := by
      rw [← map_sum, Finset.univ_sum_single, ← smul_eq_mul, ← map_zsmul]
      simp [Pi.smul_def]
    have h := hact (lieAlgebra.h (gl (d v)) ℂ μ)
    rw [lieVectorRep_h, familyDerivation_coweight v _ (hx v) μ, map_smul, smul_mul_assoc] at h
    have e : (m : ℂ) * θ v * (coweightMatrix (d v) μ).trace = (m : ℂ) * (μ fun _ => θ v : ℤ) := by
      simp [coweightMatrix, hμ, mul_assoc]
    rw [e] at h
    exact (sub_eq_zero.2 h).symm ▸ I.zero_mem
  · have h := hact (lieAlgebra.e (gl (d v)) ℂ p)
    rw [lieVectorRep_e, hx v _ (Or.inr (Or.inl ⟨p, rfl⟩)),
      Matrix.trace_single_eq_of_ne _ _ _ (hne p), mul_zero, zero_smul, map_zero, zero_mul] at h
    exact h.symm ▸ I.zero_mem
  · have h := hact (lieAlgebra.f (gl (d v)) ℂ p)
    rw [lieVectorRep_f, hx v _ (Or.inr (Or.inr ⟨p, rfl⟩)),
      Matrix.trace_single_eq_of_ne _ _ _ (hne p).symm, mul_zero, zero_smul, map_zero, zero_mul] at h
    exact h.symm ▸ I.zero_mem

variable [LinearOrder Q.I₁] {g : Q.I₀ → ℂ} {θ : Q.I₀ → ℤ}

variable (Q d g θ) in
/-- The algebra of the semi-invariants of a fibre. -/
abbrev FibreAlgebra := (FramedLocusRing.action Q d).semiInvariantAlgebra
  (FramedLocusRing.fibreIdeal ℂ Q d g) θ

variable (Q d g θ) in
/-- The grading of the semi-invariants of a fibre. -/
abbrev fibreGrading := (FramedLocusRing.action Q d).semiInvariantGrading
  (FramedLocusRing.fibreIdeal ℂ Q d g) θ

variable (d g θ) in
/-- The semi-invariants of weight `θ ^ m` of a fibre. -/
abbrev FibreSemi (m : ℕ) := (FramedLocusRing.action Q d).semiInvariants
  (FramedLocusRing.fibreIdeal ℂ Q d g) θ m

/-- The homogeneous element of a semi-invariant of a fibre. -/
abbrev fibreClass {m : ℕ} (f : FibreSemi d g θ m) := (FramedLocusRing.action Q d).homogeneous
  (FramedLocusRing.fibreIdeal ℂ Q d g) θ m f

/-- The values of a semi-invariant of the fibre under the generators of the action. -/
theorem exists_act_sub_smul_mem (v : Q.I₀) {A : Matrix (Fin (d v)) (Fin (d v)) ℂ}
    (hA : A ∈ vertexGenerators v) :
    ∃ X' : (gl (d v)).lieAlgebra ℂ, lieVectorRep (d v) X' = A ∧
      ∀ m, ∀ f ∈ FibreSemi d g θ m, vertexDerivation (FramedLocusRing.action Q d) v X' f -
        ((m : ℂ) * (θ v : ℂ) * A.trace) • f ∈ FramedLocusRing.fibreIdeal ℂ Q d g := by
  rcases hA with rfl | ⟨p, rfl⟩ | ⟨p, rfl⟩
  · refine ⟨lieAlgebra.h (gl (d v)) ℂ (totalCoweight d v), ?_, fun m f hf => ?_⟩
    · rw [lieVectorRep_h, ← Matrix.diagonal_one]
      refine congrArg Matrix.diagonal (funext fun i => ?_)
      simp [totalCoweight, AddMonoidHom.finsetSum_apply]
    · have e : (totalCoweight d v fun _ => θ v) = θ v * d v := by
        simp [totalCoweight, AddMonoidHom.finsetSum_apply, mul_comm]
      have h := (hf v).1 (totalCoweight d v)
      rw [e] at h
      rw [Matrix.trace_one, Fintype.card_fin, mul_assoc]
      push_cast at h
      exact h
  · refine ⟨lieAlgebra.e (gl (d v)) ℂ p, lieVectorRep_e _ p, fun m f hf => ?_⟩
    rw [Matrix.trace_single_eq_of_ne _ _ _ (show lowIndex (d v) p ≠ highIndex (d v) p by
      simp [lowIndex, highIndex, Fin.ext_iff]), mul_zero, zero_smul, sub_zero]
    exact ((hf v).2 p).1
  · refine ⟨lieAlgebra.f (gl (d v)) ℂ p, lieVectorRep_f _ p, fun m f hf => ?_⟩
    rw [Matrix.trace_single_eq_of_ne _ _ _ (show highIndex (d v) p ≠ lowIndex (d v) p by
      simp [lowIndex, highIndex, Fin.ext_iff]), mul_zero, zero_smul, sub_zero]
    exact ((hf v).2 p).2

set_option backward.isDefEq.respectTransparency false in
/-- **Semi-invariant coefficients**: a semi-invariant that is on the fibre a combination of
semi-invariants of lower degree is one with semi-invariant coefficients. -/
theorem exists_semiInvariant_coefficients {ι : Type} [Fintype ι] {K : ι → ℕ}
    {r : ι → FramedLocusRing ℂ Q d} (hr : ∀ i, r i ∈ FibreSemi d g θ (K i)) {m : ℕ}
    (hK : ∀ i, K i ≤ m) {f : FramedLocusRing ℂ Q d} (hf : f ∈ FibreSemi d g θ m)
    (z : ι → FramedLocusRing ℂ Q d) (hz : ∑ i, z i * r i - f ∈ FramedLocusRing.fibreIdeal ℂ Q d g) :
    ∃ b : ι → FramedLocusRing ℂ Q d, (∀ i, b i ∈ FibreSemi d g θ (m - K i)) ∧
      ∑ i, b i * r i - f ∈ FramedLocusRing.fibreIdeal ℂ Q d g := by
  obtain ⟨ζ, hζ, p, hp⟩ := exists_denominator z
  let I := FramedLocusRing.fibreIdeal ℂ Q d g
  let J := I.restrictScalars ℂ
  let φ : (ι → MvPolynomial (Q.Entry d) ℂ) →ₗ[ℂ] FramedLocusRing ℂ Q d :=
    ∑ i, LinearMap.mulRight ℂ (ζ * r i) ∘ₗ ofPolynomial.toLinearMap ∘ₗ LinearMap.proj i
  have hφ : ∀ x, φ x = ∑ i, ofPolynomial (x i) * ζ * r i := fun x => by
    simp [φ, LinearMap.sum_apply, mul_assoc]
  have hLf : (J.mkQ ∘ₗ φ) p = J.mkQ f := by
    refine (Submodule.Quotient.eq J).2 ?_
    change φ p - f ∈ I
    simpa only [hφ, ← hp] using hz
  obtain ⟨x, hxL, hx⟩ := exists_twisted_killed (fun v i => ((m - K i : ℕ) : ℂ) * θ v)
    (fun v i => by simp) (J.mkQ ∘ₗ φ) p (fun v A hA x t hxt => by
      obtain ⟨X', rfl, hX⟩ := exists_act_sub_smul_mem (g := g) (θ := θ) v hA
      rw [hLf, ← map_smul] at hxt
      set D := vertexDerivation (FramedLocusRing.action Q d) v X'
      have h0 : φ x - t • f ∈ I := (Submodule.Quotient.eq J).1 hxt
      have h1 : D (φ x - t • f) ∈ I := act_mem_locusIdeal _ v X' h0
      have h2 := sum_mem (t := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
        Ideal.mul_mem_left I (ofPolynomial (x i) * ζ) (hX _ _ (hr i))
      have h3 := Submodule.smul_of_tower_mem I t (hX _ _ hf)
      have h4 := Submodule.smul_of_tower_mem I
        ((m : ℂ) * (θ v : ℂ) * (lieVectorRep (d v) X').trace) h0
      refine (Submodule.Quotient.mk_eq_zero J).2
        (show φ (twistedDerivation _ v _ x) ∈ I from ?_)
      have hD : ∀ i, D (ofPolynomial (x i) * ζ * r i) = ofPolynomial (familyDerivation
          (actingFamily v (lieVectorRep (d v) X')) (x i)) * ζ * r i +
            ofPolynomial (x i) * ζ * D (r i) := fun i => by
        rw [D.leibniz, derivation_ofPolynomial_mul (hζ v X'), smul_eq_mul, smul_eq_mul, add_comm,
          mul_comm (r i)]
      rw [map_sub, hφ, map_sum, D.map_smul] at h1
      simp only [hD, Finset.sum_add_distrib] at h1
      convert sub_mem (add_mem (sub_mem h1 h2) h3) h4 using 1
      simp only [hφ, twistedDerivation_apply, map_sub, map_smul, sub_mul, smul_mul_assoc, mul_sub,
        smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, mul_smul_comm, Nat.cast_sub (hK _)]
      simp only [sub_smul, Finset.sum_sub_distrib]
      module)
  refine ⟨fun i => ofPolynomial (x i) * ζ, fun i => ?_, ?_⟩
  · exact ofPolynomial_mul_mem_semiInvariants _ hζ fun v A hA => hx v A hA i
  · have h := (Submodule.Quotient.eq J).1 (hxL.trans hLf)
    rwa [hφ] at h

/-- The powers of a homogeneous semi-invariant are homogeneous. -/
theorem exists_fibreClass_eq_pow {m : ℕ} (f : FibreSemi d g θ m) (k : ℕ) :
    ∃ f' : FibreSemi d g θ (m * k), fibreClass f' = fibreClass f ^ k := by
  refine ⟨⟨_, ShortProofs.QuiverSections.pow_semiInvariant _ _ _ f.2 k⟩, Subtype.ext ?_⟩
  change _ = Polynomial.monomial m _ ^ k
  rw [Polynomial.monomial_pow, ← map_pow]
  rfl

/-- A homogeneous semi-invariant in the ideal that others generate in all polynomials over the
fibre is in the ideal that they generate among the semi-invariants. -/
theorem exists_homogeneous_coefficients {ι : Type} [Fintype ι] {K : ι → ℕ}
    (r : ∀ i, FibreSemi d g θ (K i)) {m : ℕ} (f : FibreSemi d g θ m)
    (h : (fibreClass f).1 ∈ Ideal.span (Set.range fun i => (fibreClass (r i)).1)) :
    ∃ s : ι → FibreAlgebra Q d g θ, (∀ i, s i ∈ fibreGrading Q d g θ (m - K i)) ∧
      ∑ i, s i * fibreClass (r i) = fibreClass f := by
  let I := FramedLocusRing.fibreIdeal ℂ Q d g
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
  choose z hz using fun i => Ideal.Quotient.mk_surjective (I := I) ((c i).coeff (m - K i))
  let r' : ι → FramedLocusRing ℂ Q d := fun i => if K i ≤ m then r i else 0
  have hr' : ∀ i, r' i ∈ FibreSemi d g θ (min (K i) m) := fun i => by
    simp only [r']
    split_ifs with hi
    · exact (min_eq_left hi).symm ▸ (r i).2
    · exact GlModuleAlgebra.zero_semiInvariant _ _ _ _
  have hsum : ∑ i, z i * r' i - f ∈ I := by
    refine Ideal.Quotient.eq.1 ?_
    have h := congrArg (fun p => p.coeff m) hc
    simp only [GlModuleAlgebra.homogeneous, smul_eq_mul, Polynomial.finsetSum_coeff,
      ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, Polynomial.coeff_mul_X_pow',
      Polynomial.coeff_mul_C, le_refl, if_true, Nat.sub_self, Polynomial.coeff_C_zero] at h
    rw [← h, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hz]
    by_cases hi : K i ≤ m
    · rw [if_pos hi, show r' i = r i from if_pos hi]
    · rw [if_neg hi, show r' i = 0 from if_neg hi, map_zero, mul_zero]
  obtain ⟨b, hb, hbf⟩ :=
    exists_semiInvariant_coefficients hr' (fun i => min_le_right _ _) f.2 _ hsum
  have hb' : ∀ i, b i ∈ FibreSemi d g θ (m - K i) := fun i => by
    have e : m - min (K i) m = m - K i := by omega
    exact e ▸ hb i
  refine ⟨fun i => if K i ≤ m then fibreClass ⟨b i, hb' i⟩ else 0, fun i => ?_, Subtype.ext ?_⟩
  · dsimp only
    split_ifs
    · exact GlModuleAlgebra.homogeneous_mem _ _ _ _ _
    · exact zero_mem _
  · rw [AddSubmonoidClass.coe_finsetSum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((map_sum (Polynomial.monomial m)
      (fun i => Ideal.Quotient.mk I (b i * r' i)) Finset.univ).symm.trans
        (congrArg _ ((map_sum _ _ _).symm.trans (Ideal.Quotient.eq.2 hbf))))
    simp only [r']
    split_ifs with hi
    · simp only [MulMemClass.coe_mul, GlModuleAlgebra.homogeneous, Polynomial.monomial_mul_monomial,
        Nat.sub_add_cancel hi, map_mul]
      rfl
    · simp

variable (Q d g θ)

/-- **Hilbert's theorem**: the semi-invariants are generated by finitely many over the
invariants. -/
theorem finiteType_semiInvariantAlgebra :
    Algebra.FiniteType (fibreGrading Q d g θ 0) (FibreAlgebra Q d g θ) := by
  classical
  let R := FramedLocusRing ℂ Q d ⧸ FramedLocusRing.fibreIdeal ℂ Q d g
  have : IsNoetherianRing (FramedLocusRing ℂ Q d) := Algebra.FiniteType.isNoetherianRing ℂ _
  let U : Set R[X] := {p | ∃ m, 0 < m ∧ ∃ f : FibreSemi d g θ m, (fibreClass f).1 = p}
  obtain ⟨T, hTU, hT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset U).1
    (IsNoetherian.noetherian (Submodule.span R[X] U))
  choose K hK r hr using fun t : T => hTU t.2
  have key : ∀ m (f : FibreSemi d g θ m), fibreClass f ∈
      Algebra.adjoin (fibreGrading Q d g θ 0) (Set.range fun i => fibreClass (r i)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro f
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact Subalgebra.algebraMap_mem _
          (⟨fibreClass f, GlModuleAlgebra.homogeneous_mem _ _ _ _ _⟩ : fibreGrading Q d g θ 0)
      obtain ⟨s, hs, hsf⟩ := exists_homogeneous_coefficients r f (by
        rw [show (fun i => (fibreClass (r i)).1) = Subtype.val from funext hr, Subtype.range_coe]
        exact hT.le (Submodule.subset_span ⟨m, hm, f, rfl⟩))
      rw [← hsf]
      refine sum_mem fun i _ => mul_mem ?_ (Algebra.subset_adjoin ⟨i, rfl⟩)
      obtain ⟨b, hb⟩ := exists_eq_homogeneous (hs i)
      exact hb ▸ ih _ (Nat.sub_lt hm (hK i)) b
  refine ⟨⟨Finset.univ.image fun i => fibreClass (r i), ?_⟩⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  refine top_le_iff.1 fun s _ => ?_
  rw [← DirectSum.sum_support_decompose (fibreGrading Q d g θ) s]
  refine sum_mem fun i _ => ?_
  obtain ⟨f, hf⟩ := exists_eq_homogeneous (DirectSum.decompose (fibreGrading Q d g θ) s i).2
  exact hf ▸ key i f

end QuantumGroup.VarietySanity

end
