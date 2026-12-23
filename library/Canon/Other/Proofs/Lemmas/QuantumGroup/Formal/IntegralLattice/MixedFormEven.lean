import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Independence
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.CartanLattice
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.CartanSeparation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.MixedForm

/-!
# The even part of the mixed lattice

The tensors of the monomials `F^(m) K_γ (q; q)_n E^(n)` are independent over the series in `√ℏ`,
and those with all `γ` even span the same lattice as the even monomials `F^(m) K_m Q^ev(κ) E^(n)`
scaled by `(q; q)_κ (q; q)_n`. So the latter span the intersection of the powers of the mixed
lattice with the lattice of the even monomials.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 8.7.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.linearIndependent_mixedMonomial`: independence.
* `Canon.FormalQuantumGroup.IsStandardData.mem_mixedPower_inf_iff`: the intersection.
* `Canon.FormalQuantumGroup.IsStandardData.prod_pbwScale_dvd_of_mem_mixedPower`: the coordinates.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.FormalQuantumGroup

open NegativeHalf (halfScale)

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}

omit [Fintype I] [DecidableEq I] in
/-- A tensor over the legs as a product of legs. -/
theorem legTensor_rootLeg {a : I → I → ℤ} {n : ℕ} (x : Fin n → FormalQuantumGroup a d) :
    (legTensor a d n fun i ↦ rootLeg a d 0 (x i)) =
      (List.ofFn fun i ↦ rootLeg a d i (x i)).prod := by
  simp [legTensor_apply, rootPlace_rootLeg]

omit [DecidableEq I] in
/-- The factor of the Cartan and positive exponents. -/
theorem pbwScale_zero_mid (κ : I → ℕ) (n : Fin w.length → ℕ) :
    pbwScale D (0, κ, n) = (∏ i, qPochhammer (T (2 * D.d i : ℤ)) (κ i)) * halfScale D n := by
  simp [pbwScale, halfScale, qPochhammer]

/-- The tensors of the monomials of the mixed lattice are linearly independent. -/
theorem IsStandardData.linearIndependent_mixedMonomial (h : IsStandardData D d w) (n : ℕ) :
    LinearIndependent (PowerSeries ℂ) fun J : Fin n → MixedIndex w ↦
      legTensor D.a d n fun i ↦ rootLeg D.a d 0 (mixedMonomial D d w (J i)) := by
  have hne : ∀ J : Fin n → MixedIndex w,
      ∏ i, parameterHom (halfScale D (J i).2.2) ≠ 0 := fun J ↦
    Finset.prod_ne_zero_iff.2 fun i _ ↦ (map_ne_zero_iff _ parameterHom_injective).2
      fun h0 ↦ pbwScale_ne_zero D (0, 0, (J i).2.2) (by rw [pbwScale_zero_mid, h0, mul_zero])
  have hind := h.linearIndependent_prod_mul_K_mul n
  rw [linearIndependent_iff'] at hind ⊢
  intro s g hg J hJ
  refine (mul_eq_zero.1 (hind s (fun J ↦ g J * ∏ i, parameterHom (halfScale D (J i).2.2))
    ?_ J hJ)).resolve_right (hne J)
  rw [← hg]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [mul_smul, ← legTensor_rootLeg, ← MultilinearMap.map_smul_univ]
  simp only [mixedMonomial, mul_smul_comm, rootLeg_smul]
  rfl

/-- A monomial of the mixed lattice with even `γ` is a combination of the scaled even monomials
of the same outer exponents. -/
theorem IsStandardData.mixedMonomial_even_mem (h : IsStandardData D d w)
    (m : Fin w.length → ℕ) (γ : I →₀ ℤ) (n : Fin w.length → ℕ) :
    mixedMonomial D d w (m, 2 • γ, n) ∈ Submodule.span ↥formalParameterHom.range
      (Set.range fun J : PBWIndex w ↦
        formalParameterHom (pbwScale D (0, J.2.1, J.2.2)) • evenMonomial D d w J) := by
  have hK : K D.a d (2 • γ) ∈ evenCartanLattice D.a d := Submodule.subset_span ⟨γ, rfl⟩
  rw [← span_scaled_evenCartanMonomial (n := D.d) h.coe_scaling fun i ↦ (D.d_pos i).ne'] at hK
  rw [mixedMonomial]
  generalize K D.a d (2 • γ) = y at hK ⊢
  induction hK using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨κ, rfl⟩ := hy
    refine Submodule.subset_span ⟨(m, κ, n), ?_⟩
    simp only [pbwScale_zero_mid, evenMonomial, map_mul, map_prod, mul_smul_comm, smul_mul_assoc,
      smul_smul]
    rw [mul_comm]
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add, add_mul]; exact add_mem ha hb
  | smul r a _ ha =>
    rw [Subring.smul_def, mul_smul_comm (r : PowerSeries ℂ) _ a, smul_mul_assoc, ← Subring.smul_def]
    exact Submodule.smul_mem _ r ha

/-- The scaled even monomials are combinations of the monomials with even `γ`. -/
theorem IsStandardData.scaled_evenMonomial_mem_span (h : IsStandardData D d w) (J : PBWIndex w) :
    formalParameterHom (pbwScale D (0, J.2.1, J.2.2)) • evenMonomial D d w J ∈
      Submodule.span ↥formalParameterHom.range
        (Set.range fun L : {L : MixedIndex w // ∃ γ, L.2.1 = 2 • γ} ↦ mixedMonomial D d w L) := by
  have hQ : (∏ i, formalParameterHom (qPochhammer (T (2 * D.d i : ℤ)) (J.2.1 i))) •
      evenCartanMonomial D.a d (Matrix.diagonal fun i ↦ (d i : ℂ)) J.2.1 ∈
        evenCartanLattice D.a d := by
    rw [← span_scaled_evenCartanMonomial (n := D.d) h.coe_scaling fun i ↦ (D.d_pos i).ne']
    exact Submodule.subset_span ⟨J.2.1, rfl⟩
  have e : formalParameterHom (pbwScale D (0, J.2.1, J.2.2)) • evenMonomial D d w J =
      pbwMonomial D d w J.1 0 0 *
        ((∏ i, formalParameterHom (qPochhammer (T (2 * D.d i : ℤ)) (J.2.1 i))) •
          evenCartanMonomial D.a d (Matrix.diagonal fun i ↦ (d i : ℂ)) J.2.1) *
        formalParameterHom (halfScale D J.2.2) • pbwMonomial D d w 0 0 J.2.2 := by
    simp only [pbwScale_zero_mid, evenMonomial, map_mul, map_prod, mul_smul_comm, smul_mul_assoc,
      smul_smul]
    rw [mul_comm]
  rw [e]
  generalize (∏ i, formalParameterHom (qPochhammer (T (2 * D.d i : ℤ)) (J.2.1 i))) •
    evenCartanMonomial D.a d (Matrix.diagonal fun i ↦ (d i : ℂ)) J.2.1 = y at hQ ⊢
  induction hQ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨γ, rfl⟩ := hy
    exact Submodule.subset_span ⟨⟨(J.1, 2 • γ, J.2.2), γ, rfl⟩, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add, add_mul]; exact add_mem ha hb
  | smul r a _ ha =>
    rw [Subring.smul_def, mul_smul_comm (r : PowerSeries ℂ) _ a, smul_mul_assoc, ← Subring.smul_def]
    exact Submodule.smul_mem _ r ha

/-- The scaled even monomials lie in the mixed lattice. -/
theorem IsStandardData.scaled_evenMonomial_mem_mixedLattice (h : IsStandardData D d w)
    (J : PBWIndex w) :
    formalParameterHom (pbwScale D (0, J.2.1, J.2.2)) • evenMonomial D d w J ∈
      mixedLattice D d w :=
  Submodule.span_mono (by rintro _ ⟨L, rfl⟩; exact ⟨L.1, rfl⟩) (h.scaled_evenMonomial_mem_span J)

omit [Fintype I] [DecidableEq I] in
/-- A tensor of scaled elements is the scaled tensor. -/
theorem legTensor_rootLeg_smul {a : I → I → ℤ} {n : ℕ} (c : Fin n → ℤ[T;T⁻¹])
    (x : Fin n → FormalQuantumGroup a d) :
    (legTensor a d n fun i ↦ rootLeg a d 0 (formalParameterHom (c i) • x i)) =
      parameterHom (∏ i, c i) • legTensor a d n fun i ↦ rootLeg a d 0 (x i) := by
  rw [map_prod, ← MultilinearMap.map_smul_univ]
  simp only [rootLeg_smul]
  rfl

/-- The powers of the mixed lattice meet the lattices of the tensors of even monomials in the
lattices of these tensors scaled by `(q; q)_κ (q; q)_n` in each leg. -/
theorem IsStandardData.mem_mixedPower_inf_iff (h : IsStandardData D d w) {n : ℕ}
    {x : RootPower D.a d n} :
    (x ∈ mixedPower D d w n ∧ x ∈ parameterSpan fun J : Fin n → PBWIndex w ↦
        legTensor D.a d n fun i ↦ rootLeg D.a d 0 (evenMonomial D d w (J i))) ↔
      x ∈ parameterSpan fun J : Fin n → PBWIndex w ↦
        parameterHom (∏ i, pbwScale D (0, (J i).2.1, (J i).2.2)) •
          legTensor D.a d n fun i ↦ rootLeg D.a d 0 (evenMonomial D d w (J i)) := by
  classical
  set M := fun J : Fin n → MixedIndex w ↦
    legTensor D.a d n fun i ↦ rootLeg D.a d 0 (mixedMonomial D d w (J i))
  set E := fun J : Fin n → PBWIndex w ↦
    legTensor D.a d n fun i ↦ rootLeg D.a d 0 (evenMonomial D d w (J i))
  set SE := fun J : Fin n → PBWIndex w ↦
    parameterHom (∏ i, pbwScale D (0, (J i).2.1, (J i).2.2)) • E J
  have hSE : ∀ J, SE J ∈ mixedPower D d w n := fun J ↦ by
    simp only [SE, E, ← legTensor_rootLeg_smul]
    exact legTensor_mem_mixedPower fun i ↦ h.scaled_evenMonomial_mem_mixedLattice (J i)
  refine ⟨fun ⟨hM, hE⟩ ↦ ?_, fun hx ↦ ⟨Submodule.span_le.2 (Set.range_subset_iff.2 hSE) hx,
    Submodule.span_le.2 (Set.range_subset_iff.2 fun J ↦ ?_) hx⟩⟩
  swap
  · exact Submodule.smul_mem _ (⟨_, _, rfl⟩ : ↥parameterHom.range) (Submodule.subset_span ⟨J, rfl⟩)
  have hSEeven : ∀ J : Fin n → MixedIndex w, (∀ i, ∃ γ, (J i).2.1 = 2 • γ) →
      M J ∈ parameterSpan SE := fun J hJ ↦ by
    choose γ hγ using hJ
    have := multilinearMap_mem_span (legTensor D.a d n) parameterHom.range
      (fun _ L ↦ rootLeg D.a d 0
        (formalParameterHom (pbwScale D (0, L.2.1, L.2.2)) • evenMonomial D d w L))
      fun i ↦ rootLeg_mem_parameterSpan (h.mixedMonomial_even_mem (J i).1 (γ i) (J i).2.2)
    simp only [← hγ, legTensor_rootLeg_smul] at this
    exact this
  -- a non-zero multiple of `x` is a combination of the tensors with even `γ`
  let even : Set (Fin n → MixedIndex w) := {J | ∀ i, ∃ γ, (J i).2.1 = 2 • γ}
  let V := Submodule.span (PowerSeries ℂ) (M '' even)
  have hV : ∀ J, parameterHom (∏ i, pbwScale D (0, (J i).2.1, (J i).2.2)) • E J ∈ V := by
    intro J
    change SE J ∈ V
    simp only [SE, E, ← legTensor_rootLeg_smul]
    have : IsScalarTower ↥parameterHom.range (PowerSeries ℂ) (RootPower D.a d n) :=
      ⟨fun r s x ↦ mul_smul (r : PowerSeries ℂ) s x⟩
    refine Submodule.span_le_restrictScalars ↥parameterHom.range (PowerSeries ℂ) _
      (Submodule.span_mono ?_ (multilinearMap_mem_span (legTensor D.a d n) parameterHom.range
        (fun _ L ↦ rootLeg D.a d 0 (mixedMonomial D d w (L : {L : MixedIndex w // _}).1))
        fun i ↦ rootLeg_mem_parameterSpan (h.scaled_evenMonomial_mem_span (J i))))
    rintro _ ⟨L, rfl⟩
    exact ⟨fun i ↦ (L i).1, fun i ↦ (L i).2, rfl⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hM
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hE
  set P : ℤ[T;T⁻¹] := ∏ L ∈ a.support, ∏ i, pbwScale D (0, (L i).2.1, (L i).2.2)
  have hP : parameterHom P ≠ 0 := (map_ne_zero_iff _ parameterHom_injective).2
    (Finset.prod_ne_zero_iff.2 fun L _ ↦ Finset.prod_ne_zero_iff.2 fun i _ ↦ pbwScale_ne_zero D _)
  have hPx : parameterHom P • x ∈ V := by
    rw [← ha, Finsupp.smul_sum]
    refine Submodule.sum_mem _ fun L hL ↦ ?_
    obtain ⟨b, hb⟩ := Finset.dvd_prod_of_mem
      (fun L : Fin n → PBWIndex w ↦ ∏ i, pbwScale D (0, (L i).2.1, (L i).2.2)) hL
    dsimp only
    have e : parameterHom P • ((a L : PowerSeries ℂ) • E L) =
        (parameterHom b * (a L : PowerSeries ℂ)) •
        (parameterHom (∏ i, pbwScale D (0, (L i).2.1, (L i).2.2)) • E L) := by
      rw [smul_smul, smul_smul, show P = _ from hb, map_mul]
      ring_nf
    rw [Subring.smul_def]
    exact e ▸ V.smul_mem _ (hV L)
  obtain ⟨l, hl, hlx⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 hPx
  let cv := c.mapRange (Subtype.val : ↥parameterHom.range → PowerSeries ℂ) rfl
  have hcv : Finsupp.linearCombination (PowerSeries ℂ) M cv = x := by
    rw [← hc, Finsupp.linearCombination_apply]
    exact Finsupp.sum_mapRange_index fun J ↦ zero_smul (PowerSeries ℂ) (M J)
  have heq : l = parameterHom P • cv :=
    h.linearIndependent_mixedMonomial n (hlx.trans (by rw [map_smul, hcv]))
  rw [← hc]
  refine Submodule.sum_mem _ fun J hJ ↦ Submodule.smul_mem _ _ (hSEeven J ?_)
  refine hl (Finsupp.mem_support_iff.2 ?_)
  rw [heq, Finsupp.smul_apply, smul_eq_mul]
  exact mul_ne_zero hP fun h0 ↦ Finsupp.mem_support_iff.1 hJ (Subtype.ext (by simpa [cv] using h0))

/-- The coordinates of an element of a power of the mixed lattice in the even monomials are
divisible by `(q; q)_κ (q; q)_n`. -/
theorem IsStandardData.prod_pbwScale_dvd_of_mem_mixedPower (h : IsStandardData D d w) {n : ℕ}
    {a : (Fin n → PBWIndex w) →₀ ℤ[T;T⁻¹]}
    (ha : (a.sum fun J r ↦ parameterHom r •
      legTensor D.a d n fun i ↦ rootLeg D.a d 0 (evenMonomial D d w (J i))) ∈ mixedPower D d w n)
    (J : Fin n → PBWIndex w) : (∏ i, pbwScale D (0, (J i).2.1, (J i).2.2)) ∣ a J := by
  classical
  set E := fun J : Fin n → PBWIndex w ↦
    legTensor D.a d n fun i ↦ rootLeg D.a d 0 (evenMonomial D d w (J i))
  set s := fun J : Fin n → PBWIndex w ↦ ∏ i, pbwScale D (0, (J i).2.1, (J i).2.2)
  have hind : LinearIndependent (PowerSeries ℂ) E := by
    simpa [E, legTensor_rootLeg] using linearIndependent_prod_evenMonomial h (n := n)
      (fun _ _ ↦ 1) fun _ _ ↦ map_one _
  obtain ⟨b, hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (h.mem_mixedPower_inf_iff.1
    ⟨ha, Submodule.sum_mem _ fun J _ ↦
      Submodule.smul_mem _ (⟨_, _, rfl⟩ : ↥parameterHom.range) (Submodule.subset_span ⟨J, rfl⟩)⟩)
  let A := a.mapRange parameterHom (map_zero _)
  let B := Finsupp.onFinset b.support (fun J ↦ (b J : PowerSeries ℂ) * parameterHom (s J))
    fun J hJ ↦ Finsupp.mem_support_iff.2 fun h0 ↦ hJ (by simp [h0])
  have hAB : Finsupp.linearCombination (PowerSeries ℂ) E B =
      Finsupp.linearCombination (PowerSeries ℂ) E A := by
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    refine Eq.trans ?_ (hb.trans
      (Finsupp.sum_mapRange_index (g := a) (hf := map_zero parameterHom)
        (h := fun J (r : PowerSeries ℂ) ↦ r • E J) fun J ↦
        zero_smul (PowerSeries ℂ) (E J)).symm)
    rw [Finsupp.sum_of_support_subset B Finsupp.support_onFinset_subset _ (by simp)]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    simp [B, mul_smul, Subring.smul_def, E, s]
  obtain ⟨r, hr⟩ := (b J).2
  refine ⟨r, parameterHom_injective ?_⟩
  rw [map_mul, hr, mul_comm]
  simpa [A, B, s] using (DFunLike.congr_fun (hind hAB) J).symm

/-- The coordinates of an element of the mixed lattice in one leg in the even monomials are
divisible by `(q; q)_κ (q; q)_n`. -/
theorem IsStandardData.pbwScale_dvd_of_mem_mixedPower (h : IsStandardData D d w)
    {a : PBWIndex w →₀ ℤ[T;T⁻¹]}
    (ha : (a.sum fun J r ↦ parameterHom r • rootLeg D.a d (0 : Fin 1) (evenMonomial D d w J)) ∈
      mixedPower D d w 1)
    (J : PBWIndex w) : pbwScale D (0, J.2.1, J.2.2) ∣ a J := by
  classical
  let e : PBWIndex w ≃ (Fin 1 → PBWIndex w) := (Equiv.funUnique (Fin 1) (PBWIndex w)).symm
  have := h.prod_pbwScale_dvd_of_mem_mixedPower (a := a.equivMapDomain e) (n := 1) (by
    rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.sum_mapDomain_index (by simp)
      (by intro J r r'; simp [add_smul])]
    simpa [e, legTensor_rootLeg, List.ofFn_succ] using ha) (e J)
  simpa [e, Finsupp.equivMapDomain_apply] using this

end Canon.FormalQuantumGroup

end
