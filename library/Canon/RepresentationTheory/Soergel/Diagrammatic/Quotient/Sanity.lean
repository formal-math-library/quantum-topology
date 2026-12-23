import Canon.RepresentationTheory.Soergel.Diagrammatic.Quotient
import Canon.Lemmas.ComplementaryLemmas.PresentedHecke.GraphSpan

open Module CategoryTheory MonoidalCategory MvPolynomial CoxeterMatrix.Realization

section Ring

/-- Evaluation `R₁ → A` at a point of the hyperplane `x_0 + ⋯ + x_n = 0`. -/
private noncomputable def evalR₁ {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {n : ℕ}
    (v : Fin (n + 1) → A) (hv : ∑ i, v i = 0) : GeometricQuotient k n →ₐ[k] A :=
  Ideal.Quotient.liftₐ _ (aeval v) fun a ha ↦ by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, esymm_one, map_sum]
    simp [hv]

private theorem evalR₁_mk {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] {n : ℕ}
    (v : Fin (n + 1) → A) (hv : ∑ i, v i = 0) (p : MvPolynomial (Fin (n + 1)) k) :
    evalR₁ v hv (Ideal.Quotient.mk _ p) = aeval v p := by
  simp only [evalR₁, Ideal.Quotient.liftₐ_apply]
  exact Ideal.Quotient.lift_mk _ _ _

/-- Two algebra maps agreeing on `S` agree on `Algebra.adjoin k S`. -/
private theorem not_mem_adjoin_of_ne {k R A : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [CommRing A] [Algebra k A] {S : Set R} {y : R} (φ ψ : R →ₐ[k] A)
    (hS : ∀ s ∈ S, φ s = ψ s) (hy : φ y ≠ ψ y) : y ∉ Algebra.adjoin k S :=
  fun hmem ↦ hy (Algebra.adjoin_le (S := AlgHom.equalizer φ ψ) hS hmem)

/-- `R(X)` depends on `X`: over `ℚ`, in `R₁ = ℚ[x_0, x_1, x_2]/(e₁)`, the double dot `x_1 - x_2` of
colour `1` is not in `R({0}) = ℚ[x_0 - x_1]`. -/
theorem doubleDot_one_not_mem_doubleDotSubalgebra_zero :
    doubleDot ℚ 2 1 ∉ doubleDotSubalgebra ℚ 2 {0} := by
  refine not_mem_adjoin_of_ne (evalR₁ (A := ℚ) ![0, 0, 0] (by norm_num [Fin.sum_univ_succ]))
    (evalR₁ (A := ℚ) ![1, 1, -2] (by norm_num [Fin.sum_univ_succ])) ?_ ?_
  · rintro _ ⟨i, hi, rfl⟩
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hi
    subst hi
    simp [doubleDot, evalR₁_mk]
  · simp [doubleDot, evalR₁_mk]
    norm_num

/-- Over `ℚ` the double dot `x_0 - x_1` generates `R₁ = ℚ[x_0, x_1]/(e₁)`: `R({0}) = R₁` (`2` is
invertible, `x_0 = (x_0 - x_1)/2` modulo `e₁`). -/
theorem doubleDotSubalgebra_univ_eq_top : doubleDotSubalgebra ℚ 1 Finset.univ = ⊤ := by
  set S := doubleDotSubalgebra ℚ 1 Finset.univ
  have hdd : doubleDot ℚ 1 0 ∈ S := Algebra.subset_adjoin ⟨0, by simp, rfl⟩
  have he : Ideal.Quotient.mk (Ideal.span {esymm (Fin 2) ℚ 1}) (X 0) +
      Ideal.Quotient.mk (Ideal.span {esymm (Fin 2) ℚ 1}) (X 1) = 0 := by
    rw [← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp [esymm_one]))
  have hc : algebraMap ℚ (GeometricQuotient ℚ 1) (1 / 2) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ (GeometricQuotient ℚ 1)) 2, ← map_mul]
    norm_num
  have h0 : Ideal.Quotient.mk (Ideal.span {esymm (Fin 2) ℚ 1}) (X 0) ∈ S := by
    have : Ideal.Quotient.mk (Ideal.span {esymm (Fin 2) ℚ 1}) (X 0) =
        algebraMap ℚ (GeometricQuotient ℚ 1) (1 / 2) * doubleDot ℚ 1 0 := by
      simp only [doubleDot, map_sub, Fin.castSucc_zero, Fin.succ_zero_eq_one]
      linear_combination (algebraMap ℚ (GeometricQuotient ℚ 1) (1 / 2)) * he -
        Ideal.Quotient.mk (Ideal.span {esymm (Fin 2) ℚ 1}) (X 0) * hc
    rw [this]
    exact S.mul_mem (S.algebraMap_mem _) hdd
  have h1 : Ideal.Quotient.mk (Ideal.span {esymm (Fin 2) ℚ 1}) (X 1) ∈ S := by
    rw [eq_neg_of_add_eq_zero_right he]
    exact S.neg_mem h0
  rw [eq_top_iff]
  rintro y -
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction p using MvPolynomial.induction_on with
  | C a => exact S.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine S.mul_mem hp ?_
    fin_cases i
    exacts [h0, h1]

/-- Over `ℤ` the double dot does not generate `R₁`: `x_0 ∉ R({0}) = ℤ[x_0 - x_1]` in
`ℤ[x_0, x_1]/(x_0 + x_1)` (evaluate at `(1, 1)` and `(0, 0)` in `𝔽_2`). So `R(X)` is not `R₁` for
`X` all colours unless `n + 1` is invertible. -/
theorem doubleDotSubalgebra_univ_ne_top_int : doubleDotSubalgebra ℤ 1 Finset.univ ≠ ⊤ := by
  intro htop
  have hx : Ideal.Quotient.mk (Ideal.span {esymm (Fin 2) ℤ 1}) (X 0) ∈
      doubleDotSubalgebra ℤ 1 Finset.univ := htop ▸ Algebra.mem_top
  refine not_mem_adjoin_of_ne (evalR₁ (A := ZMod 2) ![1, 1] (by rw [Fin.sum_univ_two]; decide))
    (evalR₁ (A := ZMod 2) ![0, 0] (by rw [Fin.sum_univ_two]; decide)) ?_ ?_ hx
  · rintro _ ⟨i, -, rfl⟩
    fin_cases i
    simp [doubleDot, evalR₁_mk]
  · simp [evalR₁_mk]

end Ring

section SimplyLaced

variable {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]

private theorem preReflection_mul_self_aux {x : h} {f : Dual k h} (hf : f x = 2) :
    preReflection x f * preReflection x f = 1 :=
  LinearMap.ext fun v ↦ involutive_preReflection hf v

/-- Orthogonal reflections commute: `(s t)² = 1`. -/
private theorem preReflection_mul_pow_two {x y : h} {f g : Dual k h} (hf : f x = 2)
    (hg : g y = 2) (hfy : f y = 0) (hgx : g x = 0) :
    (preReflection x f * preReflection y g) ^ 2 = 1 := by
  ext v
  simp only [pow_two, Module.End.mul_apply, preReflection_apply, map_sub, map_smul,
    hf, hg, hfy, hgx, Module.End.one_apply]
  module

/-- Reflections with pairings `-1, -1` satisfy `(s t)³ = 1`. -/
private theorem preReflection_mul_pow_three {x y : h} {f g : Dual k h} (hf : f x = 2)
    (hg : g y = 2) (hfy : f y = -1) (hgx : g x = -1) :
    (preReflection x f * preReflection y g) ^ 3 = 1 := by
  ext v
  simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, preReflection_apply, map_sub,
    map_smul, hf, hg, hfy, hgx, Module.End.one_apply]
  module

private theorem A_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    CoxeterMatrix.A n i j = 3 ∨ CoxeterMatrix.A n i j = 2 := by
  change (if i = j then 1 else _) = 3 ∨ (if i = j then 1 else _) = 2
  rw [if_neg hij]
  split_ifs <;> simp

private theorem A_restrict_of_ne {n : ℕ} {X : Set (Fin n)} {i j : X} (hij : i ≠ j) :
    (CoxeterMatrix.A n).restrict X i j = 3 ∨ (CoxeterMatrix.A n).restrict X i j = 2 :=
  A_of_ne (Subtype.val_injective.ne hij)

/-- The pairing `⟨e_i - e_{i+1}, x_j - x_{j+1}⟩` is the `A_n` Cartan entry. -/
private theorem typeA_pairing {n : ℕ} (i j : Fin n) :
    (LinearMap.proj (R := k) (φ := fun _ ↦ k) j.castSucc -
        LinearMap.proj (R := k) (φ := fun _ ↦ k) j.succ)
      (Pi.single i.castSucc 1 - Pi.single i.succ 1) =
      if i = j then 2 else if CoxeterMatrix.A n i j = 3 then -1 else 0 := by
  change _ = if i = j then 2 else
    if (if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2) = 3 then -1
      else 0
  simp only [LinearMap.sub_apply, LinearMap.coe_proj, Function.eval, Pi.sub_apply,
    Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> first | omega | norm_num

/-- A realization of a simply-laced Coxeter matrix from roots and coroots whose pairing is its
Cartan matrix (`2`, `-1`, `0` for `m = 1, 3, 2`). -/
private noncomputable def simplyLaced {ι : Type*} [DecidableEq ι] (M : CoxeterMatrix ι)
    (hM : ∀ i j, i ≠ j → M i j = 3 ∨ M i j = 2) [Module.Free k h] [Module.Finite k h]
    (a : ι → h) (α : ι → Dual k h)
    (hα : ∀ i j, α j (a i) = if i = j then 2 else if M i j = 3 then -1 else 0) :
    M.Realization k h where
  coroot := a
  root := α
  root_coroot i := by rw [hα, if_pos rfl]
  isLiftable i j := by
    by_cases hij : i = j
    · subst hij
      rw [M.diagonal, pow_one]
      exact preReflection_mul_self_aux (by rw [hα, if_pos rfl])
    · have hji : j ≠ i := Ne.symm hij
      rcases hM i j hij with h3 | h2
      · rw [h3]
        exact preReflection_mul_pow_three (by rw [hα, if_pos rfl]) (by rw [hα, if_pos rfl])
          (by rw [hα, if_neg hji, M.symmetric, if_pos h3])
          (by rw [hα, if_neg hij, if_pos h3])
      · rw [h2]
        exact preReflection_mul_pow_two (by rw [hα, if_pos rfl]) (by rw [hα, if_pos rfl])
          (by rw [hα, if_neg hji, M.symmetric, h2]; simp)
          (by rw [hα, if_neg hij, h2]; simp)
  twoColorQuantum_eq_zero i j hij _ := by
    rw [hα, hα, if_neg hij, if_neg (Ne.symm hij), M.symmetric j i]
    rcases hM i j hij with h3 | h2
    · rw [h3, if_pos rfl]
      simp [twoColorQuantum]
    · rw [h2]
      simp [twoColorQuantum]

end SimplyLaced

section Subgraph

open ComplementaryLemmas ComplementaryLemmas.GraphModel
open ComplementaryLemmas.GraphCategory (generators model)

/-- With at most one colour, the endomorphisms of the empty diagram are the polynomials. -/
private theorem box_bijective_of_subsingleton {B : Type*} [Subsingleton B] {M : CoxeterMatrix B}
    {k h : Type*} [CommRing k] [IsDomain k] [AddCommGroup h] [Module k h] [Module.Free k h]
    [Module.Finite k h] {P : M.Realization k h} {W : Type*} [Group W] (cs : CoxeterSystem M W)
    (hd : P.IsDemazureSurjective) : Function.Bijective (generators P cs).box := by
  cases isEmpty_or_nonempty B with
  | inl _ => exact box_bijective cs hd
  | inr hB =>
    obtain ⟨s⟩ := hB
    refine ⟨box_injective hd, fun φ => ?_⟩
    have h := SoergelCalculus.rooted_eq_top (D := model P cs hd) (isSpannedByGraphs cs hd) hd s []
    exact (h.ge (Submodule.mem_top (x := φ)))

variable {k : Type*} [CommRing k] [IsDomain k] {n : ℕ}
  {P : (CoxeterMatrix.A n).Realization k (Fin (n + 1) → k)}
  (hP : ∀ i, P.coroot i = Pi.single i.castSucc 1 - Pi.single i.succ 1 ∧
    P.root i = LinearMap.proj (R := k) (φ := fun _ ↦ k) i.castSucc -
      LinearMap.proj (R := k) (φ := fun _ ↦ k) i.succ)
  {X : Finset (Fin n)} {W : Type*} [Group W]
  (cs : CoxeterSystem ((CoxeterMatrix.A n).restrict X) W)
include hP

omit [IsDomain k] in
/-- `DC_1`'s realization restricted to `X` is Demazure surjective. -/
private theorem isDemazureSurjective_restrict : (P.restrict X).IsDemazureSurjective := by
  refine fun i ↦ ⟨fun c ↦ ⟨Pi.single i.1.castSucc c, ?_⟩,
    fun c ↦ ⟨c • LinearMap.proj (R := k) (φ := fun _ ↦ k) i.1.castSucc, ?_⟩⟩
  · change P.root i.1 _ = c
    simp [(hP i.1).2, (Fin.castSucc_lt_succ (i := i.1)).ne']
  · change (c • LinearMap.proj (R := k) (φ := fun _ ↦ k) i.1.castSucc) (P.coroot i.1) = c
    simp [(hP i.1).1, (Fin.castSucc_lt_succ (i := i.1)).ne]

/-- In `DC_1[X]` the barbell of a colour `i ∈ X` is the box `x_i - x_{i+1}` (the root of `DC_1`,
not its negative nor another colour's). -/
theorem EliasKhovanovSubgraphCategory.barbell_eq (i : ↥(X : Set (Fin n))) :
    (generators (P.restrict X) cs).startDot i ≫ (generators (P.restrict X) cs).endDot i =
      ((generators (P.restrict X) cs).box (SymmetricAlgebra.ι k _
        (LinearMap.proj (R := k) (φ := fun _ ↦ k) i.1.castSucc -
          LinearMap.proj (R := k) (φ := fun _ ↦ k) i.1.succ)) :
        𝟙_ (EliasKhovanovSubgraphCategory P hP X cs) ⟶ 𝟙_ _) := by
  rw [← (hP i.1).2]
  exact GraphModel.barbell_eq i

/-- Forcing `x_i` through an `i`-line in `DC_1[X]`: `x_i · id_i = id_i · x_{i+1} +`
`(broken line)`, i.e. `s_i(x_i) = x_{i+1}` and `∂_i(x_i) = 1`. -/
theorem EliasKhovanovSubgraphCategory.forcing_X (i : ↥(X : Set (Fin n))) :
    (λ_ _).inv ≫ ((generators (P.restrict X) cs).box (SymmetricAlgebra.ι k _
        (LinearMap.proj (R := k) (φ := fun _ ↦ k) i.1.castSucc)) :
          𝟙_ (EliasKhovanovSubgraphCategory P hP X cs) ⟶ 𝟙_ _) ▷
        (generators (P.restrict X) cs).obj i ≫ (λ_ _).hom =
      (ρ_ _).inv ≫ (generators (P.restrict X) cs).obj i ◁ ((generators (P.restrict X) cs).box
          (SymmetricAlgebra.ι k _ (LinearMap.proj (R := k) (φ := fun _ ↦ k) i.1.succ)) :
            𝟙_ (EliasKhovanovSubgraphCategory P hP X cs) ⟶ 𝟙_ _) ≫ (ρ_ _).hom +
        (generators (P.restrict X) cs).endDot i ≫ (generators (P.restrict X) cs).startDot i := by
  have hs : (P.restrict X).polyAction cs (cs.simple i)
      (SymmetricAlgebra.ι k _ (LinearMap.proj (R := k) (φ := fun _ ↦ k) i.1.castSucc)) =
      SymmetricAlgebra.ι k _ (LinearMap.proj (R := k) (φ := fun _ ↦ k) i.1.succ) := by
    simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
      CoxeterSystem.inv_simple, representation_simple]
    congr 1
    ext v
    simp [restrict, LinearMap.dualMap_apply, preReflection_apply, (hP i.1).1, (hP i.1).2,
      (Fin.castSucc_lt_succ (i := i.1)).ne]
  have hf := forcing_eq (cs := cs) (isDemazureSurjective_restrict hP) i (SymmetricAlgebra.ι k _
    (LinearMap.proj (R := k) (φ := fun _ ↦ k) i.1.castSucc)) 1 (by
      rw [hs, mul_one, ← map_sub]
      congr 1
      exact (hP i.1).2)
  rw [hs, map_one, End.one_def, Category.id_comp] at hf
  exact hf

/-- With at most one colour, the endomorphisms of the empty diagram in `DC_1[X]` are the polynomials
of `R = k[x_0, …, x_n]`. -/
theorem EliasKhovanovSubgraphCategory.bijective_box (hX : X.card ≤ 1) :
    Function.Bijective ((generators (P.restrict X) cs).box :
      SymmetricAlgebra k (Dual k (Fin (n + 1) → k)) →
        (𝟙_ (EliasKhovanovSubgraphCategory P hP X cs) ⟶ 𝟙_ _)) :=
  have : Subsingleton ↥(X : Set (Fin n)) :=
    ⟨fun i j => Subtype.ext (Finset.card_le_one.1 hX _ i.2 _ j.2)⟩
  box_bijective_of_subsingleton cs (isDemazureSurjective_restrict hP)

omit [IsDomain k] in
/-- With no colours, `X = ∅`, the only object of `DC_1[∅]` is the empty sequence. -/
theorem EliasKhovanovSubgraphCategory.eq_nil_of_empty
    (cs₀ : CoxeterSystem ((CoxeterMatrix.A n).restrict (∅ : Finset (Fin n))) W)
    (Y : EliasKhovanovSubgraphCategory P hP ∅ cs₀) : Y = ⟨[]⟩ := by
  obtain ⟨x⟩ := Y
  cases x with
  | nil => rfl
  | cons s _ => exact absurd s.2 (by simp)

end Subgraph

section SubgraphRealization

/-- `DC_1`'s realization of `A_n` on `𝔥 = k^{n+1}`: `α_i^∨ = e_i - e_{i+1}`,
`α_i = x_i - x_{i+1}`. -/
noncomputable def eliasKhovanovRealization (k : Type*) [CommRing k] (n : ℕ) :
    (CoxeterMatrix.A n).Realization k (Fin (n + 1) → k) :=
  simplyLaced _ (fun _ _ ↦ A_of_ne) (fun i ↦ Pi.single i.castSucc 1 - Pi.single i.succ 1)
    (fun i ↦ LinearMap.proj (R := k) (φ := fun _ ↦ k) i.castSucc -
      LinearMap.proj (R := k) (φ := fun _ ↦ k) i.succ) fun i j ↦ typeA_pairing i j

/-- `DC_1[X]`'s realization is constructible: `DC_1`'s pinned realization exists for every `k`
and `n`, and its restriction to `X` keeps the coroots `e_i - e_{i+1}` and roots `x_i - x_{i+1}`
of the colours `i ∈ X`. -/
theorem exists_pinned_realization_restrict (k : Type*) [CommRing k] {n : ℕ}
    (X : Finset (Fin n)) : ∃ P : (CoxeterMatrix.A n).Realization k (Fin (n + 1) → k),
      (∀ i, P.coroot i = Pi.single i.castSucc 1 - Pi.single i.succ 1 ∧
        P.root i = LinearMap.proj (R := k) (φ := fun _ ↦ k) i.castSucc -
          LinearMap.proj (R := k) (φ := fun _ ↦ k) i.succ) ∧
      ∀ i : ↥(X : Set (Fin n)),
        (P.restrict X).coroot i = Pi.single i.1.castSucc 1 - Pi.single i.1.succ 1 ∧
        (P.restrict X).root i = LinearMap.proj (R := k) (φ := fun _ ↦ k) i.1.castSucc -
          LinearMap.proj (R := k) (φ := fun _ ↦ k) i.1.succ :=
  ⟨eliasKhovanovRealization k n, fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩⟩

variable {k : Type*} [CommRing k] {n : ℕ} {P : (CoxeterMatrix.A n).Realization k (Fin (n + 1) → k)}
  (hP : ∀ i, P.coroot i = Pi.single i.castSucc 1 - Pi.single i.succ 1 ∧
    P.root i = LinearMap.proj (R := k) (φ := fun _ ↦ k) i.castSucc -
      LinearMap.proj (R := k) (φ := fun _ ↦ k) i.succ)
  {X : Finset (Fin n)} {W : Type*} [Group W]
  (cs : CoxeterSystem ((CoxeterMatrix.A n).restrict X) W)
include hP

/-- For `DC_1`'s realization restricted to `X`, the simple reflection `s_i` (`i ∈ X`) sends `x_i`
to `x_{i+1}` on `R = k[x_0, …, x_n]`. -/
theorem restrict_polyAction_simple_proj_castSucc (i : ↥(X : Set (Fin n))) :
    (P.restrict X).polyAction cs (cs.simple i)
        (SymmetricAlgebra.ι k _ (LinearMap.proj (R := k) (φ := fun _ ↦ k) i.1.castSucc)) =
      SymmetricAlgebra.ι k _ (LinearMap.proj (R := k) (φ := fun _ ↦ k) i.1.succ) := by
  simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    CoxeterSystem.inv_simple, representation_simple]
  congr 1
  ext v
  simp [restrict, LinearMap.dualMap_apply, preReflection_apply, (hP i.1).1, (hP i.1).2,
    (Fin.castSucc_lt_succ (i := i.1)).ne]

/-- For `DC_1`'s realization restricted to `X`, the simple reflection `s_i` fixes the root
`x_j - x_{j+1}` of a distant colour `j ∈ X` (`m_ij = 2`). -/
theorem restrict_polyAction_simple_root_of_distant (i j : ↥(X : Set (Fin n)))
    (hij : (CoxeterMatrix.A n).restrict X i j = 2) :
    (P.restrict X).polyAction cs (cs.simple i) (SymmetricAlgebra.ι k _ (P.root j)) =
      SymmetricAlgebra.ι k _ (P.root j) := by
  have hne : (i : Fin n) ≠ j := by
    intro h
    rw [Subtype.ext h] at hij
    simp at hij
  have hij' : CoxeterMatrix.A n i j = 2 := hij
  have hpair : P.root j (P.coroot i) = 0 := by
    rw [(hP j).2, (hP i).1, typeA_pairing, if_neg hne, hij']
    norm_num
  simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    CoxeterSystem.inv_simple, representation_simple]
  congr 1
  ext v
  simp [restrict, LinearMap.dualMap_apply, preReflection_apply, hpair]

end SubgraphRealization

section DoubleDot

variable {k : Type*} [CommRing k] {n : ℕ}

private theorem doubleDotMap_ι_proj (X : Finset (Fin n)) (i : ↥(X : Set (Fin n))) :
    doubleDotMap k n X (SymmetricAlgebra.ι k _ (LinearMap.proj (R := k) (φ := fun _ ↦ k) i)) =
      doubleDot k n i := by
  simp [doubleDotMap, Fintype.linearCombination_apply, Pi.single_apply]

/-- The polynomials of `DC_1(X)` are `R(X)`: the range of `doubleDotMap` is the subalgebra of `R₁`
generated by the double dots coloured in `X`. -/
theorem range_doubleDotMap (X : Finset (Fin n)) :
    (doubleDotMap k n X).range = doubleDotSubalgebra k n X := by
  apply le_antisymm
  · intro y hy
    obtain ⟨f, rfl⟩ := (AlgHom.mem_range _).1 hy
    clear hy
    induction f using SymmetricAlgebra.induction with
    | algebraMap r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
    | ι φ =>
      simp only [doubleDotMap, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
        Fintype.linearCombination_apply]
      exact Subalgebra.sum_mem _ fun j _ ↦
        Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_image_of_mem _ j.2)) _
    | mul a b ha hb => rw [map_mul]; exact Subalgebra.mul_mem _ ha hb
    | add a b ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨_, doubleDotMap_ι_proj X ⟨i, hi⟩⟩

/-- With no colours, the polynomials of `DC_1(∅)` read in `R₁` are the scalars: the range of
`doubleDotMap k n ∅` is `⊥ = k`. -/
theorem range_doubleDotMap_empty : (doubleDotMap k n ∅).range = ⊥ := by
  rw [range_doubleDotMap]
  simp [doubleDotSubalgebra]

variable {X : Finset (Fin n)}
  {Q : ((CoxeterMatrix.A n).restrict X).Realization k (↥(X : Set (Fin n)) → k)}

/-- In `DC_1(X)` the barbell polynomial `α_i` of colour `i` is read in `R₁` as the double dot
`x_i - x_{i+1}`. -/
theorem IsDoubleDotRealization.doubleDotMap_root (hQ : Q.IsDoubleDotRealization)
    (i : ↥(X : Set (Fin n))) :
    doubleDotMap k n X (SymmetricAlgebra.ι k _ (Q.root i)) = doubleDot k n i := by
  rw [(hQ i i).1, doubleDotMap_ι_proj]

/-- For a double-dot realization, the simple reflection `s_i` sends the double dot `α_j` of an
adjacent colour `j` to `α_i + α_j` (the Cartan entry `⟨α_i^∨, α_j⟩ = -1`). -/
theorem IsDoubleDotRealization.polyAction_simple_root_of_adjacent
    (hQ : Q.IsDoubleDotRealization) {W : Type*} [Group W]
    (cs : CoxeterSystem ((CoxeterMatrix.A n).restrict X) W) (i j : ↥(X : Set (Fin n)))
    (hij : (CoxeterMatrix.A n).restrict X i j = 3) :
    Q.polyAction cs (cs.simple i) (SymmetricAlgebra.ι k _ (Q.root j)) =
      SymmetricAlgebra.ι k _ (Q.root i) + SymmetricAlgebra.ι k _ (Q.root j) := by
  have hne : i ≠ j := by
    rintro rfl
    simp at hij
  rw [← map_add]
  simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    CoxeterSystem.inv_simple, representation_simple]
  congr 1
  ext v
  simp [LinearMap.dualMap_apply, preReflection_apply, (hQ i j).1, (hQ j j).1, (hQ i j).2,
    hne, hij]
  ring

open ComplementaryLemmas ComplementaryLemmas.GraphModel
open ComplementaryLemmas.GraphCategory (generators)

variable [IsDomain k] {W : Type*} [Group W]
  (cs : CoxeterSystem ((CoxeterMatrix.A n).restrict X) W) (hQ : Q.IsDoubleDotRealization)
  (h2 : IsUnit (2 : k))
include hQ h2

omit [IsDomain k] in
/-- If `2` is invertible, a double-dot realization is Demazure surjective. -/
private theorem isDemazureSurjective_of_isUnit_two : Q.IsDemazureSurjective := by
  obtain ⟨t, ht⟩ := h2.exists_left_inv
  refine fun i ↦ ⟨fun c ↦ ⟨Pi.single i c, ?_⟩,
    fun c ↦ ⟨(c * t) • LinearMap.proj (R := k) (φ := fun _ ↦ k) i, ?_⟩⟩
  · simp [(hQ i i).1]
  · change (c * t) * Q.coroot i i = c
    rw [(hQ i i).2, if_pos rfl, mul_assoc, ht, mul_one]

/-- Forcing the double dot `α_j` through the line of an adjacent colour `i` in `DC_1(X)`:
`α_j · id_i = id_i · (α_i + α_j) - (broken line)`, i.e. `s_i(α_j) = α_i + α_j` and
`∂_i(α_j) = -1` (the Cartan entry `⟨α_i^∨, α_j⟩ = -1`). -/
theorem EliasKhovanovDoubleDotCategory.forcing_adjacent
    (hinj : Function.Injective (doubleDotMap k n X)) (i j : ↥(X : Set (Fin n)))
    (hij : (CoxeterMatrix.A n).restrict X i j = 3) :
    (λ_ _).inv ≫ ((generators Q cs).box (SymmetricAlgebra.ι k _ (Q.root j)) :
        𝟙_ (EliasKhovanovDoubleDotCategory Q hQ hinj cs) ⟶ 𝟙_ _) ▷
        (generators Q cs).obj i ≫ (λ_ _).hom =
      (ρ_ _).inv ≫ (generators Q cs).obj i ◁ ((generators Q cs).box
          (SymmetricAlgebra.ι k _ (Q.root i) + SymmetricAlgebra.ι k _ (Q.root j)) :
            𝟙_ (EliasKhovanovDoubleDotCategory Q hQ hinj cs) ⟶ 𝟙_ _) ≫ (ρ_ _).hom -
        (generators Q cs).endDot i ≫ (generators Q cs).startDot i := by
  have hs := _root_.IsDoubleDotRealization.polyAction_simple_root_of_adjacent hQ cs i j hij
  have hf := forcing_eq (cs := cs) (isDemazureSurjective_of_isUnit_two hQ h2) i
    (SymmetricAlgebra.ι k _ (Q.root j)) (-1) (by rw [hs]; ring)
  rw [hs, map_neg, map_one, End.one_def, Preadditive.neg_comp, Preadditive.comp_neg,
    Category.id_comp, ← sub_eq_add_neg] at hf
  exact hf

/-- With at most one colour, the endomorphisms of the empty diagram in `DC_1(X)` are exactly the
polynomials of `R(X)`, the barbell being the double dot. -/
theorem EliasKhovanovDoubleDotCategory.exists_algEquiv
    (hinj : Function.Injective (doubleDotMap k n X)) (hX : X.card ≤ 1) :
    ∃ e : End (𝟙_ (EliasKhovanovDoubleDotCategory Q hQ hinj cs)) ≃ₐ[k] doubleDotSubalgebra k n X,
      ∀ i : ↥(X : Set (Fin n)),
        (e ((generators Q cs).startDot i ≫ (generators Q cs).endDot i) : GeometricQuotient k n) =
          doubleDot k n i := by
  have : Subsingleton ↥(X : Set (Fin n)) :=
    ⟨fun i j => Subtype.ext (Finset.card_le_one.1 hX _ i.2 _ j.2)⟩
  have hb := box_bijective_of_subsingleton cs (isDemazureSurjective_of_isUnit_two hQ h2)
  refine ⟨(AlgEquiv.ofBijective _ hb).symm.trans ((AlgEquiv.ofInjective _ hinj).trans
    (Subalgebra.equivOfEq _ _ (range_doubleDotMap X))), fun i => ?_⟩
  rw [GraphModel.barbell_eq i]
  refine Eq.trans ?_ (_root_.IsDoubleDotRealization.doubleDotMap_root hQ i)
  exact congrArg (doubleDotMap k n X) ((AlgEquiv.ofBijective _ hb).symm_apply_apply _)

end DoubleDot

section DoubleDotWitness

variable {k : Type*} [CommRing k] {n : ℕ} (X : Finset (Fin n))

/-- `Σ_{m ∈ X, j ≤ m} α_m`. -/
private noncomputable def partialSum (j : Fin (n + 1)) : Dual k (↥(X : Set (Fin n)) → k) :=
  ∑ m : ↥(X : Set (Fin n)), (if j ≤ (m : Fin n).castSucc then (1 : k) else 0) •
    LinearMap.proj (R := k) (φ := fun _ ↦ k) m

/-- The image of `x_j` under the inverse of `doubleDotMap`: `partialSum` centred so that the
images of `x_0, …, x_n` sum to zero. -/
private noncomputable def centred [Invertible ((n + 1 : ℕ) : k)] (j : Fin (n + 1)) :
    Dual k (↥(X : Set (Fin n)) → k) :=
  partialSum X j - ⅟((n + 1 : ℕ) : k) • ∑ l, partialSum X l

private theorem sum_centred [Invertible ((n + 1 : ℕ) : k)] :
    ∑ j, centred (k := k) X j = 0 := by
  simp only [centred, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul, mul_invOf_self, one_smul, sub_self]

private theorem centred_sub [Invertible ((n + 1 : ℕ) : k)] (i : ↥(X : Set (Fin n))) :
    centred X (i : Fin n).castSucc - centred X (i : Fin n).succ =
      LinearMap.proj (R := k) (φ := fun _ ↦ k) i := by
  simp only [centred, sub_sub_sub_cancel_right, partialSum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp [Fin.le_def]
  · intro m _ hm
    have hm' : (m : Fin n).val ≠ (i : Fin n).val := fun h ↦ hm (Subtype.ext (Fin.ext h))
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | omega | simp
  · simp

/-- A left inverse of `doubleDotMap` when `n + 1` is invertible. -/
private noncomputable def doubleDotInv [Invertible ((n + 1 : ℕ) : k)] :
    GeometricQuotient k n →ₐ[k] SymmetricAlgebra k (Dual k (↥(X : Set (Fin n)) → k)) :=
  evalR₁ (fun j ↦ SymmetricAlgebra.ι k _ (centred X j)) (by rw [← map_sum, sum_centred, map_zero])

/-- When `n + 1` is invertible in `k`, the double dots coloured in `X` are algebraically
independent in `R₁`: `doubleDotMap` is injective, so `k[α_i : i ∈ X] ≅ R(X)` and the hypothesis of
`EliasKhovanovDoubleDotCategory` holds (for every `X`, e.g. over `ℚ`). -/
theorem doubleDotMap_injective [Invertible ((n + 1 : ℕ) : k)] :
    Function.Injective (doubleDotMap k n X) := by
  have hd : ∀ i : ↥(X : Set (Fin n)), doubleDotInv X (doubleDot k n i) =
      SymmetricAlgebra.ι k _ (LinearMap.proj (R := k) (φ := fun _ ↦ k) i) := by
    intro i
    simp only [doubleDotInv, doubleDot, evalR₁_mk, map_sub, aeval_X]
    rw [← map_sub, centred_sub]
  have h : (doubleDotInv X).comp (doubleDotMap k n X) = AlgHom.id k _ := by
    apply SymmetricAlgebra.algHom_ext
    refine LinearMap.ext fun φ ↦ ?_
    show doubleDotInv X (doubleDotMap k n X (SymmetricAlgebra.ι k _ φ)) =
      SymmetricAlgebra.ι k _ φ
    rw [doubleDotMap, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
      Fintype.linearCombination_apply, map_sum]
    have hφ : φ = ∑ j : ↥(X : Set (Fin n)),
        φ (Pi.single j 1) • LinearMap.proj (R := k) (φ := fun _ ↦ k) j := by
      ext j
      simp [Pi.single_apply]
    conv_rhs => rw [hφ]
    simp only [map_sum, map_smul, hd]
    rfl
  exact Function.LeftInverse.injective (g := doubleDotInv X) fun x ↦ by
    simpa using AlgHom.congr_fun h x

/-- The double-dot realization of the Coxeter subgraph `X` of `A_n` on `k^X`: roots the
coordinate functions, coroots the rows `2, -1, 0` of the Cartan matrix of `A_n` on `X`. -/
noncomputable def doubleDotRealization (k : Type*) [CommRing k] (n : ℕ) (X : Finset (Fin n)) :
    ((CoxeterMatrix.A n).restrict X).Realization k (↥(X : Set (Fin n)) → k) :=
  simplyLaced _ (fun _ _ ↦ A_restrict_of_ne)
    (fun i j ↦ if i = j then 2 else if (CoxeterMatrix.A n).restrict X i j = 3 then -1 else 0)
    (fun i ↦ LinearMap.proj (R := k) (φ := fun _ ↦ k) i) fun _ _ ↦ rfl

/-- `IsDoubleDotRealization` is satisfiable for every `k`, `n` and `X`: the Cartan pairing of
`A_n` restricted to `X`, with the coordinate functions as roots, is a realization. -/
theorem isDoubleDotRealization_doubleDotRealization (k : Type*) [CommRing k] (n : ℕ)
    (X : Finset (Fin n)) : (doubleDotRealization k n X).IsDoubleDotRealization :=
  fun _ _ ↦ ⟨rfl, rfl⟩

/-- The hypotheses of `EliasKhovanovDoubleDotCategory` hold together with adjacent colours: for
`A_2`, `X` both colours (`m_01 = 3`), over `ℚ`, there is a double-dot realization and
`doubleDotMap` is injective. -/
theorem exists_isDoubleDotRealization_injective_A2 :
    ∃ Q : ((CoxeterMatrix.A 2).restrict ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))
      ).Realization ℚ (↥((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) → ℚ),
      Q.IsDoubleDotRealization ∧ Function.Injective (doubleDotMap ℚ 2 Finset.univ) ∧
        (CoxeterMatrix.A 2).restrict ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))
          ⟨0, by simp⟩ ⟨1, by simp⟩ = 3 :=
  have : Invertible (((2 + 1 : ℕ) : ℚ)) := invertibleOfNonzero (by norm_num)
  ⟨doubleDotRealization ℚ 2 Finset.univ, isDoubleDotRealization_doubleDotRealization _ _ _,
    doubleDotMap_injective _, by decide⟩

end DoubleDotWitness

