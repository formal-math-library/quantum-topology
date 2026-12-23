import Canon.Other.Proofs.Lemmas.CharacterVariety.GroupSkein.Isomorphism
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.Knots
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.UnionProduct
import Canon.Other.Proofs.Lemmas.Skein.MinusOneEquiv
import Canon.Other.Proofs.Skein.LoopClass

/-!
# The skein module at `A = -1` from homotopy invariance and the product relation

If links with componentwise equal classes are equal in the skein module at `A = -1`, and two knots
multiply as generators of the skein algebra of the fundamental group do, then the skein module with
the union product is the character ring of that group.
-/

noncomputable section

open Set Module
open scoped Manifold ContDiff

namespace Canon.Skein

open CharacterVariety CharacterVariety.GroupSkein MvPolynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
lemma curve_union_left (L₁ L₂ : FramedLink I M) (h : Disjoint L₁.image L₂.image)
    (i : Fin L₁.numComponents) :
    (L₁.union L₂ h).curve (Fin.castAdd L₂.numComponents i) = L₁.curve i :=
  funext fun t => congrArg (fun b : ℝ → TangentBundle I M => (b t).proj) (Fin.append_left ..)

omit [FiniteDimensional ℝ E] in
lemma curve_union_right (L₁ L₂ : FramedLink I M) (h : Disjoint L₁.image L₂.image)
    (i : Fin L₂.numComponents) :
    (L₁.union L₂ h).curve (Fin.natAdd L₁.numComponents i) = L₂.curve i :=
  funext fun t => congrArg (fun b : ℝ → TangentBundle I M => (b t).proj) (Fin.append_right ..)

variable [T2Space M] [PathConnectedSpace M]

/-- **Assembly.** The skein module at `A = -1` is the character ring, given that links with equal
classes of components are equal in it (`hH`) and that for two classes some link with these classes
is minus the sum of two knots with the classes `g * h` and `g * h⁻¹` (`hR`). -/
theorem exists_characterRingEquiv (hE : finrank ℝ E = 3) (o : ManifoldOrientation I M) (x₀ : M)
    (hH : ∀ (L L' : FramedLink I M) (e : Fin L.numComponents ≃ Fin L'.numComponents)
      (g : Fin L.numComponents → FundamentalGroup M x₀),
      (∀ i, LoopRepresents (L.curve i) (g i)) → (∀ i, LoopRepresents (L'.curve (e i)) (g i)) →
        SkeinModule.mk o ℂ (-1) L = SkeinModule.mk o ℂ (-1) L')
    (hR : ∀ g h : FundamentalGroup M x₀, ∃ (L LA LB : FramedLink I M)
      (e : Fin 2 ≃ Fin L.numComponents), LoopRepresents (L.curve (e 0)) g ∧
        LoopRepresents (L.curve (e 1)) h ∧ LA.numComponents = 1 ∧ LB.numComponents = 1 ∧
        (∀ i, LoopRepresents (LA.curve i) (g * h) ∨ LoopRepresents (LA.curve i) (g * h)⁻¹) ∧
        (∀ i, LoopRepresents (LB.curve i) (g * h⁻¹) ∨ LoopRepresents (LB.curve i) (g * h⁻¹)⁻¹) ∧
        SkeinModule.mk o ℂ (-1) L = -SkeinModule.mk o ℂ (-1) LA - SkeinModule.mk o ℂ (-1) LB) :
    ∃ μ : SkeinModule o ℂ (-1) →ₗ[ℂ] SkeinModule o ℂ (-1) →ₗ[ℂ] SkeinModule o ℂ (-1),
      IsUnionProduct (SkeinModule.mk o ℂ (-1)) μ ∧
      (∀ u v, μ u v = μ v u) ∧ (∀ u v w, μ (μ u v) w = μ u (μ v w)) ∧
      (∀ u, μ (SkeinModule.mk o ℂ (-1) (FramedLink.emptyLink I M)) u = u) ∧
      ∃ ψ : SkeinModule o ℂ (-1) ≃ₗ[ℂ] characterRing (FundamentalGroup M x₀),
        (∀ u v, ψ (μ u v) = ψ u * ψ v) ∧
        ψ (SkeinModule.mk o ℂ (-1) (FramedLink.emptyLink I M)) = 1 ∧
        ∀ (L : FramedLink I M) (g : Fin L.numComponents → FundamentalGroup M x₀),
          (∀ i, LoopRepresents (L.curve i) (g i)) →
            ψ (SkeinModule.mk o ℂ (-1) L) =
              (-1) ^ L.numComponents * ∏ i, traceElement (FundamentalGroup M x₀) (g i) := by
  obtain ⟨μ, hμ, hcomm, hassoc, hunit⟩ := exists_isUnionProduct (R := ℂ) (A := -1) o hE (by simp)
  let V := SkeinModule o ℂ (-1)
  let cls : FramedLink I M → V := SkeinModule.mk o ℂ (-1)
  -- the ring of classes of links
  let _ : CommRing V :=
    { (inferInstance : AddCommGroup V) with
      mul := fun u v => μ u v
      one := cls (FramedLink.emptyLink I M)
      zero_mul := fun v => by show μ 0 v = 0; simp
      mul_zero := fun u => by show μ u 0 = 0; simp
      left_distrib := fun u v w => by show μ u (v + w) = μ u v + μ u w; simp
      right_distrib := fun u v w => by show μ (u + v) w = μ u w + μ v w; simp
      mul_assoc := hassoc
      one_mul := hunit
      mul_one := fun u => (hcomm u _).trans (hunit u)
      mul_comm := hcomm }
  let _ : Algebra ℂ V := Algebra.ofModule
    (fun r u v => by show μ (r • u) v = r • μ u v; simp)
    (fun r u v => by show μ u (r • v) = r • μ u v; simp)
  have hone : cls (FramedLink.emptyLink I M) = 1 := rfl
  have hmul : ∀ {L₁ L₂ : FramedLink I M} (d : Disjoint L₁.image L₂.image),
      cls L₁ * cls L₂ = cls (L₁.union L₂ d) := fun {L₁ L₂} d =>
    hμ _ _ _ (FramedLink.isDisjointUnion_union L₁ L₂ d)
  -- one knot for each class; any knot with that class up to direction is equal to it
  choose K hK₁ _ hKg using fun g : FundamentalGroup M x₀ =>
    exists_knot_disjoint hE (FramedLink.emptyLink I M) g
  have hknot : ∀ (N : FramedLink I M), N.numComponents = 1 → ∀ g,
      (∀ i, LoopRepresents (N.curve i) g ∨ LoopRepresents (N.curve i) g⁻¹) →
        cls N = cls (K g) := by
    intro N hN g hNg
    have hsub : Subsingleton (Fin N.numComponents) := by rw [hN]; infer_instance
    have heq : ∀ N' : FramedLink I M, N'.numComponents = 1 →
        (∀ i, LoopRepresents (N'.curve i) g) → cls N' = cls (K g) := fun N' hN' h =>
      hH N' (K g) (finCongr (hN'.trans (hK₁ g).symm)) (fun _ => g) h fun i => hKg g _
    rcases hNg ⟨0, by omega⟩ with h | h
    · exact heq N hN fun i => Subsingleton.elim (⟨0, by omega⟩ : Fin N.numComponents) i ▸ h
    · obtain ⟨N', hiso, -, hN', hN'g⟩ := exists_reversed_knot N hN fun i =>
        Subsingleton.elim (⟨0, by omega⟩ : Fin N.numComponents) i ▸ h
      exact (SkeinModule.mk_eq_mk_of_isIsotopic hiso).trans (heq N' hN' hN'g)
  -- a link with given classes of components is the product of the knots
  have hlink : ∀ (n : ℕ) (g : Fin n → FundamentalGroup M x₀),
      ∃ (U : FramedLink I M) (e : Fin n ≃ Fin U.numComponents),
        (∀ i, LoopRepresents (U.curve (e i)) (g i)) ∧ cls U = ∏ i, cls (K (g i)) := by
    intro n
    induction n with
    | zero => exact fun g =>
        ⟨FramedLink.emptyLink I M, Equiv.refl _, fun i => i.elim0, by simp [hone]⟩
    | succ n ih =>
      intro g
      obtain ⟨U, e, hU, hprod⟩ := ih (g ∘ Fin.castSucc)
      obtain ⟨N, hN, hd, hNg⟩ := exists_knot_disjoint hE U (g (Fin.last n))
      refine ⟨U.union N hd, finSumFinEquiv.symm.trans
        ((Equiv.sumCongr e (finCongr hN.symm)).trans finSumFinEquiv), fun i => ?_, ?_⟩
      · induction i using Fin.lastCases with
        | last =>
          have hlast : (finSumFinEquiv.symm (Fin.last n) : Fin n ⊕ Fin 1) = .inr 0 := by
            rw [Equiv.symm_apply_eq]; ext; simp
          simp only [Equiv.trans_apply, hlast]
          exact (curve_union_right U N hd _).symm ▸ hNg _
        | cast i =>
          have hcast : (finSumFinEquiv.symm i.castSucc : Fin n ⊕ Fin 1) = .inl i := by
            rw [Equiv.symm_apply_eq]; ext; simp
          simp only [Equiv.trans_apply, hcast]
          exact (curve_union_left U N hd _).symm ▸ hU i
      · rw [← hmul hd, hprod, hknot N hN _ fun i => .inl (hNg i), Fin.prod_univ_castSucc]
        rfl
  have hclass : ∀ (n : ℕ) (L : FramedLink I M) (e : Fin n ≃ Fin L.numComponents)
      (g : Fin n → FundamentalGroup M x₀), (∀ i, LoopRepresents (L.curve (e i)) (g i)) →
        cls L = ∏ i, cls (K (g i)) := by
    intro n L e g hg
    obtain ⟨U, e', hU, hprod⟩ := hlink n g
    exact hprod ▸ hH L U (e.symm.trans e') (g ∘ e.symm) (fun i => by simpa using hg (e.symm i))
      fun i => hU (e.symm i)
  -- the skein algebra of the group maps onto the classes of knots
  let k : FundamentalGroup M x₀ → V := fun g => -cls (K g)
  have hk1 : k 1 = 2 := by
    obtain ⟨O, hO, hn, hg⟩ := exists_trivialCircle x₀ o hE
    have h := hknot O hn 1 fun i => .inl (hg i)
    have hc : cls O = -(((-1 : ℂ) ^ 2 + (-1 : ℂ) ^ 2) : ℂ) • (1 : V) := by
      simpa [cls, hone] using SkeinModule.mk_trivialCircleExtension (R := ℂ) (A := -1) hO
    simp only [k, ← h, hc]
    norm_num [Algebra.smul_def]
    exact map_ofNat (algebraMap ℂ V) 2
  have hkk : ∀ g h, k g * k h = k (g * h) + k (g * h⁻¹) := by
    intro g h
    obtain ⟨L, LA, LB, e, hg, hh, hA, hB, hAg, hBg, hrel⟩ := hR g h
    have hL := hclass 2 L e ![g, h] (Fin.forall_fin_two.2 ⟨hg, hh⟩)
    rw [Fin.prod_univ_two] at hL
    simp only [k, neg_mul_neg, ← hknot LA hA _ hAg, ← hknot LB hB _ hBg]
    rw [← sub_eq_add_neg]
    exact hL.symm.trans hrel
  let Θ : GroupSkeinAlgebra ℂ (FundamentalGroup M x₀) →ₐ[ℂ] V :=
    Ideal.Quotient.liftₐ _ (aeval k) fun a ha => by
      refine (Ideal.span_le (I := RingHom.ker (aeval k :
        MvPolynomial (FundamentalGroup M x₀) ℂ →ₐ[ℂ] V))).2 ?_ ha
      rintro _ (rfl | ⟨⟨g, h⟩, rfl⟩)
      · show aeval k (X 1 - 2) = 0
        rw [map_sub, aeval_X, hk1, map_ofNat, sub_self]
      · show aeval k (X g * X h - X (g * h) - X (g * h⁻¹)) = 0
        simp [hkk g h]
  have hΘ : ∀ g, Θ (GroupSkeinAlgebra.gen ℂ g) = k g := fun g =>
    (Ideal.Quotient.lift_mk ..).trans (aeval_X k g)
  let eq := equivCharacterRing (FundamentalGroup M x₀)
  have hΘeq : ∀ g, Θ (eq.symm (traceElement _ g)) = k g := fun g => by
    rw [← equivCharacterRing_gen, AlgEquiv.symm_apply_apply, hΘ]
  -- the trace map, an inverse of it
  obtain ⟨ψ₀, hψ₀⟩ := exists_characterRingMap x₀ o
  have hinv : ∀ u, Θ (eq.symm (ψ₀ u)) = u := by
    intro u
    induction u using SkeinModule.induction_on with
    | h0 => simp
    | hadd u v hu hv => rw [map_add, map_add, map_add, hu, hv]
    | hmk c L =>
      obtain ⟨g, hg⟩ := exists_loopRepresents_curve L x₀
      rw [map_smul, map_smul, map_smul, hψ₀ L g hg, map_mul, map_mul, map_pow, map_pow,
        map_neg, map_neg, map_one, map_one, map_prod, map_prod]
      refine congrArg (c • ·) (.trans ?_ (hclass _ L (Equiv.refl _) g hg).symm)
      simp only [hΘeq, k, Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
      rw [← mul_assoc, ← mul_pow]
      simp
  have hψmul : ∀ u v, ψ₀ (u * v) = ψ₀ u * ψ₀ v := by
    intro u v
    induction u using SkeinModule.induction_on with
    | h0 => simp
    | hadd u u' hu hu' => rw [add_mul, map_add, map_add, hu, hu', add_mul]
    | hmk c L =>
      induction v using SkeinModule.induction_on with
      | h0 => simp
      | hadd v v' hv hv' => rw [mul_add, map_add, map_add, hv, hv', mul_add]
      | hmk c' L' =>
        obtain ⟨g, hg⟩ := exists_loopRepresents_curve L x₀
        obtain ⟨g', hg'⟩ := exists_loopRepresents_curve L' x₀
        obtain ⟨U, e, hU, hprod⟩ := hlink _ (Fin.append g g')
        have hn : U.numComponents = L.numComponents + L'.numComponents :=
          (Fin.equiv_iff_eq.1 ⟨e⟩).symm
        have hU' : cls U = cls L * cls L' := by
          rw [hprod, hclass _ L (Equiv.refl _) g hg, hclass _ L' (Equiv.refl _) g' hg',
            Fin.prod_univ_add]
          simp
        show ψ₀ ((c • cls L) * (c' • cls L')) = ψ₀ (c • cls L) * ψ₀ (c' • cls L')
        rw [smul_mul_smul_comm, map_smul, map_smul, map_smul, ← hU', smul_mul_smul_comm]
        refine congrArg ((c * c') • ·) ?_
        show ψ₀ (SkeinModule.mk o ℂ (-1) U) =
          ψ₀ (SkeinModule.mk o ℂ (-1) L) * ψ₀ (SkeinModule.mk o ℂ (-1) L')
        rw [hψ₀ U (Fin.append g g' ∘ e.symm) (fun i => by simpa using hU (e.symm i)),
          hψ₀ L g hg, hψ₀ L' g' hg']
        simp only [Function.comp_apply]
        rw [Equiv.prod_comp e.symm fun i => traceElement _ (Fin.append g g' i), Fin.prod_univ_add]
        simp only [hn, Fin.append_left, Fin.append_right, pow_add]
        ring
  have hψone : ψ₀ 1 = 1 := by
    have h := hψ₀ (FramedLink.emptyLink I M) (fun i => i.elim0) fun i => i.elim0
    refine h.trans ?_
    show (-1) ^ 0 * ∏ i : Fin 0, _ = 1
    simp only [pow_zero, one_mul, Finset.univ_eq_empty, Finset.prod_empty]
  let φ : V →ₐ[ℂ] characterRing (FundamentalGroup M x₀) := AlgHom.ofLinearMap ψ₀ hψone hψmul
  have hφ : φ.comp Θ = eq.toAlgHom :=
    Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun g => by
      show ψ₀ (Θ (GroupSkeinAlgebra.gen ℂ g)) = eq (GroupSkeinAlgebra.gen ℂ g)
      rw [hΘ, map_neg, hψ₀ (K g) (fun _ => g) (hKg g), equivCharacterRing_gen]
      simp [hK₁ g])
  refine ⟨μ, hμ, hcomm, hassoc, hunit,
    { ψ₀ with
      invFun := fun x => Θ (eq.symm x)
      left_inv := hinv
      right_inv := fun x => by
        show φ (Θ (eq.symm x)) = x
        rw [← AlgHom.comp_apply, hφ]
        exact eq.apply_symm_apply x }, hψmul, hψone, hψ₀⟩

/-- The same statement for the specialisation of the skein module over `ℤ[A, A⁻¹]` at `A = -1`. -/
theorem exists_characterRingEquiv_atMinusOne (hE : finrank ℝ E = 3) (o : ManifoldOrientation I M)
    (x₀ : M)
    (hH : ∀ (L L' : FramedLink I M) (e : Fin L.numComponents ≃ Fin L'.numComponents)
      (g : Fin L.numComponents → FundamentalGroup M x₀),
      (∀ i, LoopRepresents (L.curve i) (g i)) → (∀ i, LoopRepresents (L'.curve (e i)) (g i)) →
        SkeinModule.mk o ℂ (-1) L = SkeinModule.mk o ℂ (-1) L')
    (hR : ∀ g h : FundamentalGroup M x₀, ∃ (L LA LB : FramedLink I M)
      (e : Fin 2 ≃ Fin L.numComponents), LoopRepresents (L.curve (e 0)) g ∧
        LoopRepresents (L.curve (e 1)) h ∧ LA.numComponents = 1 ∧ LB.numComponents = 1 ∧
        (∀ i, LoopRepresents (LA.curve i) (g * h) ∨ LoopRepresents (LA.curve i) (g * h)⁻¹) ∧
        (∀ i, LoopRepresents (LB.curve i) (g * h⁻¹) ∨ LoopRepresents (LB.curve i) (g * h⁻¹)⁻¹) ∧
        SkeinModule.mk o ℂ (-1) L = -SkeinModule.mk o ℂ (-1) LA - SkeinModule.mk o ℂ (-1) LB) :
    ∃ μ : SkeinModuleAtMinusOne o →ₗ[ℂ] SkeinModuleAtMinusOne o →ₗ[ℂ] SkeinModuleAtMinusOne o,
      IsUnionProduct (SkeinModuleAtMinusOne.mk o) μ ∧
      (∀ u v, μ u v = μ v u) ∧ (∀ u v w, μ (μ u v) w = μ u (μ v w)) ∧
      (∀ u, μ (SkeinModuleAtMinusOne.mk o (FramedLink.emptyLink I M)) u = u) ∧
      ∃ ψ : SkeinModuleAtMinusOne o ≃ₗ[ℂ] characterRing (FundamentalGroup M x₀),
        (∀ u v, ψ (μ u v) = ψ u * ψ v) ∧
        ψ (SkeinModuleAtMinusOne.mk o (FramedLink.emptyLink I M)) = 1 ∧
        ∀ (L : FramedLink I M) (g : Fin L.numComponents → FundamentalGroup M x₀),
          (∀ i, LoopRepresents (L.curve i) (g i)) →
            ψ (SkeinModuleAtMinusOne.mk o L) =
              (-1) ^ L.numComponents * ∏ i, traceElement (FundamentalGroup M x₀) (g i) := by
  obtain ⟨μ, hμ, hcomm, hassoc, hunit, ψ, hψmul, hψone, hψ⟩ :=
    exists_characterRingEquiv hE o x₀ hH hR
  obtain ⟨e, he⟩ := SkeinModuleAtMinusOne.exists_linearEquiv_skeinModule (o := o)
  have hsymm : ∀ L, e.symm (SkeinModule.mk o ℂ (-1) L) = SkeinModuleAtMinusOne.mk o L :=
    fun L => by rw [← he, e.symm_apply_apply]
  refine ⟨(μ.compl₁₂ e.toLinearMap e.toLinearMap).compr₂ e.symm.toLinearMap,
    fun L₁ L₂ L h => ?_, fun u v => congrArg e.symm (hcomm _ _), fun u v w => ?_, fun u => ?_,
    e.trans ψ, fun u v => ?_, ?_, fun L g hg => ?_⟩
  · show e.symm (μ (e _) (e _)) = _
    rw [he, he, hμ L₁ L₂ L h, hsymm]
  · show e.symm (μ (e (e.symm (μ (e u) (e v)))) (e w)) = e.symm (μ (e u) (e (e.symm (μ _ _))))
    rw [e.apply_symm_apply, e.apply_symm_apply, hassoc]
    rfl
  · show e.symm (μ (e _) (e u)) = u
    rw [he, hunit, e.symm_apply_apply]
  · show ψ (e (e.symm (μ (e u) (e v)))) = ψ (e u) * ψ (e v)
    rw [e.apply_symm_apply, hψmul]
  · show ψ (e _) = 1
    rw [he, hψone]
  · show ψ (e _) = _
    rw [he, hψ L g hg]

end Canon.Skein
