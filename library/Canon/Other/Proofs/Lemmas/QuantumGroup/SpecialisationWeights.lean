import Canon.Other.Proofs.Lemmas.QuantumGroup.TrivialTilting
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylChain

/-!
# Weight components at every parameter

For finitely many weights there is an element of the specialised form which acts on every module as
the projection to one of their weight spaces. So submodules of modules of type 1 are of type 1 and
weight vectors of quotients lift to weight vectors.
-/

noncomputable section

namespace Canon.LusztigSpecialisation

universe v

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  {V W : Type v} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] [AddCommGroup W] [Module k W]
  [Module (LusztigSpecialisation D ζ) W] [IsScalarTower k (LusztigSpecialisation D ζ) W]

/-- A vector of a submodule has exactly the weights that it has in the module. -/
lemma mem_weightSpace_submodule (U : Submodule (LusztigSpecialisation D ζ) V) {μ : I → ℤ}
    {x : U} : x ∈ weightSpace D ζ U μ ↔ (x : V) ∈ weightSpace D ζ V μ := by
  simp [mem_weightSpace, Subtype.ext_iff]

/-- A vector fixed up to the counit has weight zero. -/
lemma mem_weightSpace_zero_of_counit {x : V}
    (h : ∀ a : LusztigSpecialisation D ζ, a • x = Coalgebra.counit (R := k) a • x) :
    x ∈ weightSpace D ζ V 0 := by
  have h1 := mem_weightSpace.1 (weylVector_mem_weightSpace (D := D) (ζ := ζ) (n := (0 : I → ℕ)))
  simp only [Pi.zero_apply, Nat.cast_zero] at h1
  refine mem_weightSpace.2 ⟨fun i => ?_, fun i t => ?_⟩
  · have h' := h1.1 i
    rw [smul_weylVector_zero] at h'
    rw [h, smul_left_injective k (weylVector_ne_zero D ζ 0) h', Pi.zero_apply]
  · have h' := h1.2 i t
    rw [smul_weylVector_zero] at h'
    rw [h, smul_left_injective k (weylVector_ne_zero D ζ 0) h', Pi.zero_apply]

variable (D ζ) in
/-- An element which acts on all weight vectors by scalars, by one at the weight `μ` and by zero at
the other weights of the finite set `s`. -/
lemma exists_separating (μ : I → ℤ) (s : Finset (I → ℤ)) :
    ∃ (u : LusztigSpecialisation D ζ) (c : (I → ℤ) → k), c μ = 1 ∧
      (∀ ρ ∈ s, ρ ≠ μ → c ρ = 0) ∧
      ∀ (V : Type v) [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
        [IsScalarTower k (LusztigSpecialisation D ζ) V] (ρ : I → ℤ),
        ∀ x ∈ weightSpace D ζ V ρ, u • x = c ρ • x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, fun _ => 1, rfl, by simp, fun V _ _ _ _ ρ x _ => by rw [one_smul, one_smul]⟩
  | insert ν s _ ih =>
    obtain ⟨u, c, hc, hs, hu⟩ := ih
    by_cases hν : ν = μ
    · refine ⟨u, c, hc, fun ρ hρ hne => ?_, hu⟩
      rcases Finset.mem_insert.1 hρ with rfl | hρ
      · exact absurd hν hne
      · exact hs ρ hρ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hν
    obtain ⟨a, d, hd, ha⟩ : ∃ (a : LusztigSpecialisation D ζ) (d : (I → ℤ) → k), d μ ≠ d ν ∧
        ∀ (V : Type v) [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
          [IsScalarTower k (LusztigSpecialisation D ζ) V] (ρ : I → ℤ),
          ∀ x ∈ weightSpace D ζ V ρ, a • x = d ρ • x := by
      rcases ne_or_eq ((ζ ^ D.d i) ^ μ i) ((ζ ^ D.d i) ^ ν i) with h | h
      · exact ⟨_, fun ρ => (((ζ ^ D.d i) ^ ρ i : kˣ) : k), fun e => h (Units.ext e),
          fun V _ _ _ _ ρ x hx => (mem_weightSpace.1 hx).1 i⟩
      · obtain ⟨t, ht⟩ : ∃ t, qChoose (ζ ^ D.d i) (μ i) t ≠ qChoose (ζ ^ D.d i) (ν i) t := by
          by_contra hc
          push Not at hc
          exact hi (eq_of_qChoose_eq _ h hc).symm
        exact ⟨_, fun ρ => qChoose (ζ ^ D.d i) (ρ i) t, ht,
          fun V _ _ _ _ ρ x hx => (mem_weightSpace.1 hx).2 i t⟩
    refine ⟨(d μ - d ν)⁻¹ • ((a - d ν • 1) * u), fun ρ => (d μ - d ν)⁻¹ * ((d ρ - d ν) * c ρ),
      by simp [hc, sub_ne_zero.2 hd], fun ρ hρ hne => ?_, fun V _ _ _ _ ρ x hx => ?_⟩
    · rcases Finset.mem_insert.1 hρ with rfl | hρ
      · simp
      · simp [hs ρ hρ hne]
    · rw [smul_assoc, mul_smul, hu V ρ x hx, sub_smul, ha V ρ _ (Submodule.smul_mem _ _ hx),
        smul_assoc, one_smul, ← sub_smul, smul_smul, smul_smul, mul_assoc]

variable [FiniteDimensional k V]

/-- The weights of a finite-dimensional module form a finite set. -/
lemma finite_weights : {μ : I → ℤ | weightSpace D ζ V μ ≠ ⊥}.Finite :=
  Submodule.finite_ne_bot_of_iSupIndep iSupIndep_weightSpace

/-- An element projecting a finite-dimensional module of type 1 onto a weight space, which fixes
the vectors of that weight in every module. -/
lemma IsTypeOne.exists_projection (hV : IsTypeOne D ζ V) (μ : I → ℤ) :
    ∃ u : LusztigSpecialisation D ζ, (∀ x : V, u • x ∈ weightSpace D ζ V μ) ∧
      (∀ ρ ≠ μ, ∀ x ∈ weightSpace D ζ V ρ, u • x = 0) ∧
      ∀ (W : Type v) [AddCommGroup W] [Module k W] [Module (LusztigSpecialisation D ζ) W]
        [IsScalarTower k (LusztigSpecialisation D ζ) W],
        ∀ x ∈ weightSpace D ζ W μ, u • x = x := by
  obtain ⟨u, c, hc, hs, hu⟩ := exists_separating.{v} D ζ μ (finite_weights (D := D) (ζ := ζ)
    (V := V)).toFinset
  have hzero : ∀ ρ ≠ μ, ∀ x ∈ weightSpace D ζ V ρ, u • x = 0 := fun ρ hρ x hx => by
    by_cases hb : weightSpace D ζ V ρ = ⊥
    · rw [show x = 0 by rw [hb] at hx; exact (Submodule.mem_bot k).1 hx, smul_zero]
    · rw [hu V ρ x hx,
        hs ρ ((finite_weights (D := D) (ζ := ζ) (V := V)).mem_toFinset.2 hb) hρ, zero_smul]
  refine ⟨u, fun x => ?_, hzero, fun W _ _ _ _ x hx => by rw [hu W μ x hx, hc, one_smul]⟩
  have hx : x ∈ ⨆ ρ, weightSpace D ζ V ρ := by
    rw [show ⨆ ρ, weightSpace D ζ V ρ = ⊤ from hV]; trivial
  induction hx using Submodule.iSup_induction' with
  | mem ρ x hx =>
    rcases eq_or_ne ρ μ with rfl | h
    · rwa [hu V ρ x hx, hc, one_smul]
    · rw [hzero ρ h x hx]; exact zero_mem _
  | zero => rw [smul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb

/-- A weight vector of a quotient of a module of type 1 lifts to a weight vector. -/
lemma IsTypeOne.exists_preimage (hV : IsTypeOne D ζ V) (φ : V →ₗ[LusztigSpecialisation D ζ] W)
    (hφ : Function.Surjective φ) {μ : I → ℤ} {w : W} (hw : w ∈ weightSpace D ζ W μ) :
    ∃ x ∈ weightSpace D ζ V μ, φ x = w := by
  obtain ⟨u, hu, -, hfix⟩ := hV.exists_projection μ
  obtain ⟨x, rfl⟩ := hφ w
  exact ⟨u • x, hu x, by rw [map_smul, hfix W _ hw]⟩

/-- A submodule of a finite-dimensional module of type 1 is of type 1. -/
lemma IsTypeOne.submodule (hV : IsTypeOne D ζ V)
    (U : Submodule (LusztigSpecialisation D ζ) V) : IsTypeOne D ζ U := by
  classical
  refine eq_top_iff.2 fun x _ => ?_
  have hx : (x : V) ∈ ⨆ ρ, weightSpace D ζ V ρ := by
    rw [show ⨆ ρ, weightSpace D ζ V ρ = ⊤ from hV]; trivial
  obtain ⟨g, hg, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hx
  have hmem : ∀ ρ, g ρ ∈ U := fun ρ => by
    obtain ⟨u, -, hzero, hfix⟩ := hV.exists_projection ρ
    have e : u • (x : V) = g ρ := by
      rw [← hsum, Finsupp.sum, Finset.smul_sum, Finset.sum_eq_single ρ
        (fun b _ hb => hzero b hb _ (hg b)) fun h => by
          rw [Finsupp.notMem_support_iff.1 h, smul_zero], hfix V _ (hg ρ)]
    exact e ▸ U.smul_mem u x.2
  rw [show x = ∑ ρ ∈ g.support, (⟨g ρ, hmem ρ⟩ : U) from
    Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum, ← hsum]; rfl)]
  exact sum_mem fun ρ _ =>
    Submodule.mem_iSup_of_mem ρ ((mem_weightSpace_submodule U).2 (hg ρ))

end Canon.LusztigSpecialisation

end
