/-
Tests for the root datum of a connected reductive group of matrices with its invariant form.
-/
import Canon.Lemmas.Published5.GroupRootDatum.Generators
import Canon.Lemmas.Published5.GroupRootDatum.Natural
import Canon.Lemmas.Published5.GroupRootDatum.SlTwo
import Canon.Lemmas.Published5.GroupRootDatum.Triangular
import Canon.Lie.StandardRMatrix
import Canon.LinearAlgebraicGroup.Basic.Sanity
import Canon.LinearAlgebraicGroup.Torus.Sanity
import Canon.Published5.GroupRootDatum

/-!
# Tests for `Published5.IsRootDatumOf`

* Existence: for every connected reductive group with a maximal torus and an invariant form, every
  identification of a lattice with the characters and every base of the roots there is such a datum
  with these simple roots; uniqueness: these choices determine the root datum and the form.
* The notions of the source: different weights are different characters; the generators of the
  Lie algebra of the datum are Chevalley generators of the Lie algebra of the group, for the base of
  the simple roots; the form gives the coroots, `2 (x, α) = ⟨x, α^∨⟩ (α, α)`.
* Examples: the datum of `SL₂`, where in the trace form the weight `1` has square length `1 / 2`; a
  torus has no roots.
* What fails: the data of `PGL₂`, with the same Lie algebra, and of a torus, with the same
  characters, are not those of `SL₂`.
-/

namespace Published5.GroupRootDatumSanity

open LinearAlgebraicGroup QuantumGroup Lie.SplitReductive GroupRootDatum ReductiveDatum.lieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type*} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)} {I : Type*} [Fintype I]
  {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {D : ReductiveDatum I Λ}
  {d : Λ →+ Module.Dual ℂ (lieSubalgebra G T)} {φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}
  {b : Λ →+ Λ →+ ℂ}

/-- **Every connected reductive group has a root datum**, for every maximal torus, every invariant
form, every identification of a lattice with the characters and every base of the roots. -/
theorem exists_isRootDatumOf (hG : IsReductive G) (hT : IsMaximalTorus G T)
    (hnd : κ.Nondegenerate) (hsym : κ.IsSymm) (hinv : κ.lieInvariant (lieAlgebra G))
    (hd : Function.Injective d) (hr : d.range = characterLattice G T)
    {α : I → Module.Dual ℂ (lieSubalgebra G T)} (hα : (lieSubalgebra G T).IsRootBase α) :
    ∃ (D : ReductiveDatum I Λ) (φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G) (b : Λ →+ Λ →+ ℂ),
      IsRootDatumOf G T κ D d φ b ∧ ∀ i, d (D.root i) = α i := by
  obtain ⟨C⟩ := nonempty_chevalley (hT.isDatum hG hnd hsym hinv) hα
  obtain ⟨D, h1, h2, h3⟩ := exists_reductiveDatum hT hr C
  obtain ⟨t, ht⟩ := exists_coweight hT hd hr
  obtain ⟨φ, hh, he, hf⟩ := exists_lieHom hT hr C h1 h2 h3 ht
  exact ⟨D, φ, latticeForm ((lieSubalgebra G T).dualForm κ) d, ⟨hr,
    bijective_lieHom hT hr C ht hh he hf, fun μ => ⟨t μ, hh μ, ht μ⟩, fun x y => rfl⟩, h1⟩

section Consequences

variable (R : IsRootDatumOf G T κ D d φ b)

include R

/-- Coweights as elements of the Lie algebra of the torus. -/
theorem exists_coweightVector : ∃ t : (Λ →+ ℤ) →+ lieSubalgebra G T,
    (∀ μ, φ (h D ℂ μ) = t μ) ∧ ∀ μ x, d x (t μ) = μ x := by
  choose t ht using R.apply_h
  exact ⟨AddMonoidHom.mk' t fun μ ν => Subtype.ext (by
    rw [← (ht _).1, h_add, map_add, (ht μ).1, (ht ν).1]; rfl), fun μ => (ht μ).1,
    fun μ => (ht μ).2⟩

/-- Different weights are different characters. -/
theorem injective_weight : Function.Injective d := by
  refine (injective_iff_map_eq_zero d).2 fun x hx => ?_
  refine (Module.forall_dual_apply_eq_zero_iff ℤ x).1 fun μ => ?_
  obtain ⟨t, -, ht⟩ := R.apply_h μ.toAddMonoidHom
  have h := ht x
  rw [hx, LinearMap.zero_apply] at h
  exact_mod_cast h.symm

/-- The generator `e i` is a root vector of the simple root. -/
theorem lie_generator_e (hT : IsMaximalTorus G T) (i : I) (u : lieSubalgebra G T) :
    ⁅(u : lieAlgebra G), φ (e D ℂ i)⁆ = d (D.root i) u • φ (e D ℂ i) := by
  obtain ⟨t, hh, ht⟩ := exists_coweightVector R
  rw [eq_sum_coweight hT R.range_weight ht u]
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ← hh, sum_lie, smul_lie, map_sum,
    map_smul, Finset.sum_smul, ht, smul_eq_mul, ← LieHom.map_lie, lie_h_e, smul_smul]

/-- The generator `f i` is a root vector of the opposite of the simple root. -/
theorem lie_generator_f (hT : IsMaximalTorus G T) (i : I) (u : lieSubalgebra G T) :
    ⁅(u : lieAlgebra G), φ (f D ℂ i)⁆ = -(d (D.root i) u • φ (f D ℂ i)) := by
  obtain ⟨t, hh, ht⟩ := exists_coweightVector R
  rw [eq_sum_coweight hT R.range_weight ht u]
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ← hh, sum_lie, smul_lie, map_sum,
    map_smul, Finset.sum_smul, ht, smul_eq_mul, ← LieHom.map_lie, lie_h_f, smul_smul, map_neg,
    smul_neg, Finset.sum_neg_distrib]

omit R in
/-- The Cartan matrix of a root datum has no kernel over the complex numbers. -/
theorem eq_zero_of_forall_sum_cartan {c : I → ℂ}
    (hc : ∀ j, ∑ i, c i * D.cartan.cartan j i = 0) : c = 0 := by
  classical
  have hdet : (D.cartan.cartan.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
    rw [show (D.cartan.cartan.map (Int.cast : ℤ → ℂ)).det = ((D.cartan.cartan.det : ℤ) : ℂ) from
      (RingHom.map_det (Int.castRingHom ℂ) D.cartan.cartan).symm, ← Matrix.det_transpose]
    exact Int.cast_ne_zero.2
      (Matrix.nondegenerate_iff_det_ne_zero.mp D.isFiniteType.nondegenerate_transpose)
  exact Matrix.eq_zero_of_mulVec_eq_zero hdet (funext fun j => by
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hc j)

/-- **The generators of the root datum are Chevalley generators of the Lie algebra of the group**,
for the base of the simple roots. -/
theorem isChevalleyGenerators (hG : IsReductive G) (hT : IsMaximalTorus G T) :
    (lieSubalgebra G T).IsChevalleyGenerators (fun i => d (D.root i)) (fun i => φ (e D ℂ i))
      fun i => φ (f D ℂ i) := by
  obtain ⟨t, hh, ht⟩ := exists_coweightVector R
  have hab := hT.isLieAbelian (G := G)
  have hlie : ∀ i, ⁅φ (e D ℂ i), φ (f D ℂ i)⁆ = t (D.coroot i) := fun i => by
    rw [← LieHom.map_lie, lie_e_f, hh]
  have hne : ∀ i j, i ≠ j → ⁅φ (e D ℂ i), φ (f D ℂ j)⁆ = 0 := fun i j hij => by
    rw [← LieHom.map_lie, lie_e_f_of_ne D ℂ hij, map_zero]
  have hval : ∀ i j, d (D.root j) (t (D.coroot i)) = D.cartan.cartan i j := fun i j => by
    rw [ht, D.coroot_root]
  have htwo : ∀ i, d (D.root i) (t (D.coroot i)) = 2 := fun i => by
    rw [hval, D.cartan.cartan_diag, Int.cast_ofNat]
  have ht0 : ∀ i, t (D.coroot i) ≠ 0 := fun i h0 => by
    have := htwo i
    rw [h0, map_zero] at this
    exact two_ne_zero this.symm
  have he0 : ∀ i, φ (e D ℂ i) ≠ 0 := fun i h0 => ht0 i (Subtype.ext (by
    rw [← hlie, h0, zero_lie]; rfl))
  have hgen : LieSubalgebra.lieSpan ℂ (lieAlgebra G) ((lieSubalgebra G T : Set (lieAlgebra G)) ∪
      Set.range (fun i => φ (e D ℂ i)) ∪ Set.range fun i => φ (f D ℂ i)) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨x, rfl⟩ := R.bijective.2 y
    exact mem_of_generators D ℂ ((LieSubalgebra.lieSpan ℂ (lieAlgebra G) _).comap φ)
      (fun μ => LieSubalgebra.subset_lieSpan (Or.inl (Or.inl ((hh μ).symm ▸ (t μ).2))))
      (fun i => LieSubalgebra.subset_lieSpan (Or.inl (Or.inr ⟨i, rfl⟩)))
      (fun i => LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)) x
  refine ⟨⟨hT.isCartanSubalgebra hG, fun i => ⟨fun h0 => ?_, φ (e D ℂ i), trivial, he0 i,
    lie_generator_e R hT i⟩, ?_, fun β hβ => ?_⟩, fun i => ⟨(hlie i).symm ▸ (t _).2,
      ⟨?_, rfl, ?_, ?_⟩, fun u => ⟨lie_generator_e R hT i u, lie_generator_f R hT i u⟩⟩, hne, hgen⟩
  · have := htwo i
    rw [show d (D.root i) = 0 from h0, LinearMap.zero_apply] at this
    exact two_ne_zero this.symm
  · refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
    refine congrFun (eq_zero_of_forall_sum_cartan (D := D) fun j => ?_) i
    have h := LinearMap.congr_fun hc (t (D.coroot j))
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, hval, smul_eq_mul,
      LinearMap.zero_apply] using h
  · obtain ⟨hβ0, x, -, hx0, hx⟩ := hβ
    have htri := exists_triangular (H := lieSubalgebra G T) (e := fun i => φ (e D ℂ i))
      (f := fun i => φ (f D ℂ i)) (fun u hu i => ⟨_, lie_generator_e R hT i ⟨u, hu⟩⟩)
      (fun u hu i => ⟨-d (D.root i) ⟨u, hu⟩, by
        rw [neg_smul]
        exact lie_generator_f R hT i ⟨u, hu⟩⟩)
      (fun i j => by
        rcases eq_or_ne i j with rfl | hij
        · exact (hlie i).symm ▸ (t _).2
        · exact (hne i j hij).symm ▸ zero_mem _) hgen
    let χ : (I → ℕ) ⊕ (I → ℕ) → Module.Dual ℂ (lieSubalgebra G T) :=
      Sum.elim (fun c => ∑ i, c i • d (D.root i)) fun c => ∑ i, c i • -d (D.root i)
    have hle : (⊤ : Submodule ℂ (lieAlgebra G)) ≤ ⨆ k, rootVectors (lieSubalgebra G T) (χ k) := by
      rw [← htri]
      refine sup_le (sup_le ?_ fun u hu => Submodule.mem_iSup_of_mem (Sum.inl 0) ?_) ?_
      · exact (lieSpan_le_iSup_rootVectors fun i =>
          mem_rootVectors.2 (lie_generator_e R hT i)).trans
          (iSup_le fun c => le_iSup (fun k => rootVectors (lieSubalgebra G T) (χ k)) (Sum.inl c))
      · rw [show χ (Sum.inl 0) = 0 by simp [χ], mem_rootVectors]
        exact fun v => by
          rw [LinearMap.zero_apply, zero_smul]
          exact congrArg Subtype.val (trivial_lie_zero (lieSubalgebra G T) (lieSubalgebra G T) v
            ⟨u, hu⟩)
      · exact (lieSpan_le_iSup_rootVectors fun i => mem_rootVectors.2 fun v => by
          rw [lie_generator_f R hT i, LinearMap.neg_apply, neg_smul]).trans
          (iSup_le fun c => le_iSup (fun k => rootVectors (lieSubalgebra G T) (χ k)) (Sum.inr c))
    obtain ⟨c | c, rfl⟩ := exists_eq_of_mem_iSup_rootVectors (mem_rootVectors.2 hx) hx0
      (hle (Submodule.mem_top (x := x)))
    · exact ⟨fun i => c i, Or.inl fun i => Int.natCast_nonneg _, by simp [χ]⟩
    · exact ⟨fun i => -c i, Or.inr fun i => neg_nonpos.2 (Int.natCast_nonneg _), by simp [χ]⟩
  · rw [hlie]
    exact fun h0 => ht0 i (Subtype.ext h0)
  · rw [hlie, lie_generator_e R hT, htwo, two_smul, two_nsmul]
  · rw [hlie, lie_generator_f R hT, htwo, two_smul, two_nsmul]

/-- The bracket of the generators `e i` and `f i` is the element of the torus that the invariant
form attaches to the simple root, with the length that makes it the coroot. -/
theorem coweight_coroot_eq (hG : IsReductive G) (hT : IsMaximalTorus G T)
    (hnd : κ.Nondegenerate) (hsym : κ.IsSymm) (hinv : κ.lieInvariant (lieAlgebra G)) (i : I)
    {t : lieSubalgebra G T} (ht : ∀ x, d x t = D.coroot i x) :
    t = (hT.isDatum hG hnd hsym hinv).corootVec (d (D.root i)) := by
  set S := hT.isDatum hG hnd hsym hinv
  obtain ⟨u, hu, hu'⟩ := exists_coweightVector R
  have htu : t = u (D.coroot i) := eq_of_forall_weight hT R.range_weight fun x => by rw [ht, hu']
  have h1 : (t : lieAlgebra G) =
      κ (φ (e D ℂ i)) (φ (f D ℂ i)) • (S.dualVec (d (D.root i)) : lieAlgebra G) := by
    rw [← S.lie_eq (mem_rootVectors.2 (lie_generator_e R hT i)) (mem_rootVectors.2 fun v => by
      rw [lie_generator_f R hT i, LinearMap.neg_apply, neg_smul]), ← LieHom.map_lie, lie_e_f, hu,
      htu]
  have h2 : t = κ (φ (e D ℂ i)) (φ (f D ℂ i)) • S.dualVec (d (D.root i)) := Subtype.ext h1
  have h3 : κ (φ (e D ℂ i)) (φ (f D ℂ i)) *
      (lieSubalgebra G T).dualForm κ (d (D.root i)) (d (D.root i)) = 2 := by
    have h4 := ht (D.root i)
    rw [D.coroot_root, D.cartan.cartan_diag] at h4
    rw [S.dualForm_eq, ← smul_eq_mul, ← map_smul, ← h2, h4, Int.cast_ofNat]
  have h0 : (lieSubalgebra G T).dualForm κ (d (D.root i)) (d (D.root i)) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h3
    exact two_ne_zero h3.symm
  rw [h2, IsDatum.corootVec, ← h3, mul_div_assoc, div_self h0, mul_one]

/-- **The form on the weights determines the coroots**, `2 (x, α) = ⟨x, α^∨⟩ (α, α)`, as for every
form that the Weyl group preserves; no root is isotropic. -/
theorem two_mul_form_root (hG : IsReductive G) (hT : IsMaximalTorus G T) (hnd : κ.Nondegenerate)
    (hsym : κ.IsSymm) (hinv : κ.lieInvariant (lieAlgebra G)) (i : I) (x : Λ) :
    2 * b x (D.root i) = D.coroot i x * b (D.root i) (D.root i) ∧
      b (D.root i) (D.root i) ≠ 0 := by
  obtain ⟨u, -, hu⟩ := exists_coweightVector R
  have h1 := coweight_coroot_eq R hG hT hnd hsym hinv i (hu (D.coroot i))
  have hval : ∀ y, (D.coroot i y : ℂ) = 2 * b y (D.root i) / b (D.root i) (D.root i) := fun y => by
    rw [← hu, h1, IsDatum.apply_corootVec, R.form_apply, R.form_apply]
  have h0 : b (D.root i) (D.root i) ≠ 0 := fun h0 => by
    have h2 := hval (D.root i)
    rw [D.coroot_root, D.cartan.cartan_diag, h0, div_zero] at h2
    norm_num at h2
  exact ⟨by rw [hval, div_mul_cancel₀ _ h0], h0⟩

/-- **Uniqueness.** The group, its torus and its form determine the root datum and the form on the
weights, once the weights are identified with the characters and the simple roots are chosen. -/
theorem eq_of_root_eq (hG : IsReductive G) (hT : IsMaximalTorus G T) (hnd : κ.Nondegenerate)
    (hsym : κ.IsSymm) (hinv : κ.lieInvariant (lieAlgebra G)) {D' : ReductiveDatum I Λ}
    {φ' : D'.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G} {b' : Λ →+ Λ →+ ℂ}
    (R' : IsRootDatumOf G T κ D' d φ' b') (h : D.root = D'.root) : D = D' ∧ b = b' := by
  obtain ⟨u, -, hu⟩ := exists_coweightVector R
  obtain ⟨u', -, hu'⟩ := exists_coweightVector R'
  refine ⟨FurtherNotions.QuantumGroup.ReductiveDatum.eq_of_root_coroot h (funext fun i => ?_), ?_⟩
  · ext x
    have h1 := coweight_coroot_eq R hG hT hnd hsym hinv i (hu (D.coroot i))
    have h2 := coweight_coroot_eq R' hG hT hnd hsym hinv i (hu' (D'.coroot i))
    rw [← congrFun h i, ← h1] at h2
    have h3 := hu' (D'.coroot i) x
    rw [h2, hu] at h3
    exact_mod_cast h3
  · ext x y
    rw [R.form_apply, R'.form_apply]

/-- The root datum of a torus has no roots. -/
theorem isEmpty_of_isTorus (hGT : G = T) (hT : IsMaximalTorus G T) : IsEmpty I := by
  subst hGT
  refine ⟨fun i => ?_⟩
  obtain ⟨u, hh, hu⟩ := exists_coweightVector R
  have := hT.isLieAbelian (G := G)
  have hmem : ∀ x : lieAlgebra G, x ∈ lieSubalgebra G G := fun x => x.2
  have h1 : ⁅φ (e D ℂ i), φ (f D ℂ i)⁆ = 0 := congrArg Subtype.val
    (trivial_lie_zero (lieSubalgebra G G) (lieSubalgebra G G) ⟨_, hmem _⟩ ⟨_, hmem _⟩)
  rw [← LieHom.map_lie, lie_e_f, hh] at h1
  have h2 := hu (D.coroot i) (D.root i)
  rw [show u (D.coroot i) = 0 from Subtype.ext h1, map_zero, D.coroot_root,
    D.cartan.cartan_diag] at h2
  norm_num at h2

end Consequences

/-! ### The group `SL₂` -/

/-- The diagonal matrices are a maximal torus. -/
theorem isMaximalTorus_slTwoTorus : IsMaximalTorus slTwo slTwoTorus :=
  TorusSanity.isMaximalTorus_det_ker_diagonalSubgroup slTwo rfl

/-- **The root datum of `SL₂`**: the weights are the multiples of the first diagonal entry, the
root is twice that weight, and in the trace form the weight `1` has square length `1 / 2`. -/
theorem isRootDatumOf_slTwo : IsRootDatumOf slTwo slTwoTorus slTwoForm ReductiveDatum.sl2
    slTwoWeight slTwoHom halfMul :=
  GroupRootDatum.isRootDatumOf_slTwo

/-- In every root datum of `SL₂` the roots are even: half a root is a character. -/
theorem exists_root_eq_two_smul {κ : LinearMap.BilinForm ℂ (lieAlgebra slTwo)}
    {d : Λ →+ Module.Dual ℂ (lieSubalgebra slTwo slTwoTorus)}
    {φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra slTwo}
    (R : IsRootDatumOf slTwo slTwoTorus κ D d φ b) (i : I) : ∃ x, D.root i = (2 : ℤ) • x := by
  have hC := isChevalleyGenerators R BasicSanity.isReductive_ker_det isMaximalTorus_slTwoTorus
  have hv0 : φ (e D ℂ i) ≠ 0 := (hC.2.1 i).2.1.e_ne_zero
  have hroot : d (D.root i) ≠ 0 := (hC.1.2.1 i).1
  have hl : ∀ c : ℂ, d (D.root i) (slTwoCoroot 1) = c → d (D.root i) = c • slTwoEntry 0 :=
    fun c hc => LinearMap.ext fun H => by
      have hH : H = slTwoEntry 0 H • slTwoCoroot 1 := by
        conv_lhs => rw [eq_slTwoCoroot H]
        refine Subtype.ext (Subtype.ext ?_)
        ext i j
        fin_cases i <;> fin_cases j <;> simp [coe_slTwoCoroot]
      conv_lhs => rw [hH]
      rw [map_smul, hc, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  have h := lie_generator_e R isMaximalTorus_slTwoTorus i (slTwoCoroot 1)
  rw [eq_slTwoMatrix (φ (e D ℂ i)),
    show ((slTwoCoroot 1 : lieSubalgebra slTwo slTwoTorus) : lieAlgebra slTwo) = slTwoMatrix 1 0 0
      from rfl, lie_slTwoMatrix, smul_slTwoMatrix] at h
  have h1 := congrArg (fun X : lieAlgebra slTwo => (X : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h
  have h2 := congrArg (fun X : lieAlgebra slTwo => (X : Matrix (Fin 2) (Fin 2) ℂ) 1 0) h
  have h3 := congrArg (fun X : lieAlgebra slTwo => (X : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  simp only [coe_slTwoMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val', Matrix.cons_val_fin_one, one_mul, mul_zero, zero_mul, sub_zero, zero_sub,
    sub_self] at h1 h2 h3
  obtain ⟨x, hx⟩ : slTwoEntry 0 ∈ d.range := by
    rw [R.range_weight, ← range_slTwoWeight]
    exact ⟨1, one_zsmul _⟩
  set lam := d (D.root i) (slTwoCoroot 1)
  have hlam : lam = 2 ∨ lam = -2 := by
    by_contra! hne
    have hlam : lam ≠ 0 := fun h0 => hroot (by rw [hl 0 h0, zero_smul])
    have e1 : (φ (e D ℂ i) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 :=
      (mul_eq_zero.1 (by linear_combination h1 :
        (2 - lam) * (φ (e D ℂ i) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0)).resolve_left
          (sub_ne_zero.2 hne.1.symm)
    have e2 : (φ (e D ℂ i) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
      (mul_eq_zero.1 (by linear_combination h2 :
        (-2 - lam) * (φ (e D ℂ i) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0)).resolve_left
          (sub_ne_zero.2 hne.2.symm)
    refine hv0 ?_
    rw [eq_slTwoMatrix (φ (e D ℂ i)), e1, e2, (mul_eq_zero.1 h3.symm).resolve_left hlam,
      slTwoMatrix_zero]
  rcases hlam with hlam | hlam
  · refine ⟨x, injective_weight R ?_⟩
    rw [hl 2 hlam, map_zsmul, hx, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_ofNat]
  · refine ⟨-x, injective_weight R ?_⟩
    rw [hl (-2) hlam, smul_neg, map_neg, map_zsmul, hx, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_ofNat,
      neg_smul]

/-- The root datum of `PGL₂`, whose root is not even, is not that of `SL₂`, though the two groups
have the same Lie algebra. -/
theorem not_isRootDatumOf_slTwo_pglTwo (κ : LinearMap.BilinForm ℂ (lieAlgebra slTwo))
    (d : ℤ →+ Module.Dual ℂ (lieSubalgebra slTwo slTwoTorus))
    (φ : ReductiveDatum.pgl2.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra slTwo) (b : ℤ →+ ℤ →+ ℂ) :
    ¬ IsRootDatumOf slTwo slTwoTorus κ ReductiveDatum.pgl2 d φ b := fun R => by
  obtain ⟨x, hx⟩ := exists_root_eq_two_smul R 0
  have h : (1 : ℤ) = 2 * x := hx
  omega

/-- The root datum of a torus of dimension one is not that of `SL₂`, though the two have the same
characters. -/
theorem not_isRootDatumOf_slTwo_torus (κ : LinearMap.BilinForm ℂ (lieAlgebra slTwo))
    (d : ℤ →+ Module.Dual ℂ (lieSubalgebra slTwo slTwoTorus))
    (φ : (ReductiveDatum.torus ℤ).lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra slTwo) (b : ℤ →+ ℤ →+ ℂ) :
    ¬ IsRootDatumOf slTwo slTwoTorus κ (ReductiveDatum.torus ℤ) d φ b := fun R => by
  obtain ⟨x, hx⟩ := R.bijective.2 (slTwoMatrix 0 1 0)
  obtain ⟨y, hy⟩ := R.bijective.2 (slTwoMatrix 0 0 1)
  have h := φ.map_lie x y
  rw [torus_lie, map_zero, hx, hy, lie_slTwoMatrix] at h
  have h1 := congrArg (fun X : lieAlgebra slTwo => (X : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  simp [coe_slTwoMatrix] at h1

end Published5.GroupRootDatumSanity
