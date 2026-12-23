/-
Tests for colours of link components and the Kirby colour.
-/
import Canon.Lemmas.Export.Invariant.QuantumDimensionEval
import Canon.Lemmas.Export.QuantumGroup.WeylFinite
import Canon.Published3.QuantumInvariant.LieColour
import Canon.Published3.QuantumInvariant.WeylQuantumDimension.Sanity
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Multilinear.DFinsupp

/-!
# Tests for colours of link components

The modules `V_μ` of the dominant weights are a basis of the colours.  The root colours of `sl₂` are
the combinations of the modules of odd dimension, and the adjoint module of `sl₃` is a root colour
while its fundamental modules are not.  Every colouring of the closure of a braid has one value, it
is the coloured invariant when every component carries a module `V_μ`, and the unknot with the
colour `∑ a μ • V_μ` has the value `∑ a μ dim_q(V_μ)`.  The Kirby colour has the coefficients of the
colour of `WRT.Lie.IsStrongKirbyLevel`, evaluated at the root of unity; for `sl₂` and the parameter
`1` it is `V₀ + 2 V₁ + 3 V₂ + 4 V₃`, and the unknot with this colour has the value `30`.
-/

namespace Published3.LieColourSanity

open QuantumGroup Tilting

section Colour

variable {I : Type} {C : CartanDatum I} {R : Type} [Semiring R]

/-- A formal combination of weights is a colour when all its weights are dominant, which is the form
of a colour in `WRT.Lie.IsStrongKirbyColor`. -/
theorem mem_lieColours_iff (x : (I → ℤ) →₀ R) :
    x ∈ lieColours C R ↔ ∀ μ ∈ Function.support x, ∀ i, 0 ≤ μ i := by
  simp only [lieColours, Finsupp.mem_supported, Set.subset_def, Finset.mem_coe,
    Finsupp.mem_support_iff, Function.mem_support]
  rfl

/-- The weight `-1` of `sl₂` gives no colour, and the weight `1` gives one. -/
theorem single_mem_lieColours_typeA_one :
    Finsupp.single ![-1] 1 ∉ lieColours (CartanDatum.typeA 1) ℤ ∧
      Finsupp.single ![1] 1 ∈ lieColours (CartanDatum.typeA 1) ℤ := by
  constructor
  · intro h
    have h1 := (mem_lieColours_iff _).1 h ![-1] (by simp) 0
    norm_num at h1
  · refine (mem_lieColours_iff _).2 fun μ hμ i => ?_
    obtain rfl : μ = ![1] := by
      by_contra h
      exact hμ (Finsupp.single_eq_of_ne h)
    fin_cases i
    exact zero_le_one

/-- Colours with the same coefficients at the dominant weights are equal. -/
theorem lieColours_ext {x y : lieColours C R} (h : ∀ μ, C.IsDominant μ → x.1 μ = y.1 μ) :
    x = y := by
  refine Subtype.ext (Finsupp.ext fun μ => ?_)
  by_cases hμ : C.IsDominant μ
  · exact h μ hμ
  · rw [show x.1 μ = 0 from by_contra fun h0 => hμ ((mem_lieColours_iff _).1 x.2 μ h0),
      show y.1 μ = 0 from by_contra fun h0 => hμ ((mem_lieColours_iff _).1 y.2 μ h0)]

/-- The modules `V_μ` of the dominant weights are a basis of the colours. -/
theorem exists_basis_moduleColour :
    ∃ b : Module.Basis {μ : I → ℤ // C.IsDominant μ} R (lieColours C R),
      ∀ μ, b μ = moduleColour C R μ := by
  refine ⟨.ofRepr (Finsupp.supportedEquivFinsupp {μ | C.IsDominant μ}), fun μ => ?_⟩
  exact Subtype.ext (Finsupp.supportedEquivFinsupp_symm_single _ μ 1)

/-- The colour `V_μ` is a root colour when `μ` is in the root lattice. -/
theorem isRootColour_moduleColour_iff [Fintype I] [Nontrivial R]
    (μ : {μ : I → ℤ // C.IsDominant μ}) :
    IsRootColour (moduleColour C R μ) ↔ ∃ β, C.toWeight β = μ := by
  refine ⟨fun h => h _ (by simp [moduleColour]), fun h ν hν => ?_⟩
  obtain rfl : ν = μ := by
    by_contra h0
    exact hν (Finsupp.single_eq_of_ne h0)
  exact h

/-- The module of `sl₂` of highest weight `n` is a root colour for the even `n` only. -/
theorem isRootColour_typeA_one_iff [Nontrivial R]
    (μ : {μ : Fin 1 → ℤ // (CartanDatum.typeA 1).IsDominant μ}) :
    IsRootColour (moduleColour (CartanDatum.typeA 1) R μ) ↔ Even (μ.1 0) := by
  have hc : (CartanDatum.typeA 1).cartan 0 0 = 2 := by decide
  have hw : ∀ β, (CartanDatum.typeA 1).toWeight β = ![β 0 + β 0] := fun β => by
    ext i
    fin_cases i
    simp [CartanDatum.toWeight, CartanDatum.simpleRoot, hc, mul_two]
  rw [isRootColour_moduleColour_iff]
  constructor
  · rintro ⟨β, h⟩
    exact ⟨β 0, by simpa [hw] using (congrFun h 0).symm⟩
  · rintro ⟨m, h⟩
    refine ⟨![m], funext fun i => ?_⟩
    fin_cases i
    simp [hw, h]

/-- The fundamental module of `sl₃` is no root colour and the adjoint module is one. -/
theorem isRootColour_typeA_two [Nontrivial R] :
    ¬ IsRootColour (moduleColour (CartanDatum.typeA 2) R ⟨![1, 0], by decide⟩) ∧
      IsRootColour (moduleColour (CartanDatum.typeA 2) R ⟨![1, 1], by decide⟩) := by
  have hc : (CartanDatum.typeA 2).cartan = !![2, -1; -1, 2] := by decide
  have hw : ∀ β, (CartanDatum.typeA 2).toWeight β = ![2 * β 0 - β 1, 2 * β 1 - β 0] := fun β => by
    ext i
    fin_cases i <;> simp [CartanDatum.toWeight, CartanDatum.simpleRoot, hc, Fin.sum_univ_two] <;>
      ring
  rw [isRootColour_moduleColour_iff, isRootColour_moduleColour_iff]
  constructor
  · rintro ⟨β, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [hw, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    omega
  · exact ⟨![1, 1], by simp [hw]⟩

/-- A combination of root colours is a root colour. -/
theorem isRootColour_add [Fintype I] {x y : lieColours C R} (hx : IsRootColour x)
    (hy : IsRootColour y) (a b : R) : IsRootColour (a • x + b • y) := by
  intro μ hμ
  by_cases h : x.1 μ = 0
  · refine hy μ fun h' => hμ ?_
    simp [h, h']
  · exact hx μ h

end Colour

section Value

/-- A function of a tuple of basis vectors is the restriction of a multilinear map. -/
theorem exists_multilinearMap {ι κ R M : Type} [Finite ι] [CommSemiring R] [AddCommMonoid M]
    [Module R M] (b : Module.Basis κ R M) (J : (ι → κ) → R) :
    ∃ F : MultilinearMap R (fun _ : ι => M) R, ∀ μ : ι → κ, F (fun c => b (μ c)) = J μ := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨(MultilinearMap.fromDFinsuppEquiv (fun _ : ι => κ) R
    (fun μ => J μ • MultilinearMap.mkPiAlgebra R ι R)).compLinearMap
      (fun _ => (b.repr ≪≫ₗ finsuppLequivDFinsupp R).toLinearMap), fun μ => ?_⟩
  simp

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type} [CommRing k]
  {v s : kˣ} {n : ℕ} {β : Braid.BraidGroup n}

/-- The closure of a braid has an invariant for every choice of one module on each component. -/
theorem exists_isColouredBraidInvariant (hC : C.IsFiniteType) (hs : s ^ C.formDenominator = v)
    (μ : Quotient (Equiv.Perm.SameCycle.setoid (Braid.BraidGroup.toPerm n β)) →
      {μ : I → ℤ // C.IsDominant μ}) :
    ∃ x : k, Export.IsColouredBraidInvariant C v s β (fun p => (μ (Quotient.mk _ p)).1) x := by
  classical
  have := Fintype.ofFinite (Set.range fun p => (μ (Quotient.mk _ p)).1)
  have hg : ∀ c : Set.range (fun p => (μ (Quotient.mk _ p)).1), ∀ i, 0 ≤ (c : I → ℤ) i := by
    rintro ⟨_, p, rfl⟩ i
    exact (μ (Quotient.mk _ p)).2 i
  have (c : Set.range fun p => (μ (Quotient.mk _ p)).1) : Module.Free k (WeylModule C k v c) :=
    have := Export.ColouredBraid.free_weylModules hC (k := k) v
      (g := fun _ : Unit => (c : I → ℤ)) fun _ => hg c
    Module.Free.of_equiv (LinearEquiv.funUnique Unit k (WeylModule C k v c))
  have (c : Set.range fun p => (μ (Quotient.mk _ p)).1) : Module.Finite k (WeylModule C k v c) :=
    Export.finite_weylModule hC k v (hg c)
  obtain ⟨x, hx⟩ := Export.exists_isBraidQuantumTrace (k := k)
    (g := fun c : Set.range (fun p => (μ (Quotient.mk _ p)).1) => (c : I → ℤ)) hC hg hs β
    (Set.rangeFactorization _) fun p => Subtype.ext (congrArg (fun c => (μ c).1)
      (Quotient.sound (by exact ⟨-1, by simp⟩)))
  exact ⟨x, hC, hg, hx⟩

/-- Every colouring of the closure of a braid has a value, when `s` is the root of `v`. -/
theorem exists_isColourValue (hC : C.IsFiniteType) (hs : s ^ C.formDenominator = v)
    (Ω : Quotient (Equiv.Perm.SameCycle.setoid (Braid.BraidGroup.toPerm n β)) → lieColours C k) :
    ∃ x, IsColourValue C v s β Ω x := by
  choose J hJ using fun μ => exists_isColouredBraidInvariant (C := C) (β := β) hC hs μ
  obtain ⟨b, hb⟩ := exists_basis_moduleColour (C := C) (R := k)
  obtain ⟨F, hF⟩ := exists_multilinearMap b J
  refine ⟨F Ω, F, fun μ => ?_, rfl⟩
  simp only [← hb, hF]
  exact hJ μ

/-- The coloured invariant is unique. -/
theorem isColouredBraidInvariant_unique {colour : Fin n → I → ℤ} {x y : k}
    (hx : Export.IsColouredBraidInvariant C v s β colour x)
    (hy : Export.IsColouredBraidInvariant C v s β colour y) : x = y := by
  obtain ⟨_, hl, h⟩ := hx
  obtain ⟨hC, _, h'⟩ := hy
  have := Export.ColouredBraid.free_weylModules hC (k := k) v hl
  have := Export.ColouredBraid.finite_weylModules hC (k := k) v hl
  exact Export.ColouredBraidSanity.isBraidQuantumTrace_unique h h'

/-- A colouring has at most one value. -/
theorem isColourValue_unique
    {Ω : Quotient (Equiv.Perm.SameCycle.setoid (Braid.BraidGroup.toPerm n β)) → lieColours C k}
    {x y : k} (hx : IsColourValue C v s β Ω x) (hy : IsColourValue C v s β Ω y) : x = y := by
  obtain ⟨J, hJ, rfl⟩ := hx
  obtain ⟨J', hJ', rfl⟩ := hy
  obtain ⟨b, hb⟩ := exists_basis_moduleColour (C := C) (R := k)
  have h : J = J' := Module.Basis.ext_multilinear (fun _ => b) fun μ => by
    simpa only [hb] using isColouredBraidInvariant_unique (hJ μ) (hJ' μ)
  rw [h]

/-- When each component carries one module `V_μ`, the value is the coloured invariant. -/
theorem isColourValue_moduleColour_iff (hC : C.IsFiniteType) (hs : s ^ C.formDenominator = v)
    (μ : Quotient (Equiv.Perm.SameCycle.setoid (Braid.BraidGroup.toPerm n β)) →
      {μ : I → ℤ // C.IsDominant μ}) (x : k) :
    IsColourValue C v s β (fun c => moduleColour C k (μ c)) x ↔
      Export.IsColouredBraidInvariant C v s β (fun p => (μ (Quotient.mk _ p)).1) x := by
  have key : ∀ {y : k}, IsColourValue C v s β (fun c => moduleColour C k (μ c)) y →
      Export.IsColouredBraidInvariant C v s β (fun p => (μ (Quotient.mk _ p)).1) y := by
    rintro _ ⟨J, hJ, rfl⟩
    exact hJ μ
  refine ⟨key, fun hx => ?_⟩
  obtain ⟨y, hy⟩ := exists_isColourValue (β := β) hC hs fun c => moduleColour C k (μ c)
  rwa [isColouredBraidInvariant_unique hx (key hy)]

/-- The value is additive in the colour of a component. -/
theorem isColourValue_update_add [DecidableEq
      (Quotient (Equiv.Perm.SameCycle.setoid (Braid.BraidGroup.toPerm n β)))]
    (Ω : Quotient (Equiv.Perm.SameCycle.setoid (Braid.BraidGroup.toPerm n β)) → lieColours C k)
    (c : Quotient (Equiv.Perm.SameCycle.setoid (Braid.BraidGroup.toPerm n β)))
    (a b : lieColours C k) {x y : k} (hx : IsColourValue C v s β (Function.update Ω c a) x)
    (hy : IsColourValue C v s β (Function.update Ω c b) y) :
    IsColourValue C v s β (Function.update Ω c (a + b)) (x + y) := by
  obtain ⟨J, hJ, rfl⟩ := hx
  refine ⟨J, hJ, ?_⟩
  rw [J.map_update_add, isColourValue_unique hy ⟨J, hJ, rfl⟩]

/-- The invariant of the unknot with the colour `∑ a μ • V_μ` is the sum of the `a μ dim_q(V_μ)`. -/
theorem isColourValue_unknot_iff (hC : C.IsFiniteType) (hs : s ^ C.formDenominator = v)
    (β : Braid.BraidGroup 1) (Ω : lieColours C k) (x : k) :
    IsColourValue C v s β (fun _ => Ω) x ↔ x = Ω.1.sum fun μ a => a * weylQuantumDim C v μ := by
  have key : ∀ {y : k}, IsColourValue C v s β (fun _ => Ω) y →
      y = Ω.1.sum fun μ a => a * weylQuantumDim C v μ := by
    rintro _ ⟨J, hJ, rfl⟩
    have : Subsingleton (Quotient (Equiv.Perm.SameCycle.setoid (Braid.BraidGroup.toPerm 1 β))) :=
      Quotient.instSubsingletonQuotient _
    let f := (MultilinearMap.ofSubsingleton k (lieColours C k) k
      (⟦0⟧ : Quotient (Equiv.Perm.SameCycle.setoid (Braid.BraidGroup.toPerm 1 β)))).symm J
    obtain ⟨b, hb⟩ := exists_basis_moduleColour (C := C) (R := k)
    have hf : f = Finsupp.linearCombination k (weylQuantumDim C v) ∘ₗ
        (lieColours C k).subtype := b.ext fun μ => by
      rw [hb]
      refine ((WeylQuantumDimSanity.isColouredBraidInvariant_unknot_iff hC hs μ.2 β _).1
        (hJ fun _ => μ)).trans ?_
      simp [moduleColour]
    exact LinearMap.congr_fun hf Ω
  refine ⟨key, ?_⟩
  rintro rfl
  obtain ⟨y, hy⟩ := exists_isColourValue (β := β) hC hs fun _ => Ω
  rwa [← key hy]

end Value

section Kirby

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type} [CommRing k]

/-- The coefficient of `V_μ` in the Kirby colour is its quantum dimension when the coordinates of
`μ` are less than `2 r D`, and zero otherwise. -/
theorem kirbyColour_apply (v : kˣ) {μ : I → ℤ} (hμ : C.IsDominant μ) :
    (kirbyColour C v).1 μ =
      if ∀ i, μ i < 2 * orderOf (v ^ 2) * C.index then weylQuantumDim C v μ else 0 := by
  have hfin : {μ : {μ : I → ℤ // C.IsDominant μ} |
      ∀ i, μ.1 i < 2 * orderOf (v ^ 2) * C.index}.Finite :=
    ((Set.Finite.pi' fun _ => Set.finite_Ico (0 : ℤ) (2 * orderOf (v ^ 2) * C.index)).preimage
      Subtype.val_injective.injOn).subset fun μ hμ i => ⟨μ.2 i, hμ i⟩
  have hinj : ∀ ν : {μ : I → ℤ // C.IsDominant μ}, μ = ν ↔ ν = ⟨μ, hμ⟩ := fun ν =>
    ⟨fun h => Subtype.ext h.symm, fun h => (congrArg Subtype.val h).symm⟩
  rw [kirbyColour, finsum_mem_eq_finite_toFinset_sum _ hfin, AddSubmonoidClass.coe_finsetSum,
    Finsupp.finsetSum_apply]
  simp only [moduleColour, SetLike.val_smul, Finsupp.smul_apply, Finsupp.single_apply,
    eq_comm (b := μ), hinj, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- At a parameter of infinite order the Kirby colour is zero. -/
theorem kirbyColour_eq_zero [Nonempty I] {v : kˣ} (hv : ¬ IsOfFinOrder v) :
    kirbyColour C v = 0 := by
  have h0 : orderOf (v ^ 2) = 0 := orderOf_eq_zero fun h => hv <| by
    obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨2 * n, by omega, by rw [pow_mul, h1]⟩
  refine lieColours_ext fun μ hμ => ?_
  rw [kirbyColour_apply v hμ, h0, if_neg]
  · rfl
  · intro h
    have h1 := h (Classical.arbitrary I)
    rw [Nat.cast_zero, mul_zero, zero_mul] at h1
    exact h1.not_ge (hμ _)

/-- For `sl₂` and the parameter `1` the Kirby colour is `V₀ + 2 V₁ + 3 V₂ + 4 V₃`. -/
theorem kirbyColour_typeA_one (m : ℕ) :
    (kirbyColour (CartanDatum.typeA 1) (1 : ℂˣ)).1 ![(m : ℤ)] = if m < 4 then (m : ℂ) + 1 else 0 := by
  have hi : (CartanDatum.typeA 1).index = 2 := CartanDatum.index_typeA_one
  have hμ : (CartanDatum.typeA 1).IsDominant ![(m : ℤ)] := fun i => by
    fin_cases i
    exact Int.natCast_nonneg m
  rw [kirbyColour_apply _ hμ, one_pow, orderOf_one, hi, WeylQuantumDimSanity.weylQuantumDim_typeA_one,
    show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring, qInt_natCast]
  simp

/-- The unknot with this colour has the invariant `1² + 2² + 3² + 4² = 30`. -/
theorem isColourValue_kirbyColour_one (β : Braid.BraidGroup 1) (x : ℂ) :
    IsColourValue (CartanDatum.typeA 1) 1 1 β (fun _ => kirbyColour (CartanDatum.typeA 1) (1 : ℂˣ))
      x ↔ x = 30 := by
  have hdim (m : ℕ) : weylQuantumDim (CartanDatum.typeA 1) (1 : ℂˣ) ![(m : ℤ)] = m + 1 := by
    rw [WeylQuantumDimSanity.weylQuantumDim_typeA_one,
      show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring, qInt_natCast]
    simp
  have h : (kirbyColour (CartanDatum.typeA 1) (1 : ℂˣ)).1 =
      ∑ m ∈ Finset.range 4, Finsupp.single ![(m : ℤ)] ((m : ℂ) + 1) := by
    refine congrArg Subtype.val (lieColours_ext (y := ⟨∑ m ∈ Finset.range 4,
      Finsupp.single ![(m : ℤ)] ((m : ℂ) + 1), Submodule.sum_mem _ fun m _ =>
        Finsupp.single_mem_supported _ _ fun i => ?_⟩) fun μ hμ => ?_)
    · fin_cases i
      exact Int.natCast_nonneg m
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, ![(m : ℤ)] = μ := by
        refine ⟨(μ 0).toNat, funext fun i => ?_⟩
        fin_cases i
        exact Int.toNat_of_nonneg (hμ 0)
      have hinj (n : ℕ) : ![(m : ℤ)] = ![(n : ℤ)] ↔ n = m :=
        ⟨fun h => by simpa using (congrFun h 0).symm, fun h => by rw [h]⟩
      rw [kirbyColour_typeA_one, Finsupp.finsetSum_apply]
      simp only [Finsupp.single_apply, eq_comm (b := ![(m : ℤ)]), hinj, Finset.sum_ite_eq',
        Finset.mem_range]
  rw [isColourValue_unknot_iff CartanDatum.isFiniteType_typeA_one (one_pow _), h,
    ← Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  simp only [Finsupp.sum_single_index, zero_mul, hdim]
  norm_num [Finset.sum_range_succ]

/-- The Kirby colour has the coefficients of the colour `Ω(ζ)` of `WRT.Lie.IsStrongKirbyLevel`,
evaluated at `ζ`. -/
theorem eval_kirbyColor (hC : C.IsSimple) (ζ : ℂˣ) {N : ℕ}
    (ρ : Uq (RatFunc ℂ) (WRT.Lie.ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)) (col : Fin N → I → ℤ) (w₀ : List I)
    (hρ : WRT.Lie.IsColourModule C ζ ρ col w₀) {μ : I → ℤ} (hμ : C.IsDominant μ) :
    RatFunc.eval (RingHom.id ℂ) (ζ : ℂ) (WRT.Lie.IsStrongKirbyLevel.kirbyColor C ζ ρ col μ) =
      (kirbyColour C (ζ ^ C.index)).1 μ := by
  have ho : orderOf ((ζ : ℂ) ^ (2 * C.index)) = orderOf ((ζ ^ C.index) ^ 2) := by
    rw [← orderOf_units, mul_comm, zpow_mul]
    simp
  have hbox : μ ∈ WRT.Lie.IsStrongKirbyLevel.box C (ζ : ℂ) ↔
      ∀ i, μ i < 2 * orderOf ((ζ ^ C.index) ^ 2) * C.index := by
    simp only [WRT.Lie.IsStrongKirbyLevel.box, Set.mem_ofPred_eq, ho]
    exact forall_congr' fun i => and_iff_right (hμ i)
  rw [kirbyColour_apply _ hμ, WRT.Lie.IsStrongKirbyLevel.kirbyColor]
  split_ifs with h h' h'
  · rw [Export.eval_quantumDim_eq_eval_quantumDimension hC hρ.1 (hρ.2.2 h) ζ.ne_zero,
      ← WeylQuantumDimSanity.eval_quantumDimension hC _ hμ, Units.val_zpow_eq_zpow_val]
  · exact absurd (hbox.1 h) h'
  · exact absurd (hbox.2 h') h
  · exact RatFunc.eval_zero _ _

end Kirby

end Published3.LieColourSanity
