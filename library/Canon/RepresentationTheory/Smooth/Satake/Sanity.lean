import Canon.RepresentationTheory.Smooth.Satake
import Mathlib.Tactic.LinearCombination

open NumberField IsDedekindDomain CategoryTheory Polynomial TensorProduct
open scoped RestrictedProduct Matrix

noncomputable section

section Restricted

variable {ι : Type*} (G : ι → Type*) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))

/-- `Π_v K_v` is the image of Mathlib's structure map `Π_v K_v → Π'_v (G_v, K_v)`. This rules
out reading the carrier as the whole restricted product or as the trivial subgroup.
Catalogue: nt-def-spherical-hecke-algebra-4. -/
theorem productSubgroup_eq_range_structureMap :
    (RestrictedProduct.productSubgroup G K : Set (Πʳ i, [G i, K i])) =
      Set.range
        (RestrictedProduct.structureMap G (fun i => (K i : Set (G i))) Filter.cofinite) := by
  ext x
  refine ⟨fun hx => ⟨fun i => ⟨x i, hx i⟩, Subtype.ext rfl⟩, ?_⟩
  rintro ⟨y, rfl⟩ i
  exact (y i).2

/-- `Π_v K_v` is open in `Π'_v (G_v, K_v)` (restricted-product topology) when every `K_v` is open:
checks that the topology is Mathlib's restricted-product topology, in which `Π_v K_v` is the
standard open subgroup, and not the subspace topology of `Π_v G_v`.
Catalogue: nt-def-spherical-hecke-algebra-4. -/
theorem isOpen_productSubgroup [∀ i, TopologicalSpace (G i)]
    (hK : ∀ i, IsOpen (K i : Set (G i))) :
    IsOpen (RestrictedProduct.productSubgroup G K : Set (Πʳ i, [G i, K i])) :=
  RestrictedProduct.isOpen_forall_mem hK

/-- Elements of `⊗'_v Ω[G_v//K_v]` are bi-invariant under `Π_v K_v`: catches a definition that
drops bi-invariance (all of `C_c^∞`).
Catalogue: nt-def-spherical-hecke-algebra-4. -/
theorem heckeAlgebra_biinvariant [∀ i, TopologicalSpace (G i)] {Ω : Type*} [CommRing Ω]
    {f : Πʳ i, [G i, K i] → Ω} (hf : f ∈ RestrictedProduct.heckeAlgebra G K Ω)
    {k k' : Πʳ i, [G i, K i]} (hk : ∀ i, k i ∈ K i) (hk' : ∀ i, k' i ∈ K i)
    (x : Πʳ i, [G i, K i]) : f (k * x * k') = f x := by
  obtain ⟨-, hl, hr⟩ := hf
  rw [hr k' hk', hl k hk]

/-- On a one-point restricted product every function is in `⊗'_v Ω[G_v//K_v]`. -/
theorem heckeAlgebra_eq_top_of_subsingleton [∀ i, TopologicalSpace (G i)]
    [Subsingleton (Πʳ i, [G i, K i])] (Ω : Type*) [CommRing Ω] :
    RestrictedProduct.heckeAlgebra G K Ω = ⊤ :=
  eq_top_iff.2 fun f _ => ⟨⟨(Set.toFinite _).isCompact, ⊤,
    by rw [Subgroup.coe_top]; exact isOpen_univ, fun _ _ _ => congrArg f (Subsingleton.elim _ _)⟩,
    fun _ _ _ => congrArg f (Subsingleton.elim _ _),
    fun _ _ _ => congrArg f (Subsingleton.elim _ _)⟩

/-- Degenerate empty index set: the restricted product is one point and `⊗'_v Ω[G_v//K_v] = Ω`,
every function on it: catches a definition that is empty or zero in the degenerate case.
Catalogue: nt-def-spherical-hecke-algebra-4. -/
theorem heckeAlgebra_eq_top_of_isEmpty [IsEmpty ι] [∀ i, TopologicalSpace (G i)] (Ω : Type*)
    [CommRing Ω] : RestrictedProduct.heckeAlgebra G K Ω = ⊤ :=
  haveI : Subsingleton (Πʳ i, [G i, K i]) := ⟨fun _ _ => Subtype.ext (funext isEmptyElim)⟩
  heckeAlgebra_eq_top_of_subsingleton G K Ω

/-- If `Π_v K_v` has an element `k ≠ 1`, the indicator of `{1}` is not in `⊗'_v Ω[G_v//K_v]`
(it is not left `k`-invariant): catches bi-invariance under the trivial subgroup only.
Catalogue: nt-def-spherical-hecke-algebra-4. -/
theorem indicator_one_notMem_heckeAlgebra [∀ i, TopologicalSpace (G i)] (Ω : Type*)
    [CommRing Ω] [Nontrivial Ω] {k : Πʳ i, [G i, K i]} (hk : ∀ i, k i ∈ K i) (hk1 : k ≠ 1) :
    ({1} : Set (Πʳ i, [G i, K i])).indicator (fun _ => (1 : Ω)) ∉
      RestrictedProduct.heckeAlgebra G K Ω := by
  rintro ⟨-, hl, -⟩
  have := hl k hk 1
  rw [mul_one, Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hk1),
    Set.indicator_of_mem (Set.mem_singleton 1)] at this
  exact zero_ne_one this

end Restricted

section GeneralLinear

variable (F : Type) [Field F] [NumberField F]

/-- `-1 ∈ GL_n(𝒪_v)`: catches the trivial subgroup.
Catalogue: nt-def-hecke-algebra-16. -/
theorem neg_one_mem_glIntegral (n : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    (-1 : GL (Fin n) (v.adicCompletion F)) ∈ glIntegral F n v := by
  refine ⟨-1, Units.ext ?_⟩
  change ((-1 : GL (Fin n) (v.adicCompletionIntegers F)).val).map _ = _
  rw [Units.val_neg, Units.val_one, Units.val_neg, Units.val_one, Matrix.map_neg _ (map_neg _),
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- The scalar `π⁻¹` (`π` a uniformiser at `v`) is not in `GL_1(𝒪_v)`: catches `GL_n(F_v)` in
place of `GL_n(𝒪_v)`.
Catalogue: nt-def-hecke-algebra-16. -/
theorem exists_not_mem_glIntegral (v : HeightOneSpectrum (𝓞 F)) :
    ∃ g : GL (Fin 1) (v.adicCompletion F), g ∉ glIntegral F 1 v := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
  set x : v.adicCompletion F := ((π⁻¹ : F) : v.adicCompletion F)
  have hx : Valued.v x = WithZero.exp (1 : ℤ) := by
    rw [v.valuedAdicCompletion_eq_valuation', map_inv₀, hπ, WithZero.exp_neg, inv_inv]
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact WithZero.exp_ne_zero hx.symm
  refine ⟨Matrix.GeneralLinearGroup.scalar _ (Units.mk0 x hx0), ?_⟩
  rintro ⟨g, hg⟩
  have h00 := congrArg (fun h : GL (Fin 1) (v.adicCompletion F) => h 0 0) hg
  simp [Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.coe_scalar] at h00
  have hmem : Valued.v x ≤ 1 := by rw [← h00]; exact (g 0 0).2
  rw [hx, ← WithZero.exp_zero, WithZero.exp_le_exp] at hmem
  omega

/-- `T_{F,S}` is bi-invariant under `Π_{v ∉ S} GL_n(𝒪_v)`: catches a definition without the
`GL_n(𝒪_v)`-invariance.
Catalogue: nt-def-hecke-algebra-16. -/
theorem glHeckeAlgebraAway_biinvariant (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 F)))
    {Ω : Type*} [CommRing Ω] {f} (hf : f ∈ glHeckeAlgebraAway F n S Ω) {k k'}
    (hk : ∀ v, k v ∈ glIntegral F n (Subtype.val v))
    (hk' : ∀ v, k' v ∈ glIntegral F n (Subtype.val v)) (x) : f (k * x * k') = f x :=
  heckeAlgebra_biinvariant _ _ hf hk hk' x

/-- Degenerate `n = 0`: `GL_0` is trivial, so `T_{F,S} = Ω`: every function on the one-point group.
Catalogue: nt-def-hecke-algebra-16. -/
theorem glHeckeAlgebraAway_zero (S : Finset (HeightOneSpectrum (𝓞 F))) (Ω : Type*) [CommRing Ω] :
    glHeckeAlgebraAway F 0 S Ω = ⊤ := by
  have : Subsingleton
      (Πʳ (v : {v // v ∉ S}), [GL (Fin 0) (v.1.adicCompletion F), glIntegral F 0 v.1]) :=
    ⟨fun x y => Subtype.ext (funext fun _ => Subsingleton.elim _ _)⟩
  refine eq_top_iff.2 fun f _ => ⟨⟨(Set.toFinite _).isCompact, ⊤,
    by rw [Subgroup.coe_top]; exact isOpen_univ, fun _ _ _ => congrArg f (Subsingleton.elim _ _)⟩,
    fun _ _ _ => congrArg f (Subsingleton.elim _ _),
    fun _ _ _ => congrArg f (Subsingleton.elim _ _)⟩

/-- For `n ≥ 1` and a finite place `v ∉ S`, the indicator of `{1}` is not in `T_{F,S}`: it is not
invariant under `-1 ∈ Π_{w ∉ S} GL_n(𝒪_w)`. Catches `T_{F,S}` without the `GL_n(𝒪_v)`-invariance.
Catalogue: nt-def-hecke-algebra-16. -/
theorem indicator_one_notMem_glHeckeAlgebraAway (n : ℕ) [NeZero n]
    {S : Finset (HeightOneSpectrum (𝓞 F))} (v : HeightOneSpectrum (𝓞 F)) (hv : v ∉ S)
    (Ω : Type*) [CommRing Ω] [Nontrivial Ω] :
    ({1} : Set (Πʳ (v : {v // v ∉ S}),
      [GL (Fin n) (v.1.adicCompletion F), glIntegral F n v.1])).indicator (fun _ => (1 : Ω)) ∉
      glHeckeAlgebraAway F n S Ω := by
  refine indicator_one_notMem_heckeAlgebra _ _ Ω
    (k := ⟨fun _ => -1, Filter.Eventually.of_forall fun w => neg_one_mem_glIntegral F n w.1⟩)
    (fun w => neg_one_mem_glIntegral F n w.1) fun h => ?_
  have h00 :
      (-1 : GL (Fin n) (v.adicCompletion F)) 0 0 = (1 : GL (Fin n) (v.adicCompletion F)) 0 0 :=
    congrArg (fun x => (x ⟨v, hv⟩ : GL (Fin n) (v.adicCompletion F)) 0 0) h
  simp only [Units.val_neg, Units.val_one, Matrix.neg_apply, Matrix.one_apply_eq] at h00
  have h2 : algebraMap F (v.adicCompletion F) 2 = 0 := by
    rw [map_ofNat]
    linear_combination -h00
  exact two_ne_zero ((map_eq_zero_iff _ (algebraMap F _).injective).1 h2)

end GeneralLinear

section Unramified

variable {K : Type} [Field K] [NumberField K] (G₀ : CommAlgCat.{0} K ⥤ GrpCat.{0})
  [(G₀ ⋙ forget GrpCat).IsCorepresentable]

omit [(G₀ ⋙ forget GrpCat).IsCorepresentable] in
/-- The coordinates of `G₀(K_v)` through one corepresenting object are continuous for the
topology induced through another. -/
theorem induced_coord_le {X₁ X₂ : CommAlgCat.{0} K}
    (e₁ : (G₀ ⋙ forget GrpCat).CorepresentableBy X₁)
    (e₂ : (G₀ ⋙ forget GrpCat).CorepresentableBy X₂) (v : HeightOneSpectrum (𝓞 K)) :
    TopologicalSpace.induced (fun (g : G₀.obj (.of K (v.adicCompletion K))) (a : X₁) =>
      (show v.adicCompletion K from (e₁.homEquiv.symm g).hom a)) inferInstance ≤
    TopologicalSpace.induced (fun (g : G₀.obj (.of K (v.adicCompletion K))) (a : X₂) =>
      (show v.adicCompletion K from (e₂.homEquiv.symm g).hom a)) inferInstance := by
  set t : X₂ ⟶ X₁ := e₂.homEquiv.symm (e₁.homEquiv (𝟙 X₁))
  have ht (g : G₀.obj (.of K (v.adicCompletion K))) :
      e₂.homEquiv.symm g = t ≫ e₁.homEquiv.symm g := by
    apply e₂.homEquiv.injective
    rw [e₂.homEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← e₁.homEquiv_comp,
      Category.id_comp, Equiv.apply_symm_apply]
  let _ : TopologicalSpace (G₀.obj (.of K (v.adicCompletion K))) :=
    .induced (fun g (a : X₁) => (show v.adicCompletion K from (e₁.homEquiv.symm g).hom a))
      inferInstance
  refine continuous_iff_le_induced.1 (continuous_pi fun a => ?_)
  simp only [ht, CommAlgCat.hom_comp, AlgHom.comp_apply]
  exact (continuous_apply (t.hom a)).comp continuous_induced_dom

/-- The topology of `G₀(K_v)` does not depend on the corepresenting object: any `X` with
`G₀ = Hom_K(X, -)` induces the same topology from `K_v^X`. Catches a topology tied to the chosen
coordinates (e.g. one coordinate only, or a non-product topology on `K_v^{K[G₀]}`).
Catalogue: nt-def-spherical-hecke-algebra-4. -/
theorem localTopology_eq_induced (v : HeightOneSpectrum (𝓞 K)) {X : CommAlgCat.{0} K}
    (e : (G₀ ⋙ forget GrpCat).CorepresentableBy X) :
    AlgebraicGroup.localTopology G₀ v =
      .induced (fun (g : G₀.obj (.of K (v.adicCompletion K))) (a : X) =>
        (show v.adicCompletion K from (e.homEquiv.symm g).hom a)) inferInstance :=
  le_antisymm (induced_coord_le G₀ _ e v) (induced_coord_le G₀ e _ v)

attribute [local instance] AlgebraicGroup.localTopology

/-- `G₀(K_v)` is Hausdorff: the coordinate map into `K_v^{K[G₀]}` is injective and continuous.
Catches the indiscrete topology and any topology coarser than the coordinate one.
Catalogue: nt-def-spherical-hecke-algebra-4. -/
theorem t2Space_localTopology (v : HeightOneSpectrum (𝓞 K)) :
    T2Space (G₀.obj (.of K (v.adicCompletion K))) :=
  T2Space.of_injective_continuous (fun _ _ hgh =>
    (G₀ ⋙ forget GrpCat).corepresentableBy.homEquiv.symm.injective
      (CommAlgCat.hom_ext (AlgHom.ext fun a => congrFun hgh a))) continuous_induced_dom

/-- The coordinate functions `g ↦ g(a)`, `a ∈ K[G₀]`, are continuous on `G₀(K_v)`: catches the
indiscrete topology.
Catalogue: nt-def-spherical-hecke-algebra-4. -/
theorem continuous_localTopology_coord (v : HeightOneSpectrum (𝓞 K))
    (a : (G₀ ⋙ forget GrpCat).coreprX) :
    Continuous fun g : G₀.obj (.of K (v.adicCompletion K)) => (show v.adicCompletion K from
      ((G₀ ⋙ forget GrpCat).corepresentableBy.homEquiv.symm g).hom a) :=
  (continuous_apply a).comp continuous_induced_dom

/-- `T_{K^{S+}}` is bi-invariant under `Π_{v ∉ S+} K_v`: catches a definition without the
`K_v`-invariance.
Catalogue: nt-def-spherical-hecke-algebra-4. -/
theorem unramifiedHeckeAlgebra_biinvariant (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Kv : ∀ v : {v // v ∉ S}, Subgroup (G₀.obj (.of K (v.1.adicCompletion K))))
    {Ω : Type*} [CommRing Ω] {f} (hf : f ∈ AlgebraicGroup.unramifiedHeckeAlgebra G₀ S Kv Ω)
    {k k'} (hk : ∀ v, k v ∈ Kv v) (hk' : ∀ v, k' v ∈ Kv v) (x) : f (k * x * k') = f x :=
  heckeAlgebra_biinvariant _ _ hf hk hk' x

/-- If `Π_{v ∉ S+} K_v` has an element `k ≠ 1`, the indicator of `{1}` is not in `T_{K^{S+}}`:
catches a definition without the `K_v`-invariance.
Catalogue: nt-def-spherical-hecke-algebra-4. -/
theorem indicator_one_notMem_unramifiedHeckeAlgebra (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Kv : ∀ v : {v // v ∉ S}, Subgroup (G₀.obj (.of K (v.1.adicCompletion K))))
    (Ω : Type*) [CommRing Ω] [Nontrivial Ω]
    {k : Πʳ v, [G₀.obj (.of K (v.1.adicCompletion K)), Kv v]} (hk : ∀ v, k v ∈ Kv v)
    (hk1 : k ≠ 1) :
    ({1} : Set _).indicator (fun _ => (1 : Ω)) ∉ AlgebraicGroup.unramifiedHeckeAlgebra G₀ S Kv Ω :=
  indicator_one_notMem_heckeAlgebra _ Kv Ω hk hk1

end Unramified

section Satake

variable {G : Type*} [Group G] (K M N : Subgroup G) {Ω : Type*} [CommRing Ω]

/-- For `N = 1` (`P = M`) the Satake transform is restriction to `M`: catches a transform that
forgets `m` or translates on the wrong side.
Catalogue: nt-con-satake-transform. -/
theorem satakeTransform_bot (f : G → Ω) (m : M) : K.satakeTransform M ⊥ f m = f m := by
  unfold Subgroup.satakeTransform
  rw [finsum_eq_single _ (QuotientGroup.mk 1 : (⊥ : Subgroup G) ⧸ K.subgroupOf ⊥)]
  · rw [Subgroup.mem_bot.mp
      (QuotientGroup.mk 1 : (⊥ : Subgroup G) ⧸ K.subgroupOf ⊥).out.2, mul_one]
  · intro y hy
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective y
    exact absurd (by rw [show z = 1 from Subtype.ext (Subgroup.mem_bot.mp z.2)]) hy

/-- `S(1_K)(m) = 1` for `m ∈ K ∩ M`: checks `vol(K ∩ N) = 1` (the counting measure on `N` gives
`|K ∩ N|`, and a missing `K ∩ N`-quotient is not well defined).
Catalogue: nt-con-satake-transform. -/
theorem satakeTransform_indicator_of_mem (m : M) (hm : (m : G) ∈ K) :
    K.satakeTransform M N ((K : Set G).indicator (1 : G → Ω)) m = 1 := by
  unfold Subgroup.satakeTransform
  rw [finsum_eq_single _ (QuotientGroup.mk 1 : N ⧸ K.subgroupOf N)]
  · obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (K.subgroupOf N) (1 : N)
    have : (((QuotientGroup.mk 1 : N ⧸ K.subgroupOf N).out : N) : G) ∈ K := by
      rw [hh, one_mul]; exact h.2
    rw [Set.indicator_of_mem (show (m : G) * _ ∈ (K : Set G) from K.mul_mem hm this),
      Pi.one_apply]
  · intro y hy
    have hy' : ((y.out : N) : G) ∉ K := fun hk => hy (by
      rw [← QuotientGroup.out_eq' y, QuotientGroup.eq, mul_one, Subgroup.mem_subgroupOf]
      exact K.inv_mem hk)
    rw [Set.indicator_of_notMem fun h => hy' (by simpa using K.mul_mem (K.inv_mem hm) h)]

end Satake

section Poly

variable {R : Type*} [CommRing R] (s : Rˣ)

/-- For `n = 1`: `P_v(X) = 1 - q_v x X` (`q_v = s²`): catches a sign error and a wrong power
`q_v^{i(n+1)/2}`.
Catalogue: nt-def-local-hecke-polynomials-p-v-p-v-dual-and-the-combined-polyno. -/
theorem localHecke_singleton (a : Rˣ) :
    localHecke s {a} = 1 - C ((s : R) ^ 2 * a) * X := by
  simp [Polynomial.localHecke, Finset.sum_range_succ, Multiset.esymm, Multiset.powersetCard_one,
    Multiset.powersetCard_zero_left]
  ring

/-- For `n = 2`: `P_v(X) = (1 - q_v^{3/2} a X)(1 - q_v^{3/2} b X)`: the zeroes are
`q_v^{-3/2} x_i^{-1}`.
Catalogue: nt-def-local-hecke-polynomials-p-v-p-v-dual-and-the-combined-polyno. -/
theorem localHecke_pair (a b : Rˣ) :
    localHecke s {a, b} = (1 - C ((s : R) ^ 3 * a) * X) * (1 - C ((s : R) ^ 3 * b) * X) := by
  simp [Polynomial.localHecke, Finset.sum_range_succ, Multiset.esymm,
    Multiset.powersetCard_zero_left, Multiset.powersetCard_one]
  ring

/-- Case `n = 1`: `P_v^∨(X) = 1 - q_v^{-1} x^{-1} X`, whose zero is the inverse of that of
`P_v`: catches `q_v^{+i(n+1)/2}` and a missing `1/T_{n,v}`.
Catalogue: nt-def-local-hecke-polynomials-p-v-p-v-dual-and-the-combined-polyno. -/
theorem localHeckeDual_singleton (a : Rˣ) :
    localHeckeDual s {a} = 1 - C (((s⁻¹ : Rˣ) : R) ^ 2 * ((a⁻¹ : Rˣ) : R)) * X := by
  simp [Polynomial.localHeckeDual, Finset.sum_range_succ, Multiset.esymm,
    Multiset.powersetCard_one, Multiset.powersetCard_zero_left]
  rw [← C_mul, Units.mul_inv, C_1]
  ring

/-- Degenerate `n = 0` (`GL_0`, no parameters), totally real case: `P̃_v(X) = 1 - X`.
Catalogue: nt-def-local-hecke-polynomials-p-v-p-v-dual-and-the-combined-polyno. -/
theorem combinedHeckeReal_zero : combinedHeckeReal s 0 = 1 - X := by
  simp [Polynomial.combinedHeckeReal, Polynomial.localHecke, Polynomial.localHeckeDual,
    Multiset.esymm, Multiset.powersetCard_zero_left]

/-- Case `n = 1`, totally real: `P̃_v(X) = (1 - X)(1 - q_v a X)(1 - q_v^{-1} a^{-1} X)`:
catches a missing factor `1 - X` or `P_v^∨` (its zero is inverse to that of `P_v`).
Catalogue: nt-def-local-hecke-polynomials-p-v-p-v-dual-and-the-combined-polyno. -/
theorem combinedHeckeReal_singleton (a : Rˣ) :
    combinedHeckeReal s {a} = (1 - X) * (1 - C ((s : R) ^ 2 * a) * X) *
      (1 - C (((s⁻¹ : Rˣ) : R) ^ 2 * ((a⁻¹ : Rˣ) : R)) * X) := by
  rw [Polynomial.combinedHeckeReal, localHecke_singleton, localHeckeDual_singleton]

/-- For `n = 1`, CM case: `P̃_v(X) = (1 - q_v a X)(1 - b^{-1} X)` for parameters `a` at `v` and
`b` at `v^c`: the substitution `X ↦ q_v X` cancels `q_v^{-1}`. Catches a missing `q_v X`.
Catalogue: nt-def-local-hecke-polynomials-p-v-p-v-dual-and-the-combined-polyno. -/
theorem combinedHeckeCM_singleton (a b : Rˣ) :
    combinedHeckeCM s {a} {b} =
      (1 - C ((s : R) ^ 2 * a) * X) * (1 - C ((b⁻¹ : Rˣ) : R) * X) := by
  rw [Polynomial.combinedHeckeCM, localHecke_singleton, localHeckeDual_singleton]
  congr 1
  have hs : ((s⁻¹ : Rˣ) : R) ^ 2 * (s : R) ^ 2 = 1 := by
    rw [← mul_pow, Units.inv_mul, one_pow]
  simp only [sub_comp, one_comp, mul_comp, C_comp, X_comp]
  rw [← mul_assoc, ← C_mul]
  congr 3
  linear_combination ((b⁻¹ : Rˣ) : R) * hs

/-- Degenerate `n = 0` (no parameters at `v` or `v^c`), CM case: `P̃_v(X) = 1`. Catches a factor
`1 - X` carried over from the totally real case.
Catalogue: nt-def-local-hecke-polynomials-p-v-p-v-dual-and-the-combined-polyno. -/
theorem combinedHeckeCM_zero : combinedHeckeCM s 0 0 = 1 := by
  simp [Polynomial.combinedHeckeCM, Polynomial.localHecke, Polynomial.localHeckeDual,
    Multiset.esymm, Multiset.powersetCard_zero_left]

end Poly

section Setup

variable (F : Type) [Field F] [NumberField F]

/-- `ℚ` is not CM (it has a real place). -/
theorem not_isCMField_rat : ¬ IsCMField ℚ := fun h =>
  InfinitePlace.not_isReal_iff_isComplex.mpr
    (h.to_isTotallyComplex.isComplex (InfinitePlace.mk (Rat.castHom ℂ)))
    (IsTotallyReal.isReal (InfinitePlace.mk (Rat.castHom ℂ)))

/-- For `F` CM, `c` is Mathlib's complex conjugation: catches `c = id` throughout.
Catalogue: nt-con-standing-group-theoretic-setup-for-galois-representations-at. -/
theorem conjPlus_eq_complexConj [IsCMField F] : conjPlus F = IsCMField.complexConj F := by
  unfold conjPlus
  rw [dif_pos ‹_›]

/-- For `F = ℚ` (totally real), `c = id`.
Catalogue: nt-con-standing-group-theoretic-setup-for-galois-representations-at. -/
theorem conjPlus_rat : conjPlus ℚ = AlgEquiv.refl := by
  unfold conjPlus
  rw [dif_neg not_isCMField_rat]

variable {F} (n : ℕ) (A : Type) [CommRing A] [Algebra (maximalRealSubfield F) A]

/-- A scalar `x` with `c(x) x = 1` lies in `G₀(A)` (e.g. `x = i` for `F = ℚ(i)`): catches
`Sp_{2n}` over `F` in place of the unitary group (no conjugation).
Catalogue: nt-con-standing-group-theoretic-setup-for-galois-representations-at. -/
theorem scalar_mem_symplecticUnitaryGroup (x : (F ⊗[maximalRealSubfield F] A)ˣ)
    (hx : Algebra.TensorProduct.map (conjPlus F).toAlgHom (AlgHom.id (maximalRealSubfield F) A)
      x * x = 1) :
    Matrix.GeneralLinearGroup.scalar (Fin n ⊕ Fin n) x ∈ symplecticUnitaryGroup F n A := by
  change ((Matrix.GeneralLinearGroup.scalar (Fin n ⊕ Fin n) x).val.map _)ᵀ * _ * _ = _
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_map (map_zero _), Matrix.diagonal_transpose]
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  linear_combination (Matrix.J (Fin n) (F ⊗[maximalRealSubfield F] A) i j) * hx

/-- A Siegel-Levi torus element `diag(t, …, t, t', …, t')` with `c(t) t' = c(t') t = 1` lies in
`G₀(A)`: catches the form `1` in place of `J` (an orthogonal/unitary group of the identity).
Catalogue: nt-con-standing-group-theoretic-setup-for-galois-representations-at. -/
theorem diagonal_mem_symplecticUnitaryGroup (t t' : F ⊗[maximalRealSubfield F] A)
    (g : GL (Fin n ⊕ Fin n) (F ⊗[maximalRealSubfield F] A))
    (hg : g.val = Matrix.diagonal (Sum.elim (fun _ => t) fun _ => t'))
    (h : Algebra.TensorProduct.map (conjPlus F).toAlgHom (AlgHom.id (maximalRealSubfield F) A)
      t * t' = 1)
    (h' : Algebra.TensorProduct.map (conjPlus F).toAlgHom (AlgHom.id (maximalRealSubfield F) A)
      t' * t = 1) :
    g ∈ symplecticUnitaryGroup F n A := by
  change (g.val.map _)ᵀ * _ * _ = _
  rw [hg, Matrix.diagonal_map (map_zero _), Matrix.diagonal_transpose]
  ext (i | i) (j | j) <;>
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.J, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Sum.elim_inl, Sum.elim_inr, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply,
      mul_zero, zero_mul] <;>
    split_ifs <;> simp only [mul_neg, neg_mul, mul_one, mul_zero, zero_mul, neg_zero] <;>
    first | rfl | linear_combination -h | linear_combination h'

/-- For `F = ℚ` (so `c = id`), `G₀(B)` is `Sp_{2n}`: `g ∈ G₀(B) ↔ gᵀ J g = J`. Catches a carrier
without the defining equation (all of `GL_{2n}`), which makes the right side redundant.
Catalogue: nt-con-standing-group-theoretic-setup-for-galois-representations-at. -/
theorem symplecticUnitaryGroup_rat_iff (B : Type) [CommRing B]
    [Algebra (maximalRealSubfield ℚ) B] (g : GL (Fin n ⊕ Fin n) (ℚ ⊗[maximalRealSubfield ℚ] B)) :
    g ∈ symplecticUnitaryGroup ℚ n B ↔
      g.valᵀ * Matrix.J (Fin n) _ * g.val = Matrix.J (Fin n) _ := by
  change (g.val.map _)ᵀ * _ * _ = _ ↔ _
  rw [conjPlus_rat, AlgEquiv.refl_toAlgHom, Algebra.TensorProduct.map_id]
  exact Iff.rfl

/-- The scalar `2` is not in `G₀(ℚ) = Sp_2(ℚ)` (`F = ℚ`, `n = 1`), since `2ᵀ J 2 = 4 J ≠ J`: catches
a carrier without the defining equation (all of `GL_{2n}(F ⊗_{F⁺} A)`).
Catalogue: nt-con-standing-group-theoretic-setup-for-galois-representations-at. -/
theorem scalar_two_notMem_symplecticUnitaryGroup :
    Matrix.GeneralLinearGroup.scalar (Fin 1 ⊕ Fin 1)
        (Units.map (algebraMap (maximalRealSubfield ℚ) (ℚ ⊗[maximalRealSubfield ℚ] ℚ)).toMonoidHom
          (Units.mk0 2 two_ne_zero)) ∉ symplecticUnitaryGroup ℚ 1 ℚ := by
  rw [symplecticUnitaryGroup_rat_iff]
  intro h
  have h' := congrArg (fun M => Algebra.TensorProduct.lmul' (maximalRealSubfield ℚ) (S := ℚ)
    (M (Sum.inl 0) (Sum.inr 0))) h
  simp [Matrix.J, Matrix.GeneralLinearGroup.coe_scalar] at h'
  rw [map_ofNat] at h'
  norm_num at h'

/-- `F = ℚ` (totally real): `H₀ = GL_{2n+1}`.
Catalogue: nt-con-standing-group-theoretic-setup-for-galois-representations-at. -/
theorem endoscopicRank_rat : endoscopicRank ℚ n = 2 * n + 1 := by
  unfold endoscopicRank
  rw [if_neg not_isCMField_rat]

/-- `F` CM: `H₀ = GL_{2n}`.
Catalogue: nt-con-standing-group-theoretic-setup-for-galois-representations-at. -/
theorem endoscopicRank_of_isCMField (F : Type) [Field F] [NumberField F] [IsCMField F] :
    endoscopicRank F n = 2 * n := by
  unfold endoscopicRank
  rw [if_pos ‹_›]

/-- `symplecticUnitaryGroupFunctor` sends the scalar member `x` of `G₀(A)` to the scalar
`(1 ⊗ f)(x)` of `G₀(B)`: catches maps through `c ⊗ f`, trivial maps, and an object functor other
than `A ↦ G₀(A)`.
Catalogue: nt-con-standing-group-theoretic-setup-for-galois-representations-at. -/
theorem symplecticUnitaryGroupFunctor_map_scalar {A B : CommAlgCat.{0} (maximalRealSubfield F)}
    (f : A ⟶ B) (x : (F ⊗[maximalRealSubfield F] A)ˣ)
    (hx : Algebra.TensorProduct.map (conjPlus F).toAlgHom (AlgHom.id (maximalRealSubfield F) A)
      x * x = 1) :
    (((symplecticUnitaryGroupFunctor F n).map f).hom
        ⟨_, scalar_mem_symplecticUnitaryGroup n A x hx⟩ : symplecticUnitaryGroup F n B).val =
      Matrix.GeneralLinearGroup.scalar _ (Units.map
        (Algebra.TensorProduct.map (AlgHom.id (maximalRealSubfield F) F) f.hom).toMonoidHom x) := by
  ext i j
  change ((Matrix.GeneralLinearGroup.scalar (Fin n ⊕ Fin n) x : Matrix _ _ _).map
    (Algebra.TensorProduct.map (AlgHom.id (maximalRealSubfield F) F) f.hom)) i j = _
  simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.map_apply,
    Matrix.diagonal_apply, AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe,
    AlgHom.toRingHom_toMonoidHom, Units.coe_map, MonoidHom.coe_coe]
  split_ifs <;> simp only [map_zero]

/-- `G₀(B) ⊆ GL_0` is trivial for `n = 0`. -/
instance subsingleton_symplecticUnitaryGroup_zero (B : Type) [CommRing B]
    [Algebra (maximalRealSubfield F) B] : Subsingleton (symplecticUnitaryGroup F 0 B) :=
  ⟨fun _ _ => Subtype.ext (Units.ext (Subsingleton.elim _ _))⟩

/-- For `n = 0` the functor `G₀` is corepresented by `F⁺`. -/
def symplecticUnitaryGroupFunctorZeroCorepresentableBy :
    (symplecticUnitaryGroupFunctor F 0 ⋙ forget GrpCat).CorepresentableBy
      (CommAlgCat.of _ (maximalRealSubfield F)) where
  homEquiv {Y} :=
    { toFun _ := (1 : symplecticUnitaryGroup F 0 Y)
      invFun _ := CommAlgCat.ofHom (Algebra.ofId _ Y)
      left_inv _ := CommAlgCat.hom_ext (Subsingleton.elim _ _)
      right_inv _ := Subsingleton.elim (α := symplecticUnitaryGroup F 0 Y) _ _ }
  homEquiv_comp _ _ := Subsingleton.elim (α := symplecticUnitaryGroup F 0 _) _ _

instance : (symplecticUnitaryGroupFunctor F 0 ⋙ forget GrpCat).IsCorepresentable :=
  symplecticUnitaryGroupFunctorZeroCorepresentableBy.isCorepresentable

attribute [local instance] AlgebraicGroup.localTopology

/-- `T_{K^{S+}}` instantiated at the source's `G₀` over `F⁺`, degenerate `n = 0` (where `G₀` is
trivial, corepresented by `F⁺`): every function on the one-point restricted product. Catches an empty or zero
algebra in the degenerate case.
Catalogue: nt-def-spherical-hecke-algebra-4. -/
theorem unramifiedHeckeAlgebra_symplecticUnitaryGroupFunctor_zero
    (S : Finset (HeightOneSpectrum (𝓞 (maximalRealSubfield F))))
    (Kv : ∀ v : {v // v ∉ S}, Subgroup ((symplecticUnitaryGroupFunctor F 0).obj
      (.of _ (v.1.adicCompletion (maximalRealSubfield F)))))
    (Ω : Type*) [CommRing Ω] :
    AlgebraicGroup.unramifiedHeckeAlgebra (symplecticUnitaryGroupFunctor F 0) S Kv Ω = ⊤ :=
  haveI : Subsingleton (Πʳ v, [(symplecticUnitaryGroupFunctor F 0).obj
      (.of _ (v.1.adicCompletion (maximalRealSubfield F))), Kv v]) :=
    ⟨fun _ _ => Subtype.ext (funext fun _ => Subsingleton.elim
      (α := symplecticUnitaryGroup F 0 _) _ _)⟩
  heckeAlgebra_eq_top_of_subsingleton _ Kv Ω

end Setup

section Regular

/-- The infinitesimal character of `GL_2(ℝ)` over `ℚ` with eigenvalues `a, b`. -/
def glTwoChar (a b : ℂ) : GLnInfinitesimalCharacter ℚ 2 := ⟨fun _ => {a, b}, fun _ => by simp⟩

/-- A repeated eigenvalue `(0, 0)` is not regular: catches a definition without regularity.
Catalogue: nt-def-regular-l-algebraic-automorphic-representation. -/
theorem not_isRegularLAlgebraic_repeated : ¬ (glTwoChar 0 0).IsRegularLAlgebraic := fun h => by
  have := h.2 (Rat.castHom ℂ)
  simp [glTwoChar] at this

/-- `(1/2, -1/2)` (the trivial representation of `GL_2`) is regular but not L-algebraic: catches a
definition that drops L-algebraicity.
Catalogue: nt-def-regular-l-algebraic-automorphic-representation. -/
theorem not_isRegularLAlgebraic_half : ¬ (glTwoChar (1 / 2) (-1 / 2)).IsRegularLAlgebraic :=
  fun h => by
  obtain ⟨m, hm⟩ := h.1 (Rat.castHom ℂ) (1 / 2) (by simp [glTwoChar])
  have h2 : ((2 * m : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; rw [hm]; norm_num
  have := Int.cast_injective h2
  omega

/-- `(0, 1)` is regular L-algebraic: catches a definition that is never satisfied.
Catalogue: nt-def-regular-l-algebraic-automorphic-representation. -/
theorem isRegularLAlgebraic_zero_one : (glTwoChar 0 1).IsRegularLAlgebraic :=
  ⟨fun _ z hz => by
    simp only [glTwoChar, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩], fun _ => by simp [glTwoChar]⟩

end Regular

end
