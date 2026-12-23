/-
Tests for the intersection form of an oriented manifold that need not be compact.
-/
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.Links2.FundamentalCycle
import Canon.Lemmas.RelativeCohomology.CupComm
import Canon.Published2.CohomologyWithSupports.IntersectionForm
import Canon.TopManifold.Signature.Sanity

/-!
# Tests for the intersection form

* The form does not depend on the choices and is `(-1)^k`-symmetric; the opposite orientation has
  the opposite form.
* On a closed manifold it is the pairing of the cup product with the fundamental class, the form
  whose signature is the signature of the manifold.
* It is computed for discrete spaces and for the torus, and it is not zero for the complex
  projective plane.
-/

namespace Published2.CohomologyWithSupports.IntersectionFormSanity

universe u w

open AlgebraicTopology Published3 Published3.CompactSupport Set TopologicalSpace

section General

variable {R : Type w} [CommRing R] {k : ℕ} {M : Type u} [TopologicalSpace M]
  {hM : Topology.IsNManifold (k + k) M} {μ : TopManifold.ROrientation ℤ (k + k) M}

/-- Value. The form is the value of the cup product of two cocycles on every fundamental chain of
every compact set outside which one of them vanishes. -/
theorem intersectionForm_eq {x y : LinearMap.range (CompactSupport.toCohomology (X := M) R R k)}
    {φ ψ : singularCocyclesB R M R k} (hφ : Submodule.Quotient.mk φ = x.1)
    (hψ : Submodule.Quotient.mk ψ = y.1) {K : Set M} (hK : IsCompact K)
    (hφψ : φ.1 ∈ relativeCochains R M R Kᶜ k ∨ ψ.1 ∈ relativeCochains R M R Kᶜ k)
    {z : singularChain M (k + k)} (hz : IsFundamentalChain μ K z) :
    intersectionForm hM μ x y =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) k k φ.1 ψ.1) z :=
  (exists_isIntersectionNumber hM μ x y).choose_spec.eq_linearCombination hM hφ hψ hK hφψ hz

/-- Link. The form is the pairing of cohomology with cohomology with compact supports.  It does not
depend on the class with compact support that is taken for the second argument. -/
theorem intersectionForm_eq_of_toCohomology_eq
    {β : singularCohomologyB R M R k →ₗ[R] compactSupportCohomology R M R k →ₗ[R] R}
    (hβ : IsCupPairing μ β) {x y : LinearMap.range (CompactSupport.toCohomology (X := M) R R k)}
    {b : compactSupportCohomology R M R k} (hb : CompactSupport.toCohomology R R k b = y.1) :
    intersectionForm hM μ x y = β x.1 b := by
  obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ x.1
  obtain ⟨K, c, rfl⟩ := compactSupportCohomology.exists_eq_ι k b
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨z, hz⟩ := FundamentalChain.exists_chain hM μ K.isCompact
  rw [toCohomology_ι_mk] at hb
  rw [intersectionForm_eq hφ hb K.isCompact (Or.inr ψ.2.1) hz, ← hφ]
  exact (hβ K z hz φ ψ).symm

/-- Two classes in the image are those of cocycles that vanish outside one compact set, which has a
fundamental chain. -/
theorem exists_data (hM : Topology.IsNManifold (k + k) M)
    (μ : TopManifold.ROrientation ℤ (k + k) M)
    (x y : LinearMap.range (CompactSupport.toCohomology (X := M) R R k)) :
    ∃ (K : Set M) (φ ψ : singularCocyclesB R M R k) (z : singularChain M (k + k)),
      IsCompact K ∧ φ.1 ∈ relativeCocycles R M R Kᶜ k ∧ ψ.1 ∈ relativeCocycles R M R Kᶜ k ∧
        Submodule.Quotient.mk φ = x.1 ∧ Submodule.Quotient.mk ψ = y.1 ∧
          IsFundamentalChain μ K z := by
  obtain ⟨c, K, φ, ψ, z, hK, hφ, hψ, hx, hy, hz, -⟩ := exists_isIntersectionNumber hM μ x y
  exact ⟨K, φ, ψ, z, hK, ⟨hφ, φ.2⟩, ⟨hψ, ψ.2⟩, hx, hy, hz⟩

/-- Property. Exchanging the two classes multiplies the form by `(-1)^k`. -/
theorem intersectionForm_comm (x y : LinearMap.range (CompactSupport.toCohomology (X := M) R R k)) :
    intersectionForm hM μ x y = (-1) ^ k * intersectionForm hM μ y x := by
  obtain ⟨K, φ, ψ, z, hK, hφ, hψ, hx, hy, hz⟩ := exists_data hM μ x y
  rw [intersectionForm_eq hx hy hK (Or.inl hφ.1) hz, intersectionForm_eq hy hx hK (Or.inl hψ.1) hz]
  have h := FundamentalChain.linearCombination_eq_zero_of_mem_relativeCoboundaries
    (cochainCup_sub_mem_relativeCoboundaries (LinearMap.mul R R) hφ hψ) hz.1
  have hflip : (LinearMap.mul R R).flip = LinearMap.mul R R :=
    LinearMap.ext₂ fun a b => mul_comm b a
  rw [linearCombination_sub_cochain, hflip, linearCombination_smul_cochain, sub_eq_zero] at h
  rw [h, zsmul_eq_mul]
  rcases Nat.even_or_odd k with hk | hk
  · simp [hk.neg_one_pow, (hk.mul_right k).neg_one_pow]
  · simp [hk.neg_one_pow, (hk.mul hk).neg_one_pow]

/-- Property. For even `k` the intersection form is symmetric. -/
theorem intersectionForm_isSymm (hk : Even k) :
    LinearMap.BilinForm.IsSymm (intersectionForm (R := R) hM μ) :=
  ⟨fun x y => by rw [intersectionForm_comm, hk.neg_one_pow, one_mul]⟩

/-- Property. For odd `k` the intersection form is antisymmetric. -/
theorem intersectionForm_eq_neg (hk : Odd k)
    (x y : LinearMap.range (CompactSupport.toCohomology (X := M) R R k)) :
    intersectionForm hM μ x y = -intersectionForm hM μ y x := by
  rw [intersectionForm_comm, hk.neg_one_pow, neg_one_mul]

/-- Property. The opposite orientation has the opposite intersection form. -/
theorem intersectionForm_neg {ν : TopManifold.ROrientation ℤ (k + k) M}
    (h : ∀ p, (ν.toFun p).val = -(μ.toFun p).val)
    (x y : LinearMap.range (CompactSupport.toCohomology (X := M) R R k)) :
    intersectionForm hM ν x y = -intersectionForm hM μ x y := by
  obtain ⟨K, φ, ψ, z, hK, hφ, hψ, hx, hy, hz⟩ := exists_data hM μ x y
  have hz' : IsFundamentalChain ν K (-z) := by
    refine ⟨?_, fun p hp => ?_⟩
    · rw [map_neg]
      exact Submodule.neg_mem _ hz.1
    · have hb : singularChainBoundary M (k + k) z ∈ singularChainsIn M {p}ᶜ (k + k - 1) :=
        singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 hp)) _ hz.1
      rw [← neg_one_zsmul, relChainClass_zsmul hb, hz.2 p hp, h p, neg_one_zsmul]
  rw [intersectionForm_eq hx hy hK (Or.inl hφ.1) hz, intersectionForm_eq hx hy hK (Or.inl hφ.1) hz',
    map_neg]

end General

section Closed

variable {k n : ℕ} {M : Type} [TopologicalSpace M]

/-- Link. A chain is a fundamental cycle of the space exactly when it is a fundamental chain of the
whole space for some orientation. -/
theorem isFundamentalCycle_iff {z : singularChain M n} :
    TopManifold.IsFundamentalCycle z ↔
      ∃ μ : TopManifold.ROrientation ℤ n M, IsFundamentalChain μ univ z := by
  rw [FundamentalChain.isFundamentalCycle_iff]
  constructor
  · rintro ⟨hb, μ, hμ⟩
    refine ⟨μ, ?_, fun x _ => hμ x⟩
    rw [hb]
    exact Submodule.zero_mem _
  · rintro ⟨μ, hb, hμ⟩
    refine ⟨?_, μ, fun x => hμ x trivial⟩
    refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun σ hσ => ?_)
    exact (mem_singularChainsIn_iff _).1 hb σ hσ (stdSimplex.vertex 0) trivial

section Compact

variable {R : Type w} [CommRing R] {k : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M]

omit [CompactSpace M] in
theorem mem_relativeCochains_univ (φ : singularCochain M R k) :
    φ ∈ relativeCochains R M R (univ : Set M)ᶜ k :=
  mem_relativeCochains_iff_forall.2 fun _ h => (h (stdSimplex.vertex 0) trivial).elim

/-- Property. For a compact manifold the form is defined on the whole cohomology group. -/
theorem range_eq_top : LinearMap.range (CompactSupport.toCohomology (X := M) R R k) = ⊤ := by
  refine eq_top_iff.2 fun x _ => mem_range_toCohomology_iff.2 ⟨univ, isCompact_univ, ?_⟩
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨φ, mem_relativeCochains_univ φ.1, rfl⟩

/-- Value. On a compact manifold the form is the value of the cup product on a fundamental cycle. -/
theorem intersectionForm_eq_of_compactSpace {hM : Topology.IsNManifold (k + k) M}
    {μ : TopManifold.ROrientation ℤ (k + k) M} {z : singularChain M (k + k)}
    (hz : IsFundamentalChain μ univ z)
    {x y : LinearMap.range (CompactSupport.toCohomology (X := M) R R k)}
    {φ ψ : singularCocyclesB R M R k} (hφ : Submodule.Quotient.mk φ = x.1)
    (hψ : Submodule.Quotient.mk ψ = y.1) :
    intersectionForm hM μ x y =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) k k φ.1 ψ.1) z :=
  intersectionForm_eq hφ hψ isCompact_univ (Or.inl (mem_relativeCochains_univ φ.1)) hz

end Compact

/-- Link. For a closed smooth manifold `M` the form is the cup product pairing of `M`. -/
theorem intersectionForm_eq_of_isCupPairing {R : Type*} [CommRing R]
    {M : BordismB.ClosedOrientedManifold (k + k)} {hM : Topology.IsNManifold (k + k) M.carrier}
    {β : LinearMap.BilinForm R (singularCohomologyB R M.carrier R k)} (hβ : M.IsCupPairing R β)
    {μ : TopManifold.ROrientation ℤ (k + k) M.carrier} {z : singularChain M.carrier (k + k)}
    (hz : Manifold.IsFundamentalCycle M.orientation z) (hμ : IsFundamentalChain μ univ z)
    (x y : LinearMap.range (CompactSupport.toCohomology (X := M.carrier) R R k)) :
    intersectionForm hM μ x y = β x.1 y.1 := by
  obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ x.1
  obtain ⟨ψ, hψ⟩ := Submodule.Quotient.mk_surjective _ y.1
  rw [intersectionForm_eq_of_compactSpace hμ hφ hψ, ← hφ, ← hψ, hβ.apply_mk_mk hz]

theorem isNManifold_carrier (M : BordismB.ClosedOrientedManifold n) :
    Topology.IsNManifold n M.carrier :=
  ⟨inferInstance, fun x =>
    exists_homeomorph_euclideanSpace_of_mem_source (mem_chart_source (EuclideanSpace ℝ (Fin n)) x)⟩

/-- Value. On the torus `ℝ² / ℤ²`, with the orientation of its standard fundamental cycle, the form
is `1` on the two winding classes in one order and `-1` in the other. -/
theorem intersectionForm_flatTorus {R : Type*} [CommRing R]
    {hM : Topology.IsNManifold (1 + 1) (Manifold.FlatTorus 2)}
    {μ : TopManifold.ROrientation ℤ (1 + 1) (Manifold.FlatTorus 2)}
    (hμ : IsFundamentalChain μ univ Manifold.FlatTorus.fundamentalCycle)
    {x y : LinearMap.range (CompactSupport.toCohomology (X := Manifold.FlatTorus 2) R R 1)}
    (hx : x.1 = Manifold.FlatTorus.windingClassOne R)
    (hy : y.1 = Manifold.FlatTorus.windingClassTwo R) :
    intersectionForm hM μ x y = 1 ∧ intersectionForm hM μ y x = -1 := by
  obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ x.1
  obtain ⟨ψ, hψ⟩ := Submodule.Quotient.mk_surjective _ y.1
  rw [intersectionForm_eq_of_compactSpace hμ hφ hψ, intersectionForm_eq_of_compactSpace hμ hψ hφ]
  constructor
  · refine (Manifold.FlatTorus.periodForm_mk_mk R φ ψ).symm.trans ?_
    rw [hφ, hψ, hx, hy, Manifold.FlatTorus.periodForm_windingClassOne_windingClassTwo]
  · refine (Manifold.FlatTorus.periodForm_mk_mk R ψ φ).symm.trans ?_
    rw [hφ, hψ, hx, hy, Manifold.FlatTorus.periodForm_windingClassTwo_windingClassOne]

/-- Link. For a closed topological manifold of dimension `4k` the form is the one whose signature is
the signature of the manifold. -/
theorem intersectionForm_eq_middleIntersectionBilin [CompactSpace M]
    {z : singularChain M (2 * k + 2 * k)}
    (hz : TopManifold.IsFundamentalCycle z) {hM : Topology.IsNManifold (2 * k + 2 * k) M}
    {μ : TopManifold.ROrientation ℤ (2 * k + 2 * k) M} (hμ : IsFundamentalChain μ univ z)
    (φ ψ : relativeCocycles ℝ M ℝ (∅ : Set M) (2 * k))
    {x y : LinearMap.range (CompactSupport.toCohomology (X := M) ℝ ℝ (2 * k))}
    (hx : Submodule.Quotient.mk ⟨φ.1, φ.2.2⟩ = x.1)
    (hy : Submodule.Quotient.mk ⟨ψ.1, ψ.2.2⟩ = y.1) :
    intersectionForm hM μ x y =
      middleIntersectionBilin hz (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) :=
  intersectionForm_eq_of_compactSpace hμ hx hy

theorem exists_pos_of_sigPos_pos {V : Type*} [AddCommGroup V] [Module ℝ V] {Q : QuadraticForm ℝ V}
    (h : 0 < sigPos Q) : ∃ v, 0 < Q v := by
  classical
  obtain ⟨-, W, hW, hpos⟩ := Finset.mem_filter.1 (Finset.max'_mem
    {r ∈ Finset.Iic (Module.finrank ℝ V) |
      ∃ W : Submodule ℝ V, Module.finrank ℝ W = r ∧ (Q.restrict W).PosDef} ⟨0, by
      simp only [Finset.mem_filter, Finset.mem_Iic]
      exact ⟨Nat.zero_le _, ⊥, finrank_bot ℝ V, fun x hx => (hx (Subsingleton.elim x 0)).elim⟩⟩)
  have := Module.nontrivial_of_finrank_pos (hW.symm ▸ h : 0 < Module.finrank ℝ W)
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  exact ⟨w, hpos w hw⟩

/-- Example. The complex projective plane, suitably oriented, has a class with positive square. -/
theorem exists_intersectionForm_projectivePlane :
    ∃ (hM : Topology.IsNManifold (2 + 2) Kirby.ProjectivePlane)
      (μ : TopManifold.ROrientation ℤ (2 + 2) Kirby.ProjectivePlane)
      (x : LinearMap.range (CompactSupport.toCohomology (X := Kirby.ProjectivePlane) ℝ ℝ 2)),
      0 < intersectionForm hM μ x x := by
  obtain ⟨hM, z, hz, h⟩ := ManifoldSignatureTest.exists_manifoldSignature_projectivePlane
  obtain ⟨μ, hμ⟩ := isFundamentalCycle_iff.1 hz
  obtain ⟨a, ha⟩ := exists_pos_of_sigPos_pos (Q := middleIntersectionForm hz) (by
    rw [manifoldSignature] at h
    omega)
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  have := hM.1
  refine ⟨isNManifold_carrier ⟨Kirby.ProjectivePlane, Kirby.ProjectivePlane.orientation⟩, μ,
    ⟨Submodule.Quotient.mk ⟨φ.1, φ.2.2⟩, by rw [range_eq_top]; trivial⟩, ?_⟩
  rw [intersectionForm_eq_middleIntersectionBilin hz hμ φ φ rfl rfl]
  exact ha

end Closed

section Discrete

variable {R : Type w} [CommRing R] {M : Type u} [TopologicalSpace M] [DiscreteTopology M]

variable (M) in
/-- Example. A discrete space has an orientation with positive sign at each point. -/
theorem exists_positive : ∃ μ : TopManifold.ROrientation ℤ (0 + 0) M, ∀ p : M,
    IsFundamentalChain μ {p} (Finsupp.single (SingularSimplex.const p 0) 1) := by
  obtain ⟨μ, hμ⟩ := FundamentalChain.exists_positive M
  refine ⟨μ, fun p => ⟨Submodule.zero_mem _, fun q hq => ?_⟩⟩
  obtain rfl : q = p := hq
  exact hμ q

variable (R) in
/-- The class of a function on a discrete space. -/
noncomputable def functionClass (f : M → R) : singularCohomologyB R M R 0 :=
  Submodule.Quotient.mk ⟨functionCochain R f, by
    refine LinearMap.mem_ker.2 (funext fun σ => ?_)
    obtain ⟨p, rfl⟩ := SingularSimplex.exists_eq_const σ
    rw [singularCoboundary_apply_const, if_pos Even.zero]
    rfl⟩

omit [CommRing R] [DiscreteTopology M] in
theorem functionCochain_const (f : M → R) (p : M) :
    functionCochain R f (SingularSimplex.const p 0) = f p :=
  congrArg f (SingularSimplex.toMap_const p 0 default)

theorem functionCochain_mem {f : M → R} {K : Set M} (h : ∀ p ∉ K, f p = 0) :
    functionCochain R f ∈ relativeCochains R M R Kᶜ 0 :=
  mem_relativeCochains_iff_forall_const.2 fun p hp => (functionCochain_const f p).trans (h p hp)

/-- Example. The class of a function on a discrete space comes from cohomology with compact supports
exactly when the function vanishes outside a finite set. -/
theorem functionClass_mem_range_iff (f : M → R) :
    functionClass R f ∈ LinearMap.range (CompactSupport.toCohomology (X := M) R R 0) ↔
      f.support.Finite := by
  rw [mem_range_toCohomology_iff]
  constructor
  · rintro ⟨K, hK, φ, hφ, h⟩
    refine hK.finite_of_discrete.subset fun p hp => ?_
    by_contra hpK
    have h₀ : φ.1 - functionCochain R f = 0 := (Submodule.Quotient.eq _).1 h
    refine hp ?_
    rw [← functionCochain_const f p, ← sub_eq_zero.1 h₀]
    exact mem_relativeCochains_iff_forall_const.1 hφ p hpK
  · intro hf
    exact ⟨f.support, hf.isCompact, _, functionCochain_mem fun p hp => by simpa using hp, rfl⟩

/-- Non-example. On the discrete space of the natural numbers the class of the constant function `1`
does not come from cohomology with compact supports. -/
theorem functionClass_one_notMem : functionClass ℤ (fun _ : ℕ => 1) ∉
    LinearMap.range (CompactSupport.toCohomology (X := ℕ) ℤ ℤ 0) := by
  rw [functionClass_mem_range_iff, Function.support_const one_ne_zero]
  exact infinite_univ

/-- Value. On a discrete space with positive sign at each point the form is the standard bilinear
form `(f, g) ↦ ∑ f(p) g(p)` on the functions with finite support. -/
theorem intersectionForm_functionClass {hM : Topology.IsNManifold (0 + 0) M}
    {μ : TopManifold.ROrientation ℤ (0 + 0) M}
    (hμ : ∀ p, IsFundamentalChain μ {p} (Finsupp.single (SingularSimplex.const p 0) 1))
    {x y : LinearMap.range (CompactSupport.toCohomology (X := M) R R 0)} {f g : M → R}
    (hx : functionClass R f = x.1) (hy : functionClass R g = y.1) :
    intersectionForm hM μ x y = ∑ᶠ p, f p * g p := by
  classical
  have hf := (functionClass_mem_range_iff f).1 (hx ▸ x.2)
  have hz : IsFundamentalChain μ f.support
      (∑ p ∈ hf.toFinset, Finsupp.single (SingularSimplex.const p 0) (1 : ℤ)) := by
    refine ⟨Submodule.zero_mem _, fun p hp => ?_⟩
    have hu : ∑ q ∈ hf.toFinset.erase p, Finsupp.single (SingularSimplex.const q 0) (1 : ℤ) ∈
        singularChainsIn M {p}ᶜ 0 := by
      refine Submodule.sum_mem _ fun q hq =>
        single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) 1
      rw [SingularSimplex.toMap_const]
      exact Finset.ne_of_mem_erase hq
    rw [← Finset.add_sum_erase _ _ (hf.mem_toFinset.2 hp)]
    refine (relChainClass_add (Submodule.zero_mem _) (Submodule.zero_mem _)).trans ?_
    rw [(hμ p).2 p rfl]
    exact (congrArg _ (FundamentalChain.relChainClass_eq_zero_of_mem hu)).trans (add_zero _)
  rw [intersectionForm_eq hx hy hf.isCompact
    (Or.inl (functionCochain_mem fun p hp => by simpa using hp)) hz, map_sum,
    finsum_eq_sum_of_support_subset (s := hf.toFinset) _ fun p hp =>
      hf.mem_toFinset.2 (left_ne_zero_of_mul hp)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finsupp.linearCombination_single, one_smul]
  exact congrArg₂ (fun a b => f a * g b) (SingularSimplex.toMap_const p 0 default)
    (SingularSimplex.toMap_const p 0 default)

end Discrete

end Published2.CohomologyWithSupports.IntersectionFormSanity
