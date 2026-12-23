import Canon.AlgebraicGeometry.TateModule.Determinant
import Canon.AlgebraicGeometry.TateModule.Determinant.Sanity
import Mathlib.RingTheory.LaurentSeries
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Dual.Defs

universe u

open Topology Filter WithZero LaurentSeries AlgebraicGeometry

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.TateModule.Determinant

section Family
variable (k : Type u) [Field k]

/-- The lattice `X^D k[[X]]` of Laurent series with no coefficient below degree `D`. -/
def laurentLattice (D : ℤ) : Submodule k k⸨X⸩ where
  carrier := {f | ∀ n < D, f.coeff n = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hf hg n hn => by simp [hf n hn, hg n hn]
  smul_mem' := fun c f hf n hn => by simp [hf n hn]

theorem mem_laurentLattice_iff {D : ℤ} {f : k⸨X⸩} :
    f ∈ laurentLattice k D ↔ Valued.v f ≤ exp (-D) :=
  (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k).symm

/-- The lattices `X^D k[[X]]` form a basis of neighbourhoods of `0` in `k((X))`. -/
theorem hasBasis_laurentLattice :
    (𝓝 (0 : k⸨X⸩)).HasBasis (fun _ : ℤ => True) (fun D => (laurentLattice k D : Set k⸨X⸩)) := by
  refine (Valued.hasBasis_nhds_zero k⸨X⸩ ℤᵐ⁰).to_hasBasis (fun γ _ => ?_) (fun D _ => ?_)
  · have hγ : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 :=
      (map_ne_zero_iff _ MonoidWithZeroHom.ValueGroup₀.embedding_injective).2 γ.ne_zero
    refine ⟨-log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1) + 1, trivial, fun f hf => ?_⟩
    rw [SetLike.mem_coe, mem_laurentLattice_iff] at hf
    show Valued.v.restrict f < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding, ← exp_log hγ]
    refine hf.trans_lt (exp_lt_exp.2 ?_)
    omega
  · let y : k⸨X⸩ := HahnSeries.single D 1
    have hy : Valued.v y = exp (-D) := LaurentSeries.valuation_single_zpow k D
    have hy0 : Valued.v.restrict y ≠ 0 := by
      rw [← map_ne_zero_iff _ MonoidWithZeroHom.ValueGroup₀.embedding_injective,
        Valuation.embedding_restrict, hy]
      exact exp_ne_zero
    refine ⟨Units.mk0 _ hy0, trivial, fun f (hf : Valued.v.restrict f < Valued.v.restrict y) => ?_⟩
    rw [Valuation.restrict_lt_iff, hy] at hf
    exact (mem_laurentLattice_iff k).2 hf.le

open Classical in
/-- `X^D k[[X]] ⊆ X^E k[[X]] + span {X^n | D ≤ n < E}`. -/
theorem laurentLattice_le_sup_span (D E : ℤ) :
    laurentLattice k D ≤ laurentLattice k E ⊔ Submodule.span k
      ((Finset.Ico D E).image fun n => (HahnSeries.single n 1 : k⸨X⸩) : Set k⸨X⸩) := by
  intro f hf
  let g : k⸨X⸩ := ∑ n ∈ Finset.Ico D E, f.coeff n • HahnSeries.single n 1
  have hg : g ∈ Submodule.span k
      ((Finset.Ico D E).image fun n => (HahnSeries.single n 1 : k⸨X⸩) : Set k⸨X⸩) :=
    Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _
      (Submodule.subset_span (by simp only [Finset.coe_image]; exact ⟨n, hn, rfl⟩))
  have hgc : ∀ m, g.coeff m = if m ∈ Finset.Ico D E then f.coeff m else 0 := by
    intro m
    simp only [g, HahnSeries.coeff_sum, HahnSeries.coeff_smul, HahnSeries.coeff_single,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with hm
    · rw [Finset.sum_ite_eq]; simp [hm]
    · rw [Finset.sum_ite_eq]; simp [hm]
  refine Submodule.mem_sup.2 ⟨f - g, fun n hn => ?_, g, hg, sub_add_cancel f g⟩
  rw [HahnSeries.coeff_sub, hgc]
  split_ifs with hm
  · exact sub_self _
  · rw [Finset.mem_Ico] at hm
    rw [hf n (by omega), sub_zero]

/-- `X^D k[[X]]` is a lattice of `k((X))`: open and bounded. -/
theorem laurentLattice_isTateLattice (D : ℤ) : (laurentLattice k D).IsTateLattice := by
  refine ⟨(laurentLattice k D).toAddSubgroup.isOpen_of_mem_nhds
    ((hasBasis_laurentLattice k).mem_of_mem trivial), fun U hU => ?_⟩
  obtain ⟨E, -, hE⟩ := (hasBasis_laurentLattice k).mem_iff.1 (hU.mem_nhds U.zero_mem)
  exact ⟨_, (laurentLattice_le_sup_span k D E).trans (sup_le_sup_right (fun x hx => hE hx) _)⟩

/-- The lattice `k[[X]]` of `k((X))`, as an index of the completed tensor product. -/
def powerSeriesLattice : {L : Submodule k k⸨X⸩ // L.IsTateLattice} :=
  ⟨laurentLattice k 0, laurentLattice_isTateLattice k 0⟩

/-- Zhu, Def. 1.5.3, with `R = k`: `k[[X]] ⊗̂ k ⊆ k((X)) ⊗̂ k` is a `k`-family of lattices. -/
theorem powerSeriesLattice_isTateLatticeFamily :
    (TensorProduct.completedTate.latticeTensor k (powerSeriesLattice k)).IsTateLatticeFamily := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (K := k)
    (V := TensorProduct.completedTate k k⸨X⸩ k)
    (TensorProduct.completedTate.latticeTensor k (powerSeriesLattice k))
  let _ : AddCommGroup C := @Submodule.addCommGroup k (TensorProduct.completedTate k k⸨X⸩ k) _
    (Submodule.addCommGroup (TensorProduct.completedTate k k⸨X⸩ k)) _ C
  have : Module.Free k C := Module.Free.of_divisionRing (K := k) (V := C)
  exact ⟨⟨_, le_rfl⟩, ⟨_, le_rfl⟩, ⟨C, hC, Module.Projective.of_free⟩⟩

/-- The `ℚ`-family of lattices `ℚ[[X]] ⊗̂ ℚ` in the Tate space `ℚ((X))` (not discrete).
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Definition 1.5.3 (p. 19), with `V = ℚ((X))`, `R = ℚ`, `Λ = L ⊗̂ R` for the lattice `L = ℚ[[X]]`. -/
theorem ratLatticeFamily :
    (TensorProduct.completedTate.latticeTensor ℚ (powerSeriesLattice ℚ)).IsTateLatticeFamily :=
  powerSeriesLattice_isTateLatticeFamily ℚ

end Family

section Bundle
open CategoryTheory

/-- The coordinates: `t^{-1-n}` in the polar part, `t^n` in the power series part. -/
abbrev Idx : Type u := ULift.{u} ℕ

/-- `R((t)) ≅ t⁻¹R[t⁻¹] ⊕ R[[t]]` as an `R`-module: a finitely supported polar part and an
arbitrary power series part. -/
abbrev LaurentModule (R : Type u) [CommRing R] : Type u := (Idx.{u} →₀ R) × (Idx.{u} → R)

variable (R : Type u) [CommRing R]

/-- The `t`-adic topology: the polar part discrete, `R[[t]] = ∏ R` with the product of discrete
topologies. -/
instance LaurentModule.instTopologicalSpace : TopologicalSpace (LaurentModule R) :=
  letI : TopologicalSpace R := ⊥
  letI : TopologicalSpace (Idx.{u} →₀ R) := ⊥
  inferInstanceAs (TopologicalSpace ((Idx.{u} →₀ R) × (Idx.{u} → R)))

instance LaurentModule.instIsTopologicalAddGroup : IsTopologicalAddGroup (LaurentModule R) :=
  letI : TopologicalSpace R := ⊥
  haveI : DiscreteTopology R := ⟨rfl⟩
  letI : TopologicalSpace (Idx.{u} →₀ R) := ⊥
  haveI : DiscreteTopology (Idx.{u} →₀ R) := ⟨rfl⟩
  inferInstanceAs (IsTopologicalAddGroup ((Idx.{u} →₀ R) × (Idx.{u} → R)))

namespace LaurentModule

/-- The basic neighbourhood `t^n R[[t]]`-style: no polar part, coefficients in `I` zero. -/
def basic (I : Finset Idx.{u}) : Set (LaurentModule R) :=
  {x | x.1 = 0 ∧ ∀ i ∈ I, x.2 i = 0}

theorem basic_anti {I J : Finset Idx.{u}} (h : I ⊆ J) : basic R J ⊆ basic R I :=
  fun _ hx => ⟨hx.1, fun i hi => hx.2 i (h hi)⟩

theorem hasBasis_nhds_zero :
    (𝓝 (0 : LaurentModule R)).HasBasis (fun _ : Finset Idx.{u} => True) (basic R) := by
  let _ : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  let _ : TopologicalSpace (Idx.{u} →₀ R) := ⊥
  have : DiscreteTopology (Idx.{u} →₀ R) := ⟨rfl⟩
  change (𝓝 ((0, 0) : (Idx.{u} →₀ R) × (Idx.{u} → R))).HasBasis _ _
  refine ⟨fun t => ⟨fun ht => ?_, fun ⟨I, _, hI⟩ => ?_⟩⟩
  · obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 ht
    rw [nhds_pi, Filter.mem_pi'] at hv
    obtain ⟨I, w, hw, hIw⟩ := hv
    refine ⟨I, trivial, fun x hx => huv ⟨?_, hIw fun i hi => ?_⟩⟩
    · rw [show x.1 = 0 from hx.1]; exact mem_of_mem_nhds hu
    · rw [show x.2 i = 0 from hx.2 i hi]; exact mem_of_mem_nhds (hw i)
  · refine Filter.mem_of_superset (prod_mem_nhds
      ((isOpen_discrete ({0} : Set (Idx.{u} →₀ R))).mem_nhds rfl)
      (set_pi_mem_nhds (Finset.finite_toSet I)
        fun i _ => (isOpen_discrete ({0} : Set R)).mem_nhds rfl)) fun x hx => hI ?_
    exact ⟨hx.1, fun i hi => hx.2 i hi⟩

/-- The basis vector `t^{-1-i}` of the polar part. -/
def polar (i : Idx.{u}) : LaurentModule R := (Finsupp.single i 1, 0)

/-- The basis vector `t^i` of the power series part. -/
def regular (i : Idx.{u}) : LaurentModule R := (0, Pi.single i 1)

/-- Every `σ`-semilinear map whose kernel contains `basic I` is determined by its values on the
basis vectors `polar i` and on `regular i`, `i ∈ I`. -/
theorem semilinear_decomp {R' : Type u} [CommRing R'] {σ : R →+* R'} {T : Type*}
    [AddCommGroup T] [Module R' T] (ψ : LaurentModule R →ₛₗ[σ] T) (I : Finset Idx.{u})
    (hI : basic R I ⊆ ψ ⁻¹' {0}) (x : LaurentModule R) :
    ψ x = (x.1.sum fun i r => σ r • ψ (polar R i)) + ∑ i ∈ I, σ (x.2 i) • ψ (regular R i) := by
  let t : Idx.{u} → R := ∑ i ∈ I, x.2 i • Pi.single i 1
  have hx : x = ((x.1.sum fun i r => r • polar R i) + ∑ i ∈ I, x.2 i • regular R i) +
      ((0, x.2 - t) : (Idx.{u} →₀ R) × (Idx.{u} → R)) := by
    refine Prod.ext ?_ ?_
    · change x.1 = (x.1.sum fun i r => r • polar R i).1 + (∑ i ∈ I, x.2 i • regular R i).1 + 0
      rw [Finsupp.sum, Prod.fst_sum, Prod.fst_sum]
      simp only [polar, regular, Prod.smul_mk, smul_zero, Finset.sum_const_zero,
        add_zero, Finsupp.smul_single_one]
      exact (Finsupp.sum_single x.1).symm
    · change x.2 = (x.1.sum fun i r => r • polar R i).2 + (∑ i ∈ I, x.2 i • regular R i).2 +
        (x.2 - t)
      rw [Finsupp.sum, Prod.snd_sum, Prod.snd_sum]
      simp only [polar, regular, Prod.smul_mk, smul_zero, Finset.sum_const_zero, zero_add, t]
      abel
  have hrest : ψ (((0, x.2 - t) : (Idx.{u} →₀ R) × (Idx.{u} → R)) : LaurentModule R) = 0 :=
    hI ⟨rfl, fun i hi => by
      simp [t, Finset.sum_apply, Pi.single_apply, hi]⟩
  conv_lhs => rw [hx]
  rw [map_add, hrest, add_zero, map_add, Finsupp.sum, map_sum, map_sum, Finsupp.sum]
  simp only [map_smulₛₗ]

variable {R} {R' R'' : Type u} [CommRing R'] [CommRing R'']

/-- The pullback `R((t)) → R'((t))` along `f : R → R'`, coefficientwise. -/
def pullMap (f : R →+* R') : LaurentModule R →+ LaurentModule R' where
  toFun m := ((m.1.mapRange f (map_zero f), fun i => f (m.2 i)) : (Idx.{u} →₀ R') × (Idx.{u} → R'))
  map_zero' := Prod.ext (Finsupp.mapRange_zero (hf := map_zero f)) (funext fun _ => map_zero f)
  map_add' x y := Prod.ext (Finsupp.mapRange_add (hf := map_zero f) (map_add f) x.1 y.1)
    (funext fun i => map_add f (x.2 i) (y.2 i))

theorem pullMap_apply (f : R →+* R') (m : LaurentModule R) :
    pullMap f m = (m.1.mapRange f (map_zero f), fun i => f (m.2 i)) := rfl

theorem pullMap_smul (f : R →+* R') (r : R) (m : LaurentModule R) :
    pullMap f (r • m) = f r • pullMap f m :=
  Prod.ext (Finsupp.ext fun i => by simp [pullMap_apply]) (funext fun i => by simp [pullMap_apply])

theorem pullMap_id (m : LaurentModule R) : pullMap (RingHom.id R) m = m :=
  Prod.ext (Finsupp.ext fun _ => rfl) rfl

theorem pullMap_comp (f : R →+* R') (g : R' →+* R'') (m : LaurentModule R) :
    pullMap (g.comp f) m = pullMap g (pullMap f m) :=
  Prod.ext (Finsupp.ext fun _ => rfl) rfl

theorem pullMap_polar (f : R →+* R') (i : Idx.{u}) : pullMap f (polar R i) = polar R' i :=
  Prod.ext (by simp [pullMap_apply, polar]) (funext fun _ => by simp [pullMap_apply, polar])

theorem pullMap_regular (f : R →+* R') (i : Idx.{u}) : pullMap f (regular R i) = regular R' i :=
  Prod.ext (by simp [pullMap_apply, regular]) (funext fun j => by
    simp only [pullMap_apply, regular, Pi.single_apply]
    split_ifs <;> simp)

theorem continuous_pullMap (f : R →+* R') : Continuous (pullMap f) := by
  refine continuous_of_continuousAt_zero (pullMap f) ?_
  rw [ContinuousAt, map_zero]
  exact (hasBasis_nhds_zero R).tendsto_iff (hasBasis_nhds_zero R') |>.2 fun I _ =>
    ⟨I, trivial, fun x hx => ⟨by simp [pullMap, show x.1 = 0 from hx.1],
      fun i hi => by simp [pullMap, show x.2 i = 0 from hx.2 i hi]⟩⟩

theorem exists_basic_of_isOpen {T : Type*} [AddCommGroup T] (χ : LaurentModule R →+ T)
    (h : IsOpen (χ ⁻¹' {0})) : ∃ I, basic R I ⊆ χ ⁻¹' {0} := by
  obtain ⟨I, -, hI⟩ := (hasBasis_nhds_zero R).mem_iff.1 (h.mem_nhds (by simp))
  exact ⟨I, hI⟩

theorem isOpen_of_basic {T : Type*} [AddCommGroup T] (χ : LaurentModule R →+ T) (I : Finset Idx.{u})
    (h : basic R I ⊆ χ ⁻¹' {0}) : IsOpen (χ ⁻¹' {0}) :=
  χ.ker.isOpen_of_mem_nhds (Filter.mem_of_superset ((hasBasis_nhds_zero R).mem_of_mem trivial) h)

/-- Two `R'`-linear maps with open kernels agreeing on the image of the pullback agree. -/
theorem eq_of_pullMap {T : Type*} [AddCommGroup T] [Module R' T] (f : R →+* R')
    (ψ₁ ψ₂ : LaurentModule R' →ₗ[R'] T) (h₁ : IsOpen (ψ₁ ⁻¹' {0})) (h₂ : IsOpen (ψ₂ ⁻¹' {0}))
    (h : ∀ m, ψ₁ (pullMap f m) = ψ₂ (pullMap f m)) : ψ₁ = ψ₂ := by
  obtain ⟨I₁, hI₁⟩ := exists_basic_of_isOpen ψ₁.toAddMonoidHom h₁
  obtain ⟨I₂, hI₂⟩ := exists_basic_of_isOpen ψ₂.toAddMonoidHom h₂
  classical
  refine LinearMap.ext fun x => ?_
  rw [semilinear_decomp R' ψ₁ (I₁ ∪ I₂) ((basic_anti R' Finset.subset_union_left).trans hI₁),
    semilinear_decomp R' ψ₂ (I₁ ∪ I₂) ((basic_anti R' Finset.subset_union_right).trans hI₂)]
  simp only [← pullMap_polar f, ← pullMap_regular f, h]

/-- The completed base change: `R'((t))` with the pullback is universal among maps to discrete
`R'`-modules. -/
theorem existsUnique_baseChange (f : R →+* R') (T : Type*) [AddCommGroup T] [Module R' T]
    (χ : LaurentModule R →+ T) (hχ : IsOpen (χ ⁻¹' {0}))
    (hs : ∀ (r : R) m, χ (r • m) = f r • χ m) :
    ∃! χ' : LaurentModule R' →ₗ[R'] T, IsOpen (χ' ⁻¹' {0}) ∧ ∀ m, χ' (pullMap f m) = χ m := by
  obtain ⟨I, hI⟩ := exists_basic_of_isOpen χ hχ
  let χs : LaurentModule R →ₛₗ[f] T := { χ with map_smul' := hs }
  let χ' : LaurentModule R' →ₗ[R'] T :=
    { toFun := fun x => (x.1.sum fun i r => r • χ (polar R i)) +
        ∑ i ∈ I, x.2 i • χ (regular R i)
      map_add' := fun x y => by
        change ((x.1 + y.1).sum fun i r => r • χ (polar R i)) +
          ∑ i ∈ I, (x.2 i + y.2 i) • χ (regular R i) = _
        rw [Finsupp.sum_add_index' (h := fun i r => r • χ (polar R i)) (fun _ => zero_smul _ _)
          (fun _ _ _ => add_smul _ _ _)]
        simp only [add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun c x => by
        change ((c • x.1).sum fun i r => r • χ (polar R i)) +
          ∑ i ∈ I, (c * x.2 i) • χ (regular R i) = c • _
        rw [Finsupp.sum_smul_index' (h := fun i r => r • χ (polar R i)) (fun _ => zero_smul _ _),
          smul_add, Finsupp.smul_sum, Finset.smul_sum]
        simp only [mul_smul, smul_eq_mul] }
  have hχ' : ∀ x : LaurentModule R', χ' x =
      (x.1.sum fun i r => r • χ (polar R i)) + ∑ i ∈ I, x.2 i • χ (regular R i) := fun _ => rfl
  have hopen : IsOpen (χ' ⁻¹' {0}) := isOpen_of_basic χ'.toAddMonoidHom I fun x hx => by
    change χ' x = 0
    rw [hχ', show x.1 = 0 from hx.1, Finsupp.sum_zero_index, zero_add]
    exact Finset.sum_eq_zero fun i hi => by rw [hx.2 i hi, zero_smul]
  have hpull : ∀ m, χ' (pullMap f m) = χ m := fun m => by
    rw [hχ', show χ m = χs m from rfl, semilinear_decomp R χs I hI m, pullMap_apply]
    rw [Finsupp.sum_mapRange_index (h := fun i r => r • χ (polar R i)) (fun _ => zero_smul _ _)]
    rfl
  exact ⟨χ', ⟨hopen, hpull⟩, fun ψ ⟨hψ, hψχ⟩ => eq_of_pullMap f ψ χ' hψ hopen
    fun m => (hψχ m).trans (hpull m).symm⟩

end LaurentModule

namespace LaurentModule

open DirectSum

/-- `R((t))` is a Tate `R`-module (BD 4.2.14): `P = t⁻¹R[t⁻¹] = ⨁ R` discrete and
`Q* = R[[t]] = (⨁ R)*`, the `N^⊥` (`N` finitely generated) a basis at `0`. -/
theorem isTateModule : Module.IsTateModule R (LaurentModule R) := by
  classical
  let Q : Idx.{u} → ModuleCat.{u} R := fun _ => ModuleCat.of R R
  let e₁ : (Idx.{u} →₀ R) ≃ₗ[R] ⨁ i, Q i := finsuppLEquivDirectSum R R Idx.{u}
  let e₂ : (Idx.{u} → R) ≃ₗ[R] Module.Dual R (⨁ i, Q i) :=
    Finsupp.llift R R R Idx.{u} ≪≫ₗ e₁.symm.dualMap
  have he₂ : ∀ h q, e₂ h q = (e₁.symm q).sum fun i r => r • h i := fun _ _ => rfl
  have hfin : ∀ i, Module.Finite R (Q i) ∧ Module.Projective R (Q i) := fun _ =>
    ⟨inferInstanceAs (Module.Finite R R), inferInstanceAs (Module.Projective R R)⟩
  refine ⟨inferInstance, Idx.{u}, Idx.{u}, Q, Q, hfin, hfin, e₁.prodCongr e₂,
    (hasBasis_nhds_zero R).to_hasBasis (fun I _ => ?_) (fun N hN => ?_)⟩
  · refine ⟨Submodule.span R ((I.image fun i => e₁ (Finsupp.single i 1) : Finset _) : Set _),
      Submodule.fg_span (Finset.finite_toSet _), fun x hx => ⟨e₁.map_eq_zero_iff.1 hx.1,
      fun i hi => ?_⟩⟩
    have := hx.2 _ (Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi)))
    change e₂ x.2 (e₁ (Finsupp.single i 1)) = 0 at this
    rwa [he₂, e₁.symm_apply_apply,
      Finsupp.sum_single_index (h := fun i r => r • x.2 i) (zero_smul _ _), one_smul] at this
  · obtain ⟨S, rfl⟩ := hN
    refine ⟨S.biUnion fun q => (e₁.symm q).support, trivial, fun x hx => ⟨?_, fun q hq => ?_⟩⟩
    · change e₁ x.1 = 0
      rw [hx.1, map_zero]
    · refine (Submodule.span_le (p := LinearMap.ker (e₂ x.2))).2 (fun q' hq' => ?_) hq
      rw [SetLike.mem_coe, LinearMap.mem_ker, he₂]
      exact Finset.sum_eq_zero fun i hi => by
        change (e₁.symm q') i • x.2 i = 0
        rw [hx.2 i (Finset.mem_biUnion.2 ⟨q', hq', hi⟩), smul_zero]

/-- Non-degeneracy: for `R ≠ 0` the fibre `R((t))` is not discrete (`t^j ∈ t^n R[[t]]`). -/
theorem not_isOpen_singleton_zero [Nontrivial R] : ¬ IsOpen ({0} : Set (LaurentModule R)) := by
  intro h
  obtain ⟨I, -, hI⟩ := (hasBasis_nhds_zero R).mem_iff.1 (h.mem_nhds rfl)
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset I
  have hmem : regular R j ∈ basic R I := ⟨rfl, fun i hi => by
    simp [regular, show i ≠ j from fun h => hj (h ▸ hi)]⟩
  have := congrArg (fun x : LaurentModule R => x.2 j) (hI hmem)
  simp [regular] at this

end LaurentModule

open CategoryTheory in
/-- The trivial Tate vector bundle with fibre `R((t))` at every `R`-point of a prestack `Y`,
pulled back coefficientwise (Frenkel–Gaitsgory §19.2: the Tate `R`-modules
`R((t)) = k((t)) ⊗̂ R`). -/
def laurentBundle (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) : TateVectorBundle Y where
  fiber R _ := LaurentModule R
  isTate R _ := ⟨LaurentModule R, inferInstance, inferInstance, inferInstance, LinearMap.id,
    LinearMap.id, LaurentModule.isTateModule R, continuous_id, continuous_id, rfl⟩
  pull f _ := LaurentModule.pullMap f.hom
  continuous_pull f _ := LaurentModule.continuous_pullMap f.hom
  pull_smul f _ r m := LaurentModule.pullMap_smul f.hom r m
  pull_id _ _ m := heq_of_eq (LaurentModule.pullMap_id m)
  pull_comp f g _ m := heq_of_eq (LaurentModule.pullMap_comp f.hom g.hom m)
  isCompletedBaseChange f _ T _ _ χ hχ hs :=
    LaurentModule.existsUnique_baseChange f.hom T χ hχ hs

open CategoryTheory in
/-- The Tate vector bundle `ℤ((t)) ⊗̂ O` on the terminal prestack (the point `Spec ℤ`): fibre
`R((t))` at the unique `R`-point, a Tate `R`-module that is not discrete for `R ≠ 0`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.2, prose (p. 113). -/
def laurentBundlePoint : TateVectorBundle ((Functor.const AffineScheme.{0}ᵒᵖ).obj PUnit.{1}) :=
  laurentBundle _

open CategoryTheory in
/-- The inclusion of constants `R → R((t))`, `r ↦ r t⁰`, as a morphism of Tate vector bundles on
`Y` from the unit bundle (fibre `R`, discrete) to the bundle `R((t))`. -/
def constantsHom (Y : AffineScheme.{u}ᵒᵖ ⥤ Type u) :
    TateVectorBundle.Hom (TateVectorBundle.unit Y) (laurentBundle Y) where
  app R _ := LinearMap.toSpanSingleton R (LaurentModule R) (LaurentModule.regular R ⟨0⟩)
  continuous_app _ _ := continuous_bot
  app_pull {R R'} f _ := fun (r : (R : Type u)) => by
    change LinearMap.toSpanSingleton R' (LaurentModule R') (LaurentModule.regular R' ⟨0⟩)
        (f.hom r) = LaurentModule.pullMap f.hom
          (LinearMap.toSpanSingleton R (LaurentModule R) (LaurentModule.regular R ⟨0⟩) r)
    rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply,
      LaurentModule.pullMap_smul, LaurentModule.pullMap_regular]

open CategoryTheory in
/-- The inclusion of constants `O → O((t))` on the terminal prestack (the point `Spec ℤ`): at the
unique `R`-point the map `R → R((t))`, `r ↦ r t⁰`, continuous, `R`-linear, compatible with base
change, and nonzero (injective) for `R ≠ 0`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §19.2, prose (p. 113). -/
def constantsHomPoint :
    TateVectorBundle.Hom (TateVectorBundle.unit ((Functor.const AffineScheme.{0}ᵒᵖ).obj PUnit.{1}))
      laurentBundlePoint :=
  constantsHom _

/-- Non-degeneracy: each fibre map of `constantsHomPoint` is injective. -/
theorem constantsHomPoint_app_injective (R : CommRingCat.{0}) (y) :
    Function.Injective (constantsHomPoint.app R y) := fun (r s : (R : Type)) h => by
  have := congrArg (fun x : LaurentModule R => x.2 ⟨0⟩) h
  change (r • LaurentModule.regular R ⟨0⟩).2 ⟨0⟩ = (s • LaurentModule.regular R ⟨0⟩).2 ⟨0⟩ at this
  simp only [LaurentModule.regular, Prod.smul_mk, Pi.smul_apply, Pi.single_eq_same,
    smul_eq_mul, mul_one] at this
  exact this

end Bundle

end RT.Witnesses.AlgebraicGeometry.TateModule.Determinant

end
