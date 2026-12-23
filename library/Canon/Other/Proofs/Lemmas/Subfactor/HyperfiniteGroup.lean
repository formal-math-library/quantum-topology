import Canon.Other.Proofs.Lemmas.Subfactor.DoubleCommutant
import Canon.Other.Proofs.Lemmas.Subfactor.StandardForm
import Canon.Other.Proofs.Subfactor.GroupFactor
import Canon.Other.Proofs.Subfactor.Hyperfinite
import Canon.Other.Proofs.Subfactor.SubgroupSubfactor

/-!
# Hyperfiniteness of the factors of locally finite groups

A II₁ factor with an increasing sequence of finite dimensional ⋆-subalgebras dense in the norm of
the trace is hyperfinite. For a group exhausted by an increasing sequence of finite subgroups
their spans are such a sequence in its group factor, and in the subfactor of a subgroup.

## Main results

* `Canon.FiniteVonNeumannAlgebra.isHyperfinite_of_dense`
* `Canon.GroupAlgebra.isHyperfinite_groupVonNeumannAlgebra`
* `Canon.GroupAlgebra.isHyperfinite_subgroupSubfactor`
-/

open scoped InnerProductSpace ComplexOrder
open Filter Topology

namespace Canon

open FiniteVonNeumannAlgebra GroupAlgebra InnerProductSpace

namespace FiniteVonNeumannAlgebra

/-- On a II₁ factor this density is enough. -/
theorem isHyperfinite_of_dense {M : Type*} [CStarAlgebra M] [FiniteVonNeumannAlgebra M]
    [IIOneFactor M] {A : ℕ → StarSubalgebra ℂ M} (hmono : Monotone A)
    (hfd : ∀ n, FiniteDimensional ℂ (A n))
    (hd : ∀ x : M, ∀ ε > (0 : ℝ), ∃ n, ∃ a ∈ A n, twoNorm (x - a) < ε) :
    IsHyperfinite M := by
  refine ⟨fun n => (A n).map leftMul, fun m n hmn => StarSubalgebra.map_mono (hmono hmn),
    fun n => ?_, Set.Subset.antisymm (fun T hT => ?_) ?_⟩
  · have := hfd n
    exact Module.Finite.map (A n).toSubalgebra.toSubmodule (leftMul (M := M)).toAlgHom.toLinearMap
  · obtain ⟨a, rfl⟩ := exists_leftMul_eq (T := T) fun m => by
      refine (hT _ ?_).symm
      rintro _ ⟨_, ⟨n, rfl⟩, a, -, rfl⟩
      exact leftMul_comp_rightMul a m
    exact ⟨a, rfl⟩
  · rintro _ ⟨x, rfl⟩
    have h := leftMul_mem_centralizer_centralizer (U := ⋃ n, (A n : Set M)) (fun y ε hε =>
      let ⟨n, a, ha, hlt⟩ := hd y ε hε
      ⟨a, Set.mem_iUnion.2 ⟨n, ha⟩, hlt⟩) x
    rw [Set.image_iUnion] at h
    exact h

/-- In a hyperfinite algebra an increasing sequence of finite dimensional ⋆-subalgebras is dense
in the norm of the trace. -/
theorem _root_.Canon.IsHyperfinite.exists_dense {M : Type*} [CStarAlgebra M]
    [FiniteVonNeumannAlgebra M] (h : IsHyperfinite M) :
    ∃ A : ℕ → StarSubalgebra ℂ M, Monotone A ∧ (∀ n, FiniteDimensional ℂ (A n)) ∧
      ∀ x : M, ∀ ε > (0 : ℝ), ∃ n, ∃ a ∈ A n, twoNorm (x - a) < ε := by
  obtain ⟨B, hmono, hfd, hB⟩ := h
  refine ⟨fun n => (B n).comap leftMul, fun m n hmn x hx => hmono hmn hx, fun n => ?_,
    fun x ε hε => ?_⟩
  · have := hfd n
    let f : (B n).comap (leftMul (M := M)) →ₗ[ℂ] B n :=
      { toFun := fun x => ⟨leftMul (x : M), x.2⟩
        map_add' := fun x y => Subtype.ext (map_add leftMul (x : M) y)
        map_smul' := fun c x => Subtype.ext (map_smul leftMul c (x : M)) }
    exact FiniteDimensional.of_injective f fun x y hxy =>
      Subtype.ext (leftMul_injective (congrArg Subtype.val hxy))
  · have hx : leftMul x ∈ ((leftMul (M := M)).range : Set (L2 M →L[ℂ] L2 M)) := ⟨x, rfl⟩
    rw [← hB] at hx
    obtain ⟨_, ha, hlt⟩ := Metric.mem_closure_iff.1
      (apply_mem_closure_of_mem_centralizer_centralizer hmono hx (toL2 1)) ε hε
    obtain ⟨n, T, hT, rfl⟩ := Set.mem_iUnion.1 ha
    obtain ⟨a, rfl⟩ : T ∈ ((leftMul (M := M)).range : Set (L2 M →L[ℂ] L2 M)) :=
      hB ▸ Set.subset_centralizer_centralizer (Set.mem_iUnion.2 ⟨n, hT⟩)
    refine ⟨n, a, hT, ?_⟩
    change dist (leftMul x (toL2 1)) (leftMul a (toL2 1)) < ε at hlt
    rwa [leftMul_toL2, leftMul_toL2, mul_one, mul_one, dist_eq_norm, ← map_sub, norm_toL2] at hlt

end FiniteVonNeumannAlgebra

namespace GroupAlgebra

theorem twoNorm_eq {G : Type*} [Group G] [DecidableEq G]
    (x : (groupVonNeumannAlgebra G).toStarSubalgebra) :
    twoNorm x = ‖(x : Op G) (delta 1)‖ := by
  rw [twoNorm, groupVonNeumannAlgebra.re_tr_star_mul_self, Real.sqrt_sq (norm_nonneg _)]

/-- The translations by a subgroup span a ⋆-subalgebra. -/
noncomputable def spanSubalgebra {G : Type*} [Group G] (K : Subgroup G) :
    StarSubalgebra ℂ (groupVonNeumannAlgebra G).toStarSubalgebra where
  carrier := {a | (a : Op G) ∈ Submodule.span ℂ (leftRegular G '' K)}
  mul_mem' := fun {a b} ha hb => by
    have key : ∀ x ∈ Submodule.span ℂ (leftRegular G '' K),
        ∀ y ∈ Submodule.span ℂ (leftRegular G '' K),
          x * y ∈ Submodule.span ℂ (leftRegular G '' K) := by
      intro x hx y hy
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, hg, rfl⟩ := hx
        induction hy using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨h, hh, rfl⟩ := hy
          exact Submodule.subset_span ⟨g * h, K.mul_mem hg hh, map_mul _ _ _⟩
        | zero => rw [mul_zero]; exact Submodule.zero_mem _
        | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
        | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
      | zero => rw [zero_mul]; exact Submodule.zero_mem _
      | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
      | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
    exact key _ ha _ hb
  add_mem' := fun {a b} ha hb =>
    show (a : Op G) + (b : Op G) ∈ Submodule.span ℂ (leftRegular G '' K) from
      Submodule.add_mem _ ha hb
  algebraMap_mem' c := by
    show algebraMap ℂ (Op G) c ∈ Submodule.span ℂ (leftRegular G '' K)
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, K.one_mem, map_one _⟩)
  star_mem' := fun {a} ha => by
    have key : ∀ x ∈ Submodule.span ℂ (leftRegular G '' K),
        star x ∈ Submodule.span ℂ (leftRegular G '' K) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, hg, rfl⟩ := hx
        rw [star_leftRegular]
        exact Submodule.subset_span ⟨g⁻¹, K.inv_mem hg, rfl⟩
      | zero => rw [star_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx
    exact key _ ha

theorem spanSubalgebra_mono {G : Type*} [Group G] {K K' : Subgroup G} (h : K ≤ K') :
    spanSubalgebra K ≤ spanSubalgebra K' := fun a ha =>
  show (a : Op G) ∈ Submodule.span ℂ (leftRegular G '' K') from
    Submodule.span_mono (Set.image_mono h) ha

theorem leftRegular_mem_spanSubalgebra {G : Type*} [Group G] {K : Subgroup G} {g : G}
    (hg : g ∈ K) : (⟨leftRegular G g, leftRegular_mem g⟩ :
      (groupVonNeumannAlgebra G).toStarSubalgebra) ∈ spanSubalgebra K :=
  show leftRegular G g ∈ Submodule.span ℂ (leftRegular G '' K) from
    Submodule.subset_span ⟨g, hg, rfl⟩

theorem finiteDimensional_spanSubalgebra {G : Type*} [Group G] (K : Subgroup G) [Finite K] :
    FiniteDimensional ℂ (spanSubalgebra K) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ (leftRegular G '' (K : Set G))) :=
    FiniteDimensional.span_of_finite ℂ ((Set.toFinite (K : Set G)).image _)
  let f : spanSubalgebra K →ₗ[ℂ] Submodule.span ℂ (leftRegular G '' (K : Set G)) :=
    { toFun := fun a => ⟨a.1.1, a.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective f
    fun a b h => Subtype.ext (Subtype.ext
      (congrArg (fun y : Submodule.span ℂ (leftRegular G '' (K : Set G)) => (y : Op G)) h))

/-- A finite sum of translations approximates an element in the norm of the trace, using only
translations by group elements at which the element does not vanish. -/
theorem exists_sum_near {G : Type*} [Group G] [DecidableEq G]
    (x : (groupVonNeumannAlgebra G).toStarSubalgebra) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset G, (∀ g ∈ s, (x : Op G) (delta 1) g ≠ 0) ∧ twoNorm (x - ∑ g ∈ s,
      (x : Op G) (delta 1) g • ⟨leftRegular G g, leftRegular_mem g⟩) < ε := by
  classical
  let ξ := (x : Op G) (delta 1)
  obtain ⟨s, hs⟩ := ((lp.hasSum_single (by simp : (2 : ENNReal) ≠ ⊤) ξ).eventually
    (Metric.ball_mem_nhds ξ hε)).exists
  refine ⟨s.filter (fun g => ξ g ≠ 0), fun g hg => (Finset.mem_filter.1 hg).2, ?_⟩
  have hsum : ∑ g ∈ s with ξ g ≠ 0, ξ g • (⟨leftRegular G g, leftRegular_mem g⟩ :
      (groupVonNeumannAlgebra G).toStarSubalgebra) =
      ∑ g ∈ s, ξ g • ⟨leftRegular G g, leftRegular_mem g⟩ :=
    Finset.sum_filter_of_ne fun g _ h h0 => h (by rw [h0, zero_smul])
  rw [twoNorm_eq, show (∑ g ∈ s with ξ g ≠ 0, (x : Op G) (delta 1) g •
    (⟨leftRegular G g, leftRegular_mem g⟩ : (groupVonNeumannAlgebra G).toStarSubalgebra)) =
      _ from hsum]
  have ha : ((∑ g ∈ s, ξ g • (⟨leftRegular G g, leftRegular_mem g⟩ :
      (groupVonNeumannAlgebra G).toStarSubalgebra) :
        (groupVonNeumannAlgebra G).toStarSubalgebra) : Op G) (delta 1) =
      ∑ g ∈ s, lp.single 2 g (ξ g) := by
    simp only [AddSubmonoidClass.coe_finsetSum, sum_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    show ξ g • leftRegular G g (delta 1) = _
    rw [leftRegular_single, mul_one]
    ext k
    by_cases hk : k = g <;> simp [hk]
  show ‖((x : Op G) - _) (delta 1)‖ < ε
  rw [sub_apply, ha, ← dist_eq_norm, dist_comm]
  exact hs

/-- The factor of a group exhausted by an increasing sequence of finite subgroups is
hyperfinite. -/
theorem isHyperfinite_groupVonNeumannAlgebra {G : Type*} [Group G] [IsICC G] [Nontrivial G]
    {K : ℕ → Subgroup G} (hmono : Monotone K) (hfin : ∀ n, Finite (K n))
    (hK : ∀ g, ∃ n, g ∈ K n) :
    IsHyperfinite (groupVonNeumannAlgebra G).toStarSubalgebra := by
  classical
  refine isHyperfinite_of_dense (A := fun n => spanSubalgebra (K n))
    (fun a b hab => spanSubalgebra_mono (hmono hab)) (fun n => ?_) fun x ε hε => ?_
  · have := hfin n
    exact finiteDimensional_spanSubalgebra (K n)
  · choose N hN using hK
    obtain ⟨s, -, hs⟩ := exists_sum_near x hε
    exact ⟨s.sup N, _, sum_mem fun g hg => StarSubalgebra.smul_mem _
      (leftRegular_mem_spanSubalgebra (hmono (Finset.le_sup hg) (hN g))) _, hs⟩

/-- The subfactor of a subgroup of such a group is hyperfinite. -/
theorem isHyperfinite_subgroupSubfactor {G : Type*} [Group G] [IsICC G] [Nontrivial G]
    {K : ℕ → Subgroup G} (hmono : Monotone K) (hfin : ∀ n, Finite (K n))
    (hK : ∀ g, ∃ n, g ∈ K n) (H : Subgroup G) [IsICC H] [Nontrivial H] :
    IsHyperfinite (subgroupSubfactor H) := by
  classical
  let A : ℕ → StarSubalgebra ℂ (subgroupSubfactor H) := fun n =>
    (spanSubalgebra (K n ⊓ H)).comap (subgroupSubalgebra H).subtype
  refine isHyperfinite_of_dense (A := A)
    (fun a b hab x hx => spanSubalgebra_mono (inf_le_inf_right _ (hmono hab)) hx) (fun n => ?_)
    fun x ε hε => ?_
  · have := hfin n
    have : Finite (K n ⊓ H : Subgroup G) :=
      Finite.of_injective (Subgroup.inclusion inf_le_left) (Subgroup.inclusion_injective _)
    have := finiteDimensional_spanSubalgebra (K n ⊓ H)
    let f : A n →ₗ[ℂ] spanSubalgebra (K n ⊓ H) :=
      { toFun := fun a => ⟨a.1.1, a.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact FiniteDimensional.of_injective f fun a b h => Subtype.ext (Subtype.ext
      (congrArg (fun y : spanSubalgebra (K n ⊓ H) => y.1) h))
  · choose N hN using hK
    obtain ⟨s, hs, hlt⟩ := exists_sum_near x.1 hε
    have hH : ∀ g ∈ s, g ∈ H := fun g hg => by
      by_contra h
      exact hs g hg (apply_single_one_eq_zero_of_notMem x.2 h)
    have hmem : ∀ g ∈ s, (⟨leftRegular G g, leftRegular_mem g⟩ :
        (groupVonNeumannAlgebra G).toStarSubalgebra) ∈ subgroupSubalgebra H := fun g hg =>
      mem_subgroupSubalgebra_iff.2 fun z hz =>
        (((StarSubalgebra.mem_centralizer_iff ℂ).1 hz _ ⟨g, hH g hg, rfl⟩).1).symm
    exact ⟨s.sup N, ⟨_, sum_mem fun g hg => StarSubalgebra.smul_mem _ (hmem g hg) _⟩,
      (sum_mem fun g hg => StarSubalgebra.smul_mem (spanSubalgebra (K (s.sup N) ⊓ H))
        (leftRegular_mem_spanSubalgebra
          (Subgroup.mem_inf.2 ⟨hmono (Finset.le_sup hg) (hN g), hH g hg⟩)) _), hlt⟩

end GroupAlgebra

end Canon
