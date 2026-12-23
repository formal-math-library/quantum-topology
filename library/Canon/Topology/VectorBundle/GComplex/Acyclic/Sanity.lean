import Canon.Topology.VectorBundle.GComplex.Acyclic
import Canon.Topology.VectorBundle.GComplex.Sanity
import Canon.Lemmas.Topology.GComplexExactOpen

/-!
# Tests for acyclic complexes of `G`-vector bundles and for supports
-/

namespace Topology

open Bundle Module

universe u v w

namespace GComplex

section General

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v}
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- In every complex the image of `d` on the fibre `E^i_x` lies in the kernel of `d` on the fibre
`E^{i+1}_x`. -/
theorem image_d_subset (E : GComplex.{u, v, w} G X) (i : ℤ) (x : X) :
    (E.d i).toFun '' {y | y.proj = x} ⊆
      {z | z.proj = x ∧ (E.d (i + 1)).toFun z = ⟨z.proj, 0⟩} := by
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨((E.d i).proj_toFun y).trans hy, ?_⟩
  rw [E.d_comp_d, (E.d i).proj_toFun]

/-- The fibres over `x` form an exact complex exactly when every cycle over `x` is a boundary:
each point `z` of `E^{i+1}` over `x` with `d z = 0` is `d y` for a point `y` of `E^i` over `x`. -/
theorem isExactAt_iff (E : GComplex.{u, v, w} G X) (x : X) :
    E.IsExactAt x ↔ ∀ (i : ℤ) (z : TotalSpace ℂ (E.obj (i + 1)).Fiber), z.proj = x →
      (E.d (i + 1)).toFun z = ⟨z.proj, 0⟩ →
        ∃ y : TotalSpace ℂ (E.obj i).Fiber, y.proj = x ∧ (E.d i).toFun y = z := by
  constructor
  · intro h i z hx hz
    have hmem : z ∈ {z : TotalSpace ℂ (E.obj (i + 1)).Fiber |
        z.proj = x ∧ (E.d (i + 1)).toFun z = ⟨z.proj, 0⟩} := ⟨hx, hz⟩
    rw [h i] at hmem
    exact hmem
  · intro h i
    exact Set.Subset.antisymm (fun z hz => h i z hz.1 hz.2) (image_d_subset E i x)

/-- The fibres over `x` form an exact complex exactly when, for the linear maps that `d` induces
on the fibres over `x`, the image of `d : E^i_x → E^{i+1}_x` is the kernel of
`d : E^{i+1}_x → E^{i+2}_x` for every `i`. -/
theorem isExactAt_iff_range_eq_ker (E : GComplex.{u, v, w} G X) (x : X) :
    E.IsExactAt x ↔ ∀ i : ℤ,
      LinearMap.range ((E.d i).fiberMap x) = LinearMap.ker ((E.d (i + 1)).fiberMap x) := by
  rw [isExactAt_iff]
  constructor
  · intro h i
    refine le_antisymm (range_fiberMap_le_ker E i x) fun v hv => ?_
    obtain ⟨y, hy, hyz⟩ := h i ⟨x, v⟩ rfl (by
      rw [(E.d (i + 1)).toFun_mk, LinearMap.mem_ker.1 hv])
    obtain ⟨x', u⟩ := y
    obtain rfl : x' = x := hy
    rw [(E.d i).toFun_mk] at hyz
    exact ⟨u, TotalSpace.mk_inj.1 hyz⟩
  · intro h i z hx hz
    obtain ⟨x', v⟩ := z
    obtain rfl : x' = x := hx
    have hv : v ∈ LinearMap.ker ((E.d (i + 1)).fiberMap x') := by
      rw [(E.d (i + 1)).toFun_mk] at hz
      exact TotalSpace.mk_inj.1 hz
    rw [← h i] at hv
    obtain ⟨u, rfl⟩ := hv
    exact ⟨⟨x', u⟩, rfl, (E.d i).toFun_mk x' u⟩

/-- The fibres over `x` form an exact complex exactly when the linear maps that `d` induces on
them form an exact sequence, in the sense of `Function.Exact`, at every term. -/
theorem isExactAt_iff_exact (E : GComplex.{u, v, w} G X) (x : X) :
    E.IsExactAt x ↔
      ∀ i : ℤ, Function.Exact ((E.d i).fiberMap x) ((E.d (i + 1)).fiberMap x) := by
  rw [isExactAt_iff_range_eq_ker]
  exact forall_congr' fun i => by rw [LinearMap.exact_iff, eq_comm]

/-- A complex is acyclic exactly when its support is empty. -/
theorem isAcyclic_iff_support_eq_empty (E : GComplex.{u, v, w} G X) :
    E.IsAcyclic ↔ E.support = ∅ :=
  ⟨fun h => Set.eq_empty_of_forall_notMem fun x hx => hx (h x),
    fun h x => not_not.1 fun hx => Set.eq_empty_iff_forall_notMem.1 h x hx⟩

/-- In an acyclic complex every cycle is a boundary. -/
theorem IsAcyclic.exists_d_toFun_eq {E : GComplex.{u, v, w} G X} (h : E.IsAcyclic) (i : ℤ)
    (z : TotalSpace ℂ (E.obj (i + 1)).Fiber) (hz : (E.d (i + 1)).toFun z = ⟨z.proj, 0⟩) :
    ∃ y : TotalSpace ℂ (E.obj i).Fiber, (E.d i).toFun y = z := by
  obtain ⟨y, -, hy⟩ := (isExactAt_iff E z.proj).1 (h z.proj) i z rfl hz
  exact ⟨y, hy⟩

/-- If the fibres over `x` form an exact complex, so do the fibres over `g x`. -/
theorem isExactAt_smul (E : GComplex.{u, v, w} G X) (g : G) {x : X} (h : E.IsExactAt x) :
    E.IsExactAt (g • x) := by
  rw [isExactAt_iff] at h ⊢
  intro i z hx hz
  have hp : (g⁻¹ • z).proj = x := by rw [GVectorBundle.proj_smul, hx, inv_smul_smul]
  obtain ⟨y, hy, hyz⟩ := h i (g⁻¹ • z) hp (by
    rw [(E.d (i + 1)).toFun_smul, hz, GVectorBundle.smul_mk_zero, GVectorBundle.proj_smul])
  refine ⟨g • y, by rw [GVectorBundle.proj_smul, hy], ?_⟩
  rw [(E.d i).toFun_smul, hyz, smul_inv_smul]

/-- The support of a complex is a `G`-invariant subset of `X`. -/
theorem smul_mem_support_iff (E : GComplex.{u, v, w} G X) (g : G) (x : X) :
    g • x ∈ E.support ↔ x ∈ E.support :=
  not_congr ⟨fun h => by
    have h' := isExactAt_smul E g⁻¹ h
    rwa [inv_smul_smul] at h', isExactAt_smul E g⟩

/-- A point `x` lies in the support when, for some `i`, the fibre `E^i_x` is zero, the fibre
`E^{i+1}_x` is not zero and `d` vanishes on `E^{i+1}_x`: then `E^{i+1}_x` is the kernel of `d`
while the image of `d` is zero. -/
theorem mem_support_of_nontrivial (E : GComplex.{u, v, w} G X) (i : ℤ) (x : X)
    (h0 : Subsingleton ((E.obj i).Fiber x)) (h1 : Nontrivial ((E.obj (i + 1)).Fiber x))
    (hd : ∀ v : (E.obj (i + 1)).Fiber x, (E.d (i + 1)).toFun ⟨x, v⟩ = ⟨x, 0⟩) :
    x ∈ E.support := by
  intro hex
  rw [isExactAt_iff] at hex
  obtain ⟨v, hv⟩ := exists_ne (0 : (E.obj (i + 1)).Fiber x)
  obtain ⟨y, hy, hyz⟩ := hex i ⟨x, v⟩ rfl (hd v)
  obtain ⟨x', u⟩ := y
  obtain rfl : x' = x := hy
  rw [Subsingleton.elim u 0, (E.d i).toFun_mk_zero] at hyz
  exact hv (TotalSpace.mk_inj.1 hyz).symm

/-- The support of a complex with zero differentials is the set of the points over which some
term has a non-zero fibre. In particular a non-zero bundle placed in a single degree is not an
acyclic complex. -/
theorem support_ofObj (obj : ℤ → GVectorBundle.{u, v, w} G X)
    (h : {i : ℤ | ∃ x, Nontrivial ((obj i).Fiber x)}.Finite) :
    (ofObj obj h).support = {x | ∃ i, Nontrivial ((obj i).Fiber x)} := by
  ext x
  constructor
  · intro hx
    by_contra hne
    refine hx ((isExactAt_iff _ x).2 fun i z hz _ => ?_)
    obtain ⟨x', v⟩ := z
    obtain rfl : x' = x := hz
    have hs : Subsingleton ((obj (i + 1)).Fiber x') :=
      not_nontrivial_iff_subsingleton.1 fun hn => hne ⟨i + 1, hn⟩
    exact ⟨⟨x', 0⟩, rfl, congrArg (TotalSpace.mk x') (Subsingleton.elim _ _)⟩
  · rintro ⟨j, hj⟩ hex
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [isExactAt_iff] at hex
    obtain ⟨v, hv⟩ := exists_ne (0 : (obj (i + 1)).Fiber x)
    obtain ⟨y, hy, hyz⟩ := hex i ⟨x, v⟩ rfl rfl
    obtain ⟨x', u⟩ := y
    obtain rfl : x' = x := hy
    exact hv (TotalSpace.mk_inj.1 hyz).symm

/-- A complex with zero differentials is acyclic exactly when all its terms are zero. -/
theorem isAcyclic_ofObj_iff (obj : ℤ → GVectorBundle.{u, v, w} G X)
    (h : {i : ℤ | ∃ x, Nontrivial ((obj i).Fiber x)}.Finite) :
    (ofObj obj h).IsAcyclic ↔ ∀ i x, Subsingleton ((obj i).Fiber x) := by
  rw [isAcyclic_iff_support_eq_empty, support_ofObj, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro hs i x
    exact not_nontrivial_iff_subsingleton.1 fun hn => hs x ⟨i, hn⟩
  · rintro hs x ⟨i, hn⟩
    exact not_nontrivial_iff_subsingleton.2 (hs i x) hn

/-- In an acyclic complex `d` is injective on each fibre `E^{i+1}_x` for which `E^i_x` is zero. So
an acyclic complex `0 → E⁰ → E¹ → 0` has `d` bijective on every fibre. -/
theorem IsAcyclic.eq_zero_of_d_toFun_eq {E : GComplex.{u, v, w} G X} (h : E.IsAcyclic) (i : ℤ)
    (x : X) (h0 : Subsingleton ((E.obj i).Fiber x)) (v : (E.obj (i + 1)).Fiber x)
    (hv : (E.d (i + 1)).toFun ⟨x, v⟩ = ⟨x, 0⟩) : v = 0 := by
  obtain ⟨y, hy, hyz⟩ := (isExactAt_iff E x).1 (h x) i ⟨x, v⟩ rfl hv
  obtain ⟨x', u⟩ := y
  obtain rfl : x' = x := hy
  rw [Subsingleton.elim u 0, (E.d i).toFun_mk_zero] at hyz
  exact (TotalSpace.mk_inj.1 hyz).symm

/-- In an acyclic complex `d` maps the fibre `E^i_x` onto each fibre `E^{i+1}_x` for which
`E^{i+2}_x` is zero. -/
theorem IsAcyclic.exists_d_toFun_mk_eq {E : GComplex.{u, v, w} G X} (h : E.IsAcyclic) (i : ℤ)
    (x : X) (h2 : Subsingleton ((E.obj (i + 1 + 1)).Fiber x)) (v : (E.obj (i + 1)).Fiber x) :
    ∃ u : (E.obj i).Fiber x, (E.d i).toFun ⟨x, u⟩ = ⟨x, v⟩ := by
  obtain ⟨y, hy, hyz⟩ := (isExactAt_iff E x).1 (h x) i ⟨x, v⟩ rfl (by
    rw [(E.d (i + 1)).toFun_mk]
    exact congrArg (TotalSpace.mk x) (Subsingleton.elim _ _))
  obtain ⟨x', u⟩ := y
  obtain rfl : x' = x := hy
  exact ⟨u, hyz⟩

/-- Isomorphic complexes have exact fibres over the same points: if `f : E^• → F^•` and
`f' : F^• → E^•` are morphisms of complexes with `f ∘ f'` the identity, and the fibres of `E^•`
over `x` form an exact complex, then so do the fibres of `F^•`. -/
theorem isExactAt_of_hom {E F : GComplex.{u, v, w} G X} (f : E.Hom F) (f' : F.Hom E)
    (hf : ∀ i z, (f.f i).toFun ((f'.f i).toFun z) = z) {x : X} (h : E.IsExactAt x) :
    F.IsExactAt x := by
  rw [isExactAt_iff] at h ⊢
  intro i z hx hz
  obtain ⟨y, hy, hyz⟩ := h i ((f'.f (i + 1)).toFun z)
    (((f'.f (i + 1)).proj_toFun z).trans hx) (by
      rw [(f'.f (i + 1)).proj_toFun]
      exact f'.d_toFun_eq_zero (i + 1) z hz)
  refine ⟨(f.f i).toFun y, ((f.f i).proj_toFun y).trans hy, ?_⟩
  rw [← f.comm, hyz, hf]

/-- Isomorphic complexes have the same support. -/
theorem support_eq_of_hom {E F : GComplex.{u, v, w} G X} (f : E.Hom F) (f' : F.Hom E)
    (hf : ∀ i z, (f.f i).toFun ((f'.f i).toFun z) = z)
    (hf' : ∀ i z, (f'.f i).toFun ((f.f i).toFun z) = z) : E.support = F.support :=
  Set.ext fun _ => not_congr ⟨isExactAt_of_hom f f' hf, isExactAt_of_hom f' f hf'⟩

/-- The support of a complex is a closed subset of `X`: the points over which the fibres form an
exact complex make up an open set. -/
theorem isClosed_support (E : GComplex.{u, v, w} G X) : IsClosed E.support :=
  isOpen_compl_iff.mp (by
    simpa [support, IsExactAt, Set.compl_ofPred] using E.isOpen_setOf_forall_kernel_eq_image)

/-- The support of a complex on a compact space is compact. -/
theorem isCompact_support [CompactSpace X] (E : GComplex.{u, v, w} G X) :
    IsCompact E.support :=
  E.isClosed_support.isCompact

end General

namespace Koszul

open _root_.Topology.GVectorBundle

/-- For `x ≠ 0` the sequence `ℂᵃ → ℂᵇ → ℂᶜ` of the maps `x • ones` is exact at `ℂᵇ` when
`b = 0`, and when `b = 1` and one of `a`, `c` is `1`. -/
theorem exists_smul_ones_eq {a b c : ℕ} (h : b = 0 ∨ b = 1 ∧ (a = 1 ∨ c = 1)) {x : ℂ}
    (hx : x ≠ 0) (v : Fin b → ℂ) (hv : (x • ones b c) v = 0) :
    ∃ u : Fin a → ℂ, (x • ones a b) u = v := by
  rcases h with rfl | ⟨rfl, rfl | rfl⟩
  · exact ⟨0, Subsingleton.elim _ _⟩
  · refine ⟨fun _ => x⁻¹ * v 0, funext fun k => ?_⟩
    rw [LinearMap.smul_apply, Pi.smul_apply, ones_apply, Fin.sum_univ_one, smul_eq_mul,
      mul_inv_cancel_left₀ hx, Subsingleton.elim k 0]
  · refine ⟨0, ?_⟩
    have h0 := congrFun hv 0
    rw [LinearMap.smul_apply, Pi.smul_apply, ones_apply, smul_eq_mul, Pi.zero_apply,
      mul_eq_zero, sum_eq_zero_iff rfl] at h0
    rw [map_zero, h0.resolve_left hx]

/-- The ranks of three consecutive terms of the Koszul complex. -/
theorem rank_cases (i : ℤ) :
    rank (i + 1) = 0 ∨ rank (i + 1) = 1 ∧ (rank i = 1 ∨ rank (i + 1 + 1) = 1) := by
  unfold rank
  split_ifs <;> omega

/-- Over each `x ≠ 0` the fibres of the Koszul complex form the exact complex
`0 → ℂ → ℂ → 0` with the isomorphism `v ↦ x v`. -/
theorem isExactAt_koszul (m : ℤ) {x : ℂ} (hx : x ≠ 0) : (koszul m).IsExactAt x := by
  rw [isExactAt_iff]
  intro i z hz hd
  obtain ⟨x', v⟩ := z
  obtain rfl : x' = x := hz
  obtain ⟨u, hu⟩ := exists_smul_ones_eq (a := rank i) (rank_cases i) hx v
    (TotalSpace.mk_inj.1 hd)
  exact ⟨⟨x', u⟩, rfl, congrArg (TotalSpace.mk x') hu⟩

/-- Over `0` the fibres of the Koszul complex form the complex `0 → ℂ → ℂ → 0` with the zero
map, which is not exact: `0` lies in the support. -/
theorem zero_mem_support_koszul (m : ℤ) : (0 : ℂ) ∈ (koszul m).support := by
  have h0 : IsEmpty (Fin (rank (-1))) := Fin.isEmpty
  have h1 : Nonempty (Fin (rank (-1 + 1))) := ⟨⟨0, by decide⟩⟩
  refine mem_support_of_nontrivial (koszul m) (-1) 0
    (inferInstanceAs (Subsingleton (Fin (rank (-1)) → ℂ)))
    (inferInstanceAs (Nontrivial (Fin (rank (-1 + 1)) → ℂ))) fun v => ?_
  exact (d_koszul_mk m (-1 + 1) 0 v).trans
    (congrArg (TotalSpace.mk 0) (funext fun _ => zero_mul _))

/-- The support of the Koszul complex of the plane is the origin. -/
theorem support_koszul (m : ℤ) : (koszul m).support = {0} := by
  ext x
  refine ⟨fun hx => ?_, ?_⟩
  · by_contra h
    exact hx (isExactAt_koszul m h)
  · rintro rfl
    exact zero_mem_support_koszul m

/-- Non-example: the Koszul complex is not acyclic. -/
theorem not_isAcyclic_koszul (m : ℤ) : ¬ (koszul m).IsAcyclic :=
  fun h => zero_mem_support_koszul m (h 0)

/-- The support of the Koszul complex is compact, although the plane is not. -/
theorem isCompact_support_koszul (m : ℤ) : IsCompact (koszul m).support := by
  rw [support_koszul]
  exact isCompact_singleton

/-- The complex `0 → ℂ × ℂ(m) → ℂ × ℂ(m) → 0` on the plane, in degrees `0` and `1`, whose
differential is the identity `d (x, v) = (x, v)`; here `g` in `ℂˣ` acts on `ℂ(m)` by `gᵐ`. -/
noncomputable def unit (m : ℤ) : GComplex.{0, 0, 0} ℂˣ ℂ where
  obj i := trivial ℂ (rank i) (weightRep (rank i) m) (continuous_weightRep _ _)
  d i := trivialHom (fun _ => (1 : ℂ) • ones (rank i) (rank (i + 1)))
    (((1 : ℂ) • ones _ _).continuous_of_finiteDimensional.comp continuous_snd)
    fun g x v => by simp only [weightRep_apply, map_smul]
  d_comp_d i z := congrArg (TotalSpace.mk z.proj) <| smul_ones_smul_ones
    (by unfold rank; split_ifs <;> omega) 1 z.snd
  finite_nontrivial := (koszul 0).finite_nontrivial

/-- The differential of `unit m` is the identity from the term of degree `0` to the term of
degree `1`, where a vector of `ℂ¹` is read as its coordinate. -/
theorem d_unit_mk (m i : ℤ) (x : ℂ) (v : Fin (rank i) → ℂ) :
    ((unit m).d i).toFun ⟨x, v⟩ = ⟨x, fun _ => ∑ j, v j⟩ :=
  congrArg (TotalSpace.mk x) (funext fun k => by
    rw [LinearMap.smul_apply, Pi.smul_apply, ones_apply, one_smul])

/-- Example: the complex `0 → ℂ × ℂ(m) → ℂ × ℂ(m) → 0` with the identity as differential is
acyclic. -/
theorem isAcyclic_unit (m : ℤ) : (unit m).IsAcyclic := by
  intro x
  rw [isExactAt_iff]
  intro i z hz hd
  obtain ⟨x', v⟩ := z
  obtain rfl : x' = x := hz
  obtain ⟨u, hu⟩ := exists_smul_ones_eq (a := rank i) (rank_cases i) one_ne_zero v
    (TotalSpace.mk_inj.1 hd)
  exact ⟨⟨x', u⟩, rfl, congrArg (TotalSpace.mk x') hu⟩

/-- The support of the complex `0 → ℂ × ℂ(m) → ℂ × ℂ(m) → 0` with the identity as differential
is empty. -/
theorem support_unit (m : ℤ) : (unit m).support = ∅ :=
  (isAcyclic_iff_support_eq_empty _).1 (isAcyclic_unit m)

/-- The terms of the Koszul complex with zero differentials form a complex whose support is the
whole plane: exactness depends on the differentials and not only on the terms. -/
theorem support_ofObj_koszul (m : ℤ) :
    (ofObj (koszul m).obj (koszul m).finite_nontrivial).support = Set.univ := by
  rw [support_ofObj]
  refine Set.eq_univ_of_forall fun x => ⟨0, ?_⟩
  have h1 : Nonempty (Fin (rank 0)) := ⟨⟨0, by decide⟩⟩
  exact inferInstanceAs (Nontrivial (Fin (rank 0) → ℂ))

end Koszul

end GComplex

end Topology
