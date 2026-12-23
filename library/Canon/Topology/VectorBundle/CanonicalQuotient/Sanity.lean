import Canon.Topology.VectorBundle.CanonicalQuotient
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.VectorBundle.Constructions

/-!
# Tests for the canonical bundle over the deleted total space

The fibre over a nonzero vector `v` is the quotient by the line `ℂ v`: it has dimension one less
than the bundle, the vector `v` itself goes to zero, and for a linear functional that does not
vanish at `v` (such as the Hermitian product with `v`) its kernel, the orthogonal complement of
`v`, maps isomorphically onto the fibre. The topology of the total space is the quotient
topology of the pulled back bundle, so the bundle structure involves no choice.
-/

namespace CanonicalQuotientSanity

universe u

open Bundle Set Topology Bundle.canonicalQuotient

noncomputable section

section Fibre

variable {B : Type u} (F : Type u) (E : B → Type u) [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℂ (E b)]

/-- The vector `v` itself has class zero in the fibre over `v`. -/
theorem mkQ_self (v : nonzeroVectors F E) : mkQ v v.1.snd = 0 :=
  (mkQ_eq_zero_iff v _).2 (Submodule.mem_span_singleton_self _)

/-- A vector has class zero in the fibre over `v` exactly when it is a complex multiple of
`v`. -/
theorem mkQ_eq_zero_iff_exists (v : nonzeroVectors F E) (u : E v.1.proj) :
    mkQ v u = 0 ↔ ∃ c : ℂ, c • v.1.snd = u := by
  rw [mkQ_eq_zero_iff, Submodule.mem_span_singleton]

/-- Two vectors have the same class in the fibre over `v` exactly when they differ by a
complex multiple of `v`. -/
theorem mkQ_eq_mkQ_iff (v : nonzeroVectors F E) (u u' : E v.1.proj) :
    mkQ v u = mkQ v u' ↔ ∃ c : ℂ, u = u' + c • v.1.snd := by
  rw [← sub_eq_zero, ← map_sub, mkQ_eq_zero_iff_exists]
  exact exists_congr fun c => by rw [eq_comm, sub_eq_iff_eq_add']

/-- Description (a) of the fibre: for a linear functional `ℓ` on the fibre through `v` with
`ℓ v ≠ 0`, the kernel of `ℓ` maps bijectively onto the fibre of the canonical bundle over `v`.
For a Hermitian metric and `ℓ = ⟨·, v⟩` the kernel is the space of the vectors orthogonal
to `v`. -/
theorem bijective_mkQ_ker (v : nonzeroVectors F E) (ℓ : E v.1.proj →ₗ[ℂ] ℂ)
    (hℓ : ℓ v.1.snd ≠ 0) :
    Function.Bijective fun u : LinearMap.ker ℓ => mkQ v (u : E v.1.proj) := by
  constructor
  · intro u u' h
    obtain ⟨c, hc⟩ := (mkQ_eq_mkQ_iff F E v _ _).1 h
    have h2 := congrArg ℓ hc
    rw [map_add, map_smul, u.2, u'.2, zero_add, smul_eq_mul, eq_comm, mul_eq_zero] at h2
    rw [h2.resolve_right hℓ, zero_smul, add_zero] at hc
    exact Subtype.ext hc
  · intro q
    obtain ⟨u, rfl⟩ := mkQ_surjective v q
    refine ⟨⟨u - (ℓ u / ℓ v.1.snd) • v.1.snd, ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hℓ, sub_self]
    · change mkQ v (u - (ℓ u / ℓ v.1.snd) • v.1.snd) = mkQ v u
      rw [map_sub, map_smul, mkQ_self, smul_zero, sub_zero]

end Fibre

section General

variable {B : Type u} [TopologicalSpace B] (F : Type u) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (E : B → Type u) [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℂ F E]

/-- The fibres of the bundle have the dimension of the model fibre. -/
theorem finrank_fiber (b : B) : Module.finrank ℂ (E b) = Module.finrank ℂ F :=
  ((trivializationAt F E b).continuousLinearEquivAt ℂ b
    (mem_baseSet_trivializationAt F E b)).toLinearEquiv.finrank_eq

/-- Over a zero vector the quotient by the line it spans would be the whole fibre, of
dimension `n` and not `n - 1`: the zero section has to be deleted. -/
theorem finrank_quotient_span_zero (b : B) :
    Module.finrank ℂ (E b ⧸ (ℂ ∙ (0 : E b))) = Module.finrank ℂ F := by
  rw [Submodule.span_zero_singleton, ← finrank_fiber F E b]
  exact (Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq

variable [FiniteDimensional ℂ F]

/-- The fibres of the canonical bundle have dimension `n - 1`, for a bundle of fibre
dimension `n`. -/
theorem finrank_canonicalQuotient (v : nonzeroVectors F E) :
    Module.finrank ℂ (Fiber F E v) = Module.finrank ℂ F - 1 := by
  have : FiniteDimensional ℂ (E v.1.proj) :=
    ((trivializationAt F E v.1.proj).continuousLinearEquivAt ℂ v.1.proj
      (mem_baseSet_trivializationAt F E v.1.proj)).symm.toLinearEquiv.finiteDimensional
  have h := Submodule.finrank_quotient_add_finrank (ℂ ∙ v.1.snd)
  rw [finrank_span_singleton v.2, finrank_fiber F E] at h
  exact Nat.eq_sub_of_add_eq h

/-- The same dimension, read off the bundle structure `canonicalQuotient`: each fibre is
linearly homeomorphic to the model fibre `ℂ^(n - 1)`. -/
theorem nonempty_continuousLinearEquiv (v : nonzeroVectors F E) :
    Nonempty (Fiber F E v ≃L[ℂ] ModelFiber F) :=
  ⟨(trivializationAt (ModelFiber F) (Fiber F E) v).continuousLinearEquivAt ℂ v
    (mem_baseSet_trivializationAt (ModelFiber F) (Fiber F E) v)⟩

/-- The fibre of the canonical bundle over `v` is not the whole fibre through `v`: the pulled
back bundle is not the canonical bundle. -/
theorem not_nonempty_linearEquiv (v : nonzeroVectors F E) :
    ¬ Nonempty (E v.1.proj ≃ₗ[ℂ] Fiber F E v) := by
  rintro ⟨f⟩
  have h := f.finrank_eq
  rw [finrank_canonicalQuotient, finrank_fiber F E] at h
  have hpos : 0 < Module.finrank ℂ (E v.1.proj) := by
    have : FiniteDimensional ℂ (E v.1.proj) :=
      ((trivializationAt F E v.1.proj).continuousLinearEquivAt ℂ v.1.proj
        (mem_baseSet_trivializationAt F E v.1.proj)).symm.toLinearEquiv.finiteDimensional
    exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨v.1.snd, v.2⟩
  rw [finrank_fiber F E] at hpos
  omega

/-- The total space of the bundle pulled back to the deleted total space along the
projection: the pairs of a nonzero vector `v` and a vector `u` of the fibre through `v`. -/
abbrev PulledBack : Type _ := TotalSpace F ((fun v : nonzeroVectors F E => v.1.proj) *ᵖ E)

/-- The map of total spaces from the bundle pulled back to the deleted total space onto the
canonical bundle: the pair of a nonzero vector `v` and a vector `u` of the fibre through `v`
goes to the class of `u` over `v`. -/
def quotientMap (p : PulledBack F E) : TotalSpace (ModelFiber F) (Fiber F E) :=
  ⟨p.proj, mkQ p.proj p.snd⟩

omit [TopologicalSpace B] [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℂ F E] [FiniteDimensional ℂ F] in
theorem quotientMap_surjective : Function.Surjective (quotientMap F E) := by
  rintro ⟨v, q⟩
  obtain ⟨u, rfl⟩ := mkQ_surjective v q
  exact ⟨⟨v, u⟩, rfl⟩

/-- The trivialization of the canonical bundle `canonicalQuotient` at `v₀` is the chart given
by the trivialization of the bundle at the base point of `v₀` and a splitting `Ψ` of the model
fibre in which the coordinates of `v₀` have nonzero first component. -/
theorem exists_chart (v₀ : nonzeroVectors F E) :
    ∃ Ψ : F ≃L[ℂ] ℂ × ModelFiber F,
      (canonicalQuotient F E).pretrivializationAt v₀ =
        pretrivialization (trivializationAt F E v₀.1.proj) Ψ ∧
      v₀ ∈ chartBase (trivializationAt F E v₀.1.proj) Ψ ∧
      (∀ z, trivializationAt (ModelFiber F) (Fiber F E) v₀ z =
        chartFun (trivializationAt F E v₀.1.proj) Ψ z) ∧
      (trivializationAt (ModelFiber F) (Fiber F E) v₀).source =
        TotalSpace.proj ⁻¹' chartBase (trivializationAt F E v₀.1.proj) Ψ :=
  ⟨_, rfl, (canonicalQuotient F E).mem_base_pretrivializationAt v₀, fun _ => rfl, rfl⟩

omit [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℂ F E]
  [FiniteDimensional ℂ F] in
/-- The chart of the canonical bundle given by a trivialization `e` and a splitting `Ψ`, read
on the class of `u` over `v`: the transverse coordinate of `e u` with respect to `e v`. -/
theorem chartFun_quotientMap (e : Trivialization F (π F E)) [e.IsLinear ℂ]
    (Ψ : F ≃L[ℂ] ℂ × ModelFiber F) (p : PulledBack F E) (hp : p.proj.1.proj ∈ e.baseSet) :
    (chartFun e Ψ (quotientMap F E p)).2 =
      coord Ψ (e p.proj.1).2 (e (Pullback.lift _ p)).2 :=
  congrArg₂ (fun w u => coord Ψ w u) (chartVec_eq e hp)
    (congrFun (e.coe_linearMapAt_of_mem hp) p.snd)

/-- The map of the pulled back bundle onto the canonical bundle is continuous. -/
theorem continuous_quotientMap : Continuous (quotientMap F E) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(Pullback.continuous_proj F E _).continuousAt, ?_⟩
  obtain ⟨Ψ, -, -, hfun, -⟩ := exists_chart F E (quotientMap F E p₀).proj
  simp only [hfun]
  set e := trivializationAt F E p₀.proj.1.proj with he
  have hb₀ : p₀.proj.1.proj ∈ e.baseSet := mem_baseSet_trivializationAt F E _
  have hproj : Continuous fun p : PulledBack F E => p.proj.1 :=
    continuous_subtype_val.comp (Pullback.continuous_proj F E _)
  have hw : ContinuousAt (fun p : PulledBack F E => (e p.proj.1).2) p₀ :=
    (ContinuousAt.comp (f := fun p : PulledBack F E => p.proj.1)
      (e.continuousAt (e.mem_source.2 hb₀)) hproj.continuousAt).snd
  have hu : ContinuousAt (fun p : PulledBack F E => (e (Pullback.lift _ p)).2) p₀ :=
    (ContinuousAt.comp (f := fun p : PulledBack F E => Pullback.lift _ p)
      (e.continuousAt (e.mem_source.2 hb₀)) (Pullback.continuous_lift F E _).continuousAt).snd
  have hev : ∀ᶠ p : PulledBack F E in 𝓝 p₀, p.proj.1.proj ∈ e.baseSet :=
    ((FiberBundle.continuous_proj F E).comp hproj).continuousAt (e.open_baseSet.mem_nhds hb₀)
  exact (((continuous_coord Ψ).continuousAt.comp hw).clm_apply hu).congr
    (hev.mono fun p hp => (chartFun_quotientMap F E e Ψ p hp).symm)

/-- The class map of the pulled back bundle, written out: it takes a nonzero vector `v` and a
vector `u` of the fibre through `v` to the class of `u` over `v`, continuously. -/
theorem continuous_mk_mkQ :
    Continuous fun p : TotalSpace F ((fun v : nonzeroVectors F E => v.1.proj) *ᵖ E) =>
      (TotalSpace.mk p.proj (mkQ p.proj p.snd) : TotalSpace (ModelFiber F) (Fiber F E)) :=
  continuous_quotientMap F E

/-- The topology of the canonical bundle `canonicalQuotient` is the quotient topology of the
total space of the pulled back bundle: a set of classes is open exactly when the set of the
pairs `(v, u)` with class in it is open. So the bundle structure does not depend on the charts
used to build it. -/
theorem isQuotientMap_quotientMap : IsQuotientMap (quotientMap F E) := by
  refine ⟨.of_isOpen_preimage_iff_isOpen fun s =>
    ⟨fun hs => ?_, fun hs => hs.preimage (continuous_quotientMap F E)⟩, quotientMap_surjective F E⟩
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨Ψ, -, -, hfun, hsource⟩ := exists_chart F E x.proj
  set e := trivializationAt F E x.proj.1.proj with he
  set P := trivializationAt (ModelFiber F) (Fiber F E) x.proj with hP
  let σ : TotalSpace (ModelFiber F) (Fiber F E) → PulledBack F E := fun z =>
    ⟨z.proj, e.symmₗ ℂ z.proj.1.proj (lift Ψ (chartVec e z.proj) (P z).2)⟩
  have hσ : ∀ z ∈ P.source, quotientMap F E (σ z) = z := by
    intro z hz
    rw [hsource] at hz
    have h := chartInv_chartFun e Ψ hz
    rw [← hfun z] at h
    exact h
  have hσc : ContinuousOn σ P.source := by
    rw [(inducing_pullbackTotalSpaceEmbedding F E _).continuousOn_iff]
    have h1 : ContinuousOn (fun z : TotalSpace (ModelFiber F) (Fiber F E) =>
        chartVec e z.proj) P.source :=
      (continuousOn_chartVec e).comp (FiberBundle.continuous_proj _ _).continuousOn
        fun z hz => by rw [hsource] at hz; exact hz.1
    have h2 : ContinuousOn (fun z : TotalSpace (ModelFiber F) (Fiber F E) =>
        lift Ψ (chartVec e z.proj) (P z).2) P.source := by
      unfold lift
      refine Ψ.symm.continuous.comp_continuousOn (continuousOn_const.prodMk ?_)
      refine ContinuousOn.smul (((continuous_fst.comp Ψ.continuous).comp_continuousOn h1).inv₀
        fun z hz => ?_) (continuous_snd.comp_continuousOn P.continuousOn)
      rw [hsource] at hz
      exact hz.2
    have h3 : ContinuousOn (fun z : TotalSpace (ModelFiber F) (Fiber F E) =>
        TotalSpace.mk' F z.proj.1.proj
          (e.symm z.proj.1.proj (lift Ψ (chartVec e z.proj) (P z).2))) P.source :=
      e.continuousOn_symm.comp
        (((FiberBundle.continuous_proj F E).comp (continuous_subtype_val.comp
          (FiberBundle.continuous_proj _ _))).continuousOn.prodMk h2)
        fun z hz => by
          rw [hsource] at hz
          exact ⟨hz.1, mem_univ _⟩
    refine (FiberBundle.continuous_proj _ _).continuousOn.prodMk (h3.congr fun z hz => ?_)
    rw [hsource] at hz
    change TotalSpace.mk z.proj.1.proj (e.symmₗ ℂ z.proj.1.proj _) = _
    rw [e.coe_symmₗ hz.1]
  have hsub : P.source ∩ σ ⁻¹' (quotientMap F E ⁻¹' s) ⊆ s := by
    rintro z ⟨hz, hz'⟩
    rw [mem_preimage, mem_preimage, hσ z hz] at hz'
    exact hz'
  have hxs : x ∈ P.source := FiberBundle.mem_trivializationAt_proj_source
  refine Filter.mem_of_superset ((hσc.isOpen_inter_preimage P.open_source hs).mem_nhds
    ⟨hxs, ?_⟩) hsub
  rw [mem_preimage, mem_preimage, hσ x hxs]
  exact hx

/-- The topology of the total space of `canonicalQuotient` is coinduced from the pulled back
bundle by the quotient map. -/
theorem totalSpaceTopology_eq_coinduced :
    (canonicalQuotient F E).totalSpaceTopology =
      TopologicalSpace.coinduced (quotientMap F E) inferInstance :=
  (isQuotientMap_quotientMap F E).eq_coinduced

/-- For a line bundle the canonical bundle has zero fibres. -/
theorem subsingleton_of_finrank_eq_one (h : Module.finrank ℂ F = 1)
    (v : nonzeroVectors F E) : Subsingleton (Fiber F E v) := by
  obtain ⟨f⟩ := nonempty_continuousLinearEquiv F E v
  have : IsEmpty (Fin (Module.finrank ℂ F - 1)) := by
    rw [h]
    exact Fin.isEmpty
  exact f.toEquiv.subsingleton

/-- The charts given by the trivializations of the bundle and the splittings of the model
fibre all belong to the atlas of `canonicalQuotient`. -/
theorem pretrivialization_mem_atlas (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
    (Ψ : F ≃L[ℂ] ℂ × ModelFiber F) :
    pretrivialization e Ψ ∈ (canonicalQuotient F E).pretrivializationAtlas :=
  ⟨e, inferInstance, Ψ, rfl⟩

/-- A continuous family of vectors of the fibres of the bundle along the nonzero vectors gives
a continuous section of the canonical bundle `canonicalQuotient`. -/
theorem continuous_section (s : ∀ v : nonzeroVectors F E, E v.1.proj)
    (hs : Continuous fun v : nonzeroVectors F E => (⟨v.1.proj, s v⟩ : TotalSpace F E)) :
    Continuous fun v : nonzeroVectors F E =>
      (⟨v, mkQ v (s v)⟩ : TotalSpace (ModelFiber F) (Fiber F E)) := by
  have h : Continuous fun v : nonzeroVectors F E => (⟨v, s v⟩ : PulledBack F E) := by
    rw [(inducing_pullbackTotalSpaceEmbedding F E _).continuous_iff]
    exact continuous_id.prodMk hs
  exact (continuous_quotientMap F E).comp h

omit [TopologicalSpace B] [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℂ F E] [FiniteDimensional ℂ F] in
/-- The tautological section, which sends a nonzero vector `v` to the class of `v` over `v`,
is the zero section of the canonical bundle. -/
theorem tautological_section_eq_zero (v : nonzeroVectors F E) :
    quotientMap F E ⟨v, v.1.snd⟩ = ⟨v, 0⟩ :=
  congrArg (TotalSpace.mk v) (mkQ_self F E v)

end General

section TrivialPlane

variable (B : Type)

/-- The plane `ℂ²`, the model fibre of the trivial plane bundle. -/
abbrev Plane : Type := EuclideanSpace ℂ (Fin 2)

/-- The determinant of two vectors of `ℂ²`, as a linear functional of the first. -/
def detWith (w : Plane) : Plane →ₗ[ℂ] ℂ :=
  w 1 • (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℂ] ℂ).toLinearMap -
    w 0 • (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℂ] ℂ).toLinearMap

theorem detWith_apply (w u : Plane) : detWith w u = u 0 * w 1 - u 1 * w 0 := by
  have h0 : (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℂ] ℂ) u = u 0 := rfl
  have h1 : (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℂ] ℂ) u = u 1 := rfl
  simp only [detWith, LinearMap.sub_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    h0, h1, smul_eq_mul]
  ring

theorem detWith_eq_zero_iff {w : Plane} (hw : w ≠ 0) (u : Plane) :
    detWith w u = 0 ↔ ∃ c : ℂ, c • w = u := by
  rw [detWith_apply]
  constructor
  · intro h
    by_cases h0 : w 0 = 0
    · have h1 : w 1 ≠ 0 := by
        intro h1
        apply hw
        ext i
        fin_cases i
        · simpa using h0
        · simpa using h1
      rw [h0, mul_zero, sub_zero, mul_eq_zero] at h
      refine ⟨u 1 / w 1, ?_⟩
      ext i
      fin_cases i
      · simpa [h0] using (h.resolve_right h1).symm
      · simpa using div_mul_cancel₀ (u 1) h1
    · refine ⟨u 0 / w 0, ?_⟩
      ext i
      fin_cases i
      · simpa using div_mul_cancel₀ (u 0) h0
      · have h2 : u 0 / w 0 * w 1 = u 1 := by
          rw [div_mul_eq_mul_div, div_eq_iff h0]
          exact sub_eq_zero.1 h
        simpa using h2
  · rintro ⟨c, rfl⟩
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring

/-- The canonical bundle of the trivial plane bundle `B × ℂ²`: in the fibre over `v`, the
class of `u` vanishes exactly when the determinant of `u` and `v` does. -/
theorem mkQ_eq_zero_iff_det (v : nonzeroVectors Plane (Trivial B Plane)) (u : Plane) :
    mkQ v u = 0 ↔ u 0 * (v.1.snd : Plane) 1 - u 1 * (v.1.snd : Plane) 0 = 0 := by
  rw [mkQ_eq_zero_iff_exists, ← detWith_apply]
  exact (detWith_eq_zero_iff v.2 u).symm

/-- The fibre coordinate of the canonical bundle of the trivial plane bundle: the class of `u`
over `v` goes to the determinant of `u` and `v`. -/
def detCoord (z : TotalSpace (ModelFiber Plane) (Fiber Plane (Trivial B Plane))) :
    ℂ :=
  (ℂ ∙ z.proj.1.snd).liftQ (detWith z.proj.1.snd)
    ((Submodule.span_singleton_le_iff_mem _ _).2 (by
      rw [LinearMap.mem_ker, detWith_apply]
      exact sub_eq_zero.2 (mul_comm _ _))) z.snd

theorem detCoord_mk (v : nonzeroVectors Plane (Trivial B Plane)) (u : Plane) :
    detCoord B ⟨v, mkQ v u⟩ = u 0 * (v.1.snd : Plane) 1 - u 1 * (v.1.snd : Plane) 0 :=
  detWith_apply _ _

/-- The determinant coordinate is continuous on the total space of the canonical bundle
`canonicalQuotient` of the trivial plane bundle. -/
theorem continuous_detCoord [TopologicalSpace B] : Continuous (detCoord B) := by
  rw [(isQuotientMap_quotientMap Plane (Trivial B Plane)).continuous_iff]
  have h1 : Continuous fun p : PulledBack Plane (Trivial B Plane) =>
      (TotalSpace.toProd B Plane (Pullback.lift _ p)).2 :=
    continuous_snd.comp ((Bundle.Trivial.isInducing_toProd B Plane).continuous.comp
      (Pullback.continuous_lift _ _ _))
  have h2 : Continuous fun p : PulledBack Plane (Trivial B Plane) =>
      (TotalSpace.toProd B Plane p.proj.1).2 :=
    continuous_snd.comp ((Bundle.Trivial.isInducing_toProd B Plane).continuous.comp
      (continuous_subtype_val.comp (Pullback.continuous_proj _ _ _)))
  have c0 := (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℂ] ℂ).continuous
  have c1 := (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℂ] ℂ).continuous
  refine (((c0.comp h1).mul (c1.comp h2)).sub ((c1.comp h1).mul (c0.comp h2))).congr fun p => ?_
  exact (detCoord_mk B p.proj p.snd).symm

/-- The determinant coordinate is injective on each fibre: it vanishes only at the zero of the
fibre. With `continuous_detCoord` and `detCoord_conjSection` this exhibits the canonical bundle
of the trivial plane bundle as a trivial line bundle. -/
theorem detCoord_eq_zero_iff
    (z : TotalSpace (ModelFiber Plane) (Fiber Plane (Trivial B Plane))) :
    detCoord B z = 0 ↔ z.snd = 0 := by
  obtain ⟨v, q⟩ := z
  obtain ⟨u, rfl⟩ := mkQ_surjective v q
  rw [detCoord_mk]
  exact (mkQ_eq_zero_iff_det B v u).symm

/-- A section of the canonical bundle of the trivial plane bundle: over `v = (v₀, v₁)` the
class of the vector `(conj v₁, - conj v₀)`, which is orthogonal to `v` for the standard
Hermitian product. -/
def conjSection (v : nonzeroVectors Plane (Trivial B Plane)) :
    TotalSpace (ModelFiber Plane) (Fiber Plane (Trivial B Plane)) :=
  ⟨v, mkQ v (!₂[starRingEnd ℂ ((v.1.snd : Plane) 1), -starRingEnd ℂ ((v.1.snd : Plane) 0)] :
    Plane)⟩

/-- The section `conjSection` of `canonicalQuotient` is continuous. -/
theorem continuous_conjSection [TopologicalSpace B] : Continuous (conjSection B) := by
  refine continuous_section Plane (Trivial B Plane) _ ?_
  rw [(Bundle.Trivial.isInducing_toProd B Plane).continuous_iff]
  have h : Continuous fun v : nonzeroVectors Plane (Trivial B Plane) =>
      TotalSpace.toProd B Plane v.1 :=
    (Bundle.Trivial.isInducing_toProd B Plane).continuous.comp continuous_subtype_val
  have c0 := (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℂ] ℂ).continuous
  have c1 := (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℂ] ℂ).continuous
  refine (continuous_fst.comp h).prodMk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => ?_))
  fin_cases i
  · exact Complex.continuous_conj.comp (c1.comp (continuous_snd.comp h))
  · exact (Complex.continuous_conj.comp (c0.comp (continuous_snd.comp h))).neg

/-- The section `conjSection` vanishes nowhere: its determinant coordinate is
`|v₀|² + |v₁|² ≠ 0`. -/
theorem detCoord_conjSection (v : nonzeroVectors Plane (Trivial B Plane)) :
    detCoord B (conjSection B v) =
      (Complex.normSq ((v.1.snd : Plane) 0) + Complex.normSq ((v.1.snd : Plane) 1) : ℝ) ∧
    detCoord B (conjSection B v) ≠ 0 := by
  have h : detCoord B (conjSection B v) =
      (Complex.normSq ((v.1.snd : Plane) 0) + Complex.normSq ((v.1.snd : Plane) 1) : ℝ) := by
    rw [conjSection, detCoord_mk, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_conj_mul_self]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨h, ?_⟩
  rw [h, Complex.ofReal_ne_zero]
  intro h0
  have h1 := Complex.normSq_nonneg ((v.1.snd : Plane) 0)
  have h2 := Complex.normSq_nonneg ((v.1.snd : Plane) 1)
  have e1 : Complex.normSq ((v.1.snd : Plane) 0) = 0 := by linarith
  have e2 : Complex.normSq ((v.1.snd : Plane) 1) = 0 := by linarith
  apply v.2
  ext i
  fin_cases i
  · simpa using Complex.normSq_eq_zero.1 e1
  · simpa using Complex.normSq_eq_zero.1 e2

end TrivialPlane

section Orthogonal

/-- Description (a) of the fibre for the trivial bundle `B × ℂⁿ` with the standard Hermitian
product: the orthogonal complement of `v` in `ℂⁿ` maps bijectively onto the fibre of the
canonical bundle over `v`. -/
theorem bijective_mkQ_orthogonal (B : Type) (n : ℕ)
    (v : nonzeroVectors (EuclideanSpace ℂ (Fin n)) (Trivial B (EuclideanSpace ℂ (Fin n)))) :
    Function.Bijective fun u : (ℂ ∙ (v.1.snd : EuclideanSpace ℂ (Fin n)))ᗮ =>
      mkQ v (u : EuclideanSpace ℂ (Fin n)) := by
  have hker : LinearMap.ker (innerₛₗ ℂ (v.1.snd : EuclideanSpace ℂ (Fin n))) =
      (ℂ ∙ (v.1.snd : EuclideanSpace ℂ (Fin n)))ᗮ := by
    ext u
    rw [LinearMap.mem_ker, Submodule.mem_orthogonal_singleton_iff_inner_right]
    rfl
  have h := bijective_mkQ_ker (EuclideanSpace ℂ (Fin n)) (Trivial B (EuclideanSpace ℂ (Fin n))) v
    (innerₛₗ ℂ (v.1.snd : EuclideanSpace ℂ (Fin n))) (inner_self_ne_zero.2 v.2)
  rw [hker] at h
  exact h

end Orthogonal

end

end CanonicalQuotientSanity
