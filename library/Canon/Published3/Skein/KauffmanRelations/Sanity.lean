/-
Tests for the Kauffman skein relations and the linear maps out of the Kauffman skein module.
-/
import Canon.Published3.Skein.KauffmanRelations
import Canon.Skein.Kauffman.Sanity

/-!
# Tests for the Kauffman skein relations

* `relations`: it contains the three families of relations; the free module on the isotopy classes
  of framed links divided by it is the Kauffman skein module `Skein.KauffmanSkeinModule`, class to
  class; in the 3-sphere it contains the relations that remove a trivial component from any framed
  link, and no multiple of the empty link but zero.
* `lift`: its value at the class of a framed link; it is the only linear map with these values, and
  every linear map on the module is one; for `a = x = 1` the constant function `1` gives the
  augmentation.
-/

namespace Published3.KauffmanSkein.Sanity

open scoped Manifold ContDiff
open Skein Skein.SkeinModule Skein.KauffmanLinkModule
open kauffmanSkeinModule (toReduced)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (a x : Rˣ)

/-- The skein relation: `L₊ + L₋ - x (L₀ + L∞)` is a relation for every Kauffman quadruple. -/
theorem quadruple_mem {Lp Lm L0 Li : FramedLink I M} (h : IsKauffmanQuadruple o Lp Lm L0 Li) :
    Finsupp.single (classOf Lp) 1 + Finsupp.single (classOf Lm) 1 -
      (x : R) • (Finsupp.single (classOf L0) 1 + Finsupp.single (classOf Li) 1) ∈
        relations o R a x :=
  Submodule.subset_span (Or.inl ((mem_kauffmanRelators_iff o R a x).2 (Or.inl
    ⟨Lp, Lm, L0, Li, h, rfl⟩)))

/-- The framing relation: `L⁽¹⁾ - a L` is a relation for every positive twist of the framing. -/
theorem framingTwist_mem {L L' : FramedLink I M} (h : IsFramingTwist o L L') :
    Finsupp.single (classOf L') 1 - (a : R) • Finsupp.single (classOf L) 1 ∈ relations o R a x :=
  Submodule.subset_span (Or.inl ((mem_kauffmanRelators_iff o R a x).2 (Or.inr ⟨L, L', h, rfl⟩)))

/-- **The relations are those of the Kauffman skein module.**  The linear map from the free module
on the isotopy classes of framed links to the Kauffman skein module that takes the generator of a
framed link to its class is onto, and its kernel is the submodule of the Kauffman skein
relations. -/
theorem exists_surjective_ker_eq_relations :
    ∃ π : (LinkClass I M →₀ R) →ₗ[R] KauffmanSkeinModule o R a x,
      (∀ L : FramedLink I M, π (Finsupp.single (classOf L) 1) = toReduced o R a x L) ∧
        Function.Surjective π ∧ LinearMap.ker π = relations o R a x := by
  let p : (LinkClass I M →₀ R) →ₗ[R] KauffmanLinkModule o R a x :=
    (Submodule.span R (kauffmanRelators o R a x)).mkQ
  have hp : LinearMap.ker p = Submodule.span R (kauffmanRelators o R a x) :=
    Submodule.ker_mkQ _
  refine ⟨(emptyLinkRelations o R a x).mkQ ∘ₗ p, fun L => rfl,
    (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _), ?_⟩
  have h : emptyLinkRelations o R a x = Submodule.map p (Submodule.span R
      {r | ∃ T : FramedLink I M, IsTrivialKnot o T ∧
        r = ((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • Finsupp.single (classOf ∅) 1 -
          (x : R) • Finsupp.single (classOf T) 1}) := by
    rw [Submodule.map_span]
    refine congrArg (Submodule.span R) (Set.ext fun r => ⟨?_, ?_⟩)
    · rintro ⟨T, hT, rfl⟩
      exact ⟨_, ⟨T, hT, rfl⟩, by rw [map_sub, map_smul, map_smul]; rfl⟩
    · rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩
      exact ⟨T, hT, by rw [map_sub, map_smul, map_smul]; rfl⟩
  refine Submodule.ext fun v =>
    (Submodule.Quotient.mk_eq_zero (emptyLinkRelations o R a x)).trans ?_
  show v ∈ Submodule.comap p (emptyLinkRelations o R a x) ↔ _
  rw [h, Submodule.comap_map_eq, hp, sup_comm, ← Submodule.span_union]
  rfl

/-- The Kauffman skein relations are the linear combinations of isotopy classes of framed links that
vanish in the Kauffman skein module. -/
theorem mem_relations_iff {π : (LinkClass I M →₀ R) →ₗ[R] KauffmanSkeinModule o R a x}
    (hπ : ∀ L : FramedLink I M, π (Finsupp.single (classOf L) 1) = toReduced o R a x L)
    {v : LinkClass I M →₀ R} : v ∈ relations o R a x ↔ π v = 0 := by
  obtain ⟨ρ, hρ, -, h⟩ := exists_surjective_ker_eq_relations o R a x
  have e : π = ρ := by
    refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
    obtain ⟨L, rfl⟩ := exists_classOf c
    exact (hπ L).trans (hρ L).symm
  rw [← h, e, LinearMap.mem_ker]

/-- The value of a trivial framed knot `T₁` in terms of the empty link:
`T₁ - ((a + a⁻¹) x⁻¹ - 1) ∅` is a relation. -/
theorem trivialKnot_mem {T : FramedLink I M} (hT : IsTrivialKnot o T) :
    Finsupp.single (classOf T) 1 -
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • Finsupp.single (classOf ∅) 1 ∈
        relations o R a x := by
  obtain ⟨π, hπ, -, -⟩ := exists_surjective_ker_eq_relations o R a x
  rw [mem_relations_iff o R a x hπ, map_sub, map_smul, hπ, hπ, sub_eq_zero,
    KauffmanSkeinModule.toReduced_trivial o R a x hT, sub_mul, Units.mul_inv]

/-- In dimension other than three there are no relations. -/
theorem relations_eq_bot (hE : Module.finrank ℝ E ≠ 3) : relations o R a x = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro r ((⟨_, _, _, _, h, -⟩ | ⟨_, _, h, -⟩) | ⟨_, h, -⟩) <;> exact absurd h.finrank_eq_three hE

/-- The linear map given by a function on framed links takes the class of a framed link to the value
of the function. -/
theorem lift_toReduced {N : Type*} [AddCommGroup N] [Module R N] (f : FramedLink I M → N)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L')
    (hquad : ∀ Lp Lm L0 Li : FramedLink I M, IsKauffmanQuadruple o Lp Lm L0 Li →
      f Lp + f Lm = (x : R) • (f L0 + f Li))
    (htwist : ∀ L L' : FramedLink I M, IsFramingTwist o L L' → f L' = (a : R) • f L)
    (hempty : ∀ T : FramedLink I M, IsTrivialKnot o T →
      (x : R) • f T = ((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • f ∅) (L : FramedLink I M) :
    lift o R a x f hiso hquad htwist hempty (toReduced o R a x L) = f L :=
  (liftFree_single R f hiso L 1).trans (one_smul R _)

/-- **Universal property.**  The linear map given by a function on framed links is the only one that
takes the class of every framed link to the value of the function. -/
theorem eq_lift {N : Type*} [AddCommGroup N] [Module R N] (f : FramedLink I M → N)
    (hiso : ∀ L L' : FramedLink I M, L.IsotopicB L' → f L = f L')
    (hquad : ∀ Lp Lm L0 Li : FramedLink I M, IsKauffmanQuadruple o Lp Lm L0 Li →
      f Lp + f Lm = (x : R) • (f L0 + f Li))
    (htwist : ∀ L L' : FramedLink I M, IsFramingTwist o L L' → f L' = (a : R) • f L)
    (hempty : ∀ T : FramedLink I M, IsTrivialKnot o T →
      (x : R) • f T = ((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • f ∅)
    {Φ : KauffmanSkeinModule o R a x →ₗ[R] N} (hΦ : ∀ L, Φ (toReduced o R a x L) = f L) :
    Φ = lift o R a x f hiso hquad htwist hempty :=
  (KauffmanSkeinModule.existsUnique_linearMap o R a x f hiso hquad htwist hempty).unique hΦ
    (lift_toReduced o R a x f hiso hquad htwist hempty)

/-- Every linear map on the Kauffman skein module is given by a function on framed links: its value
at the class of a framed link. -/
theorem exists_eq_lift {N : Type*} [AddCommGroup N] [Module R N]
    (Φ : KauffmanSkeinModule o R a x →ₗ[R] N) : ∃ hiso hquad htwist hempty,
      Φ = lift o R a x (fun L => Φ (toReduced o R a x L)) hiso hquad htwist hempty :=
  ⟨fun L L' h => congrArg Φ (KauffmanSkeinModule.toReduced_isotopic o R a x h),
    fun Lp Lm L0 Li h => by
      rw [← map_add, KauffmanSkeinModule.toReduced_skein o R a x h, map_smul, map_add],
    fun L L' h => by rw [KauffmanSkeinModule.toReduced_twist o R a x h, map_smul],
    fun T h => by
      rw [← map_smul, KauffmanSkeinModule.toReduced_emptyLink o R a x h, map_smul],
    eq_lift o R a x _ _ _ _ _ fun _ => rfl⟩

end General

/-- Value in `ℝ³` for `a = x = 1`: a trivial framed knot minus the empty link is a relation. -/
theorem trivialKnot_sub_empty_mem_euclidean (T : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hT : IsTrivialKnot (Manifold.Orientation.euclidean 3) T) :
    Finsupp.single (classOf T) 1 - Finsupp.single (classOf ∅) 1 ∈
      relations (Manifold.Orientation.euclidean 3) ℤ 1 1 := by
  simpa using trivialKnot_mem (Manifold.Orientation.euclidean 3) ℤ 1 1 hT

/-- Value in `ℝ³` for `a = x = 1`: the constant function `1` on framed links satisfies the
relations, and the linear map that it gives is the augmentation, with the value `1` at every framed
link. -/
theorem lift_one_euclidean (hiso hquad htwist hempty)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    lift (Manifold.Orientation.euclidean 3) ℤ 1 1 (fun _ => (1 : ℤ)) hiso hquad htwist hempty
      (toReduced (Manifold.Orientation.euclidean 3) ℤ 1 1 L) = 1 :=
  lift_toReduced _ ℤ 1 1 _ hiso hquad htwist hempty L

section Sphere

variable (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  (R : Type*) [CommRing R] (a x : Rˣ)

/-- **An added trivial circle in the 3-sphere.**  If `L'` is the union of a framed link `L` of the
3-sphere, which may be empty, with a trivial framed knot in a ball that misses `L`, then
`L' - ((a + a⁻¹) x⁻¹ - 1) L` is a relation. -/
theorem trivialUnion_mem_sphere
    {L L' : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsTrivialUnion o L L') :
    Finsupp.single (classOf L') 1 -
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • Finsupp.single (classOf L) 1 ∈
        relations o R a x := by
  obtain ⟨π, hπ, -, -⟩ := exists_surjective_ker_eq_relations o R a x
  rw [mem_relations_iff o R a x hπ, map_sub, map_smul, hπ, hπ, sub_eq_zero]
  exact (KauffmanSkeinModule.trivialComponentRelations_sphere o R a x).2 L L' h

/-- Non-example: in the 3-sphere a multiple `r ∅` of the empty link is a relation only for
`r = 0`. -/
theorem single_empty_mem_sphere_iff {r : R} :
    Finsupp.single (classOf ∅) r ∈ relations o R a x ↔ r = 0 := by
  obtain ⟨π, hπ, -, -⟩ := exists_surjective_ker_eq_relations o R a x
  obtain ⟨⟨b, hb⟩, -⟩ := KauffmanSkeinModule.free_sphere o R a x
  rw [mem_relations_iff o R a x hπ, ← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, hπ,
    ← hb, smul_eq_mul, mul_one]
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  simpa using congrArg (fun v => b.repr v 0) h

/-- The free module on the framed links of the 3-sphere has rank one modulo the relations: every
framed link is a multiple of the empty link up to a relation. -/
theorem exists_sub_smul_empty_mem_sphere
    (L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ c : R, Finsupp.single (classOf L) 1 - c • Finsupp.single (classOf ∅) 1 ∈
      relations o R a x := by
  obtain ⟨π, hπ, -, -⟩ := exists_surjective_ker_eq_relations o R a x
  obtain ⟨⟨b, hb⟩, -⟩ := KauffmanSkeinModule.free_sphere o R a x
  refine ⟨b.repr (toReduced o R a x L) 0, ?_⟩
  rw [mem_relations_iff o R a x hπ, map_sub, map_smul, hπ, hπ, ← hb, sub_eq_zero]
  simpa using (b.sum_repr (toReduced o R a x L)).symm

end Sphere

end Published3.KauffmanSkein.Sanity
