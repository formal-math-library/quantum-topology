import Canon.FloerAnalysis.Naturality.Continuation.Sanity
import Canon.Lemmas.Links2.HolomorphicStrip.Constant
import Canon.Models.FloerAnalysis.SineBigonDifferential
import Canon.Published2.IndexZeroDisks

/-!
# Tests for the disks that a continuation map counts

The coefficients of the continuation map of the library are the numbers modulo two of the disks.  A
disk has one family of multiplicities, and there is none for a family that is not almost complex.  For
the complex structure of the torus at all times there is exactly one disk at the crossing of a meridian
and a longitude, the constant one, while the bigon between a meridian and a sine wave does not count.
-/

namespace Published2.IndexZeroDisks.Sanity

open scoped Manifold Real
open FloerAnalysis HeegaardFloer

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ} {a b : Fin d → Set S}
  {K : ℝ → ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {w : Fin l → S} {x y : SymmetricProductSpace S d}

/-- **The continuation map.** For one basepoint `z` the coefficient of the continuation map from `x` to
`y` at multiplicity `n` is the number modulo two of the disks with multiplicity `n` at `z`. -/
theorem continuationCount_eq_ncard (z : S) (n : ℕ) :
    continuationCount a b z K x y n = (disksOver a b K (fun _ : Fin 1 => z) x y fun _ => n).ncard := by
  unfold continuationCount
  refine congrArg (fun s : Set _ => (s.ncard : ZMod 2)) (Set.ext fun u => exists_congr fun φ => ?_)
  exact ⟨fun h => ⟨⟨h.1, fun _ => h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2 0, h.2⟩⟩

/-- The classes with multiplicity zero everywhere are those of index zero that avoid the basepoints. -/
theorem isIndexZeroOver_zero_iff {φ : WhitneyClass (torus a) (torus b) x y} :
    IsIndexZeroOver a b w (fun _ => 0) φ ↔ (∀ μ, IsMaslovIndex a b φ μ ↔ μ = 0) ∧ IsWFree a b w φ :=
  Iff.rfl

/-- A disk has one family of multiplicities only. -/
theorem eq_of_mem_disksOver {k k' : Fin l → ℕ} {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (h : u ∈ disksOver a b K w x y k) (h' : u ∈ disksOver a b K w x y k') : k = k' := by
  obtain ⟨_, h, -, hW, rfl, -⟩ := h
  obtain ⟨_, h', -, _, rfl, -⟩ := h'
  exact funext fun i => by exact_mod_cast (h'.2 i (k i)).1 ((h.2 i (k i)).2 rfl)

/-- A disk in a class of index one does not count. -/
theorem notMem_disksOver_of_isMaslovIndex_one {k : Fin l → ℕ} {φ : WhitneyClass (torus a) (torus b) x y}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (h : IsMaslovIndex a b φ 1)
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a) (torus b) x y φ) :
    u ∉ disksOver a b K w x y k := by
  obtain ⟨-, hW, rfl, -⟩ := hu
  rintro ⟨_, h', -, _, rfl, -⟩
  exact one_ne_zero ((h'.1 1).1 h)

/-- There are no disks for a family of endomorphisms that is no smooth family of almost complex
structures. -/
theorem disksOver_of_not_isAlmostComplexFamily (hK : ¬ IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K)
    (k : Fin l → ℕ) : disksOver a b K w x y k = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => hK h.choose_spec.2.1

end General

/-- **One disk.** On the torus with a meridian and a longitude, for the complex structure at all times, the
constant disk at their crossing is the only disk of index zero that avoids the basepoint. -/
theorem disksOver_torus : disksOver (TorusModel.meridian (Circle.exp π)) (TorusModel.longitude (Circle.exp π))
    (fun _ _ => complexStructure (SymmetricProductSpace AngleTorus 1)) (fun _ : Fin 1 => AngleTorus.mk 1 1)
    StabilisedVertex.crossing StabilisedVertex.crossing (fun _ => 0) =
      {ContinuousMap.const _ StabilisedVertex.crossing} := by
  have hx : StabilisedVertex.crossing ∈ torus (TorusModel.meridian (Circle.exp π)) ∩
      torus (TorusModel.longitude (Circle.exp π)) := by
    rw [TorusModel.torus_inter_torus]
    rfl
  have h1 : (1 : Circle) ≠ Circle.exp π := Circle.exp_pi_ne_one.symm
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨_, ⟨TorusModel.isMaslovIndex_iff hx hx _, fun _ n => ?_⟩,
    HolomorphicStrip.const_mem_continuationModuli ((ContinuationSanity.isAlmostComplexFamily_const_iff _).2
      ComplexStructurePath.isAlmostComplexPath_smul_I) hx⟩,
    fun u hu => (StabilisedVertex.eq_const_of_mem_continuationModuli hu.choose_spec.2).2⟩
  have h0 := HolomorphicStrip.hasClassMultiplicity_const hx (p := AngleTorus.mk 1 1) fun q hq i hi => by
    rw [TorusModel.mk_injective hq] at hi
    exact h1.symm (congrArg Prod.fst hi)
  exact ⟨fun h => DiagramClasses.hasClassMultiplicity_unique (a := TorusModel.meridian (Circle.exp π))
    (b := TorusModel.longitude (Circle.exp π)) (fun _ h' => h1 h') (fun _ h' => h1 h') h h0, fun h => h ▸ h0⟩

/-- The constant disk does not count with another multiplicity. -/
theorem disksOver_torus_one : disksOver (TorusModel.meridian (Circle.exp π))
    (TorusModel.longitude (Circle.exp π)) (fun _ _ => complexStructure (SymmetricProductSpace AngleTorus 1))
    (fun _ : Fin 1 => AngleTorus.mk 1 1) StabilisedVertex.crossing StabilisedVertex.crossing (fun _ => 1) =
      ∅ := by
  refine Set.eq_empty_of_forall_notMem fun u hu => ?_
  obtain rfl := (StabilisedVertex.eq_const_of_mem_continuationModuli hu.choose_spec.2).2
  exact absurd (congrFun (eq_of_mem_disksOver hu (disksOver_torus.superset rfl)) 0) one_ne_zero

/-- On the torus with a meridian and a sine wave the bigon is holomorphic for the complex structure, but it has
index one, so from the one crossing to the other no disk that avoids the basepoint counts. -/
theorem disksOver_sineBigon : disksOver (Set.range ∘ SineBigon.diagram.lower)
    (Set.range ∘ SineBigon.diagram.upper)
    (fun _ _ => complexStructure (SymmetricProductSpace SineBigon.diagram.Surface SineBigon.diagram.d))
    SineBigon.diagram.w SineBigon.startGenerator.1 SineBigon.finishGenerator.1 (fun _ => 0) = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro u ⟨φ, h, hu⟩
  obtain rfl : φ = SineBigon.bigonClass :=
    SineBigon.eq_bigonClass_of_mem_unparametrizedModuli ((h.2 0 0).2 rfl)
      ⟨u, (Set.ext_iff.1 (ContinuationSanity.continuationModuli_const _ φ) u).1 hu, rfl⟩
  exact one_ne_zero ((h.1 1).1 ((SineBigon.isMaslovIndex_bigonClass_iff 1).2 rfl))

end Published2.IndexZeroDisks.Sanity
