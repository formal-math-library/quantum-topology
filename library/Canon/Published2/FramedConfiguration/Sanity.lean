import Canon.Published2.FramedConfiguration
import Canon.RibbonGraph.Boundary
import Canon.Topology.ConfigurationSpace.Maps
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Tests for configurations of framed points
-/

namespace Published2.FramedConfiguration.Sanity

open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' 1 M'] {ι : Type*}

/-- In the plane: distinct points with non-zero vectors. -/
theorem mem_space_plane {p v : ι → ℝ × ℝ} :
    (fun i => (⟨p i, v i⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) ∈
      space 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ι ↔ Function.Injective p ∧ ∀ i, v i ≠ 0 :=
  Iff.rfl

/-- The integers of the complex plane, each framed by the vector `i`. -/
theorem integers_mem_space :
    (fun n : ℤ => (⟨n, Complex.I⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ)) ∈ space 𝓘(ℝ, ℂ) ℂ ℤ :=
  ⟨Int.cast_injective, fun _ => Complex.I_ne_zero⟩

/-- One point with two different vectors is no configuration of two framed points. -/
theorem not_mem_space_of_eq (p v w : ℂ) :
    ![(⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ), ⟨p, w⟩] ∉ space 𝓘(ℝ, ℂ) ℂ (Fin 2) :=
  fun h => Fin.zero_ne_one (h.1 rfl)

/-- The vectors of two framed points may agree, but neither may vanish. -/
theorem pair_mem_space_iff (v w : ℂ) :
    ![(⟨0, v⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ), ⟨1, w⟩] ∈ space 𝓘(ℝ, ℂ) ℂ (Fin 2) ↔
      v ≠ 0 ∧ w ≠ 0 := by
  refine ⟨fun h => ⟨h.2 0, h.2 1⟩, fun h => ⟨?_, Fin.forall_fin_two.2 h⟩⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- On a manifold of positive dimension the points of framed configurations are the points of the
ordered configuration space: each configuration can be framed. -/
theorem exists_framing [Nontrivial E] (p : TopCat.configurationSpace ι M) :
    ∃ x ∈ space I M ι, ∀ i, (x i).proj = p.1 i := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  exact ⟨fun i => ⟨p.1 i, v⟩, ⟨p.2, fun _ => hv⟩, fun _ => rfl⟩

/-- An injective immersion carries framed configurations to framed configurations. -/
theorem tangentMap_mem_space {f : M → M'} (hf : Function.Injective f)
    (hf' : ∀ p, Function.Injective (mfderiv I I' f p)) {x : ι → TangentBundle I M}
    (hx : x ∈ space I M ι) : (fun i => tangentMap I I' f (x i)) ∈ space I' M' ι :=
  ⟨hf.comp hx.1, fun i h => hx.2 i (hf' _ (h.trans (map_zero _).symm))⟩

/-- The points on the boundary of a ribbon diagram over the square, with their framings, are a
framed configuration. -/
theorem boundary_mem_space {C : Type*} (B : RibbonGraphB.Boundary C) :
    (fun a : B.pts => (⟨a.1.1, a.1.2.1⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) ∈
      space 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) B.pts :=
  ⟨fun a b h => Subtype.ext (B.position_injective _ a.2 _ b.2 h),
    fun a => B.framing_ne_zero _ a.2⟩

/-- Conversely a finite framed configuration in the open square becomes such a boundary when each
point receives a colour and a direction. -/
theorem exists_boundary {C : Type*} [Finite ι] {p v : ι → ℝ × ℝ}
    (h : (fun i => (⟨p i, v i⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) ∈
      space 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ι) (hp : ∀ i, p i ∈ RibbonGraphB.openSquare) (c : ι → C)
    (ε : ι → Bool) :
    ∃ B : RibbonGraphB.Boundary C, B.pts = Set.range fun i => (p i, v i, c i, ε i) := by
  refine ⟨⟨_, Set.finite_range _, ?_, ?_, ?_⟩, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact hp i
  · rintro _ ⟨i, rfl⟩
    exact h.2 i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    rw [h.1 hij]

end Published2.FramedConfiguration.Sanity
