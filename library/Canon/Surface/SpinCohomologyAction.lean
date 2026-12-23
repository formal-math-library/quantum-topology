/-
The torsor structure on the spin structures of a surface under the first cohomology group mod 2.
-/
import Canon.Lemmas.Surface.SpinTwist
import Canon.Lemmas.Surface.SpinTorsorGeneral
import Canon.Lemmas.Surface.SpinExistence

/-!
# The `H¹(S; ℤ/2)`-torsor structure on the spin structures of a surface

The group `H¹(S; ℤ/2)` acts on the set of the spin structures of a surface `S`: a class multiplies
the monodromy of a spin structure along a loop of nonzero tangent vectors by its value on the
loop of foot points. Two spin structures differ by exactly one class, their difference class, so
the set of the spin structures is a torsor under `H¹(S; ℤ/2)`.

## Main definitions and results

* `Surface.SpinStructureB.twist_injective`: different classes twist a spin structure to different
  spin structures.
* `Surface.spinTorsor.mulAction`: the action `α • ξ` of the classes on the spin structures.
* `Surface.spinTorsor.sdiv`: the difference class `ξ' /ₛ ξ` of two spin structures.
* `Surface.spinTorsor.sdiv_smul_eq`, `Surface.spinTorsor.smul_sdiv_eq`: the laws of a torsor.
* `Surface.spinTorsor o hS v₀`: the torsor structure on the spin structures of a connected
  oriented surface `S` of finite type, where spin structures exist.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Surface

open Manifold Manifold.PuncturedTangentBundle

/-- Different classes of `H¹(S; ℤ/2)` twist a spin structure to different spin structures: every
loop of the surface is the loop of foot points of a loop of nonzero tangent vectors, along which
the two twists have the same monodromy. -/
theorem SpinStructureB.twist_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I 1 S] [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S}
    (ξ : SpinStructureB I S v₀) :
    Function.Injective fun α : FundamentalGroup S (proj v₀) →* ℤˣ => ξ.twist α := by
  intro α β h
  have hE : 1 < Module.rank ℝ E :=
    Module.lt_rank_of_lt_finrank (by rw [Fact.out (p := Module.finrank ℝ E = 2)]; norm_num)
  refine MonoidHom.ext fun γ => ?_
  obtain ⟨g, rfl⟩ := surjective_fundamentalGroup_map_proj hE v₀ γ
  have h1 : ξ.1 g * α (FundamentalGroup.map proj v₀ g) =
      ξ.1 g * β (FundamentalGroup.map proj v₀ g) :=
    congrArg (fun ζ : SpinStructureB I S v₀ => ζ.1 g) h
  exact mul_left_cancel h1

/-- The action of `H¹(S; ℤ/2)` on the spin structures of a surface `S`: a class `α` carries a
spin structure `ξ` to its twist `α • ξ`, whose monodromy along a loop of nonzero tangent vectors
is that of `ξ` times the value of `α` on the loop of the foot points. -/
instance spinTorsor.mulAction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I 1 S] [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S} :
    MulAction (FundamentalGroup S (proj v₀) →* ℤˣ) (SpinStructureB I S v₀) where
  smul α ξ := ξ.twist α
  one_smul ξ := ξ.twist_one
  mul_smul α β ξ := ξ.twist_mul α β

/-- The difference class `ξ' /ₛ ξ` of two spin structures `ξ`, `ξ'` of a surface `S`: a class of
`H¹(S; ℤ/2)` whose twist carries `ξ` to `ξ'`. There is one, as two spin structures differ by a
twist (`Surface.SpinStructureB.exists_twist_eq`). -/
instance spinTorsor.sdiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I 1 S] [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S} :
    SDiv (FundamentalGroup S (proj v₀) →* ℤˣ) (SpinStructureB I S v₀) where
  sdiv ξ' ξ := (ξ.exists_twist_eq ξ').choose

/-- The difference class of `ξ` and `ξ'` carries `ξ` to `ξ'`. -/
theorem spinTorsor.sdiv_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I 1 S] [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S}
    (ξ' ξ : SpinStructureB I S v₀) :
    (ξ' /ₛ ξ : FundamentalGroup S (proj v₀) →* ℤˣ) • ξ = ξ' :=
  (ξ.exists_twist_eq ξ').choose_spec.symm

/-- The difference class of a spin structure and its image under `α` is `α`. -/
theorem spinTorsor.smul_sdiv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I 1 S] [ConnectedSpace S] {v₀ : PuncturedTangentBundle I S}
    (α : FundamentalGroup S (proj v₀) →* ℤˣ) (ξ : SpinStructureB I S v₀) :
    (α • ξ) /ₛ ξ = α :=
  ξ.twist_injective (ξ.exists_twist_eq (ξ.twist α)).choose_spec.symm

/-- **The `H¹(S; ℤ/2)`-torsor structure on the set `Spin(S)`** of the spin structures of a
connected oriented surface `S` of finite type. There is a spin structure, pulled back from the
frames of `ℝ³` by an immersion with a transverse vector field
(`Surface.IsFiniteType.nonempty_spinStructureB`). A class `α` of `H¹(S; ℤ/2)` acts on a spin
structure `ξ` by the twist: `α • ξ` multiplies the monodromy of `ξ` along a loop of nonzero
tangent vectors by the value of `α` on the loop of the foot points. The difference class
`ξ' /ₛ ξ` of two spin structures, the obstruction to their agreement, is the class that carries
`ξ` to `ξ'`: the two laws of a torsor say that it does so and that no other class does.

See more: bonahon-wong-representations-II p.17
See more: bonahon-wong-quantum-traces p.11
See more: bonahon-wong-representations-I p.11
See more: bonahon-wong-quantum-traces p.4
Convention: `H¹(S; ℤ/2)` is `Hom(π₁(S, x₀), ℤˣ)`, multiplicative, `x₀` the foot point of `v₀`; `S` is connected, as Bonahon–Wong's punctured surfaces come from connected ones, and of finite type, so without boundary; closed surfaces and those of non-negative Euler characteristic are allowed. -/
@[implicit_reducible]
def spinTorsor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2)] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] [ConnectedSpace S] (o : Manifold.Orientation I S) (hS : IsFiniteType S)
    (v₀ : PuncturedTangentBundle I S) :
    Torsor (FundamentalGroup S (proj v₀) →* ℤˣ) (SpinStructureB I S v₀) :=
  { toMulAction := spinTorsor.mulAction
    toSDiv := spinTorsor.sdiv
    nonempty := hS.nonempty_spinStructureB o v₀
    sdiv_smul' := spinTorsor.sdiv_smul_eq
    smul_sdiv' := spinTorsor.smul_sdiv_eq }

end Surface
