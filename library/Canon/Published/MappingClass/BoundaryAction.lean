/-
The action of the mapping class group of a surface on its fundamental group at a boundary point.
-/
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Surface.MappingClassGroup

/-!
# The action of mapping classes on the fundamental group

The diffeomorphisms and the isotopies that define the mapping class group of a surface `S` with
boundary fix the boundary pointwise.  So the mapping class group acts by automorphisms on the
fundamental group of `S` at a base point `x₀` on the boundary, the class of `f` by `f_*`.  An
isomorphism of `π₁(S, x₀)` with a group `G`, a *marking*, carries this over to an action on `G`;
for a compact surface `G` is a free group.

## Main definitions

* `Published.MappingClass.boundaryAction o hx₀`: the action on `π₁(S, x₀)`.
* `Published.MappingClass.markedAction o hx₀ m`: the action on `G` given by the marking `m`.
-/

open Surface
open scoped Manifold ContDiff

noncomputable section

namespace Published.MappingClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) {x₀ : S}

/-- The endomorphism `f_*` of `π₁(S, x₀)` induced by a diffeomorphism `f` that fixes the boundary:
it sends the class of a loop `γ` to the class of `f ∘ γ`. -/
def loopMap (hx₀ : x₀ ∈ I.boundary S) (f : diffeoGroup o (∅ : Set S)) :
    FundamentalGroup S x₀ →* FundamentalGroup S x₀ :=
  FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀)

/-- The identity induces the identity. -/
theorem loopMap_one (hx₀ : x₀ ∈ I.boundary S) : loopMap o hx₀ 1 = MonoidHom.id _ :=
  MonoidHom.ext fun y =>
    (FundamentalGroup.mapOfEq_rfl_apply _ y).trans (FundamentalGroup.map_id_apply x₀ y)

/-- A composite induces the composite. -/
theorem loopMap_mul (hx₀ : x₀ ∈ I.boundary S) (f g : diffeoGroup o (∅ : Set S)) :
    loopMap o hx₀ (f * g) = (loopMap o hx₀ f).comp (loopMap o hx₀ g) :=
  (FundamentalGroup.mapOfEq_comp ((g : S ≃ₜ S) : C(S, S)) ((f : S ≃ₜ S) : C(S, S))
    (g.2.1.2 x₀ hx₀) (f.2.1.2 x₀ hx₀) ((f * g).2.1.2 x₀ hx₀)).symm

/-- The action `f ↦ f_*` of the diffeomorphisms that fix the boundary. -/
def diffeoAction (hx₀ : x₀ ∈ I.boundary S) :
    diffeoGroup o (∅ : Set S) →* MulAut (FundamentalGroup S x₀) where
  toFun f := (loopMap o hx₀ f).toMulEquiv (loopMap o hx₀ f⁻¹)
    (by rw [← loopMap_mul, inv_mul_cancel, loopMap_one])
    (by rw [← loopMap_mul, mul_inv_cancel, loopMap_one])
  map_one' := MulEquiv.ext fun y => DFunLike.congr_fun (loopMap_one o hx₀) y
  map_mul' f g := MulEquiv.ext fun y => DFunLike.congr_fun (loopMap_mul o hx₀ f g) y

/-- A diffeomorphism isotopic to the identity acts as the identity, as the isotopy fixes the base
point. -/
theorem diffeoAction_eq_one (hx₀ : x₀ ∈ I.boundary S) {f : diffeoGroup o (∅ : Set S)}
    (hf : f ∈ smoothIsotopicToOne o ∅) : diffeoAction o hx₀ f = 1 := by
  obtain ⟨F, hF, hs, h0, h1⟩ := hf
  have hb (t : ℝ) : F t x₀ = x₀ := (hF t).1.2 x₀ hx₀
  have key : ((f : S ≃ₜ S) : C(S, S)).HomotopicRel (ContinuousMap.id S) {x₀} :=
    ⟨{toFun := fun p => F p.1 p.2
      continuous_toFun := hs.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun x => by simp [h0]
      map_one_left := fun x => by simp [h1]
      prop' := fun t x hx => by
        rw [Set.mem_singleton_iff.1 hx]
        exact (hb t).trans (f.2.1.2 x₀ hx₀).symm}⟩
  exact MulEquiv.ext fun y =>
    DFunLike.congr_fun (FundamentalGroup.mapOfEq_eq_id_of_homotopicRel key (f.2.1.2 x₀ hx₀)) y

/-- The *action of the mapping class group* of a surface `S` with boundary on its fundamental group
at a base point `x₀` on the boundary: the class of a diffeomorphism `f` acts by the automorphism
`f_*`, which sends the class of a loop `γ` to the class of `f ∘ γ`.

See more: garoufalidis-levine-tree-level-invariants p.7; wang-dehn-nielsen-baer p.2
Convention: mapping classes are those of diffeomorphisms, with smooth isotopies; `S` is any oriented smooth manifold with boundary and need not be compact, connected or of dimension two; one base point, where the second source has several and a groupoid. -/
def boundaryAction (hx₀ : x₀ ∈ I.boundary S) :
    Mod o (∅ : Set S) →* MulAut (FundamentalGroup S x₀) :=
  QuotientGroup.lift _ (diffeoAction o hx₀) fun _ => diffeoAction_eq_one o hx₀

/-- The action of the mapping class group of a surface `S` with boundary on a group `G` that is
identified with the fundamental group of `S` at a base point on the boundary by an isomorphism `m`,
the *marking*: the class of a diffeomorphism `f` acts by `m ∘ f_* ∘ m⁻¹`.

See more: garoufalidis-levine-tree-level-invariants p.7
Convention: `G` is any group isomorphic to the fundamental group, in the source a free group with a basis of loops. -/
def markedAction (hx₀ : x₀ ∈ I.boundary S) {G : Type*} [Group G]
    (m : FundamentalGroup S x₀ ≃* G) : Mod o (∅ : Set S) →* MulAut G :=
  (MulAut.congr m).toMonoidHom.comp (boundaryAction o hx₀)

end Published.MappingClass
