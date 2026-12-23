/-
Tests for the connecting homomorphism of a pair of spaces.
-/
import Canon.Lemmas.AlgebraicTopology.CoboundaryClass
import Canon.Lemmas.AlgebraicTopology.RelativeValues
import Canon.Lemmas.RelativeCohomology.Triple
import Canon.Published2.RelativeCohomology.Maps
import Canon.Published3.Topology.RelativeCohomologyMap

/-!
# Tests for the connecting homomorphism of a pair

When two relative cocycles have the same class, the class of a pulled back cocycle, the exact
sequence of a pair at the two places next to the connecting homomorphism and its naturality, the
comparison with the connecting homomorphism of a triple, the values of a connecting class on paths,
and the real line relative to the points `0` and `1`.
-/

namespace Published2.RelativeCohomology.MapsSanity

open AlgebraicTopology
open Published3.RelativeCohomology (pullback)

universe u v w

section General

variable {R : Type w} [CommRing R] {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {A : Type v} [AddCommGroup A] [Module R A] {S : Set X} {T : Set Y}
  {U : Set Z} {n : ℕ}

/-- Property. Every relative class is the class of a relative cocycle. -/
theorem cocycleClass_surjective : Function.Surjective (cocycleClass R X A S n) :=
  Submodule.mkQ_surjective _

/-- Property. Two relative cocycles have the same class exactly when their difference is the
coboundary of a cochain that vanishes on the singular simplices of `S`. -/
theorem cocycleClass_eq_iff (φ ψ : relativeCocycles R X A S (n + 1)) :
    cocycleClass R X A S (n + 1) φ = cocycleClass R X A S (n + 1) ψ ↔
      ∃ η : singularCochain X A n, (∀ σ, (∀ s, SingularSimplex.toMap σ s ∈ S) → η σ = 0) ∧
        singularCoboundary R X A n η = φ.1 - ψ.1 := by
  refine (relativeCohomology.mk_eq_mk_iff φ ψ).trans (exists_congr fun η => ?_)
  rw [SetLike.mem_coe, mem_relativeCochains_iff_forall]

/-- Value. On a path between two points of `S` the class of a cocycle takes the value of the
cocycle. -/
theorem evalPath_cocycleClass {x y : X} (hx : x ∈ S) (hy : y ∈ S) (γ : Path x y)
    (φ : relativeCocycles R X A S 1) :
    relativeCohomology.evalPath R A S hx hy γ (cocycleClass R X A S 1 φ) =
      φ.1 (SingularSimplex.ofPath γ) :=
  rfl

/-- Value. The pull-back of the class of a cocycle `φ` is the class of the cocycle
`σ ↦ φ(f ∘ σ)`. -/
theorem pullback_cocycleClass (f : C(X, Y)) (hf : Set.MapsTo f S T)
    (φ : relativeCocycles R Y A T n) (ψ : relativeCocycles R X A S n)
    (h : ψ.1 = singularCochainMap R A n f φ.1) :
    pullback R A n f hf (cocycleClass R Y A T n φ) = cocycleClass R X A S n ψ :=
  congrArg (cocycleClass R X A S n) (Subtype.ext h.symm)

/-- Value. The connecting homomorphism may be computed with any extension: if the cochain `θ` of
`X` restricts to the cocycle `ψ` on `S`, the class of `ψ` goes to the class of the coboundary of
`θ`. -/
theorem connecting_mk (ψ : singularCocyclesB R ↥S A n) (θ : singularCochain X A n)
    (hθ : singularCochainMap R A n ((ContinuousMap.id X).restrict S) θ = ψ.1)
    (χ : relativeCocycles R X A S (n + 1)) (hχ : χ.1 = singularCoboundary R X A n θ) :
    connecting R X A S n (Submodule.Quotient.mk ψ) = cocycleClass R X A S (n + 1) χ := by
  refine (relativeCohomology.mk_eq_mk_iff _ _).2
    ⟨singularCochainExtend R A n ((ContinuousMap.id X).restrict S) ψ.1 - θ,
      LinearMap.mem_ker.2 ?_, ?_⟩
  · rw [map_sub, singularCochainMap_singularCochainExtend n _ Subtype.val_injective, hθ, sub_self]
  · rw [map_sub, hχ]
    rfl

/-- The coboundary of a cochain that restricts to a cocycle on `S` is a relative cocycle. -/
theorem singularCoboundary_mem (ψ : singularCocyclesB R ↥S A n) (θ : singularCochain X A n)
    (hθ : singularCochainMap R A n ((ContinuousMap.id X).restrict S) θ = ψ.1) :
    singularCoboundary R X A n θ ∈ relativeCocycles R X A S (n + 1) := by
  refine ⟨LinearMap.mem_ker.2 ?_, singularCoboundary_sq_apply R X A n _⟩
  rw [singularCochainMap_singularCoboundary, hθ]
  exact ψ.2

/-- Property. The sequence of the pair is exact at the cohomology of `S`: the classes with zero
coboundary are the restrictions of classes of `X`. -/
theorem exact_restrict_connecting :
    Function.Exact (singularCohomologyB.map R A n ((ContinuousMap.id X).restrict S))
      (connecting R X A S n) := by
  intro c
  constructor
  · obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    intro hc
    obtain ⟨η, hη, h⟩ := (relativeCohomology.mk_eq_zero_iff _).1 hc
    have hθ : singularCochainExtend R A n ((ContinuousMap.id X).restrict S) ψ.1 - η ∈
        singularCocyclesB R X A n := by
      refine LinearMap.mem_ker.2 ?_
      rw [map_sub, h]
      exact sub_self _
    refine ⟨Submodule.Quotient.mk ⟨_, hθ⟩, congrArg Submodule.Quotient.mk (Subtype.ext ?_)⟩
    change singularCochainMap R A n ((ContinuousMap.id X).restrict S) (_ - η) = ψ.1
    rw [map_sub, singularCochainMap_singularCochainExtend n _ Subtype.val_injective,
      LinearMap.mem_ker.1 hη, sub_zero]
  · rintro ⟨d, rfl⟩
    obtain ⟨θ, rfl⟩ := Submodule.Quotient.mk_surjective _ d
    refine (connecting_mk (singularCocycleMap R A n _ θ) θ.1 rfl 0 ?_).trans (map_zero _)
    exact θ.2.symm

/-- Property. The sequence of the pair is exact at its relative cohomology: the classes that vanish
in the cohomology of `X` are the coboundaries of classes of `S`. -/
theorem exact_connecting_forget :
    Function.Exact (connecting R X A S n) (relativeCohomology.forget R X A S (n + 1)) := by
  intro c
  constructor
  · obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    intro hc
    obtain ⟨θ, hθ⟩ : φ.1 ∈ singularCoboundariesB R X A (n + 1) :=
      singularCohomologyB.mk_eq_zero_iff.1 hc
    have hψ : singularCochainMap R A n ((ContinuousMap.id X).restrict S) θ ∈
        singularCocyclesB R ↥S A n := by
      refine LinearMap.mem_ker.2 ?_
      rw [← singularCochainMap_singularCoboundary, hθ]
      exact LinearMap.mem_ker.1 φ.2.1
    exact ⟨Submodule.Quotient.mk ⟨_, hψ⟩, connecting_mk ⟨_, hψ⟩ θ rfl φ hθ.symm⟩
  · rintro ⟨d, rfl⟩
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ d
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩

/-- Property. The connecting homomorphism is natural: for a map of pairs `f`, restricted to
`f' : S → T`, it commutes with the pull-backs along `f` and `f'`. -/
theorem pullback_connecting (f : C(X, Y)) (hf : Set.MapsTo f S T) (f' : C(↥S, ↥T))
    (h : ∀ s, (f' s : Y) = f s) (c : singularCohomologyB R ↥T A n) :
    pullback R A (n + 1) f hf (connecting R Y A T n c) =
      connecting R X A S n (singularCohomologyB.map R A n f' c) := by
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine (connecting_mk (singularCocycleMap R A n f' ψ) (singularCochainMap R A n f
    (singularCochainExtend R A n ((ContinuousMap.id Y).restrict T) ψ.1)) ?_ _ ?_).symm
  · have hc : f.comp ((ContinuousMap.id X).restrict S) =
        ((ContinuousMap.id Y).restrict T).comp f' := ContinuousMap.ext fun s => (h s).symm
    rw [← LinearMap.comp_apply, ← singularCochainMap_comp, hc, singularCochainMap_comp,
      LinearMap.comp_apply, singularCochainMap_singularCochainExtend n _ Subtype.val_injective]
    rfl
  · exact singularCochainMap_singularCoboundary R A n f _

/-- Link. The connecting homomorphism of the triple `(X, S, ∅)` is that of the pair `(X, S)`, after
the identification of the cohomology of `S` relative to the empty set with that of `S`. -/
theorem connecting_forget
    (c : relativeCohomology R ↥S A (Subtype.val ⁻¹' (∅ : Set X)) n) :
    connecting R X A S n (relativeCohomology.forget R ↥S A _ n c) =
      Published3.RelativeCohomology.connecting R A S ∅ n c := by
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

/-- Value. On a path from `x` to `y`, two points of `S`, the coboundary of the class of a cocycle
`ψ` of degree zero of `S` takes the value `ψ(y) - ψ(x)`. -/
theorem evalPath_connecting {x y : X} (hx : x ∈ S) (hy : y ∈ S) (γ : Path x y)
    (ψ : singularCocyclesB R ↥S A 0) :
    relativeCohomology.evalPath R A S hx hy γ
        (connecting R X A S 0 (Submodule.Quotient.mk ψ)) =
      ψ.1 (SingularSimplex.vertexAt ⟨y, hy⟩) - ψ.1 (SingularSimplex.vertexAt ⟨x, hx⟩) := by
  refine (singularCoboundary_zero_ofPath (R := R) _ γ).trans (congrArg₂ (· - ·) ?_ ?_)
  · exact singularCochainExtend_apply_map (R := R) 0 ((ContinuousMap.id X).restrict S)
      Subtype.val_injective ψ.1 (SingularSimplex.vertexAt ⟨y, hy⟩)
  · exact singularCochainExtend_apply_map (R := R) 0 ((ContinuousMap.id X).restrict S)
      Subtype.val_injective ψ.1 (SingularSimplex.vertexAt ⟨x, hx⟩)

/-- Value. On a loop the coboundary of a class of degree zero of `S` vanishes. -/
theorem evalLoop_connecting {x : X} (γ : Path x x) (c : singularCohomologyB R ↥S A 0) :
    relativeCohomology.evalLoop R A S γ (connecting R X A S 0 c) = 0 := by
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact (singularCoboundary_zero_ofPath (R := R) _ γ).trans (sub_self _)

end General

section Line

/-- The function on the points `0` and `1` of the real line with the value `a` at `0` and `b` at
`1`, as a cocycle. -/
noncomputable def ends (a b : ℤ) : singularCocyclesB ℤ ↥({0, 1} : Set ℝ) ℤ 0 :=
  ⟨functionCochain ℤ fun s => if s.1 = 0 then a else b, by
    have : Finite ({0, 1} : Set ℝ) := Set.finite_coe_iff.2 (Set.toFinite _)
    exact mem_singularCocycles_zero_iff.2 fun x y h => by
      rw [eq_of_joined_of_totallyDisconnectedSpace x y h]⟩

/-- The class relative to the points `0` and `1` of the real line that is the coboundary of the
function with the values `a` and `b` at these points. -/
noncomputable def jump (a b : ℤ) : relativeCohomology ℤ ℝ ℤ {0, 1} 1 :=
  connecting ℤ ℝ ℤ {0, 1} 0 (Submodule.Quotient.mk (ends a b))

/-- Example. On every path from `0` to `1` the coboundary of the function with the values `a` and
`b` takes the value `b - a`. -/
theorem evalPath_jump (a b : ℤ) (γ : Path (0 : ℝ) 1) :
    relativeCohomology.evalPath ℤ ℤ {0, 1} (by simp) (by simp) γ (jump a b) = b - a := by
  refine (evalPath_connecting _ _ γ (ends a b)).trans ?_
  simp [ends, functionCochain_vertexAt]

/-- Example and non-example. The coboundary vanishes exactly when the two values agree, although
the first cohomology of the line vanishes. -/
theorem jump_eq_zero_iff (a b : ℤ) : jump a b = 0 ↔ a = b := by
  constructor
  · intro h
    have := evalPath_jump a b (PathConnectedSpace.joined 0 1).somePath
    rw [h, map_zero] at this
    omega
  · rintro rfl
    refine (connecting_mk (ends a a) (functionCochain ℤ fun _ => a) ?_ 0 ?_).trans (map_zero _)
    · funext σ
      simp [ends, functionCochain, singularCochainMap_apply]
    · exact (mem_singularCocycles_iff.1
        (mem_singularCocycles_zero_iff.2 fun _ _ _ => rfl)).symm

/-- The reflection of the real line that exchanges `0` and `1`. -/
noncomputable def reflection : C(ℝ, ℝ) := ⟨fun x => 1 - x, by fun_prop⟩

/-- Example. The reflection of the line that exchanges `0` and `1` exchanges the two values. -/
theorem pullback_reflection_jump (a b : ℤ) (h : Set.MapsTo reflection {0, 1} {0, 1}) :
    pullback ℤ ℤ 1 reflection h (jump a b) = jump b a := by
  let f : C(↥({0, 1} : Set ℝ), ↥({0, 1} : Set ℝ)) :=
    ⟨h.restrict, reflection.continuous.restrict h⟩
  have hf : singularCocycleMap ℤ ℤ 0 f (ends a b) = ends b a := by
    refine Subtype.ext ?_
    rw [coe_singularCocycleMap, ends, ends, singularCochainMap_functionCochain]
    funext σ
    obtain ⟨⟨x, hx⟩, rfl⟩ := SingularSimplex.exists_vertexAt σ
    have hr : ∀ x, reflection x = 1 - x := fun _ => rfl
    rcases hx with rfl | rfl <;> simp [f, hr, functionCochain_vertexAt]
  refine (pullback_connecting reflection h f (fun _ => rfl) _).trans ?_
  exact congrArg (fun ψ => connecting ℤ ℝ ℤ {0, 1} 0 (Submodule.Quotient.mk ψ)) hf

end Line

end Published2.RelativeCohomology.MapsSanity
