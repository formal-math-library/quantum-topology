import Canon.Export.Manifold.RelativePullback
import Canon.Published3.Topology.RelativeCohomologyMap
import Canon.Lemmas.Links3.Topology.RelativeCohomologySquares
import Canon.Lemmas.RelativeCohomology.TwoPoints
import Canon.Lemmas.RelativeCohomology.VectorSpace

/-!
# Tests for homomorphisms of relative cohomology

The induced homomorphisms form a functor, agree for homotopic maps, and on first cohomology they
are dual to the images of paths.  The sequence of a triple is exact, and the connecting
homomorphism of a function on a set of base points measures its differences along paths.  On the
line with two base points all homomorphisms are computed.
-/

namespace Published3.RelativeCohomology.Sanity

universe u v w

open AlgebraicTopology

variable (R : Type w) [CommRing R] {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] (A : Type v) [AddCommGroup A] [Module R A]

/-! ### The induced homomorphism -/

/-- The induced homomorphism has the pull-back of the library as underlying map. -/
theorem coe_pullback {S : Set X} {T : Set Y} (n : ℕ) (f : C(X, Y)) (hf : Set.MapsTo f S T) :
    ⇑(pullback R A n f hf) = Export.relativePullback R A n f hf :=
  rfl

/-- The identity of a pair induces the identity. -/
theorem pullback_id (S : Set X) (n : ℕ) (h : Set.MapsTo (ContinuousMap.id X) S S) :
    pullback R A n (ContinuousMap.id X) h = LinearMap.id :=
  relativeCohomology.map_id R A S n h

/-- A composite of maps of pairs induces the composite in the opposite order. -/
theorem pullback_comp {S : Set X} {T : Set Y} {U : Set Z} (n : ℕ) (g : C(Y, Z)) (f : C(X, Y))
    (hg : Set.MapsTo g T U) (hf : Set.MapsTo f S T) (hgf : Set.MapsTo (g.comp f) S U) :
    pullback R A n (g.comp f) hgf = (pullback R A n f hf).comp (pullback R A n g hg) :=
  relativeCohomology.map_comp R A n g f hg hf hgf

/-- Maps of pairs that are homotopic through maps of pairs induce the same homomorphism. -/
theorem pullback_eq_of_homotopy {S : Set X} {T : Set Y} (n : ℕ) {f g : C(X, Y)}
    (hf : Set.MapsTo f S T) (hg : Set.MapsTo g S T) (H : C(unitInterval × X, Y))
    (h0 : ∀ x, H (0, x) = f x) (h1 : ∀ x, H (1, x) = g x) (hH : ∀ t, ∀ x ∈ S, H (t, x) ∈ T) :
    pullback R A n f hf = pullback R A n g hg :=
  relativeCohomology.map_eq_of_homotopy R A n hf hg H h0 h1 hH

/-- The value of `f^* c` on a path between two base points is the value of `c` on the image of the
path. -/
theorem evalPath_pullback {S : Set X} {T : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f S T) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) (γ : Path x y) (c : relativeCohomology R Y A T 1) :
    relativeCohomology.evalPath R A S hx hy γ (pullback R A 1 f hf c) =
      relativeCohomology.evalPath R A T (hf hx) (hf hy) (γ.map f.continuous) c :=
  relativeCohomology.evalPath_map f hf hx hy γ c

/-! ### The exact sequence of a triple -/

/-- Passing to the same subset changes nothing. -/
theorem restrictSubset_refl (S : Set X) (n : ℕ) :
    restrictSubset R A n (Set.Subset.refl S) = LinearMap.id :=
  relativeCohomology.map_id R A S n _

/-- Restriction to the same pair of subsets changes nothing. -/
theorem restrict_refl (S T : Set X) (n : ℕ) :
    restrict R A n (Set.Subset.refl S) (Set.Subset.refl T) = LinearMap.id :=
  relativeCohomology.map_id R A _ n _

/-- Two successive restrictions to smaller pairs are one. -/
theorem restrict_restrict {S S' S'' T T' T'' : Set X} (n : ℕ) (hS : S' ⊆ S) (hT : T' ⊆ T)
    (hS' : S'' ⊆ S') (hT' : T'' ⊆ T') :
    (restrict R A n hS' hT').comp (restrict R A n hS hT) =
      restrict R A n (hS'.trans hS) (hT'.trans hT) :=
  (relativeCohomology.map_comp R A n ⟨Set.inclusion hS, continuous_inclusion hS⟩
    ⟨Set.inclusion hS', continuous_inclusion hS'⟩ _ _ fun _ hx => hT (hT' hx)).symm

/-- The restriction to a subspace `S` followed by that to a smaller subspace `S'` is the
restriction to `S'`. -/
theorem restrict_restrictSpace {S S' : Set X} (T : Set X) (n : ℕ) (hS : S' ⊆ S) :
    (restrict R A n hS (Set.Subset.refl T)).comp (restrictSpace R A S T n) =
      restrictSpace R A S' T n := by
  rw [← restrictSpace_comp_restrictSubset, restrictSubset_refl, LinearMap.comp_id]

/-- The sequence `H^n(X, S) → H^n(X, T) → H^n(S, T)` is exact. -/
theorem exact_restrictSubset_restrictSpace {S T : Set X} (hTS : T ⊆ S) (n : ℕ) :
    Function.Exact (restrictSubset R A n hTS) (restrictSpace R A S T n) := by
  intro c
  constructor
  · exact relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero R A n _ _ c
  · rintro ⟨c', rfl⟩
    exact relativeCohomology.map_restrict_map_id R A n _ _ c'

/-- The sequence `H^n(X, T) → H^n(S, T) → H^(n + 1)(X, S)` is exact. -/
theorem exact_restrictSpace_connecting {S T : Set X} (hTS : T ⊆ S) (n : ℕ) :
    Function.Exact (restrictSpace R A S T n) (connecting R A S T n) := by
  intro c
  constructor
  · exact relativeCohomology.exists_map_restrict_eq_of_connecting_eq_zero R A n hTS _ c
  · rintro ⟨c', rfl⟩
    exact relativeCohomology.connecting_map_restrict R A n _ c'

/-- The sequence `H^n(S, T) → H^(n + 1)(X, S) → H^(n + 1)(X, T)` is exact. -/
theorem exact_connecting_restrictSubset {S T : Set X} (hTS : T ⊆ S) (n : ℕ) :
    Function.Exact (connecting R A S T n) (restrictSubset R A (n + 1) hTS) := by
  intro c
  constructor
  · exact relativeCohomology.exists_connecting_eq_of_map_id_eq_zero R A n _ c
  · rintro ⟨c', rfl⟩
    exact relativeCohomology.map_id_connecting R A n _ c'

/-- The connecting homomorphism measures differences: the image of the class of a relative
`0`-cocycle `φ` of `(S, T)` takes, on a path of `X` from `x` to `y` in `S`, the value
`φ(y) - φ(x)`. -/
theorem evalPath_connecting {S T : Set X} (φ : relativeCocycles R ↥S A (Subtype.val ⁻¹' T) 0)
    (x y : ↥S) (γ : Path (x : X) y) :
    relativeCohomology.evalPath R A S x.2 y.2 γ
        (connecting R A S T 0 (Submodule.Quotient.mk φ)) =
      (φ : singularCochain ↥S A 0) (SingularSimplex.vertexAt y) -
        (φ : singularCochain ↥S A 0) (SingularSimplex.vertexAt x) := by
  have key (z : ↥S) : singularCochainExtend R A 0 ((ContinuousMap.id X).restrict S)
      (φ : singularCochain ↥S A 0) (SingularSimplex.vertexAt (z : X)) =
        (φ : singularCochain ↥S A 0) (SingularSimplex.vertexAt z) :=
    congrFun (singularCochainMap_singularCochainExtend (R := R) 0 ((ContinuousMap.id X).restrict S)
      (restrict_id_injective S) (φ : singularCochain ↥S A 0)) (SingularSimplex.vertexAt z)
  change singularCoboundary R X A 0 (singularCochainExtend R A 0
    ((ContinuousMap.id X).restrict S) (φ : singularCochain ↥S A 0)) (SingularSimplex.ofPath γ) = _
  rw [singularCoboundary_zero_ofPath, key, key]

/-! ### The line with two base points -/

/-- The reflection of the line that exchanges `0` and `1`. -/
def reflection : C(ℝ, ℝ) := ⟨fun x => 1 - x, by fun_prop⟩

/-- The reflection maps the two base points to themselves. -/
theorem mapsTo_reflection : Set.MapsTo reflection {0, 1} ({0, 1} : Set ℝ) := by
  rintro x (rfl | rfl) <;> simp [reflection]

/-- A function on the two base points that vanishes at `0` is a relative cocycle. -/
theorem functionCochain_mem (a : ℤ) :
    functionCochain ℤ (fun x : ↥({0, 1} : Set ℝ) => if (x : ℝ) = 0 then 0 else a) ∈
      relativeCocycles ℤ ↥({0, 1} : Set ℝ) ℤ (Subtype.val ⁻¹' {0}) 0 := by
  have hd : ∀ x y : ↥({0, 1} : Set ℝ), Joined x y → x = y := by
    have : Finite ↥({0, 1} : Set ℝ) := Set.toFinite _
    exact eq_of_joined_of_totallyDisconnectedSpace
  refine mem_relativeCocycles_iff.2 ⟨?_, mem_singularCocycles_iff.1
    (mem_singularCocycles_zero_iff.2 fun x y hxy => by rw [hd x y hxy])⟩
  rw [relativeCochains, LinearMap.mem_ker, singularCochainMap_restrict_zero_eq_zero_iff]
  intro x hx
  rw [functionCochain_vertexAt, if_pos (show (x : ℝ) = 0 from hx)]

/-- On the line with the base points `0` and `1` the connecting homomorphism gives a class with the
value `1` on the paths from `0` to `1`; the reflection changes it into a class with the value
`-1`, and it becomes zero when the base points are forgotten. -/
theorem exists_class_line : ∃ c : relativeCohomology ℤ ℝ ℤ ({0, 1} : Set ℝ) 1,
    (∀ γ : Path (0 : ℝ) 1, relativeCohomology.evalPath ℤ ℤ {0, 1} (by simp) (by simp) γ c = 1 ∧
      relativeCohomology.evalPath ℤ ℤ {0, 1} (by simp) (by simp) γ
        (pullback ℤ ℤ 1 reflection mapsTo_reflection c) = -1) ∧
      restrictSubset ℤ ℤ 1 (Set.empty_subset _) c = 0 := by
  refine ⟨connecting ℤ ℤ {0, 1} {0} 0 (Submodule.Quotient.mk ⟨_, functionCochain_mem 1⟩),
    fun γ => ⟨?_, ?_⟩, ?_⟩
  · refine (evalPath_connecting ℤ ℤ _ ⟨0, by simp⟩ ⟨1, by simp⟩ γ).trans ?_
    simp [functionCochain_vertexAt]
  · rw [evalPath_pullback]
    have h0 : reflection 0 = 1 := by simp [reflection]
    have h1 : reflection 1 = 0 := by simp [reflection]
    refine (evalPath_connecting ℤ ℤ _ ⟨reflection 0, by simp [h0]⟩ ⟨reflection 1, by simp [h1]⟩
      (γ.map reflection.continuous)).trans ?_
    simp [functionCochain_vertexAt, h0, h1]
  · have := relativeCohomology.subsingleton_of_continuousSMul ℤ ℤ ℝ one_ne_zero
    exact Subsingleton.elim _ _

end Published3.RelativeCohomology.Sanity
