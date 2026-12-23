/-
The intersection form of an oriented manifold that need not be compact.
-/
import Canon.AlgebraicTopology.CochainCup
import Canon.Lemmas.Duality.CupPairing
import Canon.Lemmas.Links2.FundamentalChain
import Canon.Published3.AlgebraicTopology.CompactSupportCupPairing
import Canon.Published3.AlgebraicTopology.CompactSupportMaps

/-!
# The intersection form of an oriented manifold

Let `M` be an oriented manifold of dimension `2k`, compact or not, and let `J` be the image of the
cohomology with compact supports `H_c^k(M; R)` in `H^k(M; R)`.  The classes in `J` are those of the
cocycles that vanish outside a compact set.  The intersection form of `M` is the bilinear form
`(x, y) ↦ ⟨x ∪ y, [M]⟩` on `J`: the cup product of two such cocycles is evaluated on a chain that
represents the orientation of `M` at all points of the compact set.  For even `k` it is symmetric.

## Main definitions

* `Published2.CohomologyWithSupports.IsIntersectionNumber μ x y c`: the element `c` of `R` is the
  number `⟨x ∪ y, [M]⟩`.
* `Published2.CohomologyWithSupports.intersectionForm hM μ`: the intersection form.
-/

universe u w

open AlgebraicTopology Published3 Published3.CompactSupport TopologicalSpace

noncomputable section

namespace Published2.CohomologyWithSupports

variable {R : Type w} [CommRing R] {k : ℕ} {M : Type u} [TopologicalSpace M]

/-- The element `c` of `R` is the **intersection number** `⟨x ∪ y, [M]⟩` of two classes `x`, `y` of
`H^k(M; R)`: for some compact subset `K` of `M`, some cocycles `φ` of `x` and `ψ` of `y` that vanish
on the singular simplices of `M ∖ K`, and some fundamental chain `z` of `K`, it is the value of the
cochain `φ ∪ ψ` on `z`. -/
def IsIntersectionNumber (μ : TopManifold.ROrientation ℤ (k + k) M)
    (x y : singularCohomologyB R M R k) (c : R) : Prop :=
  ∃ (K : Set M) (φ ψ : singularCocyclesB R M R k) (z : singularChain M (k + k)),
    IsCompact K ∧ φ.1 ∈ relativeCochains R M R Kᶜ k ∧ ψ.1 ∈ relativeCochains R M R Kᶜ k ∧
      Submodule.Quotient.mk φ = x ∧ Submodule.Quotient.mk ψ = y ∧ IsFundamentalChain μ K z ∧
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) k k φ.1 ψ.1) z = c

variable {μ : TopManifold.ROrientation ℤ (k + k) M}

/-- The intersection number of the classes of two cocycles is the value of their product on every
fundamental chain of a compact set outside which one of them vanishes. -/
theorem IsIntersectionNumber.eq_linearCombination (hM : Topology.IsNManifold (k + k) M)
    {x y : singularCohomologyB R M R k} {c : R} (h : IsIntersectionNumber μ x y c)
    {φ ψ : singularCocyclesB R M R k} (hφ : Submodule.Quotient.mk φ = x)
    (hψ : Submodule.Quotient.mk ψ = y) {K : Set M} (hK : IsCompact K)
    (hφψ : φ.1 ∈ relativeCochains R M R Kᶜ k ∨ ψ.1 ∈ relativeCochains R M R Kᶜ k)
    {z : singularChain M (k + k)} (hz : IsFundamentalChain μ K z) :
    c = Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) k k φ.1 ψ.1) z := by
  obtain ⟨L, φ', ψ', z', hL, hφ', hψ', hx, hy, hz', rfl⟩ := h
  have hsub : ∀ {α β : singularCocyclesB R M R k},
      (Submodule.Quotient.mk α : singularCohomologyB R M R k) = Submodule.Quotient.mk β →
        α.1 - β.1 ∈ singularCoboundariesB R M R k := fun h => by
    have h' := (Submodule.Quotient.eq _).1 h
    exact h'
  exact FundamentalChain.linearCombination_cochainCup_eq hM _ hL hK ⟨hφ', φ'.2⟩ ⟨hψ', ψ'.2⟩ φ.2 ψ.2
    hφψ (hsub (hx.trans hφ.symm)) (hsub (hy.trans hψ.symm)) hz'.1 hz'.2 hz.1 hz.2

/-- The class with compact support of a cocycle that vanishes outside a compact set goes to the
class of the cocycle. -/
theorem toCohomology_ι_mk (K : Compacts M) (φ : relativeCocycles R M R (K : Set M)ᶜ k) :
    CompactSupport.toCohomology R R k
      (compactSupportCohomology.ι R R k K (Submodule.Quotient.mk φ)) =
        Submodule.Quotient.mk ⟨φ.1, φ.2.2⟩ :=
  compactSupportCohomology.lift_ι k _ _ K (Submodule.Quotient.mk φ)

/-- The image of the cohomology with compact supports consists of the classes of the cocycles that
vanish outside a compact set. -/
theorem mem_range_toCohomology_iff {x : singularCohomologyB R M R k} :
    x ∈ LinearMap.range (CompactSupport.toCohomology (X := M) R R k) ↔
      ∃ K : Set M, IsCompact K ∧ ∃ φ : singularCocyclesB R M R k,
        φ.1 ∈ relativeCochains R M R Kᶜ k ∧ Submodule.Quotient.mk φ = x := by
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨K, a, rfl⟩ := compactSupportCohomology.exists_eq_ι k a
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    exact ⟨K, K.isCompact, ⟨φ.1, φ.2.2⟩, φ.2.1, (toCohomology_ι_mk K φ).symm⟩
  · rintro ⟨K, hK, φ, hφ, rfl⟩
    exact ⟨_, toCohomology_ι_mk ⟨K, hK⟩ ⟨φ.1, hφ, φ.2⟩⟩

/-- Two classes in the image of the cohomology with compact supports have an intersection
number. -/
theorem exists_isIntersectionNumber (hM : Topology.IsNManifold (k + k) M)
    (μ : TopManifold.ROrientation ℤ (k + k) M)
    (x y : LinearMap.range (CompactSupport.toCohomology (X := M) R R k)) :
    ∃ c, IsIntersectionNumber μ x.1 y.1 c := by
  obtain ⟨K, hK, φ, hφ, hx⟩ := mem_range_toCohomology_iff.1 x.2
  obtain ⟨L, hL, ψ, hψ, hy⟩ := mem_range_toCohomology_iff.1 y.2
  obtain ⟨z, hz⟩ := FundamentalChain.exists_chain hM μ (hK.union hL)
  exact ⟨_, K ∪ L, φ, ψ, z, hK.union hL,
    relativeCochains_le_of_subset (Set.compl_subset_compl.2 Set.subset_union_left) k hφ,
    relativeCochains_le_of_subset (Set.compl_subset_compl.2 Set.subset_union_right) k hψ,
    hx, hy, hz, rfl⟩

/-- The intersection number is linear in the first class. -/
theorem isLinearMap_left (hM : Topology.IsNManifold (k + k) M)
    (μ : TopManifold.ROrientation ℤ (k + k) M)
    (y : LinearMap.range (CompactSupport.toCohomology (X := M) R R k)) :
    IsLinearMap R fun x => (exists_isIntersectionNumber hM μ x y).choose := by
  obtain ⟨K, hK, ψ, hψ, hy⟩ := mem_range_toCohomology_iff.1 y.2
  obtain ⟨z, hz⟩ := FundamentalChain.exists_chain hM μ hK
  have h : ∀ (x : LinearMap.range (CompactSupport.toCohomology (X := M) R R k))
      (φ : singularCocyclesB R M R k),
      Submodule.Quotient.mk φ = x.1 → (exists_isIntersectionNumber hM μ x y).choose =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) k k φ.1 ψ.1) z :=
    fun x φ hφ => (exists_isIntersectionNumber hM μ x y).choose_spec.eq_linearCombination hM hφ hy
      hK (Or.inr hψ) hz
  refine ⟨fun x x' => ?_, fun r x => ?_⟩
  · obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ x.1
    obtain ⟨φ', hφ'⟩ := Submodule.Quotient.mk_surjective _ x'.1
    rw [h x φ hφ, h x' φ' hφ', h (x + x') (φ + φ') (congrArg₂ (· + ·) hφ hφ'), Submodule.coe_add,
      map_add, LinearMap.add_apply, linearCombination_add_cochain]
  · obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _ x.1
    rw [h x φ hφ, h (r • x) (r • φ) (congrArg (r • ·) hφ), Submodule.coe_smul, map_smul,
      LinearMap.smul_apply, linearCombination_smul_cochain]

/-- The intersection number is linear in the second class. -/
theorem isLinearMap_right (hM : Topology.IsNManifold (k + k) M)
    (μ : TopManifold.ROrientation ℤ (k + k) M)
    (x : LinearMap.range (CompactSupport.toCohomology (X := M) R R k)) :
    IsLinearMap R fun y => (exists_isIntersectionNumber hM μ x y).choose := by
  obtain ⟨K, hK, φ, hφ, hx⟩ := mem_range_toCohomology_iff.1 x.2
  obtain ⟨z, hz⟩ := FundamentalChain.exists_chain hM μ hK
  have h : ∀ (y : LinearMap.range (CompactSupport.toCohomology (X := M) R R k))
      (ψ : singularCocyclesB R M R k),
      Submodule.Quotient.mk ψ = y.1 → (exists_isIntersectionNumber hM μ x y).choose =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) k k φ.1 ψ.1) z :=
    fun y ψ hψ => (exists_isIntersectionNumber hM μ x y).choose_spec.eq_linearCombination hM hx hψ
      hK (Or.inl hφ) hz
  refine ⟨fun y y' => ?_, fun r y => ?_⟩
  · obtain ⟨ψ, hψ⟩ := Submodule.Quotient.mk_surjective _ y.1
    obtain ⟨ψ', hψ'⟩ := Submodule.Quotient.mk_surjective _ y'.1
    rw [h y ψ hψ, h y' ψ' hψ', h (y + y') (ψ + ψ') (congrArg₂ (· + ·) hψ hψ'), Submodule.coe_add,
      map_add, linearCombination_add_cochain]
  · obtain ⟨ψ, hψ⟩ := Submodule.Quotient.mk_surjective _ y.1
    rw [h y ψ hψ, h (r • y) (r • ψ) (congrArg (r • ·) hψ), Submodule.coe_smul, map_smul,
      linearCombination_smul_cochain]

/-- The **intersection form** of a manifold `M` of dimension `2k` without boundary, compact or not,
with the orientation `μ`.  It is the bilinear form `(x, y) ↦ ⟨x ∪ y, [M]⟩` on the image of the
cohomology with compact supports `H_c^k(M; R)` in `H^k(M; R)`.  The two classes are represented by
cocycles `φ` and `ψ` that vanish on the singular simplices outside a compact set `K`, and the
cochain `φ ∪ ψ` is evaluated on a singular chain whose boundary lies outside `K` and whose class in
`H_{2k}(M, M ∖ {p}; ℤ)` is the generator `μ_p` at every point `p` of `K`.  The value does not depend
on the choices.  For even `k` the form is symmetric, and for odd `k` it is antisymmetric.

See more: standard textbooks
Convention: singular cohomology with coefficients in a commutative ring `R`; the manifold is Hausdorff and not assumed to be second countable. -/
def intersectionForm (hM : Topology.IsNManifold (k + k) M)
    (μ : TopManifold.ROrientation ℤ (k + k) M) :
    LinearMap.BilinForm R (LinearMap.range (CompactSupport.toCohomology (X := M) R R k)) :=
  LinearMap.mk₂ R (fun x y => (exists_isIntersectionNumber hM μ x y).choose)
    (fun x x' y => (isLinearMap_left hM μ y).map_add x x')
    (fun r x y => (isLinearMap_left hM μ y).map_smul r x)
    (fun x y y' => (isLinearMap_right hM μ x).map_add y y')
    (fun r x y => (isLinearMap_right hM μ x).map_smul r y)

end Published2.CohomologyWithSupports
