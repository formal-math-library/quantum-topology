/-
Change of coefficients in the cellular chain complex of a covering.
-/
import Canon.AlgebraicTopology.CellularChain
import Canon.Lemmas.SingularHomology.CoefficientChange

/-!
# Change of coefficients for cellular chains of a covering

Let `p : E → X` be a covering of a CW complex with group `G`.  The cellular `n`-chains of `E` with
coefficients in a commutative ring `R` are a module over the group ring `R[G]`.  A homomorphism of
rings `ρ : R → S` changes the coefficients of the chains.

## Main definitions

* `Published2.CoveringChains.changeCoefficients ρ hp n`: the map `C_n(E; R) → C_n(E; S)`.
-/

open AlgebraicTopology Topology.RelCWComplex

universe u u' v v' w

namespace Published2.CoveringChains

variable {R : Type v} {S : Type v'} [CommRing R] [CommRing S] (ρ : R →+* S) {E : Type u}
  {X : Type u'} [TopologicalSpace E] [TopologicalSpace X] [T2Space X] {p : E → X} {C D : Set X}
  [Topology.RelCWComplex C D] {G : Type w} [Group G] [MulAction G E] [ContinuousConstSMul G E]

private theorem changeCoeff_smul {A B : Set E} (h : B ⊆ A) (n : ℕ) (r : R)
    (z : (relativeChainComplex R A B h).homology n) :
    (relativeHomology.changeCoeff ρ A B h n (r • z) : (relativeChainComplex S A B h).homology n) =
      ρ r • relativeHomology.changeCoeff ρ A B h n z := by
  obtain ⟨x, hx, rfl⟩ := exists_cycleClass R n z
  have hd := fun (n : ℕ) (x : (relativeChainComplex R A B h).X (n + 1)) =>
    relativeChainComplex.changeCoeff_d ρ h x
  rw [← cycleClass_smul R n r x hx]
  refine (homologyAddMap_cycleClass _ hd n _ (hx.smul R n r)).trans ?_
  refine Eq.trans ?_ (congrArg (ρ r • ·) (homologyAddMap_cycleClass _ hd n _ hx).symm)
  rw [relativeChainComplex.changeCoeff_smul, cycleClass_smul S n _ _ (hx.map_addMonoidHom _ hd)]
  rfl

private noncomputable def additiveMap (hp : ∀ (g : G) (e : E), p (g • e) = p e) (n : ℕ) :
    (deckRepresentation R C G hp n).asModule →+ (deckRepresentation S C G hp n).asModule :=
  relativeHomology.changeCoeff ρ (liftedSkeletonLT p C (n + 1)) (liftedSkeletonLT p C n)
    (liftedSkeletonLT_subset_succ p C n) n

private theorem additiveMap_smul (hp : ∀ (g : G) (e : E), p (g • e) = p e) (n : ℕ)
    (r : MonoidAlgebra R G) (x : (deckRepresentation R C G hp n).asModule) :
    additiveMap ρ hp n (r • x) = MonoidAlgebra.mapRingHom G ρ r • additiveMap ρ hp n x := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => rw [zero_smul, map_zero, map_zero, zero_smul]
  | add f g hf hg => rw [add_smul, map_add, map_add, add_smul, hf, hg]
  | single g a =>
    rw [MonoidAlgebra.mapRingHom_single, Representation.single_smul, Representation.single_smul]
    refine (changeCoeff_smul ρ _ n a _).trans (congrArg (ρ a • ·) ?_)
    exact relativeHomology.changeCoeff_map ρ _ (smulMap G g) _ _ _ x

/-- The **change of coefficients** in the cellular chains of a covering `p : E → X` of a CW complex
with group `G`, along a homomorphism `ρ : R → S` of commutative rings: the homomorphism
`C_n(E; R) → C_n(E; S)` that applies `ρ` to the coefficients of a chain.  It sends every cell of `E`
to itself and is semilinear for the homomorphism of group rings `R[G] → S[G]` given by `ρ`.

See more: standard textbooks
Convention: cellular `n`-chains are the classes of relative singular cycles of two consecutive skeleta, and `ρ` is applied to the coefficients of the singular simplices; `G` is any group that acts on `E` along the fibres of a map `p`; the classical case is that of the integers, `R = ℤ`. -/
noncomputable def changeCoefficients (hp : ∀ (g : G) (e : E), p (g • e) = p e) (n : ℕ) :
    (equivariantCellularComplex R C G hp).X n →ₛₗ[MonoidAlgebra.mapRingHom G ρ]
      (equivariantCellularComplex S C G hp).X n :=
  { additiveMap ρ hp n with map_smul' := additiveMap_smul ρ hp n }

end Published2.CoveringChains
