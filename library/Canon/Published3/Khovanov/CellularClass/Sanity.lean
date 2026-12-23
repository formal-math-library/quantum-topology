/-
Tests for the class in Khovanov homology of a cellular cocycle.
-/
import Canon.Published3.Khovanov.CellularClass

/-!
# Tests for the Khovanov class of a cellular cocycle

* Every class in Khovanov homology is the class of a cellular cocycle.
* The class is zero exactly for the coboundaries, so that the map is an isomorphism from the
  cohomology of the cellular cochains to Khovanov homology.
* The class is that of the chain with the values of the cocycle as coefficients.
-/

namespace Published3.Khovanov.Sanity

universe u

open CategoryTheory Burnside KhovanovB

variable (R : Type u) [CommRing R] {D : Diagram.PD} {o : D.Orientation} {j : ℤ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0}}
  {e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃
    {l : D.Circle s → Bool //
      (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ ({j} : Set ℤ)}}
  (he : IsGeneratorMatching D o {j} F e) (m : ℕ) {i : ℤ}
  (hm : i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = m)

/-- The class of a cocycle is that of any Khovanov cycle whose coefficients at the generators are
the values of the cocycle at their elements. -/
theorem cellularClass_eq_mk
    (c : LinearMap.ker (CubeCochain.differential F R R (fun s c => edgeSign (D := D) s c) m))
    (a : ↥(LinearMap.ker (KhovanovB.differential R D) ⊓ bracketPiece R D
      (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
      (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
        2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)))
    (h : ∀ (v : {v : Cube D.numCrossings // v.weight = m}) (x : (F.obj ⟨v.1⟩).carrier),
      a.1 ⟨v.1.vertex, (e v.1.vertex x).1⟩ = c.1 v x) :
    cellularClass R he m hm c = Submodule.Quotient.mk a := by
  have h1 := mem_bracketPiece_of_eq R hm a.2.2
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change BurnsideCochain.toChain R (bracketMatching e) m c.1 = a.1
  rw [← BurnsideCochain.toChain_ofChain R (bracketMatching e) m h1]
  exact congrArg _ (funext fun v => funext fun x => (h v x).symm)

/-- Every class in Khovanov homology is the class of a cellular cocycle. -/
theorem cellularClass_surjective : Function.Surjective (cellularClass R he m hm) := by
  intro y
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have h1 := mem_bracketPiece_of_eq R hm a.2.2
  have h2 := BurnsideCochain.toChain_ofChain R (bracketMatching e) m h1
  refine ⟨⟨BurnsideCochain.ofChain R (bracketMatching e) m a.1, LinearMap.mem_ker.2
    (BurnsideCochain.toChain_injective R (bracketMatching e) (m + 1) ?_)⟩,
    cellularClass_eq_mk R he m hm _ a fun _ _ => rfl⟩
  rw [← BurnsideCochain.differential_toChain R (bracketMatching e)
    (fun s x hs f a b => he.1 s x hs f a b), h2, LinearMap.mem_ker.1 a.2.1, map_zero]

/-- The class of a cocycle is zero exactly if the cocycle is a coboundary. -/
theorem cellularClass_eq_zero_iff
    (c : LinearMap.ker (CubeCochain.differential F R R (fun s c => edgeSign (D := D) s c) (m + 1)))
    (hm : i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card =
      ((m + 1 : ℕ) : ℤ)) :
    cellularClass R he (m + 1) hm c = 0 ↔
      ∃ b, CubeCochain.differential F R R (fun s c => edgeSign (D := D) s c) m b = c.1 := by
  have h1 : cellularClass R he (m + 1) hm c = 0 ↔
      BurnsideCochain.toChain R (bracketMatching e) (m + 1) c.1 ∈
        (bracketPiece R D (i + (Finset.univ.filter fun c : Fin D.numCrossings =>
          D.sign o c = -1).card - 1) (j - (Finset.univ.filter fun c : Fin D.numCrossings =>
            D.sign o c = 1).card + 2 * (Finset.univ.filter fun c : Fin D.numCrossings =>
              D.sign o c = -1).card)).map (KhovanovB.differential R D) :=
    Submodule.Quotient.mk_eq_zero _
  have h2 : i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card - 1 =
      m := by
    rw [hm]
    push_cast
    ring
  rw [h1, h2, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, hxc⟩
    refine ⟨BurnsideCochain.ofChain R (bracketMatching e) m x,
      BurnsideCochain.toChain_injective R (bracketMatching e) (m + 1) ?_⟩
    rw [← BurnsideCochain.differential_toChain R (bracketMatching e)
      (fun s x hs f a b => he.1 s x hs f a b), BurnsideCochain.toChain_ofChain R _ m hx, hxc]
  · rintro ⟨b, hb⟩
    refine ⟨_, BurnsideCochain.toChain_mem R (bracketMatching e) m b, ?_⟩
    rw [BurnsideCochain.differential_toChain R (bracketMatching e)
      (fun s x hs f a b => he.1 s x hs f a b), hb]

end Published3.Khovanov.Sanity
