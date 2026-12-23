/-
Proofs of the theorems on the Chekhov–Fock coordinate changes.
-/
import Canon.QuantumTeichmuller.ChekhovFock.Statements
import Canon.Lemmas.QuantumTeichmuller.CoordinateChange

/-!
# Proofs of the theorems on the Chekhov–Fock coordinate changes

The three theorems follow from `FareySet.IdealTriangulation.existsUnique_algEquiv_fractionAlgebra`:
there is exactly one family of isomorphisms between the fraction algebras of the Chekhov–Fock
algebras of the ideal triangulations that is compatible with composition, is the explicit
coordinate change `FareySet.IdealTriangulation.flipAlgEquiv` on diagonal exchanges, and permutes
the generators on re-indexings.
-/

namespace QuantumTeichmuller

open FareySet FareySet.IdealTriangulation Skein.QuantumTorus

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E}

/-- The Chekhov–Fock coordinate change isomorphisms exist, with the composition rule, the rule
for re-indexings and the formula for diagonal exchanges.

Route: Hiatt gives no proof and refers to Chekhov–Fock, Kashaev and Liu. If no ideal triangulation
has its edges indexed by `Fin n`, the family is empty and every clause holds vacuously; otherwise
the action has the laws of a deck action by `FareySet.IdealTriangulation.isFareyAction`. In those
papers the isomorphism of two triangulations is the composite of the coordinate changes along a
chain of diagonal exchanges and re-indexings, and the proof cites two facts: such chains join any
two triangulations, and two chains differ by the inverse, distant commutation and pentagon
relations. Both are replaced by the extension theorem
`FareySet.IdealTriangulation.existsUnique_holonomy`, proved by combing the triangulations towards a
base triangulation. The relations for the coordinate changes are
`FareySet.IdealTriangulation.algFlipRelations_fractionField`; the resulting family is
`FareySet.IdealTriangulation.existsUnique_algEquiv_fractionAlgebra`. The formula of clause 3 is
`FareySet.IdealTriangulation.flipAlgEquiv_fractionGen_of_adjacent_ne`. Departure: the surface is
given by its universal cover and its Farey set, as stated in the theorem. -/
theorem exists_coordinateChange_comp_reindex_flip_proved (n : ℕ) (q : ℂˣ) :
    ∃ Φ : ∀ T T' : IdealTriangulation G p cusp (Fin n),
        T'.FractionAlgebra ℂ q ≃ₐ[ℂ] T.FractionAlgebra ℂ q,
      (∀ (T T' T'' : IdealTriangulation G p cusp (Fin n)) (x : T''.FractionAlgebra ℂ q),
        Φ T T' (Φ T' T'' x) = Φ T T'' x) ∧
      (∀ (T : IdealTriangulation G p cusp (Fin n)) (α : Equiv.Perm (Fin n)) (i : Fin n),
        Φ T (T.reindex α) ((T.reindex α).fractionGen q i) = T.fractionGen q (α i)) ∧
      ∀ (T T' : IdealTriangulation G p cusp (Fin n)) (i : Fin n) (v₁ v₂ v₃ v₄ : C),
        T.IsFlip T' i → T.IsQuadrilateral v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some i →
        T.label s(v₁, v₂) ≠ T.label s(v₂, v₃) → T.label s(v₂, v₃) ≠ T.label s(v₃, v₄) →
        T.label s(v₃, v₄) ≠ T.label s(v₄, v₁) → T.label s(v₄, v₁) ≠ T.label s(v₁, v₂) →
        Φ T T' (T'.fractionGen q i) = (T.fractionGen q i)⁻¹ ∧
        ∀ h : Fin n, h ≠ i →
          (0 ≤ T.adjacency h i → Φ T T' (T'.fractionGen q h) =
            ((List.range (T.adjacency h i).toNat).map
              fun k : ℕ => 1 + (q : ℂ) ^ (2 * k + 1) • T.fractionGen q i).prod *
                T.fractionGen q h) ∧
          (T.adjacency h i < 0 → Φ T T' (T'.fractionGen q h) =
            (((List.range (-T.adjacency h i).toNat).map
              fun k : ℕ => 1 + (q : ℂ) ^ (2 * k + 1) • (T.fractionGen q i)⁻¹).prod)⁻¹ *
                T.fractionGen q h) := by
  rcases isEmpty_or_nonempty (IdealTriangulation G p cusp (Fin n)) with hT | ⟨⟨T₀⟩⟩
  · exact ⟨fun T => isEmptyElim T, fun T => isEmptyElim T, fun T => isEmptyElim T,
      fun T => isEmptyElim T⟩
  have := T₀.isFareyAction
  obtain ⟨Φ, ⟨hcomp, hflip, hre⟩, -⟩ :=
    existsUnique_algEquiv_fractionAlgebra (G := G) (p := p) (cusp := cusp) (ι := Fin n) q
  refine ⟨Φ, hcomp, hre, fun T T' i v₁ v₂ v₃ v₄ hf hq hi h12 h23 h34 h41 => ?_⟩
  have e : ⇑(Φ T T') = ⇑(flipAlgEquiv q hf) := funext (hflip T T' i hf)
  rw [e]
  exact flipAlgEquiv_fractionGen_of_adjacent_ne q hf hq.1 hi h12 h23 h34 h41

/-- The Chekhov–Fock–Kashaev coordinate change isomorphisms exist, with the composition rule, the
matching of two numberings of one triangulation and the formula for diagonal exchanges.

Route: Bonahon and Wong give no proof and refer to Chekhov–Fock and Kashaev. If no ideal
triangulation has its edges indexed by `Fin n`, the family is empty and every clause holds
vacuously; otherwise the action has the laws of a deck action by
`FareySet.IdealTriangulation.isFareyAction`. In those papers the isomorphism of two triangulations
is the composite of the coordinate changes along a chain of diagonal exchanges, and the proof cites
two facts: such chains join any two triangulations, and two chains differ by the inverse, distant
commutation and pentagon relations. Both are replaced by the extension theorem
`FareySet.IdealTriangulation.existsUnique_holonomy`, proved by combing the triangulations towards a
base triangulation. The relations for the coordinate changes are
`FareySet.IdealTriangulation.algFlipRelations_fractionField`; the resulting family is
`FareySet.IdealTriangulation.existsUnique_algEquiv_fractionAlgebra`, whose value on a re-indexing
permutes the generators: this is the clause on two numberings of one triangulation. The formula for
a diagonal exchange is `FareySet.IdealTriangulation.flipAlgEquiv_fractionGen_of_adjacent_ne`.
Departure: the surface is given by its universal cover and its Farey set, and a triangulation comes
with the numbering of its edges, as stated in the theorem. -/
theorem exists_coordinateChange_comp_flip_proved (n : ℕ) (q : ℂˣ) :
    ∃ Φ : ∀ T T' : IdealTriangulation G p cusp (Fin n),
        T'.FractionAlgebra ℂ q ≃ₐ[ℂ] T.FractionAlgebra ℂ q,
      (∀ (T T' T'' : IdealTriangulation G p cusp (Fin n)) (x : T''.FractionAlgebra ℂ q),
        Φ T T'' x = Φ T T' (Φ T' T'' x)) ∧
      (∀ (T : IdealTriangulation G p cusp (Fin n)) (α : Equiv.Perm (Fin n)) (i : Fin n),
        Φ T (T.reindex α) ((T.reindex α).fractionGen q i) = T.fractionGen q (α i)) ∧
      ∀ (T T' : IdealTriangulation G p cusp (Fin n)) (i : Fin n) (v₁ v₂ v₃ v₄ : C),
        T.IsFlip T' i → T.IsQuadrilateral v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some i →
        T.label s(v₁, v₂) ≠ T.label s(v₂, v₃) → T.label s(v₂, v₃) ≠ T.label s(v₃, v₄) →
        T.label s(v₃, v₄) ≠ T.label s(v₄, v₁) → T.label s(v₄, v₁) ≠ T.label s(v₁, v₂) →
        Φ T T' (T'.fractionGen q i) = (T.fractionGen q i)⁻¹ ∧
        ∀ h : Fin n, h ≠ i →
          (0 ≤ T.adjacency h i → Φ T T' (T'.fractionGen q h) =
            ((List.range (T.adjacency h i).toNat).map
              fun k : ℕ => 1 + (q : ℂ) ^ (2 * k + 1) • T.fractionGen q i).prod *
                T.fractionGen q h) ∧
          (T.adjacency h i < 0 → Φ T T' (T'.fractionGen q h) =
            (((List.range (-T.adjacency h i).toNat).map
              fun k : ℕ => 1 + (q : ℂ) ^ (2 * k + 1) • (T.fractionGen q i)⁻¹).prod)⁻¹ *
                T.fractionGen q h) := by
  rcases isEmpty_or_nonempty (IdealTriangulation G p cusp (Fin n)) with hT | ⟨⟨T₀⟩⟩
  · exact ⟨fun T => isEmptyElim T, fun T => isEmptyElim T, fun T => isEmptyElim T,
      fun T => isEmptyElim T⟩
  have := T₀.isFareyAction
  obtain ⟨Φ, ⟨hcomp, hflip, hre⟩, -⟩ :=
    existsUnique_algEquiv_fractionAlgebra (G := G) (p := p) (cusp := cusp) (ι := Fin n) q
  refine ⟨Φ, fun T T' T'' x => (hcomp T T' T'' x).symm, hre,
    fun T T' i v₁ v₂ v₃ v₄ hf hq hi h12 h23 h34 h41 => ?_⟩
  have e : ⇑(Φ T T') = ⇑(flipAlgEquiv q hf) := funext (hflip T T' i hf)
  rw [e]
  exact flipAlgEquiv_fractionGen_of_adjacent_ne q hf hq.1 hi h12 h23 h34 h41

/-- There is exactly one family of Chekhov–Fock coordinate changes with the composition rule,
the rule for re-indexings and the formulas of Bonahon and Liu for diagonal exchanges.

Route: If no ideal triangulation has its edges indexed by `Fin n`, the family is empty, and it
exists and is unique vacuously; otherwise the action has the laws of a deck action by
`FareySet.IdealTriangulation.isFareyAction`, and the proof is as follows. Bonahon and Liu refer to
Chekhov–Fock and Liu for the existence and sketch the proof after the theorem; it cites the fact
that any two triangulations are joined by diagonal exchanges and re-indexings, and needs the
independence of the chain, which Liu takes from the theorem of Harer and Penner that two chains
differ by exchanges in distant edges and by pentagons. Both are replaced by the extension theorem
`FareySet.IdealTriangulation.existsUnique_holonomy`, proved by combing the triangulations towards a
base triangulation, applied to the relations
`FareySet.IdealTriangulation.algFlipRelations_fractionField`, of which the pentagon, the computation
of Chekhov and Fock, is `FareySet.IdealTriangulation.flipHom_pentagon_of_isPentagonOf`; this gives
`FareySet.IdealTriangulation.existsUnique_algEquiv_fractionAlgebra`. Existence: the values of that
family on the generators in the five cases are
`FareySet.IdealTriangulation.sidesFormulas_flipAlgEquiv`. Uniqueness: the formulas determine the
isomorphism of every diagonal exchange
(`FareySet.IdealTriangulation.eq_flipAlgEquiv_of_sidesFormulas`): in their Cases 2', 3', 5', where
no formula is imposed, it is the inverse of the isomorphism of the exchange back, by the composition
rule; a family is determined by its isomorphisms on diagonal exchanges and re-indexings. Departure:
the surface is given by its universal cover and its Farey set, as stated in the theorem. -/
theorem existsUnique_coordinateChange_proved (n : ℕ) (q : ℂˣ) :
    ∃! Φ : ∀ T T' : IdealTriangulation G p cusp (Fin n),
        T'.FractionAlgebra ℂ q ≃ₐ[ℂ] T.FractionAlgebra ℂ q,
      (∀ (T T' T'' : IdealTriangulation G p cusp (Fin n)) (x : T''.FractionAlgebra ℂ q),
        Φ T T'' x = Φ T T' (Φ T' T'' x)) ∧
      (∀ (T : IdealTriangulation G p cusp (Fin n)) (α : Equiv.Perm (Fin n)) (i : Fin n),
        Φ T (T.reindex α) ((T.reindex α).fractionGen q i) = T.fractionGen q (α i)) ∧
      ∀ (T T' : IdealTriangulation G p cusp (Fin n)) (i j k l m : Fin n) (v₁ v₂ v₃ v₄ : C),
        T.IsFlip T' i → T.IsQuadrilateral v₁ v₂ v₃ v₄ → T.label s(v₂, v₄) = some i →
        T.label s(v₂, v₃) = some j → T.label s(v₁, v₂) = some k →
        T.label s(v₄, v₁) = some l → T.label s(v₃, v₄) = some m →
        (∀ h : Fin n, h ≠ i → h ≠ j → h ≠ k → h ≠ l → h ≠ m →
          Φ T T' (T'.fractionGen q h) = T.fractionGen q h) ∧
        Φ T T' (T'.fractionGen q i) = (T.fractionGen q i)⁻¹ ∧
        (j ≠ k → j ≠ l → j ≠ m → k ≠ l → k ≠ m → l ≠ m →
          Φ T T' (T'.fractionGen q j) =
            (1 + (q : ℂ) • T.fractionGen q i) * T.fractionGen q j ∧
          Φ T T' (T'.fractionGen q k) =
            (1 + (q : ℂ) • (T.fractionGen q i)⁻¹)⁻¹ * T.fractionGen q k ∧
          Φ T T' (T'.fractionGen q l) =
            (1 + (q : ℂ) • T.fractionGen q i) * T.fractionGen q l ∧
          Φ T T' (T'.fractionGen q m) =
            (1 + (q : ℂ) • (T.fractionGen q i)⁻¹)⁻¹ * T.fractionGen q m) ∧
        (j = l → k ≠ m →
          Φ T T' (T'.fractionGen q j) =
            (1 + (q : ℂ) • T.fractionGen q i) * (1 + (q : ℂ) ^ 3 • T.fractionGen q i) *
              T.fractionGen q j ∧
          Φ T T' (T'.fractionGen q k) =
            (1 + (q : ℂ) • (T.fractionGen q i)⁻¹)⁻¹ * T.fractionGen q k ∧
          Φ T T' (T'.fractionGen q m) =
            (1 + (q : ℂ) • (T.fractionGen q i)⁻¹)⁻¹ * T.fractionGen q m) ∧
        (j = k → l ≠ m →
          Φ T T' (T'.fractionGen q j) = T.fractionGen q i * T.fractionGen q j ∧
          Φ T T' (T'.fractionGen q l) =
            (1 + (q : ℂ) • T.fractionGen q i) * T.fractionGen q l ∧
          Φ T T' (T'.fractionGen q m) =
            (1 + (q : ℂ) • (T.fractionGen q i)⁻¹)⁻¹ * T.fractionGen q m) ∧
        (j = l → k = m →
          Φ T T' (T'.fractionGen q j) =
            (1 + (q : ℂ) • T.fractionGen q i) * (1 + (q : ℂ) ^ 3 • T.fractionGen q i) *
              T.fractionGen q j ∧
          Φ T T' (T'.fractionGen q k) =
            (1 + (q : ℂ) • (T.fractionGen q i)⁻¹)⁻¹ *
              (1 + (q : ℂ) ^ 3 • (T.fractionGen q i)⁻¹)⁻¹ * T.fractionGen q k) ∧
        (j = k → l = m →
          Φ T T' (T'.fractionGen q j) = T.fractionGen q i * T.fractionGen q j ∧
          Φ T T' (T'.fractionGen q l) = T.fractionGen q i * T.fractionGen q l) := by
  rcases isEmpty_or_nonempty (IdealTriangulation G p cusp (Fin n)) with hT | ⟨⟨T₀⟩⟩
  · exact ⟨fun T => isEmptyElim T,
      ⟨fun T => isEmptyElim T, fun T => isEmptyElim T, fun T => isEmptyElim T⟩,
      fun Φ' _ => funext fun T => isEmptyElim T⟩
  have := T₀.isFareyAction
  obtain ⟨Φ, ⟨hcomp, hflip, hre⟩, huniq⟩ :=
    existsUnique_algEquiv_fractionAlgebra (G := G) (p := p) (cusp := cusp) (ι := Fin n) q
  refine ⟨Φ, ⟨fun T T' T'' x => (hcomp T T' T'' x).symm, hre,
    fun T T' i j k l m v₁ v₂ v₃ v₄ hf hq hi hj hk hl hm => ?_⟩, ?_⟩
  · have e : ⇑(Φ T T') = ⇑(flipAlgEquiv q hf) := funext (hflip T T' i hf)
    rw [e]
    exact sidesFormulas_flipAlgEquiv q hf hq.1 hi hj hk hl hm
  · rintro Φ' ⟨hcomp', hre', hflip'⟩
    exact huniq Φ' ⟨fun T T' T'' x => (hcomp' T T' T'' x).symm,
      fun T T' i h x => eq_flipAlgEquiv_of_sidesFormulas q Φ' hcomp'
        (fun T T' i j k l m v₁ v₂ v₃ v₄ hf hq hi =>
          hflip' T T' i j k l m v₁ v₂ v₃ v₄ hf (hf.isQuadrilateral hq hi) hi) h x, hre'⟩

end QuantumTeichmuller
