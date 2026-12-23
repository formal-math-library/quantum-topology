import Canon.Other.Proofs.Lemmas.Subfactor.CommutantRow
import Canon.Other.Proofs.Subfactor.HigherRelativeCommutant
import Canon.Other.Proofs.Subfactor.Hyperfinite
import Canon.Other.Proofs.Subfactor.Index
import Canon.Other.Proofs.Subfactor.LatticeInvariants
import Canon.Other.Proofs.Subfactor.TraceSequence

/-!
# The standard invariant and the principal graphs of a subfactor

The higher relative commutants of a Jones tower form, with the trace and the Jones projections,
the standard invariant; their Bratteli diagrams give the principal and dual principal graphs.

## Main definitions

* `Canon.Subfactor.JonesTower.principalGraph`, `dualPrincipalGraph`
* `Canon.Subfactor.JonesTower.IsStandardInvariant`, `Canon.Subfactor.IsStandardInvariant`
* `Canon.Subfactor.HasFiniteDepth`, `IsAmenable`, `IsStronglyAmenable`
* `Canon.Subfactor.AreConjugate`
-/

noncomputable section

open scoped ENNReal

universe u v

namespace Canon.Subfactor

open FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Subfactor M}

namespace JonesTower

variable (T : N.JonesTower)

theorem incl_mem_higherRelativeCommutant {m n : ℕ} (h : m ≤ n) {x : T.obj n}
    (hx : x ∈ T.higherRelativeCommutant h) :
    T.incl n x ∈ T.higherRelativeCommutant (h.trans n.le_succ) := by
  rw [mem_higherRelativeCommutant_iff] at hx ⊢
  intro a
  rw [T.inclLE_succ h, StarAlgHom.comp_apply, ← map_mul, ← map_mul, hx a]

/-- The inclusion between higher relative commutants. -/
def commutantIncl {m n : ℕ} (h : m ≤ n) :
    T.higherRelativeCommutant h →⋆ₐ[ℂ] T.higherRelativeCommutant (h.trans n.le_succ) :=
  ((T.incl n).comp (T.higherRelativeCommutant h).subtype).codRestrict _
    fun x => T.incl_mem_higherRelativeCommutant h x.2

theorem proj_mem_higherRelativeCommutant {m n : ℕ} (h : m ≤ n) :
    T.proj n ∈ T.higherRelativeCommutant (show m ≤ n + 2 by omega) := by
  obtain ⟨φ, hφ, -, hι, he⟩ := T.isBasicConstruction n
  rw [mem_higherRelativeCommutant_iff]
  intro a
  rw [T.inclLE_succ (show m ≤ n + 1 by omega), T.inclLE_succ h]
  simp only [StarAlgHom.comp_apply]
  apply hφ
  have hmem : T.incl n (T.inclLE h a) ∈ T.sub n := by
    rw [← SetLike.mem_coe, T.coe_sub]
    exact ⟨_, rfl⟩
  rw [map_mul, map_mul, hι, he]
  exact ((T.sub n).jonesProjection_mul_leftMul ⟨_, hmem⟩).symm

/-- The Jones projection `e_{n+1}` in the algebra `P_m′ ∩ P_{n+2}`, for `m ≤ n`. -/
def commutantProj {m n : ℕ} (h : m ≤ n) :
    T.higherRelativeCommutant (show m ≤ n + 2 by omega) :=
  ⟨T.proj n, T.proj_mem_higherRelativeCommutant h⟩

theorem isMinimalProjection_one (n : ℕ) :
    IsMinimalProjection (1 : T.higherRelativeCommutant (le_refl n)) := by
  have hne : (1 : T.obj n) ≠ 0 := fun h => by
    simpa [h] using tr_one (M := T.obj n)
  refine ⟨.one _, fun h => hne (congrArg Subtype.val h), fun q hq _ => ?_⟩
  have hc : q.1 ∈ Set.center (T.obj n) := by
    refine Semigroup.mem_center_iff.2 fun a => ?_
    have := (T.mem_higherRelativeCommutant_iff le_rfl q.1).1 q.2 a
    simpa using this
  rw [IIOneFactor.center_eq] at hc
  obtain ⟨c, hc⟩ := hc
  have h2 : algebraMap ℂ (T.obj n) (c * c) = algebraMap ℂ (T.obj n) c := by
    rw [map_mul, hc]
    exact congrArg Subtype.val hq.isIdempotentElem.eq
  have : Nontrivial (T.obj n) := ⟨⟨1, 0, hne⟩⟩
  rcases eq_or_ne c 0 with rfl | h0
  · exact Or.inl (Subtype.ext (by simp [← hc]))
  · have : c = 1 :=
      mul_left_cancel₀ h0 (((algebraMap ℂ (T.obj n)).injective h2).trans (mul_one c).symm)
    exact Or.inr (Subtype.ext (by simp [← hc, this]))

/-- The algebra `N′ ∩ M_{k-1}` of a tower, as a type. -/
abbrev evenRow (k : ℕ) : Type u := T.higherRelativeCommutant (Nat.zero_le k)

/-- The algebra `M′ ∩ M_k` of a tower, as a type. -/
abbrev oddRow (k : ℕ) : Type u := T.higherRelativeCommutant (Nat.le_add_left 1 k)

/-- The trace on a higher relative commutant. -/
def commutantTr {m n : ℕ} (h : m ≤ n) : T.higherRelativeCommutant h →ₗ[ℂ] ℂ :=
  (tr (M := T.obj n)).comp (T.higherRelativeCommutant h).toSubalgebra.val.toLinearMap

/-- The principal graph of a Jones tower of `N ⊂ M`: the Bratteli diagram of
`N′ ∩ N ⊂ N′ ∩ M ⊂ N′ ∩ M₁ ⊂ ⋯` without its reflected part, pointed at the unit of `N′ ∩ N`.
The index is finite: the factors of a tower are II₁, so a tower exists only for finite index
(`JonesTower.hasFiniteIndex`), and then all these algebras are finite-dimensional.



-/
def principalGraph : PointedGraph.{u} :=
  Subfactor.principalGraph (A := T.evenRow) (fun k => T.commutantProj (Nat.zero_le k))
    (fun k => T.commutantIncl (Nat.zero_le k)) (T.isMinimalProjection_one 0)
    (T.isTracialMarkovTower_zero _ _ (fun k => T.commutantTr (Nat.zero_le k)) (fun _ _ => rfl)
      (fun _ => rfl) fun _ _ => rfl)

/-- The dual principal graph of a Jones tower of `N ⊂ M`: the graph made in the same way from
`M′ ∩ M ⊂ M′ ∩ M₁ ⊂ ⋯`, that is, the principal graph of `M ⊂ M₁`. As for the principal graph,
a tower forces finite index and finite-dimensional algebras.

-/
def dualPrincipalGraph : PointedGraph.{u} :=
  Subfactor.principalGraph (A := T.oddRow) (fun k => T.commutantProj (Nat.le_add_left 1 k))
    (fun k => T.commutantIncl (Nat.le_add_left 1 k)) (T.isMinimalProjection_one 1)
    (T.isTracialMarkovTower_one _ _ (fun k => T.commutantTr (Nat.le_add_left 1 k)) (fun _ _ => rfl)
      (fun _ => rfl) fun _ _ => rfl)

/-- A standard λ-lattice is the standard invariant read off from a Jones tower if its algebras
`A i j` are identified with the higher relative commutants `P_i′ ∩ P_j`, compatibly with the
inclusions, the trace and the Jones projections, and `λ` is the inverse of the index.

-/
def IsStandardInvariant (L : StandardLambdaLattice) : Prop :=
  N.index = ENNReal.ofReal L.lam⁻¹ ∧
    ∃ g : ∀ j, L.alg 0 j →⋆ₐ[ℂ] T.obj j,
      (∀ j (x : L.alg 0 j), g (j + 1) (L.rowInclusion j x) = T.incl j (g j x)) ∧
      (∀ i j (h : i ≤ j),
        g j '' {x | (x : L.Alg) ∈ L.alg i j} = T.higherRelativeCommutant h) ∧
      (∀ n, g (n + 2) ⟨L.proj n, L.alg_mono _ _ _ _ (Nat.zero_le n) le_rfl (L.proj_mem n)⟩
        = T.proj n) ∧
      ∀ j (x : L.alg 0 j), tr (g j x) = L.tr x

end JonesTower

/-- A standard λ-lattice is a standard invariant of a subfactor if it is the one read off from
some Jones tower of it.



-/
def IsStandardInvariant (N : Subfactor M) (L : StandardLambdaLattice) : Prop :=
  ∃ T : N.JonesTower, T.IsStandardInvariant L

/-- A subfactor has finite depth if it has finite index and its principal graph is finite.



-/
def HasFiniteDepth (N : Subfactor M) : Prop :=
  N.HasFiniteIndex ∧ ∃ T : N.JonesTower, Finite T.principalGraph.V

/-- A subfactor of finite index is amenable if its standard invariant is: the squared norm of its
principal graph is its index.



-/
def IsAmenable (N : Subfactor M) : Prop :=
  N.HasFiniteIndex ∧ ∃ T : N.JonesTower, T.principalGraph.graphNorm ^ 2 = N.index

/-- A subfactor is strongly amenable if both factors are hyperfinite and it is amenable and
ergodic: for a Jones tower, the traces on the unions of the algebras `N′ ∩ M_k` and of the
algebras `M′ ∩ M_k` are extreme tracial states.



-/
def IsStronglyAmenable (N : Subfactor M) : Prop :=
  IsHyperfinite M ∧ IsHyperfinite N ∧ N.HasFiniteIndex ∧ ∃ T : N.JonesTower,
    T.principalGraph.graphNorm ^ 2 = N.index ∧
    IsExtremeTracialState (A := T.evenRow) (fun k => T.commutantIncl (Nat.zero_le k))
      (fun k => T.commutantTr (Nat.zero_le k)) ∧
    IsExtremeTracialState (A := T.oddRow) (fun k => T.commutantIncl (Nat.le_add_left 1 k))
      (fun k => T.commutantTr (Nat.le_add_left 1 k))

/-- Two subfactors `N ⊂ M` and `P ⊂ Q` are conjugate if a ⋆-isomorphism of `M` onto `Q` carries
`N` onto `P`.

-/
def AreConjugate (N : Subfactor M) {Q : Type v} [CStarAlgebra Q] [FiniteVonNeumannAlgebra Q]
    [IIOneFactor Q] (P : Subfactor Q) : Prop :=
  ∃ θ : M ≃⋆ₐ[ℂ] Q, θ '' (N : Set M) = P

end Canon.Subfactor

end
