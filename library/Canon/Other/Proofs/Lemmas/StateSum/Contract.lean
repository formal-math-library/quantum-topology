import Canon.Other.Proofs.Lemmas.Manifold.OrderedComplex
import Canon.Other.Proofs.Lemmas.StateSum.Resolution
import Canon.Other.Proofs.QuantumInvariant.StateSum.BarrettWestbury
import Mathlib.Data.Finset.Update

/-!
# Contracting the simplicial invariant a few triangles at a time

The simplicial invariant is the contraction over all triangles of the product of the tetrahedral
values. A contraction over a set of triangles splits along a partition, and a factor that does not
see these triangles comes out.
-/

open CategoryTheory MonoidalCategory Module

namespace Canon.StateSum

universe w v u t

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleSpherical k C]
  {V : Type t} [DecidableEq V] [Fintype V] (M : OrientedSingularManifold V)
  (l : M.Simplex 1 → C)

/-- A state and a dual state of every triangle. -/
abbrev States : Type (max t v) :=
  ∀ s : M.Simplex 2, faceSpace M l s × dualFaceSpace M l s

/-- The number of states of a triangle. -/
noncomputable abbrev stateRank (s : M.Simplex 2) : ℕ :=
  finrank k (faceSpace M l s)

/-- A basis vector of the states of a triangle with its dual vector. -/
noncomputable def basisPair (s : M.Simplex 2) (i : Fin (stateRank k M l s)) :
    faceSpace M l s × dualFaceSpace M l s :=
  (finBasis k (faceSpace M l s) i, traceDual (finBasis k (faceSpace M l s)) i)

/-- The contraction of `F` over the triangles in `T`, the others keeping the states of `S`. -/
noncomputable def contract (T : Finset (M.Simplex 2)) (F : States M l → k) (S : States M l) : k :=
  ∑ j : ∀ t : T, Fin (stateRank k M l t),
    F (Function.updateFinset S T fun t => basisPair k M l t (j t))

variable {k M l}

/-- The simplicial invariant is the contraction over all triangles. -/
theorem simplicialInvariant_eq_contract :
    simplicialInvariant k M l = contract k M l Finset.univ
      (fun S => ∏ τ, tetrahedronValue k M l (fun s => (S s).1) (fun s => (S s).2) τ) 0 := by
  classical
  rw [contract, simplicialInvariant, pairingContraction]
  refine (Fintype.sum_equiv (Equiv.piCongrLeft (fun s => Fin (stateRank k M l s))
    (Equiv.subtypeUnivEquiv Finset.mem_univ)) _ _ fun j => ?_).symm
  have h : ∀ s : M.Simplex 2,
      Equiv.piCongrLeft (fun s => Fin (stateRank k M l s))
        (Equiv.subtypeUnivEquiv Finset.mem_univ) j s = j ⟨s, Finset.mem_univ s⟩ := fun s =>
    Equiv.piCongrLeft_apply_apply (fun s => Fin (stateRank k M l s))
      (Equiv.subtypeUnivEquiv Finset.mem_univ) j ⟨s, Finset.mem_univ s⟩
  simp only [h]
  refine Finset.prod_congr rfl fun τ _ => ?_
  congr 1 <;> funext s <;> simp [Function.updateFinset, basisPair, traceDual]

/-- A contraction is unchanged when the integrand is. -/
theorem contract_congr {T : Finset (M.Simplex 2)} {F G : States M l → k} (h : ∀ S, F S = G S)
    (S : States M l) : contract k M l T F S = contract k M l T G S := by
  simp only [contract, h]

/-- A contraction over a disjoint union is an iterated one. -/
theorem contract_union {A B : Finset (M.Simplex 2)} (h : Disjoint A B) (F : States M l → k)
    (S : States M l) :
    contract k M l (A ∪ B) F S = contract k M l A (fun S => contract k M l B F S) S := by
  classical
  simp only [contract]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_equiv
    (Equiv.piFinsetUnion (fun t => Fin (stateRank k M l t)) h) _ _ fun j => ?_
  rw [Function.updateFinset_updateFinset h]
  congr 2
  funext t
  obtain ⟨t, ht⟩ := t
  rcases Finset.mem_union.1 ht with ha | hb
  · rw [Equiv.piFinsetUnion_left _ h ha, Equiv.piFinsetUnion_left _ h ha]
  · rw [Equiv.piFinsetUnion_right _ h hb, Equiv.piFinsetUnion_right _ h hb]

/-- A contraction over one triangle is a sum over a basis. -/
theorem contract_singleton (t : M.Simplex 2) (F : States M l → k) (S : States M l) :
    contract k M l {t} F S = ∑ i, F (Function.update S t (basisPair k M l t i)) := by
  classical
  rw [contract]
  refine Fintype.sum_equiv
    (Equiv.piUnique fun a : ({t} : Finset (M.Simplex 2)) => Fin (stateRank k M l a)) _ _ fun j => ?_
  rw [Function.updateFinset_singleton]
  rfl

/-- A factor that does not see the contracted triangles comes out. -/
theorem contract_mul {T : Finset (M.Simplex 2)} {G : States M l → k}
    (hG : ∀ S S' : States M l, (∀ t ∉ T, S t = S' t) → G S = G S') (H : States M l → k)
    (S : States M l) :
    contract k M l T (fun S => G S * H S) S = G S * contract k M l T H S := by
  classical
  simp only [contract, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => congrArg (· * _) (hG _ _ fun t ht => ?_)
  exact dif_neg ht

/-- A contraction is linear in the integrand. -/
theorem contract_sum_mul {Z : Type*} [Fintype Z] (T : Finset (M.Simplex 2)) (c : Z → k)
    (F : Z → States M l → k) (S : States M l) :
    contract k M l T (fun S => ∑ z, c z * F z S) S = ∑ z, c z * contract k M l T (F z) S := by
  simp only [contract, Finset.mul_sum]
  exact Finset.sum_comm

open Classical in
/-- The value of a tetrahedron given by its four vertices, on states of its four triangles. -/
theorem tetrahedronValue_literal (x : ∀ s, faceSpace M l s) (y : ∀ s, dualFaceSpace M l s)
    (a b c d : V) (h) (h023) (h012) (h123) (h013) :
    tetrahedronValue k M l x y ⟨![a, b, c, d], h⟩ =
      if M.sign ⟨![a, b, c, d], h⟩ = 1 then
        tetrahedronPos k (x ⟨![a, c, d], h023⟩) (x ⟨![a, b, c], h012⟩) (y ⟨![b, c, d], h123⟩)
          (y ⟨![a, b, d], h013⟩)
      else
        tetrahedronNeg k (x ⟨![b, c, d], h123⟩) (x ⟨![a, b, d], h013⟩) (y ⟨![a, c, d], h023⟩)
          (y ⟨![a, b, c], h012⟩) := by
  have hx : ∀ {s s' : M.Simplex 2}, s = s' → HEq (x s) (x s') := by rintro s s' rfl; rfl
  have hy : ∀ {s s' : M.Simplex 2}, s = s' → HEq (y s) (y s') := by rintro s s' rfl; rfl
  let τ : M.Simplex 3 := ⟨![a, b, c, d], h⟩
  have e1 : τ.face 1 = ⟨![a, c, d], h023⟩ :=
    Subtype.ext (funext fun i => by fin_cases i <;> rfl)
  have e3 : τ.face 3 = ⟨![a, b, c], h012⟩ :=
    Subtype.ext (funext fun i => by fin_cases i <;> rfl)
  have e0 : τ.face 0 = ⟨![b, c, d], h123⟩ :=
    Subtype.ext (funext fun i => by fin_cases i <;> rfl)
  have e2 : τ.face 2 = ⟨![a, b, d], h013⟩ :=
    Subtype.ext (funext fun i => by fin_cases i <;> rfl)
  unfold tetrahedronValue
  split_ifs
  · have q1 := hx e1; have q3 := hx e3; have q0 := hy e0; have q2 := hy e2
    exact congr (congr (congr (congrArg _ (eq_of_heq q1)) (eq_of_heq q3)) (eq_of_heq q0))
      (eq_of_heq q2)
  · have q0 := hx e0; have q2 := hx e2; have q1 := hy e1; have q3 := hy e3
    exact congr (congr (congr (congrArg _ (eq_of_heq q0)) (eq_of_heq q2)) (eq_of_heq q1))
      (eq_of_heq q3)

open Classical in
/-- The simplicial invariant, contracted first over the triangles outside a set `K` that contains
the faces of the tetrahedra in `Q`. -/
theorem simplicialInvariant_eq_contract_split (K : Finset (M.Simplex 2))
    (Q : Finset (M.Simplex 3)) (hQ : ∀ τ ∈ Q, ∀ i, τ.face i ∈ K) :
    simplicialInvariant k M l = contract k M l K (fun S =>
      (∏ τ ∈ Q, tetrahedronValue k M l (fun s => (S s).1) (fun s => (S s).2) τ) *
        contract k M l Kᶜ (fun S =>
          ∏ τ ∈ Qᶜ, tetrahedronValue k M l (fun s => (S s).1) (fun s => (S s).2) τ) S) 0 := by
  rw [simplicialInvariant_eq_contract, ← Finset.union_compl K,
    contract_union disjoint_compl_right]
  refine contract_congr (fun S => ?_) 0
  simp only [← Finset.prod_mul_prod_compl Q]
  refine contract_mul (fun S S' h => Finset.prod_congr rfl fun τ hτ => ?_) _ S
  unfold tetrahedronValue
  have h' : ∀ i, S (τ.face i) = S' (τ.face i) := fun i => h _ (by simpa using hQ τ hτ i)
  split_ifs <;> simp only [h']

end Canon.StateSum
