import Canon.Other.Proofs.Lemmas.StateSum.MultiplicityFree
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.StateSum

/-!
# The weighted sum of simplicial invariants as a spin network sum

In a spherical category whose simple objects are numbered by the even colours, with a vertex for
each admissible triple that has the trihedral and tetrahedral coefficients as values, the sum over
labellings of the simplicial invariants of an ordered complex, weighted by dimensions, is the sum
of the spin network terms of any triangulation with the same simplices.

## Main results

* `Canon.RobertsDouble.sum_simplicialInvariant_eq_sum_spinNetworkTerm`
-/

open CategoryTheory MonoidalCategory Module

namespace Canon.RobertsDouble

open StateSum GluedTriangulation

universe w v u t

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C] [IsFiniteSemisimpleSpherical k C]
  {V : Type t} [DecidableEq V] [Fintype V] (S : OrientedSingularManifold V)

/-- An edge of a face of a simplex is that edge of the simplex. -/
theorem edge_face (τ : S.Simplex 3) (i : Fin 4) (a b : Fin 3) (h : a < b) :
    (τ.face i).edge a b h = τ.edge (i.succAbove a) (i.succAbove b) (i.strictMono_succAbove h) :=
  Subtype.ext rfl

/-- A six-tuple is admissible exactly when the triples of its faces, each listed from the edge
opposite its first vertex, are. -/
theorem isAdmissibleSextuple_iff_faces {r a b c d e f : ℕ} :
    IsAdmissibleSextuple r a b c d e f ↔ IsAdmissibleTriple r d f b ∧
      IsAdmissibleTriple r c b a ∧ IsAdmissibleTriple r d e c ∧ IsAdmissibleTriple r e f a := by
  simp only [IsAdmissibleSextuple, IsAdmissibleTriple, Nat.even_iff]
  omega

open Classical in
/-- The sum over labellings of simplicial invariants times dimensions is the sum over even
admissible colourings of the spin network terms. -/
theorem sum_simplicialInvariant_eq_sum_spinNetworkTerm {M : Type*} [TopologicalSpace M]
    (T : GluedTriangulation M) (eT : S.Simplex 3 ≃ T.Tetrahedron) (eE : S.Simplex 1 ≃ T.Edge)
    (eF : S.Simplex 2 ≃ T.Face)
    (hE : ∀ τ a b (h : a < b), T.edge (eT τ) a b h.ne = eE (τ.edge a b h))
    (hF : ∀ τ i, T.face (eT τ, i) = eF (τ.face i))
    (r : ℕ) (q : kˣ) {ι : Type*} [Fintype ι] (J : ι → C) (col : ι → ℕ)
    (hcol : Function.Injective col)
    (hrange : ∀ n, (∃ a, col a = n) ↔ n ≤ r - 2 ∧ Even n)
    (hdim : ∀ a, qdim k (J a) = colorWeight q (col a))
    (x : ∀ a b c, triangleSpace (J a) (J b) (J c))
    (y : ∀ a b c, dualTriangleSpace (J a) (J b) (J c))
    (hzero : ∀ a b c, ¬ IsAdmissibleTriple r (col a) (col b) (col c) →
      finrank k (triangleSpace (J a) (J b) (J c)) = 0)
    (hrank : ∀ a b c, IsAdmissibleTriple r (col a) (col b) (col c) →
      finrank k (triangleSpace (J a) (J b) (J c)) = 1)
    (hθ : ∀ a b c, IsAdmissibleTriple r (col a) (col b) (col c) →
      homTracePairing k (J b) (J a ⊗ J c) (x a b c) (y a b c) =
          thetaCoefficient q (col a) (col b) (col c) ∧
        thetaCoefficient q (col a) (col b) (col c) ≠ 0)
    (hpos : ∀ a b c d e f,
      IsAdmissibleSextuple r (col a) (col b) (col c) (col d) (col e) (col f) →
      tetrahedronPos k (x d f b) (x c b a) (y d e c) (y e f a) =
        tetrahedralCoefficient q (col a) (col b) (col c) (col d) (col e) (col f))
    (hneg : ∀ a b c d e f,
      IsAdmissibleSextuple r (col a) (col b) (col c) (col d) (col e) (col f) →
      tetrahedronNeg k (x d e c) (x e f a) (y d f b) (y c b a) =
        tetrahedralCoefficient q (col a) (col b) (col c) (col d) (col e) (col f)) :
    ∑ j : S.Simplex 1 → ι,
        simplicialInvariant k S (fun e => J (j e)) * ∏ e, qdim k (J (j e)) =
      ∑ c ∈ T.so3AdmissibleColorings r, T.spinNetworkTerm q c := by
  let c : (S.Simplex 1 → ι) → T.Edge → ℕ := fun j e => col (j (eE.symm e))
  let P : ι → ι → ι → Prop := fun a b c => IsAdmissibleTriple r (col a) (col b) (col c)
  let face : (S.Simplex 1 → ι) → S.Simplex 2 → Prop := fun j s => P (j (s.edge 1 2 (by decide)))
    (j (s.edge 0 2 (by decide))) (j (s.edge 0 1 (by decide)))
  have hce : ∀ j τ a b (h : a < b), c j (T.edge (eT τ) a b h.ne) = col (j (τ.edge a b h)) :=
    fun j τ a b h => by simp [c, hE τ a b h]
  have hmem : ∀ j, c j ∈ T.so3AdmissibleColorings r ↔ ∀ s, face j s := by
    intro j
    have hle : ∀ e, c j e ≤ r - 2 ∧ Even (c j e) := fun e => (hrange _).1 ⟨_, rfl⟩
    simp only [so3AdmissibleColorings, admissibleColorings, Finset.mem_filter,
      Fintype.mem_piFinset, Finset.mem_Iic, GluedTriangulation.IsAdmissibleColoring]
    refine ⟨fun h s => ?_, fun h => ⟨⟨fun e => (hle e).1, fun e => (hle e).1, fun t => ?_⟩,
      fun e => (hle e).2⟩⟩
    · obtain ⟨⟨τ, i⟩, ⟨rfl, -⟩, -⟩ := S.existsUnique_coface s 1
      have h' := h.1.2.2 (eT τ)
      rw [hce j τ 0 1 (by decide), hce j τ 0 2 (by decide), hce j τ 1 2 (by decide),
        hce j τ 2 3 (by decide), hce j τ 1 3 (by decide), hce j τ 0 3 (by decide),
        isAdmissibleSextuple_iff_faces] at h'
      fin_cases i
      exacts [h'.2.2.1, h'.1, h'.2.2.2, h'.2.1]
    · obtain ⟨τ, rfl⟩ := eT.surjective t
      rw [hce j τ 0 1 (by decide), hce j τ 0 2 (by decide), hce j τ 1 2 (by decide),
        hce j τ 2 3 (by decide), hce j τ 1 3 (by decide), hce j τ 0 3 (by decide),
        isAdmissibleSextuple_iff_faces]
      exact ⟨h (τ.face 1), h (τ.face 3), h (τ.face 0), h (τ.face 2)⟩
  have hterm : ∀ j, simplicialInvariant k S (fun e => J (j e)) * ∏ e, qdim k (J (j e)) =
      if ∀ s, face j s then T.spinNetworkTerm q (c j) else 0 := by
    intro j
    rw [simplicialInvariant_eq_of_vertices S J P
      (fun a b c => thetaCoefficient q (col a) (col b) (col c))
      (fun a b c d e f => tetrahedralCoefficient q (col a) (col b) (col c) (col d) (col e) (col f))
      x y hzero hrank hθ
      (fun a b c d e f h₁ h₂ h₃ h₄ =>
        hpos a b c d e f (isAdmissibleSextuple_iff_faces.2 ⟨h₁, h₂, h₃, h₄⟩))
      (fun a b c d e f h₁ h₂ h₃ h₄ =>
        hneg a b c d e f (isAdmissibleSextuple_iff_faces.2 ⟨h₁, h₂, h₃, h₄⟩))
      j, ite_mul, zero_mul]
    refine if_congr Iff.rfl ?_ rfl
    have he : ∏ e, T.edgeWeight q (c j) e = ∏ e, qdim k (J (j e)) :=
      (Fintype.prod_equiv eE _ _ fun e => by simp [GluedTriangulation.edgeWeight, c, hdim]).symm
    have ht : ∏ t, T.tetrahedralWeight q (c j) t = ∏ τ : S.Simplex 3, tetrahedralCoefficient q
        (col (j (τ.edge 0 1 (by decide)))) (col (j (τ.edge 0 2 (by decide))))
        (col (j (τ.edge 1 2 (by decide)))) (col (j (τ.edge 2 3 (by decide))))
        (col (j (τ.edge 1 3 (by decide)))) (col (j (τ.edge 0 3 (by decide)))) :=
      (Fintype.prod_equiv eT _ _ fun τ => by simp [GluedTriangulation.tetrahedralWeight, hce]).symm
    have hf : ∏ f, T.thetaWeight q (c j) f = ∏ s : S.Simplex 2, thetaCoefficient q
        (col (j (s.edge 1 2 (by decide)))) (col (j (s.edge 0 2 (by decide))))
        (col (j (s.edge 0 1 (by decide)))) := by
      refine (Fintype.prod_equiv eF _ _ fun s => ?_).symm
      obtain ⟨⟨τ, i⟩, ⟨rfl, -⟩, -⟩ := S.existsUnique_coface s 1
      rw [← hF τ i]
      show _ = thetaCoefficient q (c j (T.faceEdge (eT τ, i) 0)) (c j (T.faceEdge (eT τ, i) 1))
        (c j (T.faceEdge (eT τ, i) 2))
      simp only [TetrahedralGluing.faceEdge, edge_face]
      rw [hce j τ _ _ (i.strictMono_succAbove (by decide)),
        hce j τ _ _ (i.strictMono_succAbove (by decide)),
        hce j τ _ _ (i.strictMono_succAbove (by decide))]
      rfl
    rw [GluedTriangulation.spinNetworkTerm, he, ht, hf]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => c j) (fun j hj => (hmem j).2 (Finset.mem_filter.1 hj).2)
    (fun j _ j' _ h => funext fun e => hcol ?_) (fun d hd => ?_) fun j _ => rfl
  · simpa [c] using congrFun h (eE e)
  · have hd' := hd
    simp only [so3AdmissibleColorings, admissibleColorings, Finset.mem_filter,
      Fintype.mem_piFinset, Finset.mem_Iic] at hd'
    choose j hj using fun e => (hrange (d (eE e))).2 ⟨hd'.1.1 _, hd'.2 _⟩
    have hjd : c j = d := funext fun e => by simp [c, hj]
    exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmem j).1 (hjd ▸ hd)⟩, hjd⟩

end Canon.RobertsDouble
